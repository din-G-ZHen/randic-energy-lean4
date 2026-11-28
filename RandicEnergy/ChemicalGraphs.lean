import RandicEnergy.UniversalBound

/-!
# Large Chemical Graphs: Proof of Corollary 3.4(b) (Section 3.2)

This module completes the formalization of Section 3 of the paper by proving **Corollary 3.4(b)**:
every connected chemical graph ($\Delta(G) \le 4$) of order $n \ge 130$ satisfies the
Gutman–Furtula–Bozkurt Conjecture strictly (`GFBConjectureStrict G`).

Structure:
1. Tightened bound at the unique worst chemical hub tuple $(d,p,s,k,r) = (3,2,0,1,1)$
   giving the exact paper ratio $v(w)/D_w \le 530.70$.
2. Vertex-budget accounting (`chemStubCharge`, `chemStubBudget`, `chemHubBudget`) covering:
   - all chain blocks (internal paths $L \ge 1$, cycle-ears $M \ge 2$, pendant paths $L \ge 3$),
   - all 46 chemical hub tuples $(d \in \{3,4\}, p, s, k \ge 1, 0 \le r \le k)$.
3. Multi-hub chemical bound: $\operatorname{RE}(G) \le n/\sqrt{2} - n / 530.70$ whenever
   $\Delta(G) \le 4$ and $|V_{\ge 3}(G)| \ge 2$ (yielding strict GFB for all $n \ge 129$).
4. Direct single-hub large chemical graph bound ($|V_{\ge 3}(G)| = 1$, $\Delta(G) \le 4$, $n \ge 130$)
   via four-block counting on the canonical partition.
5. **Corollary 3.4(b)** (`gfbStrict_of_chemicalGraph`).
-/

namespace RandicEnergy

set_option linter.unusedSectionVars false

open scoped Matrix BigOperators

section ChemicalHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Cardinality sum of the canonical block partition:
    $\sum_{w \in V_{\ge 3}} |B_w| + \sum_{C \in \mathcal{C}} |C| = |V|$. -/
lemma sum_card_canonical_partition (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hhub : (hubFinset G).Nonempty) :
    (∑ w ∈ hubFinset G, (hubBlock G w).card) + (∑ C ∈ chainBlocks G, C.card) = Fintype.card V := by
  let idx : Finset (V ⊕ Finset V) :=
    (hubFinset G).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (chainBlocks G).map ⟨Sum.inr, Sum.inr_injective⟩
  let blk : V ⊕ Finset V → Finset V := Sum.elim (hubBlock G) id
  have hpart := canonical_block_partition G hconn hn hhub
  have hdisj_idx : Disjoint ((hubFinset G).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((chainBlocks G).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_map] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h⟩ := hx2
    exact Sum.inl_ne_inr h.symm
  have hdisj_blk : (idx : Set (V ⊕ Finset V)).PairwiseDisjoint blk := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨_, _, huniq⟩ := hpart v
    exact hne ((huniq j₁ ⟨hj₁, hv₁⟩).trans (huniq j₂ ⟨hj₂, hv₂⟩).symm)
  have hbiUnion : idx.biUnion blk = Finset.univ := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨j, hj, _⟩ := hpart v
    exact ⟨j, hj⟩
  have hcard : ∑ j ∈ idx, (blk j).card = Fintype.card V := by
    rw [← Finset.card_biUnion hdisj_blk, hbiUnion, Finset.card_univ]
  have hsplit : ∑ j ∈ idx, (blk j).card =
      (∑ w ∈ hubFinset G, (hubBlock G w).card) + (∑ C ∈ chainBlocks G, C.card) := by
    dsimp only [idx]
    rw [Finset.sum_union hdisj_idx, Finset.sum_map, Finset.sum_map]
    rfl
  linarith

/-- Tightened bound at the worst chemical hub tuple $(d,p,s,k,r) = (3,2,0,1,1)$:
    $\Delta(B_w) < 0.0474767$, yielding exact ratio $7.5 / (0.061609 - 0.0474767) < 530.70$. -/
lemma hubBlock_d3_p2_k1_r1_tight (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {w : V} (hw : w ∈ hubFinset G)
    (hd3 : G.degree w = 3) (hp2 : (pendantP2Mids G w).card = 2)
    (hs0 : (directLeaves G w).card = 0) (hk1 : (coreNeighbors G w).card = 1)
    (hr1 : (coreDeg2Neighbors G w).card = 1) :
    blockDelta G (hubBlock G w) < 0.0474767 := by
  have hcore_split := coreNeighbors_card_split G hconn hn w
  have hch0 : (coreHubNeighbors G w).card = 0 := by omega
  have hcw_le : hubCoreParam G w ≤ 1 / 6 := by
    have h := hubCoreParam_le_weighted G hconn hn w
    rw [hr1, hch0, hd3] at h
    norm_num at h
    exact h
  have hex := blockDelta_hubBlock_eq G hw
  dsimp only at hex
  rw [if_pos (by omega : 1 ≤ (pendantP2Mids G w).card), hd3, hp2, hs0] at hex
  push_cast at hex
  have hcw_nn : 0 ≤ hubCoreParam G w := hubCoreParam_nonneg G w
  have hsq13 : Real.sqrt (2 * (0 / (3 : ℝ) + hubCoreParam G w)) < 0.57735027 := by
    refine (Real.sqrt_le_sqrt (by linarith : 2 * (0 / (3 : ℝ) + hubCoreParam G w) ≤ 1 / 3)).trans_lt ?_
    exact sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  have ht1 : Real.sqrt ((1 + (2 : ℝ) / 3) / 2 + 0 / 3 + hubCoreParam G w +
      Real.sqrt (2 * (0 / 3 + hubCoreParam G w))) < 1.25592607 := by
    apply sqrt_lt_of_sq_lt (by norm_num)
    linarith
  have ht2 : Real.sqrt ((1 + (2 : ℝ) / 3) / 2 + 0 / 3 + Real.sqrt (2 * (0 / 3))) < 0.91287093 := by
    have h0 : Real.sqrt (2 * (0 / (3 : ℝ))) = 0 := by norm_num
    rw [h0]
    exact sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  have h3 : (3 + (0 : ℝ)) / Real.sqrt 2 = 3 * (1 / Real.sqrt 2) := by ring
  linarith [inv_sqrt2_gt]

/-- General Lemma 3.1 upper bound for any hub with $k_w \ge 1$: $\Delta(B_w) < 0.051864$. -/
lemma hubBlock_lt_upper_of_k_ge_one (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {w : V} (hw : w ∈ hubFinset G) (hk1 : 1 ≤ (coreNeighbors G w).card) :
    blockDelta G (hubBlock G w) < 0.051864 := by
  by_cases hs1 : 1 ≤ (directLeaves G w).card
  · have hb := hubBlock_bound_s_ge_one G hconn hn hw hk1 hs1
    linarith [hb.2]
  · have hs0 : (directLeaves G w).card = 0 := by omega
    by_cases hp0 : (pendantP2Mids G w).card = 0
    · have hb := hubBlock_bound_s0_p0 G hconn hn hw hs0 hp0
      linarith [hb.1]
    · have hp1 : 1 ≤ (pendantP2Mids G w).card := by omega
      have hb := hubBlock_bounds_s0_p_ge_one G hconn hn hw hs0 hp1 hk1
      dsimp only at hb
      exact hb.2.1

end ChemicalHelpers

/-! ## 1. Multi-Hub Chemical Discharging & Vertex-Budget Accounting -/

section ChemicalMultiHub

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Modified discharging charge for chemical graphs (Corollary 3.4(b)):
    every degree-$2$ core edge at $d_w = 4$ delivers $0.061609$, while at $d_w = 3$
    internal paths and cycle-ears deliver $0.061609$ and pendant paths deliver $0.032995$. -/
noncomputable def chemStubCharge (p : V × V) : ℝ :=
  match stubKind G p.1 p.2 with
  | ChainKind.internalPath => 0.061609
  | ChainKind.cycleEar => 0.061609
  | ChainKind.pendantPath => if G.degree p.1 = 3 then 0.032995 else 0.061609

/-- Vertex budget allocated to a stub `(w, u)`:
    $\frac{5}{2}$ when $(k_w, r_w) = (1, 1)$ and $4$ otherwise. -/
noncomputable def chemStubBudget (p : V × V) : ℝ :=
  if (coreNeighbors G p.1).card = 1 ∧ (coreDeg2Neighbors G p.1).card = 1 then
    (5 / 2 : ℝ)
  else
    4

/-- Total vertex budget $v(w)$ of hub $w$:
    $|B_w| + \frac{5}{2}$ if $(k_w, r_w) = (1, 1)$, and $|B_w| + 4 r_w$ otherwise. -/
noncomputable def chemHubBudget (w : V) : ℝ :=
  ((hubBlock G w).card : ℝ) + ∑ u ∈ coreDeg2Neighbors G w, chemStubBudget G (w, u)

lemma chemStubCharge_ge_d3 (p : V × V) : (0.032995 : ℝ) ≤ chemStubCharge G p := by
  unfold chemStubCharge
  cases stubKind G p.1 p.2 <;> norm_num
  split_ifs <;> norm_num

lemma chemStubCharge_eq_d4 {w u : V} (hd4 : G.degree w = 4) :
    chemStubCharge G (w, u) = 0.061609 := by
  unfold chemStubCharge
  cases stubKind G w u
  · rfl
  · rfl
  · rw [if_neg (by omega : G.degree w ≠ 3)]

lemma chemStubCharge_eq_of_internalPath {w u : V} (h : stubKind G w u = ChainKind.internalPath) :
    chemStubCharge G (w, u) = 0.061609 := by
  unfold chemStubCharge; rw [h]

lemma sum_chemStubCharge_ge_d3 (w : V) :
    0.032995 * ((coreDeg2Neighbors G w).card : ℝ) ≤
      ∑ u ∈ coreDeg2Neighbors G w, chemStubCharge G (w, u) := by
  calc 0.032995 * ((coreDeg2Neighbors G w).card : ℝ)
      = ∑ _u ∈ coreDeg2Neighbors G w, (0.032995 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ coreDeg2Neighbors G w, chemStubCharge G (w, u) :=
          Finset.sum_le_sum fun u _ => chemStubCharge_ge_d3 G (w, u)

lemma sum_chemStubCharge_eq_d4 {w : V} (hd4 : G.degree w = 4) :
    ∑ u ∈ coreDeg2Neighbors G w, chemStubCharge G (w, u) =
      0.061609 * ((coreDeg2Neighbors G w).card : ℝ) := by
  have hterm : ∀ u ∈ coreDeg2Neighbors G w, chemStubCharge G (w, u) = 0.061609 := fun u _ =>
    chemStubCharge_eq_d4 G hd4
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma chemStubBudget_ge_five_halves (p : V × V) : (5 / 2 : ℝ) ≤ chemStubBudget G p := by
  unfold chemStubBudget
  split_ifs <;> norm_num

lemma chemStubBudget_le_four (p : V × V) : chemStubBudget G p ≤ 4 := by
  unfold chemStubBudget
  split_ifs <;> norm_num

lemma chemHubBudget_eq_of_k1_r1 {w : V} (hw : w ∈ hubFinset G)
    (hk1 : (coreNeighbors G w).card = 1) (hr1 : (coreDeg2Neighbors G w).card = 1) :
    chemHubBudget G w =
      (1 + 2 * (pendantP2Mids G w).card + (directLeaves G w).card : ℝ) + 5 / 2 := by
  unfold chemHubBudget
  have hterm : ∀ u ∈ coreDeg2Neighbors G w, chemStubBudget G (w, u) = 5 / 2 := fun u _ => by
    unfold chemStubBudget; rw [if_pos ⟨hk1, hr1⟩]
  rw [card_hubBlock G hw, Finset.sum_congr rfl hterm, Finset.sum_const, hr1, one_smul]
  push_cast; ring

lemma chemHubBudget_le_general {w : V} (hw : w ∈ hubFinset G) :
    chemHubBudget G w ≤
      (1 + 2 * (pendantP2Mids G w).card + (directLeaves G w).card : ℝ) +
        4 * ((coreDeg2Neighbors G w).card : ℝ) := by
  unfold chemHubBudget
  rw [card_hubBlock G hw]
  have hsum : ∑ u ∈ coreDeg2Neighbors G w, chemStubBudget G (w, u) ≤
      4 * ((coreDeg2Neighbors G w).card : ℝ) := by
    calc ∑ u ∈ coreDeg2Neighbors G w, chemStubBudget G (w, u)
        ≤ ∑ _u ∈ coreDeg2Neighbors G w, (4 : ℝ) :=
          Finset.sum_le_sum fun u _ => chemStubBudget_le_four G (w, u)
      _ = 4 * ((coreDeg2Neighbors G w).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  push_cast; linarith

/-- **Chain self-financing lemma (Corollary 3.4(b))**:
    For every chain block $C$ in a connected multi-hub chemical graph,
    $$530.70 \cdot \Big(\Delta(C) + \sum_{p \in \operatorname{fib}(C)} \text{charge}(p)\Big)
      + \Big(|C| - \sum_{p \in \operatorname{fib}(C)} \text{budget}(p)\Big) \le 0.$$ -/
lemma chemChain_budget_le_zero (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (h2hub : 2 ≤ hubCount G) {C : Finset V} (hC : C ∈ chainBlocks G) :
    530.70 * (blockDelta G C +
        ∑ p ∈ (stubFinset G).filter (fun p => chainVertices G p.1 p.2 = C), chemStubCharge G p) +
      ((C.card : ℝ) -
        ∑ p ∈ (stubFinset G).filter (fun p => chainVertices G p.1 p.2 = C), chemStubBudget G p) ≤ 0 := by
  rw [chainBlocks, Finset.mem_image] at hC
  obtain ⟨⟨w, u⟩, hst, rfl⟩ := hC
  have hfib := stub_fiber_of_chain G hconn hn hst
  dsimp only at hfib
  have ⟨hdw, _, _, _⟩ := stub_adj_and_deg G hst
  have hcardC : (chainVertices G w u).card = chainLen G w u := card_chainVertices G hconn hn hst
  set L := chainLen G w u
  cases hk : stubKind G w u with
  | pendantPath =>
      rw [if_pos hk] at hfib
      rw [hfib, Finset.sum_singleton, Finset.sum_singleton, hcardC]
      have hnot_k1 : (coreNeighbors G w).card ≠ 1 := by
        intro hk1
        have hst_mem := (mem_stubFinset_iff G (w, u)).mp hst
        have hint := single_core_deg2_is_internalPath G hconn hn h2hub hst_mem.1 hk1 hst_mem.2
        rw [hk] at hint; exact absurd hint (by decide)
      have hbud : chemStubBudget G (w, u) = 4 := by
        unfold chemStubBudget; rw [if_neg (fun h => hnot_k1 h.1)]
      rw [hbud]
      have hpb := blockDelta_pendantPath_bounds G hconn hn hst hk
      dsimp only at hpb
      have hchg_eq : chemStubCharge G (w, u) = if G.degree w = 3 then 0.032995 else 0.061609 := by
        unfold chemStubCharge; rw [hk]
      rw [hchg_eq]
      by_cases hL4 : L ≤ 4
      · have hL4_r : (L : ℝ) ≤ 4 := by exact_mod_cast hL4
        by_cases hd3 : G.degree w = 3
        · rw [if_pos hd3]; linarith [hpb.1 hd3]
        · rw [if_neg hd3]; linarith [hpb.2.2.2.1 (by omega)]
      · by_cases hL5 : L = 5
        · have hL5_r : (L : ℝ) = 5 := by exact_mod_cast hL5
          by_cases hd3 : G.degree w = 3
          · rw [if_pos hd3]; linarith [hpb.2.2.1 hd3 hL5]
          · rw [if_neg hd3]; linarith [hpb.2.2.2.2.2.1 (by omega) hL5]
        · have hL6 : 6 ≤ L := by omega
          have hbd := hpb.2.2.2.2.2.2 hL6
          have hdiv_nat : L - 4 ≤ 5 + 4 * ((L - 6) / 4) := by omega
          have hdiv_r : (L : ℝ) - 4 ≤ 5 + 4 * (((L - 6) / 4 : ℕ) : ℝ) := by
            have h1 : ((L - 4 : ℕ) : ℝ) ≤ ((5 + 4 * ((L - 6) / 4) : ℕ) : ℝ) := by exact_mod_cast hdiv_nat
            have h2 : ((L - 4 : ℕ) : ℝ) = (L : ℝ) - 4 := by
              rw [Nat.cast_sub (by omega : 4 ≤ L)]; norm_num
            rw [h2] at h1; push_cast at h1; exact h1
          have he1_chg : e1Excess (G.degree w) + (if G.degree w = 3 then 0.032995 else 0.061609) < 0 := by
            by_cases hd3 : G.degree w = 3
            · rw [if_pos hd3, hd3]; linarith [e1Excess_three_lt]
            · rw [if_neg hd3]
              have he4 := (e1Excess_anti (by omega : 1 ≤ 4) (by omega : 4 ≤ G.degree w)).trans_lt e1Excess_four_lt
              linarith
          have hk_nn : (0 : ℝ) ≤ (((L - 6) / 4 : ℕ) : ℝ) := by positivity
          have hq_mul : 0.096376 * (((L - 6) / 4 : ℕ) : ℝ) ≤
              fourBlockQ * (((L - 6) / 4 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (le_of_lt fourBlockQ_gt) hk_nn
          linarith [tailT5Excess_lt]
  | internalPath =>
      have hne_p : stubKind G w u ≠ ChainKind.pendantPath := by rw [hk]; decide
      rw [if_neg hne_p] at hfib
      have hopp := opposite_stub_mem G hconn hn hst hne_p
      have hinv := chain_invariants G hconn hn hst
      have hkc := hinv.2.2.2.2.2.2; rw [hk] at hkc
      have hkind_opp : stubKind G (deg2Seq G w u (chainStop G w u))
          (deg2Seq G w u (chainStop G w u - 1)) = ChainKind.internalPath := by
        unfold stubKind; dsimp only
        rw [hopp.2.2.1, hopp.2.2.2.1 (chainStop G w u) (le_refl _), Nat.sub_self, deg2Seq_zero]
        rw [if_neg (by omega : G.degree w ≠ 1), if_neg (Ne.symm hkc.2.2.2.1)]
      rw [hfib.1, Finset.sum_pair hfib.2.symm, Finset.sum_pair hfib.2.symm, hcardC]
      have hc1 : chemStubCharge G (w, u) = 0.061609 := chemStubCharge_eq_of_internalPath G hk
      have hc2 : chemStubCharge G (deg2Seq G w u (chainStop G w u),
          deg2Seq G w u (chainStop G w u - 1)) = 0.061609 :=
        chemStubCharge_eq_of_internalPath G hkind_opp
      have hb1 := chemStubBudget_ge_five_halves G (w, u)
      have hb2 := chemStubBudget_ge_five_halves G (deg2Seq G w u (chainStop G w u),
        deg2Seq G w u (chainStop G w u - 1))
      rw [hc1, hc2]
      have hib := blockDelta_internalPath_lt G hconn hn hst hk
      dsimp only at hib
      by_cases hL5 : L ≤ 5
      · have hL5_r : (L : ℝ) ≤ 5 := by exact_mod_cast hL5
        linarith [hib.2.2]
      · have hL2 : 2 ≤ L := by omega
        have hbd := hib.2.1 hL2
        have hdw' : 3 ≤ G.degree (deg2Seq G w u (chainStop G w u)) :=
          (mem_hubFinset_iff G _).mp hkc.2.2.1
        have he1 := (e1Excess_anti (by omega : 1 ≤ 3) hdw).trans_lt e1Excess_three_lt
        have he2 := (e1Excess_anti (by omega : 1 ≤ 3) hdw').trans_lt e1Excess_three_lt
        have hdiv_nat : L - 5 ≤ 4 * ((L - 2) / 4) := by omega
        have hdiv_r : (L : ℝ) - 5 ≤ 4 * (((L - 2) / 4 : ℕ) : ℝ) := by
          have h1 : ((L - 5 : ℕ) : ℝ) ≤ ((4 * ((L - 2) / 4) : ℕ) : ℝ) := by exact_mod_cast hdiv_nat
          have h2 : ((L - 5 : ℕ) : ℝ) = (L : ℝ) - 5 := by
            rw [Nat.cast_sub (by omega : 5 ≤ L)]; norm_num
          rw [h2] at h1; push_cast at h1; exact h1
        have hk_nn : (0 : ℝ) ≤ (((L - 2) / 4 : ℕ) : ℝ) := by positivity
        have hq_mul : 0.096376 * (((L - 2) / 4 : ℕ) : ℝ) ≤
            fourBlockQ * (((L - 2) / 4 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_of_lt fourBlockQ_gt) hk_nn
        linarith
  | cycleEar =>
      have hne_p : stubKind G w u ≠ ChainKind.pendantPath := by rw [hk]; decide
      rw [if_neg hne_p] at hfib
      have hopp := opposite_stub_mem G hconn hn hst hne_p
      have hinv := chain_invariants G hconn hn hst
      have hkc := hinv.2.2.2.2.2.2; rw [hk] at hkc
      have hkind_opp : stubKind G (deg2Seq G w u (chainStop G w u))
          (deg2Seq G w u (chainStop G w u - 1)) = ChainKind.cycleEar := by
        unfold stubKind; dsimp only
        rw [hopp.2.2.1, hopp.2.2.2.1 (chainStop G w u) (le_refl _), Nat.sub_self, deg2Seq_zero]
        rw [if_neg (by omega : G.degree w ≠ 1), if_pos hkc.2.2.1.symm]
      rw [hfib.1, Finset.sum_pair hfib.2.symm, Finset.sum_pair hfib.2.symm, hcardC]
      have hc1 : chemStubCharge G (w, u) = 0.061609 := by unfold chemStubCharge; rw [hk]
      have hc2 : chemStubCharge G (deg2Seq G w u (chainStop G w u),
          deg2Seq G w u (chainStop G w u - 1)) = 0.061609 := by
        unfold chemStubCharge; rw [hkind_opp]
      -- Since both stubs of a cycle-ear are distinct stubs at `w`, `r_w ≥ 2`, so both budgets are `4`!
      have hr2 : 2 ≤ (coreDeg2Neighbors G w).card := by
        have h1 : u ∈ coreDeg2Neighbors G w := ((mem_stubFinset_iff G (w, u)).mp hst).2
        have h2 : deg2Seq G w u (chainStop G w u - 1) ∈ coreDeg2Neighbors G w := by
          have hm := ((mem_stubFinset_iff G _).mp hopp.1).2
          dsimp only at hm; rwa [hkc.2.2.1] at hm
        have hne_u : deg2Seq G w u (chainStop G w u - 1) ≠ u := fun heq =>
          hopp.2.1 (Prod.ext hkc.2.2.1 heq)
        have hsub : ({u, deg2Seq G w u (chainStop G w u - 1)} : Finset V) ⊆ coreDeg2Neighbors G w := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hne_u.symm] at this
      have hb1 : chemStubBudget G (w, u) = 4 := by
        unfold chemStubBudget; rw [if_neg (fun h => by have h2 : (coreDeg2Neighbors G w).card = 1 := h.2; omega)]
      have hb2 : chemStubBudget G (deg2Seq G w u (chainStop G w u),
          deg2Seq G w u (chainStop G w u - 1)) = 4 := by
        unfold chemStubBudget; dsimp only
        rw [hkc.2.2.1, if_neg (fun h => by have h2 : (coreDeg2Neighbors G w).card = 1 := h.2; omega)]
      rw [hc1, hc2, hb1, hb2]
      have hcb := blockDelta_cycleEar_lt G hconn hn hst hk
      dsimp only at hcb
      by_cases hL8 : L ≤ 8
      · have hL8_r : (L : ℝ) ≤ 8 := by exact_mod_cast hL8
        linarith [hcb.2]
      · have he1 := (e1Excess_anti (by omega : 1 ≤ 3) hdw).trans_lt e1Excess_three_lt
        have hdiv_nat : L - 8 ≤ 4 * ((L - 2) / 4) := by omega
        have hdiv_r : (L : ℝ) - 8 ≤ 4 * (((L - 2) / 4 : ℕ) : ℝ) := by
          have h1 : ((L - 8 : ℕ) : ℝ) ≤ ((4 * ((L - 2) / 4) : ℕ) : ℝ) := by exact_mod_cast hdiv_nat
          have h2 : ((L - 8 : ℕ) : ℝ) = (L : ℝ) - 8 := by
            rw [Nat.cast_sub (by omega : 8 ≤ L)]; norm_num
          rw [h2] at h1; push_cast at h1; exact h1
        have hk_nn : (0 : ℝ) ≤ (((L - 2) / 4 : ℕ) : ℝ) := by positivity
        have hq_mul : 0.096376 * (((L - 2) / 4 : ℕ) : ℝ) ≤
            fourBlockQ * (((L - 2) / 4 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_of_lt fourBlockQ_gt) hk_nn
        linarith [hcb.1]

/-- **All 46 chemical hub tuples certified ($v(w) / D_w \le 530.70$)**:
    For every hub $w$ in a connected multi-hub chemical graph ($\Delta \le 4$),
    $$530.70 \cdot \Delta^*_{\mathrm{chem}}(w) + v(w) \le 0.$$ -/
lemma chemHub_budget_le_zero (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hchem : IsChemicalGraph G) (h2hub : 2 ≤ hubCount G)
    {w : V} (hw : w ∈ hubFinset G) :
    530.70 * (blockDelta G (hubBlock G w) - ∑ u ∈ coreDeg2Neighbors G w, chemStubCharge G (w, u)) +
      chemHubBudget G w ≤ 0 := by
  have hdw3 : 3 ≤ G.degree w := (mem_hubFinset_iff G w).mp hw
  have hdw4 : G.degree w ≤ 4 := hchem w
  have hk1 : 1 ≤ (coreNeighbors G w).card := coreNeighbors_nonempty_of_multihub G hconn h2hub hw
  have hdeg_split := degree_eq_p_add_s_add_k G w
  have hcore_split := coreNeighbors_card_split G hconn hn w
  have hsum_d3 := sum_chemStubCharge_ge_d3 G w
  have hbud_gen := chemHubBudget_le_general G hw
  set p := (pendantP2Mids G w).card
  set s := (directLeaves G w).card
  set k := (coreNeighbors G w).card
  set r := (coreDeg2Neighbors G w).card
  have hp_r : (p : ℝ) + (s : ℝ) + (k : ℝ) ≤ 4 := by exact_mod_cast (by omega : p + s + k ≤ 4)
  have hr_le_k : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : r ≤ k)
  by_cases hs1 : 1 ≤ s
  · -- Case (1): s ≥ 1 (all chemical tuples with s ≥ 1)
    have hb := hubBlock_bound_s_ge_one G hconn hn hw hk1 hs1
    have hs1_r : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    by_cases hr0 : r = 0
    · have hsum0 : ∑ u ∈ coreDeg2Neighbors G w, chemStubCharge G (w, u) = 0 := by
        rw [Finset.card_eq_zero.mp hr0, Finset.sum_empty]
      have hr0_r : (r : ℝ) = 0 := by exact_mod_cast hr0
      have hv_le : chemHubBudget G w ≤ 7 := by
        have hk1_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith
      linarith [hb.1 hr0]
    · have hr1_r : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      have hv_le : chemHubBudget G w ≤ 8 + 2 * (r : ℝ) := by linarith
      linarith [hb.2]
  · have hs0 : s = 0 := by omega
    have hs0_r : (s : ℝ) = 0 := by exact_mod_cast hs0
    by_cases hp0 : p = 0
    · -- Case (2): s = 0, p = 0
      have hb := hubBlock_bound_s0_p0 G hconn hn hw hs0 hp0
      have hp0_r : (p : ℝ) = 0 := by exact_mod_cast hp0
      by_cases hr0 : r = 0
      · have hsum0 : ∑ u ∈ coreDeg2Neighbors G w, chemStubCharge G (w, u) = 0 := by
          rw [Finset.card_eq_zero.mp hr0, Finset.sum_empty]
        have hr0_r : (r : ℝ) = 0 := by exact_mod_cast hr0
        linarith [hb.2 hr0]
      · have hr1_r : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
        linarith [hb.1]
    · have hp1 : 1 ≤ p := by omega
      have hb := hubBlock_bounds_s0_p_ge_one G hconn hn hw hs0 hp1 hk1
      dsimp only at hb
      by_cases hr0 : r = 0
      · -- Case (3): s = 0, p ≥ 1, r = 0
        have hsum0 : ∑ u ∈ coreDeg2Neighbors G w, chemStubCharge G (w, u) = 0 := by
          rw [Finset.card_eq_zero.mp hr0, Finset.sum_empty]
        have hr0_r : (r : ℝ) = 0 := by exact_mod_cast hr0
        have hk1_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have hv_le : chemHubBudget G w ≤ 7 := by linarith
        linarith [hb.1 hr0]
      · have hr1_nat : 1 ≤ r := by omega
        by_cases hd4 : G.degree w = 4
        · -- Case (4): d_w = 4, s = 0, p ≥ 1, r ≥ 1
          have hsum_d4 := sum_chemStubCharge_eq_d4 G hd4
          by_cases hr2 : 2 ≤ r
          · have hr2_r : (2 : ℝ) ≤ r := by exact_mod_cast hr2
            have hv_le : chemHubBudget G w ≤ 9 + 2 * (r : ℝ) := by linarith
            linarith [hb.2.1]
          · have hr_eq1 : r = 1 := by omega
            have hr1_r : (r : ℝ) = 1 := by exact_mod_cast hr_eq1
            by_cases hk_eq1 : k = 1
            · -- Tuple (4, 3, 0, 1, 1): v(w) = 9.5, Δ(B_w) < 0.038840, recv = 0.061609
              have hp3 : p = 3 := by omega
              have hbud := chemHubBudget_eq_of_k1_r1 G hw hk_eq1 hr_eq1
              change chemHubBudget G w = (1 + 2 * (p : ℝ) + (s : ℝ)) + 5 / 2 at hbud
              rw [hp3, hs0] at hbud; norm_num at hbud
              linarith [hb.2.2.1 (by omega) hr_eq1 hk_eq1]
            · -- Tuples (4, p, 0, k, 1) with k ≥ 2: p ≤ 2, v(w) ≤ 9, Δ(B_w) < 0.016497
              have hp2_le : (p : ℝ) ≤ 2 := by exact_mod_cast (by omega : p ≤ 2)
              linarith [hb.2.2.2.1 (by omega) hr_eq1 (by omega)]
        · -- Case (5): d_w = 3, s = 0, p ≥ 1, r ≥ 1
          have hd3 : G.degree w = 3 := by omega
          by_cases hp_eq1 : p = 1
          · have hk_eq2 : k = 2 := by omega
            have hp1_r : (p : ℝ) = 1 := by exact_mod_cast hp_eq1
            by_cases hr_eq1 : r = 1
            · -- Tuple (3, 1, 0, 2, 1): v(w) ≤ 7, Δ(B_w) < -0.004900, recv ≥ 0.032995
              have hr1_r : (r : ℝ) = 1 := by exact_mod_cast hr_eq1
              linarith [hb.2.2.2.2.1 hd3 hp_eq1 hk_eq2 hr_eq1]
            · -- Tuple (3, 1, 0, 2, 2): v(w) ≤ 11, Δ(B_w) < 0.042951, recv ≥ 0.065990
              have hr_eq2 : r = 2 := by omega
              have hr2_r : (r : ℝ) = 2 := by exact_mod_cast hr_eq2
              linarith [hb.2.2.2.2.2.1 hd3 hp_eq1 hk_eq2 hr_eq2]
          · -- Worst tuple (3, 2, 0, 1, 1): v(w) = 7.5, Δ(B_w) < 0.0474767, recv = 0.061609
            have hp_eq2 : p = 2 := by omega
            have hk_eq1 : k = 1 := by omega
            have hr_eq1 : r = 1 := by omega
            obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hr_eq1
            have hu : u ∈ coreDeg2Neighbors G w := by rw [hu_eq]; simp
            have hint := single_core_deg2_is_internalPath G hconn hn h2hub hw hk_eq1 hu
            have hsum_eq : ∑ x ∈ coreDeg2Neighbors G w, chemStubCharge G (w, x) = 0.061609 := by
              rw [hu_eq, Finset.sum_singleton, chemStubCharge_eq_of_internalPath G hint]
            have hbud := chemHubBudget_eq_of_k1_r1 G hw hk_eq1 hr_eq1
            change chemHubBudget G w = (1 + 2 * (p : ℝ) + (s : ℝ)) + 5 / 2 at hbud
            rw [hp_eq2, hs0] at hbud; norm_num at hbud
            have htight := hubBlock_d3_p2_k1_r1_tight G hconn hn hw hd3 hp_eq2 hs0 hk_eq1 hr_eq1
            linarith

/-- **Multi-hub chemical energy bound**:
    Every connected chemical graph ($\Delta \le 4$) with $|V_{\ge 3}(G)| \ge 2$ satisfies
    $$\operatorname{RE}(G) \le \frac{n}{\sqrt{2}} - \frac{n}{530.70}.$$ -/
theorem randicEnergy_chemical_multihub_le (hconn : G.Connected)
    (hchem : IsChemicalGraph G) (h2hub : 2 ≤ hubCount G) :
    randicEnergy G ≤
      (Fintype.card V : ℝ) / Real.sqrt 2 - (Fintype.card V : ℝ) / 530.70 := by
  have hn : 2 ≤ Fintype.card V := by
    have hle : hubCount G ≤ Fintype.card V := by
      unfold hubCount; rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    omega
  have hhub : (hubFinset G).Nonempty := Finset.card_pos.mp (by unfold hubCount at h2hub; omega)
  let idx : Finset (V ⊕ Finset V) :=
    (hubFinset G).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (chainBlocks G).map ⟨Sum.inr, Sum.inr_injective⟩
  let blk : V ⊕ Finset V → Finset V := Sum.elim (hubBlock G) id
  have hpart := canonical_block_partition G hconn hn hhub
  have hhp := randicEnergy_sub_le_sum_blockDelta G idx blk hpart
  have hdisj : Disjoint ((hubFinset G).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((chainBlocks G).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_map] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h⟩ := hx2
    exact Sum.inl_ne_inr h.symm
  have hsplit : ∑ j ∈ idx, blockDelta G (blk j) =
      (∑ w ∈ hubFinset G, blockDelta G (hubBlock G w)) +
      (∑ C ∈ chainBlocks G, blockDelta G C) := by
    dsimp only [idx]
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; rfl
  rw [hsplit] at hhp
  -- Fiberwise identities for both `chemStubCharge` and `chemStubBudget`
  have hstub_sum : ∀ f : V × V → ℝ,
      (∑ w ∈ hubFinset G, ∑ u ∈ coreDeg2Neighbors G w, f (w, u)) =
        ∑ C ∈ chainBlocks G,
          ∑ p ∈ (stubFinset G).filter (fun p => chainVertices G p.1 p.2 = C), f p := by
    intro f
    have h1 : (∑ w ∈ hubFinset G, ∑ u ∈ coreDeg2Neighbors G w, f (w, u)) =
        ∑ p ∈ stubFinset G, f p := by
      unfold stubFinset
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => congr_arg Prod.snd h)]
      · intro w₁ _ w₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
        rw [Finset.mem_image] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, heq⟩ := hp2
        exact hne (congr_arg Prod.fst heq).symm
    rw [h1]
    exact (Finset.sum_fiberwise_of_maps_to
      (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩) f).symm
  have hsum_hub : ∑ w ∈ hubFinset G,
      (530.70 * (blockDelta G (hubBlock G w) - ∑ u ∈ coreDeg2Neighbors G w, chemStubCharge G (w, u)) +
        chemHubBudget G w) ≤ 0 :=
    Finset.sum_nonpos fun w hw => chemHub_budget_le_zero G hconn hn hchem h2hub hw
  have hsum_ch : ∑ C ∈ chainBlocks G,
      (530.70 * (blockDelta G C +
          ∑ p ∈ (stubFinset G).filter (fun p => chainVertices G p.1 p.2 = C), chemStubCharge G p) +
        ((C.card : ℝ) -
          ∑ p ∈ (stubFinset G).filter (fun p => chainVertices G p.1 p.2 = C), chemStubBudget G p)) ≤ 0 :=
    Finset.sum_nonpos fun C hC => chemChain_budget_le_zero G hconn hn h2hub hC
  have hcard_sum : (∑ w ∈ hubFinset G, ((hubBlock G w).card : ℝ)) +
      (∑ C ∈ chainBlocks G, (C.card : ℝ)) = (Fintype.card V : ℝ) := by
    exact_mod_cast sum_card_canonical_partition G hconn hn hhub
  simp only [chemHubBudget, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    at hsum_hub hsum_ch
  rw [hstub_sum (chemStubCharge G), hstub_sum (chemStubBudget G)] at hsum_hub
  have hcomb : 530.70 * ((∑ w ∈ hubFinset G, blockDelta G (hubBlock G w)) +
      (∑ C ∈ chainBlocks G, blockDelta G C)) + (Fintype.card V : ℝ) ≤ 0 := by
    linarith
  have hmul : 530.70 * (randicEnergy G - (Fintype.card V : ℝ) / Real.sqrt 2) + (Fintype.card V : ℝ) ≤ 0 := by
    linarith
  have hcancel : (Fintype.card V : ℝ) = 530.70 * ((Fintype.card V : ℝ) / 530.70) := by ring
  linarith

end ChemicalMultiHub

/-! ## 2. Single-Hub Large Chemical Graphs ($|V_{\ge 3}| = 1, \Delta \le 4, n \ge 130$) -/

section ChemicalSingleHub

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Direct four-block proof for large single-hub chemical graphs ($|V_{\ge 3}| = 1, \Delta \le 4, n \ge 130$). -/
theorem gfbStrict_chemical_singleHub (hconn : G.Connected)
    (hchem : IsChemicalGraph G) (hn130 : 130 ≤ Fintype.card V) (h1hub : hubCount G = 1) :
    GFBConjectureStrict G := by
  obtain ⟨w, hhub_eq⟩ := Finset.card_eq_one.mp h1hub
  have hw : w ∈ hubFinset G := by rw [hhub_eq]; simp
  have hdw3 : 3 ≤ G.degree w := (mem_hubFinset_iff G w).mp hw
  have hdw4 : G.degree w ≤ 4 := hchem w
  have hdeg_split := degree_eq_p_add_s_add_k G w
  have hcore_split := coreNeighbors_card_split G hconn (by omega) w
  have hhb_card_le : (hubBlock G w).card ≤ 9 := by
    rw [card_hubBlock G hw]; omega
  -- `k_w ≥ 1`, otherwise `hubBlock G w = Finset.univ` and `n ≤ 9`
  have hk1 : 1 ≤ (coreNeighbors G w).card := by
    apply Classical.byContradiction; intro h0
    have hk0 : coreNeighbors G w = ∅ := Finset.card_eq_zero.mp (by omega)
    have hclosed : ∀ u ∈ hubBlock G w, ∀ v, G.Adj u v → v ∈ hubBlock G w := by
      intro u hu v huv
      by_cases huw : u = w
      · subst huw
        by_cases hdl : v ∈ directLeaves G u
        · unfold hubBlock; exact Finset.mem_union_right _ hdl
        · by_cases hpm : v ∈ pendantP2Mids G u
          · unfold hubBlock
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hpm))
          · exfalso
            have hcore : v ∈ coreNeighbors G u := by
              rw [coreNeighbors, Finset.mem_sdiff, Finset.mem_union, mem_nb]
              exact ⟨huv, fun h => h.elim hdl hpm⟩
            rw [hk0] at hcore; exact Finset.not_mem_empty _ hcore
      · exact hubBlock_adj_closed_away_from_hub G hw hu huw huv
    have huniv : hubBlock G w = Finset.univ :=
      finset_eq_univ_of_adj_closed G hconn ⟨w, by simp [hubBlock]⟩ hclosed
    have hn_le9 : Fintype.card V ≤ 9 := by rw [← Finset.card_univ, ← huniv]; exact hhb_card_le
    omega
  -- For each chain block `C`, count four-blocks `qCount C` with `C.card ≤ 9 + 4 * qCount C`
  -- and `blockDelta G C ≤ -fourBlockQ * qCount C`
  have hchain_ex : ∀ C ∈ chainBlocks G,
      ∃ k : ℕ, C.card ≤ 9 + 4 * k ∧ blockDelta G C ≤ -(fourBlockQ * (k : ℝ)) := by
    intro C hC
    rw [chainBlocks, Finset.mem_image] at hC
    obtain ⟨⟨w₀, u₀⟩, hst, rfl⟩ := hC
    have hw₀ : w₀ = w := by
      have hm := ((mem_stubFinset_iff G (w₀, u₀)).mp hst).1
      rw [hhub_eq, Finset.mem_singleton] at hm; exact hm
    subst w₀
    have hcardC := card_chainVertices G hconn (by omega) hst
    cases hk : stubKind G w u₀ with
    | internalPath =>
        exfalso
        have hinv := chain_invariants G hconn (by omega) hst
        have hkc := hinv.2.2.2.2.2.2; rw [hk] at hkc
        have hw'_hub := hkc.2.2.1
        rw [hhub_eq, Finset.mem_singleton] at hw'_hub
        exact hkc.2.2.2.1 hw'_hub
    | cycleEar =>
        refine ⟨(chainLen G w u₀ - 2) / 4, ?_, ?_⟩
        · rw [hcardC]; omega
        · have hcb := blockDelta_cycleEar_lt G hconn (by omega) hst hk
          dsimp only at hcb
          have he1 := (e1Excess_anti (by omega : 1 ≤ 3) hdw3).trans_lt e1Excess_three_lt
          linarith [hcb.1]
    | pendantPath =>
        have hpb := blockDelta_pendantPath_bounds G hconn (by omega) hst hk
        dsimp only at hpb
        by_cases hL6 : 6 ≤ chainLen G w u₀
        · refine ⟨(chainLen G w u₀ - 6) / 4, ?_, ?_⟩
          · rw [hcardC]; omega
          · have he1 := (e1Excess_anti (by omega : 1 ≤ 3) hdw3).trans_lt e1Excess_three_lt
            linarith [hpb.2.2.2.2.2.2 hL6, tailT5Excess_lt]
        · refine ⟨0, ?_, ?_⟩
          · rw [hcardC]; omega
          · simp only [Nat.cast_zero, mul_zero, neg_zero]
            by_cases hd3 : G.degree w = 3
            · linarith [hpb.1 hd3]
            · linarith [hpb.2.2.2.1 (by omega)]
  -- Choose `qCount` for each `C ∈ chainBlocks G`
  classical
  let qCount : Finset V → ℕ := fun C =>
    if h : C ∈ chainBlocks G then (hchain_ex C h).choose else 0
  have hq_card : ∀ C ∈ chainBlocks G, C.card ≤ 9 + 4 * qCount C := fun C hC => by
    dsimp only [qCount]; rw [dif_pos hC]; exact (hchain_ex C hC).choose_spec.1
  have hq_delta : ∀ C ∈ chainBlocks G, blockDelta G C ≤ -(fourBlockQ * (qCount C : ℝ)) := fun C hC => by
    dsimp only [qCount]; rw [dif_pos hC]; exact (hchain_ex C hC).choose_spec.2
  have hcb_card_le4 : (chainBlocks G).card ≤ 4 := by
    have hstub_card : (stubFinset G).card = (coreDeg2Neighbors G w).card := by
      unfold stubFinset
      rw [hhub_eq, Finset.singleton_biUnion,
        Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.snd h)]
    calc (chainBlocks G).card ≤ (stubFinset G).card := Finset.card_image_le
      _ = (coreDeg2Neighbors G w).card := hstub_card
      _ ≤ 4 := by omega
  have hsum_card := sum_card_canonical_partition G hconn (by omega) ⟨w, hw⟩
  rw [hhub_eq, Finset.sum_singleton] at hsum_card
  have hsum_ch_le : ∑ C ∈ chainBlocks G, C.card ≤
      9 * (chainBlocks G).card + 4 * ∑ C ∈ chainBlocks G, qCount C := by
    calc ∑ C ∈ chainBlocks G, C.card
        ≤ ∑ C ∈ chainBlocks G, (9 + 4 * qCount C) := Finset.sum_le_sum hq_card
      _ = 9 * (chainBlocks G).card + 4 * ∑ C ∈ chainBlocks G, qCount C := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm _ 9, ← Finset.mul_sum]
  have hq_sum_ge22 : 22 ≤ ∑ C ∈ chainBlocks G, qCount C := by omega
  -- Apply canonical block partition + Hansen–Pedersen
  let idx : Finset (V ⊕ Finset V) :=
    (hubFinset G).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (chainBlocks G).map ⟨Sum.inr, Sum.inr_injective⟩
  let blk : V ⊕ Finset V → Finset V := Sum.elim (hubBlock G) id
  have hhp := randicEnergy_sub_le_sum_blockDelta G idx blk
    (canonical_block_partition G hconn (by omega) ⟨w, hw⟩)
  have hdisj : Disjoint ((hubFinset G).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((chainBlocks G).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_map] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h⟩ := hx2
    exact Sum.inl_ne_inr h.symm
  have hsplit : ∑ j ∈ idx, blockDelta G (blk j) =
      blockDelta G (hubBlock G w) + ∑ C ∈ chainBlocks G, blockDelta G C := by
    dsimp only [idx]
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, hhub_eq, Finset.sum_singleton]
    rfl
  rw [hsplit] at hhp
  have hhub_ub := hubBlock_lt_upper_of_k_ge_one G hconn (by omega) hw hk1
  have hsum_delta : ∑ C ∈ chainBlocks G, blockDelta G C ≤
      -(fourBlockQ * ((∑ C ∈ chainBlocks G, qCount C : ℕ) : ℝ)) := by
    calc ∑ C ∈ chainBlocks G, blockDelta G C
        ≤ ∑ C ∈ chainBlocks G, -(fourBlockQ * (qCount C : ℝ)) := Finset.sum_le_sum hq_delta
      _ = -(fourBlockQ * ((∑ C ∈ chainBlocks G, qCount C : ℕ) : ℝ)) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Nat.cast_sum]
  have h22_r : (22 : ℝ) ≤ ((∑ C ∈ chainBlocks G, qCount C : ℕ) : ℝ) := by exact_mod_cast hq_sum_ge22
  have hq_prod : 22 * 0.096376 ≤ fourBlockQ * ((∑ C ∈ chainBlocks G, qCount C : ℕ) : ℝ) := by
    nlinarith [fourBlockQ_gt]
  unfold GFBConjectureStrict
  have hfloor := gfbRef_gt_floor (n := Fintype.card V) (by omega)
  have hfl_split : 4 + ((Fintype.card V : ℝ) - 6) / Real.sqrt 2 =
      (Fintype.card V : ℝ) / Real.sqrt 2 - (6 * (1 / Real.sqrt 2) - 4) := by ring
  linarith [inv_sqrt2_lt]

end ChemicalSingleHub

/-! ## 3. Main Theorem: Corollary 3.4(b) -/

section Corollary34b

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Corollary 3.4(b) (`gfbStrict_of_chemicalGraph`)**:
    Every connected chemical graph ($\Delta(G) \le 4$) of order $n \ge 130$ satisfies
    Conjecture 1.2 strictly (`GFBConjectureStrict G`). -/
theorem gfbStrict_of_chemicalGraph (hconn : G.Connected)
    (hchem : IsChemicalGraph G) (hn130 : 130 ≤ Fintype.card V) :
    GFBConjectureStrict G := by
  by_cases h0 : hubCount G = 0
  · unfold GFBConjectureStrict
    have hnohub : hubFinset G = ∅ := Finset.card_eq_zero.mp h0
    have hfloor := gfbRef_gt_floor (n := Fintype.card V) (by omega)
    rcases connected_no_hubs_iso_path_or_cycle G hconn (by omega) hnohub with h | h
    · obtain ⟨e⟩ := h
      rw [randicEnergy_iso e]
      exact (randicEnergy_pathGraph_lt_gfb_floor (by omega)).trans hfloor
    · obtain ⟨e⟩ := h
      rw [randicEnergy_iso e]
      exact (randicEnergy_cycleGraph_lt_gfb_floor (by omega)).trans hfloor
  · by_cases h1 : hubCount G = 1
    · exact gfbStrict_chemical_singleHub G hconn hchem hn130 h1
    · unfold GFBConjectureStrict
      have h2 : 2 ≤ hubCount G := by omega
      have hle := randicEnergy_chemical_multihub_le G hconn hchem h2
      have hfloor := gfbRef_gt_floor (n := Fintype.card V) (by omega)
      have hn130_r : (130 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn130
      have hdiv_ge : (130 : ℝ) / 530.70 ≤ (Fintype.card V : ℝ) / 530.70 :=
        div_le_div_of_nonneg_right hn130_r (by norm_num)
      have hfl_split : 4 + ((Fintype.card V : ℝ) - 6) / Real.sqrt 2 =
          (Fintype.card V : ℝ) / Real.sqrt 2 - (6 * (1 / Real.sqrt 2) - 4) := by ring
      linarith [inv_sqrt2_lt]

end Corollary34b

end RandicEnergy
