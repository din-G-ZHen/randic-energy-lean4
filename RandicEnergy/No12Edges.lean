import RandicEnergy.ChemicalGraphs

/-!
# Graphs Without $(1,2)$-Edges: Proof of Theorem 4.1 (Section 4)

This module completes the formalization of Section 4 of the paper by proving **Theorem 4.1**:
every connected simple graph $G$ of order $n \ge 4$ containing no $(1,2)$-edge (and in particular,
every connected graph of order $n \ge 4$ with minimum degree $\delta(G) \ge 2$) satisfies the
Gutman–Furtula–Bozkurt Conjecture strictly (`GFBConjectureStrict G`).

Structure:
1. Strict GFB for all cycles $C_n$ ($n \ge 4$) and all stars $K_{1, n-1}$ ($n \ge 4$).
2. Exact degree-variance identity $2 R_{-1}(G) = \frac{n}{2} - D$ (`two_mul_randicIndexMinusOne_eq_half_n_sub_deficit`)
   and sharp local deficit bounds (`deltaLoc_d3`, `deltaLoc_d_ge_four`).
3. Eigenvalue $\rho_1 = 1$ (`exists_eigenvalue_one`), kernel nullity lower bound
   $\eta = \sum_{w \in V_{\ge 3}} \max(0, s_w - 1)$ (`card_zero_eigenvalues_ge_nullity`),
   and the Cauchy–Schwarz / AM–GM trace-nullity bound (`randicEnergy_le_trace_nullity_bound`).
4. Lollipop graphs $L_{m, 1}$ ($m \ge 3$):
   - Exact rank-$2$ Ky Fan perturbation bound $\operatorname{RE}(L_{m,1}) \le \operatorname{RE}(C_m) + 2\sqrt{2(1/\sqrt{6}-1/2)^2 + 1/3}$
     (settling all $n \ge 26$ directly as in the paper),
   - Analytical Hansen–Pedersen proof of `GFBConjectureStrict (lollipopGraph m)` for **all** $m \ge 3$
     (covering $4 \le n \le 25$ and all $n \ge 4$ purely analytically with zero numerical certificates!).
5. Handshaking-lemma case elimination showing every no-$(1,2)$-edge connected graph with
   $\eta + 2D < 0.514719$ is isomorphic to $L_{n-1, 1}$, completing **Theorem 4.1**
   (`gfbStrict_of_hasNo12Edge` and `gfbStrict_of_minDegree_ge_two`).
-/

namespace RandicEnergy

set_option linter.unusedSectionVars false

open scoped Matrix BigOperators

/-! ## 1. Cycles $C_n$ ($n \ge 4$) and Stars $K_{1, n-1}$ ($n \ge 4$) -/

section CyclesAndStars

/-- Every cycle $C_n$ of order $n \ge 4$ satisfies Conjecture 1.2 strictly:
    $\operatorname{RE}(C_n) < \operatorname{gfbRef}(n)$. -/
theorem gfbStrict_cycleGraph {n : ℕ} (hn4 : 4 ≤ n) :
    randicEnergy (cycleGraph n) < gfbRef n := by
  by_cases hn8 : 8 ≤ n
  · -- For all $n \ge 8$: $2/\sin(\pi/n) \le 2n/\pi + 2x/(6-x^2) < 4 + (n-6)/\sqrt{2} < \operatorname{gfbRef}(n)$
    have hle := randicEnergy_cycleGraph_le_two_div_sin (by omega : 3 ≤ n)
    have hfloor := gfbRef_gt_floor hn4
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn8_r : (8 : ℝ) ≤ n := by exact_mod_cast hn8
    set x := Real.pi / (n : ℝ)
    have hx0 : 0 < x := by positivity
    have hx_hi : x < 0.39270 := by
      dsimp [x]; rw [div_lt_iff₀ hn_pos]; linarith [Real.pi_lt_d6]
    have hx6 : x ^ 2 < 6 := by nlinarith
    have htail := inv_sin_sub_inv_le hx0 hx6
    have htail_lt : x / (6 - x ^ 2) < 0.06720 := by
      rw [div_lt_iff₀ (by nlinarith)]; nlinarith
    have hinv_x : 1 / x = (n : ℝ) / Real.pi := by dsimp [x]; rw [one_div_div]
    have hpi_inv : 2 / Real.pi < 0.636620 := by
      rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d6]
    have h2n_pi : 2 * (n : ℝ) / Real.pi < 0.636620 * (n : ℝ) := by
      have : 2 * (n : ℝ) / Real.pi = (2 / Real.pi) * (n : ℝ) := by ring
      rw [this]; nlinarith
    have hn_rs2 : 0.707106 * (n : ℝ) < (n : ℝ) / Real.sqrt 2 := by
      have : (n : ℝ) / Real.sqrt 2 = (1 / Real.sqrt 2) * (n : ℝ) := by ring
      rw [this]; nlinarith [inv_sqrt2_gt]
    have h2sin : 2 / Real.sin x = 2 * (1 / Real.sin x) := by ring
    have h2n : 2 * ((n : ℝ) / Real.pi) = 2 * (n : ℝ) / Real.pi := by ring
    have hfl_split : 4 + ((n : ℝ) - 6) / Real.sqrt 2 =
        (n : ℝ) / Real.sqrt 2 + 4 - 6 * (1 / Real.sqrt 2) := by ring
    linarith [inv_sqrt2_lt]
  · interval_cases n
    · -- $n = 4$: $\operatorname{RE}(C_4) = 2 < 3 = \operatorname{gfbRef}(4)$
      rw [randicEnergy_cycleGraph_closed (by norm_num), gfbRef_four]
      norm_num
    · -- $n = 5$: $\operatorname{RE}(C_5) \le 2/\sin(\pi/5) < 3.408 < 2 + \sqrt{2} = \operatorname{gfbRef}(5)$
      have hle := randicEnergy_cycleGraph_le_two_div_sin (m := 5) (by norm_num)
      rw [gfbRef_odd (by decide : 5 % 2 = 1) (by norm_num)]
      set x := Real.pi / ((5 : ℕ) : ℝ)
      have hx0 : 0 < x := by dsimp [x]; positivity
      have hx_hi : x < 0.628319 := by
        dsimp [x]; linarith [Real.pi_lt_d6]
      have hx6 : x ^ 2 < 6 := by nlinarith
      have htail := inv_sin_sub_inv_le hx0 hx6
      have htail_lt : x / (6 - x ^ 2) < 0.11210 := by
        rw [div_lt_iff₀ (by nlinarith)]; nlinarith
      have hinv_x : 1 / x = 5 / Real.pi := by dsimp [x]; rw [one_div_div]
      have h5pi : 5 / Real.pi < 1.59155 := by
        rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d6]
      have h2sin : 2 / Real.sin x = 2 * (1 / Real.sin x) := by ring
      have h53 : (((5 : ℕ) : ℝ) - 3) / Real.sqrt 2 = 2 * (1 / Real.sqrt 2) := by push_cast; ring
      linarith [inv_sqrt2_gt]
    · -- $n = 6$: $\operatorname{RE}(C_6) \le 2/\sin(\pi/6) = 4 < \operatorname{gfbRef}(6)$
      have hle := randicEnergy_cycleGraph_le_two_div_sin (m := 6) (by norm_num)
      have hfl := gfbRef_even_gt (n := 6) (by decide) (by norm_num)
      push_cast at hle hfl
      rw [Real.sin_pi_div_six] at hle
      norm_num at hle hfl
      linarith
    · -- $n = 7$: $\operatorname{RE}(C_7) \le 2/\sin(\pi/7) < 4.62 < 2 + 4/\sqrt{2} = \operatorname{gfbRef}(7)$
      have hle := randicEnergy_cycleGraph_le_two_div_sin (m := 7) (by norm_num)
      rw [gfbRef_odd (by decide : 7 % 2 = 1) (by norm_num)]
      set x := Real.pi / ((7 : ℕ) : ℝ)
      have hx0 : 0 < x := by dsimp [x]; positivity
      have hx_hi : x < 0.44880 := by
        dsimp [x]; linarith [Real.pi_lt_d6]
      have hx6 : x ^ 2 < 6 := by nlinarith
      have htail := inv_sin_sub_inv_le hx0 hx6
      have htail_lt : x / (6 - x ^ 2) < 0.07750 := by
        rw [div_lt_iff₀ (by nlinarith)]; nlinarith
      have hinv_x : 1 / x = 7 / Real.pi := by dsimp [x]; rw [one_div_div]
      have h7pi : 7 / Real.pi < 2.22817 := by
        rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d6]
      have h2sin : 2 / Real.sin x = 2 * (1 / Real.sin x) := by ring
      have h73 : (((7 : ℕ) : ℝ) - 3) / Real.sqrt 2 = 4 * (1 / Real.sqrt 2) := by push_cast; ring
      linarith [inv_sqrt2_gt]

/-- If a connected graph $G$ of order $n \ge 4$ has a hub $w$ whose neighbors are all direct leaves
    (so $G \cong K_{1, n-1}$), then $\operatorname{RE}(G) = 2 < \operatorname{gfbRef}(n)$. -/
lemma gfbStrict_of_all_directLeaves {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hn4 : 4 ≤ Fintype.card V)
    {w : V} (hw : w ∈ hubFinset G) (hs : (directLeaves G w).card = G.degree w) :
    GFBConjectureStrict G := by
  have hdeg_split := degree_eq_p_add_s_add_k G w
  have hp0 : (pendantP2Mids G w).card = 0 := by omega
  have hk0 : (coreNeighbors G w).card = 0 := by omega
  have hcore_empty : coreNeighbors G w = ∅ := Finset.card_eq_zero.mp hk0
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
          rw [hcore_empty] at hcore; exact Finset.not_mem_empty _ hcore
    · exact hubBlock_adj_closed_away_from_hub G hw hu huw huv
  have huniv : hubBlock G w = Finset.univ :=
    finset_eq_univ_of_adj_closed G hconn ⟨w, by simp [hubBlock]⟩ hclosed
  have hcard_n : Fintype.card V = 1 + (directLeaves G w).card := by
    simp [← Finset.card_univ, ← huniv, card_hubBlock G hw, hp0]
  have hc0 : hubCoreParam G w = 0 := by unfold hubCoreParam; rw [hcore_empty]; simp
  have hex := blockDelta_hubBlock_eq G hw
  dsimp only at hex
  rw [huniv, blockDelta_univ, hc0, if_neg (by omega : ¬1 ≤ (pendantP2Mids G w).card)] at hex
  have hdw3 : 3 ≤ G.degree w := (mem_hubFinset_iff G w).mp hw
  have hd_pos : (0 : ℝ) < G.degree w := by exact_mod_cast (by omega : 0 < G.degree w)
  have hs_div : ((directLeaves G w).card : ℝ) / (G.degree w : ℝ) = 1 := by
    rw [hs, div_self hd_pos.ne']
  rw [hs_div] at hex
  have hre2 : randicEnergy G = 2 := by
    have hn_r : (Fintype.card V : ℝ) = 1 + ((directLeaves G w).card : ℝ) := by exact_mod_cast hcard_n
    rw [hn_r] at hex; norm_num at hex; linarith
  unfold GFBConjectureStrict
  rw [hre2]
  have hfloor := gfbRef_gt_floor hn4
  have hn4_r : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn4
  have hfl_lb : (2 : ℝ) < 4 + ((Fintype.card V : ℝ) - 6) / Real.sqrt 2 := by
    have hsplit : 4 + ((Fintype.card V : ℝ) - 6) / Real.sqrt 2 =
        4 + ((Fintype.card V : ℝ) - 6) * (1 / Real.sqrt 2) := by ring
    rw [hsplit]
    have h1 : (-2 : ℝ) * (1 / Real.sqrt 2) ≤ ((Fintype.card V : ℝ) - 6) * (1 / Real.sqrt 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [inv_sqrt2_lt]
  linarith

end CyclesAndStars

/-! ## 2. Exact Degree-Variance Identity $2 R_{-1}(G) = \frac{n}{2} - D$ -/

section DegreeVariance

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Local hub deficit $\delta_{\mathrm{loc}}(d, s) = \frac{1+s}{2} - \frac{1}{d} - s(\frac{2}{d} - \frac{1}{d^2})$. -/
noncomputable def deltaLoc (d s : ℕ) : ℝ :=
  (1 + (s : ℝ)) / 2 - 1 / (d : ℝ) - (s : ℝ) * (2 / (d : ℝ) - 1 / ((d : ℝ) ^ 2))

lemma deltaLoc_d3_s0 : deltaLoc 3 0 = 1 / 6 := by unfold deltaLoc; norm_num
lemma deltaLoc_d3_s1 : deltaLoc 3 1 = 1 / 9 := by unfold deltaLoc; norm_num
lemma deltaLoc_d3_s2 : deltaLoc 3 2 = 1 / 18 := by unfold deltaLoc; norm_num

lemma deltaLoc_ge_of_d_ge_four {d s : ℕ} (hd4 : 4 ≤ d) :
    1 / 4 + (s : ℝ) / 16 ≤ deltaLoc d s := by
  unfold deltaLoc
  have hd_r : (4 : ℝ) ≤ d := by exact_mod_cast hd4
  have hd_pos : (0 : ℝ) < d := by linarith
  have h1 : 1 / (4 : ℝ) ≤ 1 / 2 - 1 / (d : ℝ) := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hd_r
    linarith
  have h2 : 1 / (16 : ℝ) ≤ 1 / 2 - 2 / (d : ℝ) + 1 / ((d : ℝ) ^ 2) := by
    have hmul : 0 ≤ ((d : ℝ) - 4) * (7 * (d : ℝ) - 4) := by nlinarith
    have hid : (1 / 2 - 2 / (d : ℝ) + 1 / ((d : ℝ) ^ 2) - 1 / 16) * (16 * (d : ℝ) ^ 2) =
        ((d : ℝ) - 4) * (7 * (d : ℝ) - 4) := by field_simp [hd_pos.ne']; ring
    have hpos : (0 : ℝ) < 16 * (d : ℝ) ^ 2 := by positivity
    nlinarith
  have hs_nn : (0 : ℝ) ≤ s := by positivity
  nlinarith

lemma deltaLoc_nonneg {d s : ℕ} (hd3 : 3 ≤ d) (hs : s < d) : 0 ≤ deltaLoc d s := by
  by_cases hd4 : 4 ≤ d
  · have := deltaLoc_ge_of_d_ge_four (s := s) hd4
    have hs_nn : (0 : ℝ) ≤ s := by positivity
    linarith
  · have hd3_eq : d = 3 := by omega
    subst hd3_eq
    interval_cases s
    · rw [deltaLoc_d3_s0]; norm_num
    · rw [deltaLoc_d3_s1]; norm_num
    · rw [deltaLoc_d3_s2]; norm_num

/-- Non-leaf edge variance term $\sum_{uv \in E, u,v \notin V_1} (\frac{1}{d_u} - \frac{1}{d_v})^2$. -/
noncomputable def nonLeafEdgeVar : ℝ :=
  (1 / 2 : ℝ) * ∑ u ∈ Finset.univ.filter (fun v => 2 ≤ G.degree v),
    ∑ v ∈ (G.neighborFinset u).filter (fun v => 2 ≤ G.degree v),
      (1 / (G.degree u : ℝ) - 1 / (G.degree v : ℝ)) ^ 2

lemma nonLeafEdgeVar_nonneg : 0 ≤ nonLeafEdgeVar G := by
  unfold nonLeafEdgeVar
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Total degree-variance deficit $D = \sum_{w \in V_{\ge 3}} \delta_{\mathrm{loc}}(w) + \text{nonLeafEdgeVar}(G)$. -/
noncomputable def degVarDeficit : ℝ :=
  (∑ w ∈ hubFinset G, deltaLoc (G.degree w) (directLeaves G w).card) + nonLeafEdgeVar G

/-- **Equation (4.1)**: Universal degree-variance identity for any graph with $\delta(G) \ge 1$:
    $$2 R_{-1}(G) = \sum_{v \in V} \frac{1}{d_v} - \frac{1}{2} \sum_{u \in V} \sum_{v \in N(u)}
      \left(\frac{1}{d_u} - \frac{1}{d_v}\right)^2.$$ -/
theorem two_mul_randicIndexMinusOne_eq_degVar (hpos : ∀ v : V, 1 ≤ G.degree v) :
    2 * randicIndexMinusOne G =
      (∑ v : V, 1 / (G.degree v : ℝ)) -
        (1 / 2 : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u,
          (1 / (G.degree u : ℝ) - 1 / (G.degree v : ℝ)) ^ 2 := by
  have h1 : ∑ u : V, ∑ v ∈ G.neighborFinset u, (1 / (G.degree u : ℝ)) ^ 2 =
      ∑ u : V, 1 / (G.degree u : ℝ) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    have hdu : (G.degree u : ℝ) ≠ 0 := by exact_mod_cast (by have := hpos u; omega : G.degree u ≠ 0)
    field_simp [hdu]; ring
  have h2 : ∑ u : V, ∑ v ∈ G.neighborFinset u, (1 / (G.degree v : ℝ)) ^ 2 =
      ∑ v : V, 1 / (G.degree v : ℝ) := by
    have hswap : ∑ u : V, ∑ v ∈ G.neighborFinset u, (1 / (G.degree v : ℝ)) ^ 2 =
        ∑ u : V, ∑ v : V, if G.Adj u v then (1 / (G.degree v : ℝ)) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp [mem_nb]
    rw [hswap, Finset.sum_comm]
    have hsym : ∑ v : V, ∑ u : V, (if G.Adj u v then (1 / (G.degree v : ℝ)) ^ 2 else 0) =
        ∑ v : V, ∑ u ∈ G.neighborFinset v, (1 / (G.degree v : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp [mem_nb, G.adj_comm]
    rw [hsym]; exact h1
  have hcross : ∑ u : V, ∑ v ∈ G.neighborFinset u,
      (2 * (1 / (G.degree u : ℝ)) * (1 / (G.degree v : ℝ))) = 4 * randicIndexMinusOne G := by
    unfold randicIndexMinusOne
    have h4 : (4 : ℝ) * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        if G.Adj u v then 1 / ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0) =
        ∑ u : V, ∑ v : V, if G.Adj u v then 2 * (1 / (G.degree u : ℝ)) * (1 / (G.degree v : ℝ)) else 0 := by
      rw [← mul_assoc, (by norm_num : (4 : ℝ) * (1 / 2) = 2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    rw [h4]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp [mem_nb]
  have hexp : ∑ u : V, ∑ v ∈ G.neighborFinset u,
      (1 / (G.degree u : ℝ) - 1 / (G.degree v : ℝ)) ^ 2 =
      (∑ u : V, ∑ v ∈ G.neighborFinset u, (1 / (G.degree u : ℝ)) ^ 2) -
      (∑ u : V, ∑ v ∈ G.neighborFinset u, (2 * (1 / (G.degree u : ℝ)) * (1 / (G.degree v : ℝ)))) +
      (∑ u : V, ∑ v ∈ G.neighborFinset u, (1 / (G.degree v : ℝ)) ^ 2) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [hexp, h1, h2, hcross]; ring

/-- Every leaf in a connected no-$(1,2)$-edge graph of order $n \ge 4$ has its unique neighbor in
    $V_{\ge 3}(G)$. -/
lemma leaf_unique_hub_of_hasNo12Edge (hconn : G.Connected) (hn4 : 4 ≤ Fintype.card V)
    (hno12 : HasNo12Edge G) {u : V} (hdu : G.degree u = 1) :
    ∃! w : V, w ∈ hubFinset G ∧ u ∈ directLeaves G w := by
  obtain ⟨w, huw, huniq⟩ := existsUnique_adj_of_degree_eq_one G hdu
  have hdw_pos := degree_pos_of_connected G hconn (by omega) w
  have hdw_ne1 : G.degree w ≠ 1 := by
    intro hdw1
    have hclosed : ∀ x ∈ ({u, w} : Finset V), ∀ y, G.Adj x y → y ∈ ({u, w} : Finset V) := by
      intro x hx y hxy
      rw [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inr (huniq y hxy)
      · have huniq_w := existsUnique_adj_of_degree_eq_one G hdw1
        exact Or.inl (huniq_w.unique hxy huw.symm)
    have huniv := finset_eq_univ_of_adj_closed G hconn ⟨u, by simp⟩ hclosed
    have hle2 : Fintype.card V ≤ 2 := by
      rw [← Finset.card_univ, ← huniv]; exact Finset.card_le_two
    omega
  have hdw_ne2 : G.degree w ≠ 2 := fun hdw2 => hno12 u w huw ⟨hdu, hdw2⟩
  have hw_hub : w ∈ hubFinset G := (mem_hubFinset_iff G w).mpr (by omega)
  have hu_dl : u ∈ directLeaves G w := (mem_directLeaves_iff G w u).mpr ⟨huw.symm, hdu⟩
  refine ⟨w, ⟨hw_hub, hu_dl⟩, ?_⟩
  rintro w' ⟨_, hu_dl'⟩
  exact huniq w' ((mem_directLeaves_iff G w' u).mp hu_dl').1.symm

/-- Direct leaves of distinct hubs are pairwise disjoint. -/
lemma directLeaves_disjoint {w₁ w₂ : V} (hne : w₁ ≠ w₂) :
    Disjoint (directLeaves G w₁) (directLeaves G w₂) := by
  rw [Finset.disjoint_left]; intro u h1 h2
  have hs1 := (mem_directLeaves_iff G w₁ u).mp h1
  have hs2 := (mem_directLeaves_iff G w₂ u).mp h2
  have huniq := existsUnique_adj_of_degree_eq_one G hs1.2
  exact hne (huniq.unique hs1.1.symm hs2.1.symm)

/-- **Rewritten degree-variance identity**: for any connected no-$(1,2)$-edge graph of order $n \ge 4$,
    $$2 R_{-1}(G) = \frac{n}{2} - D.$$ -/
theorem two_mul_randicIndexMinusOne_eq_half_n_sub_deficit
    (hconn : G.Connected) (hn4 : 4 ≤ Fintype.card V) (hno12 : HasNo12Edge G) :
    2 * randicIndexMinusOne G = (Fintype.card V : ℝ) / 2 - degVarDeficit G := by
  have hpos : ∀ v : V, 1 ≤ G.degree v := fun v => degree_pos_of_connected G hconn (by omega) v
  rw [two_mul_randicIndexMinusOne_eq_degVar G hpos]
  let V1 : Finset V := Finset.univ.filter fun v => G.degree v = 1
  let V2 : Finset V := Finset.univ.filter fun v => G.degree v = 2
  let Vge2 : Finset V := Finset.univ.filter fun v => 2 ≤ G.degree v
  have hV1_biUnion : V1 = (hubFinset G).biUnion (directLeaves G) := by
    ext u; simp only [V1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hdu
      obtain ⟨w, hw, _⟩ := leaf_unique_hub_of_hasNo12Edge G hconn hn4 hno12 hdu
      exact ⟨w, hw⟩
    · rintro ⟨w, _, hu⟩; exact ((mem_directLeaves_iff G w u).mp hu).2
  have hV1_disj : (hubFinset G : Set V).PairwiseDisjoint (directLeaves G) := fun w₁ _ w₂ _ hne =>
    directLeaves_disjoint G hne
  have hV1_card : V1.card = ∑ w ∈ hubFinset G, (directLeaves G w).card := by
    rw [hV1_biUnion, Finset.card_biUnion hV1_disj]
  -- Partition `Finset.univ = V1 ∪ V2 ∪ hubFinset G`
  have hdisj12 : Disjoint V1 V2 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [V1, V2, Finset.mem_filter] at h1 h2; omega
  have hdisj12_hub : Disjoint (V1 ∪ V2) (hubFinset G) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [V1, V2, hubFinset, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h | h <;> omega
  have huniv_part : (Finset.univ : Finset V) = V1 ∪ V2 ∪ hubFinset G := by
    ext u; simp only [Finset.mem_univ, Finset.mem_union, V1, V2, hubFinset, Finset.mem_filter,
      true_and, true_iff]
    have := hpos u; omega
  have hcard_part : Fintype.card V = V1.card + V2.card + (hubFinset G).card := by
    rw [← Finset.card_univ, huniv_part, Finset.card_union_of_disjoint hdisj12_hub,
      Finset.card_union_of_disjoint hdisj12]
  -- Sum of `1 / d_v` over `Finset.univ`
  have hsum_inv : ∑ v : V, (1 / (G.degree v : ℝ)) =
      (V1.card : ℝ) + (V2.card : ℝ) / 2 + ∑ w ∈ hubFinset G, (1 / (G.degree w : ℝ)) := by
    change ∑ v ∈ (Finset.univ : Finset V), (1 / (G.degree v : ℝ)) = _
    rw [huniv_part, Finset.sum_union hdisj12_hub, Finset.sum_union hdisj12]
    have hs1 : ∑ v ∈ V1, (1 / (G.degree v : ℝ)) = (V1.card : ℝ) := by
      have ht : ∀ v ∈ V1, (1 / (G.degree v : ℝ)) = 1 := fun v hv => by
        rw [(Finset.mem_filter.mp hv).2]; norm_num
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hs2 : ∑ v ∈ V2, (1 / (G.degree v : ℝ)) = (V2.card : ℝ) / 2 := by
      have ht : ∀ v ∈ V2, (1 / (G.degree v : ℝ)) = 1 / 2 := fun v hv => by
        rw [(Finset.mem_filter.mp hv).2]; norm_num
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hs1, hs2]
  -- Split the edge variance double sum into `V1`-incident edges and `Vge2 × Vge2` edges
  have hdisj_1_ge2 : Disjoint V1 Vge2 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [V1, Vge2, Finset.mem_filter] at h1 h2; omega
  have huniv_1_ge2 : (Finset.univ : Finset V) = V1 ∪ Vge2 := by
    ext u; simp only [Finset.mem_univ, Finset.mem_union, V1, Vge2, Finset.mem_filter, true_and, true_iff]
    have := hpos u; omega
  have hedge_V1_left : ∑ u ∈ V1, ∑ v ∈ G.neighborFinset u,
      (1 / (G.degree u : ℝ) - 1 / (G.degree v : ℝ)) ^ 2 =
      ∑ w ∈ hubFinset G, ((directLeaves G w).card : ℝ) * (1 - 1 / (G.degree w : ℝ)) ^ 2 := by
    rw [hV1_biUnion, Finset.sum_biUnion hV1_disj]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hterm : ∀ u ∈ directLeaves G w,
        (∑ v ∈ G.neighborFinset u, (1 / (G.degree u : ℝ) - 1 / (G.degree v : ℝ)) ^ 2) =
          (1 - 1 / (G.degree w : ℝ)) ^ 2 := by
      intro u hu
      have hsp := (mem_directLeaves_iff G w u).mp hu
      have hnb : G.neighborFinset u = {w} := by
        have huniq := existsUnique_adj_of_degree_eq_one G hsp.2
        ext v; rw [mem_nb, Finset.mem_singleton]
        exact ⟨fun h => huniq.unique h hsp.1.symm, fun h => h ▸ hsp.1.symm⟩
      rw [hnb, Finset.sum_singleton, hsp.2]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hedge_V1_right : ∑ u ∈ Vge2, ∑ v ∈ (G.neighborFinset u).filter (fun v => G.degree v = 1),
      (1 / (G.degree u : ℝ) - 1 / (G.degree v : ℝ)) ^ 2 =
      ∑ w ∈ hubFinset G, ((directLeaves G w).card : ℝ) * (1 - 1 / (G.degree w : ℝ)) ^ 2 := by
    have hVge2_eq : Vge2 = V2 ∪ hubFinset G := by
      ext u; simp only [Vge2, V2, hubFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj2h : Disjoint V2 (hubFinset G) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [V2, hubFinset, Finset.mem_filter] at h1 h2; omega
    rw [hVge2_eq, Finset.sum_union hdisj2h]
    have hV2_zero : ∑ u ∈ V2, ∑ v ∈ (G.neighborFinset u).filter (fun v => G.degree v = 1),
        (1 / (G.degree u : ℝ) - 1 / (G.degree v : ℝ)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
      exfalso
      have hdu2 : G.degree u = 2 := (Finset.mem_filter.mp hu).2
      have hdv1 : G.degree v = 1 := (Finset.mem_filter.mp hv).2
      have hadj : G.Adj v u := (mem_nb.mp (Finset.mem_filter.mp hv).1).symm
      exact hno12 v u hadj ⟨hdv1, hdu2⟩
    rw [hV2_zero, zero_add]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hfil : (G.neighborFinset w).filter (fun v => G.degree v = 1) = directLeaves G w := rfl
    rw [hfil]
    have hterm : ∀ v ∈ directLeaves G w,
        (1 / (G.degree w : ℝ) - 1 / (G.degree v : ℝ)) ^ 2 = (1 - 1 / (G.degree w : ℝ)) ^ 2 := by
      intro v hv
      rw [((mem_directLeaves_iff G w v).mp hv).2]; norm_num; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hdouble_split : ∑ u : V, ∑ v ∈ G.neighborFinset u,
      (1 / (G.degree u : ℝ) - 1 / (G.degree v : ℝ)) ^ 2 =
      2 * (∑ w ∈ hubFinset G, ((directLeaves G w).card : ℝ) * (1 - 1 / (G.degree w : ℝ)) ^ 2) +
        2 * nonLeafEdgeVar G := by
    change ∑ u ∈ (Finset.univ : Finset V), _ = _
    rw [huniv_1_ge2, Finset.sum_union hdisj_1_ge2, hedge_V1_left]
    have hge2_split : ∑ u ∈ Vge2, ∑ v ∈ G.neighborFinset u,
        (1 / (G.degree u : ℝ) - 1 / (G.degree v : ℝ)) ^ 2 =
        (∑ u ∈ Vge2, ∑ v ∈ (G.neighborFinset u).filter (fun v => G.degree v = 1),
          (1 / (G.degree u : ℝ) - 1 / (G.degree v : ℝ)) ^ 2) +
        (∑ u ∈ Vge2, ∑ v ∈ (G.neighborFinset u).filter (fun v => 2 ≤ G.degree v),
          (1 / (G.degree u : ℝ) - 1 / (G.degree v : ℝ)) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hpart_nb : G.neighborFinset u =
          (G.neighborFinset u).filter (fun v => G.degree v = 1) ∪
          (G.neighborFinset u).filter (fun v => 2 ≤ G.degree v) := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter]
        have := hpos v
        by_cases hv : v ∈ G.neighborFinset u
        · simp [hv]; omega
        · simp [hv]
      have hdisj_nb : Disjoint ((G.neighborFinset u).filter (fun v => G.degree v = 1))
          ((G.neighborFinset u).filter (fun v => 2 ≤ G.degree v)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
      conv_lhs => rw [hpart_nb]
      exact Finset.sum_union hdisj_nb
    rw [hge2_split, hedge_V1_right]
    unfold nonLeafEdgeVar
    ring
  rw [hsum_inv, hdouble_split]
  unfold degVarDeficit
  have hcard_r : (Fintype.card V : ℝ) = (V1.card : ℝ) + (V2.card : ℝ) + ((hubFinset G).card : ℝ) := by
    exact_mod_cast hcard_part
  have hV1_r : (V1.card : ℝ) = ∑ w ∈ hubFinset G, ((directLeaves G w).card : ℝ) := by
    exact_mod_cast hV1_card
  have hhub_sum : ∑ w ∈ hubFinset G, deltaLoc (G.degree w) (directLeaves G w).card =
      ((hubFinset G).card : ℝ) / 2 + (V1.card : ℝ) / 2 -
        (∑ w ∈ hubFinset G, 1 / (G.degree w : ℝ)) - (V1.card : ℝ) +
        (∑ w ∈ hubFinset G, ((directLeaves G w).card : ℝ) * (1 - 1 / (G.degree w : ℝ)) ^ 2) := by
    have hrhs : ((hubFinset G).card : ℝ) / 2 + (V1.card : ℝ) / 2 -
        (∑ w ∈ hubFinset G, 1 / (G.degree w : ℝ)) - (V1.card : ℝ) +
        (∑ w ∈ hubFinset G, ((directLeaves G w).card : ℝ) * (1 - 1 / (G.degree w : ℝ)) ^ 2) =
        ∑ w ∈ hubFinset G, (1 / 2 + ((directLeaves G w).card : ℝ) / 2 -
          1 / (G.degree w : ℝ) - ((directLeaves G w).card : ℝ) +
          ((directLeaves G w).card : ℝ) * (1 - 1 / (G.degree w : ℝ)) ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.sum_div, hV1_r]
      ring
    rw [hrhs]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold deltaLoc; ring
  linarith

end DegreeVariance

/-! ## 3. Eigenvalue $1$, Kernel Nullity $\eta$, and Cauchy–Schwarz / AM–GM Bound -/

section SpectralNullity

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Nullity lower bound $\eta(G) = \sum_{w \in V_{\ge 3}} \max(0, s_w - 1)$. -/
def leafNullity : ℕ :=
  ∑ w ∈ hubFinset G, ((directLeaves G w).card - 1)

/-- Every connected graph of order $n \ge 2$ has $1$ as an eigenvalue of $R(G)$. -/
lemma exists_eigenvalue_one (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ i₀ : V, (randicMatrix_isHermitian G).eigenvalues i₀ = 1 := by
  let hR := randicMatrix_isHermitian G
  let U : Matrix V V ℝ := hR.eigenvectorUnitary
  have hU_mul : U * Uᵀ = 1 := unitary_mul_transpose_self hR.eigenvectorUnitary
  have hU_star : Uᵀ * U = 1 := unitary_transpose_mul_self hR.eigenvectorUnitary
  have hspec : randicMatrix G = U * Matrix.diagonal hR.eigenvalues * Uᵀ := by
    have h := hR.spectral_theorem
    rw [real_star_eq_transpose] at h
    simpa using h
  let x : V → ℝ := fun v => Real.sqrt (G.degree v : ℝ)
  have hRx : randicMatrix G *ᵥ x = x := by
    ext u
    simp only [Matrix.mulVec, dotProduct, randicMatrix, x]
    have hdu_pos : (0 : ℝ) < G.degree u := by
      exact_mod_cast degree_pos_of_connected G hconn hn u
    have hsum : ∑ v : V, (if G.Adj u v then 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0) *
        Real.sqrt (G.degree v : ℝ) = ∑ v ∈ G.neighborFinset u, (1 / Real.sqrt (G.degree u : ℝ)) := by
      have hfil : Finset.univ.filter (fun v => G.Adj u v) = G.neighborFinset u := by
        ext v; simp [mem_nb]
      have hrew : ∑ v : V, (if G.Adj u v then 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0) *
          Real.sqrt (G.degree v : ℝ) =
          ∑ v : V, if G.Adj u v then 1 / Real.sqrt (G.degree u : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with huv
        · have hdv_pos : (0 : ℝ) < G.degree v := by
            exact_mod_cast degree_pos_of_connected G hconn hn v
          rw [Real.sqrt_mul hdu_pos.le]
          have hsqv : Real.sqrt (G.degree v : ℝ) ≠ 0 := by positivity
          field_simp [hsqv]; ring
        · ring
      rw [hrew, ← Finset.sum_filter, hfil]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    have hsqu : Real.sqrt (G.degree u : ℝ) ≠ 0 := by positivity
    rw [mul_one_div, div_eq_iff hsqu, Real.mul_self_sqrt hdu_pos.le]
  let y : V → ℝ := Uᵀ *ᵥ x
  have hy_eig : ∀ i : V, hR.eigenvalues i * y i = y i := by
    intro i
    have hdiag : Matrix.diagonal hR.eigenvalues *ᵥ y = y := by
      calc Matrix.diagonal hR.eigenvalues *ᵥ (Uᵀ *ᵥ x)
          = (Uᵀ * (U * Matrix.diagonal hR.eigenvalues * Uᵀ)) *ᵥ x := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_star, Matrix.one_mul,
                Matrix.mulVec_mulVec]
        _ = Uᵀ *ᵥ (randicMatrix G *ᵥ x) := by rw [← hspec, ← Matrix.mulVec_mulVec]
        _ = Uᵀ *ᵥ x := by rw [hRx]
    simpa [Matrix.mulVec_diagonal] using congr_fun hdiag i
  have hne : ∃ i₀ : V, y i₀ ≠ 0 := by
    apply Classical.byContradiction; intro hall; push_neg at hall
    have hy0 : y = 0 := funext hall
    have hx0 : x = 0 := by
      calc x = (U * Uᵀ) *ᵥ x := by rw [hU_mul, Matrix.one_mulVec]
        _ = U *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    obtain ⟨u₀⟩ := hconn.nonempty
    have hdu := degree_pos_of_connected G hconn hn u₀
    have hx_pos : 0 < x u₀ := Real.sqrt_pos.mpr (by exact_mod_cast hdu)
    have : x u₀ = 0 := congr_fun hx0 u₀
    linarith
  obtain ⟨i₀, hi₀⟩ := hne
  exact ⟨i₀, mul_right_cancel₀ hi₀ (by linarith [hy_eig i₀] : hR.eigenvalues i₀ * y i₀ = 1 * y i₀)⟩

/-- At least $\eta(G) = \sum_{w \in V_{\ge 3}} \max(0, s_w - 1)$ eigenvalues of $R(G)$ are $0$. -/
lemma card_zero_eigenvalues_ge_nullity :
    leafNullity G ≤
      (Finset.univ.filter fun i : V => (randicMatrix_isHermitian G).eigenvalues i = 0).card := by
  classical
  let hR := randicMatrix_isHermitian G
  let U : Matrix V V ℝ := hR.eigenvectorUnitary
  have hU_mul : U * Uᵀ = 1 := unitary_mul_transpose_self hR.eigenvectorUnitary
  have hU_star : Uᵀ * U = 1 := unitary_transpose_mul_self hR.eigenvectorUnitary
  have hspec : randicMatrix G = U * Matrix.diagonal hR.eigenvalues * Uᵀ := by
    have h := hR.spectral_theorem
    rw [real_star_eq_transpose] at h
    simpa using h
  -- For each `w ∈ hubFinset G` with `(directLeaves G w).Nonempty`, pick a base leaf `baseLeaf w`
  let baseLeaf : ∀ w : V, (directLeaves G w).Nonempty → V := fun w hne => hne.choose
  let remLeaves : V → Finset V := fun w =>
    if h : (directLeaves G w).Nonempty then (directLeaves G w).erase (baseLeaf w h) else ∅
  have hrem_card : ∀ w : V, (remLeaves w).card = (directLeaves G w).card - 1 := by
    intro w; dsimp only [remLeaves]
    split_ifs with h
    · exact Finset.card_erase_of_mem h.choose_spec
    · have h0 : (directLeaves G w).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
      simp [h0]
  let J : Finset (V × V) :=
    (hubFinset G).biUnion fun w => (remLeaves w).image fun l => (w, l)
  have hJ_card : J.card = leafNullity G := by
    unfold leafNullity
    dsimp only [J]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => congr_arg Prod.snd h), hrem_card]
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      rw [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, heq⟩ := hp2
      exact hne (congr_arg Prod.fst heq).symm
  -- For each `p = (w, l) ∈ J`, define `kerVec p := e_l - e_{baseLeaf w}`
  let kerVec : (p : {p : V × V // p ∈ J}) → (V → ℝ) := fun p =>
    let w := p.val.1
    let l := p.val.2
    if h : (directLeaves G w).Nonempty then
      (Pi.single l (1 : ℝ) : V → ℝ) - (Pi.single (baseLeaf w h) (1 : ℝ) : V → ℝ)
    else 0
  have hmem_J : ∀ p : {p : V × V // p ∈ J},
      p.val.1 ∈ hubFinset G ∧ ∃ hne : (directLeaves G p.val.1).Nonempty,
        p.val.2 ∈ directLeaves G p.val.1 ∧ p.val.2 ≠ baseLeaf p.val.1 hne := by
    intro ⟨⟨w, l⟩, hp⟩
    dsimp only [J] at hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨w', hw', hmem⟩ := hp
    rw [Finset.mem_image] at hmem
    obtain ⟨l', hl', heq⟩ := hmem
    have hw_eq : w' = w := congr_arg Prod.fst heq
    have hl_eq : l' = l := congr_arg Prod.snd heq
    subst hw_eq; subst hl_eq
    dsimp only [remLeaves] at hl'
    split_ifs at hl' with hne
    · rw [Finset.mem_erase] at hl'
      exact ⟨hw', hne, hl'.2, hl'.1⟩
    · exact absurd hl' (Finset.not_mem_empty _)
  -- Each `kerVec p` lies in `ker (randicMatrix G)`
  have hker : ∀ p : {p : V × V // p ∈ J}, randicMatrix G *ᵥ kerVec p = 0 := by
    intro p
    obtain ⟨_, hne, hl_dl, _⟩ := hmem_J p
    set w := p.val.1
    set l := p.val.2
    set l₀ := baseLeaf w hne
    have hl₀_dl : l₀ ∈ directLeaves G w := hne.choose_spec
    have hsp_l := (mem_directLeaves_iff G w l).mp hl_dl
    have hsp_l₀ := (mem_directLeaves_iff G w l₀).mp hl₀_dl
    have hker_eq : kerVec p = Pi.single l (1 : ℝ) - Pi.single l₀ (1 : ℝ) := by
      dsimp only [kerVec]; rw [dif_pos hne]
    rw [hker_eq]
    ext u
    simp only [Matrix.mulVec_sub, Matrix.mulVec_single_one, Pi.sub_apply, Pi.zero_apply]
    change randicMatrix G u l - randicMatrix G u l₀ = 0
    by_cases huw : u = w
    · subst huw
      unfold randicMatrix
      rw [if_pos hsp_l.1, if_pos hsp_l₀.1, hsp_l.2, hsp_l₀.2, sub_self]
    · have h1 : ¬G.Adj u l := fun hadj =>
        huw ((existsUnique_adj_of_degree_eq_one G hsp_l.2).unique hadj.symm hsp_l.1.symm)
      have h2 : ¬G.Adj u l₀ := fun hadj =>
        huw ((existsUnique_adj_of_degree_eq_one G hsp_l₀.2).unique hadj.symm hsp_l₀.1.symm)
      unfold randicMatrix
      rw [if_neg h1, if_neg h2, sub_self]
  -- `kerVec` is linearly independent over `ℝ`
  have hli_ker : LinearIndependent ℝ kerVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p₀
    obtain ⟨_, hne₀, hl₀_dl, hl₀_ne⟩ := hmem_J p₀
    have heval := congr_fun hc p₀.val.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    have hsingle : ∑ p : {p : V × V // p ∈ J}, c p * kerVec p p₀.val.2 = c p₀ := by
      rw [Finset.sum_eq_single p₀]
      · have hker_eq : kerVec p₀ = Pi.single p₀.val.2 (1 : ℝ) - Pi.single (baseLeaf p₀.val.1 hne₀) (1 : ℝ) := by
          dsimp only [kerVec]; rw [dif_pos hne₀]
        rw [hker_eq, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hl₀_ne]; ring
      · intro p _ hpne
        obtain ⟨_, hne, hl_dl, _⟩ := hmem_J p
        have hker_eq : kerVec p = Pi.single p.val.2 (1 : ℝ) - Pi.single (baseLeaf p.val.1 hne) (1 : ℝ) := by
          dsimp only [kerVec]; rw [dif_pos hne]
        rw [hker_eq, Pi.sub_apply]
        have hne1 : p₀.val.2 ≠ p.val.2 := by
          intro heq
          apply hpne; apply Subtype.ext; apply Prod.ext _ heq.symm
          by_contra hwne
          exact Finset.disjoint_left.mp (directLeaves_disjoint G hwne) hl_dl (heq ▸ hl₀_dl)
        have hne2 : p₀.val.2 ≠ baseLeaf p.val.1 hne := by
          intro heq
          have hmem_l : baseLeaf p.val.1 hne ∈ directLeaves G p.val.1 := hne.choose_spec
          have hw_eq : p.val.1 = p₀.val.1 := by
            apply Classical.byContradiction; intro hwne
            exact Finset.disjoint_left.mp (directLeaves_disjoint G hwne) hmem_l (heq ▸ hl₀_dl)
          have hbase_congr : ∀ {w₁ w₂ : V} (h₁ : (directLeaves G w₁).Nonempty)
              (h₂ : (directLeaves G w₂).Nonempty), w₁ = w₂ → baseLeaf w₁ h₁ = baseLeaf w₂ h₂ := by
            rintro w _ _ _ rfl; rfl
          exact hl₀_ne (heq.trans (hbase_congr hne hne₀ hw_eq))
        rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]; ring
      · intro hnot; exact absurd (Finset.mem_univ p₀) hnot
    linarith
  -- Project into eigenbasis coordinates `Z := {i : V | hR.eigenvalues i = 0}`
  let Z : Finset V := Finset.univ.filter fun i : V => hR.eigenvalues i = 0
  let projVec : {p : V × V // p ∈ J} → ({i : V // i ∈ Z} → ℝ) := fun p i => (Uᵀ *ᵥ kerVec p) i.val
  have hvanish : ∀ (p : {p : V × V // p ∈ J}) (i : V), i ∉ Z → (Uᵀ *ᵥ kerVec p) i = 0 := by
    intro p i hi
    have hne0 : hR.eigenvalues i ≠ 0 := by simpa [Z] using hi
    have hdiag : Matrix.diagonal hR.eigenvalues *ᵥ (Uᵀ *ᵥ kerVec p) = 0 := by
      calc Matrix.diagonal hR.eigenvalues *ᵥ (Uᵀ *ᵥ kerVec p)
          = (Uᵀ * (U * Matrix.diagonal hR.eigenvalues * Uᵀ)) *ᵥ kerVec p := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_star, Matrix.one_mul,
                Matrix.mulVec_mulVec]
        _ = Uᵀ *ᵥ (randicMatrix G *ᵥ kerVec p) := by rw [← hspec, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hker p, Matrix.mulVec_zero]
    have hi_eq : hR.eigenvalues i * (Uᵀ *ᵥ kerVec p) i = 0 := by
      simpa [Matrix.mulVec_diagonal] using congr_fun hdiag i
    exact (mul_eq_zero.mp hi_eq).resolve_left hne0
  have hli_proj : LinearIndependent ℝ projVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hfull : Uᵀ *ᵥ (∑ p : {p : V × V // p ∈ J}, c p • kerVec p) = 0 := by
      ext i
      have hlin : (Uᵀ *ᵥ (∑ p : {p : V × V // p ∈ J}, c p • kerVec p)) i =
          ∑ p : {p : V × V // p ∈ J}, c p * (Uᵀ *ᵥ kerVec p) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hlin, Pi.zero_apply]
      by_cases hi : i ∈ Z
      · simpa [projVec, Finset.sum_apply] using congr_fun hc ⟨i, hi⟩
      · exact Finset.sum_eq_zero fun p _ => by rw [hvanish p i hi, mul_zero]
    have hker_sum : ∑ p : {p : V × V // p ∈ J}, c p • kerVec p = 0 := by
      calc ∑ p : {p : V × V // p ∈ J}, c p • kerVec p
          = (U * Uᵀ) *ᵥ (∑ p : {p : V × V // p ∈ J}, c p • kerVec p) := by
              rw [hU_mul, Matrix.one_mulVec]
        _ = U *ᵥ (Uᵀ *ᵥ (∑ p : {p : V × V // p ∈ J}, c p • kerVec p)) := by
              rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hfull, Matrix.mulVec_zero]
    exact (Fintype.linearIndependent_iff.mp hli_ker) c hker_sum
  have hle := hli_proj.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_coe, hJ_card] at hle
  exact hle

/-- **Trace-nullity upper bound (Section 4)**:
    For any connected no-$(1,2)$-edge graph $G$ of order $n \ge 4$,
    $$\operatorname{RE}(G) \le \frac{n}{\sqrt{2}} + 1 - \frac{3 + \eta(G) + 2D(G)}{2\sqrt{2}}.$$ -/
theorem randicEnergy_le_trace_nullity_bound (hconn : G.Connected) (hn4 : 4 ≤ Fintype.card V)
    (hno12 : HasNo12Edge G) :
    randicEnergy G ≤
      (Fintype.card V : ℝ) / Real.sqrt 2 + 1 -
        (3 + (leafNullity G : ℝ) + 2 * degVarDeficit G) / (2 * Real.sqrt 2) := by
  let hR := randicMatrix_isHermitian G
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_one G hconn (by omega)
  let Z : Finset V := Finset.univ.filter fun i : V => hR.eigenvalues i = 0
  have hZ_ge : leafNullity G ≤ Z.card := card_zero_eigenvalues_ge_nullity G
  have hi₀_notZ : i₀ ∉ Z := by simp [Z, hi₀]
  let S : Finset V := (Finset.univ \ Z).erase i₀
  have hi₀_in : i₀ ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀_notZ⟩
  have hS_card : S.card = Fintype.card V - Z.card - 1 := by
    rw [Finset.card_erase_of_mem hi₀_in, Finset.card_sdiff (Finset.subset_univ Z), Finset.card_univ]
  have hZ_le : Z.card + 1 ≤ Fintype.card V := by
    have hsub : insert i₀ Z ⊆ Finset.univ := Finset.subset_univ _
    have h := Finset.card_le_card hsub
    rw [Finset.card_insert_of_not_mem hi₀_notZ, Finset.card_univ] at h; omega
  -- Split `RE(G) = 1 + ∑_{i ∈ S} |λ_i|`
  have hre_split : randicEnergy G = 1 + ∑ i ∈ S, |hR.eigenvalues i| := by
    unfold randicEnergy
    have hpart : (Finset.univ : Finset V) = Z ∪ insert i₀ S := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, S, Finset.mem_erase,
        Finset.mem_sdiff, true_and, true_iff]
      by_cases hiZ : i ∈ Z
      · exact Or.inl hiZ
      · by_cases hi0 : i = i₀
        · exact Or.inr (Or.inl hi0)
        · exact Or.inr (Or.inr ⟨hi0, hiZ⟩)
    have hdisj : Disjoint Z (insert i₀ S) := by
      rw [Finset.disjoint_left]; intro i hiZ hi2
      rw [Finset.mem_insert] at hi2
      rcases hi2 with rfl | hiS
      · exact hi₀_notZ hiZ
      · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hiS).2).2 hiZ
    have hi₀_notS : i₀ ∉ S := Finset.not_mem_erase i₀ _
    change ∑ i ∈ (Finset.univ : Finset V), |hR.eigenvalues i| = _
    rw [hpart, Finset.sum_union hdisj, Finset.sum_insert hi₀_notS]
    have hZ_zero : ∑ i ∈ Z, |hR.eigenvalues i| = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2, abs_zero]
    rw [hZ_zero, zero_add, hi₀, abs_one]
  -- Split `∑ λ_i^2 = 2 * R_{-1}(G) = n / 2 - D`
  have hsq_all : ∑ i : V, (hR.eigenvalues i) ^ 2 = (Fintype.card V : ℝ) / 2 - degVarDeficit G := by
    have htr_sq : ∑ i : V, (hR.eigenvalues i) ^ 2 = Matrix.trace ((randicMatrix G) ^ 2) := by
      let U : Matrix V V ℝ := hR.eigenvectorUnitary
      have hU : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hR.eigenvectorUnitary.2
      have hR_spec : randicMatrix G = U * Matrix.diagonal hR.eigenvalues * star U := by
        simpa using hR.spectral_theorem
      have hR2 : (randicMatrix G) ^ 2 = U * Matrix.diagonal (fun i => (hR.eigenvalues i) ^ 2) * star U := by
        conv_lhs => rw [sq, hR_spec]
        calc (U * Matrix.diagonal hR.eigenvalues * star U) *
              (U * Matrix.diagonal hR.eigenvalues * star U)
            = U * (Matrix.diagonal hR.eigenvalues * (star U * U) *
                Matrix.diagonal hR.eigenvalues) * star U := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => (hR.eigenvalues i) ^ 2) * star U := by
              rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; congr 2; ext i; ring
      rw [hR2, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htr_sq, trace_randicMatrix_sq, two_mul_randicIndexMinusOne_eq_half_n_sub_deficit G hconn hn4 hno12]
  have hsq_S : ∑ i ∈ S, (hR.eigenvalues i) ^ 2 = (Fintype.card V : ℝ) / 2 - 1 - degVarDeficit G := by
    have hpart : (Finset.univ : Finset V) = Z ∪ insert i₀ S := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, S, Finset.mem_erase,
        Finset.mem_sdiff, true_and, true_iff]
      by_cases hiZ : i ∈ Z
      · exact Or.inl hiZ
      · by_cases hi0 : i = i₀
        · exact Or.inr (Or.inl hi0)
        · exact Or.inr (Or.inr ⟨hi0, hiZ⟩)
    have hdisj : Disjoint Z (insert i₀ S) := by
      rw [Finset.disjoint_left]; intro i hiZ hi2
      rw [Finset.mem_insert] at hi2
      rcases hi2 with rfl | hiS
      · exact hi₀_notZ hiZ
      · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hiS).2).2 hiZ
    have hi₀_notS : i₀ ∉ S := Finset.not_mem_erase i₀ _
    have hsplit : ∑ i : V, (hR.eigenvalues i) ^ 2 = 1 + ∑ i ∈ S, (hR.eigenvalues i) ^ 2 := by
      change ∑ i ∈ (Finset.univ : Finset V), (hR.eigenvalues i) ^ 2 = _
      rw [hpart, Finset.sum_union hdisj, Finset.sum_insert hi₀_notS]
      have hZ_zero : ∑ i ∈ Z, (hR.eigenvalues i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num
      rw [hZ_zero, zero_add, hi₀, one_pow]
    linarith
  -- Cauchy–Schwarz on `S`: `(∑_{i ∈ S} |λ_i|)^2 ≤ S.card * ∑_{i ∈ S} λ_i^2`
  have hcs : (∑ i ∈ S, |hR.eigenvalues i|) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (hR.eigenvalues i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => |hR.eigenvalues i|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
    exact h
  have hScard_le : (S.card : ℝ) ≤ (Fintype.card V : ℝ) - 1 - (leafNullity G : ℝ) := by
    have hZ_r : (leafNullity G : ℝ) ≤ Z.card := by exact_mod_cast hZ_ge
    have hsub : (S.card : ℝ) = (Fintype.card V : ℝ) - (Z.card : ℝ) - 1 := by
      rw [hS_card, Nat.cast_sub (by omega : 1 ≤ Fintype.card V - Z.card),
        Nat.cast_sub (by omega : Z.card ≤ Fintype.card V)]
      push_cast; ring
    linarith
  have hsq_nn : 0 ≤ (Fintype.card V : ℝ) / 2 - 1 - degVarDeficit G := by
    rw [← hsq_S]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  set a : ℝ := (Fintype.card V : ℝ) - 1 - (leafNullity G : ℝ)
  set b : ℝ := (Fintype.card V : ℝ) / 2 - 1 - degVarDeficit G
  have ha_nn : 0 ≤ a := by
    have : (0 : ℝ) ≤ S.card := by positivity
    linarith
  have hprod_le : (∑ i ∈ S, |hR.eigenvalues i|) ^ 2 ≤ a * b := by
    calc (∑ i ∈ S, |hR.eigenvalues i|) ^ 2
        ≤ (S.card : ℝ) * b := by rwa [← hsq_S]
      _ ≤ a * b := mul_le_mul_of_nonneg_right hScard_le hsq_nn
  -- AM–GM: `a * b ≤ ((a + 2b) / (2√2))^2`
  have hamgm : (∑ i ∈ S, |hR.eigenvalues i|) ≤ (a + 2 * b) / (2 * Real.sqrt 2) := by
    have hrhs_nn : 0 ≤ (a + 2 * b) / (2 * Real.sqrt 2) := by positivity
    have hsq_le : (∑ i ∈ S, |hR.eigenvalues i|) ^ 2 ≤ ((a + 2 * b) / (2 * Real.sqrt 2)) ^ 2 := by
      have hdiv_sq : ((a + 2 * b) / (2 * Real.sqrt 2)) ^ 2 = (a + 2 * b) ^ 2 / 8 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [hdiv_sq]
      have h8 : a * b ≤ (a + 2 * b) ^ 2 / 8 := by
        have hid : (a + 2 * b) ^ 2 / 8 - a * b = (a - 2 * b) ^ 2 / 8 := by ring
        have hnn : 0 ≤ (a - 2 * b) ^ 2 / 8 := by positivity
        linarith
      exact hprod_le.trans h8
    have hsum_nn : 0 ≤ ∑ i ∈ S, |hR.eigenvalues i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  have halg : 1 + (a + 2 * b) / (2 * Real.sqrt 2) =
      (Fintype.card V : ℝ) / Real.sqrt 2 + 1 -
        (3 + (leafNullity G : ℝ) + 2 * degVarDeficit G) / (2 * Real.sqrt 2) := by
    dsimp only [a, b]; ring
  linarith

/-- Whenever $\eta(G) + 2 D(G) \ge 0.514719 > 9 - 6\sqrt{2}$, Conjecture 1.2 holds strictly. -/
lemma gfbStrict_of_nullity_add_two_deficit_ge (hconn : G.Connected) (hn4 : 4 ≤ Fintype.card V)
    (hno12 : HasNo12Edge G)
    (hge : (0.514719 : ℝ) ≤ (leafNullity G : ℝ) + 2 * degVarDeficit G) :
    GFBConjectureStrict G := by
  unfold GFBConjectureStrict
  have hbd := randicEnergy_le_trace_nullity_bound G hconn hn4 hno12
  have hfl := gfbRef_gt_floor hn4
  have hfl_eq : 4 + ((Fintype.card V : ℝ) - 6) / Real.sqrt 2 =
      (Fintype.card V : ℝ) / Real.sqrt 2 + 4 - 6 * (1 / Real.sqrt 2) := by ring
  have hdiv : (3 + (leafNullity G : ℝ) + 2 * degVarDeficit G) / (2 * Real.sqrt 2) =
      ((3 + (leafNullity G : ℝ) + 2 * degVarDeficit G) / 2) * (1 / Real.sqrt 2) := by ring
  have hcmp : ((3 + (0.514719 : ℝ)) / 2) * (1 / Real.sqrt 2) ≤
      ((3 + (leafNullity G : ℝ) + 2 * degVarDeficit G) / 2) * (1 / Real.sqrt 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith [inv_sqrt2_gt, inv_sqrt2_lt]

end SpectralNullity

/-! ## 4. Lollipop Graphs $L_{m, 1}$ ($m \ge 3$): Rank-2 Ky Fan Bound & Complete Analytic Proof -/

section LollipopGraphs

/-- Exact nuclear norm of a symmetric star-perturbation matrix supported in row $0$ and column $0$
    with zero diagonal: $\|\Delta\|_* = 2 \|v\|_2$. -/
theorem nuclearNorm_star_perturbation {n : ℕ} [NeZero n] (v : Fin n → ℝ) (hv0 : v 0 = 0) :
    let Δ : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = 0 then v j else if j = 0 then v i else 0
    nuclearNorm Δ = 2 * Real.sqrt (v ⬝ᵥ v) := by
  intro Δ
  set s := v ⬝ᵥ v
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  by_cases hs0 : s = 0
  · have hv_zero : ∀ i, v i = 0 := by
      intro i
      have hi : (v i) ^ 2 ≤ ∑ j : Fin n, (v j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hsum0 : ∑ j : Fin n, (v j) ^ 2 = 0 := by simpa [s, dotProduct, sq] using hs0
      exact sq_eq_zero_iff.mp (le_antisymm (hsum0 ▸ hi) (sq_nonneg _))
    have hΔ0 : Δ = 0 := by ext i j; simp [Δ, hv_zero]
    rw [hΔ0, nuclearNorm_zero, hs0, Real.sqrt_zero, mul_zero]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    have hrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    let u : Fin n → ℝ := fun i => v i / Real.sqrt s
    let Q : Matrix (Fin n) (Fin 2) ℝ := fun i k =>
      if k = 0 then (if i = 0 then 1 else 0) else u i
    have hQTQ : Qᵀ * Q = 1 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Q]
      fin_cases a <;> fin_cases b
      · simp
      · simp [u, hv0]
      · simp [u, hv0]
      · have h10 : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
        simp only [h10, ↓reduceIte, Matrix.one_apply_eq]
        have hdot : ∑ x : Fin n, u x * u x = s / (Real.sqrt s) ^ 2 := by
          simp only [u, div_mul_div_comm, ← Finset.sum_div, sq, s, dotProduct]
        rw [hdot, Real.sq_sqrt hs_nn, div_self hs_pos.ne']
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![s, s]
    have hB : B.PosSemidef := posSemidef_diagonal_real (fun i => by fin_cases i <;> exact hs_nn)
    have hΔT : Δᴴ = Δ := by
      rw [real_conjTranspose_eq_transpose]; ext i j
      simp only [Matrix.transpose_apply, Δ]
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, hv0]
    have hconj : Δᴴ * Δ = Q * B * Qᵀ := by
      rw [hΔT]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, B, Fin.sum_univ_two,
        Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
        zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi; subst hj
        simp only [↓reduceIte, mul_one, one_mul, u, hv0, zero_div, mul_zero, add_zero]
        have hsum : ∑ x : Fin n, Δ 0 x * Δ x 0 = ∑ x : Fin n, v x * v x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x = 0
          · subst hx; simp [Δ, hv0]
          · simp [Δ, hx]
        exact hsum
      · subst hi
        simp only [↓reduceIte, hj, mul_zero, zero_mul, add_zero, zero_add, u, hv0, zero_div]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x = 0
        · subst hx; simp [Δ, hv0]
        · simp [Δ, hx, hj]
      · subst hj
        simp only [↓reduceIte, hi, mul_zero, zero_mul, add_zero, zero_add, u, hv0, zero_div]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x = 0
        · subst hx; simp [Δ, hv0]
        · simp [Δ, hx, hi]
      · simp only [hi, hj, ↓reduceIte, mul_zero, zero_mul, zero_add]
        have hsum : ∑ x : Fin n, Δ i x * Δ x j = v i * v j := by
          rw [Finset.sum_eq_single (0 : Fin n)]
          · simp [Δ, hi, hj]
          · intro x _ hx; simp [Δ, hi, hj, hx]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hsum]
        dsimp only [u]
        have hsq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs_nn
        field_simp [hrt_pos.ne']
        nlinarith
    unfold nuclearNorm
    rw [trace_psdSqrt_of_isometry_conj (posSemidef_conjTranspose_mul_self_real Δ) hB Q hQTQ hconj]
    have hBsqrt : Matrix.trace hB.sqrt = 2 * Real.sqrt s := by
      have hS : (Matrix.diagonal ![Real.sqrt s, Real.sqrt s]).PosSemidef :=
        posSemidef_diagonal_real (fun i => by fin_cases i <;> exact Real.sqrt_nonneg s)
      have hSsq : (Matrix.diagonal ![Real.sqrt s, Real.sqrt s]) ^ 2 = B := by
        rw [sq, Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij; fin_cases i <;> simp [B, Real.mul_self_sqrt hs_nn]
        · simp [B, hij]
      rw [← hS.eq_sqrt_of_sq_eq hB hSsq, Matrix.trace_diagonal, Fin.sum_univ_two]
      simp; ring
    exact hBsqrt

lemma lollipopGraph_degree_zero {m : ℕ} (hm3 : 3 ≤ m) :
    (lollipopGraph m).degree 0 = 3 := by
  have hnb : (lollipopGraph m).neighborFinset 0 =
      {⟨1, by omega⟩, ⟨m - 1, by omega⟩, ⟨m, by omega⟩} := by
    ext j
    simp only [mem_nb, lollipopGraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero]
    constructor
    · rintro ⟨hne, (⟨_, hjm, h1 | h2⟩ | ⟨_, hjm⟩ | ⟨h0, _⟩)⟩
      · left; rw [zero_add, Nat.mod_eq_of_lt (by omega)] at h1; exact h1.symm
      · right; left
        have hjlt : j.val + 1 ≤ m := by omega
        by_cases hlt : j.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · omega
      · right; right; exact hjm
      · omega
    · rintro (hj1 | hjm1 | hjm)
      · refine ⟨fun h => by have := congr_arg Fin.val h; simp at this; omega,
          Or.inl ⟨by omega, by omega, Or.inl ?_⟩⟩
        rw [zero_add, hj1, Nat.mod_eq_of_lt (by omega)]
      · refine ⟨fun h => by have := congr_arg Fin.val h; simp at this; omega,
          Or.inl ⟨by omega, by omega, Or.inr ?_⟩⟩
        rw [hjm1, Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
      · exact ⟨fun h => by have := congr_arg Fin.val h; simp at this; omega,
          Or.inr (Or.inl ⟨trivial, hjm⟩)⟩
  rw [← (lollipopGraph m).card_neighborFinset_eq_degree, hnb,
    Finset.card_insert_of_not_mem (by simp [Fin.ext_iff]; omega),
    Finset.card_pair (by simp [Fin.ext_iff]; omega)]

lemma lollipopGraph_degree_leaf {m : ℕ} (hm3 : 3 ≤ m) :
    (lollipopGraph m).degree ⟨m, by omega⟩ = 1 := by
  have hnb : (lollipopGraph m).neighborFinset ⟨m, by omega⟩ = {0} := by
    ext j; simp only [mem_nb, lollipopGraph, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
    constructor
    · rintro ⟨_, (⟨h, _, _⟩ | ⟨h, _⟩ | ⟨hj0, _⟩)⟩
      · exact absurd h (by omega)
      · exact absurd h (by omega)
      · exact hj0
    · intro hj0; exact ⟨fun h => by have := congr_arg Fin.val h; simp at this; omega,
        Or.inr (Or.inr ⟨hj0, trivial⟩)⟩
  rw [← (lollipopGraph m).card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

lemma lollipopGraph_degree_mid {m : ℕ} (hm3 : 3 ≤ m) (i : Fin (m + 1))
    (hi0 : 0 < i.val) (him : i.val < m) :
    (lollipopGraph m).degree i = 2 := by
  have hnb : (lollipopGraph m).neighborFinset i =
      {⟨(i.val + 1) % m, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩,
       ⟨i.val - 1, by omega⟩} := by
    ext j; simp only [mem_nb, lollipopGraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro ⟨hne, (⟨_, hjm, h1 | h2⟩ | ⟨h0, _⟩ | ⟨_, h0⟩)⟩
      · exact Or.inl h1.symm
      · right
        by_cases hlt : j.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · have : j.val + 1 = m := by omega
          rw [this, Nat.mod_self] at h2; omega
      · omega
      · omega
    · rintro (hj1 | hj2)
      · refine ⟨fun h => ?_, Or.inl ⟨him, ?_, Or.inl hj1.symm⟩⟩
        · by_cases hlt : i.val + 1 < m
          · rw [Nat.mod_eq_of_lt hlt] at hj1; omega
          · have : i.val + 1 = m := by omega
            rw [this, Nat.mod_self] at hj1; omega
        · rw [hj1]; exact Nat.mod_lt _ (by omega)
      · refine ⟨by omega, Or.inl ⟨him, by omega, Or.inr ?_⟩⟩
        rw [hj2, Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.mod_eq_of_lt him]
  have hne_pair : (⟨(i.val + 1) % m, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩ : Fin (m + 1)) ≠
      ⟨i.val - 1, by omega⟩ := by
    intro h; have hv := congr_arg Fin.val h; dsimp only at hv
    by_cases hlt : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : i.val + 1 = m := by omega
      rw [this, Nat.mod_self] at hv; omega
  rw [← (lollipopGraph m).card_neighborFinset_eq_degree, hnb, Finset.card_pair hne_pair]

lemma cycleGraph_degree_eq_two {m : ℕ} (hm3 : 3 ≤ m) (i : Fin m) :
    (cycleGraph m).degree i = 2 := by
  have hnb : (cycleGraph m).neighborFinset i =
      {⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩,
       ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩} := by
    ext j; simp only [mem_nb, cycleGraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro ⟨_, h1 | h2⟩
      · exact Or.inl h1.symm
      · right
        have hlt : j.val < m := j.isLt
        have hi : i.val < m := i.isLt
        by_cases hj : j.val + 1 < m
        · rw [Nat.mod_eq_of_lt hj] at h2
          have : i.val + m - 1 = j.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        · have hj_eq : j.val = m - 1 := by omega
          have hi_eq : i.val = 0 := by
            have : j.val + 1 = m := by omega
            rw [this, Nat.mod_self] at h2; exact h2.symm
          rw [hi_eq, hj_eq, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rintro (hj1 | hj2)
      · refine ⟨fun h => ?_, Or.inl hj1.symm⟩
        by_cases hlt : i.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at hj1; omega
        · have : i.val + 1 = m := by omega
          rw [this, Nat.mod_self] at hj1; omega
      · refine ⟨fun h => ?_, Or.inr ?_⟩
        · by_cases hi0 : i.val = 0
          · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hj2; omega
          · have : i.val + m - 1 = (i.val - 1) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hj2; omega
        · by_cases hi0 : i.val = 0
          · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hj2
            rw [hj2, Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self, hi0]
          · have : i.val + m - 1 = (i.val - 1) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hj2
            rw [hj2, Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.mod_eq_of_lt i.isLt]
  have hne : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠
      ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro h; have hv : (i.val + 1) % m = (i.val + m - 1) % m := congr_arg Fin.val h
    have hi_lt : i.val < m := i.isLt
    by_cases hi0 : i.val = 0
    · rw [hi0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have hrhs : (i.val + m - 1) % m = i.val - 1 := by
        rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hrhs] at hv
      by_cases hlt : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show i.val + 1 = m by omega, Nat.mod_self] at hv; omega
  rw [← (cycleGraph m).card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]

/-- **Rank-2 Ky Fan perturbation bound for $L_{m, 1}$ ($m \ge 3$, Section 4)**:
    $$\operatorname{RE}(L_{m, 1}) \le \operatorname{RE}(C_m) +
      2\sqrt{2\left(\frac{1}{\sqrt{6}} - \frac{1}{2}\right)^2 + \frac{1}{3}}.$$ -/
theorem randicEnergy_lollipopGraph_kyFan_le {m : ℕ} (hm3 : 3 ≤ m) :
    randicEnergy (lollipopGraph m) ≤
      randicEnergy (cycleGraph m) +
        2 * Real.sqrt (2 * (1 / Real.sqrt 6 - 1 / 2) ^ 2 + 1 / 3) := by
  let R0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then randicMatrix (cycleGraph m) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0
  let v : Fin (m + 1) → ℝ := fun j =>
    if j.val = 1 ∨ j.val = m - 1 then 1 / Real.sqrt 6 - 1 / 2
    else if j.val = m then 1 / Real.sqrt 3
    else 0
  have hv0 : v 0 = 0 := by
    dsimp only [v]; simp only [Fin.val_zero]
    rw [if_neg (by omega), if_neg (by omega)]
  let Δ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i j =>
    if i = 0 then v j else if j = 0 then v i else 0
  -- Check `randicMatrix (lollipopGraph m) = R0 + Δ`
  have hdecomp : randicMatrix (lollipopGraph m) = R0 + Δ := by
    ext i j
    rw [Matrix.add_apply]
    have hd0 := lollipopGraph_degree_zero hm3
    have hdm := lollipopGraph_degree_leaf hm3
    have h0m : (0 : Fin (m + 1)).val < m := by simp; omega
    -- Helper for row 0 (used for both `(0, j)` and by symmetry `(i, 0)`)
    have hrow0 : ∀ x : Fin (m + 1), randicMatrix (lollipopGraph m) 0 x = R0 0 x + v x := by
      intro x
      dsimp only [R0, v]
      rw [dif_pos h0m]
      by_cases hx1 : x.val = 1
      · have hxm : x.val < m := by omega
        rw [dif_pos hxm, if_pos (Or.inl hx1)]
        have hadjL : (lollipopGraph m).Adj 0 x := by
          refine ⟨fun h => by have := congr_arg Fin.val h; simp at this; omega,
            Or.inl ⟨h0m, hxm, Or.inl ?_⟩⟩
          simp only [Fin.val_zero, zero_add, hx1, Nat.mod_eq_of_lt (by omega : 1 < m)]
        have hadjC : (cycleGraph m).Adj ⟨(0 : Fin (m + 1)).val, h0m⟩ ⟨x.val, hxm⟩ := by
          refine ⟨fun h => by have := congr_arg Fin.val h; simp at this; omega, Or.inl ?_⟩
          simp only [Fin.val_zero, zero_add, hx1, Nat.mod_eq_of_lt (by omega : 1 < m)]
        unfold randicMatrix
        rw [if_pos hadjL, if_pos hadjC, hd0, lollipopGraph_degree_mid hm3 x (by omega) hxm,
          cycleGraph_degree_eq_two hm3, cycleGraph_degree_eq_two hm3]
        norm_num
      · by_cases hxm1 : x.val = m - 1
        · have hxm : x.val < m := by omega
          rw [dif_pos hxm, if_pos (Or.inr hxm1)]
          have hadjL : (lollipopGraph m).Adj 0 x := by
            refine ⟨fun h => by have := congr_arg Fin.val h; simp at this; omega,
              Or.inl ⟨h0m, hxm, Or.inr ?_⟩⟩
            simp only [Fin.val_zero, hxm1, Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
          have hadjC : (cycleGraph m).Adj ⟨(0 : Fin (m + 1)).val, h0m⟩ ⟨x.val, hxm⟩ := by
            refine ⟨fun h => by have := congr_arg Fin.val h; simp at this; omega, Or.inr ?_⟩
            simp only [Fin.val_zero, hxm1, Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
          unfold randicMatrix
          rw [if_pos hadjL, if_pos hadjC, hd0, lollipopGraph_degree_mid hm3 x (by omega) hxm,
            cycleGraph_degree_eq_two hm3, cycleGraph_degree_eq_two hm3]
          norm_num
        · by_cases hxm : x.val = m
          · rw [dif_neg (by omega), if_neg (by omega), if_pos hxm, zero_add]
            have hadjL : (lollipopGraph m).Adj 0 x :=
              ⟨fun h => by have := congr_arg Fin.val h; simp at this; omega, Or.inr (Or.inl ⟨rfl, hxm⟩)⟩
            have hx_eq : x = ⟨m, by omega⟩ := Fin.ext hxm
            unfold randicMatrix
            rw [if_pos hadjL, hd0, hx_eq, hdm]; norm_num
          · have hxm_lt : x.val < m := by omega
            rw [dif_pos hxm_lt, if_neg (by omega), if_neg hxm, add_zero]
            have hnotL : ¬(lollipopGraph m).Adj 0 x := by
              rintro ⟨_, (⟨_, _, h1 | h2⟩ | ⟨_, h⟩ | ⟨h, _⟩)⟩
              · simp only [Fin.val_zero, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)] at h1; omega
              · simp only [Fin.val_zero] at h2
                by_cases hlt : x.val + 1 < m
                · rw [Nat.mod_eq_of_lt hlt] at h2; omega
                · omega
              · omega
              · simp at h; omega
            have hnotC : ¬(cycleGraph m).Adj ⟨(0 : Fin (m + 1)).val, h0m⟩ ⟨x.val, hxm_lt⟩ := by
              rintro ⟨_, h1 | h2⟩
              · simp only [Fin.val_zero, zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)] at h1; omega
              · simp only [Fin.val_zero] at h2
                by_cases hlt : x.val + 1 < m
                · rw [Nat.mod_eq_of_lt hlt] at h2; omega
                · omega
            unfold randicMatrix; rw [if_neg hnotL, if_neg hnotC]
    by_cases hi0 : i = 0
    · subst hi0; simp only [Δ, ↓reduceIte]; exact hrow0 j
    · by_cases hj0 : j = 0
      · subst hj0
        simp only [Δ, hi0, ↓reduceIte]
        have hsymL : randicMatrix (lollipopGraph m) i 0 = randicMatrix (lollipopGraph m) 0 i :=
          (randicMatrix_isSymm (lollipopGraph m)).apply 0 i
        have hsymR0 : R0 i 0 = R0 0 i := by
          dsimp only [R0]
          by_cases him : i.val < m
          · rw [dif_pos him, dif_pos h0m, dif_pos h0m, dif_pos him]
            exact (randicMatrix_isSymm (cycleGraph m)).apply ⟨(0 : Fin (m + 1)).val, h0m⟩ ⟨i.val, him⟩
          · rw [dif_neg him, dif_pos h0m, dif_neg him]
        rw [hsymL, hsymR0]; exact hrow0 i
      · -- Both `i ≠ 0` and `j ≠ 0`: `Δ i j = 0`, and `R(L_{m,1}) i j = R0 i j`
        have hi0_val : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hj0_val : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        simp only [Δ, hi0, hj0, ↓reduceIte, add_zero, R0]
        by_cases him : i.val < m
        · by_cases hjm : j.val < m
          · rw [dif_pos him, dif_pos hjm]
            have hadj_iff : (lollipopGraph m).Adj i j ↔ (cycleGraph m).Adj ⟨i.val, him⟩ ⟨j.val, hjm⟩ := by
              simp only [lollipopGraph, cycleGraph, ne_eq, Fin.ext_iff]
              constructor
              · rintro ⟨hne, (⟨_, _, hc⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩
                · exact ⟨hne, hc⟩
                · omega
                · omega
              · rintro ⟨hne, hc⟩; exact ⟨hne, Or.inl ⟨him, hjm, hc⟩⟩
            unfold randicMatrix
            by_cases h : (lollipopGraph m).Adj i j
            · rw [if_pos h, if_pos (hadj_iff.mp h),
                lollipopGraph_degree_mid hm3 i (by omega) him,
                lollipopGraph_degree_mid hm3 j (by omega) hjm,
                cycleGraph_degree_eq_two hm3, cycleGraph_degree_eq_two hm3]
            · rw [if_neg h, if_neg (fun hc => h (hadj_iff.mpr hc))]
          · rw [dif_pos him, dif_neg hjm]
            have hnotL : ¬(lollipopGraph m).Adj i j := by
              rintro ⟨_, (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩ <;> omega
            unfold randicMatrix; rw [if_neg hnotL]
        · rw [dif_neg him]
          have hnotL : ¬(lollipopGraph m).Adj i j := by
            rintro ⟨_, (⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)⟩ <;> omega
          unfold randicMatrix; rw [if_neg hnotL]
  -- `nuclearNorm R0 = randicEnergy (cycleGraph m)` via isometry `Q : Fin (m+1) × Fin m`
  have hR0_norm : nuclearNorm R0 = randicEnergy (cycleGraph m) := by
    rw [randicEnergy_eq_nuclearNorm]
    unfold nuclearNorm
    let Q : Matrix (Fin (m + 1)) (Fin m) ℝ := fun i k => if i.val = k.val then 1 else 0
    have hQTQ : Qᵀ * Q = 1 := by
      ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Q]
      by_cases hab : a = b
      · subst hab; simp only [Matrix.one_apply_eq]
        rw [Finset.sum_eq_single ⟨a.val, by omega⟩]
        · simp
        · intro x _ hx; have hne : x.val ≠ a.val := fun h => hx (Fin.ext h); simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [Matrix.one_apply_ne hab]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxa : x.val = a.val
        · rw [if_pos hxa, if_neg (by rw [hxa]; exact fun h => hab (Fin.ext h)), mul_zero]
        · rw [if_neg hxa, zero_mul]
    have hconj : R0ᴴ * R0 = Q * ((randicMatrix (cycleGraph m))ᴴ * randicMatrix (cycleGraph m)) * Qᵀ := by
      have hR0T : R0ᴴ = R0 := by
        rw [real_conjTranspose_eq_transpose]; ext i j
        simp only [Matrix.transpose_apply, R0]
        by_cases hi : i.val < m <;> by_cases hj : j.val < m
        · rw [dif_pos hj, dif_pos hi, dif_pos hi, dif_pos hj]
          exact (randicMatrix_isSymm (cycleGraph m)).apply ⟨i.val, hi⟩ ⟨j.val, hj⟩
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]
      have hRCT : (randicMatrix (cycleGraph m))ᴴ = randicMatrix (cycleGraph m) :=
        randicMatrix_isHermitian (cycleGraph m)
      rw [hR0T, hRCT]
      have hQmul : Q * randicMatrix (cycleGraph m) * Qᵀ = R0 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, R0]
        by_cases hj : j.val < m
        · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
          · simp only [↓reduceIte, mul_one]
            by_cases hi : i.val < m
            · rw [dif_pos hi, dif_pos hj, Finset.sum_eq_single ⟨i.val, hi⟩]
              · simp
              · intro x _ hx; rw [if_neg (fun h => hx (Fin.ext h.symm)), zero_mul]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · rw [dif_neg hi]
              refine Finset.sum_eq_zero fun x _ => ?_
              rw [if_neg (by omega), zero_mul]
          · intro y _ hy; rw [if_neg (fun h => hy (Fin.ext h.symm)), mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · have hrhs : (if hi : i.val < m then if hj' : j.val < m then
              randicMatrix (cycleGraph m) ⟨i.val, hi⟩ ⟨j.val, hj'⟩ else 0 else 0) = 0 := by
            by_cases hi : i.val < m <;> simp [hi, hj]
          rw [hrhs]
          refine Finset.sum_eq_zero fun y _ => ?_
          rw [if_neg (by omega), mul_zero]
      calc R0 * R0 = (Q * randicMatrix (cycleGraph m) * Qᵀ) * (Q * randicMatrix (cycleGraph m) * Qᵀ) := by
            rw [hQmul]
        _ = Q * (randicMatrix (cycleGraph m) * (Qᵀ * Q) * randicMatrix (cycleGraph m)) * Qᵀ := by
            simp only [Matrix.mul_assoc]
        _ = Q * (randicMatrix (cycleGraph m) * randicMatrix (cycleGraph m)) * Qᵀ := by
            rw [hQTQ, Matrix.mul_one]
    exact trace_psdSqrt_of_isometry_conj (posSemidef_conjTranspose_mul_self_real R0)
      (posSemidef_conjTranspose_mul_self_real (randicMatrix (cycleGraph m))) Q hQTQ hconj
  -- Compute `v ⬝ᵥ v = 2 * (1/√6 - 1/2)^2 + 1/3`
  have hv_dot : v ⬝ᵥ v = 2 * (1 / Real.sqrt 6 - 1 / 2) ^ 2 + 1 / 3 := by
    let S3 : Finset (Fin (m + 1)) := {⟨1, by omega⟩, ⟨m - 1, by omega⟩, ⟨m, by omega⟩}
    have hsum : v ⬝ᵥ v = ∑ j ∈ S3, v j * v j := by
      unfold dotProduct
      symm
      refine Finset.sum_subset (Finset.subset_univ S3) fun j _ hj => ?_
      simp only [S3, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
      have hj0 : v j = 0 := by dsimp [v]; rw [if_neg (by omega), if_neg (by omega)]
      rw [hj0, mul_zero]
    rw [hsum]
    dsimp only [S3]
    rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega),
      Finset.sum_pair (by simp [Fin.ext_iff]; omega)]
    have hv1 : v ⟨1, by omega⟩ = 1 / Real.sqrt 6 - 1 / 2 := by dsimp only [v]; rw [if_pos (Or.inl rfl)]
    have hvm1 : v ⟨m - 1, by omega⟩ = 1 / Real.sqrt 6 - 1 / 2 := by dsimp only [v]; rw [if_pos (Or.inr rfl)]
    have hvm : v ⟨m, by omega⟩ = 1 / Real.sqrt 3 := by
      dsimp only [v]; rw [if_neg (by omega), if_pos rfl]
    rw [hv1, hvm1, hvm]
    have hsq3 : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / 3 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    rw [hsq3]; ring
  rw [randicEnergy_eq_nuclearNorm, hdecomp]
  calc nuclearNorm (R0 + Δ) ≤ nuclearNorm R0 + nuclearNorm Δ := nuclearNorm_add_le R0 Δ
    _ = randicEnergy (cycleGraph m) + 2 * Real.sqrt (2 * (1 / Real.sqrt 6 - 1 / 2) ^ 2 + 1 / 3) := by
        rw [hR0_norm, nuclearNorm_star_perturbation v hv0, hv_dot]

/-- **Section 4 asymptotic lollipop bound ($n \ge 26$)**:
    Direct consequence of the rank-$2$ Ky Fan bound (`randicEnergy_lollipopGraph_kyFan_le`) and
    Lemma 2.2 (`randicEnergy_cycleGraph_lt_linear`). -/
theorem gfbStrict_lollipopGraph_kyFan {m : ℕ} (hm25 : 25 ≤ m) :
    randicEnergy (lollipopGraph m) < gfbRef (m + 1) := by
  have hkf := randicEnergy_lollipopGraph_kyFan_le (by omega : 3 ≤ m)
  have hcyc := randicEnergy_cycleGraph_lt_linear (by omega : 3 ≤ m)
  have hfloor := gfbRef_gt_floor (n := m + 1) (by omega)
  have hdelta_lt : 2 * Real.sqrt (2 * (1 / Real.sqrt 6 - 1 / 2) ^ 2 + 1 / 3) < 1.183504 := by
    have hinv6_lo : (0.4082482 : ℝ) < 1 / Real.sqrt 6 := by
      rw [lt_div_iff₀ (by positivity)]; linarith [sqrt6_lt]
    have hinv6_hi : 1 / Real.sqrt 6 < (0.4082484 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]; linarith [sqrt6_gt]
    have hrad_lt : 2 * (1 / Real.sqrt 6 - 1 / 2) ^ 2 + 1 / 3 < 0.3501704 := by nlinarith
    have hsq := (Real.sqrt_lt_sqrt (by positivity) hrad_lt).trans
      (sqrt_lt_of_sq_lt (by norm_num : (0 : ℝ) < 0.591752) (by norm_num))
    linarith
  have hm25_r : (25 : ℝ) ≤ m := by exact_mod_cast hm25
  have hpi_inv : 2 / Real.pi < 0.636620 := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d6]
  have h2m_pi : 2 * (m : ℝ) / Real.pi < 0.636620 * (m : ℝ) := by
    have : 2 * (m : ℝ) / Real.pi = (2 / Real.pi) * (m : ℝ) := by ring
    rw [this]; nlinarith
  have hm_rs2 : 0.707106 * (m : ℝ) < (m : ℝ) / Real.sqrt 2 := by
    have : (m : ℝ) / Real.sqrt 2 = (1 / Real.sqrt 2) * (m : ℝ) := by ring
    rw [this]; nlinarith [inv_sqrt2_gt]
  have hfl_eq : 4 + (((m + 1 : ℕ) : ℝ) - 6) / Real.sqrt 2 =
      (m : ℝ) / Real.sqrt 2 + 4 - 5 * (1 / Real.sqrt 2) := by push_cast; ring
  linarith [inv_sqrt2_lt]

/-- **Complete analytical strict GFB bound for EVERY lollipop-type graph ($n \ge 4$)**:
    If $G$ is a connected no-$(1,2)$-edge graph of order $n \ge 4$ with a unique hub $w$ of degree $3$
    carrying $s_w = 1$ direct leaf (necessarily $G \cong L_{n-1, 1}$), then
    `GFBConjectureStrict G` holds purely analytically via Hansen–Pedersen (covering all $n \ge 4$,
    including $4 \le n \le 25$). -/
theorem gfbStrict_of_singleHub_d3_s1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hn4 : 4 ≤ Fintype.card V)
    (hno12 : HasNo12Edge G) {w : V} (hhub_eq : hubFinset G = {w})
    (hdw3 : G.degree w = 3) (hs1 : (directLeaves G w).card = 1) :
    GFBConjectureStrict G := by
  have hw : w ∈ hubFinset G := by rw [hhub_eq]; simp
  -- No pendant P_2-paths because `HasNo12Edge G` forbids a degree-2 neighbor of a leaf
  have hp0 : (pendantP2Mids G w).card = 0 := by
    apply Finset.card_eq_zero.mpr; ext m
    simp only [Finset.not_mem_empty, iff_false]
    intro hm
    obtain ⟨_, hdm2, l, hml, hdl1⟩ := (mem_pendantP2Mids_iff G w m).mp hm
    exact hno12 l m hml.symm ⟨hdl1, hdm2⟩
  have hdeg_split := degree_eq_p_add_s_add_k G w
  have hk2 : (coreNeighbors G w).card = 2 := by omega
  have hcore_split := coreNeighbors_card_split G hconn (by omega) w
  have hch0 : (coreHubNeighbors G w).card = 0 := by
    apply Finset.card_eq_zero.mpr; ext x
    simp only [coreHubNeighbors, coreNeighbors, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_union, mem_nb, Finset.not_mem_empty, iff_false, not_and, not_le]
    rintro ⟨hadj, _⟩
    have hne : x ≠ w := fun h => G.loopless w (h ▸ hadj)
    apply Classical.byContradiction; intro hge; push_neg at hge
    have hx_hub : x ∈ hubFinset G := (mem_hubFinset_iff G x).mpr hge
    rw [hhub_eq, Finset.mem_singleton] at hx_hub
    exact hne hx_hub
  have hr2 : (coreDeg2Neighbors G w).card = 2 := by omega
  obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp (by omega : 0 < (coreDeg2Neighbors G w).card)
  have hst : (w, u) ∈ stubFinset G := (mem_stubFinset_iff G (w, u)).mpr ⟨hw, hu_mem⟩
  -- Unique chain must be a cycle-ear of length `n - 2`
  have hkind_ce : stubKind G w u = ChainKind.cycleEar := by
    have hinv := chain_invariants G hconn (by omega) hst
    have hkc := hinv.2.2.2.2.2.2
    cases hk : stubKind G w u with
    | cycleEar => rfl
    | internalPath =>
        exfalso; rw [hk] at hkc
        have hw'_hub := hkc.2.2.1
        rw [hhub_eq, Finset.mem_singleton] at hw'_hub
        exact hkc.2.2.2.1 hw'_hub
    | pendantPath =>
        exfalso; rw [hk] at hkc
        have hL3 := hkc.1
        have hdeg_prev : G.degree (deg2Seq G w u (chainLen G w u - 1)) = 2 := by
          have := hinv.2.1 (chainLen G w u - 2) (by omega)
          have hidx : chainLen G w u - 2 + 1 = chainLen G w u - 1 := by omega
          rwa [hidx] at this
        have hadj_end : G.Adj (deg2Seq G w u (chainLen G w u - 1)) (deg2Seq G w u (chainLen G w u)) := by
          have := hinv.2.2.2.2.2.1 (chainLen G w u - 2) (by omega)
          have h1 : chainLen G w u - 2 + 1 = chainLen G w u - 1 := by omega
          have h2 : chainLen G w u - 2 + 2 = chainLen G w u := by omega
          rwa [h1, h2] at this
        exact hno12 _ _ hadj_end.symm ⟨hkc.2.2, hdeg_prev⟩
  have hopp := opposite_stub_mem G hconn (by omega) hst (by rw [hkind_ce]; decide)
  have hinv := chain_invariants G hconn (by omega) hst
  have hkc := hinv.2.2.2.2.2.2; rw [hkind_ce] at hkc
  let u' := deg2Seq G w u (chainStop G w u - 1)
  have hu'_mem : u' ∈ coreDeg2Neighbors G w := by
    have hm := ((mem_stubFinset_iff G _).mp hopp.1).2
    dsimp only at hm; rwa [hkc.2.2.1] at hm
  have hu'_ne : u' ≠ u := fun h => hopp.2.1 (Prod.ext hkc.2.2.1 h)
  have hr_eq_pair : coreDeg2Neighbors G w = {u, u'} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [hr2, Finset.card_pair hu'_ne.symm]
  have hstub_eq : stubFinset G = {(w, u), (w, u')} := by
    ext p; rw [mem_stubFinset_iff, hhub_eq, Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp1, hp2⟩; rw [hp1, hr_eq_pair, Finset.mem_insert, Finset.mem_singleton] at hp2
      rcases hp2 with h | h
      · exact Or.inl (Prod.ext hp1 h)
      · exact Or.inr (Prod.ext hp1 h)
    · rintro (rfl | rfl)
      · exact ⟨rfl, hu_mem⟩
      · exact ⟨rfl, hu'_mem⟩
  have hcb_eq : chainBlocks G = {chainVertices G w u} := by
    unfold chainBlocks; rw [hstub_eq, Finset.image_insert, Finset.image_singleton]
    have hveq : chainVertices G w u' = chainVertices G w u := by
      have := hopp.2.2.2.2; rwa [hkc.2.2.1] at this
    simp [hveq]
  -- Canonical partition: `n = 2 + M`, so `M = n - 2`
  have hsum_card := sum_card_canonical_partition G hconn (by omega) ⟨w, hw⟩
  rw [hhub_eq, hcb_eq, Finset.sum_singleton, Finset.sum_singleton, card_hubBlock G hw,
    hp0, hs1, card_chainVertices G hconn (by omega) hst] at hsum_card
  have hM_eq : chainLen G w u = Fintype.card V - 2 := by omega
  -- Hansen–Pedersen excess bound: `RE(G) - n/√2 ≤ Δ(B_w) + Δ(C)`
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
      blockDelta G (hubBlock G w) + blockDelta G (chainVertices G w u) := by
    dsimp only [idx]
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, hhub_eq, hcb_eq,
      Finset.sum_singleton, Finset.sum_singleton]; rfl
  rw [hsplit] at hhp
  -- Exact hub block bound: `Δ(B_w) ≤ √(2/3) + √(1/3) - √2 < -0.02035`
  have hhub_lt : blockDelta G (hubBlock G w) < -0.02035 := by
    have hcw_le : hubCoreParam G w ≤ 1 / 3 := by
      have h := hubCoreParam_le_weighted G hconn (by omega) w
      rw [hr2, hch0, hdw3] at h; norm_num at h; exact h
    have hex := blockDelta_hubBlock_eq G hw
    dsimp only at hex
    rw [if_neg (by omega : ¬1 ≤ (pendantP2Mids G w).card), hdw3, hs1] at hex
    push_cast at hex
    have hsq23 : Real.sqrt (1 / (3 : ℝ) + hubCoreParam G w) < 0.81650 := by
      refine (Real.sqrt_le_sqrt (by linarith : 1 / (3 : ℝ) + hubCoreParam G w ≤ 2 / 3)).trans_lt ?_
      exact sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
    have hsq13 : Real.sqrt (1 / (3 : ℝ)) < 0.57736 :=
      sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
    have h2 : (1 + (1 : ℝ)) / Real.sqrt 2 = 2 * (1 / Real.sqrt 2) := by ring
    linarith [inv_sqrt2_gt]
  -- Cycle-ear bound: `Δ(C) ≤ 2 e_1(3) - Q * ⌊(n - 4) / 4⌋ < -0.123218 - 0.096376 * ⌊(n - 4) / 4⌋`
  have hce_bd := (blockDelta_cycleEar_lt G hconn (by omega) hst hkind_ce).1
  rw [hdw3, hM_eq, show Fintype.card V - 2 - 2 = Fintype.card V - 4 by omega] at hce_bd
  have hq_nn : (0 : ℝ) ≤ (((Fintype.card V - 4) / 4 : ℕ) : ℝ) := by positivity
  have hq_mul : 0.096376 * (((Fintype.card V - 4) / 4 : ℕ) : ℝ) ≤
      fourBlockQ * (((Fintype.card V - 4) / 4 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (le_of_lt fourBlockQ_gt) hq_nn
  have hre_ub : randicEnergy G <
      (Fintype.card V : ℝ) / Real.sqrt 2 - 0.143568 -
        0.096376 * (((Fintype.card V - 4) / 4 : ℕ) : ℝ) := by
    linarith [e1Excess_three_lt]
  -- Now finish ALL `n ≥ 4` (odd `n ≥ 5`, even `n ≥ 12`, and `n ∈ {4, 6, 8, 10}`)!
  unfold GFBConjectureStrict
  set n := Fintype.card V
  by_cases hodd : n % 2 = 1
  · rw [gfbRef_odd hodd (by omega)]
    have hsplit_odd : 2 + ((n : ℝ) - 3) / Real.sqrt 2 =
        (n : ℝ) / Real.sqrt 2 + 2 - 3 * (1 / Real.sqrt 2) := by ring
    linarith [inv_sqrt2_lt]
  · have heven : n % 2 = 0 := by omega
    by_cases hn12 : 12 ≤ n
    · have hfl := gfbRef_even_gt heven hn4
      have h2_r : (2 : ℝ) ≤ (((n - 4) / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ (n - 4) / 4)
      have hfl_eq : 4 + ((n : ℝ) - 6) / Real.sqrt 2 =
          (n : ℝ) / Real.sqrt 2 + 4 - 6 * (1 / Real.sqrt 2) := by ring
      linarith [inv_sqrt2_lt]
    · have hcases : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 := by omega
      rcases hcases with hn_eq | hn_eq | hn_eq | hn_eq
      · -- $n = 4$: $\operatorname{RE} < 4/\sqrt{2} - 0.143 < 3 = \operatorname{gfbRef}(4)$
        rw [hn_eq] at hre_ub ⊢
        rw [gfbRef_four]
        push_cast at hre_ub
        have h4 : (4 : ℝ) / Real.sqrt 2 = 4 * (1 / Real.sqrt 2) := by ring
        linarith [inv_sqrt2_lt]
      · -- $n = 6$: $\operatorname{gfbRef}(6) = \operatorname{RE}(DS_{1,1}) = 2 + \sqrt{5} > 4.236$
        rw [hn_eq] at hre_ub ⊢
        have href6 : gfbRef 6 = randicEnergy (doubleSunGraph 1 1) := by unfold gfbRef; norm_num
        rw [href6, randicEnergy_doubleSunGraph (by norm_num : 1 ≤ 1) (by norm_num : 1 ≤ 1)]
        have hrad6 : dsRad 1 1 = 5 / 4 := by unfold dsRad; norm_num
        rw [hrad6]
        have hsq54 : (1.118 : ℝ) < Real.sqrt (5 / 4) := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
        push_cast at hre_ub ⊢
        have h6 : (6 : ℝ) / Real.sqrt 2 = 6 * (1 / Real.sqrt 2) := by ring
        linarith [inv_sqrt2_lt]
      · -- $n = 8$: $\operatorname{gfbRef}(8) = \operatorname{RE}(DS_{1,2}) > 5.566$
        rw [hn_eq] at hre_ub ⊢
        have href8 : gfbRef 8 = randicEnergy (doubleSunGraph 1 2) := by unfold gfbRef; norm_num
        rw [href8, randicEnergy_doubleSunGraph (by norm_num : 1 ≤ 1) (by norm_num : 1 ≤ 2)]
        have hrad8 : (1.158 : ℝ) < dsRad 1 2 := by
          unfold dsRad
          dsimp only
          push_cast
          have h1 : Real.sqrt (1 / ((1 : ℝ) + 1)) = 1 / Real.sqrt 2 := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; norm_num
          have h2 : Real.sqrt (1 / ((2 : ℝ) + 1)) = 1 / Real.sqrt 3 := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; norm_num
          rw [h1, h2]
          have hinv3_gt : (0.57735 : ℝ) < 1 / Real.sqrt 3 := by
            rw [lt_div_iff₀ (by positivity)]; linarith [sqrt3_lt]
          have hinv3_lt : 1 / Real.sqrt 3 < (0.57736 : ℝ) := by
            rw [div_lt_iff₀ (by positivity)]; linarith [sqrt3_gt]
          nlinarith [inv_sqrt2_gt, inv_sqrt2_lt]
        have hsq8 : (1.076 : ℝ) < Real.sqrt (dsRad 1 2) :=
          (lt_sqrt_of_sq_lt (by norm_num) (by norm_num : (1.076 : ℝ) ^ 2 < 1.158)).trans
            (Real.sqrt_lt_sqrt (by norm_num) hrad8)
        push_cast at hre_ub ⊢
        have h8 : (8 : ℝ) / Real.sqrt 2 = 8 * (1 / Real.sqrt 2) := by ring
        linarith [inv_sqrt2_lt, sqrt2_gt]
      · -- $n = 10$: $\operatorname{gfbRef}(10) = \operatorname{RE}(DS_{2,2}) > 6.936$
        rw [hn_eq] at hre_ub ⊢
        have href10 : gfbRef 10 = randicEnergy (doubleSunGraph 2 2) := by unfold gfbRef; norm_num
        rw [href10, randicEnergy_doubleSunGraph (by norm_num : 1 ≤ 2) (by norm_num : 1 ≤ 2)]
        have hrad10 : dsRad 2 2 = 10 / 9 := by unfold dsRad; norm_num
        rw [hrad10]
        have hsq10 : (1.054 : ℝ) < Real.sqrt (10 / 9) := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
        push_cast at hre_ub ⊢
        have h10 : (10 : ℝ) / Real.sqrt 2 = 10 * (1 / Real.sqrt 2) := by ring
        linarith [inv_sqrt2_lt, sqrt2_gt]

/-- **Complete strict GFB theorem for all lollipop graphs $L_{m, 1}$ ($m \ge 3$)**:
    $\operatorname{RE}(L_{m, 1}) < \operatorname{gfbRef}(m + 1)$ for every $m \ge 3$. -/
theorem gfbStrict_lollipopGraph {m : ℕ} (hm3 : 3 ≤ m) :
    GFBConjectureStrict (lollipopGraph m) := by
  have hconn : (lollipopGraph m).Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hreach0 : ∀ x : Fin (m + 1), (lollipopGraph m).Reachable 0 x := by
      intro x
      by_cases hxm : x.val = m
      · have hx_eq : x = ⟨m, by omega⟩ := Fin.ext hxm
        rw [hx_eq]
        exact SimpleGraph.Adj.reachable ⟨fun h => by have := congr_arg Fin.val h; simp at this; omega,
          Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · have hlt : x.val < m := by omega
        -- Induct on `x.val` along the cycle `0 - 1 - 2 - ... - x.val`
        have hind : ∀ k (hk : k < m), (lollipopGraph m).Reachable 0 ⟨k, by omega⟩ := by
          intro k
          induction k with
          | zero => intro _; exact SimpleGraph.Reachable.refl 0
          | succ k ih =>
              intro hk
              refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
              refine ⟨fun h => by have := congr_arg Fin.val h; dsimp only at this; omega,
                Or.inl ⟨by dsimp only; omega, by dsimp only; exact hk, Or.inl ?_⟩⟩
              exact Nat.mod_eq_of_lt hk
        exact hind x.val hlt
    exact (hreach0 u).symm.trans (hreach0 v)
  have hno12 : HasNo12Edge (lollipopGraph m) := by
    intro u v huv ⟨hdu1, hdv2⟩
    have hu_m : u = ⟨m, by omega⟩ := by
      apply Fin.ext; dsimp only
      by_cases hu0 : u.val = 0
      · have : u = 0 := Fin.ext hu0; rw [this, lollipopGraph_degree_zero hm3] at hdu1; omega
      · by_cases hum : u.val < m
        · have := lollipopGraph_degree_mid hm3 u (by omega) hum; omega
        · omega
    rw [hu_m] at huv
    rcases huv.2 with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨hv0, _⟩
    · dsimp only at h; omega
    · dsimp only at h; omega
    · have hv_eq : v = 0 := Fin.ext hv0
      rw [hv_eq, lollipopGraph_degree_zero hm3] at hdv2; omega
  have hhub_eq : hubFinset (lollipopGraph m) = {0} := by
    ext x; simp only [mem_hubFinset_iff, Finset.mem_singleton]
    constructor
    · intro hge
      apply Classical.byContradiction; intro hx0
      have hx0_val : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
      by_cases hxm : x.val < m
      · have := lollipopGraph_degree_mid hm3 x (by omega) hxm; omega
      · have hx_eq : x = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hx_eq, lollipopGraph_degree_leaf hm3] at hge; omega
    · rintro rfl; rw [lollipopGraph_degree_zero hm3]
  have hs1 : (directLeaves (lollipopGraph m) 0).card = 1 := by
    have heq : directLeaves (lollipopGraph m) 0 = {⟨m, by omega⟩} := by
      ext x; rw [mem_directLeaves_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hadj, hdx1⟩
        apply Fin.ext; dsimp only
        by_cases hx0 : x.val = 0
        · have : x = 0 := Fin.ext hx0; rw [this, lollipopGraph_degree_zero hm3] at hdx1; omega
        · by_cases hxm : x.val < m
          · have := lollipopGraph_degree_mid hm3 x (by omega) hxm; omega
          · omega
      · rintro rfl
        exact ⟨⟨fun h => by have := congr_arg Fin.val h; simp at this; omega,
          Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, lollipopGraph_degree_leaf hm3⟩
    rw [heq, Finset.card_singleton]
  exact gfbStrict_of_singleHub_d3_s1 (lollipopGraph m) hconn (by simp; omega) hno12 hhub_eq
    (lollipopGraph_degree_zero hm3) hs1

end LollipopGraphs

/-! ## 5. Main Theorem: Theorem 4.1 (Graphs Without $(1,2)$-Edges and $\delta(G) \ge 2$) -/

section Theorem41

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Helper for Case 4 of Theorem 4.1: two degree-$3$ hubs each having a degree-$2$ neighbor
    yield $\text{nonLeafEdgeVar}(G) \ge 1/18$. -/
private lemma nonLeafEdgeVar_ge_of_two_d3_hubs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {w₁ w₂ u₁ u₂ : V} (hw12 : w₁ ≠ w₂) (hhub_eq : hubFinset G = {w₁, w₂})
    (hd1 : G.degree w₁ = 3) (hd2 : G.degree w₂ = 3)
    (hu₁_nb : u₁ ∈ G.neighborFinset w₁) (hu₁_d2 : G.degree u₁ = 2)
    (hu₂_nb : u₂ ∈ G.neighborFinset w₂) (hu₂_d2 : G.degree u₂ = 2) :
    (1 / 18 : ℝ) ≤ nonLeafEdgeVar G := by
  unfold nonLeafEdgeVar
  let f : V → ℝ := fun u =>
    ∑ v ∈ (G.neighborFinset u).filter (fun v => 2 ≤ G.degree v),
      (1 / (G.degree u : ℝ) - 1 / (G.degree v : ℝ)) ^ 2
  have hf_nn : ∀ u : V, 0 ≤ f u := fun u => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let Vge2 : Finset V := Finset.univ.filter fun v => 2 ≤ G.degree v
  let V2 : Finset V := Finset.univ.filter fun v => G.degree v = 2
  have hVge2_eq : Vge2 = V2 ∪ hubFinset G := by
    ext u; simp only [Vge2, V2, hubFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hdisj2h : Disjoint V2 (hubFinset G) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [V2, hubFinset, Finset.mem_filter] at h1 h2; omega
  have hsingle_edge : ∀ {a b : V}, b ∈ G.neighborFinset a → G.degree a = 3 → G.degree b = 2 →
      (1 / 36 : ℝ) ≤ f a := by
    intro a b hab hda hdb
    have hmem : b ∈ (G.neighborFinset a).filter (fun v => 2 ≤ G.degree v) :=
      Finset.mem_filter.mpr ⟨hab, by omega⟩
    have h := Finset.single_le_sum (f := fun v => (1 / (G.degree a : ℝ) - 1 / (G.degree v : ℝ)) ^ 2)
      (fun _ _ => sq_nonneg _) hmem
    have hval : (1 / (G.degree a : ℝ) - 1 / (G.degree b : ℝ)) ^ 2 = 1 / 36 := by
      rw [hda, hdb]; norm_num
    exact hval ▸ h
  have hsingle_edge_rev : ∀ {a b : V}, b ∈ G.neighborFinset a → G.degree a = 2 → G.degree b = 3 →
      (1 / 36 : ℝ) ≤ f a := by
    intro a b hab hda hdb
    have hmem : b ∈ (G.neighborFinset a).filter (fun v => 2 ≤ G.degree v) :=
      Finset.mem_filter.mpr ⟨hab, by omega⟩
    have h := Finset.single_le_sum (f := fun v => (1 / (G.degree a : ℝ) - 1 / (G.degree v : ℝ)) ^ 2)
      (fun _ _ => sq_nonneg _) hmem
    have hval : (1 / (G.degree a : ℝ) - 1 / (G.degree b : ℝ)) ^ 2 = 1 / 36 := by
      rw [hda, hdb]; norm_num
    exact hval ▸ h
  have hhub_part : (1 / 18 : ℝ) ≤ ∑ u ∈ hubFinset G, f u := by
    rw [hhub_eq, Finset.sum_pair hw12]
    linarith [hsingle_edge hu₁_nb hd1 hu₁_d2, hsingle_edge hu₂_nb hd2 hu₂_d2]
  have hV2_part : (1 / 18 : ℝ) ≤ ∑ u ∈ V2, f u := by
    have hu₁_V2 : u₁ ∈ V2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁_d2⟩
    have hu₂_V2 : u₂ ∈ V2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂_d2⟩
    have hw₁_nb : w₁ ∈ G.neighborFinset u₁ := mem_nb.mpr (mem_nb.mp hu₁_nb).symm
    have hw₂_nb : w₂ ∈ G.neighborFinset u₂ := mem_nb.mpr (mem_nb.mp hu₂_nb).symm
    by_cases hu12 : u₁ = u₂
    · subst hu12
      have hpair_sub : ({w₁, w₂} : Finset V) ⊆ (G.neighborFinset u₁).filter (fun v => 2 ≤ G.degree v) := by
        intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hw₁_nb, by omega⟩
        · exact Finset.mem_filter.mpr ⟨hw₂_nb, by omega⟩
      have hinner : (1 / 18 : ℝ) ≤ f u₁ := by
        have h := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
          (f := fun v => (1 / (G.degree u₁ : ℝ) - 1 / (G.degree v : ℝ)) ^ 2)
          (fun _ _ _ => sq_nonneg _)
        have hval : ∑ v ∈ ({w₁, w₂} : Finset V), (1 / (G.degree u₁ : ℝ) - 1 / (G.degree v : ℝ)) ^ 2 = 1 / 18 := by
          rw [Finset.sum_pair hw12, hu₁_d2, hd1, hd2]; norm_num
        exact hval ▸ h
      exact hinner.trans (Finset.single_le_sum (fun u _ => hf_nn u) hu₁_V2)
    · have hpair_sub : ({u₁, u₂} : Finset V) ⊆ V2 := by
        intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact hu₁_V2; exact hu₂_V2
      have h := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (f := f) (fun u _ _ => hf_nn u)
      rw [Finset.sum_pair hu12] at h
      linarith [hsingle_edge_rev hw₁_nb hu₁_d2 hd1, hsingle_edge_rev hw₂_nb hu₂_d2 hd2]
  change (1 / 18 : ℝ) ≤ (1 / 2 : ℝ) * ∑ u ∈ Vge2, f u
  rw [hVge2_eq, Finset.sum_union hdisj2h]
  linarith

/-- **Theorem 4.1 (`gfbStrict_of_hasNo12Edge`)**:
    Every connected simple graph $G$ of order $n \ge 4$ containing no $(1,2)$-edge satisfies
    Conjecture 1.2 strictly (`GFBConjectureStrict G`). -/
theorem gfbStrict_of_hasNo12Edge (hconn : G.Connected) (hn4 : 4 ≤ Fintype.card V)
    (hno12 : HasNo12Edge G) :
    GFBConjectureStrict G := by
  -- Exclude stars $K_{1, n-1}$
  by_cases hstar : ∃ w ∈ hubFinset G, (directLeaves G w).card = G.degree w
  · obtain ⟨w, hw, hs⟩ := hstar
    exact gfbStrict_of_all_directLeaves G hconn hn4 hw hs
  push_neg at hstar
  have hs_lt : ∀ w ∈ hubFinset G, (directLeaves G w).card < G.degree w := fun w hw => by
    have hle : (directLeaves G w).card ≤ G.degree w := by
      have := degree_eq_p_add_s_add_k G w; omega
    have hne := hstar w hw
    omega
  -- Exclude cycles $C_n$ (when $V_{\ge 3} = \emptyset$, since $G$ has no $(1,2)$-edges and $n \ge 4$, $G$ cannot be $P_n$)
  by_cases hnohub : hubFinset G = ∅
  · unfold GFBConjectureStrict
    rcases connected_no_hubs_iso_path_or_cycle G hconn (by omega) hnohub with h | h
    · exfalso
      obtain ⟨e⟩ := h
      have h01 : (pathGraph (Fintype.card V)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := Or.inl rfl
      have hd0 : (pathGraph (Fintype.card V)).degree ⟨0, by omega⟩ = 1 :=
        pathGraph_degree_zero (by omega)
      have hd1 : (pathGraph (Fintype.card V)).degree ⟨1, by omega⟩ = 2 :=
        pathGraph_degree_interior ⟨1, by omega⟩ (by norm_num) (by dsimp; omega)
      have hG01 : G.Adj (e.symm ⟨0, by omega⟩) (e.symm ⟨1, by omega⟩) :=
        e.symm.map_rel_iff.mpr h01
      have hGd0 : G.degree (e.symm ⟨0, by omega⟩) = 1 := by
        rw [degree_eq_of_iso e, e.apply_symm_apply, hd0]
      have hGd1 : G.degree (e.symm ⟨1, by omega⟩) = 2 := by
        rw [degree_eq_of_iso e, e.apply_symm_apply, hd1]
      exact hno12 _ _ hG01 ⟨hGd0, hGd1⟩
    · obtain ⟨e⟩ := h
      rw [randicEnergy_iso e]
      exact gfbStrict_cycleGraph hn4
  -- Now `hubFinset G` is nonempty and every `w ∈ hubFinset G` satisfies `deltaLoc (G.degree w) s_w ≥ 0`
  have hloc_nn : ∀ w ∈ hubFinset G, 0 ≤ deltaLoc (G.degree w) (directLeaves G w).card := fun w hw =>
    deltaLoc_nonneg ((mem_hubFinset_iff G w).mp hw) (hs_lt w hw)
  have hD_ge_sum : ∑ w ∈ hubFinset G, deltaLoc (G.degree w) (directLeaves G w).card ≤ degVarDeficit G := by
    unfold degVarDeficit; linarith [nonLeafEdgeVar_nonneg G]
  have hD_nn : 0 ≤ degVarDeficit G :=
    (Finset.sum_nonneg hloc_nn).trans hD_ge_sum
  have hη_nn : (0 : ℝ) ≤ (leafNullity G : ℝ) := by positivity
  -- Case 1: some hub `w` has `s_w ≥ 2`, giving `η ≥ 1 > 0.514719`
  by_cases hs2 : ∃ w ∈ hubFinset G, 2 ≤ (directLeaves G w).card
  · obtain ⟨w, hw, hs2w⟩ := hs2
    apply gfbStrict_of_nullity_add_two_deficit_ge G hconn hn4 hno12
    have h1 : 1 ≤ leafNullity G := by
      unfold leafNullity
      have h := Finset.single_le_sum (f := fun v => (directLeaves G v).card - 1) (fun _ _ => Nat.zero_le _) hw
      dsimp only at h; omega
    have h1_r : (1 : ℝ) ≤ leafNullity G := by exact_mod_cast h1
    linarith
  push_neg at hs2
  -- Now `s_w ≤ 1` for all `w ∈ hubFinset G`
  -- Case 2: some hub `w` has `d_w ≥ 4`
  by_cases hd4_ex : ∃ w ∈ hubFinset G, 4 ≤ G.degree w
  · obtain ⟨w, hw, hdw4⟩ := hd4_ex
    apply gfbStrict_of_nullity_add_two_deficit_ge G hconn hn4 hno12
    by_cases hsw1 : (directLeaves G w).card = 1
    · -- `δ_loc(w) ≥ 1/4 + 1/16 = 5/16`, so `2D ≥ 5/8 = 0.625`
      have hloc_w : (5 / 16 : ℝ) ≤ deltaLoc (G.degree w) (directLeaves G w).card := by
        have h := deltaLoc_ge_of_d_ge_four (s := (directLeaves G w).card) hdw4
        have hs1_r : ((directLeaves G w).card : ℝ) = 1 := by exact_mod_cast hsw1
        linarith
      have hsum_ge : deltaLoc (G.degree w) (directLeaves G w).card ≤
          ∑ v ∈ hubFinset G, deltaLoc (G.degree v) (directLeaves G v).card :=
        Finset.single_le_sum hloc_nn hw
      linarith
    · have hsw0 : (directLeaves G w).card = 0 := by have := hs2 w hw; omega
      by_cases h2hub : 2 ≤ (hubFinset G).card
      · -- Another hub `w' ≠ w` contributes `≥ 1/9`, so `2D ≥ 2*(1/4 + 1/9) = 13/18 > 0.72`
        have her_pos : 0 < ((hubFinset G).erase w).card := by
          rw [Finset.card_erase_of_mem hw]; omega
        obtain ⟨w', hw'_er⟩ := Finset.card_pos.mp her_pos
        rw [Finset.mem_erase] at hw'_er
        have hloc_w : (1 / 4 : ℝ) ≤ deltaLoc (G.degree w) (directLeaves G w).card := by
          have := deltaLoc_ge_of_d_ge_four (s := (directLeaves G w).card) hdw4
          have : (0 : ℝ) ≤ (directLeaves G w).card := by positivity
          linarith
        have hloc_w' : (1 / 9 : ℝ) ≤ deltaLoc (G.degree w') (directLeaves G w').card := by
          have hdw'3 : 3 ≤ G.degree w' := (mem_hubFinset_iff G w').mp hw'_er.2
          by_cases h4' : 4 ≤ G.degree w'
          · have := deltaLoc_ge_of_d_ge_four (s := (directLeaves G w').card) h4'
            have : (0 : ℝ) ≤ (directLeaves G w').card := by positivity
            linarith
          · have h3' : G.degree w' = 3 := by omega
            have hs' : (directLeaves G w').card ≤ 1 := by have := hs2 w' hw'_er.2; omega
            rw [h3']
            interval_cases (directLeaves G w').card
            · rw [deltaLoc_d3_s0]; norm_num
            · rw [deltaLoc_d3_s1]
        have hpair_sub : ({w, w'} : Finset V) ⊆ hubFinset G := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hw; exact hw'_er.2
        have hsum_ge : deltaLoc (G.degree w) (directLeaves G w).card +
            deltaLoc (G.degree w') (directLeaves G w').card ≤
            ∑ v ∈ hubFinset G, deltaLoc (G.degree v) (directLeaves G v).card := by
          have h := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
            (f := fun v => deltaLoc (G.degree v) (directLeaves G v).card) (fun v hv _ => hloc_nn v hv)
          rwa [Finset.sum_pair hw'_er.1.symm] at h
        linarith
      · -- Unique hub `V_{\ge 3} = {w}`, `s_w = 0`, `d_w ≥ 4`: all `d_w` neighbors of `w` have degree `2`!
        have hhub_eq : hubFinset G = {w} := by
          have hcard1 : (hubFinset G).card = 1 := by
            have hne := Finset.nonempty_iff_ne_empty.mpr hnohub
            have := Finset.card_pos.mpr hne; omega
          obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hcard1
          have : w = w₀ := by rw [hw₀, Finset.mem_singleton] at hw; exact hw
          rwa [← this] at hw₀
        have hall_nb2 : ∀ u ∈ G.neighborFinset w, G.degree u = 2 := by
          intro u hu
          have hpos := degree_pos_of_connected G hconn (by omega) u
          have hne1 : G.degree u ≠ 1 := fun h1 => by
            have hu_dl : u ∈ directLeaves G w := (mem_directLeaves_iff G w u).mpr ⟨mem_nb.mp hu, h1⟩
            rw [Finset.card_eq_zero.mp hsw0] at hu_dl
            exact Finset.not_mem_empty _ hu_dl
          have hlt3 : G.degree u < 3 := by
            apply Classical.byContradiction; intro hge; push_neg at hge
            have hu_hub : u ∈ hubFinset G := (mem_hubFinset_iff G u).mpr hge
            rw [hhub_eq, Finset.mem_singleton] at hu_hub
            exact G.loopless w (hu_hub ▸ (mem_nb.mp hu).symm)
          omega
        have hrow_ge : (1 / 2 : ℝ) * ((G.degree w : ℝ) * (1 / (G.degree w : ℝ) - 1 / 2) ^ 2) ≤
            nonLeafEdgeVar G := by
          unfold nonLeafEdgeVar
          have hw_ge2 : w ∈ Finset.univ.filter (fun v => 2 ≤ G.degree v) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have hsingle := Finset.single_le_sum
            (f := fun u => ∑ v ∈ (G.neighborFinset u).filter (fun v => 2 ≤ G.degree v),
              (1 / (G.degree u : ℝ) - 1 / (G.degree v : ℝ)) ^ 2)
            (fun u _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hw_ge2
          dsimp only at hsingle
          have hfil_eq : (G.neighborFinset w).filter (fun v => 2 ≤ G.degree v) = G.neighborFinset w := by
            ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hu; rw [hall_nb2 u hu]
          have hrow_val : ∑ v ∈ (G.neighborFinset w).filter (fun v => 2 ≤ G.degree v),
              (1 / (G.degree w : ℝ) - 1 / (G.degree v : ℝ)) ^ 2 =
              (G.degree w : ℝ) * (1 / (G.degree w : ℝ) - 1 / 2) ^ 2 := by
            rw [hfil_eq]
            have ht : ∀ v ∈ G.neighborFinset w,
                (1 / (G.degree w : ℝ) - 1 / (G.degree v : ℝ)) ^ 2 =
                  (1 / (G.degree w : ℝ) - 1 / 2) ^ 2 := fun v hv => by
              rw [hall_nb2 v hv]; norm_num
            rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
          rw [hrow_val] at hsingle
          linarith
        have hdw_r : (4 : ℝ) ≤ G.degree w := by exact_mod_cast hdw4
        have hinv_le : 1 / (G.degree w : ℝ) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) hdw_r
        have hvar_ge : (1 / 8 : ℝ) ≤ nonLeafEdgeVar G := by nlinarith
        have hloc_w : (1 / 4 : ℝ) ≤ deltaLoc (G.degree w) (directLeaves G w).card := by
          have := deltaLoc_ge_of_d_ge_four (s := (directLeaves G w).card) hdw4
          have : (0 : ℝ) ≤ (directLeaves G w).card := by positivity
          linarith
        have hsum_ge : deltaLoc (G.degree w) (directLeaves G w).card ≤
            ∑ v ∈ hubFinset G, deltaLoc (G.degree v) (directLeaves G v).card :=
          Finset.single_le_sum hloc_nn hw
        unfold degVarDeficit
        linarith
  push_neg at hd4_ex
  -- Now EVERY hub `w ∈ hubFinset G` has `G.degree w = 3` and `(directLeaves G w).card ≤ 1`!
  have hall_d3 : ∀ w ∈ hubFinset G, G.degree w = 3 := fun w hw => by
    have := (mem_hubFinset_iff G w).mp hw
    have := hd4_ex w hw; omega
  have hall_loc_ge : ∀ w ∈ hubFinset G, (1 / 9 : ℝ) ≤ deltaLoc (G.degree w) (directLeaves G w).card := by
    intro w hw
    rw [hall_d3 w hw]
    have hs1 : (directLeaves G w).card ≤ 1 := by have := hs2 w hw; omega
    interval_cases (directLeaves G w).card
    · rw [deltaLoc_d3_s0]; norm_num
    · rw [deltaLoc_d3_s1]
  -- Case 3: `|V_{\ge 3}| ≥ 3`, giving `2D ≥ 6/9 = 2/3 > 0.514719`
  by_cases h3hub : 3 ≤ (hubFinset G).card
  · apply gfbStrict_of_nullity_add_two_deficit_ge G hconn hn4 hno12
    have hsum_ge : ((hubFinset G).card : ℝ) * (1 / 9) ≤
        ∑ w ∈ hubFinset G, deltaLoc (G.degree w) (directLeaves G w).card := by
      calc ((hubFinset G).card : ℝ) * (1 / 9)
          = ∑ _w ∈ hubFinset G, (1 / 9 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ hubFinset G, deltaLoc (G.degree w) (directLeaves G w).card :=
            Finset.sum_le_sum hall_loc_ge
    have h3_r : (3 : ℝ) ≤ (hubFinset G).card := by exact_mod_cast h3hub
    linarith
  -- Handshaking parity: `∑_{w ∈ hubFinset G} (3 + s_w)` is even!
  have hhand_even : Even (∑ w ∈ hubFinset G, (3 + (directLeaves G w).card)) := by
    have hpos : ∀ v : V, 1 ≤ G.degree v := fun v => degree_pos_of_connected G hconn (by omega) v
    let V1 : Finset V := Finset.univ.filter fun v => G.degree v = 1
    let V2 : Finset V := Finset.univ.filter fun v => G.degree v = 2
    have hV1_biUnion : V1 = (hubFinset G).biUnion (directLeaves G) := by
      ext u; simp only [V1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hdu
        obtain ⟨w, hw, _⟩ := leaf_unique_hub_of_hasNo12Edge G hconn hn4 hno12 hdu
        exact ⟨w, hw⟩
      · rintro ⟨w, _, hu⟩; exact ((mem_directLeaves_iff G w u).mp hu).2
    have hV1_disj : (hubFinset G : Set V).PairwiseDisjoint (directLeaves G) := fun w₁ _ w₂ _ hne =>
      directLeaves_disjoint G hne
    have hV1_card : V1.card = ∑ w ∈ hubFinset G, (directLeaves G w).card := by
      rw [hV1_biUnion, Finset.card_biUnion hV1_disj]
    have hdisj12 : Disjoint V1 V2 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [V1, V2, Finset.mem_filter] at h1 h2; omega
    have hdisj12_hub : Disjoint (V1 ∪ V2) (hubFinset G) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [V1, V2, hubFinset, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with h | h <;> omega
    have huniv_part : (Finset.univ : Finset V) = V1 ∪ V2 ∪ hubFinset G := by
      ext u; simp only [Finset.mem_univ, Finset.mem_union, V1, V2, hubFinset, Finset.mem_filter,
        true_and, true_iff]
      have := hpos u; omega
    have hsum_deg : ∑ v : V, G.degree v =
        2 * V2.card + ∑ w ∈ hubFinset G, (3 + (directLeaves G w).card) := by
      change ∑ v ∈ (Finset.univ : Finset V), G.degree v = _
      rw [huniv_part, Finset.sum_union hdisj12_hub, Finset.sum_union hdisj12]
      have hs1 : ∑ v ∈ V1, G.degree v = V1.card := by
        rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2), Finset.sum_const, smul_eq_mul, mul_one]
      have hs2 : ∑ v ∈ V2, G.degree v = 2 * V2.card := by
        rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2), Finset.sum_const, smul_eq_mul, mul_comm]
      have hs3 : ∑ w ∈ hubFinset G, G.degree w = ∑ _w ∈ hubFinset G, 3 :=
        Finset.sum_congr rfl hall_d3
      rw [hs1, hs2, hs3, hV1_card, Finset.sum_add_distrib]
      omega
    have htwice : Even (∑ v : V, G.degree v) := by
      rw [G.sum_degrees_eq_twice_card_edges]; exact even_two_mul _
    rw [hsum_deg] at htwice
    rcases htwice with ⟨k, hk⟩
    exact ⟨k - V2.card, by omega⟩
  -- Case 4: `|V_{\ge 3}| = 2`
  by_cases h2hub : (hubFinset G).card = 2
  · apply gfbStrict_of_nullity_add_two_deficit_ge G hconn hn4 hno12
    obtain ⟨w₁, w₂, hw12, hhub_eq⟩ := Finset.card_eq_two.mp h2hub
    have hw₁ : w₁ ∈ hubFinset G := by rw [hhub_eq]; simp
    have hw₂ : w₂ ∈ hubFinset G := by rw [hhub_eq]; simp
    have hd1 : G.degree w₁ = 3 := hall_d3 w₁ hw₁
    have hd2 : G.degree w₂ = 3 := hall_d3 w₂ hw₂
    have hs1_le : (directLeaves G w₁).card ≤ 1 := by have := hs2 w₁ hw₁; omega
    have hs2_le : (directLeaves G w₂).card ≤ 1 := by have := hs2 w₂ hw₂; omega
    rw [hhub_eq, Finset.sum_pair hw12] at hhand_even
    have hpar : ((directLeaves G w₁).card = 0 ∧ (directLeaves G w₂).card = 0) ∨
        ((directLeaves G w₁).card = 1 ∧ (directLeaves G w₂).card = 1) := by
      rcases hhand_even with ⟨k, hk⟩; omega
    rcases hpar with ⟨h10, h20⟩ | ⟨h11, h21⟩
    · -- `s_{w₁} = s_{w₂} = 0`: `2D ≥ 2*(1/6 + 1/6) = 2/3 > 0.514719`
      have hsum_eq : ∑ w ∈ hubFinset G, deltaLoc (G.degree w) (directLeaves G w).card = 1 / 3 := by
        rw [hhub_eq, Finset.sum_pair hw12, hd1, hd2, h10, h20, deltaLoc_d3_s0]; norm_num
      linarith
    · -- `s_{w₁} = s_{w₂} = 1`: each of `w₁, w₂` has ≥ 1 neighbor of degree 2!
      have hsum_eq : ∑ w ∈ hubFinset G, deltaLoc (G.degree w) (directLeaves G w).card = 2 / 9 := by
        rw [hhub_eq, Finset.sum_pair hw12, hd1, hd2, h11, h21, deltaLoc_d3_s1]; norm_num
      have hex_deg2 : ∀ w ∈ hubFinset G, ∃ u ∈ G.neighborFinset w, G.degree u = 2 := by
        intro w hw
        have hdw3 : G.degree w = 3 := hall_d3 w hw
        have hsw1 : (directLeaves G w).card = 1 := by
          rw [hhub_eq, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl; exact h11; exact h21
        have hsub : directLeaves G w ⊆ G.neighborFinset w := fun x hx =>
          mem_nb.mpr ((mem_directLeaves_iff G w x).mp hx).1
        let rem := (G.neighborFinset w \ directLeaves G w) \ hubFinset G
        have hrem_pos : 0 < rem.card := by
          have hcard1 : (G.neighborFinset w \ directLeaves G w).card = 2 := by
            rw [Finset.card_sdiff hsub, G.card_neighborFinset_eq_degree, hdw3, hsw1]
          have hcard_inter : ((G.neighborFinset w \ directLeaves G w) ∩ hubFinset G).card ≤ 1 := by
            have hsub_er : (G.neighborFinset w \ directLeaves G w) ∩ hubFinset G ⊆ (hubFinset G).erase w := by
              intro x hx
              rw [Finset.mem_inter, Finset.mem_sdiff] at hx
              refine Finset.mem_erase.mpr ⟨fun hxw => G.loopless w (hxw ▸ (mem_nb.mp hx.1.1).symm), hx.2⟩
            have h1 := Finset.card_le_card hsub_er
            rw [Finset.card_erase_of_mem hw, h2hub] at h1; exact h1
          have hsdiff := Finset.card_sdiff_add_card_inter (G.neighborFinset w \ directLeaves G w) (hubFinset G)
          dsimp only [rem]; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hrem_pos
        simp only [rem, Finset.mem_sdiff] at hu
        refine ⟨u, hu.1.1, ?_⟩
        have hpos := degree_pos_of_connected G hconn (by omega) u
        have hne1 : G.degree u ≠ 1 := fun h1 =>
          hu.1.2 ((mem_directLeaves_iff G w u).mpr ⟨mem_nb.mp hu.1.1, h1⟩)
        have hlt3 : G.degree u < 3 := by
          apply Classical.byContradiction; intro hge; push_neg at hge
          exact hu.2 ((mem_hubFinset_iff G u).mpr hge)
        omega
      obtain ⟨u₁, hu₁_nb, hu₁_d2⟩ := hex_deg2 w₁ hw₁
      obtain ⟨u₂, hu₂_nb, hu₂_d2⟩ := hex_deg2 w₂ hw₂
      have hvar_ge := nonLeafEdgeVar_ge_of_two_d3_hubs G hw12 hhub_eq hd1 hd2 hu₁_nb hu₁_d2 hu₂_nb hu₂_d2
      unfold degVarDeficit
      linarith
  -- Case 5: Unique remaining case `|V_{\ge 3}| = 1`, `d_w = 3`, `s_w = 1` (lollipop graph $L_{n-1, 1}$)!
  have h1hub : (hubFinset G).card = 1 := by
    have hne := Finset.nonempty_iff_ne_empty.mpr hnohub
    have := Finset.card_pos.mpr hne; omega
  obtain ⟨w, hhub_eq⟩ := Finset.card_eq_one.mp h1hub
  have hw : w ∈ hubFinset G := by rw [hhub_eq]; simp
  have hdw3 : G.degree w = 3 := hall_d3 w hw
  have hsw_le1 : (directLeaves G w).card ≤ 1 := by have := hs2 w hw; omega
  rw [hhub_eq, Finset.sum_singleton] at hhand_even
  have hsw1 : (directLeaves G w).card = 1 := by
    rcases hhand_even with ⟨k, hk⟩; omega
  exact gfbStrict_of_singleHub_d3_s1 G hconn hn4 hno12 hhub_eq hdw3 hsw1

/-- **Theorem 4.1 (Minimum Degree Corollary)**:
    Every connected simple graph $G$ of order $n \ge 4$ with minimum degree $\delta(G) \ge 2$
    satisfies Conjecture 1.2 strictly (`GFBConjectureStrict G`). -/
theorem gfbStrict_of_minDegree_ge_two (hconn : G.Connected) (hn4 : 4 ≤ Fintype.card V)
    (hmin : ∀ v : V, 2 ≤ G.degree v) :
    GFBConjectureStrict G :=
  gfbStrict_of_hasNo12Edge G hconn hn4 fun u _ _ ⟨h1, _⟩ => by have := hmin u; omega

end Theorem41

end RandicEnergy
