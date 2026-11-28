import RandicEnergy.Defs

/-!
# Canonical Block Decomposition of Connected Simple Graphs (Section 3.1)

This module formalizes the structural graph-theoretic foundation of Section 3:
1. **$\Delta(G) \le 2$ classification** (`connected_deg_le_two_iso_path_or_cycle`):
   every connected simple graph of order $n \ge 3$ with $\Delta(G) \le 2$ is isomorphic
   to $P_n$ or $C_n$ (and for $n = 2$, to $P_2$).
2. **Hub blocks** $B_w$ ($w \in V_{\ge 3}(G)$):
   classification of incident edges into $p_w$ pendant $P_2$-paths, $s_w$ direct leaves,
   and $k_w = d_w - p_w - s_w$ core edges ($r_w$ to degree-$2$ vertices and $k_w - r_w$ to $V_{\ge 3}$),
   with $|B_w| = 1 + 2p_w + s_w$ and pairwise disjointness across distinct hubs.
3. **Stub-based canonical chain decomposition** of $V(G) \setminus \bigcup_{w \in V_{\ge 3}} B_w$:
   disjoint decomposition into internal paths $P_L^{\mathrm{int}}$ ($L \ge 1$),
   cycle-ears $P_M^{\mathrm{cyc}}$ ($M \ge 2$), and pendant paths $P_L^{\mathrm{pend}}$ ($L \ge 3$),
   with exact fiber cardinalities ($2, 2, 1$) over the directed stub set `stubFinset G`.
4. **Multi-hub single-core-edge lemma** (`single_core_deg2_is_internalPath`):
   when $|V_{\ge 3}(G)| \ge 2$ and $k_w = r_w = 1$, the unique core edge at $w$ lies on an
   internal path.
-/

namespace RandicEnergy

set_option linter.unusedSectionVars false

open scoped BigOperators

lemma mem_nb {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ G.neighborFinset v ↔ G.Adj v w := G.mem_neighborFinset v w

section BasicDegrees

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a connected graph on at least $2$ vertices, every vertex has degree $\ge 1$. -/
lemma degree_pos_of_connected (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ G.degree v := by
  have hne : ∃ u : V, u ≠ v := by
    apply Classical.byContradiction; intro h
    push_neg at h
    have hcard : Fintype.card V ≤ 1 := by
      rw [← Finset.card_univ]
      have hsub : (Finset.univ : Finset V) ⊆ {v} := fun x _ => Finset.mem_singleton.mpr (h x)
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨u, huv⟩ := hne
  obtain ⟨p⟩ := hconn v u
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ =>
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, mem_nb.mpr hadj⟩

/-- A vertex of degree $1$ has a unique neighbor. -/
lemma existsUnique_adj_of_degree_eq_one {v : V} (hd : G.degree v = 1) :
    ∃! u : V, G.Adj v u := by
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_one] at hd
  obtain ⟨u, hu⟩ := hd
  refine ⟨u, ?_, ?_⟩
  · have : u ∈ G.neighborFinset v := by rw [hu]; simp
    exact mem_nb.mp this
  · intro x hx
    have : x ∈ G.neighborFinset v := mem_nb.mpr hx
    rw [hu, Finset.mem_singleton] at this
    exact this

/-- A vertex of degree $2$ adjacent to `prev` has a unique other neighbor `next ≠ prev`. -/
lemma existsUnique_other_adj_of_degree_eq_two {prev v : V}
    (hd : G.degree v = 2) (hadj : G.Adj prev v) :
    ∃! w : V, G.Adj v w ∧ w ≠ prev := by
  have hmem : prev ∈ G.neighborFinset v := mem_nb.mpr hadj.symm
  have hcard : (G.neighborFinset v).card = 2 := by
    rwa [G.card_neighborFinset_eq_degree]
  have hcard_erase : ((G.neighborFinset v).erase prev).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, hcard]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard_erase
  refine ⟨w, ?_, ?_⟩
  · have hwm : w ∈ (G.neighborFinset v).erase prev := by rw [hw]; simp
    rw [Finset.mem_erase, G.mem_neighborFinset] at hwm
    exact ⟨hwm.2, hwm.1⟩
  · intro x ⟨hxadj, hxne⟩
    have hxm : x ∈ (G.neighborFinset v).erase prev :=
      Finset.mem_erase.mpr ⟨hxne, mem_nb.mpr hxadj⟩
    rw [hw, Finset.mem_singleton] at hxm
    exact hxm

/-- For a degree-$2$ vertex `v` adjacent to `a` and `b` with `a ≠ b`, its neighbor set is `{a, b}`. -/
lemma neighborFinset_eq_pair_of_degree_eq_two {v a b : V}
    (hd : G.degree v = 2) (ha : G.Adj v a) (hb : G.Adj v b) (hne : a ≠ b) :
    G.neighborFinset v = {a, b} := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases hxa : x = a
    · exact Or.inl hxa
    · right
      have huniq := existsUnique_other_adj_of_degree_eq_two G hd ha.symm
      exact huniq.unique ⟨mem_nb.mp hx, hxa⟩ ⟨hb, hne.symm⟩
  · rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree, hd]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- If a nonempty subset $S \subseteq V$ is closed under adjacency in a connected graph $G$, then $S = \mathrm{univ}$. -/
lemma finset_eq_univ_of_adj_closed (hconn : G.Connected) {S : Finset V}
    (hne : S.Nonempty) (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) :
    S = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨s, hs⟩ := hne
  obtain ⟨p⟩ := hconn s x
  induction p with
  | nil => exact hs
  | @cons a b c hab _ ih => exact ih (hclosed a hs b hab)

end BasicDegrees

/-! ## 1. Deterministic Degree-$2$ Walk Tracer -/

section Deg2Trace

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Given `prev` and `curr`, returns a neighbor of `curr` distinct from `prev` (if one exists). -/
noncomputable def nextDeg2 (prev curr : V) : V :=
  if h : ∃ v, G.Adj curr v ∧ v ≠ prev then Classical.choose h else prev

lemma nextDeg2_adj_and_ne {prev curr : V} (hd : G.degree curr = 2) (hadj : G.Adj prev curr) :
    G.Adj curr (nextDeg2 G prev curr) ∧ nextDeg2 G prev curr ≠ prev := by
  have hex : ∃ v, G.Adj curr v ∧ v ≠ prev := by
    obtain ⟨w, hw, _⟩ := existsUnique_other_adj_of_degree_eq_two G hd hadj
    exact ⟨w, hw⟩
  unfold nextDeg2
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma nextDeg2_eq_of_adj_ne {prev curr w : V} (hd : G.degree curr = 2) (hadj : G.Adj prev curr)
    (hw : G.Adj curr w) (hne : w ≠ prev) :
    nextDeg2 G prev curr = w := by
  have huniq := existsUnique_other_adj_of_degree_eq_two G hd hadj
  exact huniq.unique (nextDeg2_adj_and_ne G hd hadj) ⟨hw, hne⟩

/-- Pair state of the deterministic degree-$2$ walk starting from `(prev, curr)`. -/
noncomputable def deg2Step (prev curr : V) : ℕ → V × V
  | 0 => (prev, curr)
  | k + 1 =>
    let p := deg2Step prev curr k
    (p.2, nextDeg2 G p.1 p.2)

/-- Vertex sequence of the deterministic degree-$2$ walk starting from `prev → curr`. -/
noncomputable def deg2Seq (prev curr : V) : ℕ → V
  | 0 => prev
  | k + 1 => (deg2Step G prev curr k).2

@[simp] lemma deg2Seq_zero (prev curr : V) : deg2Seq G prev curr 0 = prev := rfl
@[simp] lemma deg2Seq_one (prev curr : V) : deg2Seq G prev curr 1 = curr := rfl

lemma deg2Step_fst (prev curr : V) : ∀ k, (deg2Step G prev curr k).1 = deg2Seq G prev curr k
  | 0 => rfl
  | _ + 1 => rfl

lemma deg2Step_snd (prev curr : V) (k : ℕ) :
    (deg2Step G prev curr k).2 = deg2Seq G prev curr (k + 1) := rfl

lemma deg2Seq_add_two (prev curr : V) (k : ℕ) :
    deg2Seq G prev curr (k + 2) =
      nextDeg2 G (deg2Seq G prev curr k) (deg2Seq G prev curr (k + 1)) := by
  simp only [deg2Seq, deg2Step, deg2Step_fst]

/-- Along degree-$2$ vertices, `deg2Seq` takes valid non-backtracking edges. -/
lemma deg2Seq_adj_and_ne {prev curr : V} (hadj : G.Adj prev curr) :
    ∀ k, (∀ i, 1 ≤ i → i ≤ k → G.degree (deg2Seq G prev curr i) = 2) →
      (∀ i ≤ k, G.Adj (deg2Seq G prev curr i) (deg2Seq G prev curr (i + 1))) ∧
      (∀ i, 1 ≤ i → i ≤ k → deg2Seq G prev curr (i + 1) ≠ deg2Seq G prev curr (i - 1))
  | 0, _ => ⟨fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; simpa using hadj, fun i h1 h0 => by omega⟩
  | k + 1, hdeg => by
      have ih := deg2Seq_adj_and_ne hadj k (fun i h1 h2 => hdeg i h1 (by omega))
      have hk_adj : G.Adj (deg2Seq G prev curr k) (deg2Seq G prev curr (k + 1)) := ih.1 k (le_refl k)
      have hk_deg : G.degree (deg2Seq G prev curr (k + 1)) = 2 := hdeg (k + 1) (by omega) (le_refl _)
      have hstep := nextDeg2_adj_and_ne G hk_deg hk_adj
      rw [← deg2Seq_add_two G prev curr k] at hstep
      refine ⟨fun i hi => ?_, fun i h1 hi => ?_⟩
      · by_cases hik : i ≤ k
        · exact ih.1 i hik
        · have : i = k + 1 := by omega
          subst this; exact hstep.1
      · by_cases hik : i ≤ k
        · exact ih.2 i h1 hik
        · have : i = k + 1 := by omega
          subst this; simpa using hstep.2

/-- Fundamental no-interior-repeat lemma: at the FIRST repeated vertex `f j = f i` (`i < j`),
    necessarily `i = 0`. -/
lemma deg2Seq_first_repeat_eq_zero {prev curr : V} (hadj : G.Adj prev curr) {m : ℕ}
    (hdeg : ∀ i, 1 ≤ i → i < m → G.degree (deg2Seq G prev curr i) = 2)
    {i j : ℕ} (hij : i < j) (hjm : j ≤ m)
    (heq : deg2Seq G prev curr i = deg2Seq G prev curr j)
    (hmin : ∀ a b, a < b → b < j → deg2Seq G prev curr a ≠ deg2Seq G prev curr b) :
    i = 0 := by
  apply Classical.byContradiction; intro hi0
  have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
  have hprops := deg2Seq_adj_and_ne G hadj (m - 1) (fun t h1 h2 => hdeg t h1 (by omega))
  have hadj_j : G.Adj (deg2Seq G prev curr (j - 1)) (deg2Seq G prev curr j) := by
    have := hprops.1 (j - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this
  rw [← heq] at hadj_j
  have hdi : G.degree (deg2Seq G prev curr i) = 2 := hdeg i hi1 (by omega)
  have hadj_im : G.Adj (deg2Seq G prev curr i) (deg2Seq G prev curr (i - 1)) := by
    have := hprops.1 (i - 1) (by omega)
    rw [Nat.sub_add_cancel hi1] at this
    exact this.symm
  have hadj_ip : G.Adj (deg2Seq G prev curr i) (deg2Seq G prev curr (i + 1)) :=
    hprops.1 i (by omega)
  have hne_mp : deg2Seq G prev curr (i + 1) ≠ deg2Seq G prev curr (i - 1) :=
    hprops.2 i hi1 (by omega)
  have hnb := neighborFinset_eq_pair_of_degree_eq_two G hdi hadj_im hadj_ip hne_mp.symm
  have hmem : deg2Seq G prev curr (j - 1) ∈ G.neighborFinset (deg2Seq G prev curr i) :=
    mem_nb.mpr hadj_j.symm
  rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h2
  · exact hmin (i - 1) (j - 1) (by omega) (by omega) h1.symm
  · by_cases hcase : i + 1 < j - 1
    · exact hmin (i + 1) (j - 1) hcase (by omega) h2.symm
    · by_cases hcase2 : i + 1 = j - 1
      · have hj_eq : j = i + 2 := by omega
        have hne2 := hprops.2 (i + 1) (by omega) (by omega)
        have : deg2Seq G prev curr (i + 2) ≠ deg2Seq G prev curr i := by simpa using hne2
        rw [← hj_eq] at this
        exact this heq.symm
      · have hj_eq : j = i + 1 := by omega
        rw [hj_eq] at heq
        exact G.loopless _ (heq ▸ hadj_ip)

/-- If all `f 1, ..., f (m-1)` have degree $2$ and none of `f 1, ..., f (m-1)` equals `f 0`,
    then `f` is injective on `0, ..., m - 1` (and on `1, ..., m` if `f m ≠ f 0`). -/
lemma deg2Seq_inj_of_no_return {prev curr : V} (hadj : G.Adj prev curr) {m : ℕ}
    (hdeg : ∀ i, 1 ≤ i → i < m → G.degree (deg2Seq G prev curr i) = 2)
    (hno0 : ∀ k, 1 ≤ k → k < m → deg2Seq G prev curr k ≠ prev) :
    ∀ a b, a < b → b < m → deg2Seq G prev curr a ≠ deg2Seq G prev curr b := by
  intro a b hab hbm
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    intro heq
    have ha0 := deg2Seq_first_repeat_eq_zero G hadj hdeg hab (by omega) heq
      (fun x y hxy hyb => ih y hyb x hxy (by omega))
    subst ha0
    exact hno0 b (by omega) hbm heq.symm

/-- Reversibility of `deg2Seq` along a degree-$2$ segment. -/
lemma deg2Seq_reverse {prev curr : V} (hadj : G.Adj prev curr) {m : ℕ} (hm : 1 ≤ m)
    (hdeg : ∀ i, 1 ≤ i → i < m → G.degree (deg2Seq G prev curr i) = 2) :
    ∀ k ≤ m, deg2Seq G (deg2Seq G prev curr m) (deg2Seq G prev curr (m - 1)) k =
      deg2Seq G prev curr (m - k) := by
  have hprops := deg2Seq_adj_and_ne G hadj (m - 1) (fun t h1 h2 => hdeg t h1 (by omega))
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkm
    match k with
    | 0 => simp
    | 1 => simp
    | r + 2 =>
      rw [deg2Seq_add_two, ih r (by omega) (by omega), ih (r + 1) (by omega) (by omega)]
      have hm_r : 1 ≤ m - (r + 1) := by omega
      have hm_r_lt : m - (r + 1) < m := by omega
      have hd : G.degree (deg2Seq G prev curr (m - (r + 1))) = 2 := hdeg _ hm_r hm_r_lt
      have hadj1 : G.Adj (deg2Seq G prev curr (m - r)) (deg2Seq G prev curr (m - (r + 1))) := by
        have := hprops.1 (m - (r + 1)) (by omega)
        have hidx : m - (r + 1) + 1 = m - r := by omega
        rw [hidx] at this
        exact this.symm
      have hadj2 : G.Adj (deg2Seq G prev curr (m - (r + 1))) (deg2Seq G prev curr (m - (r + 2))) := by
        have := hprops.1 (m - (r + 2)) (by omega)
        have hidx : m - (r + 2) + 1 = m - (r + 1) := by omega
        rw [hidx] at this
        exact this.symm
      have hne : deg2Seq G prev curr (m - (r + 2)) ≠ deg2Seq G prev curr (m - r) := by
        have := hprops.2 (m - (r + 1)) hm_r (by omega)
        have h1 : m - (r + 1) + 1 = m - r := by omega
        have h2 : m - (r + 1) - 1 = m - (r + 2) := by omega
        rw [h1, h2] at this
        exact this.symm
      exact nextDeg2_eq_of_adj_ne G hd hadj1 hadj2 hne

/-- Any non-backtracking walk starting `(prev, curr)` through degree-$2$ vertices coincides with `deg2Seq`. -/
lemma walk_eq_deg2Seq {prev curr : V} {k : ℕ} (p : ℕ → V)
    (hp0 : p 0 = prev) (hp1 : p 1 = curr)
    (hadj : ∀ i < k, G.Adj (p i) (p (i + 1)))
    (hne : ∀ i, 1 ≤ i → i < k → p (i + 1) ≠ p (i - 1))
    (hdeg : ∀ i, 1 ≤ i → i < k → G.degree (p i) = 2) :
    ∀ i ≤ k, p i = deg2Seq G prev curr i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hik
    match i with
    | 0 => simpa using hp0
    | 1 => simpa using hp1
    | r + 2 =>
      rw [deg2Seq_add_two, ← ih r (by omega) (by omega), ← ih (r + 1) (by omega) (by omega)]
      symm
      exact nextDeg2_eq_of_adj_ne G (hdeg (r + 1) (by omega) (by omega))
        (hadj r (by omega)) (hadj (r + 1) (by omega)) (by simpa using hne (r + 1) (by omega) (by omega))

/-- Starting from a vertex `prev` with `G.degree prev ≠ 2` and an adjacent vertex `curr`,
    `deg2Seq G prev curr` must hit a vertex of degree `≠ 2` within `Fintype.card V` steps. -/
lemma exists_deg_ne_two_deg2Seq {prev curr : V} (hadj : G.Adj prev curr)
    (hprev : G.degree prev ≠ 2) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card V ∧ G.degree (deg2Seq G prev curr m) ≠ 2 := by
  apply Classical.byContradiction; intro h
  push_neg at h
  have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
  obtain ⟨a, b, hab, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card V + 1) => deg2Seq G prev curr t.val) hcard
  have hex_rep : ∃ j, 1 ≤ j ∧ j ≤ Fintype.card V ∧
      ∃ i < j, deg2Seq G prev curr i = deg2Seq G prev curr j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨b.val, by omega, by omega, a.val, hlt, hfeq⟩
    · exact ⟨a.val, by omega, by omega, b.val, hgt, hfeq.symm⟩
  classical
  let j₀ := Nat.find hex_rep
  have hj₀ := Nat.find_spec hex_rep
  obtain ⟨hj1, hjle, i₀, hi₀, heq₀⟩ := hj₀
  have hmin : ∀ x y, x < y → y < j₀ → deg2Seq G prev curr x ≠ deg2Seq G prev curr y := by
    intro x y hxy hyj heqxy
    exact Nat.find_min hex_rep hyj ⟨by omega, by omega, x, hxy, heqxy⟩
  have hi0_eq := deg2Seq_first_repeat_eq_zero G hadj
    (fun t ht1 ht2 => h t ht1 (by omega)) hi₀ hjle heq₀ hmin
  subst hi0_eq
  have hd_j0 : G.degree (deg2Seq G prev curr j₀) = 2 := h j₀ hj1 hjle
  rw [← heq₀, deg2Seq_zero] at hd_j0
  exact hprev hd_j0

end Deg2Trace

/-! ## 2. Classification of Connected Graphs with $\Delta(G) \le 2$ -/

section DegLeTwo

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- A connected simple graph on $n \ge 2$ vertices with $\Delta(G) \le 2$ and at least one
    degree-$1$ vertex is isomorphic to $P_n$. -/
theorem connected_deg_le_two_iso_path_of_leaf (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hΔ : ∀ v, G.degree v ≤ 2) {v₀ : V} (hv₀ : G.degree v₀ = 1) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  obtain ⟨v₁, hadj01, _⟩ := existsUnique_adj_of_degree_eq_one G hv₀
  have hex := exists_deg_ne_two_deg2Seq G hadj01 (by omega)
  set m := Nat.find hex
  have hm := Nat.find_spec hex
  have hm_ge1 : 1 ≤ m := hm.1
  have hm_le : m ≤ Fintype.card V := hm.2.1
  have hdeg_m_ne2 : G.degree (deg2Seq G v₀ v₁ m) ≠ 2 := hm.2.2
  have hdeg_m_eq1 : G.degree (deg2Seq G v₀ v₁ m) = 1 := by
    have hpos := degree_pos_of_connected G hconn hn (deg2Seq G v₀ v₁ m)
    have hle := hΔ (deg2Seq G v₀ v₁ m)
    omega
  have hdeg_mid : ∀ i, 1 ≤ i → i < m → G.degree (deg2Seq G v₀ v₁ i) = 2 := by
    intro i hi1 him
    apply Classical.byContradiction; intro hne
    exact Nat.find_min hex him ⟨hi1, by omega, hne⟩
  have hprops := deg2Seq_adj_and_ne G hadj01 (m - 1) (fun i h1 h2 => hdeg_mid i h1 (by omega))
  have hno0 : ∀ k, 1 ≤ k → k < m → deg2Seq G v₀ v₁ k ≠ v₀ := by
    intro k hk1 hkm hkv
    have hdk := hdeg_mid k hk1 hkm
    rw [hkv, hv₀] at hdk; omega
  have hfm_ne0 : deg2Seq G v₀ v₁ m ≠ v₀ := by
    intro heq
    by_cases hm1 : m = 1
    · rw [hm1, deg2Seq_one] at heq
      exact G.loopless v₀ (heq ▸ hadj01)
    · have hadj_m : G.Adj (deg2Seq G v₀ v₁ (m - 1)) v₀ := by
        have := hprops.1 (m - 1) (by omega)
        rwa [Nat.sub_add_cancel hm_ge1, heq] at this
      have huniq0 := existsUnique_adj_of_degree_eq_one G hv₀
      have heq1 : deg2Seq G v₀ v₁ (m - 1) = v₁ := huniq0.unique hadj_m.symm hadj01
      by_cases hm2 : m = 2
      · have hne2 := hprops.2 1 (le_refl 1) (by omega)
        rw [hm2] at heq
        exact hne2 heq
      · have hinj := deg2Seq_inj_of_no_return G hadj01 hdeg_mid hno0 1 (m - 1) (by omega) (by omega)
        exact hinj heq1.symm
  have hinj_all : ∀ a b, a ≤ m → b ≤ m → deg2Seq G v₀ v₁ a = deg2Seq G v₀ v₁ b → a = b := by
    intro a b ha hb heq
    apply Classical.byContradiction; intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · by_cases hbm : b < m
      · exact deg2Seq_inj_of_no_return G hadj01 hdeg_mid hno0 a b hlt hbm heq
      · have hbeq : b = m := by omega
        subst hbeq
        by_cases ha0 : a = 0
        · subst ha0; exact hfm_ne0 heq.symm
        · have hda := hdeg_mid a (by omega) hlt
          rw [heq, hdeg_m_eq1] at hda; omega
    · by_cases ham : a < m
      · exact deg2Seq_inj_of_no_return G hadj01 hdeg_mid hno0 b a hgt ham heq.symm
      · have haeq : a = m := by omega
        subst haeq
        by_cases hb0 : b = 0
        · subst hb0; exact hfm_ne0 heq
        · have hdb := hdeg_mid b (by omega) hgt
          rw [← heq, hdeg_m_eq1] at hdb; omega
  let S : Finset V := (Finset.range (m + 1)).image (deg2Seq G v₀ v₁)
  have hS_closed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S := by
    intro u hu w huw
    rw [Finset.mem_image] at hu
    obtain ⟨k, hk, rfl⟩ := hu
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      have huniq0 := existsUnique_adj_of_degree_eq_one G hv₀
      have hw1 : w = v₁ := huniq0.unique huw hadj01
      rw [hw1]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
    · by_cases hkm : k = m
      · subst hkm
        have hadj_prev : G.Adj (deg2Seq G v₀ v₁ m) (deg2Seq G v₀ v₁ (m - 1)) := by
          have := hprops.1 (m - 1) (by omega)
          rw [Nat.sub_add_cancel hm_ge1] at this
          exact this.symm
        have huniqm := existsUnique_adj_of_degree_eq_one G hdeg_m_eq1
        have hw_prev : w = deg2Seq G v₀ v₁ (m - 1) := huniqm.unique huw hadj_prev
        rw [hw_prev]
        exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · have hdk := hdeg_mid k (by omega) (by omega)
        have hadj_prev : G.Adj (deg2Seq G v₀ v₁ k) (deg2Seq G v₀ v₁ (k - 1)) := by
          have := hprops.1 (k - 1) (by omega)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
          exact this.symm
        have hadj_next : G.Adj (deg2Seq G v₀ v₁ k) (deg2Seq G v₀ v₁ (k + 1)) :=
          hprops.1 k (by omega)
        have hne_pn : deg2Seq G v₀ v₁ (k + 1) ≠ deg2Seq G v₀ v₁ (k - 1) :=
          hprops.2 k (by omega) (by omega)
        have hnb := neighborFinset_eq_pair_of_degree_eq_two G hdk hadj_prev hadj_next hne_pn.symm
        have hwm : w ∈ G.neighborFinset (deg2Seq G v₀ v₁ k) := mem_nb.mpr huw
        rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hwm
        rcases hwm with rfl | rfl
        · exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
        · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hS_univ : S = Finset.univ :=
    finset_eq_univ_of_adj_closed G hconn ⟨v₀, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
      hS_closed
  have hcard_S : S.card = m + 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range (m + 1)
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      exact hinj_all a b (by omega) (by omega) hab
  have hm_card : m + 1 = Fintype.card V := by
    rw [← hcard_S, hS_univ, Finset.card_univ]
  let f : Fin (Fintype.card V) → V := fun i => deg2Seq G v₀ v₁ i.val
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact Fin.ext (hinj_all a.val b.val (by omega) (by omega) hab)
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  refine ⟨(SimpleGraph.Iso.symm
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change G.Adj (deg2Seq G v₀ v₁ a.val) (deg2Seq G v₀ v₁ b.val) ↔
          (a.val + 1 = b.val ∨ b.val + 1 = a.val)
        constructor
        · intro hadj_ab
          by_cases ha0 : a.val = 0
          · have huniq0 := existsUnique_adj_of_degree_eq_one G hv₀
            have hb1 : deg2Seq G v₀ v₁ b.val = deg2Seq G v₀ v₁ 1 :=
              huniq0.unique (by rwa [ha0, deg2Seq_zero] at hadj_ab) hadj01
            have := hinj_all b.val 1 (by omega) (by omega) hb1
            omega
          · by_cases ham : a.val = m
            · have hadj_prev : G.Adj (deg2Seq G v₀ v₁ m) (deg2Seq G v₀ v₁ (m - 1)) := by
                have := hprops.1 (m - 1) (by omega)
                rw [Nat.sub_add_cancel hm_ge1] at this; exact this.symm
              have huniqm := existsUnique_adj_of_degree_eq_one G hdeg_m_eq1
              have hadj_mb : G.Adj (deg2Seq G v₀ v₁ m) (deg2Seq G v₀ v₁ b.val) := by
                rw [ham] at hadj_ab; exact hadj_ab
              have hb_prev := huniqm.unique hadj_mb hadj_prev
              have := hinj_all b.val (m - 1) (by omega) (by omega) hb_prev
              omega
            · have hda := hdeg_mid a.val (by omega) (by omega)
              have hadj_prev : G.Adj (deg2Seq G v₀ v₁ a.val) (deg2Seq G v₀ v₁ (a.val - 1)) := by
                have := hprops.1 (a.val - 1) (by omega)
                rw [Nat.sub_add_cancel (by omega : 1 ≤ a.val)] at this; exact this.symm
              have hadj_next : G.Adj (deg2Seq G v₀ v₁ a.val) (deg2Seq G v₀ v₁ (a.val + 1)) :=
                hprops.1 a.val (by omega)
              have hne_pn := hprops.2 a.val (by omega) (by omega)
              have hnb := neighborFinset_eq_pair_of_degree_eq_two G hda hadj_prev hadj_next hne_pn.symm
              have hbm : deg2Seq G v₀ v₁ b.val ∈ G.neighborFinset (deg2Seq G v₀ v₁ a.val) :=
                mem_nb.mpr hadj_ab
              rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hbm
              rcases hbm with h1 | h2
              · have := hinj_all b.val (a.val - 1) (by omega) (by omega) h1; omega
              · have := hinj_all b.val (a.val + 1) (by omega) (by omega) h2; omega
        · rintro (h1 | h2)
          · rw [← h1]; exact hprops.1 a.val (by omega)
          · rw [← h2]; exact (hprops.1 b.val (by omega)).symm })⟩

open Classical in
/-- A connected $2$-regular simple graph on $n \ge 3$ vertices is isomorphic to $C_n$. -/
theorem connected_two_regular_iso_cycle (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hreg : ∀ v, G.degree v = 2) :
    Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v₀ : V := Classical.arbitrary V
  have hpos0 : 0 < (G.neighborFinset v₀).card := by
    rw [G.card_neighborFinset_eq_degree, hreg v₀]; omega
  obtain ⟨v₁, hv₁_mem⟩ := Finset.card_pos.mp hpos0
  have hadj01 : G.Adj v₀ v₁ := mem_nb.mp hv₁_mem
  have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
  obtain ⟨a, b, hab, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card V + 1) => deg2Seq G v₀ v₁ t.val) hcard
  have hex_rep : ∃ j, 1 ≤ j ∧ j ≤ Fintype.card V ∧
      ∃ i < j, deg2Seq G v₀ v₁ i = deg2Seq G v₀ v₁ j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨b.val, by omega, by omega, a.val, hlt, hfeq⟩
    · exact ⟨a.val, by omega, by omega, b.val, hgt, hfeq.symm⟩
  set m := Nat.find hex_rep
  have hm := Nat.find_spec hex_rep
  obtain ⟨hm1, hmle, i₀, hi₀, heq₀⟩ := hm
  have hmin : ∀ x y, x < y → y < m → deg2Seq G v₀ v₁ x ≠ deg2Seq G v₀ v₁ y := by
    intro x y hxy hym heqxy
    exact Nat.find_min hex_rep hym ⟨by omega, by omega, x, hxy, heqxy⟩
  have hi0_eq := deg2Seq_first_repeat_eq_zero G hadj01 (fun _ _ _ => hreg _) hi₀ hmle heq₀ hmin
  subst hi0_eq
  have hfm_eq : deg2Seq G v₀ v₁ m = v₀ := heq₀.symm
  have hprops := deg2Seq_adj_and_ne G hadj01 m (fun _ _ _ => hreg _)
  have hm_ge3 : 3 ≤ m := by
    apply Classical.byContradiction; intro hlt
    have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with hm_eq | hm_eq
    · rw [hm_eq, deg2Seq_one] at hfm_eq
      exact G.loopless v₀ (hfm_eq ▸ hadj01)
    · rw [hm_eq] at hfm_eq
      exact hprops.2 1 (le_refl 1) (by omega) hfm_eq
  have hadj_m1_0 : G.Adj v₀ (deg2Seq G v₀ v₁ (m - 1)) := by
    have := hprops.1 (m - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m), hfm_eq] at this
    exact this.symm
  have hne_1_m1 : v₁ ≠ deg2Seq G v₀ v₁ (m - 1) := hmin 1 (m - 1) (by omega) (by omega)
  let S : Finset V := (Finset.range m).image (deg2Seq G v₀ v₁)
  have hS_closed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S := by
    intro u hu w huw
    rw [Finset.mem_image] at hu
    obtain ⟨k, hk, rfl⟩ := hu
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      have hnb := neighborFinset_eq_pair_of_degree_eq_two G (hreg v₀) hadj01 hadj_m1_0 hne_1_m1
      have hwm : w ∈ G.neighborFinset v₀ := mem_nb.mpr huw
      rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hwm
      rcases hwm with rfl | rfl
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
      · exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · have hadj_prev : G.Adj (deg2Seq G v₀ v₁ k) (deg2Seq G v₀ v₁ (k - 1)) := by
        have := hprops.1 (k - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this; exact this.symm
      have hadj_next : G.Adj (deg2Seq G v₀ v₁ k) (deg2Seq G v₀ v₁ (k + 1)) := hprops.1 k (by omega)
      have hne_pn := hprops.2 k (by omega) (by omega)
      have hnb := neighborFinset_eq_pair_of_degree_eq_two G (hreg _) hadj_prev hadj_next hne_pn.symm
      have hwm : w ∈ G.neighborFinset (deg2Seq G v₀ v₁ k) := mem_nb.mpr huw
      rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hwm
      rcases hwm with rfl | rfl
      · exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · by_cases hkm1 : k + 1 = m
        · rw [hkm1, hfm_eq]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
        · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hS_univ : S = Finset.univ :=
    finset_eq_univ_of_adj_closed G hconn ⟨v₀, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
      hS_closed
  have hinj_m : ∀ a b, a < m → b < m → deg2Seq G v₀ v₁ a = deg2Seq G v₀ v₁ b → a = b := by
    intro a b ha hb heq
    apply Classical.byContradiction; intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmin a b hlt hb heq
    · exact hmin b a hgt ha heq.symm
  have hcard_S : S.card = m := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range m
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      exact hinj_m a b ha hb hab
  have hm_card : m = Fintype.card V := by
    rw [← hcard_S, hS_univ, Finset.card_univ]
  let f : Fin (Fintype.card V) → V := fun i => deg2Seq G v₀ v₁ i.val
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact Fin.ext (hinj_m a.val b.val (by omega) (by omega) hab)
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  refine ⟨(SimpleGraph.Iso.symm
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change G.Adj (deg2Seq G v₀ v₁ a.val) (deg2Seq G v₀ v₁ b.val) ↔
          (a ≠ b ∧ (((a.val + 1) % Fintype.card V = b.val) ∨ ((b.val + 1) % Fintype.card V = a.val)))
        have hmod : ∀ x : Fin (Fintype.card V),
            (x.val + 1) % Fintype.card V = if x.val + 1 = m then 0 else x.val + 1 := by
          intro x; split_ifs with h
          · rw [hm_card] at h; rw [h, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [hmod a, hmod b]
        constructor
        · intro hadj_ab
          have hne_ab : a ≠ b := fun h => G.loopless _ (h ▸ hadj_ab)
          refine ⟨hne_ab, ?_⟩
          by_cases ha0 : a.val = 0
          · have hnb := neighborFinset_eq_pair_of_degree_eq_two G (hreg v₀) hadj01 hadj_m1_0 hne_1_m1
            have hbm : deg2Seq G v₀ v₁ b.val ∈ G.neighborFinset v₀ :=
              mem_nb.mpr (by rwa [ha0, deg2Seq_zero] at hadj_ab)
            rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hbm
            rcases hbm with h1 | h2
            · have := hinj_m b.val 1 (by omega) (by omega) h1
              split_ifs <;> omega
            · have := hinj_m b.val (m - 1) (by omega) (by omega) h2
              split_ifs <;> omega
          · have hadj_prev : G.Adj (deg2Seq G v₀ v₁ a.val) (deg2Seq G v₀ v₁ (a.val - 1)) := by
              have := hprops.1 (a.val - 1) (by omega)
              rw [Nat.sub_add_cancel (by omega : 1 ≤ a.val)] at this; exact this.symm
            have hadj_next : G.Adj (deg2Seq G v₀ v₁ a.val) (deg2Seq G v₀ v₁ (a.val + 1)) :=
              hprops.1 a.val (by omega)
            have hne_pn := hprops.2 a.val (by omega) (by omega)
            have hnb := neighborFinset_eq_pair_of_degree_eq_two G (hreg _) hadj_prev hadj_next hne_pn.symm
            have hbm : deg2Seq G v₀ v₁ b.val ∈ G.neighborFinset (deg2Seq G v₀ v₁ a.val) :=
              mem_nb.mpr hadj_ab
            rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hbm
            rcases hbm with h1 | h2
            · have := hinj_m b.val (a.val - 1) (by omega) (by omega) h1
              split_ifs <;> omega
            · by_cases ham1 : a.val + 1 = m
              · rw [ham1, hfm_eq] at h2
                have := hinj_m b.val 0 (by omega) (by omega) h2
                split_ifs <;> omega
              · have := hinj_m b.val (a.val + 1) (by omega) (by omega) h2
                split_ifs <;> omega
        · rintro ⟨_, h1 | h2⟩
          · split_ifs at h1 with ham1
            · rw [← h1, deg2Seq_zero]
              have ha_eq : a.val = m - 1 := by omega
              rw [ha_eq]; exact hadj_m1_0.symm
            · rw [← h1]; exact hprops.1 a.val (by omega)
          · split_ifs at h2 with hbm1
            · rw [← h2, deg2Seq_zero]
              have hb_eq : b.val = m - 1 := by omega
              rw [hb_eq]; exact hadj_m1_0
            · rw [← h2]; exact (hprops.1 b.val (by omega)).symm })⟩

/-- Complete classification of connected graphs with $\Delta(G) \le 2$ (equivalently `hubFinset G = ∅`). -/
theorem connected_no_hubs_iso_path_or_cycle (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hnohub : hubFinset G = ∅) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) ∨ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hΔ : ∀ v, G.degree v ≤ 2 := by
    intro v
    apply Classical.byContradiction; intro hgt
    have hv : v ∈ hubFinset G := by
      simp only [hubFinset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hnohub] at hv; exact Finset.not_mem_empty _ hv
  by_cases hleaf : ∃ v, G.degree v = 1
  · obtain ⟨v₀, hv₀⟩ := hleaf
    exact Or.inl (connected_deg_le_two_iso_path_of_leaf G hconn (by omega) hΔ hv₀)
  · push_neg at hleaf
    have hreg : ∀ v, G.degree v = 2 := by
      intro v
      have hpos := degree_pos_of_connected G hconn (by omega) v
      have hle := hΔ v
      have hne := hleaf v
      omega
    exact Or.inr (connected_two_regular_iso_cycle G hconn hn hreg)

end DegLeTwo

/-! ## 3. Hub Blocks $B_w$ and Neighbor Classification (Section 3.1) -/

section HubBlocks

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Direct pendant leaves attached to hub `w`: $\{ \ell \in N(w) : d_\ell = 1 \}$. -/
def directLeaves (w : V) : Finset V :=
  (G.neighborFinset w).filter fun v => G.degree v = 1

/-- Midpoints of pendant $P_2$-paths attached to hub `w`:
    $\{ m \in N(w) : d_m = 2 \land \exists \ell,\, m \sim \ell \land d_\ell = 1 \}$. -/
def pendantP2Mids (w : V) : Finset V :=
  (G.neighborFinset w).filter fun m =>
    G.degree m = 2 ∧ ∃ l : V, G.Adj m l ∧ G.degree l = 1

/-- Leaves of pendant $P_2$-paths attached to hub `w`. -/
noncomputable def pendantP2Leaves (w : V) : Finset V :=
  (pendantP2Mids G w).image (nextDeg2 G w)

/-- Core neighbors of hub `w`: $N(w) \setminus (\mathrm{directLeaves}(w) \cup \mathrm{pendantP2Mids}(w))$. -/
def coreNeighbors (w : V) : Finset V :=
  (G.neighborFinset w) \ (directLeaves G w ∪ pendantP2Mids G w)

/-- Core degree-$2$ neighbors of hub `w` ($r_w$ of them). -/
def coreDeg2Neighbors (w : V) : Finset V :=
  (coreNeighbors G w).filter fun u => G.degree u = 2

/-- Core hub neighbors of hub `w` ($k_w - r_w$ of them). -/
def coreHubNeighbors (w : V) : Finset V :=
  (coreNeighbors G w).filter fun u => 3 ≤ G.degree u

/-- The hub block $B_w = \{w\} \cup \mathrm{pendantP2Mids}(w) \cup \mathrm{pendantP2Leaves}(w) \cup \mathrm{directLeaves}(w)$. -/
noncomputable def hubBlock (w : V) : Finset V :=
  {w} ∪ pendantP2Mids G w ∪ pendantP2Leaves G w ∪ directLeaves G w

/-- The core-weight parameter $c_w = \frac{1}{d_w} \sum_{u \in N_{\mathrm{core}}(w)} \frac{1}{d_u}$. -/
noncomputable def hubCoreParam (w : V) : ℝ :=
  (1 / (G.degree w : ℝ)) * ∑ u ∈ coreNeighbors G w, (1 / (G.degree u : ℝ))

lemma mem_hubFinset_iff (w : V) : w ∈ hubFinset G ↔ 3 ≤ G.degree w := by
  simp [hubFinset]

lemma mem_directLeaves_iff (w v : V) :
    v ∈ directLeaves G w ↔ G.Adj w v ∧ G.degree v = 1 := by
  simp [directLeaves, G.mem_neighborFinset]

lemma mem_pendantP2Mids_iff (w m : V) :
    m ∈ pendantP2Mids G w ↔ G.Adj w m ∧ G.degree m = 2 ∧ ∃ l, G.Adj m l ∧ G.degree l = 1 := by
  simp [pendantP2Mids, G.mem_neighborFinset]

lemma pendantP2_leaf_spec {w m : V} (hw : w ∈ hubFinset G) (hm : m ∈ pendantP2Mids G w) :
    G.Adj m (nextDeg2 G w m) ∧ nextDeg2 G w m ≠ w ∧ G.degree (nextDeg2 G w m) = 1 := by
  rw [mem_hubFinset_iff] at hw
  rw [mem_pendantP2Mids_iff] at hm
  rcases hm with ⟨hwm, hdm, l, hml, hdl⟩
  have hlw : l ≠ w := fun h => by subst h; omega
  have heq : nextDeg2 G w m = l := nextDeg2_eq_of_adj_ne G hdm hwm hml hlw
  rw [heq]
  exact ⟨hml, hlw, hdl⟩

lemma pendantP2_leaf_injOn {w : V} (hw : w ∈ hubFinset G) :
    Set.InjOn (nextDeg2 G w) (pendantP2Mids G w : Set V) := by
  intro m₁ hm₁ m₂ hm₂ heq
  have h1 := pendantP2_leaf_spec G hw hm₁
  have h2 := pendantP2_leaf_spec G hw hm₂
  have huniq := existsUnique_adj_of_degree_eq_one G h1.2.2
  exact huniq.unique h1.1.symm (heq ▸ h2.1.symm)

lemma card_pendantP2Leaves {w : V} (hw : w ∈ hubFinset G) :
    (pendantP2Leaves G w).card = (pendantP2Mids G w).card :=
  Finset.card_image_of_injOn (pendantP2_leaf_injOn G hw)

lemma mem_pendantP2Leaves_spec {w l : V} (hw : w ∈ hubFinset G) (hl : l ∈ pendantP2Leaves G w) :
    G.degree l = 1 ∧ ∃ m ∈ pendantP2Mids G w, G.Adj m l ∧ l = nextDeg2 G w m := by
  rw [pendantP2Leaves, Finset.mem_image] at hl
  obtain ⟨m, hm, rfl⟩ := hl
  have hsp := pendantP2_leaf_spec G hw hm
  exact ⟨hsp.2.2, m, hm, hsp.1, rfl⟩

lemma degree_eq_p_add_s_add_k (w : V) :
    G.degree w = (pendantP2Mids G w).card + (directLeaves G w).card + (coreNeighbors G w).card := by
  have hdisj : Disjoint (directLeaves G w) (pendantP2Mids G w) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [mem_directLeaves_iff] at hv1
    rw [mem_pendantP2Mids_iff] at hv2
    omega
  have hsub : directLeaves G w ∪ pendantP2Mids G w ⊆ G.neighborFinset w := by
    intro v hv
    rw [Finset.mem_union] at hv
    rcases hv with h | h
    · exact mem_nb.mpr ((mem_directLeaves_iff G w v).mp h).1
    · exact mem_nb.mpr ((mem_pendantP2Mids_iff G w v).mp h).1
  rw [← G.card_neighborFinset_eq_degree, coreNeighbors, Finset.card_sdiff hsub,
    Finset.card_union_of_disjoint hdisj]
  have hle : (directLeaves G w).card + (pendantP2Mids G w).card ≤ (G.neighborFinset w).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  omega

lemma coreNeighbors_card_split (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (w : V) :
    (coreNeighbors G w).card = (coreDeg2Neighbors G w).card + (coreHubNeighbors G w).card := by
  have hdisj : Disjoint (coreDeg2Neighbors G w) (coreHubNeighbors G w) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [coreDeg2Neighbors, coreHubNeighbors, Finset.mem_filter] at hu1 hu2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext u
  simp only [Finset.mem_union, coreDeg2Neighbors, coreHubNeighbors, Finset.mem_filter]
  constructor
  · intro hu
    have hpos := degree_pos_of_connected G hconn hn u
    have hne1 : G.degree u ≠ 1 := by
      intro hd1
      rw [coreNeighbors, Finset.mem_sdiff] at hu
      exact hu.2 (Finset.mem_union_left _ ((mem_directLeaves_iff G w u).mpr
        ⟨mem_nb.mp hu.1, hd1⟩))
    by_cases h2 : G.degree u = 2
    · exact Or.inl ⟨hu, h2⟩
    · exact Or.inr ⟨hu, by omega⟩
  · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu

lemma card_hubBlock {w : V} (hw : w ∈ hubFinset G) :
    (hubBlock G w).card = 1 + 2 * (pendantP2Mids G w).card + (directLeaves G w).card := by
  have hdw : 3 ≤ G.degree w := (mem_hubFinset_iff G w).mp hw
  have h1 : Disjoint ({w} : Finset V) (pendantP2Mids G w) := by
    rw [Finset.disjoint_singleton_left]; intro h
    have := ((mem_pendantP2Mids_iff G w w).mp h).2.1; omega
  have h2 : Disjoint ({w} ∪ pendantP2Mids G w) (pendantP2Leaves G w) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have hdv := (mem_pendantP2Leaves_spec G hw hv2).1
    rw [Finset.mem_union, Finset.mem_singleton] at hv1
    rcases hv1 with rfl | hm
    · omega
    · have := ((mem_pendantP2Mids_iff G w v).mp hm).2.1; omega
  have h3 : Disjoint ({w} ∪ pendantP2Mids G w ∪ pendantP2Leaves G w) (directLeaves G w) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have hv_dl := (mem_directLeaves_iff G w v).mp hv2
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton] at hv1
    rcases hv1 with (rfl | hm) | hl
    · omega
    · have := ((mem_pendantP2Mids_iff G w v).mp hm).2.1; omega
    · obtain ⟨_, m, hm, hml, _⟩ := mem_pendantP2Leaves_spec G hw hl
      have huniq := existsUnique_adj_of_degree_eq_one G hv_dl.2
      have hmw : m = w := huniq.unique hml.symm hv_dl.1.symm
      have hdm := ((mem_pendantP2Mids_iff G w m).mp hm).2.1
      rw [hmw] at hdm; omega
  unfold hubBlock
  rw [Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint h2,
    Finset.card_union_of_disjoint h1, Finset.card_singleton, card_pendantP2Leaves G hw]
  omega

/-- Every vertex in `hubBlock G w \ {w}` has degree `≤ 2` and uniquely identifies `w`. -/
lemma hubBlock_unique_hub {w₁ w₂ v : V} (hw₁ : w₁ ∈ hubFinset G) (hw₂ : w₂ ∈ hubFinset G)
    (hv₁ : v ∈ hubBlock G w₁) (hv₂ : v ∈ hubBlock G w₂) :
    w₁ = w₂ := by
  have hdw₁ : 3 ≤ G.degree w₁ := (mem_hubFinset_iff G w₁).mp hw₁
  have hdw₂ : 3 ≤ G.degree w₂ := (mem_hubFinset_iff G w₂).mp hw₂
  unfold hubBlock at hv₁ hv₂
  simp only [Finset.mem_union, Finset.mem_singleton] at hv₁ hv₂
  rcases hv₁ with ((rfl | hm₁) | hl₁) | hd₁
  · rcases hv₂ with ((heq | hm₂) | hl₂) | hd₂
    · exact heq
    · have := ((mem_pendantP2Mids_iff G w₂ v).mp hm₂).2.1; omega
    · have := (mem_pendantP2Leaves_spec G hw₂ hl₂).1; omega
    · have := ((mem_directLeaves_iff G w₂ v).mp hd₂).2; omega
  · have hsp₁ := (mem_pendantP2Mids_iff G w₁ v).mp hm₁
    rcases hv₂ with ((rfl | hm₂) | hl₂) | hd₂
    · omega
    · have hsp₂ := (mem_pendantP2Mids_iff G w₂ v).mp hm₂
      obtain ⟨l, hvl, hdl⟩ := hsp₁.2.2
      have hne1 : w₁ ≠ l := fun h => by subst h; omega
      have hnb := neighborFinset_eq_pair_of_degree_eq_two G hsp₁.2.1 hsp₁.1.symm hvl hne1
      have hw₂m : w₂ ∈ G.neighborFinset v := mem_nb.mpr hsp₂.1.symm
      rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hw₂m
      rcases hw₂m with h | h
      · exact h.symm
      · subst h; omega
    · have := (mem_pendantP2Leaves_spec G hw₂ hl₂).1; omega
    · have := ((mem_directLeaves_iff G w₂ v).mp hd₂).2; omega
  · obtain ⟨hdv, m₁, hm₁, hm₁v, _⟩ := mem_pendantP2Leaves_spec G hw₁ hl₁
    rcases hv₂ with ((rfl | hm₂) | hl₂) | hd₂
    · omega
    · have := ((mem_pendantP2Mids_iff G w₂ v).mp hm₂).2.1; omega
    · obtain ⟨_, m₂, hm₂, hm₂v, _⟩ := mem_pendantP2Leaves_spec G hw₂ hl₂
      have huniq := existsUnique_adj_of_degree_eq_one G hdv
      have hm_eq : m₁ = m₂ := huniq.unique hm₁v.symm hm₂v.symm
      subst hm_eq
      have hsp₁ := (mem_pendantP2Mids_iff G w₁ m₁).mp hm₁
      have hsp₂ := (mem_pendantP2Mids_iff G w₂ m₁).mp hm₂
      have hne1 : w₁ ≠ v := fun h => by subst h; omega
      have hnb := neighborFinset_eq_pair_of_degree_eq_two G hsp₁.2.1 hsp₁.1.symm hm₁v hne1
      have hw₂m : w₂ ∈ G.neighborFinset m₁ := mem_nb.mpr hsp₂.1.symm
      rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hw₂m
      rcases hw₂m with h | h
      · exact h.symm
      · subst h; omega
    · have hd₂s := (mem_directLeaves_iff G w₂ v).mp hd₂
      have huniq := existsUnique_adj_of_degree_eq_one G hdv
      have hm_eq : m₁ = w₂ := huniq.unique hm₁v.symm hd₂s.1.symm
      have := ((mem_pendantP2Mids_iff G w₁ m₁).mp hm₁).2.1
      rw [hm_eq] at this; omega
  · have hd₁s := (mem_directLeaves_iff G w₁ v).mp hd₁
    rcases hv₂ with ((rfl | hm₂) | hl₂) | hd₂
    · omega
    · have := ((mem_pendantP2Mids_iff G w₂ v).mp hm₂).2.1; omega
    · obtain ⟨_, m₂, hm₂, hm₂v, _⟩ := mem_pendantP2Leaves_spec G hw₂ hl₂
      have huniq := existsUnique_adj_of_degree_eq_one G hd₁s.2
      have hm_eq : m₂ = w₁ := huniq.unique hm₂v.symm hd₁s.1.symm
      have := ((mem_pendantP2Mids_iff G w₂ m₂).mp hm₂).2.1
      rw [hm_eq] at this; omega
    · have hd₂s := (mem_directLeaves_iff G w₂ v).mp hd₂
      have huniq := existsUnique_adj_of_degree_eq_one G hd₁s.2
      exact huniq.unique hd₁s.1.symm hd₂s.1.symm

lemma hubBlock_disjoint {w₁ w₂ : V} (hw₁ : w₁ ∈ hubFinset G) (hw₂ : w₂ ∈ hubFinset G)
    (hne : w₁ ≠ w₂) :
    Disjoint (hubBlock G w₁) (hubBlock G w₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact hne (hubBlock_unique_hub G hw₁ hw₂ hv₁ hv₂)

/-- Every vertex in `hubBlock G w \ {w}` has all its neighbors inside `hubBlock G w`. -/
lemma hubBlock_adj_closed_away_from_hub {w u v : V} (hw : w ∈ hubFinset G)
    (hu : u ∈ hubBlock G w) (huw : u ≠ w) (hadj : G.Adj u v) :
    v ∈ hubBlock G w := by
  unfold hubBlock at hu ⊢
  simp only [Finset.mem_union, Finset.mem_singleton] at hu ⊢
  rcases hu with ((rfl | hm) | hl) | hd
  · exact absurd rfl huw
  · have hsp := (mem_pendantP2Mids_iff G w u).mp hm
    have hlsp := pendantP2_leaf_spec G hw hm
    have hnb := neighborFinset_eq_pair_of_degree_eq_two G hsp.2.1 hsp.1.symm hlsp.1 hlsp.2.1.symm
    have hvm : v ∈ G.neighborFinset u := mem_nb.mpr hadj
    rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hvm
    rcases hvm with rfl | rfl
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨u, hm, rfl⟩))
  · obtain ⟨hdu, m, hm, hmu, _⟩ := mem_pendantP2Leaves_spec G hw hl
    have huniq := existsUnique_adj_of_degree_eq_one G hdu
    have hvm : v = m := huniq.unique hadj hmu.symm
    rw [hvm]
    exact Or.inl (Or.inl (Or.inr hm))
  · have hsp := (mem_directLeaves_iff G w u).mp hd
    have huniq := existsUnique_adj_of_degree_eq_one G hsp.2
    have hvw : v = w := huniq.unique hadj hsp.1.symm
    rw [hvw]
    exact Or.inl (Or.inl (Or.inl rfl))

end HubBlocks

/-! ## 4. Stub-Based Canonical Chain Decomposition (Internal Paths, Cycle-Ears, Pendant Paths) -/

section ChainDecomp

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The set of directed hub-to-core-degree-2 stubs `(w, u)`. -/
def stubFinset : Finset (V × V) :=
  (hubFinset G).biUnion fun w => (coreDeg2Neighbors G w).image fun u => (w, u)

lemma mem_stubFinset_iff (p : V × V) :
    p ∈ stubFinset G ↔ p.1 ∈ hubFinset G ∧ p.2 ∈ coreDeg2Neighbors G p.1 := by
  simp only [stubFinset, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, u, hu, heq⟩
    have h1 : w = p.1 := congr_arg Prod.fst heq
    have h2 : u = p.2 := congr_arg Prod.snd heq
    subst h1; subst h2; exact ⟨hw, hu⟩
  · rintro ⟨hw, hu⟩
    exact ⟨p.1, hw, p.2, hu, Prod.mk.eta⟩

lemma stub_adj_and_deg {w u : V} (h : (w, u) ∈ stubFinset G) :
    3 ≤ G.degree w ∧ G.Adj w u ∧ G.degree u = 2 ∧
      (∀ l, G.Adj u l → G.degree l ≠ 1) := by
  rw [mem_stubFinset_iff] at h
  rcases h with ⟨hw, hu⟩
  rw [mem_hubFinset_iff] at hw
  simp only [coreDeg2Neighbors, coreNeighbors, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_union, G.mem_neighborFinset] at hu
  rcases hu with ⟨⟨hadj, hnot⟩, hdu⟩
  refine ⟨hw, hadj, hdu, fun l hul hdl => hnot (Or.inr ?_)⟩
  exact (mem_pendantP2Mids_iff G w u).mpr ⟨hadj, hdu, l, hul, hdl⟩

open Classical in
/-- Stopping index of the degree-$2$ chain starting at stub `(w, u)`. -/
noncomputable def chainStop (w u : V) : ℕ :=
  if h : ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card V ∧ G.degree (deg2Seq G w u m) ≠ 2 then
    Nat.find h
  else 0

open Classical in
lemma chainStop_spec {w u : V} (hst : (w, u) ∈ stubFinset G) :
    let m := chainStop G w u
    2 ≤ m ∧ m ≤ Fintype.card V ∧ G.degree (deg2Seq G w u m) ≠ 2 ∧
      (∀ i, 1 ≤ i → i < m → G.degree (deg2Seq G w u i) = 2) := by
  have ⟨hdw, hadj, hdu, _⟩ := stub_adj_and_deg G hst
  have hex := exists_deg_ne_two_deg2Seq G hadj (by omega)
  have hm_eq : chainStop G w u = Nat.find hex := by
    unfold chainStop; rw [dif_pos hex]
  have hspec := Nat.find_spec hex
  have hmin : ∀ i, 1 ≤ i → i < Nat.find hex → G.degree (deg2Seq G w u i) = 2 := by
    intro i hi1 hilt
    apply Classical.byContradiction; intro hne
    exact Nat.find_min hex hilt ⟨hi1, by omega, hne⟩
  have hm2 : 2 ≤ Nat.find hex := by
    apply Classical.byContradiction; intro hlt
    have : Nat.find hex = 1 := by omega
    have h1 := hspec.2.2
    rw [this, deg2Seq_one] at h1
    exact h1 hdu
  rw [hm_eq]
  exact ⟨hm2, hspec.2.1, hspec.2.2, hmin⟩

/-- Number of vertices in the chain block traced from stub `(w, u)`. -/
noncomputable def chainLen (w u : V) : ℕ :=
  let m := chainStop G w u
  if G.degree (deg2Seq G w u m) = 1 then m else m - 1

/-- The `i`-th vertex (`0 ≤ i < chainLen G w u`) of the chain traced from `(w, u)`. -/
noncomputable def chainVertex (w u : V) (i : ℕ) : V :=
  deg2Seq G w u (i + 1)

/-- The vertex finset of the chain traced from stub `(w, u)`. -/
noncomputable def chainVertices (w u : V) : Finset V :=
  (Finset.range (chainLen G w u)).image (chainVertex G w u)

/-- Canonical classification of a stub `(w, u)` into the three chain types. -/
inductive ChainKind
  | internalPath
  | cycleEar
  | pendantPath
  deriving DecidableEq

noncomputable def stubKind (w u : V) : ChainKind :=
  let m := chainStop G w u
  if G.degree (deg2Seq G w u m) = 1 then ChainKind.pendantPath
  else if deg2Seq G w u m = w then ChainKind.cycleEar
  else ChainKind.internalPath

/-- Key structural invariants of the chain traced from any stub `(w, u) ∈ stubFinset G`. -/
lemma chain_invariants (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {w u : V} (hst : (w, u) ∈ stubFinset G) :
    let m := chainStop G w u
    let L := chainLen G w u
    let f := deg2Seq G w u
    -- (1) Every chain vertex has degree ≤ 2 (and all except possibly last have deg 2)
    (∀ i < L, G.degree (f (i + 1)) ≤ 2) ∧
    (∀ i, i + 1 < L → G.degree (f (i + 1)) = 2) ∧
    -- (2) Chain vertices are pairwise distinct and distinct from `w`
    (∀ i j, i < L → j < L → f (i + 1) = f (j + 1) → i = j) ∧
    (∀ i < L, f (i + 1) ≠ w) ∧
    -- (3) Adjacencies along the chain
    G.Adj w (f 1) ∧
    (∀ i, i + 1 < L → G.Adj (f (i + 1)) (f (i + 2))) ∧
    -- (4) Exact case-by-case properties
    (match stubKind G w u with
      | ChainKind.pendantPath =>
          3 ≤ L ∧ L = m ∧ G.degree (f L) = 1
      | ChainKind.cycleEar =>
          2 ≤ L ∧ L = m - 1 ∧ f m = w ∧ G.Adj (f L) w ∧ G.degree (f L) = 2 ∧ f L ≠ f 1
      | ChainKind.internalPath =>
          1 ≤ L ∧ L = m - 1 ∧ f m ∈ hubFinset G ∧ f m ≠ w ∧ G.Adj (f L) (f m) ∧ G.degree (f L) = 2) := by
  have ⟨hdw, hadj, hdu, hno_leaf⟩ := stub_adj_and_deg G hst
  have ⟨hm2, hmle, hdm_ne2, hdeg_mid⟩ := chainStop_spec G hst
  set m := chainStop G w u
  set L := chainLen G w u
  set f := deg2Seq G w u
  have hprops := deg2Seq_adj_and_ne G hadj (m - 1) (fun i h1 h2 => hdeg_mid i h1 (by omega))
  have hno0 : ∀ k, 1 ≤ k → k < m → f k ≠ w := by
    intro k hk1 hkm hkw
    have hdk := hdeg_mid k hk1 hkm
    rw [hkw] at hdk; omega
  have hinj_mid := deg2Seq_inj_of_no_return G hadj hdeg_mid hno0
  have hdm_pos := degree_pos_of_connected G hconn hn (f m)
  by_cases hdm1 : G.degree (f m) = 1
  · -- Pendant path
    have hL_eq : L = m := by dsimp [L, chainLen]; rw [if_pos hdm1]
    have hkind : stubKind G w u = ChainKind.pendantPath := by
      dsimp [stubKind]; rw [if_pos hdm1]
    have hm3 : 3 ≤ m := by
      apply Classical.byContradiction; intro hlt
      have hm_eq2 : m = 2 := by omega
      have hadj12 : G.Adj u (f 2) := by
        simpa [f] using hprops.1 1 (by omega)
      exact hno_leaf (f 2) hadj12 (hm_eq2 ▸ hdm1)
    have hfm_ne_w : f m ≠ w := fun h => by rw [h] at hdm1; omega
    refine ⟨?_, ?_, ?_, ?_, hadj, ?_, ?_⟩
    · intro i hi
      by_cases hil : i + 1 < m
      · exact le_of_eq (hdeg_mid (i + 1) (by omega) hil)
      · have : i + 1 = m := by omega
        rw [this, hdm1]; omega
    · intro i hi; exact hdeg_mid (i + 1) (by omega) (by omega)
    · intro i j hi hj heq
      by_cases him : i + 1 < m <;> by_cases hjm : j + 1 < m
      · apply Classical.byContradiction; intro hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hinj_mid (i + 1) (j + 1) (by omega) hjm heq
        · exact hinj_mid (j + 1) (i + 1) (by omega) him heq.symm
      · have hje : j + 1 = m := by omega
        have hdi := hdeg_mid (i + 1) (by omega) him
        rw [heq, hje, hdm1] at hdi; omega
      · have hie : i + 1 = m := by omega
        have hdj := hdeg_mid (j + 1) (by omega) hjm
        rw [← heq, hie, hdm1] at hdj; omega
      · omega
    · intro i hi
      by_cases him : i + 1 < m
      · exact hno0 (i + 1) (by omega) him
      · have : i + 1 = m := by omega
        rw [this]; exact hfm_ne_w
    · intro i hi; exact hprops.1 (i + 1) (by omega)
    · rw [hkind]; exact ⟨by omega, hL_eq, hL_eq ▸ hdm1⟩
  · -- Cycle-ear or internal path (deg (f m) ≥ 3)
    have hdm3 : 3 ≤ G.degree (f m) := by omega
    have hL_eq : L = m - 1 := by dsimp [L, chainLen]; rw [if_neg hdm1]
    have hL_ge1 : 1 ≤ L := by omega
    have hadj_end : G.Adj (f L) (f m) := by
      have := hprops.1 (m - 1) (le_refl _)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ m), ← hL_eq] at this
    refine ⟨?_, ?_, ?_, ?_, hadj, ?_, ?_⟩
    · intro i hi; exact le_of_eq (hdeg_mid (i + 1) (by omega) (by omega))
    · intro i hi; exact hdeg_mid (i + 1) (by omega) (by omega)
    · intro i j hi hj heq
      apply Classical.byContradiction; intro hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hinj_mid (i + 1) (j + 1) (by omega) (by omega) heq
      · exact hinj_mid (j + 1) (i + 1) (by omega) (by omega) heq.symm
    · intro i hi; exact hno0 (i + 1) (by omega) (by omega)
    · intro i hi; exact hprops.1 (i + 1) (by omega)
    · by_cases hfm_w : f m = w
      · have hkind : stubKind G w u = ChainKind.cycleEar := by
          dsimp [stubKind]; rw [if_neg hdm1, if_pos hfm_w]
        have hm3 : 3 ≤ m := by
          apply Classical.byContradiction; intro hlt
          have hm_eq2 : m = 2 := by omega
          have hne2 := hprops.2 1 (le_refl 1) (by omega)
          rw [hm_eq2] at hfm_w
          exact hne2 hfm_w
        have hne_end : f L ≠ f 1 := fun heq =>
          hinj_mid 1 L (by omega) (by omega) heq.symm
        rw [hkind]
        exact ⟨by omega, hL_eq, hfm_w, hfm_w ▸ hadj_end, hdeg_mid L (by omega) (by omega), hne_end⟩
      · have hkind : stubKind G w u = ChainKind.internalPath := by
          dsimp [stubKind]; rw [if_neg hdm1, if_neg hfm_w]
        rw [hkind]
        exact ⟨hL_ge1, hL_eq, (mem_hubFinset_iff G (f m)).mpr hdm3, hfm_w, hadj_end,
          hdeg_mid L (by omega) (by omega)⟩

lemma card_chainVertices (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {w u : V} (hst : (w, u) ∈ stubFinset G) :
    (chainVertices G w u).card = chainLen G w u := by
  have hinv := chain_invariants G hconn hn hst
  unfold chainVertices
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range _
  · intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact hinv.2.2.1 i j hi hj heq

/-- Opposite stub for a cycle-ear or internal path: `(f m, f (m - 1))`. -/
lemma opposite_stub_mem (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {w u : V} (hst : (w, u) ∈ stubFinset G) (hne_pend : stubKind G w u ≠ ChainKind.pendantPath) :
    let m := chainStop G w u
    let w' := deg2Seq G w u m
    let u' := deg2Seq G w u (m - 1)
    (w', u') ∈ stubFinset G ∧ (w', u') ≠ (w, u) ∧
      chainStop G w' u' = m ∧
      (∀ k ≤ m, deg2Seq G w' u' k = deg2Seq G w u (m - k)) ∧
      chainVertices G w' u' = chainVertices G w u := by
  have ⟨hdw, hadj, _, _⟩ := stub_adj_and_deg G hst
  have ⟨hm2, hmle, hdm_ne2, hdeg_mid⟩ := chainStop_spec G hst
  have hinv := chain_invariants G hconn hn hst
  set m := chainStop G w u
  set f := deg2Seq G w u
  set w' := f m
  set u' := f (m - 1)
  have hdm1 : G.degree w' ≠ 1 := by
    intro h1
    apply hne_pend
    dsimp [stubKind]; rw [if_pos h1]
  have hdm3 : 3 ≤ G.degree w' := by
    have hpos := degree_pos_of_connected G hconn hn w'
    omega
  have hdu' : G.degree u' = 2 := hdeg_mid (m - 1) (by omega) (by omega)
  have hprops := deg2Seq_adj_and_ne G hadj (m - 1) (fun i h1 h2 => hdeg_mid i h1 (by omega))
  have hadj' : G.Adj w' u' := by
    have := hprops.1 (m - 1) (le_refl _)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at this
    exact this.symm
  have hst' : (w', u') ∈ stubFinset G := by
    rw [mem_stubFinset_iff]
    refine ⟨(mem_hubFinset_iff G w').mpr hdm3, ?_⟩
    simp only [coreDeg2Neighbors, coreNeighbors, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_union, G.mem_neighborFinset]
    refine ⟨⟨hadj', ?_⟩, hdu'⟩
    rintro (hdl | hpm)
    · have := ((mem_directLeaves_iff G w' u').mp hdl).2; omega
    · obtain ⟨_, _, l, hu'l, hdl⟩ := (mem_pendantP2Mids_iff G w' u').mp hpm
      have hadj_prev : G.Adj u' (f (m - 2)) := by
        have := hprops.1 (m - 2) (by omega)
        have hidx : m - 2 + 1 = m - 1 := by omega
        rw [hidx] at this; exact this.symm
      have hne_pw : w' ≠ f (m - 2) := by
        have := hprops.2 (m - 1) (by omega) (le_refl _)
        have h1 : m - 1 + 1 = m := by omega
        have h2 : m - 1 - 1 = m - 2 := by omega
        rw [h1, h2] at this; exact this
      have hnb := neighborFinset_eq_pair_of_degree_eq_two G hdu' hadj'.symm hadj_prev hne_pw
      have hlm : l ∈ G.neighborFinset u' := mem_nb.mpr hu'l
      rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hlm
      rcases hlm with rfl | rfl
      · omega
      · by_cases hm_eq2 : m = 2
        · rw [hm_eq2] at hdl; simp [f] at hdl; omega
        · have := hdeg_mid (m - 2) (by omega) (by omega); omega
  have hne_pair : (w', u') ≠ (w, u) := by
    intro heq
    have h1 : w' = w := congr_arg Prod.fst heq
    have h2 : u' = u := congr_arg Prod.snd heq
    have hkind : stubKind G w u = ChainKind.cycleEar := by
      dsimp [stubKind]; rw [if_neg hdm1, if_pos h1]
    have hce := hinv.2.2.2.2.2.2
    rw [hkind] at hce
    exact hce.2.2.2.2.2 (by rwa [hce.2.1])
  have hrev := deg2Seq_reverse G hadj (by omega : 1 ≤ m) hdeg_mid
  have hrev' : ∀ k ≤ m, deg2Seq G w' u' k = f (m - k) := hrev
  have hstop' : chainStop G w' u' = m := by
    have ⟨hm'2, hm'le, hdm'_ne2, hdeg'_mid⟩ := chainStop_spec G hst'
    apply le_antisymm
    · apply Classical.byContradiction; intro hgt
      have hlt : m < chainStop G w' u' := by omega
      have hd_m := hdeg'_mid m (by omega) hlt
      rw [hrev' m (le_refl m), Nat.sub_self] at hd_m
      dsimp only [f] at hd_m
      rw [deg2Seq_zero] at hd_m
      omega
    · apply Classical.byContradiction; intro hgt
      have hlt : chainStop G w' u' < m := by omega
      have hd := hdeg_mid (m - chainStop G w' u') (by omega) (by omega)
      rw [← hrev' (chainStop G w' u') (by omega)] at hd
      exact hdm'_ne2 hd
  have hlen' : chainLen G w' u' = m - 1 := by
    unfold chainLen; dsimp only
    rw [hstop', hrev' m (le_refl m), Nat.sub_self]
    dsimp only [f]
    rw [deg2Seq_zero, if_neg (by omega : G.degree w ≠ 1)]
  have hlen : chainLen G w u = m - 1 := by
    unfold chainLen; rw [if_neg hdm1]
  have hverts : chainVertices G w' u' = chainVertices G w u := by
    ext v
    simp only [chainVertices, Finset.mem_image, Finset.mem_range, chainVertex, hlen', hlen]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨m - 2 - i, by omega, ?_⟩
      rw [hrev (i + 1) (by omega)]
      congr 1; omega
    · rintro ⟨i, hi, rfl⟩
      refine ⟨m - 2 - i, by omega, ?_⟩
      rw [hrev (m - 2 - i + 1) (by omega)]
      congr 1; omega
  exact ⟨hst', hne_pair, hstop', hrev, hverts⟩

/-- Every chain is disjoint from every hub block. -/
lemma chainVertices_disjoint_hubBlock (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {w u : V} (hst : (w, u) ∈ stubFinset G) {w' : V} (hw' : w' ∈ hubFinset G) :
    Disjoint (chainVertices G w u) (hubBlock G w') := by
  have hinv := chain_invariants G hconn hn hst
  have hdw' : 3 ≤ G.degree w' := (mem_hubFinset_iff G w').mp hw'
  rw [Finset.disjoint_left]
  intro v hv_ch hv_hb
  rw [chainVertices, Finset.mem_image] at hv_ch
  obtain ⟨i, hi, rfl⟩ := hv_ch
  rw [Finset.mem_range] at hi
  have hdv_le2 : G.degree (chainVertex G w u i) ≤ 2 := hinv.1 i hi
  unfold hubBlock at hv_hb
  simp only [Finset.mem_union, Finset.mem_singleton] at hv_hb
  rcases hv_hb with ((rfl | hm) | hl) | hd
  · omega
  · -- v = chainVertex i is a pendantP2Mid of w': its neighbors are w' (deg ≥ 3) and a leaf l (deg 1)
    have hsp := (mem_pendantP2Mids_iff G w' _).mp hm
    obtain ⟨l, hvl, hdl⟩ := hsp.2.2
    have hne_wl : w' ≠ l := fun h => by subst h; omega
    have hnb := neighborFinset_eq_pair_of_degree_eq_two G hsp.2.1 hsp.1.symm hvl hne_wl
    have hleft_adj : G.Adj (chainVertex G w u i) (deg2Seq G w u i) := by
      by_cases hi0 : i = 0
      · subst hi0; exact hinv.2.2.2.2.1.symm
      · have := hinv.2.2.2.2.2.1 (i - 1) (by omega)
        have hidx : i - 1 + 1 = i := by omega
        have hidx2 : i - 1 + 2 = i + 1 := by omega
        rw [hidx, hidx2] at this; exact this.symm
    have hright_adj : G.Adj (chainVertex G w u i) (deg2Seq G w u (i + 2)) := by
      have ⟨_, hadj, _, _⟩ := stub_adj_and_deg G hst
      have ⟨_, _, _, hdeg_mid⟩ := chainStop_spec G hst
      have hprops := deg2Seq_adj_and_ne G hadj (chainStop G w u - 1) (fun t h1 h2 => hdeg_mid t h1 (by omega))
      have hil : i + 1 < chainStop G w u := by
        by_cases h1 : G.degree (deg2Seq G w u (chainStop G w u)) = 1
        · have hLeq : chainLen G w u = chainStop G w u := by unfold chainLen; rw [if_pos h1]
          have : i + 1 ≠ chainStop G w u := fun h => by
            have := hsp.2.1; unfold chainVertex at this; rw [h, h1] at this; omega
          omega
        · have hLeq : chainLen G w u = chainStop G w u - 1 := by unfold chainLen; rw [if_neg h1]
          omega
      exact hprops.1 (i + 1) (by omega)
    have hleft_mem : deg2Seq G w u i ∈ G.neighborFinset (chainVertex G w u i) :=
      mem_nb.mpr hleft_adj
    have hright_mem : deg2Seq G w u (i + 2) ∈ G.neighborFinset (chainVertex G w u i) :=
      mem_nb.mpr hright_adj
    rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hleft_mem hright_mem
    -- If i = 0, u = chainVertex 0 has no leaf neighbor (contradicting hvl & hdl)
    by_cases hi0 : i = 0
    · subst hi0
      exact (stub_adj_and_deg G hst).2.2.2 l hvl hdl
    · -- i ≥ 1: deg2Seq i has degree 2, so cannot equal w' (deg ≥ 3) or l (deg 1)!
      have hdi : G.degree (deg2Seq G w u i) = 2 := by
        have := hinv.2.1 (i - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at this
      rcases hleft_mem with h | h <;> (rw [h] at hdi; omega)
  · -- v is a pendantP2Leaf of w': deg v = 1, unique neighbor m has deg 2 and is adjacent to w'
    obtain ⟨hdv, m, hm, hmv, _⟩ := mem_pendantP2Leaves_spec G hw' hl
    have hdm := ((mem_pendantP2Mids_iff G w' m).mp hm).2.1
    have hwm := ((mem_pendantP2Mids_iff G w' m).mp hm).1
    -- Since deg v = 1, v must be the last vertex of a pendant path (L ≥ 3)
    have hi_last : i + 1 = chainLen G w u := by
      apply Classical.byContradiction; intro hne
      have := hinv.2.1 i (by omega); unfold chainVertex at hdv; omega
    have hkind : stubKind G w u = ChainKind.pendantPath := by
      apply Classical.byContradiction; intro hne
      have hkc := hinv.2.2.2.2.2.2
      cases hk : stubKind G w u
      · rw [hk] at hkc
        have : G.degree (chainVertex G w u i) = 2 := by
          unfold chainVertex; rw [hi_last]; exact hkc.2.2.2.2.2
        omega
      · rw [hk] at hkc
        have : G.degree (chainVertex G w u i) = 2 := by
          unfold chainVertex; rw [hi_last]; exact hkc.2.2.2.2.1
        omega
      · exact hne hk
    have hkc := hinv.2.2.2.2.2.2
    rw [hkind] at hkc
    have hi2 : 2 ≤ i := by omega
    have hprev_adj : G.Adj (chainVertex G w u i) (deg2Seq G w u i) := by
      have := hinv.2.2.2.2.2.1 (i - 1) (by omega)
      have h1 : i - 1 + 1 = i := by omega
      have h2 : i - 1 + 2 = i + 1 := by omega
      rw [h1, h2] at this; exact this.symm
    have huniq := existsUnique_adj_of_degree_eq_one G hdv
    have hm_eq : m = deg2Seq G w u i := huniq.unique hmv.symm hprev_adj
    -- Now m = deg2Seq i has neighbors deg2Seq (i-1) (deg 2) and deg2Seq (i+1) (deg 1), NOT w' (deg ≥ 3)!
    have hprev2_adj : G.Adj (deg2Seq G w u i) (deg2Seq G w u (i - 1)) := by
      have := hinv.2.2.2.2.2.1 (i - 2) (by omega)
      have h1 : i - 2 + 1 = i - 1 := by omega
      have h2 : i - 2 + 2 = i := by omega
      rw [h1, h2] at this; exact this.symm
    have hdeg_im1 : G.degree (deg2Seq G w u (i - 1)) = 2 := by
      have := hinv.2.1 (i - 2) (by omega)
      have h1 : i - 2 + 1 = i - 1 := by omega
      rwa [h1] at this
    have hne_pn : deg2Seq G w u (i - 1) ≠ chainVertex G w u i := fun h => by
      rw [h] at hdeg_im1; omega
    have hnb := neighborFinset_eq_pair_of_degree_eq_two G (hm_eq ▸ hdm) hprev2_adj hprev_adj.symm hne_pn
    have hw'm : w' ∈ G.neighborFinset (deg2Seq G w u i) :=
      mem_nb.mpr (hm_eq ▸ hwm.symm)
    rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hw'm
    rcases hw'm with h | h
    · rw [← h] at hdeg_im1; omega
    · rw [← h] at hdv; omega
  · -- v is a directLeaf of w': deg v = 1, unique neighbor is w' (deg ≥ 3), but chain neighbor has deg 2!
    have hd_sp := (mem_directLeaves_iff G w' _).mp hd
    have hdv : G.degree (chainVertex G w u i) = 1 := hd_sp.2
    have hi_last : i + 1 = chainLen G w u := by
      apply Classical.byContradiction; intro hne
      have := hinv.2.1 i (by omega); unfold chainVertex at hdv; omega
    have hkind : stubKind G w u = ChainKind.pendantPath := by
      apply Classical.byContradiction; intro hne
      have hkc := hinv.2.2.2.2.2.2
      cases hk : stubKind G w u
      · rw [hk] at hkc
        have : G.degree (chainVertex G w u i) = 2 := by
          unfold chainVertex; rw [hi_last]; exact hkc.2.2.2.2.2
        omega
      · rw [hk] at hkc
        have : G.degree (chainVertex G w u i) = 2 := by
          unfold chainVertex; rw [hi_last]; exact hkc.2.2.2.2.1
        omega
      · exact hne hk
    have hkc := hinv.2.2.2.2.2.2
    rw [hkind] at hkc
    have hprev_adj : G.Adj (chainVertex G w u i) (deg2Seq G w u i) := by
      have := hinv.2.2.2.2.2.1 (i - 1) (by omega)
      have h1 : i - 1 + 1 = i := by omega
      have h2 : i - 1 + 2 = i + 1 := by omega
      rw [h1, h2] at this; exact this.symm
    have hdeg_i : G.degree (deg2Seq G w u i) = 2 := by
      have := hinv.2.1 (i - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at this
    have huniq := existsUnique_adj_of_degree_eq_one G hdv
    have hw'_eq : w' = deg2Seq G w u i := huniq.unique hd_sp.1.symm hprev_adj
    rw [hw'_eq] at hdw'; omega

/-- If two stubs `(w₁, u₁)` and `(w₂, u₂)` share a vertex in their chains, then either
    they are equal or `(w₂, u₂)` is the opposite stub of `(w₁, u₁)` (so their chains coincide). -/
lemma stub_eq_or_opposite_of_inter (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {w₁ u₁ w₂ u₂ : V} (h₁ : (w₁, u₁) ∈ stubFinset G) (h₂ : (w₂, u₂) ∈ stubFinset G)
    {v : V} (hv₁ : v ∈ chainVertices G w₁ u₁) (hv₂ : v ∈ chainVertices G w₂ u₂) :
    (w₂, u₂) = (w₁, u₁) ∨
      (stubKind G w₁ u₁ ≠ ChainKind.pendantPath ∧
        (w₂, u₂) = (deg2Seq G w₁ u₁ (chainStop G w₁ u₁), deg2Seq G w₁ u₁ (chainStop G w₁ u₁ - 1))) := by
  have hinv₁ := chain_invariants G hconn hn h₁
  have hinv₂ := chain_invariants G hconn hn h₂
  have hstop₁ := chainStop_spec G h₁
  have hstop₂ := chainStop_spec G h₂
  rw [chainVertices, Finset.mem_image] at hv₁ hv₂
  obtain ⟨i, hi, rfl⟩ := hv₁
  obtain ⟨j, hj, hij_eq⟩ := hv₂
  rw [Finset.mem_range] at hi hj
  -- Let f₁ = deg2Seq w₁ u₁, f₂ = deg2Seq w₂ u₂; we have f₁ (i+1) = f₂ (j+1)
  set m₁ := chainStop G w₁ u₁
  set m₂ := chainStop G w₂ u₂
  set f₁ := deg2Seq G w₁ u₁
  set f₂ := deg2Seq G w₂ u₂
  have hprops₁ := deg2Seq_adj_and_ne G (stub_adj_and_deg G h₁).2.1 (m₁ - 1)
    (fun t h1 h2 => hstop₁.2.2.2 t h1 (by omega))
  have hprops₂ := deg2Seq_adj_and_ne G (stub_adj_and_deg G h₂).2.1 (m₂ - 1)
    (fun t h1 h2 => hstop₂.2.2.2 t h1 (by omega))
  -- Compare neighbors of v = f₁ (i+1) = f₂ (j+1) to align directions!
  -- First handle the case deg v = 1 (both are leaf endpoints of pendant paths, step back one)
  have align_at_deg2 : ∀ (a b : ℕ), 1 ≤ a → a < m₁ → 1 ≤ b → b < m₂ → f₁ a = f₂ b →
      (w₂, u₂) = (w₁, u₁) ∨ (stubKind G w₁ u₁ ≠ ChainKind.pendantPath ∧ (w₂, u₂) = (f₁ m₁, f₁ (m₁ - 1))) := by
    intro a b ha1 ham hb1 hbm hab_eq
    have hda : G.degree (f₁ a) = 2 := hstop₁.2.2.2 a ha1 ham
    have hadj_a_prev : G.Adj (f₁ a) (f₁ (a - 1)) := by
      have := hprops₁.1 (a - 1) (by omega)
      rw [Nat.sub_add_cancel ha1] at this; exact this.symm
    have hadj_a_next : G.Adj (f₁ a) (f₁ (a + 1)) := hprops₁.1 a (by omega)
    have hne_a := hprops₁.2 a ha1 (by omega)
    have hnb_a := neighborFinset_eq_pair_of_degree_eq_two G hda hadj_a_prev hadj_a_next hne_a.symm
    have hadj_b_prev : G.Adj (f₁ a) (f₂ (b - 1)) := by
      rw [hab_eq]
      have := hprops₂.1 (b - 1) (by omega)
      rw [Nat.sub_add_cancel hb1] at this; exact this.symm
    have hmem : f₂ (b - 1) ∈ G.neighborFinset (f₁ a) := mem_nb.mpr hadj_b_prev
    rw [hnb_a, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hdir_same | hdir_opp
    · -- Same orientation: tracing backward from (f₁ a, f₁ (a-1)) = (f₂ b, f₂ (b-1)) hits (w₁, u₁) = (w₂, u₂)
      left
      have hrev₁ := deg2Seq_reverse G (stub_adj_and_deg G h₁).2.1 (by omega : 1 ≤ a)
        (fun t h1 h2 => hstop₁.2.2.2 t h1 (by omega))
      have hrev₂ := deg2Seq_reverse G (stub_adj_and_deg G h₂).2.1 (by omega : 1 ≤ b)
        (fun t h1 h2 => hstop₂.2.2.2 t h1 (by omega))
      have hseq_eq : ∀ k, deg2Seq G (f₁ a) (f₁ (a - 1)) k = deg2Seq G (f₂ b) (f₂ (b - 1)) k := by
        intro k; rw [hab_eq, hdir_same]
      have hab : a = b := by
        apply Classical.byContradiction; intro hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have heq0 : f₁ 0 = f₂ (b - a) := by
            have := hseq_eq a
            rw [hrev₁ a (le_refl a), Nat.sub_self, hrev₂ a (by omega)] at this; exact this
          have hd0 : 3 ≤ G.degree (f₁ 0) := (stub_adj_and_deg G h₁).1
          have hdb : G.degree (f₂ (b - a)) = 2 := hstop₂.2.2.2 (b - a) (by omega) (by omega)
          rw [heq0] at hd0; omega
        · have heq0 : f₁ (a - b) = f₂ 0 := by
            have := hseq_eq b
            rw [hrev₁ b (by omega), hrev₂ b (le_refl b), Nat.sub_self] at this; exact this
          have hd0 : 3 ≤ G.degree (f₂ 0) := (stub_adj_and_deg G h₂).1
          have hda' : G.degree (f₁ (a - b)) = 2 := hstop₁.2.2.2 (a - b) (by omega) (by omega)
          rw [heq0] at hda'; omega
      subst hab
      have hw_eq : w₂ = w₁ := by
        have := hseq_eq a
        rw [hrev₁ a (le_refl a), hrev₂ a (le_refl a), Nat.sub_self] at this
        exact this.symm
      have hu_eq : u₂ = u₁ := by
        have := hseq_eq (a - 1)
        rw [hrev₁ (a - 1) (by omega), hrev₂ (a - 1) (by omega)] at this
        have hidx : a - (a - 1) = 1 := by omega
        rw [hidx] at this; exact this.symm
      exact Prod.ext hw_eq hu_eq
    · -- Opposite orientation: tracing forward along f₁ from (f₁ a, f₁ (a+1)) = (f₂ b, f₂ (b-1)) hits (w₂, u₂)!
      right
      have hrev₂ := deg2Seq_reverse G (stub_adj_and_deg G h₂).2.1 (by omega : 1 ≤ b)
        (fun t h1 h2 => hstop₂.2.2.2 t h1 (by omega))
      -- Forward along f₁ from a: p k = f₁ (a + k) matches deg2Seq (f₁ a) (f₁ (a+1)) k
      have hfwd₁ : ∀ k ≤ m₁ - a, f₁ (a + k) = deg2Seq G (f₁ a) (f₁ (a + 1)) k := by
        apply walk_eq_deg2Seq G (fun k => f₁ (a + k)) rfl rfl
        · intro t ht; exact hprops₁.1 (a + t) (by omega)
        · intro t ht1 ht; have := hprops₁.2 (a + t) (by omega) (by omega)
          have h1 : a + t + 1 = a + (t + 1) := by omega
          have h2 : a + t - 1 = a + (t - 1) := by omega
          rwa [h1, h2] at this
        · intro t ht1 ht; exact hstop₁.2.2.2 (a + t) (by omega) (by omega)
      have hseq_eq : ∀ k, deg2Seq G (f₁ a) (f₁ (a + 1)) k = deg2Seq G (f₂ b) (f₂ (b - 1)) k := by
        intro k; rw [hab_eq, hdir_opp]
      have hba : m₁ - a = b := by
        apply Classical.byContradiction; intro hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have heq := (hfwd₁ (m₁ - a) (le_refl _)).trans ((hseq_eq (m₁ - a)).trans (hrev₂ (m₁ - a) (by omega)))
          have hidx : a + (m₁ - a) = m₁ := by omega
          rw [hidx] at heq
          have hdb : G.degree (f₂ (b - (m₁ - a))) = 2 := hstop₂.2.2.2 _ (by omega) (by omega)
          change f₁ m₁ = f₂ (b - (m₁ - a)) at heq
          rw [← heq] at hdb; exact hstop₁.2.2.1 hdb
        · have heq := (hfwd₁ b (by omega)).trans ((hseq_eq b).trans (hrev₂ b (le_refl b)))
          rw [Nat.sub_self, deg2Seq_zero] at heq
          have hda' : G.degree (f₁ (a + b)) = 2 := hstop₁.2.2.2 (a + b) (by omega) (by omega)
          rw [heq] at hda'
          have := (stub_adj_and_deg G h₂).1; omega
      have hw_eq : w₂ = f₁ m₁ := by
        have heq := (hfwd₁ b (by omega)).trans ((hseq_eq b).trans (hrev₂ b (le_refl b)))
        rw [Nat.sub_self, deg2Seq_zero] at heq
        have hidx : a + b = m₁ := by omega
        rw [hidx] at heq; exact heq.symm
      have hu_eq : u₂ = f₁ (m₁ - 1) := by
        have heq := (hfwd₁ (b - 1) (by omega)).trans ((hseq_eq (b - 1)).trans (hrev₂ (b - 1) (by omega)))
        have h1 : b - (b - 1) = 1 := by omega
        have h2 : a + (b - 1) = m₁ - 1 := by omega
        rw [h1, deg2Seq_one, h2] at heq; exact heq.symm
      have hne_pend : stubKind G w₁ u₁ ≠ ChainKind.pendantPath := by
        intro hp
        have hkc := hinv₁.2.2.2.2.2.2
        rw [hp] at hkc
        have hdw2 := (stub_adj_and_deg G h₂).1
        rw [hw_eq, ← hkc.2.1] at hdw2
        have := hkc.2.2; omega
      exact ⟨hne_pend, Prod.ext hw_eq hu_eq⟩
  -- Now dispatch on whether i + 1 < m₁
  by_cases hi_lt : i + 1 < m₁
  · have hj_lt : j + 1 < m₂ := by
      apply Classical.byContradiction; intro hge
      have hj_eq : j + 1 = m₂ := by
        have : chainLen G w₂ u₂ ≤ m₂ := by unfold chainLen; dsimp only; split_ifs <;> omega
        omega
      have hd1 := hstop₁.2.2.2 (i + 1) (by omega) hi_lt
      change f₂ (j + 1) = f₁ (i + 1) at hij_eq
      rw [← hij_eq, hj_eq] at hd1
      exact hstop₂.2.2.1 hd1
    exact align_at_deg2 (i + 1) (j + 1) (by omega) hi_lt (by omega) hj_lt hij_eq.symm
  · -- i + 1 = m₁, so deg v = 1 (pendant leaf of both chains); step back to unique neighbor!
    have hi_eq : i + 1 = m₁ := by
      have : chainLen G w₁ u₁ ≤ m₁ := by unfold chainLen; dsimp only; split_ifs <;> omega
      omega
    have hdm1 : G.degree (f₁ m₁) = 1 := by
      have h1 := hinv₁.1 i hi
      have hne2 := hstop₁.2.2.1
      have hpos := degree_pos_of_connected G hconn hn (f₁ m₁)
      have : G.degree (f₁ m₁) ≤ 2 := by rw [← hi_eq]; exact h1
      omega
    have hj_eq : j + 1 = m₂ := by
      apply Classical.byContradiction; intro hne
      have hj_lt : j + 1 < m₂ := by
        have : chainLen G w₂ u₂ ≤ m₂ := by unfold chainLen; dsimp only; split_ifs <;> omega
        omega
      have hd2 := hstop₂.2.2.2 (j + 1) (by omega) hj_lt
      change f₂ (j + 1) = f₁ (i + 1) at hij_eq
      rw [hij_eq, hi_eq, hdm1] at hd2; omega
    have hadj1 : G.Adj (f₁ m₁) (f₁ (m₁ - 1)) := by
      have := hprops₁.1 (m₁ - 1) (le_refl _)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m₁)] at this; exact this.symm
    have hadj2 : G.Adj (f₁ m₁) (f₂ (m₂ - 1)) := by
      have := hprops₂.1 (m₂ - 1) (le_refl _)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m₂)] at this
      change f₂ (j + 1) = f₁ (i + 1) at hij_eq
      rw [hi_eq, hj_eq] at hij_eq
      rw [← hij_eq]; exact this.symm
    have huniq := existsUnique_adj_of_degree_eq_one G hdm1
    have hprev_eq : f₁ (m₁ - 1) = f₂ (m₂ - 1) := huniq.unique hadj1 hadj2
    exact align_at_deg2 (m₁ - 1) (m₂ - 1) (by omega) (by omega) (by omega) (by omega) hprev_eq

open Classical in
/-- Every vertex outside all hub blocks belongs to `chainVertices G w u` for some stub `(w, u)`. -/
lemma exists_stub_of_not_mem_hubBlocks (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hhub : (hubFinset G).Nonempty)
    {v : V} (hv : ∀ w ∈ hubFinset G, v ∉ hubBlock G w) :
    ∃ p ∈ stubFinset G, v ∈ chainVertices G p.1 p.2 := by
  have hex_walk : ∃ k : ℕ, ∃ w ∈ hubFinset G, ∃ p : G.Walk v w, p.length = k := by
    obtain ⟨w, hw⟩ := hhub
    obtain ⟨p⟩ := hconn v w
    exact ⟨p.length, w, hw, p, rfl⟩
  set k₀ := Nat.find hex_walk
  obtain ⟨w, hw, p, hp_len⟩ := Nat.find_spec hex_walk
  have hmin : ∀ w' ∈ hubFinset G, ∀ q : G.Walk v w', k₀ ≤ q.length :=
    fun w' hw' q => Nat.find_min' hex_walk ⟨w', hw', q, rfl⟩
  have hk1 : 1 ≤ k₀ := by
    apply Classical.byContradiction; intro h0
    have hk0 : k₀ = 0 := by omega
    have hp0 : p.length = 0 := hp_len.trans hk0
    cases p with
    | nil => exact hv v hw (by simp [hubBlock])
    | cons _ _ => simp at hp0
  -- Replace `p` by `p.bypass` so `q = p.bypass.reverse` is a path of length `k₀`!
  let q := p.bypass.reverse
  have hq_path : q.IsPath := p.bypass_isPath.reverse
  have hq_len : q.length = k₀ := le_antisymm
    (by rw [SimpleGraph.Walk.length_reverse]; exact p.length_bypass_le.trans (le_of_eq hp_len))
    (by rw [SimpleGraph.Walk.length_reverse]; exact hmin w hw p.bypass)
  let seq : ℕ → V := fun i => q.getVert i
  have hseq0 : seq 0 = w := by simp [seq]
  have hseqk : seq k₀ = v := by simp [seq, ← hq_len]
  have hseq_adj : ∀ i < k₀, G.Adj (seq i) (seq (i + 1)) := by
    intro i hi; exact q.adj_getVert_succ (by omega)
  have hseq_inj : ∀ a b, a ≤ k₀ → b ≤ k₀ → seq a = seq b → a = b :=
    fun a b ha hb heq => hq_path.getVert_injOn (by simpa [hq_len] using ha) (by simpa [hq_len] using hb) heq
  have hseq_not_hub : ∀ i, 1 ≤ i → i ≤ k₀ → seq i ∉ hubFinset G := by
    intro i hi1 hik hhub_i
    have hmem_q : seq i ∈ q.support := q.getVert_mem_support i
    let q_suf := q.dropUntil (seq i) hmem_q
    have hlen_suf : q_suf.length < k₀ := by
      have hadd : (q.takeUntil (seq i) hmem_q).length + q_suf.length = q.length := by
        have := congr_arg SimpleGraph.Walk.length (q.take_spec hmem_q)
        rwa [SimpleGraph.Walk.length_append] at this
      have htake_pos : 1 ≤ (q.takeUntil (seq i) hmem_q).length := by
        apply Classical.byContradiction; intro h0
        have ht0 : (q.takeUntil (seq i) hmem_q).length = 0 := by omega
        have heq_w : w = seq i := SimpleGraph.Walk.eq_of_length_eq_zero ht0
        have := hseq_inj 0 i (by omega) hik (by rw [hseq0, heq_w])
        omega
      omega
    have := hmin (seq i) hhub_i q_suf.reverse
    rw [SimpleGraph.Walk.length_reverse] at this
    omega
  -- (c) For every `1 ≤ i < k₀`, `G.degree (seq i) = 2`!
  have hseq_deg2 : ∀ i, 1 ≤ i → i < k₀ → G.degree (seq i) = 2 := by
    intro i hi1 hik
    have hle2 : G.degree (seq i) ≤ 2 := by
      have hnh := hseq_not_hub i hi1 (by omega)
      rw [mem_hubFinset_iff] at hnh; omega
    have hge2 : 2 ≤ G.degree (seq i) := by
      have h1 := hseq_adj (i - 1) (by omega)
      rw [Nat.sub_add_cancel hi1] at h1
      have h2 := hseq_adj i hik
      have hne : seq (i - 1) ≠ seq (i + 1) := fun h => by
        have := hseq_inj (i - 1) (i + 1) (by omega) (by omega) h; omega
      rw [← G.card_neighborFinset_eq_degree]
      have hsub : ({seq (i - 1), seq (i + 1)} : Finset V) ⊆ G.neighborFinset (seq i) := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [G.mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact h1.symm
        · exact h2
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hne] at this
    omega
  -- Now let u = seq 1; we show (w, u) ∈ stubFinset G!
  let u := seq 1
  have hadj_wu : G.Adj w u := by simpa [seq, hseq0, u] using hseq_adj 0 (by omega)
  have hst : (w, u) ∈ stubFinset G := by
    rw [mem_stubFinset_iff]
    refine ⟨hw, ?_⟩
    -- First show deg u = 2 (cannot be 1 since if k₀ = 1 and deg u = 1, v = u ∈ directLeaves w ⊆ hubBlock w!)
    have hdu : G.degree u = 2 := by
      by_cases hk1_eq : k₀ = 1
      · have hvu : v = u := by rw [← hseqk, hk1_eq]
        have hpos := degree_pos_of_connected G hconn hn u
        have hnh := hseq_not_hub 1 (le_refl 1) (by omega)
        rw [mem_hubFinset_iff] at hnh
        have hne1 : G.degree u ≠ 1 := fun hd1 =>
          hv w hw (by
            rw [hvu]; unfold hubBlock
            exact Finset.mem_union_right _ ((mem_directLeaves_iff G w u).mpr ⟨hadj_wu, hd1⟩))
        dsimp only [u] at hpos hne1 ⊢
        omega
      · exact hseq_deg2 1 (le_refl 1) (by omega)
    simp only [coreDeg2Neighbors, coreNeighbors, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_union, G.mem_neighborFinset]
    refine ⟨⟨hadj_wu, ?_⟩, hdu⟩
    rintro (hdl | hpm)
    · have := ((mem_directLeaves_iff G w u).mp hdl).2; omega
    · -- If u ∈ pendantP2Mids w, then u's other neighbor is a leaf `l ∈ hubBlock w`!
      -- So seq 1 = u ∈ hubBlock w, and if k₀ ≥ 2 then seq 2 = l has deg 1 so k₀ = 2, giving v = l ∈ hubBlock w!
      have hsp := pendantP2_leaf_spec G hw hpm
      by_cases hk1_eq : k₀ = 1
      · exact hv w hw (by
          rw [← hseqk, hk1_eq]; unfold hubBlock
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hpm)))
      · have hseq2_eq : seq 2 = nextDeg2 G w u := by
          have hadj12 : G.Adj u (seq 2) := hseq_adj 1 (by omega)
          have hne02 : seq 2 ≠ w := fun h => by
            have := hseq_inj 0 2 (by omega) (by omega) (by rw [hseq0, h]); omega
          exact (nextDeg2_eq_of_adj_ne G hdu hadj_wu hadj12 hne02).symm
        have hk2_eq : k₀ = 2 := by
          apply Classical.byContradiction; intro hne2
          have hd2 := hseq_deg2 2 (by omega) (by omega)
          rw [hseq2_eq, hsp.2.2] at hd2; omega
        exact hv w hw (by
          rw [← hseqk, hk2_eq, hseq2_eq]; unfold hubBlock
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨u, hpm, rfl⟩)))
  -- Now `seq` matches `deg2Seq G w u` on `0 .. k₀`, and `k₀ ≤ chainLen G w u`!
  have hmatch := walk_eq_deg2Seq G seq hseq0 rfl hseq_adj
    (fun i hi1 hik h => by
      have := hseq_inj (i + 1) (i - 1) (by omega) (by omega) h; omega)
    hseq_deg2
  have hstop := chainStop_spec G hst
  have hk_le_stop : k₀ ≤ chainStop G w u := by
    apply Classical.byContradiction; intro hgt
    have hlt : chainStop G w u < k₀ := by omega
    have hd := hseq_deg2 (chainStop G w u) (by omega) hlt
    rw [hmatch (chainStop G w u) (by omega)] at hd
    exact hstop.2.2.1 hd
  have hk_le_len : k₀ ≤ chainLen G w u := by
    unfold chainLen; dsimp only
    split_ifs with hd1
    · exact hk_le_stop
    · by_cases heq : k₀ = chainStop G w u
      · exfalso
        have hnh := hseq_not_hub k₀ hk1 (le_refl k₀)
        rw [mem_hubFinset_iff] at hnh
        have hne2 := hstop.2.2.1
        rw [← heq, ← hmatch k₀ (le_refl k₀)] at hne2 hd1
        have hpos := degree_pos_of_connected G hconn hn (seq k₀)
        omega
      · omega
  refine ⟨(w, u), hst, ?_⟩
  rw [chainVertices, Finset.mem_image]
  refine ⟨k₀ - 1, Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
  unfold chainVertex
  rw [Nat.sub_add_cancel hk1, ← hmatch k₀ (le_refl k₀), hseqk]

/-- The finite set of all canonical chain vertex sets. -/
noncomputable def chainBlocks : Finset (Finset V) :=
  (stubFinset G).image fun p => chainVertices G p.1 p.2

/-- Exact fiber of a chain block `C = chainVertices G w u` in `stubFinset G`. -/
lemma stub_fiber_of_chain (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {w u : V} (hst : (w, u) ∈ stubFinset G) :
    let fib := (stubFinset G).filter fun p => chainVertices G p.1 p.2 = chainVertices G w u
    if stubKind G w u = ChainKind.pendantPath then
      fib = {(w, u)}
    else
      let m := chainStop G w u
      fib = {(w, u), (deg2Seq G w u m, deg2Seq G w u (m - 1))} ∧
        (deg2Seq G w u m, deg2Seq G w u (m - 1)) ≠ (w, u) := by
  have hinv := chain_invariants G hconn hn hst
  have hne_ch : (chainVertices G w u).Nonempty := by
    have hlen_pos : 1 ≤ chainLen G w u := by
      have hkc := hinv.2.2.2.2.2.2
      cases hk : stubKind G w u <;> rw [hk] at hkc <;> omega
    exact ⟨chainVertex G w u 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  split_ifs with hpend
  · ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hp_st, hp_eq⟩
      obtain ⟨v, hv⟩ := hne_ch
      have hvp : v ∈ chainVertices G p.1 p.2 := hp_eq.symm ▸ hv
      rcases stub_eq_or_opposite_of_inter G hconn hn hst hp_st hv hvp with h | ⟨hne, _⟩
      · exact h
      · exact absurd hpend hne
    · rintro rfl; exact ⟨hst, rfl⟩
  · have hopp := opposite_stub_mem G hconn hn hst hpend
    refine ⟨?_, hopp.2.1⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp_st, hp_eq⟩
      obtain ⟨v, hv⟩ := hne_ch
      have hvp : v ∈ chainVertices G p.1 p.2 := hp_eq.symm ▸ hv
      rcases stub_eq_or_opposite_of_inter G hconn hn hst hp_st hv hvp with h | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨hst, rfl⟩
      · exact ⟨hopp.1, hopp.2.2.2.2⟩

/-- Distinct chain blocks are pairwise disjoint. -/
lemma chainBlocks_disjoint (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {C₁ C₂ : Finset V} (h₁ : C₁ ∈ chainBlocks G) (h₂ : C₂ ∈ chainBlocks G) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  rw [chainBlocks, Finset.mem_image] at h₁ h₂
  obtain ⟨⟨w₁, u₁⟩, hst₁, rfl⟩ := h₁
  obtain ⟨⟨w₂, u₂⟩, hst₂, rfl⟩ := h₂
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  apply hne
  rcases stub_eq_or_opposite_of_inter G hconn hn hst₁ hst₂ hv₁ hv₂ with heq | ⟨hnp, heq⟩
  · have h1 : w₂ = w₁ := congr_arg Prod.fst heq
    have h2 : u₂ = u₁ := congr_arg Prod.snd heq
    subst h1; subst h2; rfl
  · have hopp := opposite_stub_mem G hconn hn hst₁ hnp
    have h1 : w₂ = deg2Seq G w₁ u₁ (chainStop G w₁ u₁) := congr_arg Prod.fst heq
    have h2 : u₂ = deg2Seq G w₁ u₁ (chainStop G w₁ u₁ - 1) := congr_arg Prod.snd heq
    rw [h1, h2, hopp.2.2.2.2]

/-- **Canonical Block Partition Theorem (Section 3.1)**:
    When $V_{\ge 3}(G)$ is nonempty, the hub blocks $\{B_w : w \in V_{\ge 3}\}$ together with
    `chainBlocks G` form a partition of $V(G)$. -/
theorem canonical_block_partition (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hhub : (hubFinset G).Nonempty) :
    let idx : Finset (V ⊕ Finset V) :=
      (hubFinset G).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (chainBlocks G).map ⟨Sum.inr, Sum.inr_injective⟩
    let blk : V ⊕ Finset V → Finset V := Sum.elim (hubBlock G) id
    ∀ v : V, ∃! j, j ∈ idx ∧ v ∈ blk j := by
  intro idx blk v
  by_cases hinhub : ∃ w ∈ hubFinset G, v ∈ hubBlock G w
  · obtain ⟨w, hw, hvw⟩ := hinhub
    refine ⟨Sum.inl w, ⟨Finset.mem_union_left _ (Finset.mem_map.mpr ⟨w, hw, rfl⟩), hvw⟩, ?_⟩
    rintro (w' | C) ⟨hj, hvj⟩
    · simp only [idx, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false] at hj
      obtain ⟨w'', hw'', rfl⟩ := hj
      exact congr_arg Sum.inl (hubBlock_unique_hub G hw'' hw hvj hvw)
    · simp only [idx, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq] at hj
      obtain ⟨C', hC', rfl⟩ := hj
      rw [chainBlocks, Finset.mem_image] at hC'
      obtain ⟨⟨w₀, u₀⟩, hst₀, rfl⟩ := hC'
      exact absurd hvw (Finset.disjoint_left.mp (chainVertices_disjoint_hubBlock G hconn hn hst₀ hw) hvj)
  · push_neg at hinhub
    obtain ⟨⟨w, u⟩, hst, hvu⟩ := exists_stub_of_not_mem_hubBlocks G hconn hn hhub hinhub
    let C := chainVertices G w u
    have hC : C ∈ chainBlocks G := Finset.mem_image.mpr ⟨(w, u), hst, rfl⟩
    refine ⟨Sum.inr C, ⟨Finset.mem_union_right _ (Finset.mem_map.mpr ⟨C, hC, rfl⟩), hvu⟩, ?_⟩
    rintro (w' | C') ⟨hj, hvj⟩
    · simp only [idx, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false] at hj
      obtain ⟨w'', hw'', rfl⟩ := hj
      exact absurd hvj (hinhub w'' hw'')
    · simp only [idx, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq] at hj
      obtain ⟨C'', hC'', rfl⟩ := hj
      apply Classical.byContradiction; intro hne
      have hne' : C'' ≠ C := fun h => hne (congr_arg Sum.inr h)
      exact Finset.disjoint_left.mp (chainBlocks_disjoint G hconn hn hC'' hC hne') hvj hvu

/-- **Multi-hub single-core-edge lemma (Section 3.2, Case 2)**:
    If $|V_{\ge 3}(G)| \ge 2$ and hub $w$ has $k_w = r_w = 1$, then its unique core degree-$2$
    neighbor $u$ starts an **internal path** (never a pendant path or cycle-ear). -/
lemma single_core_deg2_is_internalPath (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (h2hub : 2 ≤ hubCount G) {w u : V} (hw : w ∈ hubFinset G)
    (hk1 : (coreNeighbors G w).card = 1) (hu : u ∈ coreDeg2Neighbors G w) :
    stubKind G w u = ChainKind.internalPath := by
  have hst : (w, u) ∈ stubFinset G := (mem_stubFinset_iff G (w, u)).mpr ⟨hw, hu⟩
  have hinv := chain_invariants G hconn hn hst
  have hu_core : u ∈ coreNeighbors G w := (Finset.mem_filter.mp hu).1
  have hcore_eq : coreNeighbors G w = {u} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hk1
    have hxu : u = x := by rw [hx, Finset.mem_singleton] at hu_core; exact hu_core
    rwa [← hxu] at hx
  cases hk : stubKind G w u with
  | internalPath => rfl
  | cycleEar =>
      exfalso
      have hopp := opposite_stub_mem G hconn hn hst (by rw [hk]; decide)
      have hkc := hinv.2.2.2.2.2.2
      rw [hk] at hkc
      have hw'_eq : deg2Seq G w u (chainStop G w u) = w := hkc.2.2.1
      have hu'_mem : deg2Seq G w u (chainStop G w u - 1) ∈ coreDeg2Neighbors G w := by
        have h := ((mem_stubFinset_iff G _).mp hopp.1).2
        dsimp only at h
        rwa [hw'_eq] at h
      have hu'_core : deg2Seq G w u (chainStop G w u - 1) ∈ coreNeighbors G w :=
        (Finset.mem_filter.mp hu'_mem).1
      rw [hcore_eq, Finset.mem_singleton] at hu'_core
      exact hopp.2.1 (Prod.ext hw'_eq hu'_core)
  | pendantPath =>
      exfalso
      -- Show `hubBlock G w ∪ chainVertices G w u` is closed under adjacency, contradicting `2 ≤ hubCount G`!
      let S := hubBlock G w ∪ chainVertices G w u
      have hkc := hinv.2.2.2.2.2.2
      rw [hk] at hkc
      have hS_closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := by
        intro x hx y hxy
        rw [Finset.mem_union] at hx ⊢
        rcases hx with hx_hb | hx_ch
        · by_cases hxw : x = w
          · rw [hxw] at hxy
            by_cases hy_dl : y ∈ directLeaves G w
            · left; unfold hubBlock; exact Finset.mem_union_right _ hy_dl
            · by_cases hy_pm : y ∈ pendantP2Mids G w
              · left; unfold hubBlock
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hy_pm))
              · have hy_core : y ∈ coreNeighbors G w := by
                  rw [coreNeighbors, Finset.mem_sdiff, Finset.mem_union, G.mem_neighborFinset]
                  exact ⟨hxy, fun h => h.elim hy_dl hy_pm⟩
                rw [hcore_eq, Finset.mem_singleton] at hy_core
                right; rw [hy_core, chainVertices, Finset.mem_image]
                exact ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
          · exact Or.inl (hubBlock_adj_closed_away_from_hub G hw hx_hb hxw hxy)
        · rw [chainVertices, Finset.mem_image] at hx_ch
          obtain ⟨i, hi, rfl⟩ := hx_ch
          rw [Finset.mem_range] at hi
          by_cases hi_last : i + 1 = chainLen G w u
          · have hprev_adj : G.Adj (chainVertex G w u i) (deg2Seq G w u i) := by
              have := hinv.2.2.2.2.2.1 (i - 1) (by omega)
              have h1 : i - 1 + 1 = i := by omega
              have h2 : i - 1 + 2 = i + 1 := by omega
              rw [h1, h2] at this; exact this.symm
            have hdx : G.degree (chainVertex G w u i) = 1 := by
              unfold chainVertex; rw [hi_last]; exact hkc.2.2
            have huniq := existsUnique_adj_of_degree_eq_one G hdx
            have hy_eq : y = deg2Seq G w u i := huniq.unique hxy hprev_adj
            right; rw [hy_eq, chainVertices, Finset.mem_image]
            refine ⟨i - 1, Finset.mem_range.mpr (by omega), ?_⟩
            unfold chainVertex; congr 1; omega
          · have hdx : G.degree (chainVertex G w u i) = 2 := hinv.2.1 i (by omega)
            have hprev_adj : G.Adj (chainVertex G w u i) (deg2Seq G w u i) := by
              by_cases hi0 : i = 0
              · subst hi0; exact hinv.2.2.2.2.1.symm
              · have := hinv.2.2.2.2.2.1 (i - 1) (by omega)
                have h1 : i - 1 + 1 = i := by omega
                have h2 : i - 1 + 2 = i + 1 := by omega
                rw [h1, h2] at this; exact this.symm
            have hnext_adj : G.Adj (chainVertex G w u i) (deg2Seq G w u (i + 2)) :=
              hinv.2.2.2.2.2.1 i (by omega)
            have hne_pn : deg2Seq G w u (i + 2) ≠ deg2Seq G w u i := by
              have ⟨_, hadj, _, _⟩ := stub_adj_and_deg G hst
              have ⟨_, _, _, hdeg_mid⟩ := chainStop_spec G hst
              have hprops := deg2Seq_adj_and_ne G hadj (chainStop G w u - 1)
                (fun t h1 h2 => hdeg_mid t h1 (by omega))
              have := hprops.2 (i + 1) (by omega) (by omega)
              simpa using this
            have hnb := neighborFinset_eq_pair_of_degree_eq_two G hdx hprev_adj hnext_adj hne_pn.symm
            have hym : y ∈ G.neighborFinset (chainVertex G w u i) := mem_nb.mpr hxy
            rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hym
            rcases hym with rfl | rfl
            · by_cases hi0 : i = 0
              · subst hi0; left; unfold hubBlock
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self w)))
              · right; rw [chainVertices, Finset.mem_image]
                refine ⟨i - 1, Finset.mem_range.mpr (by omega), ?_⟩
                unfold chainVertex; congr 1; omega
            · right; rw [chainVertices, Finset.mem_image]
              exact ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩
      have hS_univ : S = Finset.univ :=
        finset_eq_univ_of_adj_closed G hconn ⟨w, Finset.mem_union_left _ (by simp [hubBlock])⟩ hS_closed
      have hcard_er : ((hubFinset G).erase w).card ≥ 1 := by
        rw [Finset.card_erase_of_mem hw]; unfold hubCount at h2hub; omega
      obtain ⟨w', hw'_er⟩ := Finset.card_pos.mp (by omega : 0 < ((hubFinset G).erase w).card)
      rw [Finset.mem_erase] at hw'_er
      have hw'_in : w' ∈ S := by rw [hS_univ]; exact Finset.mem_univ _
      rw [Finset.mem_union] at hw'_in
      rcases hw'_in with hhb | hch
      · exact hw'_er.1 (hubBlock_unique_hub G hw'_er.2 hw (by simp [hubBlock]) hhb)
      · exact Finset.disjoint_left.mp (chainVertices_disjoint_hubBlock G hconn hn hst hw'_er.2)
          hch (by simp [hubBlock])

end ChainDecomp

end RandicEnergy
