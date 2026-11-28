import RandicEnergy.HubAndPathBlocks
import RandicEnergy.DoubleSunsExact

/-!
# Universal Sharp Asymptotic Bound, Multi-Hub Theorem, and Corollary 3.4(a) (Section 3.2)

This module completes the formalization of Section 3 of the paper:
1. Small-order classification ($n \in \{2, 3, 4\}$):
   - $n = 2$: $G \cong K_2 = P_2$ with $\operatorname{RE}(K_2) = 2 \ge 2/\sqrt{2}$;
   - $n = 3$: $G \in \{P_3, C_3\}$ with $\operatorname{RE}(G) < 3/\sqrt{2}$;
   - $n = 4$: $G \cong P_4$ ($\operatorname{RE}(P_4) = 3 \ge 4/\sqrt{2}$) or $\operatorname{RE}(G) < 4/\sqrt{2}$.
2. Discharging framework (`stubCharge`, `randicEnergy_sub_le_sum_discharged`) combining the
   canonical block partition (`BlockDecomp`) with Lemmas 3.1 and 3.2 (`HubAndPathBlocks`).
3. **Theorem 3.3(b)** (`randicEnergy_multihub_le`): for every connected simple graph $G$ with
   $|V_{\ge 3}(G)| \ge 2$,
   $$\operatorname{RE}(G) \le \frac{n}{\sqrt{2}} - 0.014132\,|V_{\ge 3}(G)|.$$
4. **Theorem 3.3(a)** (`randicEnergy_lt_div_sqrt2` and `randicEnergy_lt_div_sqrt2_iff_not_K2_P4`):
   $\operatorname{RE}(G) < n/\sqrt{2}$ for every connected simple graph of order $n = 3$ or $n \ge 5$,
   with $K_2$ and $P_4$ the sole exceptions among all connected graphs of order $n \ge 2$.
5. **Corollary 3.4(a)** (`gfbStrict_of_hubCount_odd`, `gfbStrict_of_hubCount_even`):
   `GFBConjectureStrict G` holds whenever $|V_{\ge 3}(G)| \ge 9$ ($n$ odd) or
   $|V_{\ge 3}(G)| \ge 18$ ($n$ even).
-/

namespace RandicEnergy

set_option linter.unusedSectionVars false

open scoped Matrix BigOperators

/-! ## 1. Full-Graph Block Functional Identity -/

section FullBlock

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Hansen–Pedersen block functional on `Finset.univ` equals `randicEnergy G`. -/
lemma blockPhi_univ : blockPhi G (Finset.univ : Finset V) = randicEnergy G := by
  rw [randicEnergy_eq_trace_sqrt_sq]
  unfold blockPhi
  let P : Matrix {v : V // v ∈ (Finset.univ : Finset V)} V ℝ :=
    fun x v => if x.val = v then 1 else 0
  have hPTP : Pᵀ * P = 1 := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P]
    by_cases huv : u = v
    · subst huv; simp only [Matrix.one_apply_eq]
      rw [Finset.sum_eq_single (⟨u, Finset.mem_univ u⟩ : {x : V // x ∈ (Finset.univ : Finset V)})]
      · simp
      · intro x _ hx
        have hne : x.val ≠ u := fun h => hx (Subtype.ext h)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Matrix.one_apply_ne huv]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : x.val = u
      · rw [if_pos h1, if_neg (by rw [h1]; exact huv), mul_zero]
      · rw [if_neg h1, zero_mul]
  have hconj : ((randicMatrix G) ^ 2).submatrix
      (Subtype.val : {v : V // v ∈ (Finset.univ : Finset V)} → V) Subtype.val =
      P * ((randicMatrix G) ^ 2) * Pᵀ := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, P]
    rw [Finset.sum_eq_single y.val]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single x.val]
      · simp
      · intro u _ hu; rw [if_neg (Ne.symm hu), zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro v _ hv; rw [if_neg (Ne.symm hv), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  exact trace_psdSqrt_of_isometry_conj
    ((randicMatrix_sq_posSemidef G).submatrix Subtype.val)
    (randicMatrix_sq_posSemidef G) P hPTP hconj

/-- Excess of `Finset.univ` equals $\operatorname{RE}(G) - n/\sqrt{2}$. -/
lemma blockDelta_univ :
    blockDelta G (Finset.univ : Finset V) = randicEnergy G - (Fintype.card V : ℝ) / Real.sqrt 2 := by
  unfold blockDelta
  rw [blockPhi_univ, Finset.card_univ]

end FullBlock

/-! ## 2. Small Orders $n \in \{2, 3, 4\}$ -/

section SmallOrders

/-- Exact Randić energy of $K_2 = P_2$: $\operatorname{RE}(P_2) = 2$. -/
theorem randicEnergy_pathGraph_two : randicEnergy (pathGraph 2) = 2 := by
  rw [randicEnergy_eq_trace_sqrt_sq]
  have hR2 : (randicMatrix (pathGraph 2)) ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hdeg0 : (pathGraph 2).degree 0 = 1 := pathGraph_degree_zero (by norm_num)
    have hdeg1 : (pathGraph 2).degree 1 = 1 := pathGraph_degree_last (by norm_num)
    have hR_entry : ∀ i j : Fin 2, randicMatrix (pathGraph 2) i j = if i ≠ j then 1 else 0 := by
      intro i j
      fin_cases i <;> fin_cases j
      · change randicMatrix (pathGraph 2) 0 0 = _; simp [randicMatrix, pathGraph]
      · change randicMatrix (pathGraph 2) 0 1 = if (0 : Fin 2) ≠ 1 then 1 else 0
        unfold randicMatrix; rw [if_pos (by decide : (pathGraph 2).Adj 0 1), hdeg0, hdeg1]; norm_num
      · change randicMatrix (pathGraph 2) 1 0 = if (1 : Fin 2) ≠ 0 then 1 else 0
        unfold randicMatrix; rw [if_pos (by decide : (pathGraph 2).Adj 1 0), hdeg0, hdeg1]; norm_num
      · change randicMatrix (pathGraph 2) 1 1 = _; simp [randicMatrix, pathGraph]
    ext i j
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hR_entry]
  rw [trace_psdSqrt_fin2 (randicMatrix_sq_posSemidef (pathGraph 2)), hR2]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  norm_num

/-- Every connected simple graph of order $2$ is isomorphic to $P_2 = K_2$. -/
lemma connected_card_two_iso_pathGraph_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hn : Fintype.card V = 2) :
    Nonempty (G ≃g pathGraph 2) := by
  let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hn
  have hadj01 : G.Adj (e.symm 0) (e.symm 1) := by
    have hpos := degree_pos_of_connected G hconn (by omega) (e.symm 0)
    rw [← G.card_neighborFinset_eq_degree] at hpos
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have h0v : G.Adj (e.symm 0) v := mem_nb.mp hv
    have hne : e v ≠ 0 := fun h => G.loopless _ (by
      have hv0 : v = e.symm 0 := by rw [← h, e.symm_apply_apply]
      rwa [hv0] at h0v)
    have hv1 : e v = 1 := by
      have := (e v).isLt
      exact Fin.ext (by
        have hne_val : (e v).val ≠ 0 := fun h => hne (Fin.ext h)
        omega)
    have hveq : v = e.symm 1 := by rw [← hv1, e.symm_apply_apply]
    rwa [hveq] at h0v
  refine ⟨{
    toEquiv := e
    map_rel_iff' := by
      intro a b
      have hmap : ∀ i j : Fin 2, (pathGraph 2).Adj i j ↔ G.Adj (e.symm i) (e.symm j) := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [pathGraph, G.loopless, hadj01, hadj01.symm]
      simpa [e.symm_apply_apply] using hmap (e a) (e b)
  }⟩

/-- Every connected simple graph of order $3$ satisfies $\operatorname{RE}(G) < 3/\sqrt{2}$. -/
theorem connected_card_three_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hn : Fintype.card V = 3) :
    randicEnergy G < (Fintype.card V : ℝ) / Real.sqrt 2 := by
  have hnohub : hubFinset G = ∅ := by
    ext v; simp only [hubFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.not_mem_empty, iff_false, not_le]
    have hlt := G.degree_lt_card_verts v
    omega
  rcases connected_no_hubs_iso_path_or_cycle G hconn (by omega) hnohub with h | h
  · obtain ⟨e⟩ := h
    rw [randicEnergy_iso e, hn]
    exact randicEnergy_pathGraph_lt_div_sqrt2 (Or.inl rfl)
  · obtain ⟨e⟩ := h
    rw [randicEnergy_iso e, hn]
    exact randicEnergy_cycleGraph_lt_div_sqrt2 (Or.inl rfl)

/-- Every connected simple graph of order $4$ is either isomorphic to $P_4$ or satisfies
    $\operatorname{RE}(G) < 4/\sqrt{2}$. -/
theorem connected_card_four_classification {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hn : Fintype.card V = 4) :
    Nonempty (G ≃g pathGraph 4) ∨ randicEnergy G < (Fintype.card V : ℝ) / Real.sqrt 2 := by
  by_cases hnohub : hubFinset G = ∅
  · rcases connected_no_hubs_iso_path_or_cycle G hconn (by omega) hnohub with h | h
    · obtain ⟨e⟩ := h
      rw [hn] at e
      exact Or.inl ⟨e⟩
    · right
      obtain ⟨e⟩ := h
      rw [randicEnergy_iso e, hn]
      rw [randicEnergy_cycleGraph_closed (by norm_num)]
      norm_num
      have h4 : (4 : ℝ) / Real.sqrt 2 = 4 * (1 / Real.sqrt 2) := by ring
      linarith [inv_sqrt2_gt]
  · right
    have hne : (hubFinset G).Nonempty := Finset.nonempty_iff_ne_empty.mpr hnohub
    obtain ⟨w, hw⟩ := hne
    have hdw3 : G.degree w = 3 := by
      have hge := (mem_hubFinset_iff G w).mp hw
      have hlt := G.degree_lt_card_verts w
      omega
    have hnb_w : G.neighborFinset w = Finset.univ.erase w := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => by have hadj := mem_nb.mp hx; rw [h] at hadj; exact G.loopless w hadj, Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hn,
          G.card_neighborFinset_eq_degree, hdw3]
    have hadj_w : ∀ x : V, x ≠ w → G.Adj w x := fun x hx =>
      mem_nb.mp (by rw [hnb_w]; exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
    by_cases hall1 : ∀ x : V, x ≠ w → G.degree x = 1
    · -- Star $K_{1,3}$: `hubBlock G w = Finset.univ` and exact formula gives `RE = 2 < 4/√2`
      have hdl_eq : directLeaves G w = Finset.univ.erase w := by
        ext x; rw [mem_directLeaves_iff, Finset.mem_erase]
        constructor
        · rintro ⟨hadj, _⟩; exact ⟨fun h => G.loopless w (h ▸ hadj), Finset.mem_univ x⟩
        · rintro ⟨hne, _⟩; exact ⟨hadj_w x hne, hall1 x hne⟩
      have hpm_empty : pendantP2Mids G w = ∅ := by
        ext x; rw [mem_pendantP2Mids_iff]
        simp only [Finset.not_mem_empty, iff_false, not_and]
        intro hadj h2
        have := hall1 x (fun h => G.loopless w (h ▸ hadj))
        omega
      have hcore_empty : coreNeighbors G w = ∅ := by
        unfold coreNeighbors; rw [hnb_w, hdl_eq, hpm_empty, Finset.union_empty, Finset.sdiff_self]
      have hhb_univ : hubBlock G w = Finset.univ := by
        ext x; simp only [Finset.mem_univ, iff_true]
        unfold hubBlock
        by_cases hxw : x = w
        · subst hxw; simp
        · exact Finset.mem_union_right _ (by rw [hdl_eq]; exact Finset.mem_erase.mpr ⟨hxw, Finset.mem_univ x⟩)
      have hc0 : hubCoreParam G w = 0 := by
        unfold hubCoreParam; rw [hcore_empty]; simp
      have hex := blockDelta_hubBlock_eq G hw
      dsimp only at hex
      rw [hhb_univ, blockDelta_univ, hpm_empty, hdl_eq, hc0, hdw3,
        Finset.card_empty, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hn] at hex
      norm_num at hex
      have h4 : (4 : ℝ) / Real.sqrt 2 = 4 * (1 / Real.sqrt 2) := by ring
      rw [hn]; push_cast
      linarith [inv_sqrt2_gt]
    · -- At least one edge inside `Finset.univ.erase w` (Paw, $K_4 - e$, or $K_4$):
      -- Frobenius bound `frobNormSq (randicMatrix G) < 2` gives `RE(G) ≤ √4 * √(frobNormSq) < 4/√2`!
      push_neg at hall1
      obtain ⟨a, haw, hda_ne1⟩ := hall1
      have hda_ge2 : 2 ≤ G.degree a := by
        have hpos := degree_pos_of_connected G hconn (by omega) a
        omega
      have ha_other : ∃ b : V, G.Adj a b ∧ b ≠ w := by
        have hcard : 1 ≤ ((G.neighborFinset a).erase w).card := by
          rw [Finset.card_erase_of_mem (mem_nb.mpr (hadj_w a haw).symm),
            G.card_neighborFinset_eq_degree]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset a).erase w).card)
        rw [Finset.mem_erase, mem_nb] at hb
        exact ⟨b, hb.2, hb.1⟩
      obtain ⟨b, hab, hbw⟩ := ha_other
      have hba : b ≠ a := fun h => G.loopless a (h ▸ hab)
      have hcard_rem : ((Finset.univ.erase w).erase a |>.erase b).card = 1 := by
        rw [Finset.card_erase_of_mem (by simp [hbw, hba]),
          Finset.card_erase_of_mem (by simp [haw]),
          Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hn]
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard_rem
      have hc_mem : c ∈ ((Finset.univ.erase w).erase a).erase b := by rw [hc_eq]; simp
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc_mem
      rcases hc_mem with ⟨hcb, hca, hcw⟩
      have huniv4 : (Finset.univ : Finset V) = {w, a, b, c} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases hx1 : x = w; · exact Or.inl hx1
        by_cases hx2 : x = a; · exact Or.inr (Or.inl hx2)
        by_cases hx3 : x = b; · exact Or.inr (Or.inr (Or.inl hx3))
        right; right; right
        have hxm : x ∈ ((Finset.univ.erase w).erase a).erase b := by simp [hx1, hx2, hx3]
        rw [hc_eq, Finset.mem_singleton] at hxm; exact hxm
      have hwa : G.Adj w a := hadj_w a haw
      have hwb : G.Adj w b := hadj_w b hbw
      have hwc : G.Adj w c := hadj_w c hcw
      have hfrob_eq : frobNormSq (randicMatrix G) =
          ∑ u : V, ∑ v ∈ G.neighborFinset u, 1 / ((G.degree u : ℝ) * (G.degree v : ℝ)) := by
        rw [frobNormSq_eq_trace_transpose_mul, (randicMatrix_isSymm G).eq, ← sq, trace_randicMatrix_sq]
        unfold randicIndexMinusOne
        rw [← mul_assoc, (by norm_num : (2 : ℝ) * (1 / 2) = 1), one_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; simp [mem_nb]
      have hfrob_sum4 : ∀ f : V → ℝ, ∑ u : V, f u = f w + f a + f b + f c := by
        intro f
        change ∑ u ∈ (Finset.univ : Finset V), f u = _
        rw [huniv4, Finset.sum_insert (by simp [haw.symm, hbw.symm, hcw.symm]),
          Finset.sum_insert (by simp [hba.symm, hca.symm]),
          Finset.sum_pair hcb.symm]
        ring
      -- Compute neighbor sets & degrees in the 4 cases of `(G.Adj a c, G.Adj b c)`
      have hfrob_lt : frobNormSq (randicMatrix G) < 2 := by
        rw [hfrob_eq, hfrob_sum4]
        have hnbw_abc : G.neighborFinset w = {a, b, c} := by
          ext x; rw [hnb_w, Finset.mem_erase, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
          have hmem := (Finset.ext_iff.mp huniv4 x).mp (Finset.mem_univ x)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          constructor
          · rintro ⟨hxw, _⟩; exact hmem.resolve_left hxw
          · rintro (rfl | rfl | rfl) <;> exact ⟨by assumption, Finset.mem_univ _⟩
        by_cases hac : G.Adj a c <;> by_cases hbc : G.Adj b c
        · -- $K_4$: all degrees 3, `frobNormSq = 4/3 < 2`
          have hnba : G.neighborFinset a = {w, b, c} := by
            ext x; rw [mem_nb, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
            have hmem := (Finset.ext_iff.mp huniv4 x).mp (Finset.mem_univ x)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            constructor
            · intro h; rcases hmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd h (G.loopless _)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            · rintro (rfl | rfl | rfl); exact hwa.symm; exact hab; exact hac
          have hnbb : G.neighborFinset b = {w, a, c} := by
            ext x; rw [mem_nb, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
            have hmem := (Finset.ext_iff.mp huniv4 x).mp (Finset.mem_univ x)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            constructor
            · intro h; rcases hmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact absurd h (G.loopless _)
              · exact Or.inr (Or.inr rfl)
            · rintro (rfl | rfl | rfl); exact hwb.symm; exact hab.symm; exact hbc
          have hnbc : G.neighborFinset c = {w, a, b} := by
            ext x; rw [mem_nb, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
            have hmem := (Finset.ext_iff.mp huniv4 x).mp (Finset.mem_univ x)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            constructor
            · intro h; rcases hmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact absurd h (G.loopless _)
            · rintro (rfl | rfl | rfl); exact hwc.symm; exact hac.symm; exact hbc.symm
          have hda : G.degree a = 3 := by
            rw [← G.card_neighborFinset_eq_degree, hnba,
              Finset.card_insert_of_not_mem (by simp [hbw.symm, hcw.symm]), Finset.card_pair hcb.symm]
          have hdb : G.degree b = 3 := by
            rw [← G.card_neighborFinset_eq_degree, hnbb,
              Finset.card_insert_of_not_mem (by simp [haw.symm, hcw.symm]), Finset.card_pair hca.symm]
          have hdc : G.degree c = 3 := by
            rw [← G.card_neighborFinset_eq_degree, hnbc,
              Finset.card_insert_of_not_mem (by simp [haw.symm, hbw.symm]), Finset.card_pair hba.symm]
          rw [hnbw_abc, hnba, hnbb, hnbc,
            Finset.sum_insert (by simp [hba.symm, hca.symm]), Finset.sum_pair hcb.symm,
            Finset.sum_insert (by simp [hbw.symm, hcw.symm]), Finset.sum_pair hcb.symm,
            Finset.sum_insert (by simp [haw.symm, hcw.symm]), Finset.sum_pair hca.symm,
            Finset.sum_insert (by simp [haw.symm, hbw.symm]), Finset.sum_pair hba.symm,
            hdw3, hda, hdb, hdc]
          norm_num
        · -- $K_4 - e$ (missing `bc`): degrees `(3, 3, 2, 2)`, `frobNormSq = 14/9 < 2`
          have hnba : G.neighborFinset a = {w, b, c} := by
            ext x; rw [mem_nb, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
            have hmem := (Finset.ext_iff.mp huniv4 x).mp (Finset.mem_univ x)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            constructor
            · intro h; rcases hmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd h (G.loopless _)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            · rintro (rfl | rfl | rfl); exact hwa.symm; exact hab; exact hac
          have hnbb : G.neighborFinset b = {w, a} := by
            ext x; rw [mem_nb, Finset.mem_insert, Finset.mem_singleton]
            have hmem := (Finset.ext_iff.mp huniv4 x).mp (Finset.mem_univ x)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            constructor
            · intro h; rcases hmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd h (G.loopless _)
              · exact absurd h hbc
            · rintro (rfl | rfl); exact hwb.symm; exact hab.symm
          have hnbc : G.neighborFinset c = {w, a} := by
            ext x; rw [mem_nb, Finset.mem_insert, Finset.mem_singleton]
            have hmem := (Finset.ext_iff.mp huniv4 x).mp (Finset.mem_univ x)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            constructor
            · intro h; rcases hmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd h.symm hbc
              · exact absurd h (G.loopless _)
            · rintro (rfl | rfl); exact hwc.symm; exact hac.symm
          have hda : G.degree a = 3 := by
            rw [← G.card_neighborFinset_eq_degree, hnba,
              Finset.card_insert_of_not_mem (by simp [hbw.symm, hcw.symm]), Finset.card_pair hcb.symm]
          have hdb : G.degree b = 2 := by
            rw [← G.card_neighborFinset_eq_degree, hnbb, Finset.card_pair haw.symm]
          have hdc : G.degree c = 2 := by
            rw [← G.card_neighborFinset_eq_degree, hnbc, Finset.card_pair haw.symm]
          rw [hnbw_abc, hnba, hnbb, hnbc,
            Finset.sum_insert (by simp [hba.symm, hca.symm]), Finset.sum_pair hcb.symm,
            Finset.sum_insert (by simp [hbw.symm, hcw.symm]), Finset.sum_pair hcb.symm,
            Finset.sum_pair haw.symm, Finset.sum_pair haw.symm,
            hdw3, hda, hdb, hdc]
          norm_num
        · -- $K_4 - e$ (missing `ac`): degrees `(3, 2, 3, 2)`, `frobNormSq = 14/9 < 2`
          have hnba : G.neighborFinset a = {w, b} := by
            ext x; rw [mem_nb, Finset.mem_insert, Finset.mem_singleton]
            have hmem := (Finset.ext_iff.mp huniv4 x).mp (Finset.mem_univ x)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            constructor
            · intro h; rcases hmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd h (G.loopless _)
              · exact Or.inr rfl
              · exact absurd h hac
            · rintro (rfl | rfl); exact hwa.symm; exact hab
          have hnbb : G.neighborFinset b = {w, a, c} := by
            ext x; rw [mem_nb, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
            have hmem := (Finset.ext_iff.mp huniv4 x).mp (Finset.mem_univ x)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            constructor
            · intro h; rcases hmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact absurd h (G.loopless _)
              · exact Or.inr (Or.inr rfl)
            · rintro (rfl | rfl | rfl); exact hwb.symm; exact hab.symm; exact hbc
          have hnbc : G.neighborFinset c = {w, b} := by
            ext x; rw [mem_nb, Finset.mem_insert, Finset.mem_singleton]
            have hmem := (Finset.ext_iff.mp huniv4 x).mp (Finset.mem_univ x)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            constructor
            · intro h; rcases hmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd h.symm hac
              · exact Or.inr rfl
              · exact absurd h (G.loopless _)
            · rintro (rfl | rfl); exact hwc.symm; exact hbc.symm
          have hda : G.degree a = 2 := by
            rw [← G.card_neighborFinset_eq_degree, hnba, Finset.card_pair hbw.symm]
          have hdb : G.degree b = 3 := by
            rw [← G.card_neighborFinset_eq_degree, hnbb,
              Finset.card_insert_of_not_mem (by simp [haw.symm, hcw.symm]), Finset.card_pair hca.symm]
          have hdc : G.degree c = 2 := by
            rw [← G.card_neighborFinset_eq_degree, hnbc, Finset.card_pair hbw.symm]
          rw [hnbw_abc, hnba, hnbb, hnbc,
            Finset.sum_insert (by simp [hba.symm, hca.symm]), Finset.sum_pair hcb.symm,
            Finset.sum_pair hbw.symm,
            Finset.sum_insert (by simp [haw.symm, hcw.symm]), Finset.sum_pair hca.symm,
            Finset.sum_pair hbw.symm,
            hdw3, hda, hdb, hdc]
          norm_num
        · -- Paw (only `ab`): degrees `(3, 2, 2, 1)`, `frobNormSq = 11/6 < 2`
          have hnba : G.neighborFinset a = {w, b} := by
            ext x; rw [mem_nb, Finset.mem_insert, Finset.mem_singleton]
            have hmem := (Finset.ext_iff.mp huniv4 x).mp (Finset.mem_univ x)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            constructor
            · intro h; rcases hmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd h (G.loopless _)
              · exact Or.inr rfl
              · exact absurd h hac
            · rintro (rfl | rfl); exact hwa.symm; exact hab
          have hnbb : G.neighborFinset b = {w, a} := by
            ext x; rw [mem_nb, Finset.mem_insert, Finset.mem_singleton]
            have hmem := (Finset.ext_iff.mp huniv4 x).mp (Finset.mem_univ x)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            constructor
            · intro h; rcases hmem with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd h (G.loopless _)
              · exact absurd h hbc
            · rintro (rfl | rfl); exact hwb.symm; exact hab.symm
          have hnbc : G.neighborFinset c = {w} := by
            ext x; rw [mem_nb, Finset.mem_singleton]
            have hmem := (Finset.ext_iff.mp huniv4 x).mp (Finset.mem_univ x)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            constructor
            · intro h; rcases hmem with rfl | rfl | rfl | rfl
              · rfl
              · exact absurd h.symm hac
              · exact absurd h.symm hbc
              · exact absurd h (G.loopless _)
            · rintro rfl; exact hwc.symm
          have hda : G.degree a = 2 := by
            rw [← G.card_neighborFinset_eq_degree, hnba, Finset.card_pair hbw.symm]
          have hdb : G.degree b = 2 := by
            rw [← G.card_neighborFinset_eq_degree, hnbb, Finset.card_pair haw.symm]
          have hdc : G.degree c = 1 := by
            rw [← G.card_neighborFinset_eq_degree, hnbc, Finset.card_singleton]
          rw [hnbw_abc, hnba, hnbb, hnbc,
            Finset.sum_insert (by simp [hba.symm, hca.symm]), Finset.sum_pair hcb.symm,
            Finset.sum_pair hbw.symm, Finset.sum_pair haw.symm, Finset.sum_singleton,
            hdw3, hda, hdb, hdc]
          norm_num
      have hcs := nuclearNorm_le_sqrt_card_mul_frobNorm (randicMatrix G)
      rw [← randicEnergy_eq_nuclearNorm, hn] at hcs
      have h4sq : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by norm_num
      have hfrob_rt : frobNorm (randicMatrix G) < Real.sqrt 2 :=
        Real.sqrt_lt_sqrt (frobNormSq_nonneg _) hfrob_lt
      have h4div : ((4 : ℕ) : ℝ) / Real.sqrt 2 = 2 * Real.sqrt 2 := by
        push_cast
        rw [div_eq_iff (by positivity : (Real.sqrt 2 : ℝ) ≠ 0)]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hn, h4div]
      rw [h4sq] at hcs
      linarith

end SmallOrders

/-! ## 3. Discharging Framework (Section 3.2) -/

section Discharging

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Discharging charge transferred along a directed hub-to-core-degree-2 stub `(w, u)`. -/
noncomputable def stubCharge (p : V × V) : ℝ :=
  match stubKind G p.1 p.2 with
  | ChainKind.internalPath => 0.061609
  | ChainKind.cycleEar => 0.061609
  | ChainKind.pendantPath => if G.degree p.1 = 3 then 0.032995 else 0.082690

lemma stubCharge_ge_d3 (p : V × V) : (0.032995 : ℝ) ≤ stubCharge G p := by
  unfold stubCharge
  cases stubKind G p.1 p.2 <;> norm_num
  split_ifs <;> norm_num

lemma stubCharge_ge_d4 {w u : V} (hd4 : 4 ≤ G.degree w) :
    (0.061609 : ℝ) ≤ stubCharge G (w, u) := by
  unfold stubCharge
  cases stubKind G w u <;> norm_num
  rw [if_neg (by omega : G.degree w ≠ 3)]; norm_num

lemma stubCharge_eq_of_internalPath {w u : V} (h : stubKind G w u = ChainKind.internalPath) :
    stubCharge G (w, u) = 0.061609 := by
  unfold stubCharge; rw [h]

lemma sum_stubCharge_ge_d3 (w : V) :
    0.032995 * ((coreDeg2Neighbors G w).card : ℝ) ≤
      ∑ u ∈ coreDeg2Neighbors G w, stubCharge G (w, u) := by
  calc 0.032995 * ((coreDeg2Neighbors G w).card : ℝ)
      = ∑ _u ∈ coreDeg2Neighbors G w, (0.032995 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ coreDeg2Neighbors G w, stubCharge G (w, u) :=
          Finset.sum_le_sum fun u _ => stubCharge_ge_d3 G (w, u)

lemma sum_stubCharge_ge_d4 {w : V} (hd4 : 4 ≤ G.degree w) :
    0.061609 * ((coreDeg2Neighbors G w).card : ℝ) ≤
      ∑ u ∈ coreDeg2Neighbors G w, stubCharge G (w, u) := by
  calc 0.061609 * ((coreDeg2Neighbors G w).card : ℝ)
      = ∑ _u ∈ coreDeg2Neighbors G w, (0.061609 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ coreDeg2Neighbors G w, stubCharge G (w, u) :=
          Finset.sum_le_sum fun u _ => stubCharge_ge_d4 G hd4

/-- Every chain block has negative remaining charge after sending its discharging amounts along its stubs. -/
lemma chainBlock_discharged_le_zero (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {C : Finset V} (hC : C ∈ chainBlocks G) :
    blockDelta G C +
      ∑ p ∈ (stubFinset G).filter (fun p => chainVertices G p.1 p.2 = C), stubCharge G p ≤ 0 := by
  rw [chainBlocks, Finset.mem_image] at hC
  obtain ⟨⟨w, u⟩, hst, rfl⟩ := hC
  have hfib := stub_fiber_of_chain G hconn hn hst
  dsimp only at hfib
  have ⟨hdw, _, _, _⟩ := stub_adj_and_deg G hst
  cases hk : stubKind G w u with
  | pendantPath =>
      rw [if_pos hk] at hfib
      rw [hfib, Finset.sum_singleton]
      unfold stubCharge; rw [hk]
      have hpb := blockDelta_pendantPath_bounds G hconn hn hst hk
      dsimp only at hpb
      by_cases hd3 : G.degree w = 3
      · rw [if_pos hd3]; linarith [hpb.1 hd3]
      · rw [if_neg hd3]; linarith [hpb.2.2.2.1 (by omega)]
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
      rw [hfib.1, Finset.sum_pair hfib.2.symm]
      unfold stubCharge
      rw [hk, hkind_opp]
      have hib := blockDelta_internalPath_lt G hconn hn hst hk
      dsimp only at hib
      linarith [hib.2.2]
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
      rw [hfib.1, Finset.sum_pair hfib.2.symm]
      unfold stubCharge
      rw [hk, hkind_opp]
      have hcb := blockDelta_cycleEar_lt G hconn hn hst hk
      dsimp only at hcb
      linarith [hcb.2]

/-- Global discharging transfer: total chain excess plus total charge sent to hubs is $\le 0$. -/
lemma sum_chainBlocks_add_stubCharge_le (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (∑ C ∈ chainBlocks G, blockDelta G C) +
      ∑ w ∈ hubFinset G, ∑ u ∈ coreDeg2Neighbors G w, stubCharge G (w, u) ≤ 0 := by
  have hsum_stub :
      ∑ w ∈ hubFinset G, ∑ u ∈ coreDeg2Neighbors G w, stubCharge G (w, u) =
        ∑ p ∈ stubFinset G, stubCharge G p := by
    unfold stubFinset
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_image (fun a _ b _ h => congr_arg Prod.snd h)]
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hne (congr_arg Prod.fst heq).symm
  rw [hsum_stub]
  have hfib_sum :
      ∑ p ∈ stubFinset G, stubCharge G p =
        ∑ C ∈ chainBlocks G,
          ∑ p ∈ (stubFinset G).filter (fun p => chainVertices G p.1 p.2 = C), stubCharge G p := by
    exact (Finset.sum_fiberwise_of_maps_to
      (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩) (stubCharge G)).symm
  rw [hfib_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_nonpos fun C hC => chainBlock_discharged_le_zero G hconn hn hC

/-- **Discharging Master Inequality**: whenever $V_{\ge 3}(G)$ is nonempty,
    $$\operatorname{RE}(G) - \frac{n}{\sqrt{2}} \le \sum_{w \in V_{\ge 3}(G)} \Delta^*(w).$$ -/
theorem randicEnergy_sub_le_sum_discharged (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hhub : (hubFinset G).Nonempty) :
    randicEnergy G - (Fintype.card V : ℝ) / Real.sqrt 2 ≤
      ∑ w ∈ hubFinset G,
        (blockDelta G (hubBlock G w) - ∑ u ∈ coreDeg2Neighbors G w, stubCharge G (w, u)) := by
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
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, h⟩ := hx2
    exact Sum.inl_ne_inr h.symm
  have hsplit : ∑ j ∈ idx, blockDelta G (blk j) =
      (∑ w ∈ hubFinset G, blockDelta G (hubBlock G w)) +
      (∑ C ∈ chainBlocks G, blockDelta G C) := by
    dsimp only [idx]
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    rfl
  rw [hsplit] at hhp
  have hch := sum_chainBlocks_add_stubCharge_le G hconn hn
  rw [Finset.sum_sub_distrib]
  linarith

end Discharging

/-! ## 4. Theorem 3.3(b): Multi-Hub Quantitative Bound ($|V_{\ge 3}(G)| \ge 2$) -/

section MultiHub

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a connected multi-hub graph ($|V_{\ge 3}| \ge 2$), every hub has at least one core edge. -/
lemma coreNeighbors_nonempty_of_multihub (hconn : G.Connected) (h2hub : 2 ≤ hubCount G)
    {w : V} (hw : w ∈ hubFinset G) :
    1 ≤ (coreNeighbors G w).card := by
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
  have hcard_er : 1 ≤ ((hubFinset G).erase w).card := by
    rw [Finset.card_erase_of_mem hw]; unfold hubCount at h2hub; omega
  obtain ⟨w', hw'_er⟩ := Finset.card_pos.mp (by omega : 0 < ((hubFinset G).erase w).card)
  rw [Finset.mem_erase] at hw'_er
  have hw'_in : w' ∈ hubBlock G w := by rw [huniv]; exact Finset.mem_univ w'
  exact hw'_er.1 (hubBlock_unique_hub G hw'_er.2 hw (by simp [hubBlock]) hw'_in)

/-- Every hub in a connected multi-hub graph has post-discharging charge $\Delta^*(w) \le -0.014132$. -/
lemma hub_discharged_le_multihub (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (h2hub : 2 ≤ hubCount G) {w : V} (hw : w ∈ hubFinset G) :
    blockDelta G (hubBlock G w) - ∑ u ∈ coreDeg2Neighbors G w, stubCharge G (w, u) ≤ -0.014132 := by
  have hdw3 : 3 ≤ G.degree w := (mem_hubFinset_iff G w).mp hw
  have hk1 : 1 ≤ (coreNeighbors G w).card := coreNeighbors_nonempty_of_multihub G hconn h2hub hw
  have hdeg_split := degree_eq_p_add_s_add_k G w
  have hcore_split := coreNeighbors_card_split G hconn hn w
  have hsum_d3 := sum_stubCharge_ge_d3 G w
  by_cases hs1 : 1 ≤ (directLeaves G w).card
  · -- Case (1): s_w ≥ 1
    have hb := hubBlock_bound_s_ge_one G hconn hn hw hk1 hs1
    by_cases hr0 : (coreDeg2Neighbors G w).card = 0
    · have hsum0 : ∑ u ∈ coreDeg2Neighbors G w, stubCharge G (w, u) = 0 := by
        rw [Finset.card_eq_zero.mp hr0, Finset.sum_empty]
      linarith [hb.1 hr0]
    · have hr1 : (1 : ℝ) ≤ (coreDeg2Neighbors G w).card := by exact_mod_cast (by omega : 1 ≤ (coreDeg2Neighbors G w).card)
      linarith [hb.2]
  · have hs0 : (directLeaves G w).card = 0 := by omega
    by_cases hp0 : (pendantP2Mids G w).card = 0
    · -- Case (2): s_w = 0, p_w = 0
      have hb := hubBlock_bound_s0_p0 G hconn hn hw hs0 hp0
      by_cases hr0 : (coreDeg2Neighbors G w).card = 0
      · have hsum0 : ∑ u ∈ coreDeg2Neighbors G w, stubCharge G (w, u) = 0 := by
          rw [Finset.card_eq_zero.mp hr0, Finset.sum_empty]
        linarith [hb.2 hr0]
      · have hr1 : (1 : ℝ) ≤ (coreDeg2Neighbors G w).card := by exact_mod_cast (by omega : 1 ≤ (coreDeg2Neighbors G w).card)
        linarith [hb.1]
    · have hp1 : 1 ≤ (pendantP2Mids G w).card := by omega
      have hb := hubBlock_bounds_s0_p_ge_one G hconn hn hw hs0 hp1 hk1
      dsimp only at hb
      by_cases hr0 : (coreDeg2Neighbors G w).card = 0
      · -- Case (3): s_w = 0, p_w ≥ 1, r_w = 0
        have hsum0 : ∑ u ∈ coreDeg2Neighbors G w, stubCharge G (w, u) = 0 := by
          rw [Finset.card_eq_zero.mp hr0, Finset.sum_empty]
        linarith [hb.1 hr0]
      · have hr1_nat : 1 ≤ (coreDeg2Neighbors G w).card := by omega
        by_cases hd4 : 4 ≤ G.degree w
        · -- Case (4): d_w ≥ 4, each degree-2 core stub delivers ≥ 0.061609
          have hsum_d4 := sum_stubCharge_ge_d4 G hd4
          by_cases hr2 : 2 ≤ (coreDeg2Neighbors G w).card
          · have hr2_r : (2 : ℝ) ≤ (coreDeg2Neighbors G w).card := by exact_mod_cast hr2
            linarith [hb.2.1]
          · have hr_eq1 : (coreDeg2Neighbors G w).card = 1 := by omega
            have hr1_r : ((coreDeg2Neighbors G w).card : ℝ) = 1 := by exact_mod_cast hr_eq1
            by_cases hk_eq1 : (coreNeighbors G w).card = 1
            · linarith [hb.2.2.1 hd4 hr_eq1 hk_eq1]
            · linarith [hb.2.2.2.1 hd4 hr_eq1 (by omega)]
        · -- Case (5): d_w = 3
          have hd3 : G.degree w = 3 := by omega
          by_cases hp_eq1 : (pendantP2Mids G w).card = 1
          · have hk_eq2 : (coreNeighbors G w).card = 2 := by omega
            by_cases hr_eq1 : (coreDeg2Neighbors G w).card = 1
            · have hr1_r : ((coreDeg2Neighbors G w).card : ℝ) = 1 := by exact_mod_cast hr_eq1
              linarith [hb.2.2.2.2.1 hd3 hp_eq1 hk_eq2 hr_eq1]
            · have hr_eq2 : (coreDeg2Neighbors G w).card = 2 := by omega
              have hr2_r : ((coreDeg2Neighbors G w).card : ℝ) = 2 := by exact_mod_cast hr_eq2
              linarith [hb.2.2.2.2.2.1 hd3 hp_eq1 hk_eq2 hr_eq2]
          · have hp_eq2 : (pendantP2Mids G w).card = 2 := by omega
            have hk_eq1 : (coreNeighbors G w).card = 1 := by omega
            have hr_eq1 : (coreDeg2Neighbors G w).card = 1 := by omega
            obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hr_eq1
            have hu : u ∈ coreDeg2Neighbors G w := by rw [hu_eq]; simp
            have hint := single_core_deg2_is_internalPath G hconn hn h2hub hw hk_eq1 hu
            have hsum_eq : ∑ x ∈ coreDeg2Neighbors G w, stubCharge G (w, x) = 0.061609 := by
              rw [hu_eq, Finset.sum_singleton, stubCharge_eq_of_internalPath G hint]
            linarith [hb.2.2.2.2.2.2 hd3 hp_eq2 hk_eq1 hr_eq1]

/-- **Theorem 3.3(b) (`randicEnergy_multihub_le`)**:
    For every connected simple graph $G$ with $|V_{\ge 3}(G)| \ge 2$,
    $$\operatorname{RE}(G) \le \frac{n}{\sqrt{2}} - 0.014132\,|V_{\ge 3}(G)|.$$ -/
theorem randicEnergy_multihub_le (hconn : G.Connected) (h2hub : 2 ≤ hubCount G) :
    randicEnergy G ≤ (Fintype.card V : ℝ) / Real.sqrt 2 - 0.014132 * (hubCount G : ℝ) := by
  have hn : 2 ≤ Fintype.card V := by
    have hle : hubCount G ≤ Fintype.card V := by
      unfold hubCount; rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    omega
  have hhub : (hubFinset G).Nonempty := Finset.card_pos.mp (by unfold hubCount at h2hub; omega)
  have hdis := randicEnergy_sub_le_sum_discharged G hconn hn hhub
  have hsum : ∑ w ∈ hubFinset G,
        (blockDelta G (hubBlock G w) - ∑ u ∈ coreDeg2Neighbors G w, stubCharge G (w, u)) ≤
      -0.014132 * (hubCount G : ℝ) := by
    calc ∑ w ∈ hubFinset G,
            (blockDelta G (hubBlock G w) - ∑ u ∈ coreDeg2Neighbors G w, stubCharge G (w, u))
        ≤ ∑ _w ∈ hubFinset G, (-0.014132 : ℝ) :=
          Finset.sum_le_sum fun w hw => hub_discharged_le_multihub G hconn hn h2hub hw
      _ = -0.014132 * (hubCount G : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  linarith

end MultiHub

/-! ## 5. Theorem 3.3(a): Single-Hub Case and Universal Sharp Bound -/

section SingleHubAndUniversal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact numerical bound for the unique single-hub discharging exception $DS_{1,2}$ ($n = 8$):
    $\operatorname{RE}(DS_{1,2}) < 8/\sqrt{2}$. -/
lemma randicEnergy_doubleSun_one_two_lt :
    randicEnergy (doubleSunGraph 1 2) < (8 : ℝ) / Real.sqrt 2 := by
  rw [randicEnergy_doubleSunGraph (by norm_num : 1 ≤ 1) (by norm_num : 1 ≤ 2)]
  have hrad_le : dsRad 1 2 ≤ 7 / 6 := by
    unfold dsRad; dsimp only
    have hsq : 0 ≤ (Real.sqrt (1 / ((1 : ℝ) + 1)) - Real.sqrt (1 / ((2 : ℝ) + 1))) ^ 2 := sq_nonneg _
    norm_num at hsq ⊢
    linarith
  have hsq_rad : Real.sqrt (dsRad 1 2) < 1.081 := by
    exact (Real.sqrt_le_sqrt hrad_le).trans_lt (sqrt_lt_of_sq_lt (by norm_num) (by norm_num))
  have h8 : (8 : ℝ) / Real.sqrt 2 = 8 * (1 / Real.sqrt 2) := by ring
  push_cast
  linarith [sqrt2_lt, inv_sqrt2_gt]

/-- Isomorphism of the unique single-hub exception ($d_w = 3, p_w = 2, s_w = 0, k_w = 1$,
    pendant path of length $L = 3$) with $DS_{1,2}$. -/
lemma single_hub_exception_iso_doubleSun_one_two (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {w u : V} (hhub_eq : hubFinset G = {w}) (hw : w ∈ hubFinset G)
    (hd3 : G.degree w = 3) (hp2 : (pendantP2Mids G w).card = 2)
    (hs0 : (directLeaves G w).card = 0) (hk1 : (coreNeighbors G w).card = 1)
    (hu_core : coreDeg2Neighbors G w = {u})
    (hst : (w, u) ∈ stubFinset G) (hkind : stubKind G w u = ChainKind.pendantPath)
    (hL3 : chainLen G w u = 3) :
    Nonempty (G ≃g doubleSunGraph 1 2) := by
  have hinv := chain_invariants G hconn hn hst
  have hkc := hinv.2.2.2.2.2.2
  rw [hkind] at hkc
  rcases hkc with ⟨_, hLm, hdL1⟩
  have hst_spec := stub_adj_and_deg G hst
  have hstop_spec := chainStop_spec G hst
  set f := deg2Seq G w u
  have hf_ne : ∀ i j, 1 ≤ i → i ≤ 3 → 1 ≤ j → j ≤ 3 → i ≠ j → f i ≠ f j := by
    intro i j hi1 hi3 hj1 hj3 hne heq
    have := hinv.2.2.1 (i - 1) (j - 1) (by omega) (by omega)
      (by rwa [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hj1])
    omega
  have hf_ne_w : ∀ i, 1 ≤ i → i ≤ 3 → f i ≠ w := fun i hi1 hi3 => by
    have := hinv.2.2.2.1 (i - 1) (by omega)
    rwa [Nat.sub_add_cancel hi1] at this
  have hch_eq : chainVertices G w u = {f 1, f 2, f 3} := by
    ext v; simp only [chainVertices, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, chainVertex, f, hL3]
    constructor
    · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
  -- Enumerate the two pendant $P_2$-paths attached to `w`: `(m₀, l₀)` and `(m₁, l₁)`
  obtain ⟨m₀, m₁, hm01, hm_eq⟩ := Finset.card_eq_two.mp hp2
  have hm₀ : m₀ ∈ pendantP2Mids G w := by rw [hm_eq]; simp
  have hm₁ : m₁ ∈ pendantP2Mids G w := by rw [hm_eq]; simp
  let l₀ := nextDeg2 G w m₀
  let l₁ := nextDeg2 G w m₁
  have hsp₀ := pendantP2_leaf_spec G hw hm₀
  have hsp₁ := pendantP2_leaf_spec G hw hm₁
  have hm₀_sp := (mem_pendantP2Mids_iff G w m₀).mp hm₀
  have hm₁_sp := (mem_pendantP2Mids_iff G w m₁).mp hm₁
  have hnb_m₀ : G.neighborFinset m₀ = {w, l₀} :=
    neighborFinset_eq_pair_of_degree_eq_two G hm₀_sp.2.1 hm₀_sp.1.symm hsp₀.1 hsp₀.2.1.symm
  have hnb_m₁ : G.neighborFinset m₁ = {w, l₁} :=
    neighborFinset_eq_pair_of_degree_eq_two G hm₁_sp.2.1 hm₁_sp.1.symm hsp₁.1 hsp₁.2.1.symm
  have hnb_l₀ : G.neighborFinset l₀ = {m₀} := by
    have huniq := existsUnique_adj_of_degree_eq_one G hsp₀.2.2
    ext x; rw [mem_nb, Finset.mem_singleton]
    exact ⟨fun h => huniq.unique h hsp₀.1.symm, fun h => h ▸ hsp₀.1.symm⟩
  have hnb_l₁ : G.neighborFinset l₁ = {m₁} := by
    have huniq := existsUnique_adj_of_degree_eq_one G hsp₁.2.2
    ext x; rw [mem_nb, Finset.mem_singleton]
    exact ⟨fun h => huniq.unique h hsp₁.1.symm, fun h => h ▸ hsp₁.1.symm⟩
  have hnb_f1 : G.neighborFinset (f 1) = {w, f 2} :=
    chain_neighborFinset_eq G hst (le_refl 1) (by omega)
  have hnb_f2 : G.neighborFinset (f 2) = {f 1, f 3} :=
    chain_neighborFinset_eq G hst (by omega : 1 ≤ 2) (by omega)
  have hnb_f3 : G.neighborFinset (f 3) = {f 2} := by
    have hadj32 : G.Adj (f 3) (f 2) := (hinv.2.2.2.2.2.1 1 (by omega)).symm
    have huniq := existsUnique_adj_of_degree_eq_one G (by rwa [hL3] at hdL1)
    ext x; rw [mem_nb, Finset.mem_singleton]
    exact ⟨fun h => huniq.unique h hadj32, fun h => h ▸ hadj32⟩
  have hnb_w : G.neighborFinset w = {f 1, m₀, m₁} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      by_cases hxm : x ∈ pendantP2Mids G w
      · rw [hm_eq, Finset.mem_insert, Finset.mem_singleton] at hxm
        exact Or.inr hxm
      · have hdl_empty : directLeaves G w = ∅ := Finset.card_eq_zero.mp hs0
        have hx_core : x ∈ coreNeighbors G w := by
          rw [coreNeighbors, Finset.mem_sdiff, hdl_empty, Finset.empty_union]; exact ⟨hx, hxm⟩
        have hcore_eq : coreNeighbors G w = {f 1} := by
          have hu_in : f 1 ∈ coreNeighbors G w := by
            have : u ∈ coreDeg2Neighbors G w := by rw [hu_core]; simp
            exact (Finset.mem_filter.mp this).1
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hk1
          have : f 1 = y := by rw [hy, Finset.mem_singleton] at hu_in; exact hu_in
          rwa [← this] at hy
        rw [hcore_eq, Finset.mem_singleton] at hx_core
        exact Or.inl hx_core
    · have hf1_ne_m0 : f 1 ≠ m₀ := fun h => by
        have hdisj := chainVertices_disjoint_hubBlock G hconn hn hst hw
        have h1 : f 1 ∈ chainVertices G w u := by rw [hch_eq]; simp
        have h2 : f 1 ∈ hubBlock G w := by
          rw [h]; unfold hubBlock
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm₀))
        exact Finset.disjoint_left.mp hdisj h1 h2
      have hf1_ne_m1 : f 1 ≠ m₁ := fun h => by
        have hdisj := chainVertices_disjoint_hubBlock G hconn hn hst hw
        have h1 : f 1 ∈ chainVertices G w u := by rw [hch_eq]; simp
        have h2 : f 1 ∈ hubBlock G w := by
          rw [h]; unfold hubBlock
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm₁))
        exact Finset.disjoint_left.mp hdisj h1 h2
      rw [Finset.card_insert_of_not_mem (by simp [hf1_ne_m0, hf1_ne_m1]), Finset.card_pair hm01,
        G.card_neighborFinset_eq_degree, hd3]
  -- Show the 8 vertices `{f 1, f 2, f 3, w, m₀, l₀, m₁, l₁}` partition `V`
  have hhb_eq : hubBlock G w = {w, m₀, l₀, m₁, l₁} := by
    unfold hubBlock pendantP2Leaves
    rw [Finset.card_eq_zero.mp hs0, Finset.union_empty, hm_eq,
      Finset.image_insert, Finset.image_singleton]
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ((rfl | rfl | rfl) | (rfl | rfl)) <;> simp [l₀, l₁]
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp [l₀, l₁]
  have hstub_eq : stubFinset G = {(w, u)} := by
    ext p; rw [mem_stubFinset_iff, Finset.mem_singleton, hhub_eq, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, hu_core, Finset.mem_singleton] at h2; exact Prod.ext h1 h2
    · rintro rfl; exact ⟨rfl, by rw [hu_core]; simp⟩
  have hcb_eq : chainBlocks G = {chainVertices G w u} := by
    unfold chainBlocks; rw [hstub_eq, Finset.image_singleton]
  have hv_in : ∀ v : V, v ∈ hubBlock G w ∨ v ∈ chainVertices G w u := by
    intro v
    obtain ⟨j, ⟨hj, hvj⟩, _⟩ := canonical_block_partition G hconn hn ⟨w, hw⟩ v
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, hhub_eq, hcb_eq,
      Finset.mem_singleton] at hj
    rcases hj with ⟨w', rfl, rfl⟩ | ⟨C, rfl, rfl⟩
    · exact Or.inl hvj
    · exact Or.inr hvj
  -- Bijection `φ : Fin 8 → V` with `0↦f 1, 1↦f 2, 2↦f 3, 3↦w, 4↦m₀, 5↦l₀, 6↦m₁, 7↦l₁`
  let φ : Fin 8 → V := fun i =>
    match i with
    | 0 => f 1 | 1 => f 2 | 2 => f 3 | 3 => w
    | 4 => m₀  | 5 => l₀  | 6 => m₁  | 7 => l₁
  have hcard8 : Fintype.card V = 8 := by
    have huniv : (Finset.univ : Finset V) = hubBlock G w ∪ chainVertices G w u := by
      ext v; simp [hv_in v]
    have hdisj := (chainVertices_disjoint_hubBlock G hconn hn hst hw).symm
    rw [← Finset.card_univ, huniv, Finset.card_union_of_disjoint hdisj,
      card_hubBlock G hw, card_chainVertices G hconn hn hst, hp2, hs0, hL3]
  have hφ_surj : Function.Surjective φ := by
    intro v
    rcases hv_in v with hhb | hch
    · rw [hhb_eq] at hhb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hhb
      rcases hhb with rfl | rfl | rfl | rfl | rfl
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
    · rw [hch_eq] at hch
      simp only [Finset.mem_insert, Finset.mem_singleton] at hch
      rcases hch with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, by rw [Fintype.card_fin, hcard8]⟩
  have hφ_inj : Function.Injective φ := hφ_bij.1
  let e : Fin 8 ≃ V := Equiv.ofBijective φ hφ_bij
  have hG_adj : ∀ i j : Fin 8, G.Adj (φ i) (φ j) ↔ (doubleSunGraph 1 2).Adj i j := by
    intro i j
    rw [← mem_nb]
    fin_cases i
    · change φ j ∈ G.neighborFinset (f 1) ↔ _; rw [hnb_f1]
      change φ j ∈ ({φ 3, φ 1} : Finset V) ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton, hφ_inj.eq_iff]; revert j; decide
    · change φ j ∈ G.neighborFinset (f 2) ↔ _; rw [hnb_f2]
      change φ j ∈ ({φ 0, φ 2} : Finset V) ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton, hφ_inj.eq_iff]; revert j; decide
    · change φ j ∈ G.neighborFinset (f 3) ↔ _; rw [hnb_f3]
      change φ j ∈ ({φ 1} : Finset V) ↔ _
      simp only [Finset.mem_singleton, hφ_inj.eq_iff]; revert j; decide
    · change φ j ∈ G.neighborFinset w ↔ _; rw [hnb_w]
      change φ j ∈ ({φ 0, φ 4, φ 6} : Finset V) ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton, hφ_inj.eq_iff]; revert j; decide
    · change φ j ∈ G.neighborFinset m₀ ↔ _; rw [hnb_m₀]
      change φ j ∈ ({φ 3, φ 5} : Finset V) ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton, hφ_inj.eq_iff]; revert j; decide
    · change φ j ∈ G.neighborFinset l₀ ↔ _; rw [hnb_l₀]
      change φ j ∈ ({φ 4} : Finset V) ↔ _
      simp only [Finset.mem_singleton, hφ_inj.eq_iff]; revert j; decide
    · change φ j ∈ G.neighborFinset m₁ ↔ _; rw [hnb_m₁]
      change φ j ∈ ({φ 3, φ 7} : Finset V) ↔ _
      simp only [Finset.mem_insert, Finset.mem_singleton, hφ_inj.eq_iff]; revert j; decide
    · change φ j ∈ G.neighborFinset l₁ ↔ _; rw [hnb_l₁]
      change φ j ∈ ({φ 6} : Finset V) ↔ _
      simp only [Finset.mem_singleton, hφ_inj.eq_iff]; revert j; decide
  exact ⟨SimpleGraph.Iso.symm { toEquiv := e, map_rel_iff' := fun {i j} => hG_adj i j }⟩

/-- **Case 1 of Theorem 3.3(a)**: every connected single-hub graph ($|V_{\ge 3}| = 1$) of order
    $n \ge 5$ satisfies $\operatorname{RE}(G) < n/\sqrt{2}$. -/
theorem randicEnergy_singleHub_lt (hconn : G.Connected) (hn5 : 5 ≤ Fintype.card V)
    (h1hub : hubCount G = 1) :
    randicEnergy G < (Fintype.card V : ℝ) / Real.sqrt 2 := by
  obtain ⟨w, hhub_eq⟩ := Finset.card_eq_one.mp h1hub
  have hw : w ∈ hubFinset G := by rw [hhub_eq]; simp
  have hdw3 : 3 ≤ G.degree w := (mem_hubFinset_iff G w).mp hw
  have hdeg_split := degree_eq_p_add_s_add_k G w
  have hcore_split := coreNeighbors_card_split G hconn (by omega) w
  by_cases hk0 : (coreNeighbors G w).card = 0
  · -- Generalized star ($k_w = 0$): `hubBlock G w = Finset.univ` and `c_w = 0`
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
    have hcard_n : Fintype.card V = 1 + 2 * (pendantP2Mids G w).card + (directLeaves G w).card := by
      rw [← Finset.card_univ, ← huniv, card_hubBlock G hw]
    have hc0 : hubCoreParam G w = 0 := by unfold hubCoreParam; rw [hcore_empty]; simp
    have hex := blockDelta_hubBlock_eq G hw
    dsimp only at hex
    rw [huniv, blockDelta_univ, hc0] at hex
    set p := (pendantP2Mids G w).card
    set s := (directLeaves G w).card
    set d : ℝ := (G.degree w : ℝ)
    have hd_pos : 0 < d := by dsimp [d]; exact_mod_cast (by omega : 0 < G.degree w)
    have hps_d : (p : ℝ) + (s : ℝ) = d := by dsimp [d]; exact_mod_cast (by omega : p + s = G.degree w)
    by_cases hp1 : 1 ≤ p
    · rw [if_pos hp1] at hex
      by_cases hs0 : s = 0
      · rw [hs0] at hex
        have hpd : (p : ℝ) / d = 1 := by
          have : (p : ℝ) = d := by rw [hs0] at hps_d; simpa using hps_d
          rw [this, div_self hd_pos.ne']
        rw [hpd] at hex
        norm_num at hex
        have h3 : (3 : ℝ) / Real.sqrt 2 = 3 * (1 / Real.sqrt 2) := by ring
        linarith [inv_sqrt2_gt]
      · have hs1 : 1 ≤ s := by omega
        have hsum1 : (p : ℝ) / d + (s : ℝ) / d = 1 := by
          rw [← add_div, hps_d, div_self hd_pos.ne']
        have hrad_eq : (1 + (p : ℝ) / d) / 2 + (s : ℝ) / d = 1 + (s : ℝ) / d / 2 := by linarith
        simp only [add_zero] at hex
        rw [hrad_eq] at hex
        by_cases hs2 : 2 ≤ s
        · have hβ_le1 : (s : ℝ) / d ≤ 1 := by
            rw [div_le_one hd_pos]; dsimp only [d]; exact_mod_cast (by omega : s ≤ G.degree w)
          have harg : 1 + (s : ℝ) / d / 2 + Real.sqrt (2 * ((s : ℝ) / d)) ≤ 3 / 2 + Real.sqrt 2 := by
            have := Real.sqrt_le_sqrt (by linarith : 2 * ((s : ℝ) / d) ≤ 2)
            linarith
          have hrt : Real.sqrt (3 / 2 + Real.sqrt 2) < 1.70711 := by
            apply sqrt_lt_of_sq_lt (by norm_num); linarith [sqrt2_lt]
          have hle := Real.sqrt_le_sqrt harg
          have hdiv : 5 * (1 / Real.sqrt 2) ≤ (3 + (s : ℝ)) / Real.sqrt 2 := by
            rw [mul_one_div]
            have hs2_r : (2 : ℝ) ≤ s := by exact_mod_cast hs2
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith [inv_sqrt2_gt]
        · have hs_eq1 : s = 1 := by omega
          have hβ_le : (s : ℝ) / d ≤ 1 / 3 := by
            rw [hs_eq1]; push_cast
            exact one_div_le_one_div_of_le (by norm_num) (by dsimp [d]; exact_mod_cast hdw3)
          have hsq23 : Real.sqrt (2 * ((s : ℝ) / d)) < 0.8165 := by
            refine (Real.sqrt_le_sqrt (by linarith : 2 * ((s : ℝ) / d) ≤ 2 / 3)).trans_lt ?_
            exact sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
          have hrt : Real.sqrt (1 + (s : ℝ) / d / 2 + Real.sqrt (2 * ((s : ℝ) / d))) < 1.4083 := by
            apply sqrt_lt_of_sq_lt (by norm_num); linarith
          rw [hs_eq1] at hex hrt; push_cast at hex hrt
          have h4 : (3 + (1 : ℝ)) / Real.sqrt 2 = 4 * (1 / Real.sqrt 2) := by ring
          linarith [inv_sqrt2_gt]
    · rw [if_neg hp1] at hex
      have hp0 : p = 0 := by omega
      have hs_eq_d : (s : ℝ) / d = 1 := by
        have : (s : ℝ) = d := by rw [hp0] at hps_d; simpa using hps_d
        rw [this, div_self hd_pos.ne']
      rw [hs_eq_d] at hex
      norm_num at hex
      have hs4 : (4 : ℝ) ≤ s := by exact_mod_cast (by omega : 4 ≤ s)
      have hdiv : 5 * (1 / Real.sqrt 2) ≤ (1 + (s : ℝ)) / Real.sqrt 2 := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [inv_sqrt2_gt]
  · -- $k_w \ge 1$: all core neighbors of `w` have degree 2 (`r_w = k_w ≥ 1`)
    have hk1 : 1 ≤ (coreNeighbors G w).card := by omega
    have hch_empty : coreHubNeighbors G w = ∅ := by
      ext x; simp only [coreHubNeighbors, coreNeighbors, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_union, mem_nb, Finset.not_mem_empty, iff_false, not_and, not_le]
      rintro ⟨hadj, _⟩
      have hne : x ≠ w := fun h => G.loopless w (h ▸ hadj)
      apply Classical.byContradiction; intro hge; push_neg at hge
      have hx_hub : x ∈ hubFinset G := (mem_hubFinset_iff G x).mpr hge
      rw [hhub_eq, Finset.mem_singleton] at hx_hub
      exact hne hx_hub
    have hr_eq_k : (coreDeg2Neighbors G w).card = (coreNeighbors G w).card := by
      rw [hch_empty, Finset.card_empty, add_zero] at hcore_split
      exact hcore_split.symm
    have hdis := randicEnergy_sub_le_sum_discharged G hconn (by omega) ⟨w, hw⟩
    rw [hhub_eq, Finset.sum_singleton] at hdis
    have hsum_d3 := sum_stubCharge_ge_d3 G w
    by_cases hs1 : 1 ≤ (directLeaves G w).card
    · have hb := hubBlock_bound_s_ge_one G hconn (by omega) hw hk1 hs1
      have hr1_r : (1 : ℝ) ≤ (coreDeg2Neighbors G w).card := by exact_mod_cast (by omega : 1 ≤ (coreDeg2Neighbors G w).card)
      linarith [hb.2]
    · have hs0 : (directLeaves G w).card = 0 := by omega
      by_cases hp0 : (pendantP2Mids G w).card = 0
      · have hb := hubBlock_bound_s0_p0 G hconn (by omega) hw hs0 hp0
        have hr1_r : (1 : ℝ) ≤ (coreDeg2Neighbors G w).card := by exact_mod_cast (by omega : 1 ≤ (coreDeg2Neighbors G w).card)
        linarith [hb.1]
      · have hp1 : 1 ≤ (pendantP2Mids G w).card := by omega
        have hb := hubBlock_bounds_s0_p_ge_one G hconn (by omega) hw hs0 hp1 hk1
        dsimp only at hb
        by_cases hd4 : 4 ≤ G.degree w
        · have hsum_d4 := sum_stubCharge_ge_d4 G hd4
          by_cases hr2 : 2 ≤ (coreDeg2Neighbors G w).card
          · have hr2_r : (2 : ℝ) ≤ (coreDeg2Neighbors G w).card := by exact_mod_cast hr2
            linarith [hb.2.1]
          · have hr_eq1 : (coreDeg2Neighbors G w).card = 1 := by omega
            have hr1_r : ((coreDeg2Neighbors G w).card : ℝ) = 1 := by exact_mod_cast hr_eq1
            have hk_eq1 : (coreNeighbors G w).card = 1 := by omega
            linarith [hb.2.2.1 hd4 hr_eq1 hk_eq1]
        · have hd3 : G.degree w = 3 := by omega
          by_cases hp_eq1 : (pendantP2Mids G w).card = 1
          · have hk_eq2 : (coreNeighbors G w).card = 2 := by omega
            have hr_eq2 : (coreDeg2Neighbors G w).card = 2 := by omega
            have hr2_r : ((coreDeg2Neighbors G w).card : ℝ) = 2 := by exact_mod_cast hr_eq2
            linarith [hb.2.2.2.2.2.1 hd3 hp_eq1 hk_eq2 hr_eq2]
          · -- Unique remaining case: `d_w = 3, (p, s, k, r) = (2, 0, 1, 1)`
            have hp_eq2 : (pendantP2Mids G w).card = 2 := by omega
            have hk_eq1 : (coreNeighbors G w).card = 1 := by omega
            have hr_eq1 : (coreDeg2Neighbors G w).card = 1 := by omega
            obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hr_eq1
            have hu : u ∈ coreDeg2Neighbors G w := by rw [hu_eq]; simp
            have hst : (w, u) ∈ stubFinset G := (mem_stubFinset_iff G (w, u)).mpr ⟨hw, hu⟩
            -- Must be a pendant path (cannot be internalPath since only 1 hub; cannot be cycleEar since r = 1)
            have hkind_pend : stubKind G w u = ChainKind.pendantPath := by
              have hinv := chain_invariants G hconn (by omega) hst
              have hkc := hinv.2.2.2.2.2.2
              cases hk : stubKind G w u with
              | pendantPath => rfl
              | internalPath =>
                  exfalso; rw [hk] at hkc
                  have hw'_hub := hkc.2.2.1
                  rw [hhub_eq, Finset.mem_singleton] at hw'_hub
                  exact hkc.2.2.2.1 hw'_hub
              | cycleEar =>
                  exfalso
                  have hopp := opposite_stub_mem G hconn (by omega) hst (by rw [hk]; decide)
                  rw [hk] at hkc
                  have hw'_eq : deg2Seq G w u (chainStop G w u) = w := hkc.2.2.1
                  have hu'_mem : deg2Seq G w u (chainStop G w u - 1) ∈ coreDeg2Neighbors G w := by
                    have h := ((mem_stubFinset_iff G _).mp hopp.1).2
                    dsimp only at h; rwa [hw'_eq] at h
                  rw [hu_eq, Finset.mem_singleton] at hu'_mem
                  exact hopp.2.1 (Prod.ext hw'_eq hu'_mem)
            by_cases hL4 : 4 ≤ chainLen G w u
            · -- L ≥ 4: direct block partition `{B_w, P_L^pend}` gives `0.047477 - 0.049904 < 0`!
              have hstub_eq : stubFinset G = {(w, u)} := by
                ext p; rw [mem_stubFinset_iff, Finset.mem_singleton, hhub_eq, Finset.mem_singleton]
                constructor
                · rintro ⟨h1, h2⟩; rw [h1, hu_eq, Finset.mem_singleton] at h2; exact Prod.ext h1 h2
                · rintro rfl; exact ⟨rfl, hu⟩
              have hcb_eq : chainBlocks G = {chainVertices G w u} := by
                unfold chainBlocks; rw [hstub_eq, Finset.image_singleton]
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
              have hsum_two : ∑ j ∈ idx, blockDelta G (blk j) =
                  blockDelta G (hubBlock G w) + blockDelta G (chainVertices G w u) := by
                dsimp only [idx]
                rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map,
                  hhub_eq, hcb_eq, Finset.sum_singleton, Finset.sum_singleton]
                rfl
              rw [hsum_two] at hhp
              have hpb := blockDelta_pendantPath_bounds G hconn (by omega) hst hkind_pend
              dsimp only at hpb
              linarith [hb.2.2.2.2.2.2 hd3 hp_eq2 hk_eq1 hr_eq1, hpb.2.1 hd3 hL4]
            · -- L = 3: `G ≃g doubleSunGraph 1 2` (`n = 8`)
              have hinv := chain_invariants G hconn (by omega) hst
              have hkc := hinv.2.2.2.2.2.2; rw [hkind_pend] at hkc
              have hL3 : chainLen G w u = 3 := by omega
              obtain ⟨e⟩ := single_hub_exception_iso_doubleSun_one_two G hconn (by omega)
                hhub_eq hw hd3 hp_eq2 hs0 hk_eq1 hu_eq hst hkind_pend hL3
              have hcard8 : Fintype.card V = 8 := by
                simpa using Fintype.card_congr e.toEquiv
              rw [randicEnergy_iso e, hcard8]
              exact_mod_cast randicEnergy_doubleSun_one_two_lt

/-- **Theorem 3.3(a) (`randicEnergy_lt_div_sqrt2`)**:
    For every connected simple graph $G$ of order $n = 3$ or $n \ge 5$,
    $$\operatorname{RE}(G) < \frac{n}{\sqrt{2}}.$$ -/
theorem randicEnergy_lt_div_sqrt2 (hconn : G.Connected)
    (hn : Fintype.card V = 3 ∨ 5 ≤ Fintype.card V) :
    randicEnergy G < (Fintype.card V : ℝ) / Real.sqrt 2 := by
  rcases hn with hn3 | hn5
  · exact connected_card_three_lt G hconn hn3
  · by_cases h0 : hubCount G = 0
    · have hnohub : hubFinset G = ∅ := Finset.card_eq_zero.mp h0
      rcases connected_no_hubs_iso_path_or_cycle G hconn (by omega) hnohub with h | h
      · obtain ⟨e⟩ := h
        rw [randicEnergy_iso e]
        exact randicEnergy_pathGraph_lt_div_sqrt2 (Or.inr hn5)
      · obtain ⟨e⟩ := h
        rw [randicEnergy_iso e]
        exact randicEnergy_cycleGraph_lt_div_sqrt2 (Or.inr hn5)
    · by_cases h1 : hubCount G = 1
      · exact randicEnergy_singleHub_lt G hconn hn5 h1
      · have h2 : 2 ≤ hubCount G := by omega
        have hle := randicEnergy_multihub_le G hconn h2
        have h2r : (2 : ℝ) ≤ hubCount G := by exact_mod_cast h2
        linarith

/-- **Theorem 3.3(a) (Full Classification for $n \ge 2$)**:
    Among all connected simple graphs of order $n \ge 2$, $\operatorname{RE}(G) < n/\sqrt{2}$ holds
    if and only if $G$ is isomorphic to neither $K_2 = P_2$ nor $P_4$. -/
theorem randicEnergy_lt_div_sqrt2_iff_not_K2_P4 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    randicEnergy G < (Fintype.card V : ℝ) / Real.sqrt 2 ↔
      IsEmpty (G ≃g pathGraph 2) ∧ IsEmpty (G ≃g pathGraph 4) := by
  constructor
  · intro hlt
    refine ⟨⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩
    · have hcard2 : Fintype.card V = 2 := by simpa using Fintype.card_congr e.toEquiv
      rw [randicEnergy_iso e, randicEnergy_pathGraph_two, hcard2] at hlt
      push_cast at hlt
      have h2 : (2 : ℝ) / Real.sqrt 2 = 2 * (1 / Real.sqrt 2) := by ring
      linarith [inv_sqrt2_lt]
    · have hcard4 : Fintype.card V = 4 := by simpa using Fintype.card_congr e.toEquiv
      rw [randicEnergy_iso e, randicEnergy_pathGraph_four, hcard4] at hlt
      push_cast at hlt
      have h4 : (4 : ℝ) / Real.sqrt 2 = 4 * (1 / Real.sqrt 2) := by ring
      linarith [inv_sqrt2_lt]
  · rintro ⟨hne2, hne4⟩
    by_cases h2 : Fintype.card V = 2
    · exfalso
      obtain ⟨e⟩ := connected_card_two_iso_pathGraph_two G hconn h2
      exact hne2.false e
    · by_cases h3 : Fintype.card V = 3
      · exact connected_card_three_lt G hconn h3
      · by_cases h4 : Fintype.card V = 4
        · rcases connected_card_four_classification G hconn h4 with h | hlt
          · obtain ⟨e⟩ := h
            exact False.elim (hne4.false e)
          · exact hlt
        · exact randicEnergy_lt_div_sqrt2 G hconn (Or.inr (by omega))

end SingleHubAndUniversal

/-! ## 6. Corollary 3.4(a): Multi-Hub Strict GFB Conjecture -/

section Corollary34a

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Corollary 3.4(a) (Odd Order)**:
    Every connected simple graph $G$ of odd order with $|V_{\ge 3}(G)| \ge 9$ satisfies
    Conjecture 1.2 strictly (`GFBConjectureStrict G`). -/
theorem gfbStrict_of_hubCount_odd (hconn : G.Connected)
    (hodd : Fintype.card V % 2 = 1) (h9 : 9 ≤ hubCount G) :
    GFBConjectureStrict G := by
  unfold GFBConjectureStrict
  have hle_card : hubCount G ≤ Fintype.card V := by
    unfold hubCount; rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  have hmh := randicEnergy_multihub_le G hconn (by omega)
  rw [gfbRef_odd hodd (by omega)]
  have h9r : (9 : ℝ) ≤ hubCount G := by exact_mod_cast h9
  have hsplit : 2 + ((Fintype.card V : ℝ) - 3) / Real.sqrt 2 =
      (Fintype.card V : ℝ) / Real.sqrt 2 - (3 * (1 / Real.sqrt 2) - 2) := by ring
  linarith [inv_sqrt2_lt]

/-- **Corollary 3.4(a) (Even Order)**:
    Every connected simple graph $G$ of even order with $|V_{\ge 3}(G)| \ge 18$ satisfies
    Conjecture 1.2 strictly (`GFBConjectureStrict G`). -/
theorem gfbStrict_of_hubCount_even (hconn : G.Connected)
    (heven : Fintype.card V % 2 = 0) (h18 : 18 ≤ hubCount G) :
    GFBConjectureStrict G := by
  unfold GFBConjectureStrict
  have hle_card : hubCount G ≤ Fintype.card V := by
    unfold hubCount; rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  have hmh := randicEnergy_multihub_le G hconn (by omega)
  have hfloor := gfbRef_even_gt heven (by omega)
  have h18r : (18 : ℝ) ≤ hubCount G := by exact_mod_cast h18
  have hsplit : 4 + ((Fintype.card V : ℝ) - 6) / Real.sqrt 2 =
      (Fintype.card V : ℝ) / Real.sqrt 2 - (6 * (1 / Real.sqrt 2) - 4) := by ring
  linarith [inv_sqrt2_lt]

end Corollary34a

end RandicEnergy
