import RandicEnergy.DoubleSuns

/-!
# Graph Isomorphism Invariance, Disjoint-Support Orthonormality, $P_2$-Peeling, and $p$-Suns $S_p$

This module provides reusable infrastructure shared across Theorem 2.3, Lemma 3.1, and Theorem 5.2,
and proves the exact closed-form Randić energy of $S_p$ (`randicEnergy_sunGraph`) and `gfbRef_odd`.
-/

namespace RandicEnergy

open scoped Matrix BigOperators

/-! ## 1. Graph Isomorphism Invariance of Randić Energy -/

/-- Graph isomorphism preserves Randić energy across arbitrary finite vertex types. -/
theorem randicEnergy_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    randicEnergy G = randicEnergy H := by
  rw [randicEnergy_eq_trace_sqrt_sq G, randicEnergy_eq_trace_sqrt_sq H]
  let P : Matrix V W ℝ := fun u w => if e u = w then 1 else 0
  have hPTP : Pᵀ * P = 1 := by
    ext w₁ w₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P]
    by_cases hw : w₁ = w₂
    · subst hw
      simp only [Matrix.one_apply_eq]
      rw [Finset.sum_eq_single (e.symm w₁)]
      · simp [e.apply_symm_apply]
      · intro u _ hu
        have hne : e u ≠ w₁ := fun h => hu (by rw [← h, e.symm_apply_apply])
        rw [if_neg hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Matrix.one_apply_ne hw]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases h1 : e u = w₁
      · have h2 : e u ≠ w₂ := by rw [h1]; exact hw
        rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  have hR_conj : randicMatrix G = P * randicMatrix H * Pᵀ := by
    rw [randicMatrix_iso e]
    ext u v
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, P]
    rw [Finset.sum_eq_single (e v)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (e u)]
      · simp
      · intro w _ hw; rw [if_neg (Ne.symm hw), zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro w _ hw; rw [if_neg (Ne.symm hw), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hR2_conj : (randicMatrix G) ^ 2 = P * ((randicMatrix H) ^ 2) * Pᵀ := by
    calc (randicMatrix G) ^ 2 = (P * randicMatrix H * Pᵀ) * (P * randicMatrix H * Pᵀ) := by
          rw [sq, hR_conj]
      _ = P * (randicMatrix H * (Pᵀ * P) * randicMatrix H) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = P * ((randicMatrix H) ^ 2) * Pᵀ := by rw [hPTP, Matrix.mul_one, sq]
  exact trace_psdSqrt_of_isometry_conj (randicMatrix_sq_posSemidef G)
    (randicMatrix_sq_posSemidef H) P hPTP hR2_conj

/-! ## 2. Orthonormality from Pairwise Disjoint Column Supports -/

lemma orthonormal_of_disjoint_support {V k : Type*} [Fintype V] [Fintype k] [DecidableEq k]
    (Q : Matrix V k ℝ)
    (hdisj : ∀ (v : V) {c₁ c₂ : k}, c₁ ≠ c₂ → Q v c₁ = 0 ∨ Q v c₂ = 0)
    (hnorm : ∀ c : k, ∑ v : V, (Q v c) ^ 2 = 1) :
    Qᵀ * Q = 1 := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  by_cases hc : c₁ = c₂
  · subst hc
    rw [Matrix.one_apply_eq, ← hnorm c₁]
    exact Finset.sum_congr rfl fun v _ => (sq (Q v c₁)).symm
  · rw [Matrix.one_apply_ne hc]
    refine Finset.sum_eq_zero fun v _ => ?_
    rcases hdisj v hc with h1 | h2
    · rw [h1, zero_mul]
    · rw [h2, mul_zero]

/-- Cardinality of `{v : Fin n | offset ≤ v < offset + 2*p ∧ (v - offset) % 2 = r}` for `r < 2`. -/
lemma card_parity_interval {n offset p r : ℕ} (hfit : offset + 2 * p ≤ n) (hr : r < 2) :
    (Finset.univ.filter (fun v : Fin n =>
      offset ≤ v.val ∧ v.val < offset + 2 * p ∧ (v.val - offset) % 2 = r)).card = p := by
  trans (Finset.range p).card
  · refine Finset.card_bij (fun (v : Fin n) _ => (v.val - offset) / 2) ?_ ?_ ?_
    · intro v hv
      dsimp only
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Finset.mem_range]; omega
    · intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      ext; omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨offset + 2 * k + r, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · dsimp only; omega
  · exact Finset.card_range p

lemma sum_sq_indicator_parity {n offset p r : ℕ} (hp : 1 ≤ p) (hfit : offset + 2 * p ≤ n) (hr : r < 2) :
    ∑ v : Fin n,
      (if offset ≤ v.val ∧ v.val < offset + 2 * p ∧ (v.val - offset) % 2 = r
       then 1 / Real.sqrt p else (0 : ℝ)) ^ 2 = 1 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hsq : (1 / Real.sqrt p) ^ 2 = 1 / (p : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hp_pos.le]
  have hfilt : (∑ v : Fin n,
      (if offset ≤ v.val ∧ v.val < offset + 2 * p ∧ (v.val - offset) % 2 = r
       then 1 / Real.sqrt p else (0 : ℝ)) ^ 2) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin n =>
        offset ≤ v.val ∧ v.val < offset + 2 * p ∧ (v.val - offset) % 2 = r), (1 / (p : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : offset ≤ v.val ∧ v.val < offset + 2 * p ∧ (v.val - offset) % 2 = r
    · rw [if_pos hv, if_pos hv, hsq]
    · rw [if_neg hv, if_neg hv]; norm_num
  rw [hfilt, Finset.sum_const, card_parity_interval hfit hr, nsmul_eq_mul, mul_one_div,
    div_self hp_pos.ne']

lemma sum_sq_indicator_singleton {n a : ℕ} (ha : a < n) :
    ∑ v : Fin n, (if v.val = a then (1 : ℝ) else 0) ^ 2 = 1 := by
  have hterm : ∀ v : Fin n, (if v.val = a then (1 : ℝ) else 0) ^ 2 =
      if v = ⟨a, ha⟩ then (1 : ℝ) else 0 := by
    intro v
    by_cases hv : v = ⟨a, ha⟩
    · subst hv; simp
    · have hva : v.val ≠ a := fun h => hv (Fin.ext h)
      simp [hv, hva]
  simp_rw [hterm]
  simp

/-! ## 3. Reusable $P_2$-Branch Antisymmetric Operator `p2BranchAnti` -/

lemma p2AntiProj_mul_eq_zero {n offset p : ℕ} {k : Type*} [Fintype k]
    (hfit : offset + 2 * p ≤ n) (Q : Matrix (Fin n) k ℝ)
    (hconst : ∀ c : k, ∃ a₀ a₁ : ℝ, ∀ v : Fin n,
      offset ≤ v.val ∧ v.val < offset + 2 * p →
        Q v c = if (v.val - offset) % 2 = 0 then a₀ else a₁) :
    p2AntiProj n offset p * Q = 0 := by
  by_cases hp : p = 0
  · subst hp; simp [p2AntiProj]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  ext u c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  obtain ⟨a₀, a₁, hc⟩ := hconst c
  unfold p2AntiProj
  rw [if_neg hp]
  by_cases hu : offset ≤ u.val ∧ u.val < offset + 2 * p
  · let r := (u.val - offset) % 2
    have hr_lt : r < 2 := Nat.mod_lt _ (by norm_num)
    let ar : ℝ := if r = 0 then a₀ else a₁
    let emb : Fin p ↪ Fin n :=
      ⟨fun m => ⟨offset + 2 * m.val + r, by omega⟩, fun x y hxy => by
        simp only [Fin.ext_iff] at hxy; ext; omega⟩
    have hsub : (∑ v : Fin n,
        (if offset ≤ u.val ∧ u.val < offset + 2 * p ∧ offset ≤ v.val ∧ v.val < offset + 2 * p ∧
            (u.val - offset) % 2 = (v.val - offset) % 2
          then (if u = v then (1 : ℝ) else 0) - 1 / (p : ℝ) else 0) * Q v c) =
        ∑ m : Fin p, ((if u = emb m then (1 : ℝ) else 0) - 1 / (p : ℝ)) * ar := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), Finset.sum_map]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hm_in : offset ≤ (emb m).val ∧ (emb m).val < offset + 2 * p := by
          dsimp [emb]; omega
        have hm_par : ((emb m).val - offset) % 2 = r := by dsimp [emb]; omega
        have hm_cond : offset ≤ u.val ∧ u.val < offset + 2 * p ∧
            offset ≤ (emb m).val ∧ (emb m).val < offset + 2 * p ∧
            (u.val - offset) % 2 = ((emb m).val - offset) % 2 :=
          ⟨hu.1, hu.2, hm_in.1, hm_in.2, hm_par.symm⟩
        rw [if_pos hm_cond, hc (emb m) hm_in, hm_par]
      · intro v _ hv_not
        by_cases hv_in : offset ≤ v.val ∧ v.val < offset + 2 * p ∧ (u.val - offset) % 2 = (v.val - offset) % 2
        · exfalso; apply hv_not; rw [Finset.mem_map]
          exact ⟨⟨(v.val - offset) / 2, by omega⟩, Finset.mem_univ _, by ext; dsimp [emb, r]; omega⟩
        · have hnot : ¬(offset ≤ u.val ∧ u.val < offset + 2 * p ∧ offset ≤ v.val ∧ v.val < offset + 2 * p ∧
              (u.val - offset) % 2 = (v.val - offset) % 2) := fun hh =>
            hv_in ⟨hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2⟩
          rw [if_neg hnot, zero_mul]
    obtain ⟨mu, hmu⟩ : ∃ mu : Fin p, emb mu = u :=
      ⟨⟨(u.val - offset) / 2, by omega⟩, by ext; dsimp [emb, r]; omega⟩
    rw [hsub, ← hmu, ← Finset.sum_mul]
    simp_rw [emb.injective.eq_iff, sub_eq_add_neg, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hzero : (1 : ℝ) + (p : ℝ) * -(1 / (p : ℝ)) = 0 := by
      rw [mul_neg, mul_one_div, div_self hp_pos.ne', add_neg_cancel]
    rw [hzero, zero_mul]
  · refine Finset.sum_eq_zero fun v _ => ?_
    have hnot : ¬(offset ≤ u.val ∧ u.val < offset + 2 * p ∧ offset ≤ v.val ∧ v.val < offset + 2 * p ∧
        (u.val - offset) % 2 = (v.val - offset) % 2) := fun hh => hu ⟨hh.1, hh.2.1⟩
    rw [if_neg hnot, zero_mul]

/-- Branch-pair swap matrix on `[offset, offset + 2*p)`: swaps `offset + 2*k ↔ offset + 2*k + 1`. -/
def p2Swap (n offset p : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if offset ≤ i.val ∧ i.val < offset + 2 * p ∧
     offset ≤ j.val ∧ j.val < offset + 2 * p ∧
     (((i.val - offset) % 2 = 0 ∧ j.val = i.val + 1) ∨
      ((j.val - offset) % 2 = 0 ∧ i.val = j.val + 1)) then 1 else 0

lemma p2Swap_isSymm (n offset p : ℕ) : (p2Swap n offset p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, p2Swap]
  by_cases h : offset ≤ j.val ∧ j.val < offset + 2 * p ∧
      offset ≤ i.val ∧ i.val < offset + 2 * p ∧
      (((j.val - offset) % 2 = 0 ∧ i.val = j.val + 1) ∨
       ((i.val - offset) % 2 = 0 ∧ j.val = i.val + 1))
  · have h' : offset ≤ i.val ∧ i.val < offset + 2 * p ∧
        offset ≤ j.val ∧ j.val < offset + 2 * p ∧
        (((i.val - offset) % 2 = 0 ∧ j.val = i.val + 1) ∨
         ((j.val - offset) % 2 = 0 ∧ i.val = j.val + 1)) :=
      ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩
    simp only [h, h', ↓reduceIte]
  · have h' : ¬(offset ≤ i.val ∧ i.val < offset + 2 * p ∧
        offset ≤ j.val ∧ j.val < offset + 2 * p ∧
        (((i.val - offset) % 2 = 0 ∧ j.val = i.val + 1) ∨
         ((j.val - offset) % 2 = 0 ∧ i.val = j.val + 1))) := fun hh =>
      h ⟨hh.2.2.1, hh.2.2.2.1, hh.1, hh.2.1, hh.2.2.2.2.symm⟩
    simp only [h, h', ↓reduceIte]

/-- Partner index in `[offset, offset + 2*p)` under `p2Swap`. -/
def p2Partner {n offset p : ℕ} (hfit : offset + 2 * p ≤ n)
    (j : Fin n) (hj_in : offset ≤ j.val ∧ j.val < offset + 2 * p) : Fin n :=
  if h : (j.val - offset) % 2 = 0 then
    ⟨j.val + 1, by
      have : j.val - offset < 2 * p := by omega
      omega⟩
  else
    ⟨j.val - 1, by
      have := j.2
      omega⟩

/-- Helper: unique partner column evaluation for `p2Swap`. -/
private lemma p2Swap_col_eq {n offset p : ℕ} (hfit : offset + 2 * p ≤ n)
    (x j : Fin n) (hj_in : offset ≤ j.val ∧ j.val < offset + 2 * p) :
    p2Swap n offset p x j = if x = p2Partner hfit j hj_in then 1 else 0 := by
  unfold p2Swap p2Partner
  by_cases hj_ev : (j.val - offset) % 2 = 0
  · rw [dif_pos hj_ev]
    have hj_bound : j.val + 1 < offset + 2 * p := by
      have : j.val - offset < 2 * p := by omega
      omega
    by_cases hxj : x.val = j.val + 1
    · have hx_eq : x = ⟨j.val + 1, by omega⟩ := Fin.ext hxj
      have hcond : offset ≤ x.val ∧ x.val < offset + 2 * p ∧
          offset ≤ j.val ∧ j.val < offset + 2 * p ∧
          (((x.val - offset) % 2 = 0 ∧ j.val = x.val + 1) ∨
           ((j.val - offset) % 2 = 0 ∧ x.val = j.val + 1)) :=
        ⟨by omega, by omega, hj_in.1, hj_in.2, Or.inr ⟨hj_ev, hxj⟩⟩
      rw [if_pos hcond, if_pos hx_eq]
    · have hx_ne : x ≠ ⟨j.val + 1, by omega⟩ := fun h => hxj (congr_arg Fin.val h)
      have hnot : ¬(offset ≤ x.val ∧ x.val < offset + 2 * p ∧
          offset ≤ j.val ∧ j.val < offset + 2 * p ∧
          (((x.val - offset) % 2 = 0 ∧ j.val = x.val + 1) ∨
           ((j.val - offset) % 2 = 0 ∧ x.val = j.val + 1))) := by
        rintro ⟨hx1, _, _, _, ⟨hxe, hjeq⟩ | ⟨_, hxeq⟩⟩
        · have hsub : j.val - offset = (x.val - offset) + 1 := by omega
          omega
        · exact hxj hxeq
      rw [if_neg hnot, if_neg hx_ne]
  · rw [dif_neg hj_ev]
    have hj_ge1 : offset + 1 ≤ j.val := by omega
    by_cases hxj : x.val = j.val - 1
    · have hx_eq : x = ⟨j.val - 1, by have := j.2; omega⟩ := Fin.ext hxj
      have hx_ev : (x.val - offset) % 2 = 0 := by
        have hsub : j.val - offset = (x.val - offset) + 1 := by omega
        omega
      have hcond : offset ≤ x.val ∧ x.val < offset + 2 * p ∧
          offset ≤ j.val ∧ j.val < offset + 2 * p ∧
          (((x.val - offset) % 2 = 0 ∧ j.val = x.val + 1) ∨
           ((j.val - offset) % 2 = 0 ∧ x.val = j.val + 1)) :=
        ⟨by omega, by omega, hj_in.1, hj_in.2, Or.inl ⟨hx_ev, by omega⟩⟩
      rw [if_pos hcond, if_pos hx_eq]
    · have hx_ne : x ≠ ⟨j.val - 1, by have := j.2; omega⟩ := fun h => hxj (congr_arg Fin.val h)
      have hnot : ¬(offset ≤ x.val ∧ x.val < offset + 2 * p ∧
          offset ≤ j.val ∧ j.val < offset + 2 * p ∧
          (((x.val - offset) % 2 = 0 ∧ j.val = x.val + 1) ∨
           ((j.val - offset) % 2 = 0 ∧ x.val = j.val + 1))) := by
        rintro ⟨_, _, _, _, ⟨_, hjeq⟩ | ⟨hje, _⟩⟩
        · exact hxj (by omega)
        · exact hj_ev hje
      rw [if_neg hnot, if_neg hx_ne]

private lemma p2Partner_val_even {n offset p : ℕ} (hfit : offset + 2 * p ≤ n)
    (j : Fin n) (hj_in : offset ≤ j.val ∧ j.val < offset + 2 * p)
    (hj_ev : (j.val - offset) % 2 = 0) :
    (p2Partner hfit j hj_in).val = j.val + 1 := by
  unfold p2Partner; rw [dif_pos hj_ev]

private lemma p2Partner_val_odd {n offset p : ℕ} (hfit : offset + 2 * p ≤ n)
    (j : Fin n) (hj_in : offset ≤ j.val ∧ j.val < offset + 2 * p)
    (hj_odd : ¬(j.val - offset) % 2 = 0) :
    (p2Partner hfit j hj_in).val = j.val - 1 := by
  unfold p2Partner; rw [dif_neg hj_odd]

/-- Antisymmetric $P_2$-branch component `(1 / √2) • (p2AntiProj * p2Swap)`. -/
noncomputable def p2BranchAnti (n offset p : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / Real.sqrt 2) • (p2AntiProj n offset p * p2Swap n offset p)

lemma p2BranchAnti_apply {n offset p : ℕ} (hp : 1 ≤ p) (hfit : offset + 2 * p ≤ n)
    (i j : Fin n) :
    p2BranchAnti n offset p i j =
      if offset ≤ i.val ∧ i.val < offset + 2 * p ∧
         offset ≤ j.val ∧ j.val < offset + 2 * p ∧
         (i.val - offset) % 2 ≠ (j.val - offset) % 2 then
        (if ((i.val - offset) % 2 = 0 ∧ j.val = i.val + 1) ∨
            ((j.val - offset) % 2 = 0 ∧ i.val = j.val + 1)
         then 1 / Real.sqrt 2 else 0) - 1 / (Real.sqrt 2 * (p : ℝ))
      else 0 := by
  have hp0 : p ≠ 0 := by omega
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  simp only [p2BranchAnti, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  by_cases hj_in : offset ≤ j.val ∧ j.val < offset + 2 * p
  · let j' := p2Partner hfit j hj_in
    have hS_single : ∀ x : Fin n, p2Swap n offset p x j = if x = j' then 1 else 0 :=
      fun x => p2Swap_col_eq hfit x j hj_in
    simp_rw [hS_single, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold p2AntiProj
    rw [if_neg hp0]
    by_cases hi_in : offset ≤ i.val ∧ i.val < offset + 2 * p
    · by_cases hj_ev : (j.val - offset) % 2 = 0
      · have hj'_val : j'.val = j.val + 1 := p2Partner_val_even hfit j hj_in hj_ev
        have hj'_in : offset ≤ j'.val ∧ j'.val < offset + 2 * p := by
          have : j.val - offset < 2 * p := by omega
          omega
        have hj'_par : (j'.val - offset) % 2 = 1 := by
          have : j'.val - offset = (j.val - offset) + 1 := by omega
          omega
        by_cases hi_ev : (i.val - offset) % 2 = 0
        · have hcL : ¬(offset ≤ i.val ∧ i.val < offset + 2 * p ∧
              offset ≤ j'.val ∧ j'.val < offset + 2 * p ∧
              (i.val - offset) % 2 = (j'.val - offset) % 2) := by omega
          have hcR : ¬(offset ≤ i.val ∧ i.val < offset + 2 * p ∧
              offset ≤ j.val ∧ j.val < offset + 2 * p ∧
              (i.val - offset) % 2 ≠ (j.val - offset) % 2) := by omega
          rw [if_neg hcL, if_neg hcR, mul_zero]
        · have hcL : offset ≤ i.val ∧ i.val < offset + 2 * p ∧
              offset ≤ j'.val ∧ j'.val < offset + 2 * p ∧
              (i.val - offset) % 2 = (j'.val - offset) % 2 :=
            ⟨hi_in.1, hi_in.2, hj'_in.1, hj'_in.2, by omega⟩
          have hcR : offset ≤ i.val ∧ i.val < offset + 2 * p ∧
              offset ≤ j.val ∧ j.val < offset + 2 * p ∧
              (i.val - offset) % 2 ≠ (j.val - offset) % 2 :=
            ⟨hi_in.1, hi_in.2, hj_in.1, hj_in.2, by omega⟩
          rw [if_pos hcL]
          conv_rhs => rw [if_pos hcR]
          by_cases hij : i.val = j.val + 1
          · have hij' : i = j' := Fin.ext (by omega)
            have hadjR : ((i.val - offset) % 2 = 0 ∧ j.val = i.val + 1) ∨
                ((j.val - offset) % 2 = 0 ∧ i.val = j.val + 1) := Or.inr ⟨hj_ev, hij⟩
            rw [if_pos hij', if_pos hadjR]
            field_simp [hp_pos.ne']; try ring
          · have hij' : i ≠ j' := fun h => hij (by have := congr_arg Fin.val h; omega)
            have hadjR : ¬(((i.val - offset) % 2 = 0 ∧ j.val = i.val + 1) ∨
                ((j.val - offset) % 2 = 0 ∧ i.val = j.val + 1)) := by
              rintro (⟨h1, _⟩ | ⟨_, h2⟩)
              · exact hi_ev h1
              · exact hij h2
            rw [if_neg hij', if_neg hadjR]
            field_simp [hp_pos.ne']; try ring
      · have hj'_val : j'.val = j.val - 1 := p2Partner_val_odd hfit j hj_in hj_ev
        have hj_ge1 : offset + 1 ≤ j.val := by omega
        have hj'_in : offset ≤ j'.val ∧ j'.val < offset + 2 * p := by omega
        have hj'_par : (j'.val - offset) % 2 = 0 := by
          have : j.val - offset = (j'.val - offset) + 1 := by omega
          omega
        by_cases hi_ev : (i.val - offset) % 2 = 0
        · have hcL : offset ≤ i.val ∧ i.val < offset + 2 * p ∧
              offset ≤ j'.val ∧ j'.val < offset + 2 * p ∧
              (i.val - offset) % 2 = (j'.val - offset) % 2 :=
            ⟨hi_in.1, hi_in.2, hj'_in.1, hj'_in.2, by omega⟩
          have hcR : offset ≤ i.val ∧ i.val < offset + 2 * p ∧
              offset ≤ j.val ∧ j.val < offset + 2 * p ∧
              (i.val - offset) % 2 ≠ (j.val - offset) % 2 :=
            ⟨hi_in.1, hi_in.2, hj_in.1, hj_in.2, by omega⟩
          rw [if_pos hcL]
          conv_rhs => rw [if_pos hcR]
          by_cases hij : j.val = i.val + 1
          · have hij' : i = j' := Fin.ext (by omega)
            have hadjR : ((i.val - offset) % 2 = 0 ∧ j.val = i.val + 1) ∨
                ((j.val - offset) % 2 = 0 ∧ i.val = j.val + 1) := Or.inl ⟨hi_ev, hij⟩
            rw [if_pos hij', if_pos hadjR]
            field_simp [hp_pos.ne']; try ring
          · have hij' : i ≠ j' := fun h => hij (by have := congr_arg Fin.val h; omega)
            have hadjR : ¬(((i.val - offset) % 2 = 0 ∧ j.val = i.val + 1) ∨
                ((j.val - offset) % 2 = 0 ∧ i.val = j.val + 1)) := by
              rintro (⟨_, h1⟩ | ⟨h2, _⟩)
              · exact hij h1
              · exact hj_ev h2
            rw [if_neg hij', if_neg hadjR]
            field_simp [hp_pos.ne']; try ring
        · have hcL : ¬(offset ≤ i.val ∧ i.val < offset + 2 * p ∧
              offset ≤ j'.val ∧ j'.val < offset + 2 * p ∧
              (i.val - offset) % 2 = (j'.val - offset) % 2) := by omega
          have hcR : ¬(offset ≤ i.val ∧ i.val < offset + 2 * p ∧
              offset ≤ j.val ∧ j.val < offset + 2 * p ∧
              (i.val - offset) % 2 ≠ (j.val - offset) % 2) := by omega
          rw [if_neg hcL, if_neg hcR, mul_zero]
    · rw [if_neg (fun hh => hi_in ⟨hh.1, hh.2.1⟩), if_neg (fun hh => hi_in ⟨hh.1, hh.2.1⟩), mul_zero]
  · have hsum0 : ∑ x : Fin n, p2AntiProj n offset p i x * p2Swap n offset p x j = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have h0 : p2Swap n offset p x j = 0 := by
          dsimp [p2Swap]; rw [if_neg (fun hh => hj_in ⟨hh.2.2.1, hh.2.2.2.1⟩)]
        rw [h0, mul_zero]
    rw [hsum0, mul_zero, if_neg (fun hh => hj_in ⟨hh.2.2.1, hh.2.2.2.1⟩)]

lemma p2BranchAnti_eq_zero_of_not_mem {n offset p : ℕ} (hp : 1 ≤ p) (hfit : offset + 2 * p ≤ n)
    (i j : Fin n)
    (h : ¬(offset ≤ i.val ∧ i.val < offset + 2 * p ∧ offset ≤ j.val ∧ j.val < offset + 2 * p)) :
    p2BranchAnti n offset p i j = 0 := by
  rw [p2BranchAnti_apply hp hfit i j]
  exact if_neg (fun hh => h ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩)

lemma p2SymPair_eval {offset p a b : ℕ} (hp : 1 ≤ p) :
    (if (a - offset) % 2 = 0 then 1 / Real.sqrt p else (0 : ℝ)) * (1 / Real.sqrt 2) *
      (if (b - offset) % 2 = 1 then 1 / Real.sqrt p else 0) +
    (if (b - offset) % 2 = 0 then 1 / Real.sqrt p else 0) * (1 / Real.sqrt 2) *
      (if (a - offset) % 2 = 1 then 1 / Real.sqrt p else 0) =
    if (a - offset) % 2 ≠ (b - offset) % 2 then 1 / (Real.sqrt 2 * (p : ℝ)) else 0 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have h1_2p : (1 / Real.sqrt p) * (1 / Real.sqrt 2) * (1 / Real.sqrt p) =
      1 / (Real.sqrt 2 * (p : ℝ)) := by
    have hsq : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    calc (1 / Real.sqrt p) * (1 / Real.sqrt 2) * (1 / Real.sqrt p)
        = (1 / Real.sqrt 2) * ((1 / Real.sqrt p) * (1 / Real.sqrt p)) := by ring
      _ = 1 / (Real.sqrt 2 * (p : ℝ)) := by
          rw [div_mul_div_comm, one_mul, hsq, div_mul_div_comm, one_mul]
  by_cases ha : (a - offset) % 2 = 0 <;> by_cases hb : (b - offset) % 2 = 0
  · have hb1 : ¬(b - offset) % 2 = 1 := by omega
    have ha1 : ¬(a - offset) % 2 = 1 := by omega
    have hpar : ¬(a - offset) % 2 ≠ (b - offset) % 2 := by omega
    rw [if_pos ha, if_neg hb1, if_pos hb, if_neg ha1, if_neg hpar]; ring
  · have hb1 : (b - offset) % 2 = 1 := by omega
    have ha1 : ¬(a - offset) % 2 = 1 := by omega
    have hpar : (a - offset) % 2 ≠ (b - offset) % 2 := by omega
    rw [if_pos ha, if_pos hb1, if_neg hb, if_neg ha1, if_pos hpar, h1_2p]; ring
  · have hb1 : ¬(b - offset) % 2 = 1 := by omega
    have ha1 : (a - offset) % 2 = 1 := by omega
    have hpar : (a - offset) % 2 ≠ (b - offset) % 2 := by omega
    rw [if_neg ha, if_neg hb1, if_pos hb, if_pos ha1, if_pos hpar, h1_2p]; ring
  · have hb1 : (b - offset) % 2 = 1 := by omega
    have ha1 : (a - offset) % 2 = 1 := by omega
    have hpar : ¬(a - offset) % 2 ≠ (b - offset) % 2 := by omega
    rw [if_neg ha, if_pos hb1, if_neg hb, if_pos ha1, if_neg hpar]; ring

lemma p2SymPair_eval_swap {offset p a b : ℕ} (hp : 1 ≤ p) :
    (if (a - offset) % 2 = 1 then 1 / Real.sqrt p else (0 : ℝ)) * (1 / Real.sqrt 2) *
      (if (b - offset) % 2 = 0 then 1 / Real.sqrt p else 0) +
    (if (b - offset) % 2 = 1 then 1 / Real.sqrt p else 0) * (1 / Real.sqrt 2) *
      (if (a - offset) % 2 = 0 then 1 / Real.sqrt p else 0) =
    if (a - offset) % 2 ≠ (b - offset) % 2 then 1 / (Real.sqrt 2 * (p : ℝ)) else 0 := by
  have hcomm :
      (if (a - offset) % 2 = 1 then 1 / Real.sqrt p else (0 : ℝ)) * (1 / Real.sqrt 2) *
        (if (b - offset) % 2 = 0 then 1 / Real.sqrt p else 0) +
      (if (b - offset) % 2 = 1 then 1 / Real.sqrt p else 0) * (1 / Real.sqrt 2) *
        (if (a - offset) % 2 = 0 then 1 / Real.sqrt p else 0) =
      (if (b - offset) % 2 = 0 then 1 / Real.sqrt p else 0) * (1 / Real.sqrt 2) *
        (if (a - offset) % 2 = 1 then 1 / Real.sqrt p else 0) +
      (if (a - offset) % 2 = 0 then 1 / Real.sqrt p else 0) * (1 / Real.sqrt 2) *
        (if (b - offset) % 2 = 1 then 1 / Real.sqrt p else 0) := by ring
  rw [hcomm, p2SymPair_eval hp]
  by_cases h : (b - offset) % 2 ≠ (a - offset) % 2
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun hh => h hh.symm)]

lemma p2BranchAnti_add_symMode {n offset p : ℕ} (hp : 1 ≤ p) (hfit : offset + 2 * p ≤ n)
    (i j : Fin n)
    (hi : offset ≤ i.val ∧ i.val < offset + 2 * p)
    (hj : offset ≤ j.val ∧ j.val < offset + 2 * p) :
    p2BranchAnti n offset p i j +
      (if (i.val - offset) % 2 ≠ (j.val - offset) % 2 then 1 / (Real.sqrt 2 * (p : ℝ)) else 0) =
    if ((i.val - offset) % 2 = 0 ∧ j.val = i.val + 1) ∨
       ((j.val - offset) % 2 = 0 ∧ i.val = j.val + 1)
    then 1 / Real.sqrt 2 else 0 := by
  rw [p2BranchAnti_apply hp hfit i j]
  by_cases hpar : (i.val - offset) % 2 ≠ (j.val - offset) % 2
  · have hcond : offset ≤ i.val ∧ i.val < offset + 2 * p ∧
        offset ≤ j.val ∧ j.val < offset + 2 * p ∧
        (i.val - offset) % 2 ≠ (j.val - offset) % 2 := ⟨hi.1, hi.2, hj.1, hj.2, hpar⟩
    rw [if_pos hcond]
    conv_lhs => arg 2; rw [if_pos hpar]
    exact sub_add_cancel _ _
  · have hnot : ¬(offset ≤ i.val ∧ i.val < offset + 2 * p ∧
        offset ≤ j.val ∧ j.val < offset + 2 * p ∧
        (i.val - offset) % 2 ≠ (j.val - offset) % 2) := fun hh => hpar hh.2.2.2.2
    have hadj : ¬(((i.val - offset) % 2 = 0 ∧ j.val = i.val + 1) ∨
        ((j.val - offset) % 2 = 0 ∧ i.val = j.val + 1)) := by
      push_neg at hpar
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have : j.val - offset = (i.val - offset) + 1 := by omega
        omega
      · have : i.val - offset = (j.val - offset) + 1 := by omega
        omega
    rw [if_neg hnot, if_neg hpar, if_neg hadj, add_zero]

lemma p2BranchAnti_isSymm {n offset p : ℕ} (hfit : offset + 2 * p ≤ n) :
    (p2BranchAnti n offset p).IsSymm := by
  by_cases hp : p = 0
  · subst hp; ext i j; simp [p2BranchAnti, p2AntiProj]
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
  ext i j
  rw [Matrix.transpose_apply, p2BranchAnti_apply hp1 hfit j i, p2BranchAnti_apply hp1 hfit i j]
  by_cases h : offset ≤ j.val ∧ j.val < offset + 2 * p ∧
      offset ≤ i.val ∧ i.val < offset + 2 * p ∧
      (j.val - offset) % 2 ≠ (i.val - offset) % 2
  · have h' : offset ≤ i.val ∧ i.val < offset + 2 * p ∧
        offset ≤ j.val ∧ j.val < offset + 2 * p ∧
        (i.val - offset) % 2 ≠ (j.val - offset) % 2 :=
      ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩
    rw [if_pos h]
    conv_rhs => rw [if_pos h']
    congr 1
    by_cases hp_adj : ((j.val - offset) % 2 = 0 ∧ i.val = j.val + 1) ∨
        ((i.val - offset) % 2 = 0 ∧ j.val = i.val + 1)
    · have hp_adj' := hp_adj.symm
      simp only [hp_adj, hp_adj', ↓reduceIte]
    · have hp_adj' : ¬(((i.val - offset) % 2 = 0 ∧ j.val = i.val + 1) ∨
          ((j.val - offset) % 2 = 0 ∧ i.val = j.val + 1)) := fun hh => hp_adj hh.symm
      simp only [hp_adj, hp_adj', ↓reduceIte]
  · have h' : ¬(offset ≤ i.val ∧ i.val < offset + 2 * p ∧
        offset ≤ j.val ∧ j.val < offset + 2 * p ∧
        (i.val - offset) % 2 ≠ (j.val - offset) % 2) := fun hh =>
      h ⟨hh.2.2.1, hh.2.2.2.1, hh.1, hh.2.1, hh.2.2.2.2.symm⟩
    rw [if_neg h, if_neg h']

lemma p2Swap_comm_p2AntiProj {n offset p : ℕ} (hfit : offset + 2 * p ≤ n) :
    p2Swap n offset p * p2AntiProj n offset p = p2AntiProj n offset p * p2Swap n offset p := by
  have hsym := (p2BranchAnti_isSymm hfit).eq
  unfold p2BranchAnti at hsym
  rw [Matrix.transpose_smul, Matrix.transpose_mul, (p2Swap_isSymm n offset p).eq,
    (p2AntiProj_isSymm n offset p).eq] at hsym
  have hc : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  ext i j
  have hij := congr_fun (congr_fun hsym i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hc hij

lemma p2BranchAnti_mul_eq_zero {n offset p : ℕ} {k : Type*} [Fintype k]
    (hfit : offset + 2 * p ≤ n) {Q : Matrix (Fin n) k ℝ}
    (hPQ : p2AntiProj n offset p * Q = 0) :
    p2BranchAnti n offset p * Q = 0 := by
  unfold p2BranchAnti
  rw [Matrix.smul_mul, ← p2Swap_comm_p2AntiProj hfit, Matrix.mul_assoc, hPQ,
    Matrix.mul_zero, smul_zero]

lemma p2BranchAnti_sq {n offset p : ℕ} (hfit : offset + 2 * p ≤ n) :
    p2BranchAnti n offset p * p2BranchAnti n offset p =
      ((1 / Real.sqrt 2) ^ 2) • p2AntiProj n offset p := by
  by_cases hp : p = 0
  · subst hp; simp [p2BranchAnti, p2AntiProj]
  unfold p2BranchAnti
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
  congr 1
  have hSS_P : p2AntiProj n offset p * (p2Swap n offset p * p2Swap n offset p) =
      p2AntiProj n offset p := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hj_in : offset ≤ j.val ∧ j.val < offset + 2 * p
    · have hSS_col : ∀ x : Fin n, (p2Swap n offset p * p2Swap n offset p) x j =
          if x = j then 1 else 0 := by
        intro x
        rw [Matrix.mul_apply]
        let j' := p2Partner hfit j hj_in
        have h1 : ∀ y : Fin n, p2Swap n offset p y j = if y = j' then 1 else 0 :=
          fun y => p2Swap_col_eq hfit y j hj_in
        simp_rw [h1, mul_ite, mul_one, mul_zero]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hj_ev : (j.val - offset) % 2 = 0
        · have hj'_val : j'.val = j.val + 1 := p2Partner_val_even hfit j hj_in hj_ev
          have hj'_in : offset ≤ j'.val ∧ j'.val < offset + 2 * p := by
            have : j.val - offset < 2 * p := by omega
            omega
          rw [p2Swap_col_eq hfit x j' hj'_in]
          have hj'_odd : ¬(j'.val - offset) % 2 = 0 := by
            have : j'.val - offset = (j.val - offset) + 1 := by omega
            omega
          have hj'' : p2Partner hfit j' hj'_in = j := by
            ext; rw [p2Partner_val_odd hfit j' hj'_in hj'_odd]; omega
          rw [hj'']
        · have hj'_val : j'.val = j.val - 1 := p2Partner_val_odd hfit j hj_in hj_ev
          have hj_ge1 : offset + 1 ≤ j.val := by omega
          have hj'_in : offset ≤ j'.val ∧ j'.val < offset + 2 * p := by omega
          rw [p2Swap_col_eq hfit x j' hj'_in]
          have hj'_ev : (j'.val - offset) % 2 = 0 := by
            have : j.val - offset = (j'.val - offset) + 1 := by omega
            omega
          have hj'' : p2Partner hfit j' hj'_in = j := by
            ext; rw [p2Partner_val_even hfit j' hj'_in hj'_ev]; omega
          rw [hj'']
      simp_rw [hSS_col, mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · have hsum0 : ∑ x : Fin n,
          p2AntiProj n offset p i x * (p2Swap n offset p * p2Swap n offset p) x j = 0 :=
        Finset.sum_eq_zero fun x _ => by
          have h0 : (p2Swap n offset p * p2Swap n offset p) x j = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun y _ => by
              have : p2Swap n offset p y j = 0 := by
                dsimp [p2Swap]; rw [if_neg (fun hh => hj_in ⟨hh.2.2.1, hh.2.2.2.1⟩)]
              rw [this, mul_zero]
          rw [h0, mul_zero]
      have hP0 : p2AntiProj n offset p i j = 0 := by
        unfold p2AntiProj; rw [if_neg hp, if_neg (fun hh => hj_in ⟨hh.2.2.1, hh.2.2.2.1⟩)]
      rw [hsum0, hP0]
  calc (p2AntiProj n offset p * p2Swap n offset p) * (p2AntiProj n offset p * p2Swap n offset p)
      = p2AntiProj n offset p * (p2Swap n offset p * p2AntiProj n offset p) * p2Swap n offset p := by
          simp only [Matrix.mul_assoc]
    _ = (p2AntiProj n offset p * p2AntiProj n offset p) *
          (p2Swap n offset p * p2Swap n offset p) := by
          rw [p2Swap_comm_p2AntiProj hfit]; simp only [Matrix.mul_assoc]
    _ = p2AntiProj n offset p := by rw [p2AntiProj_idem hfit, hSS_P]

lemma p2AntiProj_mul_of_disjoint {n o₁ p₁ o₂ p₂ : ℕ}
    (hdisj : o₁ + 2 * p₁ ≤ o₂ ∨ o₂ + 2 * p₂ ≤ o₁) :
    p2AntiProj n o₁ p₁ * p2AntiProj n o₂ p₂ = 0 := by
  by_cases hp1 : p₁ = 0
  · subst hp1; simp [p2AntiProj]
  by_cases hp2 : p₂ = 0
  · subst hp2; simp [p2AntiProj]
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  unfold p2AntiProj
  rw [if_neg hp1, if_neg hp2]
  split_ifs <;> first | omega | ring1

lemma p2BranchAnti_mul_of_disjoint {n o₁ p₁ o₂ p₂ : ℕ}
    (hfit₁ : o₁ + 2 * p₁ ≤ n) (_hfit₂ : o₂ + 2 * p₂ ≤ n)
    (hdisj : o₁ + 2 * p₁ ≤ o₂ ∨ o₂ + 2 * p₂ ≤ o₁) :
    p2BranchAnti n o₁ p₁ * p2BranchAnti n o₂ p₂ = 0 := by
  unfold p2BranchAnti
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← p2Swap_comm_p2AntiProj hfit₁]
  have h0 : (p2Swap n o₁ p₁ * p2AntiProj n o₁ p₁) *
      (p2AntiProj n o₂ p₂ * p2Swap n o₂ p₂) = 0 := by
    calc (p2Swap n o₁ p₁ * p2AntiProj n o₁ p₁) * (p2AntiProj n o₂ p₂ * p2Swap n o₂ p₂)
        = p2Swap n o₁ p₁ * (p2AntiProj n o₁ p₁ * p2AntiProj n o₂ p₂) * p2Swap n o₂ p₂ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [p2AntiProj_mul_of_disjoint hdisj]; simp
  rw [h0, smul_zero]

/-! ## 4. Exact Randić Energy of the $p$-Sun $S_p$ ($p \ge 1$) and `gfbRef_odd` -/

lemma sunGraph_degree_hub {p : ℕ} : (sunGraph p).degree ⟨0, by omega⟩ = p := by
  rw [← (sunGraph p).card_neighborFinset_eq_degree]
  have hset : (sunGraph p).neighborFinset ⟨0, by omega⟩ =
      Finset.univ.filter (fun v : Fin (2 * p + 1) =>
        1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 0) := by
    ext v; have := v.2
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    change sunAdj p ⟨0, _⟩ v ↔ _
    unfold sunAdj; dsimp only; omega
  rw [hset]
  exact card_parity_interval (by omega) (by norm_num)

lemma sunGraph_degree_mid_val {p : ℕ} (v : Fin (2 * p + 1)) (hv : v.val % 2 = 1) :
    (sunGraph p).degree v = 2 := by
  have hv_lt := v.2
  rw [← (sunGraph p).card_neighborFinset_eq_degree]
  let u0 : Fin (2 * p + 1) := ⟨0, by omega⟩
  let ul : Fin (2 * p + 1) := ⟨v.val + 1, by omega⟩
  have hne : u0 ≠ ul := by intro h; have := congr_arg Fin.val h; dsimp [u0, ul] at this; omega
  have hset : (sunGraph p).neighborFinset v = {u0, ul} := by
    ext j; have := j.2
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, u0, ul]
    change sunAdj p v j ↔ _
    unfold sunAdj; omega
  rw [hset, Finset.card_pair hne]

lemma sunGraph_degree_leaf_val {p : ℕ} (v : Fin (2 * p + 1)) (hv0 : 0 < v.val) (hv : v.val % 2 = 0) :
    (sunGraph p).degree v = 1 := by
  have hv_lt := v.2
  rw [← (sunGraph p).card_neighborFinset_eq_degree]
  let um : Fin (2 * p + 1) := ⟨v.val - 1, by omega⟩
  have hset : (sunGraph p).neighborFinset v = {um} := by
    ext j; have := j.2
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_singleton, Fin.ext_iff, um]
    change sunAdj p v j ↔ _
    unfold sunAdj; omega
  rw [hset, Finset.card_singleton]

private lemma randicMatrix_sunGraph_apply {p : ℕ} (_hp : 1 ≤ p) (i j : Fin (2 * p + 1)) :
    randicMatrix (sunGraph p) i j =
      if (i.val = 0 ∧ j.val % 2 = 1) ∨ (j.val = 0 ∧ i.val % 2 = 1) then
        1 / Real.sqrt (2 * (p : ℝ))
      else if (0 < i.val ∧ i.val % 2 = 1 ∧ j.val = i.val + 1) ∨
              (0 < j.val ∧ j.val % 2 = 1 ∧ i.val = j.val + 1) then
        1 / Real.sqrt 2
      else 0 := by
  have hi_lt := i.2; have hj_lt := j.2
  unfold randicMatrix
  by_cases c1 : (i.val = 0 ∧ j.val % 2 = 1) ∨ (j.val = 0 ∧ i.val % 2 = 1)
  · have hadj : (sunGraph p).Adj i j := by change sunAdj p i j; unfold sunAdj; omega
    rw [if_pos hadj, if_pos c1]
    rcases c1 with ⟨hi0, hj1⟩ | ⟨hj0, hi1⟩
    · have hdi : (sunGraph p).degree i = p := by
        have heq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [heq]; exact sunGraph_degree_hub
      rw [hdi, sunGraph_degree_mid_val j hj1]; congr 2; push_cast; ring
    · have hdj : (sunGraph p).degree j = p := by
        have heq : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [heq]; exact sunGraph_degree_hub
      rw [sunGraph_degree_mid_val i hi1, hdj]; push_cast; rfl
  · rw [if_neg c1]
    by_cases c2 : (0 < i.val ∧ i.val % 2 = 1 ∧ j.val = i.val + 1) ∨
        (0 < j.val ∧ j.val % 2 = 1 ∧ i.val = j.val + 1)
    · have hadj : (sunGraph p).Adj i j := by change sunAdj p i j; unfold sunAdj; omega
      rw [if_pos hadj, if_pos c2]
      rcases c2 with ⟨hi0, hi1, hjeq⟩ | ⟨hj0, hj1, hieq⟩
      · rw [sunGraph_degree_mid_val i hi1, sunGraph_degree_leaf_val j (by omega) (by omega)]
        norm_num
      · rw [sunGraph_degree_leaf_val i (by omega) (by omega), sunGraph_degree_mid_val j hj1]
        norm_num
    · have hnot : ¬(sunGraph p).Adj i j := by change ¬sunAdj p i j; unfold sunAdj; omega
      rw [if_neg hnot, if_neg c2]

/-- Exact Randić energy of the $p$-sun $S_p$ ($p \ge 1$):
    $$\operatorname{RE}(S_p) = 2 + \sqrt{2}(p - 1).$$ -/
theorem randicEnergy_sunGraph {p : ℕ} (hp : 1 ≤ p) :
    randicEnergy (sunGraph p) = 2 + Real.sqrt 2 * ((p : ℝ) - 1) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hsp_ne : (1 / Real.sqrt p : ℝ) ≠ 0 := by positivity
  let n := 2 * p + 1
  have hfit : 1 + 2 * p ≤ n := by dsimp [n]; omega
  rw [randicEnergy_eq_trace_sqrt_sq]
  let Q : Matrix (Fin n) (Fin 2 ⊕ Fin 1) ℝ := fun v c =>
    Sum.elim
      (fun r => if r.val = 0 then (if v.val = 0 then 1 else 0)
                else (if 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 1 then 1 / Real.sqrt p else 0))
      (fun _ => if 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 0 then 1 / Real.sqrt p else 0) c
  have hQTQ : Qᵀ * Q = 1 := by
    apply orthonormal_of_disjoint_support Q
    · intro v c₁ c₂ hne
      by_contra hboth; push_neg at hboth
      rcases hboth with ⟨h1, h2⟩
      rcases c₁ with r₁ | r₁ <;> rcases c₂ with r₂ | r₂
      · fin_cases r₁ <;> fin_cases r₂ <;>
          simp only [Q, Sum.elim_inl, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff,
            ↓reduceIte, ne_eq, ite_eq_right_iff, Classical.not_imp, one_ne_zero, hsp_ne,
            not_false_eq_true, not_true_eq_false, and_true] at hne h1 h2
        all_goals first | contradiction | omega
      · have hr₂ : r₂ = 0 := Subsingleton.elim r₂ 0; subst hr₂
        fin_cases r₁ <;>
          simp only [Q, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff,
            ↓reduceIte, ne_eq, ite_eq_right_iff, Classical.not_imp, one_ne_zero, hsp_ne,
            not_false_eq_true, and_true] at h1 h2
        all_goals omega
      · have hr₁ : r₁ = 0 := Subsingleton.elim r₁ 0; subst hr₁
        fin_cases r₂ <;>
          simp only [Q, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff,
            ↓reduceIte, ne_eq, ite_eq_right_iff, Classical.not_imp, one_ne_zero, hsp_ne,
            not_false_eq_true, and_true] at h1 h2
        all_goals omega
      · have hr₁ : r₁ = 0 := Subsingleton.elim r₁ 0
        have hr₂ : r₂ = 0 := Subsingleton.elim r₂ 0
        exact absurd (congrArg Sum.inr (hr₁.trans hr₂.symm)) hne
    · intro c
      rcases c with r | r
      · fin_cases r <;>
          simp only [Q, Sum.elim_inl, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte]
        · exact sum_sq_indicator_singleton (by dsimp [n]; omega)
        · exact sum_sq_indicator_parity hp hfit (by norm_num)
      · simp only [Q, Sum.elim_inr]
        exact sum_sq_indicator_parity hp hfit (by norm_num)
  have hPQ : p2AntiProj n 1 p * Q = 0 := by
    apply p2AntiProj_mul_eq_zero hfit Q
    intro c
    rcases c with r | r
    · fin_cases r
      · refine ⟨0, 0, fun v hv => ?_⟩
        simp only [Q, Sum.elim_inl, Fin.val_zero, ↓reduceIte, ite_self]
        exact if_neg (by omega)
      · refine ⟨0, 1 / Real.sqrt p, fun v hv => ?_⟩
        simp only [Q, Sum.elim_inl, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte]
        by_cases hp0 : (v.val - 1) % 2 = 0
        · have hnot : ¬(1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 1) := by omega
          rw [if_neg hnot, if_pos hp0]
        · have hpos : 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 1 :=
            ⟨hv.1, hv.2, by omega⟩
          rw [if_pos hpos, if_neg hp0]
    · refine ⟨1 / Real.sqrt p, 0, fun v hv => ?_⟩
      simp only [Q, Sum.elim_inr]
      by_cases hp0 : (v.val - 1) % 2 = 0
      · rw [if_pos ⟨hv.1, hv.2, hp0⟩, if_pos hp0]
      · rw [if_neg (fun hh => hp0 hh.2.2), if_neg hp0]
  let N_sun : Matrix (Fin 2) (Fin 1) ℝ := fun _ _ => 1 / Real.sqrt 2
  let M3 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := Matrix.fromBlocks 0 N_sun N_sunᵀ 0
  let B3 := M3ᴴ * M3
  have hB3_psd : B3.PosSemidef := posSemidef_conjTranspose_mul_self_real M3
  have hM3_symm : M3ᵀ = M3 := by simp [M3, Matrix.fromBlocks_transpose]
  have hR_decomp : randicMatrix (sunGraph p) = p2BranchAnti n 1 p + Q * M3 * Qᵀ := by
    have hsqrt_2p : (1 / Real.sqrt 2) * (1 / Real.sqrt p) = 1 / Real.sqrt (2 * (p : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_mul_div_comm, one_mul]
    have h1_2p : (1 / Real.sqrt p) * (1 / Real.sqrt 2) * (1 / Real.sqrt p) =
        1 / (Real.sqrt 2 * (p : ℝ)) := by
      have hsq : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
      calc (1 / Real.sqrt p) * (1 / Real.sqrt 2) * (1 / Real.sqrt p)
          = (1 / Real.sqrt 2) * ((1 / Real.sqrt p) * (1 / Real.sqrt p)) := by ring
        _ = 1 / (Real.sqrt 2 * (p : ℝ)) := by
            rw [div_mul_div_comm, one_mul, hsq, div_mul_div_comm, one_mul]
    ext i j
    rw [Matrix.add_apply]
    have hQM : (Q * M3 * Qᵀ) i j =
        (Q i (Sum.inl 0) * (1 / Real.sqrt 2) * Q j (Sum.inr 0) +
         Q j (Sum.inl 0) * (1 / Real.sqrt 2) * Q i (Sum.inr 0)) +
        (Q i (Sum.inl 1) * (1 / Real.sqrt 2) * Q j (Sum.inr 0) +
         Q j (Sum.inl 1) * (1 / Real.sqrt 2) * Q i (Sum.inr 0)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_one, M3, N_sun,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      ring
    rw [hQM, randicMatrix_sunGraph_apply hp i j]
    have hQ_0 : ∀ v : Fin n, v.val = 0 →
        Q v (Sum.inl 0) = 1 ∧ Q v (Sum.inl 1) = 0 ∧ Q v (Sum.inr 0) = 0 := by
      intro v hv
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [Q, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff,
          ↓reduceIte, hv]
      · exact if_neg (by omega)
      · exact if_neg (by omega)
    have hQ_b : ∀ v : Fin n, 1 ≤ v.val ∧ v.val < 1 + 2 * p →
        Q v (Sum.inl 0) = 0 ∧
        Q v (Sum.inl 1) = (if (v.val - 1) % 2 = 1 then 1 / Real.sqrt p else 0) ∧
        Q v (Sum.inr 0) = (if (v.val - 1) % 2 = 0 then 1 / Real.sqrt p else 0) := by
      intro v hv
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [Q, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff,
          ↓reduceIte, hv.1, hv.2, true_and]
      exact if_neg (by omega)
    have hi_lt : i.val < 2 * p + 1 := i.2
    have hj_lt : j.val < 2 * p + 1 := j.2
    clear hQTQ hPQ N_sun M3 B3 hB3_psd hM3_symm hQM
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · rcases hQ_0 i hi0 with ⟨qi0, qi1, qi2⟩
      rcases hQ_0 j hj0 with ⟨qj0, qj1, qj2⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit i j (by omega), qi0, qi1, qi2, qj0, qj1, qj2]
      clear qi0 qi1 qi2 qj0 qj1 qj2 hQ_0 hQ_b Q
      split_ifs <;> first | omega | ring1
    · have hj_in : 1 ≤ j.val ∧ j.val < 1 + 2 * p := by omega
      rcases hQ_0 i hi0 with ⟨qi0, qi1, qi2⟩
      rcases hQ_b j hj_in with ⟨qj0, qj1, qj2⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit i j (by omega), qi0, qi1, qi2, qj0, qj1, qj2]
      clear qi0 qi1 qi2 qj0 qj1 qj2 hQ_0 hQ_b Q
      by_cases hj_ev : (j.val - 1) % 2 = 0 <;> split_ifs <;>
        first
        | omega
        | simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, hsqrt_2p]
    · have hi_in : 1 ≤ i.val ∧ i.val < 1 + 2 * p := by omega
      rcases hQ_b i hi_in with ⟨qi0, qi1, qi2⟩
      rcases hQ_0 j hj0 with ⟨qj0, qj1, qj2⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit i j (by omega), qi0, qi1, qi2, qj0, qj1, qj2]
      clear qi0 qi1 qi2 qj0 qj1 qj2 hQ_0 hQ_b Q
      by_cases hi_ev : (i.val - 1) % 2 = 0 <;> split_ifs <;>
        first
        | omega
        | simp only [one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, hsqrt_2p]
    · have hi_in : 1 ≤ i.val ∧ i.val < 1 + 2 * p := by omega
      have hj_in : 1 ≤ j.val ∧ j.val < 1 + 2 * p := by omega
      rcases hQ_b i hi_in with ⟨qi0, qi1, qi2⟩
      rcases hQ_b j hj_in with ⟨qj0, qj1, qj2⟩
      rw [qi0, qi1, qi2, qj0, qj1, qj2]
      clear qi0 qi1 qi2 qj0 qj1 qj2 hQ_0 hQ_b Q
      simp only [zero_mul, mul_zero, add_zero, zero_add]
      rw [p2SymPair_eval_swap hp, p2BranchAnti_add_symMode hp hfit i j hi_in hj_in]
      split_ifs <;> first | omega | rfl
  have hBQ : p2BranchAnti n 1 p * Q = 0 := p2BranchAnti_mul_eq_zero hfit hPQ
  have hQTB : Qᵀ * p2BranchAnti n 1 p = 0 := by
    have := congr_arg Matrix.transpose hBQ
    simpa [Matrix.transpose_mul, (p2BranchAnti_isSymm (n := n) (offset := 1) (p := p) hfit).eq] using this
  have hR2 : (randicMatrix (sunGraph p)) ^ 2 =
      ((1 / Real.sqrt 2) ^ 2) • p2AntiProj n 1 p + Q * B3 * Qᵀ := by
    have h12 : p2BranchAnti n 1 p * (Q * M3 * Qᵀ) = 0 := by
      have : p2BranchAnti n 1 p * (Q * M3 * Qᵀ) = (p2BranchAnti n 1 p * Q) * M3 * Qᵀ := by
        simp only [Matrix.mul_assoc]
      rw [this, hBQ]; simp
    have h21 : (Q * M3 * Qᵀ) * p2BranchAnti n 1 p = 0 := by
      have : (Q * M3 * Qᵀ) * p2BranchAnti n 1 p = Q * M3 * (Qᵀ * p2BranchAnti n 1 p) := by
        simp only [Matrix.mul_assoc]
      rw [this, hQTB]; simp
    have h22 : (Q * M3 * Qᵀ) * (Q * M3 * Qᵀ) = Q * B3 * Qᵀ := by
      calc (Q * M3 * Qᵀ) * (Q * M3 * Qᵀ) = Q * (M3 * (Qᵀ * Q) * M3) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (M3 * M3) * Qᵀ := by rw [hQTQ, Matrix.mul_one]
        _ = Q * B3 * Qᵀ := by simp [B3, real_conjTranspose_eq_transpose, hM3_symm]
    calc (randicMatrix (sunGraph p)) ^ 2
        = (p2BranchAnti n 1 p + Q * M3 * Qᵀ) * (p2BranchAnti n 1 p + Q * M3 * Qᵀ) := by
            rw [sq, hR_decomp]
      _ = p2BranchAnti n 1 p * p2BranchAnti n 1 p + p2BranchAnti n 1 p * (Q * M3 * Qᵀ) +
          ((Q * M3 * Qᵀ) * p2BranchAnti n 1 p + (Q * M3 * Qᵀ) * (Q * M3 * Qᵀ)) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← add_assoc]
      _ = ((1 / Real.sqrt 2) ^ 2) • p2AntiProj n 1 p + Q * B3 * Qᵀ := by
            rw [p2BranchAnti_sq hfit, h12, h21, h22]; simp
  rw [trace_psdSqrt_peel_idempotent (randicMatrix_sq_posSemidef (sunGraph p))
    (p2AntiProj n 1 p) (p2AntiProj_isSymm _ _ _) (p2AntiProj_idem hfit) Q hQTQ hPQ hB3_psd
    (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) hR2, p2AntiProj_trace hp hfit]
  have htrB3 : Matrix.trace hB3_psd.sqrt = 2 := by
    change nuclearNorm M3 = 2
    rw [nuclearNorm_bipartite N_sun]
    have hNN : N_sunᴴ * N_sun = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      have hi : i = 0 := Subsingleton.elim i 0
      have hj : j = 0 := Subsingleton.elim j 0
      subst hi; subst hj
      simp only [N_sun, Matrix.mul_apply, real_conjTranspose_eq_transpose,
        Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
      have hhalf : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      rw [hhalf]; norm_num
    have h1eq : Matrix.diagonal (fun _ : Fin 1 => (1 : ℝ)) = (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      Matrix.diagonal_one
    rw [psdSqrt_congr (posSemidef_conjTranspose_mul_self_real N_sun)
      (h1eq ▸ posSemidef_diagonal_real (d := fun _ : Fin 1 => (1 : ℝ)) (by simp)) hNN]
    have h1sqrt : (h1eq ▸ posSemidef_diagonal_real (d := fun _ : Fin 1 => (1 : ℝ)) (by simp) :
        (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef).sqrt = 1 := by
      symm
      exact (h1eq ▸ posSemidef_diagonal_real (d := fun _ : Fin 1 => (1 : ℝ)) (by simp)).eq_sqrt_of_sq_eq
        _ (one_pow 2)
    rw [h1sqrt]; simp [Matrix.trace]
  rw [htrB3]
  have hsq2 : (1 / Real.sqrt 2) * 2 = Real.sqrt 2 := by
    have hpos : (0 : ℝ) < Real.sqrt 2 := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_eq_iff hpos.ne', Real.mul_self_sqrt (by norm_num)]
  calc 1 / Real.sqrt 2 * (2 * ((p : ℝ) - 1)) + 2
      = ((1 / Real.sqrt 2) * 2) * ((p : ℝ) - 1) + 2 := by ring
    _ = 2 + Real.sqrt 2 * ((p : ℝ) - 1) := by rw [hsq2]; ring

/-- Odd-order GFB reference value: for odd $n \ge 3$, $\operatorname{gfbRef}(n) = 2 + \frac{n - 3}{\sqrt{2}}$. -/
theorem gfbRef_odd {n : ℕ} (hn_odd : n % 2 = 1) (hn3 : 3 ≤ n) :
    gfbRef n = 2 + ((n : ℝ) - 3) / Real.sqrt 2 := by
  unfold gfbRef
  rw [if_pos hn_odd, randicEnergy_sunGraph (by omega)]
  have hp_eq : 2 * ((n - 1) / 2) + 1 = n := by omega
  have hp_r : (((n - 1) / 2 : ℕ) : ℝ) = ((n : ℝ) - 1) / 2 := by
    have hnat : (n : ℝ) = 2 * (((n - 1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hp_eq.symm
    linarith
  rw [hp_r]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [add_right_inj, eq_div_iff hpos]
  calc Real.sqrt 2 * (((n : ℝ) - 1) / 2 - 1) * Real.sqrt 2
      = (Real.sqrt 2 * Real.sqrt 2) * (((n : ℝ) - 3) / 2) := by ring
    _ = (n : ℝ) - 3 := by rw [hsq]; ring

/-! ## 5. Named Clause Constructors and Vertex Degrees of `subdividedDoubleSunGraph p q L` -/

lemma sdsDirAdj_c1 {p q L a b : ℕ} (ha : a = 0) (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * p) (hbo : b % 2 = 1) :
    sdsDirAdj p q L a b := Or.inl ⟨ha, hb1, hb2, hbo⟩

lemma sdsDirAdj_c2 {p q L a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * p) (hao : a % 2 = 1) (hb : b = a + 1) :
    sdsDirAdj p q L a b := Or.inr (Or.inl ⟨ha1, ha2, hao, hb⟩)

lemma sdsDirAdj_c3 {p q L a b : ℕ} (ha : a = 2 * p + 1) (hb1 : 2 * p + 2 ≤ b)
    (hb2 : b ≤ 2 * p + 1 + 2 * q) (hbo : (b - (2 * p + 1)) % 2 = 1) :
    sdsDirAdj p q L a b := Or.inr (Or.inr (Or.inl ⟨ha, hb1, hb2, hbo⟩))

lemma sdsDirAdj_c4 {p q L a b : ℕ} (ha1 : 2 * p + 2 ≤ a) (ha2 : a ≤ 2 * p + 1 + 2 * q)
    (hao : (a - (2 * p + 1)) % 2 = 1) (hb : b = a + 1) :
    sdsDirAdj p q L a b := Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, ha2, hao, hb⟩)))

lemma sdsDirAdj_c5 {p q L a b : ℕ} (hL : L = 0) (ha : a = 0) (hb : b = 2 * p + 1) :
    sdsDirAdj p q L a b := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hL, ha, hb⟩))))

lemma sdsDirAdj_c6 {p q L a b : ℕ} (hL : 1 ≤ L) (ha : a = 0) (hb : b = 2 * (p + q + 1)) :
    sdsDirAdj p q L a b := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hL, ha, hb⟩)))))

lemma sdsDirAdj_c7 {p q L a b : ℕ} (hL : 1 ≤ L) (ha1 : 2 * (p + q + 1) ≤ a)
    (ha2 : a + 1 < 2 * (p + q + 1) + L) (hb : b = a + 1) :
    sdsDirAdj p q L a b := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hL, ha1, ha2, hb⟩))))))

lemma sdsDirAdj_c8 {p q L a b : ℕ} (hL : 1 ≤ L) (ha : a + 1 = 2 * (p + q + 1) + L) (hb : b = 2 * p + 1) :
    sdsDirAdj p q L a b := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hL, ha, hb⟩))))))

lemma sds_degree_hub1 (p q L : ℕ) :
    (subdividedDoubleSunGraph p q L).degree ⟨0, by omega⟩ = p + 1 := by
  rw [← (subdividedDoubleSunGraph p q L).card_neighborFinset_eq_degree]
  let mids : Finset (Fin (2 * (p + q + 1) + L)) :=
    Finset.univ.filter (fun v => 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 0)
  by_cases hL : L = 0
  · let c_end : Fin (2 * (p + q + 1) + L) := ⟨2 * p + 1, by omega⟩
    have hnot_mem : c_end ∉ mids := by
      simp only [mids, c_end, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hset : (subdividedDoubleSunGraph p q L).neighborFinset ⟨0, by omega⟩ =
        insert c_end mids := by
      ext v; have hv_lt := v.2
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, mids, c_end]
      change (sdsDirAdj p q L 0 v.val ∨ sdsDirAdj p q L v.val 0) ↔ _
      constructor
      · unfold sdsDirAdj; dsimp only
        rintro ((h|h|h|h|h|h|h|h) | (h|h|h|h|h|h|h|h))
        · rcases h with ⟨_, hv1, hv2, hvo⟩; exact Or.inr ⟨hv1, by omega, by omega⟩
        all_goals omega
      · rintro (h | ⟨hv1, hv2, hve⟩)
        · exact Or.inl (sdsDirAdj_c5 hL rfl h)
        · exact Or.inl (sdsDirAdj_c1 rfl hv1 (by omega) (by omega))
    rw [hset, Finset.card_insert_of_not_mem hnot_mem, card_parity_interval (by omega) (by norm_num)]
  · let c_end : Fin (2 * (p + q + 1) + L) := ⟨2 * (p + q + 1), by omega⟩
    have hnot_mem : c_end ∉ mids := by
      simp only [mids, c_end, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hset : (subdividedDoubleSunGraph p q L).neighborFinset ⟨0, by omega⟩ =
        insert c_end mids := by
      ext v; have hv_lt := v.2
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, mids, c_end]
      change (sdsDirAdj p q L 0 v.val ∨ sdsDirAdj p q L v.val 0) ↔ _
      constructor
      · unfold sdsDirAdj; dsimp only
        rintro ((h|h|h|h|h|h|h|h) | (h|h|h|h|h|h|h|h))
        · rcases h with ⟨_, hv1, hv2, hvo⟩; exact Or.inr ⟨hv1, by omega, by omega⟩
        all_goals omega
      · rintro (h | ⟨hv1, hv2, hve⟩)
        · exact Or.inl (sdsDirAdj_c6 (by omega) rfl h)
        · exact Or.inl (sdsDirAdj_c1 rfl hv1 (by omega) (by omega))
    rw [hset, Finset.card_insert_of_not_mem hnot_mem, card_parity_interval (by omega) (by norm_num)]

lemma sds_degree_hub2 (p q L : ℕ) :
    (subdividedDoubleSunGraph p q L).degree ⟨2 * p + 1, by omega⟩ = q + 1 := by
  rw [← (subdividedDoubleSunGraph p q L).card_neighborFinset_eq_degree]
  let mids : Finset (Fin (2 * (p + q + 1) + L)) :=
    Finset.univ.filter (fun v =>
      2 * p + 2 ≤ v.val ∧ v.val < 2 * p + 2 + 2 * q ∧ (v.val - (2 * p + 2)) % 2 = 0)
  by_cases hL : L = 0
  · let c_end : Fin (2 * (p + q + 1) + L) := ⟨0, by omega⟩
    have hnot_mem : c_end ∉ mids := by
      simp only [mids, c_end, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hset : (subdividedDoubleSunGraph p q L).neighborFinset ⟨2 * p + 1, by omega⟩ =
        insert c_end mids := by
      ext v; have hv_lt := v.2
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, mids, c_end]
      change (sdsDirAdj p q L (2 * p + 1) v.val ∨ sdsDirAdj p q L v.val (2 * p + 1)) ↔ _
      constructor
      · unfold sdsDirAdj; dsimp only
        rintro ((h|h|h|h|h|h|h|h) | (h|h|h|h|h|h|h|h))
        · omega
        · omega
        · rcases h with ⟨_, hv1, hv2, hvo⟩
          have : v.val - (2 * p + 1) = (v.val - (2 * p + 2)) + 1 := by omega
          exact Or.inr ⟨hv1, by omega, by omega⟩
        all_goals omega
      · rintro (h | ⟨hv1, hv2, hve⟩)
        · exact Or.inr (sdsDirAdj_c5 hL h rfl)
        · have : v.val - (2 * p + 1) = (v.val - (2 * p + 2)) + 1 := by omega
          exact Or.inl (sdsDirAdj_c3 rfl hv1 (by omega) (by omega))
    rw [hset, Finset.card_insert_of_not_mem hnot_mem, card_parity_interval (by omega) (by norm_num)]
  · let c_end : Fin (2 * (p + q + 1) + L) := ⟨2 * (p + q + 1) + L - 1, by omega⟩
    have hnot_mem : c_end ∉ mids := by
      simp only [mids, c_end, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hset : (subdividedDoubleSunGraph p q L).neighborFinset ⟨2 * p + 1, by omega⟩ =
        insert c_end mids := by
      ext v; have hv_lt := v.2
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, mids, c_end]
      change (sdsDirAdj p q L (2 * p + 1) v.val ∨ sdsDirAdj p q L v.val (2 * p + 1)) ↔ _
      constructor
      · unfold sdsDirAdj; dsimp only
        rintro ((h|h|h|h|h|h|h|h) | (h|h|h|h|h|h|h|h))
        · omega
        · omega
        · rcases h with ⟨_, hv1, hv2, hvo⟩
          have : v.val - (2 * p + 1) = (v.val - (2 * p + 2)) + 1 := by omega
          exact Or.inr ⟨hv1, by omega, by omega⟩
        all_goals omega
      · rintro (h | ⟨hv1, hv2, hve⟩)
        · exact Or.inr (sdsDirAdj_c8 (by omega) (by omega) rfl)
        · have : v.val - (2 * p + 1) = (v.val - (2 * p + 2)) + 1 := by omega
          exact Or.inl (sdsDirAdj_c3 rfl hv1 (by omega) (by omega))
    rw [hset, Finset.card_insert_of_not_mem hnot_mem, card_parity_interval (by omega) (by norm_num)]

lemma sds_degree_mid1 {p q L : ℕ} (v : Fin (2 * (p + q + 1) + L))
    (hv : 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 0) :
    (subdividedDoubleSunGraph p q L).degree v = 2 := by
  have hv_odd : v.val % 2 = 1 := by omega
  rw [← (subdividedDoubleSunGraph p q L).card_neighborFinset_eq_degree]
  let u0 : Fin (2 * (p + q + 1) + L) := ⟨0, by omega⟩
  let ul : Fin (2 * (p + q + 1) + L) := ⟨v.val + 1, by omega⟩
  have hne : u0 ≠ ul := by intro h; have := congr_arg Fin.val h; dsimp [u0, ul] at this; omega
  have hset : (subdividedDoubleSunGraph p q L).neighborFinset v = {u0, ul} := by
    ext x; have hx_lt := x.2
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, u0, ul]
    change (sdsDirAdj p q L v.val x.val ∨ sdsDirAdj p q L x.val v.val) ↔ _
    constructor
    · unfold sdsDirAdj; dsimp only
      rintro ((h|h|h|h|h|h|h|h) | (h|h|h|h|h|h|h|h)) <;> omega
    · rintro (hx | hx)
      · exact Or.inr (sdsDirAdj_c1 hx hv.1 (by omega) hv_odd)
      · exact Or.inl (sdsDirAdj_c2 hv.1 (by omega) hv_odd hx)
  rw [hset, Finset.card_pair hne]

lemma sds_degree_leaf1 {p q L : ℕ} (v : Fin (2 * (p + q + 1) + L))
    (hv : 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 1) :
    (subdividedDoubleSunGraph p q L).degree v = 1 := by
  have hv_ev : v.val % 2 = 0 := by omega
  have hv_ge2 : 2 ≤ v.val := by omega
  rw [← (subdividedDoubleSunGraph p q L).card_neighborFinset_eq_degree]
  let um : Fin (2 * (p + q + 1) + L) := ⟨v.val - 1, by omega⟩
  have hset : (subdividedDoubleSunGraph p q L).neighborFinset v = {um} := by
    ext x; have hx_lt := x.2
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_singleton, Fin.ext_iff, um]
    change (sdsDirAdj p q L v.val x.val ∨ sdsDirAdj p q L x.val v.val) ↔ _
    constructor
    · unfold sdsDirAdj; dsimp only
      rintro ((h|h|h|h|h|h|h|h) | (h|h|h|h|h|h|h|h)) <;> omega
    · intro hx
      exact Or.inr (sdsDirAdj_c2 (by omega) (by omega) (by omega) (by omega))
  rw [hset, Finset.card_singleton]

lemma sds_degree_mid2 {p q L : ℕ} (v : Fin (2 * (p + q + 1) + L))
    (hv : 2 * p + 2 ≤ v.val ∧ v.val < 2 * p + 2 + 2 * q ∧ (v.val - (2 * p + 2)) % 2 = 0) :
    (subdividedDoubleSunGraph p q L).degree v = 2 := by
  have hv_odd : (v.val - (2 * p + 1)) % 2 = 1 := by
    have : v.val - (2 * p + 1) = (v.val - (2 * p + 2)) + 1 := by omega
    omega
  rw [← (subdividedDoubleSunGraph p q L).card_neighborFinset_eq_degree]
  let uw : Fin (2 * (p + q + 1) + L) := ⟨2 * p + 1, by omega⟩
  let ul : Fin (2 * (p + q + 1) + L) := ⟨v.val + 1, by omega⟩
  have hne : uw ≠ ul := by intro h; have := congr_arg Fin.val h; dsimp [uw, ul] at this; omega
  have hset : (subdividedDoubleSunGraph p q L).neighborFinset v = {uw, ul} := by
    ext x; have hx_lt := x.2
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, uw, ul]
    change (sdsDirAdj p q L v.val x.val ∨ sdsDirAdj p q L x.val v.val) ↔ _
    constructor
    · unfold sdsDirAdj; dsimp only
      rintro ((h|h|h|h|h|h|h|h) | (h|h|h|h|h|h|h|h)) <;> omega
    · rintro (hx | hx)
      · exact Or.inr (sdsDirAdj_c3 hx hv.1 (by omega) hv_odd)
      · exact Or.inl (sdsDirAdj_c4 hv.1 (by omega) hv_odd hx)
  rw [hset, Finset.card_pair hne]

lemma sds_degree_leaf2 {p q L : ℕ} (v : Fin (2 * (p + q + 1) + L))
    (hv : 2 * p + 2 ≤ v.val ∧ v.val < 2 * p + 2 + 2 * q ∧ (v.val - (2 * p + 2)) % 2 = 1) :
    (subdividedDoubleSunGraph p q L).degree v = 1 := by
  have hv_ev : (v.val - (2 * p + 1)) % 2 = 0 := by
    have : v.val - (2 * p + 1) = (v.val - (2 * p + 2)) + 1 := by omega
    omega
  have hv_ge : 2 * p + 3 ≤ v.val := by omega
  rw [← (subdividedDoubleSunGraph p q L).card_neighborFinset_eq_degree]
  let um : Fin (2 * (p + q + 1) + L) := ⟨v.val - 1, by omega⟩
  have hset : (subdividedDoubleSunGraph p q L).neighborFinset v = {um} := by
    ext x; have hx_lt := x.2
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_singleton, Fin.ext_iff, um]
    change (sdsDirAdj p q L v.val x.val ∨ sdsDirAdj p q L x.val v.val) ↔ _
    constructor
    · unfold sdsDirAdj; dsimp only
      rintro ((h|h|h|h|h|h|h|h) | (h|h|h|h|h|h|h|h)) <;> omega
    · intro hx
      have : x.val - (2 * p + 1) + 1 = v.val - (2 * p + 1) := by omega
      exact Or.inr (sdsDirAdj_c4 (by omega) (by omega) (by omega) (by omega))
  rw [hset, Finset.card_singleton]

lemma sds_degree_subdiv {p q L : ℕ} (v : Fin (2 * (p + q + 1) + L))
    (hv : 2 * (p + q + 1) ≤ v.val) :
    (subdividedDoubleSunGraph p q L).degree v = 2 := by
  have hv_lt := v.2
  have hL1 : 1 ≤ L := by omega
  rw [← (subdividedDoubleSunGraph p q L).card_neighborFinset_eq_degree]
  by_cases hvL : v.val = 2 * (p + q + 1) <;> by_cases hvR : v.val + 1 = 2 * (p + q + 1) + L
  · let uL : Fin (2 * (p + q + 1) + L) := ⟨0, by omega⟩
    let uR : Fin (2 * (p + q + 1) + L) := ⟨2 * p + 1, by omega⟩
    have hne : uL ≠ uR := by intro h; have := congr_arg Fin.val h; dsimp [uL, uR] at this; omega
    have hset : (subdividedDoubleSunGraph p q L).neighborFinset v = {uL, uR} := by
      ext x; have hx_lt := x.2
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, uL, uR]
      change (sdsDirAdj p q L v.val x.val ∨ sdsDirAdj p q L x.val v.val) ↔ _
      constructor
      · unfold sdsDirAdj; dsimp only
        rintro ((h|h|h|h|h|h|h|h) | (h|h|h|h|h|h|h|h)) <;> omega
      · rintro (hx | hx)
        · exact Or.inr (sdsDirAdj_c6 hL1 hx hvL)
        · exact Or.inl (sdsDirAdj_c8 hL1 hvR hx)
    rw [hset, Finset.card_pair hne]
  · let uL : Fin (2 * (p + q + 1) + L) := ⟨0, by omega⟩
    let uR : Fin (2 * (p + q + 1) + L) := ⟨v.val + 1, by omega⟩
    have hne : uL ≠ uR := by intro h; have := congr_arg Fin.val h; dsimp [uL, uR] at this; omega
    have hset : (subdividedDoubleSunGraph p q L).neighborFinset v = {uL, uR} := by
      ext x; have hx_lt := x.2
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, uL, uR]
      change (sdsDirAdj p q L v.val x.val ∨ sdsDirAdj p q L x.val v.val) ↔ _
      constructor
      · unfold sdsDirAdj; dsimp only
        rintro ((h|h|h|h|h|h|h|h) | (h|h|h|h|h|h|h|h)) <;> omega
      · rintro (hx | hx)
        · exact Or.inr (sdsDirAdj_c6 hL1 hx hvL)
        · exact Or.inl (sdsDirAdj_c7 hL1 hv (by omega) hx)
    rw [hset, Finset.card_pair hne]
  · let uL : Fin (2 * (p + q + 1) + L) := ⟨v.val - 1, by omega⟩
    let uR : Fin (2 * (p + q + 1) + L) := ⟨2 * p + 1, by omega⟩
    have hne : uL ≠ uR := by intro h; have := congr_arg Fin.val h; dsimp [uL, uR] at this; omega
    have hset : (subdividedDoubleSunGraph p q L).neighborFinset v = {uL, uR} := by
      ext x; have hx_lt := x.2
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, uL, uR]
      change (sdsDirAdj p q L v.val x.val ∨ sdsDirAdj p q L x.val v.val) ↔ _
      constructor
      · unfold sdsDirAdj; dsimp only
        rintro ((h|h|h|h|h|h|h|h) | (h|h|h|h|h|h|h|h)) <;> omega
      · rintro (hx | hx)
        · exact Or.inr (sdsDirAdj_c7 hL1 (by omega) (by omega) (by omega))
        · exact Or.inl (sdsDirAdj_c8 hL1 hvR hx)
    rw [hset, Finset.card_pair hne]
  · let uL : Fin (2 * (p + q + 1) + L) := ⟨v.val - 1, by omega⟩
    let uR : Fin (2 * (p + q + 1) + L) := ⟨v.val + 1, by omega⟩
    have hne : uL ≠ uR := by intro h; have := congr_arg Fin.val h; dsimp [uL, uR] at this; omega
    have hset : (subdividedDoubleSunGraph p q L).neighborFinset v = {uL, uR} := by
      ext x; have hx_lt := x.2
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, uL, uR]
      change (sdsDirAdj p q L v.val x.val ∨ sdsDirAdj p q L x.val v.val) ↔ _
      constructor
      · unfold sdsDirAdj; dsimp only
        rintro ((h|h|h|h|h|h|h|h) | (h|h|h|h|h|h|h|h)) <;> omega
      · rintro (hx | hx)
        · exact Or.inr (sdsDirAdj_c7 hL1 (by omega) (by omega) (by omega))
        · exact Or.inl (sdsDirAdj_c7 hL1 hv (by omega) hx)
    rw [hset, Finset.card_pair hne]

end RandicEnergy
