import RandicEnergy.P2Peel

/-!
# Theorem 2.3: Exact Closed-Form Formulas for $DS_{p,q}$ and $DS_{p,q}^{(1)}$

This module completes the formalization of **Theorem 2.3 (`thm:DS_exact`)** of the paper:
1. Exact Randić energy of $P_4$ and $DS_{0, 1}$: $\operatorname{RE}(P_4) = \operatorname{RE}(DS_{0,1}) = 3$.
2. Reusable two-hub $P_2$-branch quotient reduction `randicEnergy_of_two_p2_quotient`.
3. **Theorem 2.3(a)**:
   - Exact closed-form formula `randicEnergy_doubleSunGraph` for $p, q \ge 1$;
   - Strict comparison `dsRad_lt_of_sq_diff_gt` and unique maximization for fixed even $n \ge 6$
     if and only if $|p - q| \le 1$;
   - Strict lower bound `gfbRef_even_gt`: $\operatorname{gfbRef}(n) > 4 + \frac{n - 6}{\sqrt{2}}$
     for all even $n \ge 4$, and unified `gfbRef_gt_floor` for all $n \ge 4$.
4. **Theorem 2.3(b)**:
   - Exact closed-form formula `randicEnergy_subdividedDoubleSun_one` for $DS_{p,q}^{(1)}$ ($p, q \ge 1$);
   - Strict inequality `randicEnergy_subdividedDoubleSun_one_lt`:
     $\operatorname{RE}(DS_{p,q}^{(1)}) < \operatorname{RE}(S_{p+q+1}) = \operatorname{gfbRef}(2(p+q)+3)$.
-/

namespace RandicEnergy

open scoped Matrix BigOperators

/-! ## 1. Base Case $n = 4$: $\operatorname{RE}(P_4) = \operatorname{RE}(DS_{0,1}) = 3$ -/

theorem randicEnergy_pathGraph_four : randicEnergy (pathGraph 4) = 3 := by
  rw [randicEnergy_pathGraph (by norm_num)]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => |Real.cos ((k : ℝ) * Real.pi / ((4 - 1 : ℕ) : ℝ))|)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h3 : ((4 - 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [h3]
  simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, abs_one,
    Nat.cast_one, one_mul, Nat.cast_ofNat]
  have hc1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hc2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hc3 : Real.cos (3 * Real.pi / 3) = -1 := by
    have : 3 * Real.pi / 3 = Real.pi := by ring
    rw [this, Real.cos_pi]
  simp only [hc1, hc2, hc3, abs_neg, abs_one]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

private lemma fin4_val_three : (3 : Fin 4).val = 3 := rfl

def doubleSun_zero_one_iso : doubleSunGraph 0 1 ≃g pathGraph 4 where
  toEquiv := Equiv.refl (Fin 4)
  map_rel_iff' := by decide

theorem randicEnergy_doubleSun_zero_one : randicEnergy (doubleSunGraph 0 1) = 3 :=
  (randicEnergy_iso doubleSun_zero_one_iso).trans randicEnergy_pathGraph_four

theorem gfbRef_four : gfbRef 4 = 3 := by
  unfold gfbRef
  norm_num
  exact randicEnergy_doubleSun_zero_one

/-! ## 2. Reusable Two-Group $P_2$-Branch Peeling Lemma -/

theorem randicEnergy_of_two_p2_quotient {n p q : ℕ} {k : Type*} [Fintype k] [DecidableEq k]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hfit : 2 * p + 2 + 2 * q ≤ n)
    (Q : Matrix (Fin n) k ℝ) (hQTQ : Qᵀ * Q = 1)
    (hPQ1 : p2AntiProj n 1 p * Q = 0)
    (hPQ2 : p2AntiProj n (2 * p + 2) q * Q = 0)
    (Mq : Matrix k k ℝ) (hMq : Mq.IsSymm)
    (hR : randicMatrix G =
      p2BranchAnti n 1 p + p2BranchAnti n (2 * p + 2) q + Q * Mq * Qᵀ) :
    randicEnergy G = Real.sqrt 2 * ((p : ℝ) + (q : ℝ) - 2) + nuclearNorm Mq := by
  rw [randicEnergy_eq_trace_sqrt_sq]
  let P1 := p2AntiProj n 1 p
  let P2 := p2AntiProj n (2 * p + 2) q
  let P := P1 + P2
  let B1 := p2BranchAnti n 1 p
  let B2 := p2BranchAnti n (2 * p + 2) q
  let Bq := Mqᴴ * Mq
  have hBq_psd : Bq.PosSemidef := posSemidef_conjTranspose_mul_self_real Mq
  have hfit1 : 1 + 2 * p ≤ n := by omega
  have hP12 : P1 * P2 = 0 := p2AntiProj_mul_of_disjoint (Or.inl (by omega))
  have hP21 : P2 * P1 = 0 := p2AntiProj_mul_of_disjoint (Or.inr (by omega))
  have hP_symm : P.IsSymm := (p2AntiProj_isSymm n 1 p).add (p2AntiProj_isSymm n (2 * p + 2) q)
  have hP_idem : P * P = P := by
    dsimp only [P, P1, P2]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      p2AntiProj_idem hfit1, p2AntiProj_idem hfit, hP12, hP21]
    simp
  have hPQ : P * Q = 0 := by
    dsimp only [P]; rw [Matrix.add_mul, hPQ1, hPQ2, add_zero]
  have hB12 : B1 * B2 = 0 := p2BranchAnti_mul_of_disjoint hfit1 hfit (Or.inl (by omega))
  have hB21 : B2 * B1 = 0 := p2BranchAnti_mul_of_disjoint hfit hfit1 (Or.inr (by omega))
  have hB1Q : B1 * Q = 0 := p2BranchAnti_mul_eq_zero hfit1 hPQ1
  have hB2Q : B2 * Q = 0 := p2BranchAnti_mul_eq_zero hfit hPQ2
  have hQTB1 : Qᵀ * B1 = 0 := by
    have := congr_arg Matrix.transpose hB1Q
    simpa [B1, Matrix.transpose_mul, (p2BranchAnti_isSymm (n := n) (offset := 1) (p := p) hfit1).eq] using this
  have hQTB2 : Qᵀ * B2 = 0 := by
    have := congr_arg Matrix.transpose hB2Q
    simpa [B2, Matrix.transpose_mul, (p2BranchAnti_isSymm (n := n) (offset := 2 * p + 2) (p := q) hfit).eq] using this
  have hR2 : (randicMatrix G) ^ 2 = ((1 / Real.sqrt 2) ^ 2) • P + Q * Bq * Qᵀ := by
    let BA := B1 + B2
    have hBA_sq : BA * BA = ((1 / Real.sqrt 2) ^ 2) • P := by
      dsimp only [BA, B1, B2, P, P1, P2]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        p2BranchAnti_sq hfit1, p2BranchAnti_sq hfit, hB12, hB21, smul_add]
      simp
    have hBA_Q : BA * (Q * Mq * Qᵀ) = 0 := by
      dsimp only [BA]
      have h1 : B1 * (Q * Mq * Qᵀ) = (B1 * Q) * Mq * Qᵀ := by simp only [Matrix.mul_assoc]
      have h2 : B2 * (Q * Mq * Qᵀ) = (B2 * Q) * Mq * Qᵀ := by simp only [Matrix.mul_assoc]
      rw [Matrix.add_mul, h1, h2, hB1Q, hB2Q]; simp
    have hQ_BA : (Q * Mq * Qᵀ) * BA = 0 := by
      dsimp only [BA]
      have h1 : (Q * Mq * Qᵀ) * B1 = Q * Mq * (Qᵀ * B1) := by simp only [Matrix.mul_assoc]
      have h2 : (Q * Mq * Qᵀ) * B2 = Q * Mq * (Qᵀ * B2) := by simp only [Matrix.mul_assoc]
      rw [Matrix.mul_add, h1, h2, hQTB1, hQTB2]; simp
    have hQQ : (Q * Mq * Qᵀ) * (Q * Mq * Qᵀ) = Q * Bq * Qᵀ := by
      calc (Q * Mq * Qᵀ) * (Q * Mq * Qᵀ)
          = Q * (Mq * (Qᵀ * Q) * Mq) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (Mq * Mq) * Qᵀ := by rw [hQTQ, Matrix.mul_one]
        _ = Q * Bq * Qᵀ := by simp [Bq, real_conjTranspose_eq_transpose, hMq.eq]
    have hR_BA : randicMatrix G = BA + Q * Mq * Qᵀ := hR
    calc (randicMatrix G) ^ 2 = (BA + Q * Mq * Qᵀ) * (BA + Q * Mq * Qᵀ) := by rw [sq, hR_BA]
      _ = BA * BA + BA * (Q * Mq * Qᵀ) +
          ((Q * Mq * Qᵀ) * BA + (Q * Mq * Qᵀ) * (Q * Mq * Qᵀ)) := by
            rw [Matrix.add_mul BA (Q * Mq * Qᵀ) (BA + Q * Mq * Qᵀ),
              Matrix.mul_add BA BA (Q * Mq * Qᵀ),
              Matrix.mul_add (Q * Mq * Qᵀ) BA (Q * Mq * Qᵀ)]
      _ = ((1 / Real.sqrt 2) ^ 2) • P + Q * Bq * Qᵀ := by
            rw [hBA_sq, hBA_Q, hQ_BA, hQQ]; simp
  rw [trace_psdSqrt_peel_idempotent (randicMatrix_sq_posSemidef G)
    P hP_symm hP_idem Q hQTQ hPQ hBq_psd (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) hR2]
  have htrP : Matrix.trace P = 2 * ((p : ℝ) - 1) + 2 * ((q : ℝ) - 1) := by
    dsimp only [P]
    rw [Matrix.trace_add, p2AntiProj_trace hp hfit1, p2AntiProj_trace hq hfit]
  rw [htrP]
  have hsq2 : (1 / Real.sqrt 2) * 2 = Real.sqrt 2 := by
    have hpos : (0 : ℝ) < Real.sqrt 2 := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_eq_iff hpos.ne', Real.mul_self_sqrt (by norm_num)]
  have hlin : (1 / Real.sqrt 2) * (2 * ((p : ℝ) - 1) + 2 * ((q : ℝ) - 1)) =
      Real.sqrt 2 * ((p : ℝ) + (q : ℝ) - 2) := by
    calc (1 / Real.sqrt 2) * (2 * ((p : ℝ) - 1) + 2 * ((q : ℝ) - 1))
        = ((1 / Real.sqrt 2) * 2) * ((p : ℝ) + (q : ℝ) - 2) := by ring
      _ = Real.sqrt 2 * ((p : ℝ) + (q : ℝ) - 2) := by rw [hsq2]
  rw [hlin]
  rfl

/-! ## 3. Proof of Theorem 2.3(a): Exact Formula and Uniqueness for $DS_{p,q}$ -/

/-- Radical expression inside Equation (2.1) for $DS_{p,q}$:
    $\operatorname{dsRad}(p,q) = 1 + ab - \frac{1}{2}(\sqrt{a} - \sqrt{b})^2$. -/
noncomputable def dsRad (p q : ℕ) : ℝ :=
  let a := 1 / ((p : ℝ) + 1)
  let b := 1 / ((q : ℝ) + 1)
  1 + a * b - (1 / 2) * (Real.sqrt a - Real.sqrt b) ^ 2

private lemma randicMatrix_doubleSun_apply {p q : ℕ} (_hp : 1 ≤ p) (hq : 1 ≤ q)
    (i j : Fin (2 * (p + q + 1))) :
    let w2 := 2 * p + 1
    randicMatrix (doubleSunGraph p q) i j =
      if (i.val = 0 ∧ 1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) ∨
         (j.val = 0 ∧ 1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0) then
        1 / Real.sqrt (2 * ((p : ℝ) + 1))
      else if (1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ j.val = i.val + 1) ∨
              (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ i.val = j.val + 1) then
        1 / Real.sqrt 2
      else if (i.val = 0 ∧ j.val = w2) ∨ (j.val = 0 ∧ i.val = w2) then
        1 / Real.sqrt (((p : ℝ) + 1) * ((q : ℝ) + 1))
      else if (i.val = w2 ∧ 2 * p + 2 ≤ j.val ∧ j.val < 2 * p + 2 + 2 * q ∧ (j.val - (2 * p + 2)) % 2 = 0) ∨
              (j.val = w2 ∧ 2 * p + 2 ≤ i.val ∧ i.val < 2 * p + 2 + 2 * q ∧ (i.val - (2 * p + 2)) % 2 = 0) then
        1 / Real.sqrt (2 * ((q : ℝ) + 1))
      else if (2 * p + 2 ≤ i.val ∧ i.val < 2 * p + 2 + 2 * q ∧ (i.val - (2 * p + 2)) % 2 = 0 ∧ j.val = i.val + 1) ∨
              (2 * p + 2 ≤ j.val ∧ j.val < 2 * p + 2 + 2 * q ∧ (j.val - (2 * p + 2)) % 2 = 0 ∧ i.val = j.val + 1) then
        1 / Real.sqrt 2
      else 0 := by
  dsimp only
  have hi_lt := i.2; have hj_lt := j.2
  unfold randicMatrix
  by_cases c1 : (i.val = 0 ∧ 1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) ∨
      (j.val = 0 ∧ 1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0)
  · have hadj : (doubleSunGraph p q).Adj i j := by
      change sdsDirAdj p q 0 i.val j.val ∨ sdsDirAdj p q 0 j.val i.val
      rcases c1 with ⟨hi0, hj1, hj2, hjp⟩ | ⟨hj0, hi1, hi2, hip⟩
      · exact Or.inl (sdsDirAdj_c1 hi0 hj1 (by omega) (by omega))
      · exact Or.inr (sdsDirAdj_c1 hj0 hi1 (by omega) (by omega))
    rw [if_pos hadj, if_pos c1]
    rcases c1 with ⟨hi0, hj1, hj2, hj_par⟩ | ⟨hj0, hi1, hi2, hi_par⟩
    · have hdi : (doubleSunGraph p q).degree i = p + 1 := by
        have heq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [heq]; exact sds_degree_hub1 p q 0
      have hdj : (doubleSunGraph p q).degree j = 2 :=
        sds_degree_mid1 (p := p) (q := q) (L := 0) j ⟨hj1, hj2, hj_par⟩
      rw [hdi, hdj]; congr 2; push_cast; ring
    · have hdj : (doubleSunGraph p q).degree j = p + 1 := by
        have heq : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [heq]; exact sds_degree_hub1 p q 0
      have hdi : (doubleSunGraph p q).degree i = 2 :=
        sds_degree_mid1 (p := p) (q := q) (L := 0) i ⟨hi1, hi2, hi_par⟩
      rw [hdi, hdj]; congr 2; push_cast; rfl
  · rw [if_neg c1]
    by_cases c2 : (1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ j.val = i.val + 1) ∨
        (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ i.val = j.val + 1)
    · have hadj : (doubleSunGraph p q).Adj i j := by
        change sdsDirAdj p q 0 i.val j.val ∨ sdsDirAdj p q 0 j.val i.val
        rcases c2 with ⟨hi1, hi2, hip, hjeq⟩ | ⟨hj1, hj2, hjp, hieq⟩
        · exact Or.inl (sdsDirAdj_c2 hi1 (by omega) (by omega) hjeq)
        · exact Or.inr (sdsDirAdj_c2 hj1 (by omega) (by omega) hieq)
      rw [if_pos hadj, if_pos c2]
      rcases c2 with ⟨hi1, hi2, hip, hjeq⟩ | ⟨hj1, hj2, hjp, hieq⟩
      · rw [sds_degree_mid1 (p := p) (q := q) (L := 0) i ⟨hi1, hi2, hip⟩,
            sds_degree_leaf1 (p := p) (q := q) (L := 0) j ⟨by omega, by omega, by omega⟩]
        norm_num
      · rw [sds_degree_leaf1 (p := p) (q := q) (L := 0) i ⟨by omega, by omega, by omega⟩,
            sds_degree_mid1 (p := p) (q := q) (L := 0) j ⟨hj1, hj2, hjp⟩]
        norm_num
    · rw [if_neg c2]
      by_cases c3 : (i.val = 0 ∧ j.val = 2 * p + 1) ∨ (j.val = 0 ∧ i.val = 2 * p + 1)
      · have hadj : (doubleSunGraph p q).Adj i j := by
          change sdsDirAdj p q 0 i.val j.val ∨ sdsDirAdj p q 0 j.val i.val
          rcases c3 with ⟨hi0, hjw⟩ | ⟨hj0, hiw⟩
          · exact Or.inl (sdsDirAdj_c5 rfl hi0 hjw)
          · exact Or.inr (sdsDirAdj_c5 rfl hj0 hiw)
        rw [if_pos hadj, if_pos c3]
        rcases c3 with ⟨hi0, hjw⟩ | ⟨hj0, hiw⟩
        · have hdi : (doubleSunGraph p q).degree i = p + 1 := by
            have heq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [heq]; exact sds_degree_hub1 p q 0
          have hdj : (doubleSunGraph p q).degree j = q + 1 := by
            have heq : j = ⟨2 * p + 1, by omega⟩ := Fin.ext hjw; rw [heq]; exact sds_degree_hub2 p q 0
          rw [hdi, hdj]; congr 2; push_cast; rfl
        · have hdj : (doubleSunGraph p q).degree j = p + 1 := by
            have heq : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [heq]; exact sds_degree_hub1 p q 0
          have hdi : (doubleSunGraph p q).degree i = q + 1 := by
            have heq : i = ⟨2 * p + 1, by omega⟩ := Fin.ext hiw; rw [heq]; exact sds_degree_hub2 p q 0
          rw [hdi, hdj]; congr 2; push_cast; ring
      · rw [if_neg c3]
        by_cases c4 : (i.val = 2 * p + 1 ∧ 2 * p + 2 ≤ j.val ∧ j.val < 2 * p + 2 + 2 * q ∧ (j.val - (2 * p + 2)) % 2 = 0) ∨
            (j.val = 2 * p + 1 ∧ 2 * p + 2 ≤ i.val ∧ i.val < 2 * p + 2 + 2 * q ∧ (i.val - (2 * p + 2)) % 2 = 0)
        · have hadj : (doubleSunGraph p q).Adj i j := by
            change sdsDirAdj p q 0 i.val j.val ∨ sdsDirAdj p q 0 j.val i.val
            rcases c4 with ⟨hiw, hj1, hj2, hjp⟩ | ⟨hjw, hi1, hi2, hip⟩
            · have : j.val - (2 * p + 1) = (j.val - (2 * p + 2)) + 1 := by omega
              exact Or.inl (sdsDirAdj_c3 hiw hj1 (by omega) (by omega))
            · have : i.val - (2 * p + 1) = (i.val - (2 * p + 2)) + 1 := by omega
              exact Or.inr (sdsDirAdj_c3 hjw hi1 (by omega) (by omega))
          rw [if_pos hadj, if_pos c4]
          rcases c4 with ⟨hiw, hj1, hj2, hjp⟩ | ⟨hjw, hi1, hi2, hip⟩
          · have hdi : (doubleSunGraph p q).degree i = q + 1 := by
              have heq : i = ⟨2 * p + 1, by omega⟩ := Fin.ext hiw; rw [heq]; exact sds_degree_hub2 p q 0
            have hdj : (doubleSunGraph p q).degree j = 2 :=
              sds_degree_mid2 (p := p) (q := q) (L := 0) j ⟨hj1, hj2, hjp⟩
            rw [hdi, hdj]; congr 2; push_cast; ring
          · have hdj : (doubleSunGraph p q).degree j = q + 1 := by
              have heq : j = ⟨2 * p + 1, by omega⟩ := Fin.ext hjw; rw [heq]; exact sds_degree_hub2 p q 0
            have hdi : (doubleSunGraph p q).degree i = 2 :=
              sds_degree_mid2 (p := p) (q := q) (L := 0) i ⟨hi1, hi2, hip⟩
            rw [hdi, hdj]; congr 2; push_cast; rfl
        · rw [if_neg c4]
          by_cases c5 : (2 * p + 2 ≤ i.val ∧ i.val < 2 * p + 2 + 2 * q ∧ (i.val - (2 * p + 2)) % 2 = 0 ∧ j.val = i.val + 1) ∨
              (2 * p + 2 ≤ j.val ∧ j.val < 2 * p + 2 + 2 * q ∧ (j.val - (2 * p + 2)) % 2 = 0 ∧ i.val = j.val + 1)
          · have hadj : (doubleSunGraph p q).Adj i j := by
              change sdsDirAdj p q 0 i.val j.val ∨ sdsDirAdj p q 0 j.val i.val
              rcases c5 with ⟨hi1, hi2, hip, hjeq⟩ | ⟨hj1, hj2, hjp, hieq⟩
              · have : i.val - (2 * p + 1) = (i.val - (2 * p + 2)) + 1 := by omega
                exact Or.inl (sdsDirAdj_c4 hi1 (by omega) (by omega) hjeq)
              · have : j.val - (2 * p + 1) = (j.val - (2 * p + 2)) + 1 := by omega
                exact Or.inr (sdsDirAdj_c4 hj1 (by omega) (by omega) hieq)
            rw [if_pos hadj, if_pos c5]
            rcases c5 with ⟨hi1, hi2, hip, hjeq⟩ | ⟨hj1, hj2, hjp, hieq⟩
            · rw [sds_degree_mid2 (p := p) (q := q) (L := 0) i ⟨hi1, hi2, hip⟩,
                  sds_degree_leaf2 (p := p) (q := q) (L := 0) j ⟨by omega, by omega, by omega⟩]
              norm_num
            · rw [sds_degree_leaf2 (p := p) (q := q) (L := 0) i ⟨by omega, by omega, by omega⟩,
                  sds_degree_mid2 (p := p) (q := q) (L := 0) j ⟨hj1, hj2, hjp⟩]
              norm_num
          · have hnot : ¬(doubleSunGraph p q).Adj i j := by
              change ¬(sdsDirAdj p q 0 i.val j.val ∨ sdsDirAdj p q 0 j.val i.val)
              unfold sdsDirAdj; dsimp only
              rintro ((⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | h | h | h | h) |
                      (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | h | h | h | h))
              · exact c1 (Or.inl ⟨h1, h2, by omega, by omega⟩)
              · exact c2 (Or.inl ⟨h1, by omega, by omega, h4⟩)
              · have : j.val - (2 * p + 1) = (j.val - (2 * p + 2)) + 1 := by omega
                exact c4 (Or.inl ⟨h1, h2, by omega, by omega⟩)
              · have : i.val - (2 * p + 1) = (i.val - (2 * p + 2)) + 1 := by omega
                exact c5 (Or.inl ⟨h1, by omega, by omega, h4⟩)
              · exact c3 (Or.inl ⟨h.2.1, h.2.2⟩)
              · omega
              · omega
              · omega
              · exact c1 (Or.inr ⟨h1, h2, by omega, by omega⟩)
              · exact c2 (Or.inr ⟨h1, by omega, by omega, h4⟩)
              · have : i.val - (2 * p + 1) = (i.val - (2 * p + 2)) + 1 := by omega
                exact c4 (Or.inr ⟨h1, h2, by omega, by omega⟩)
              · have : j.val - (2 * p + 1) = (j.val - (2 * p + 2)) + 1 := by omega
                exact c5 (Or.inr ⟨h1, by omega, by omega, h4⟩)
              · exact c3 (Or.inr ⟨h.2.1, h.2.2⟩)
              · omega
              · omega
              · omega
            rw [if_neg hnot, if_neg c5]

set_option maxHeartbeats 800000 in
/-- **Theorem 2.3(a) (`randicEnergy_doubleSunGraph`)**:
    For all $p, q \ge 1$, with $a = \frac{1}{p+1}$ and $b = \frac{1}{q+1}$,
    $$\operatorname{RE}(DS_{p,q}) = 2\left(1 + \sqrt{1 + ab - \frac{1}{2}(\sqrt{a} - \sqrt{b})^2}\right) + \sqrt{2}(p + q - 2).$$ -/
theorem randicEnergy_doubleSunGraph {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    randicEnergy (doubleSunGraph p q) =
      2 * (1 + Real.sqrt (dsRad p q)) + Real.sqrt 2 * ((p : ℝ) + (q : ℝ) - 2) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hsp_ne : (1 / Real.sqrt p : ℝ) ≠ 0 := by positivity
  have hsq_ne : (1 / Real.sqrt q : ℝ) ≠ 0 := by positivity
  let n := 2 * (p + q + 1)
  have hfit : 2 * p + 2 + 2 * q ≤ n := by dsimp [n]; omega
  -- 6-column symmetric quotient basis Q6 : Fin n × (Fin 3 ⊕ Fin 3)
  -- Left (Fin 3): 0 = m₁, 1 = w₂ (2p+1), 2 = l₂
  -- Right (Fin 3): 0 = l₁, 1 = w₁ (0), 2 = m₂
  let Q6 : Matrix (Fin n) (Fin 3 ⊕ Fin 3) ℝ := fun v c =>
    Sum.elim
      (fun r =>
        if r.val = 0 then
          if 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 0 then 1 / Real.sqrt p else 0
        else if r.val = 1 then
          if v.val = 2 * p + 1 then 1 else 0
        else
          if 2 * p + 2 ≤ v.val ∧ v.val < 2 * p + 2 + 2 * q ∧ (v.val - (2 * p + 2)) % 2 = 1
          then 1 / Real.sqrt q else 0)
      (fun r =>
        if r.val = 0 then
          if 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 1 then 1 / Real.sqrt p else 0
        else if r.val = 1 then
          if v.val = 0 then 1 else 0
        else
          if 2 * p + 2 ≤ v.val ∧ v.val < 2 * p + 2 + 2 * q ∧ (v.val - (2 * p + 2)) % 2 = 0
          then 1 / Real.sqrt q else 0) c
  have hQTQ : Q6ᵀ * Q6 = 1 := by
    apply orthonormal_of_disjoint_support Q6
    · intro v c₁ c₂ hne
      by_contra hboth
      push_neg at hboth
      rcases hboth with ⟨h1, h2⟩
      have hv_lt := v.2
      rcases c₁ with r₁ | r₁ <;> rcases c₂ with r₂ | r₂ <;>
        fin_cases r₁ <;> fin_cases r₂ <;>
        simp only [Q6, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Fin.val_two,
          Nat.reduceEqDiff, ↓reduceIte, ne_eq, ite_eq_right_iff, Classical.not_imp,
          one_ne_zero, hsp_ne, hsq_ne, not_false_eq_true, not_true_eq_false, and_true] at hne h1 h2
      all_goals first | contradiction | omega
    · intro c
      rcases c with r | r <;> fin_cases r <;>
        simp only [Q6, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Fin.val_two,
          Nat.reduceEqDiff, ↓reduceIte]
      · exact sum_sq_indicator_parity hp (by dsimp [n]; omega) (by norm_num)
      · exact sum_sq_indicator_singleton (by dsimp [n]; omega)
      · exact sum_sq_indicator_parity hq hfit (by norm_num)
      · exact sum_sq_indicator_parity hp (by dsimp [n]; omega) (by norm_num)
      · exact sum_sq_indicator_singleton (by dsimp [n]; omega)
      · exact sum_sq_indicator_parity hq hfit (by norm_num)
  have hPQ1 : p2AntiProj n 1 p * Q6 = 0 := by
    apply p2AntiProj_mul_eq_zero (by dsimp [n]; omega) Q6
    intro c
    rcases c with r | r <;> fin_cases r
    · refine ⟨1 / Real.sqrt p, 0, fun v hv => ?_⟩
      simp only [Q6, Sum.elim_inl, Fin.val_zero, ↓reduceIte]
      by_cases hp0 : (v.val - 1) % 2 = 0
      · rw [if_pos ⟨hv.1, hv.2, hp0⟩, if_pos hp0]
      · rw [if_neg (fun hh => hp0 hh.2.2), if_neg hp0]
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q6, Sum.elim_inl, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q6, Sum.elim_inl, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨0, 1 / Real.sqrt p, fun v hv => ?_⟩
      simp only [Q6, Sum.elim_inr, Fin.val_zero, ↓reduceIte]
      by_cases hp0 : (v.val - 1) % 2 = 0
      · have hnot : ¬(1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 1) := by omega
        rw [if_neg hnot, if_pos hp0]
      · have hpos : 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 1 := ⟨hv.1, hv.2, by omega⟩
        rw [if_pos hpos, if_neg hp0]
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q6, Sum.elim_inr, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q6, Sum.elim_inr, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte, ite_self]
      exact if_neg (by omega)
  have hPQ2 : p2AntiProj n (2 * p + 2) q * Q6 = 0 := by
    apply p2AntiProj_mul_eq_zero hfit Q6
    intro c
    rcases c with r | r <;> fin_cases r
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q6, Sum.elim_inl, Fin.val_zero, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q6, Sum.elim_inl, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨0, 1 / Real.sqrt q, fun v hv => ?_⟩
      simp only [Q6, Sum.elim_inl, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte]
      by_cases hq0 : (v.val - (2 * p + 2)) % 2 = 0
      · have hnot : ¬(2 * p + 2 ≤ v.val ∧ v.val < 2 * p + 2 + 2 * q ∧ (v.val - (2 * p + 2)) % 2 = 1) := by omega
        rw [if_neg hnot, if_pos hq0]
      · have hpos : 2 * p + 2 ≤ v.val ∧ v.val < 2 * p + 2 + 2 * q ∧ (v.val - (2 * p + 2)) % 2 = 1 :=
          ⟨hv.1, hv.2, by omega⟩
        rw [if_pos hpos, if_neg hq0]
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q6, Sum.elim_inr, Fin.val_zero, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q6, Sum.elim_inr, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨1 / Real.sqrt q, 0, fun v hv => ?_⟩
      simp only [Q6, Sum.elim_inr, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte]
      by_cases hq0 : (v.val - (2 * p + 2)) % 2 = 0
      · rw [if_pos ⟨hv.1, hv.2, hq0⟩, if_pos hq0]
      · rw [if_neg (fun hh => hq0 hh.2.2), if_neg hq0]
  -- Upper-triangular 3×3 biadjacency matrix N_ds
  let e1 : ℝ := 1 / Real.sqrt 2
  let e2 : ℝ := Real.sqrt ((p : ℝ) / (2 * ((p : ℝ) + 1)))
  let e3 : ℝ := 1 / Real.sqrt (((p : ℝ) + 1) * ((q : ℝ) + 1))
  let e4 : ℝ := Real.sqrt ((q : ℝ) / (2 * ((q : ℝ) + 1)))
  let N_ds : Matrix (Fin 3) (Fin 3) ℝ := fun r c =>
    if r.val = 0 ∧ c.val = 0 then e1
    else if r.val = 0 ∧ c.val = 1 then e2
    else if r.val = 1 ∧ c.val = 1 then e3
    else if r.val = 1 ∧ c.val = 2 then e4
    else if r.val = 2 ∧ c.val = 2 then e1
    else 0
  let M6 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := Matrix.fromBlocks 0 N_ds N_dsᵀ 0
  have hM6_symm : M6.IsSymm := by
    rw [Matrix.IsSymm]; simp [M6, Matrix.fromBlocks_transpose]
  -- Algebraic identities connecting quotient weights to Randić weights
  have he2_div : (1 / Real.sqrt p) * e2 = 1 / Real.sqrt (2 * ((p : ℝ) + 1)) := by
    dsimp [e2]
    rw [Real.sqrt_div hp_pos.le]
    have hp_sq_ne : (Real.sqrt p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    have hp1_sq_ne : (Real.sqrt (2 * ((p : ℝ) + 1))) ≠ 0 := by positivity
    field_simp [hp_sq_ne, hp1_sq_ne]
  have he4_div : e4 * (1 / Real.sqrt q) = 1 / Real.sqrt (2 * ((q : ℝ) + 1)) := by
    dsimp [e4]
    rw [Real.sqrt_div hq_pos.le]
    have hq_sq_ne : (Real.sqrt q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hq1_sq_ne : (Real.sqrt (2 * ((q : ℝ) + 1))) ≠ 0 := by positivity
    field_simp [hq_sq_ne, hq1_sq_ne]; ring
  have he1_p : (1 / Real.sqrt p) * e1 * (1 / Real.sqrt p) = 1 / (Real.sqrt 2 * (p : ℝ)) := by
    dsimp [e1]
    have hsq : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    calc (1 / Real.sqrt p) * (1 / Real.sqrt 2) * (1 / Real.sqrt p)
        = (1 / Real.sqrt 2) * ((1 / Real.sqrt p) * (1 / Real.sqrt p)) := by ring
      _ = 1 / (Real.sqrt 2 * (p : ℝ)) := by
          rw [div_mul_div_comm, one_mul, hsq, div_mul_div_comm, one_mul]
  have he1_q : (1 / Real.sqrt q) * e1 * (1 / Real.sqrt q) = 1 / (Real.sqrt 2 * (q : ℝ)) := by
    dsimp [e1]
    have hsq : Real.sqrt q * Real.sqrt q = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
    calc (1 / Real.sqrt q) * (1 / Real.sqrt 2) * (1 / Real.sqrt q)
        = (1 / Real.sqrt 2) * ((1 / Real.sqrt q) * (1 / Real.sqrt q)) := by ring
      _ = 1 / (Real.sqrt 2 * (q : ℝ)) := by
          rw [div_mul_div_comm, one_mul, hsq, div_mul_div_comm, one_mul]
  have hR_decomp : randicMatrix (doubleSunGraph p q) =
      p2BranchAnti n 1 p + p2BranchAnti n (2 * p + 2) q + Q6 * M6 * Q6ᵀ := by
    ext i j
    simp only [Matrix.add_apply]
    have hfit1 : 1 + 2 * p ≤ n := by dsimp [n]; omega
    rw [randicMatrix_doubleSun_apply hp hq i j]
    have hQM : (Q6 * M6 * Q6ᵀ) i j =
        (Q6 i (Sum.inl 0) * e1 * Q6 j (Sum.inr 0) + Q6 j (Sum.inl 0) * e1 * Q6 i (Sum.inr 0)) +
        (Q6 i (Sum.inl 0) * e2 * Q6 j (Sum.inr 1) + Q6 j (Sum.inl 0) * e2 * Q6 i (Sum.inr 1)) +
        (Q6 i (Sum.inl 1) * e3 * Q6 j (Sum.inr 1) + Q6 j (Sum.inl 1) * e3 * Q6 i (Sum.inr 1)) +
        (Q6 i (Sum.inl 1) * e4 * Q6 j (Sum.inr 2) + Q6 j (Sum.inl 1) * e4 * Q6 i (Sum.inr 2)) +
        (Q6 i (Sum.inl 2) * e1 * Q6 j (Sum.inr 2) + Q6 j (Sum.inl 2) * e1 * Q6 i (Sum.inr 2)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fin.sum_univ_three, M6, N_ds, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff,
        and_self, and_false, false_and, ↓reduceIte]
      ring
    rw [hQM]
    have hi_lt : i.val < 2 * (p + q + 1) := i.2
    have hj_lt : j.val < 2 * (p + q + 1) := j.2
    have hi_part : i.val = 0 ∨ (1 ≤ i.val ∧ i.val < 1 + 2 * p) ∨ i.val = 2 * p + 1 ∨
        (2 * p + 2 ≤ i.val ∧ i.val < 2 * p + 2 + 2 * q) := by omega
    have hj_part : j.val = 0 ∨ (1 ≤ j.val ∧ j.val < 1 + 2 * p) ∨ j.val = 2 * p + 1 ∨
        (2 * p + 2 ≤ j.val ∧ j.val < 2 * p + 2 + 2 * q) := by omega
    have hQ6_0 : ∀ v : Fin n, v.val = 0 →
        Q6 v (Sum.inl 0) = 0 ∧ Q6 v (Sum.inl 1) = 0 ∧ Q6 v (Sum.inl 2) = 0 ∧
        Q6 v (Sum.inr 0) = 0 ∧ Q6 v (Sum.inr 1) = 1 ∧ Q6 v (Sum.inr 2) = 0 := by
      intro v hv
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Q6, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Fin.val_two,
          Nat.reduceEqDiff, ↓reduceIte, hv]
      all_goals exact if_neg (by omega)
    have hQ6_w : ∀ v : Fin n, v.val = 2 * p + 1 →
        Q6 v (Sum.inl 0) = 0 ∧ Q6 v (Sum.inl 1) = 1 ∧ Q6 v (Sum.inl 2) = 0 ∧
        Q6 v (Sum.inr 0) = 0 ∧ Q6 v (Sum.inr 1) = 0 ∧ Q6 v (Sum.inr 2) = 0 := by
      intro v hv
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Q6, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Fin.val_two,
          Nat.reduceEqDiff, ↓reduceIte, hv]
      all_goals exact if_neg (by omega)
    have hQ6_b1 : ∀ v : Fin n, 1 ≤ v.val ∧ v.val < 1 + 2 * p →
        Q6 v (Sum.inl 0) = (if (v.val - 1) % 2 = 0 then 1 / Real.sqrt p else 0) ∧
        Q6 v (Sum.inl 1) = 0 ∧ Q6 v (Sum.inl 2) = 0 ∧
        Q6 v (Sum.inr 0) = (if (v.val - 1) % 2 = 1 then 1 / Real.sqrt p else 0) ∧
        Q6 v (Sum.inr 1) = 0 ∧ Q6 v (Sum.inr 2) = 0 := by
      intro v hv
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Q6, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Fin.val_two,
          Nat.reduceEqDiff, ↓reduceIte, hv.1, hv.2, true_and]
      all_goals exact if_neg (by omega)
    have hQ6_b2 : ∀ v : Fin n, 2 * p + 2 ≤ v.val ∧ v.val < 2 * p + 2 + 2 * q →
        Q6 v (Sum.inl 0) = 0 ∧ Q6 v (Sum.inl 1) = 0 ∧
        Q6 v (Sum.inl 2) = (if (v.val - (2 * p + 2)) % 2 = 1 then 1 / Real.sqrt q else 0) ∧
        Q6 v (Sum.inr 0) = 0 ∧ Q6 v (Sum.inr 1) = 0 ∧
        Q6 v (Sum.inr 2) = (if (v.val - (2 * p + 2)) % 2 = 0 then 1 / Real.sqrt q else 0) := by
      intro v hv
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Q6, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Fin.val_two,
          Nat.reduceEqDiff, ↓reduceIte, hv.1, hv.2, true_and]
      all_goals exact if_neg (by omega)
    clear hQTQ hPQ1 hPQ2 M6 hM6_symm hQM
    rcases hi_part with hi0 | hi_b1 | hiw | hi_b2 <;>
    rcases hj_part with hj0 | hj_b1 | hjw | hj_b2
    · rcases hQ6_0 i hi0 with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_0 j hj0 with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ6_0 i hi0 with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_b1 j hj_b1 with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      by_cases hjp1 : (j.val - 1) % 2 = 0
      · rw [if_pos (by omega), if_pos hjp1]
        simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, he2_div]
      · rw [if_neg hjp1]
        simp only [mul_zero, zero_mul, add_zero, zero_add]
        repeat rw [if_neg (by omega)]
    · rcases hQ6_0 i hi0 with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_w j hjw with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, e3]
    · rcases hQ6_0 i hi0 with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_b2 j hj_b2 with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ6_b1 i hi_b1 with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_0 j hj0 with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      by_cases hip1 : (i.val - 1) % 2 = 0
      · rw [if_pos (by omega), if_pos hip1]
        simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, he2_div]
      · rw [if_neg hip1]
        simp only [mul_zero, zero_mul, add_zero, zero_add]
        repeat rw [if_neg (by omega)]
    · rcases hQ6_b1 i hi_b1 with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_b1 j hj_b1 with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      dsimp only [e1]
      rw [p2SymPair_eval hp, p2BranchAnti_add_symMode hp hfit1 i j hi_b1 hj_b1,
          if_neg (by omega)]
      by_cases hcond : (1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ j.val = i.val + 1) ∨
          (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ i.val = j.val + 1)
      · rw [if_pos hcond, if_pos (by omega)]
      · rw [if_neg hcond, if_neg (by omega)]
        repeat rw [if_neg (by omega)]
    · rcases hQ6_b1 i hi_b1 with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_w j hjw with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ6_b1 i hi_b1 with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_b2 j hj_b2 with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ6_w i hiw with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_0 j hj0 with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, e3]
    · rcases hQ6_w i hiw with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_b1 j hj_b1 with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ6_w i hiw with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_w j hjw with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ6_w i hiw with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_b2 j hj_b2 with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      by_cases hjp2 : (j.val - (2 * p + 2)) % 2 = 0
      · rw [if_pos (by omega), if_pos hjp2]
        simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, he4_div]
      · rw [if_neg hjp2]
        simp only [mul_zero, zero_mul, add_zero, zero_add]
        repeat rw [if_neg (by omega)]
    · rcases hQ6_b2 i hi_b2 with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_0 j hj0 with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ6_b2 i hi_b2 with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_b1 j hj_b1 with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ6_b2 i hi_b2 with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_w j hjw with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      by_cases hip2 : (i.val - (2 * p + 2)) % 2 = 0
      · rw [if_pos (by omega), if_pos hip2]
        simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, he4_div]
      · rw [if_neg hip2]
        simp only [mul_zero, zero_mul, add_zero, zero_add]
        repeat rw [if_neg (by omega)]
    · rcases hQ6_b2 i hi_b2 with ⟨qi0, qi1, qi2, qi3, qi4, qi5⟩
      rcases hQ6_b2 j hj_b2 with ⟨qj0, qj1, qj2, qj3, qj4, qj5⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qj0, qj1, qj2, qj3, qj4, qj5]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      dsimp only [e1]
      rw [p2SymPair_eval_swap hq, p2BranchAnti_add_symMode hq hfit i j hi_b2 hj_b2,
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      by_cases hcond : (2 * p + 2 ≤ i.val ∧ i.val < 2 * p + 2 + 2 * q ∧ (i.val - (2 * p + 2)) % 2 = 0 ∧ j.val = i.val + 1) ∨
          (2 * p + 2 ≤ j.val ∧ j.val < 2 * p + 2 + 2 * q ∧ (j.val - (2 * p + 2)) % 2 = 0 ∧ i.val = j.val + 1)
      · rw [if_pos hcond, if_pos (by omega)]
      · rw [if_neg hcond, if_neg (by omega)]
  rw [randicEnergy_of_two_p2_quotient (doubleSunGraph p q) hp hq hfit Q6 hQTQ hPQ1 hPQ2 M6 hM6_symm hR_decomp]
  -- Evaluate nuclearNorm M6 = 2 * (1 + √(dsRad p q)) via trace_psdSqrt_fin3_of_eigenvalue_one
  have hM6_norm : nuclearNorm M6 = 2 * (1 + Real.sqrt (dsRad p q)) := by
    rw [nuclearNorm_bipartite N_ds]
    let hE := posSemidef_conjTranspose_mul_self_real N_ds
    let E : Matrix (Fin 3) (Fin 3) ℝ := N_dsᴴ * N_ds
    let a : ℝ := 1 / ((p : ℝ) + 1)
    let b : ℝ := 1 / ((q : ℝ) + 1)
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := by positivity
    -- Eigenvector u = (√p, √(p+1), √(2q)) of E with eigenvalue 1
    let u : Fin 3 → ℝ := fun i =>
      if i.val = 0 then Real.sqrt p
      else if i.val = 1 then Real.sqrt ((p : ℝ) + 1)
      else Real.sqrt (2 * (q : ℝ))
    have hu_nz : u ≠ 0 := by
      intro h0
      have := congr_fun h0 0
      simp only [u, Fin.val_zero, ↓reduceIte, Pi.zero_apply] at this
      exact (Real.sqrt_pos.mpr hp_pos).ne' this
    have hu_eig : E *ᵥ u = u := by
      let w : Fin 3 → ℝ := fun i =>
        if i.val = 0 then Real.sqrt (2 * (p : ℝ))
        else if i.val = 1 then Real.sqrt ((q : ℝ) + 1)
        else Real.sqrt q
      have hNu : N_ds *ᵥ u = w := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, N_ds, u, w,
          Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff]
        fin_cases r <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff,
          and_self, and_false, false_and, ↓reduceIte]
        · dsimp [e1, e2]
          rw [Real.sqrt_div hp_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hp1_ne : (Real.sqrt ((p : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.mpr hp1_pos).ne'
          have hne2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
          have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have ht : Real.sqrt p / (Real.sqrt 2 * Real.sqrt ((p : ℝ) + 1)) * Real.sqrt ((p : ℝ) + 1) =
              Real.sqrt p / Real.sqrt 2 := by field_simp [hp1_ne, hne2]; ring
          rw [ht, zero_mul, add_zero]
          field_simp [hne2]
          linear_combination -Real.sqrt p * h2
        · dsimp [e3, e4]
          rw [Real.sqrt_mul hp1_pos.le, Real.sqrt_div hq_pos.le,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hp1_ne : (Real.sqrt ((p : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.mpr hp1_pos).ne'
          have hq1_ne : (Real.sqrt ((q : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.mpr hq1_pos).ne'
          have h2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
          have hsq_q : Real.sqrt q * Real.sqrt q = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
          have hsq_q1 : Real.sqrt ((q : ℝ) + 1) * Real.sqrt ((q : ℝ) + 1) = (q : ℝ) + 1 :=
            Real.mul_self_sqrt hq1_pos.le
          have ht1 : 1 / (Real.sqrt ((p : ℝ) + 1) * Real.sqrt ((q : ℝ) + 1)) * Real.sqrt ((p : ℝ) + 1) =
              1 / Real.sqrt ((q : ℝ) + 1) := by field_simp [hp1_ne, hq1_ne]
          have ht2 : Real.sqrt q / (Real.sqrt 2 * Real.sqrt ((q : ℝ) + 1)) * (Real.sqrt 2 * Real.sqrt q) =
              (q : ℝ) / Real.sqrt ((q : ℝ) + 1) := by
            field_simp [hq1_ne, h2_ne]
            linear_combination Real.sqrt 2 * Real.sqrt ((q : ℝ) + 1) * hsq_q
          rw [zero_mul, zero_add, ht1, ht2]
          field_simp [hq1_ne]; ring
        · dsimp [e1]
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have h2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
          field_simp [h2_ne]
      have hNTw : N_dsᵀ *ᵥ w = u := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
          N_ds, u, w, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff]
        fin_cases r <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff,
          and_self, and_false, false_and, ↓reduceIte]
        · dsimp [e1]
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have h2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
          field_simp [h2_ne]
        · dsimp [e2, e3]
          rw [Real.sqrt_div hp_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul hp1_pos.le]
          have hp1_ne : (Real.sqrt ((p : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.mpr hp1_pos).ne'
          have hq1_ne : (Real.sqrt ((q : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.mpr hq1_pos).ne'
          have h2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
          have hsq_p : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
          have hsq_p1 : Real.sqrt ((p : ℝ) + 1) * Real.sqrt ((p : ℝ) + 1) = (p : ℝ) + 1 :=
            Real.mul_self_sqrt hp1_pos.le
          have ht1 : Real.sqrt p / (Real.sqrt 2 * Real.sqrt ((p : ℝ) + 1)) * (Real.sqrt 2 * Real.sqrt p) =
              (p : ℝ) / Real.sqrt ((p : ℝ) + 1) := by
            field_simp [hp1_ne, h2_ne]
            linear_combination Real.sqrt 2 * Real.sqrt ((p : ℝ) + 1) * hsq_p
          have ht2 : 1 / (Real.sqrt ((p : ℝ) + 1) * Real.sqrt ((q : ℝ) + 1)) * Real.sqrt ((q : ℝ) + 1) =
              1 / Real.sqrt ((p : ℝ) + 1) := by field_simp [hp1_ne, hq1_ne]; ring
          rw [zero_mul, add_zero, ht1, ht2]
          field_simp [hp1_ne]
        · dsimp [e4, e1]
          rw [Real.sqrt_div hq_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hq1_ne : (Real.sqrt ((q : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.mpr hq1_pos).ne'
          have hne2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
          have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have ht : Real.sqrt q / (Real.sqrt 2 * Real.sqrt ((q : ℝ) + 1)) * Real.sqrt ((q : ℝ) + 1) =
              Real.sqrt q / Real.sqrt 2 := by field_simp [hq1_ne, hne2]; ring
          rw [zero_mul, zero_add, ht]
          field_simp [hne2]
          linear_combination -Real.sqrt q * h2
      change (N_dsᴴ * N_ds) *ᵥ u = u
      rw [real_conjTranspose_eq_transpose, ← Matrix.mulVec_mulVec u N_dsᵀ N_ds, hNu, hNTw]
    rw [trace_psdSqrt_fin3_of_eigenvalue_one hE hu_nz hu_eig]
    -- Compute trace E and √(det E)
    have htrE : Matrix.trace E = 2 - (a + b) / 2 + a * b := by
      change Matrix.trace (N_dsᴴ * N_ds) = _
      rw [real_conjTranspose_eq_transpose, ← frobNormSq_eq_trace_transpose_mul]
      simp only [frobNormSq, Fin.sum_univ_three, N_ds, Fin.val_zero, Fin.val_one, Fin.val_two,
        Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte]
      have hs1 : e1 ^ 2 = 1 / 2 := by dsimp [e1]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hs2 : e2 ^ 2 = (p : ℝ) / (2 * ((p : ℝ) + 1)) := by
        dsimp [e2]; exact Real.sq_sqrt (by positivity)
      have hs3 : e3 ^ 2 = a * b := by
        dsimp [e3, a, b]
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity), div_mul_div_comm, one_mul]
      have hs4 : e4 ^ 2 = (q : ℝ) / (2 * ((q : ℝ) + 1)) := by
        dsimp [e4]; exact Real.sq_sqrt (by positivity)
      rw [hs1, hs2, hs3, hs4]
      dsimp [a, b]
      field_simp [hp1_pos.ne', hq1_pos.ne']; ring
    have hdetE : Real.sqrt E.det = Real.sqrt (a * b) / 2 := by
      change Real.sqrt (N_dsᴴ * N_ds).det = _
      rw [real_conjTranspose_eq_transpose, Matrix.det_mul, Matrix.det_transpose]
      have hdetN : N_ds.det = Real.sqrt (a * b) / 2 := by
        rw [Matrix.det_fin_three]
        simp only [N_ds, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff,
          and_self, and_false, false_and, ↓reduceIte]
        dsimp [e1, e3, a, b]
        have hsq2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
          rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
        have h3 : 1 / Real.sqrt (((p : ℝ) + 1) * ((q : ℝ) + 1)) =
            Real.sqrt ((1 / ((p : ℝ) + 1)) * (1 / ((q : ℝ) + 1))) := by
          rw [div_mul_div_comm, one_mul, Real.sqrt_div zero_le_one, Real.sqrt_one]
        rw [h3]
        linear_combination Real.sqrt ((1 / ((p : ℝ) + 1)) * (1 / ((q : ℝ) + 1))) * hsq2
      rw [hdetN, ← sq, Real.sqrt_sq (by positivity)]
    rw [htrE, hdetE]
    apply congr_arg (fun t => 2 * (1 + Real.sqrt t))
    unfold dsRad
    dsimp only
    have hsqa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha_pos.le
    have hsqb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb_pos.le
    rw [Real.sqrt_mul ha_pos.le]
    linear_combination (1 / 2 : ℝ) * hsqa + (1 / 2 : ℝ) * hsqb
  rw [hM6_norm]; ring

/-! ## 4. Unique Maximization at Balanced Double Suns & Even `gfbRef` Lower Bound -/

set_option maxHeartbeats 400000 in
/-- Strict monotonicity of `dsRad`: for $p_1 + q_1 = p_2 + q_2$ ($p_i, q_i \ge 1$),
    if $(p_1 - q_1)^2 < (p_2 - q_2)^2$, then $\operatorname{dsRad}(p_2, q_2) < \operatorname{dsRad}(p_1, q_1)$. -/
lemma dsRad_lt_of_sq_diff_lt {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁) (hp₂ : 1 ≤ p₂) (hq₂ : 1 ≤ q₂)
    (hsum : p₁ + q₁ = p₂ + q₂)
    (hdiff : ((p₁ : ℝ) - (q₁ : ℝ)) ^ 2 < ((p₂ : ℝ) - (q₂ : ℝ)) ^ 2) :
    dsRad p₂ q₂ < dsRad p₁ q₁ := by
  let x₁ : ℝ := (p₁ : ℝ) + 1
  let y₁ : ℝ := (q₁ : ℝ) + 1
  let x₂ : ℝ := (p₂ : ℝ) + 1
  let y₂ : ℝ := (q₂ : ℝ) + 1
  let S : ℝ := x₁ + y₁
  have hx₁ : 2 ≤ x₁ := by dsimp [x₁]; exact_mod_cast (by omega : 2 ≤ p₁ + 1)
  have hy₁ : 2 ≤ y₁ := by dsimp [y₁]; exact_mod_cast (by omega : 2 ≤ q₁ + 1)
  have hx₂ : 2 ≤ x₂ := by dsimp [x₂]; exact_mod_cast (by omega : 2 ≤ p₂ + 1)
  have hy₂ : 2 ≤ y₂ := by dsimp [y₂]; exact_mod_cast (by omega : 2 ≤ q₂ + 1)
  have hS_ge : 4 ≤ S := by dsimp [S]; linarith
  have hS_eq : x₂ + y₂ = S := by
    dsimp [x₂, y₂, S, x₁, y₁]
    have : (p₁ : ℝ) + (q₁ : ℝ) = (p₂ : ℝ) + (q₂ : ℝ) := by exact_mod_cast hsum
    linarith
  have hxy_gt : x₂ * y₂ < x₁ * y₁ := by
    have id1 : 4 * (x₁ * y₁) = S ^ 2 - ((p₁ : ℝ) - (q₁ : ℝ)) ^ 2 := by dsimp [S, x₁, y₁]; ring
    have id2 : 4 * (x₂ * y₂) = S ^ 2 - ((p₂ : ℝ) - (q₂ : ℝ)) ^ 2 := by
      rw [← hS_eq]; dsimp [x₂, y₂]; ring
    linarith
  let t₁ : ℝ := 1 / Real.sqrt (x₁ * y₁)
  let t₂ : ℝ := 1 / Real.sqrt (x₂ * y₂)
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; positivity
  have ht₂_pos : 0 < t₂ := by dsimp [t₂]; positivity
  have ht_lt : t₁ < t₂ := by
    dsimp [t₁, t₂]
    exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_lt_sqrt (by positivity) hxy_gt)
  -- Express dsRad in terms of t and S: dsRad = 1 + t - ((S - 2) / 2) * t^2
  have hrad_id : ∀ (p q : ℕ), 1 ≤ p → 1 ≤ q →
      let x := (p : ℝ) + 1; let y := (q : ℝ) + 1; let t := 1 / Real.sqrt (x * y)
      dsRad p q = 1 + t - ((x + y - 2) / 2) * t ^ 2 := by
    intro p q _ _
    dsimp only [dsRad]
    set x : ℝ := (p : ℝ) + 1
    set y : ℝ := (q : ℝ) + 1
    have hx_pos : 0 < x := by positivity
    have hy_pos : 0 < y := by positivity
    have hsqa : (Real.sqrt (1 / x)) ^ 2 = 1 / x := Real.sq_sqrt (by positivity)
    have hsqb : (Real.sqrt (1 / y)) ^ 2 = 1 / y := Real.sq_sqrt (by positivity)
    have hsqt : (1 / Real.sqrt (x * y)) ^ 2 = 1 / (x * y) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hmul_ab : Real.sqrt (1 / x) * Real.sqrt (1 / y) = 1 / Real.sqrt (x * y) := by
      rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, one_mul,
        Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hexp : (Real.sqrt (1 / x) - Real.sqrt (1 / y)) ^ 2 =
        1 / x + 1 / y - 2 * (1 / Real.sqrt (x * y)) := by
      nlinarith
    rw [hexp, hsqt]
    field_simp [hx_pos.ne', hy_pos.ne']; ring
  have hr1 := hrad_id p₁ q₁ hp₁ hq₁
  have hr2 := hrad_id p₂ q₂ hp₂ hq₂
  dsimp only at hr1 hr2
  change dsRad p₁ q₁ = 1 + t₁ - ((S - 2) / 2) * t₁ ^ 2 at hr1
  rw [hS_eq] at hr2
  change dsRad p₂ q₂ = 1 + t₂ - ((S - 2) / 2) * t₂ ^ 2 at hr2
  -- Show t₁ ≥ 2/S and t₂ > 2/S (since (p₂ - q₂)^2 > (p₁ - q₁)^2 ≥ 0)
  have ht1_ge : 2 / S ≤ t₁ := by
    dsimp [t₁]
    rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity)), one_mul]
    have hle : 2 * Real.sqrt (x₁ * y₁) ≤ S := by
      have hsq : (2 * Real.sqrt (x₁ * y₁)) ^ 2 = 4 * (x₁ * y₁) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hid : S ^ 2 - 4 * (x₁ * y₁) = (x₁ - y₁) ^ 2 := by dsimp [S]; ring
      by_contra hgt
      push_neg at hgt
      nlinarith [sq_nonneg (x₁ - y₁), Real.sqrt_nonneg (x₁ * y₁)]
    exact hle
  have ht2_gt : 2 / S < t₂ := by
    dsimp [t₂]
    rw [div_lt_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity)), one_mul]
    have hdiff_pos : 0 < (x₂ - y₂) ^ 2 := by
      have heq_d : (x₂ - y₂) ^ 2 = ((p₂ : ℝ) - (q₂ : ℝ)) ^ 2 := by dsimp [x₂, y₂]; ring
      linarith [sq_nonneg ((p₁ : ℝ) - (q₁ : ℝ))]
    have hlt_sq : (2 * Real.sqrt (x₂ * y₂)) ^ 2 < S ^ 2 := by
      have hsq : (2 * Real.sqrt (x₂ * y₂)) ^ 2 = 4 * (x₂ * y₂) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hid : S ^ 2 - 4 * (x₂ * y₂) = (x₂ - y₂) ^ 2 := by rw [← hS_eq]; ring
      linarith
    by_contra hge
    have hge' : S ≤ 2 * Real.sqrt (x₂ * y₂) := le_of_not_gt hge
    have hsq_ge : S ^ 2 ≤ (2 * Real.sqrt (x₂ * y₂)) ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self (by positivity) hge'
    linarith
  have hsum_t : 4 / S < t₁ + t₂ := by
    have h4S : 2 / S + 2 / S = 4 / S := by ring
    linarith
  have hfac_pos : 0 < ((S - 2) / 2) * (t₁ + t₂) - 1 := by
    have h1 : ((S - 2) / 2) * (4 / S) - 1 = (S - 4) / S := by field_simp [(by positivity : S ≠ 0)]; ring
    have hnn : 0 ≤ (S - 4) / S := div_nonneg (by linarith) (by positivity)
    have hS2 : 0 < (S - 2) / 2 := by linarith
    nlinarith
  have hdiff_rad : dsRad p₁ q₁ - dsRad p₂ q₂ =
      (t₂ - t₁) * (((S - 2) / 2) * (t₁ + t₂) - 1) := by
    rw [hr1, hr2]; ring
  have hprod_pos : 0 < (t₂ - t₁) * (((S - 2) / 2) * (t₁ + t₂) - 1) :=
    mul_pos (by linarith) hfac_pos
  linarith

lemma dsRad_symm (p q : ℕ) : dsRad p q = dsRad q p := by
  unfold dsRad; dsimp only; ring

lemma dsRad_gt_one_of_balanced {p q : ℕ} (hp : 1 ≤ p) (_hq : 1 ≤ q)
    (hbal : q = p ∨ q = p + 1) : 1 < dsRad p q := by
  rcases hbal with hqp | hqp
  · rw [hqp]
    unfold dsRad; dsimp only
    rw [sub_self, zero_pow two_ne_zero, mul_zero, sub_zero]
    have : 0 < (1 / ((p : ℝ) + 1)) * (1 / ((p : ℝ) + 1)) := by positivity
    linarith
  · rw [hqp]
    unfold dsRad; dsimp only
    set x : ℝ := (p : ℝ) + 1
    have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 2 ≤ p + 1)
    have hq1 : ((p + 1 : ℕ) : ℝ) + 1 = x + 1 := by dsimp [x]; push_cast; ring
    rw [hq1]
    have hsqa : (Real.sqrt (1 / x)) ^ 2 = 1 / x := Real.sq_sqrt (by positivity)
    have hsqb : (Real.sqrt (1 / (x + 1))) ^ 2 = 1 / (x + 1) := Real.sq_sqrt (by positivity)
    have hmul : Real.sqrt (1 / x) * Real.sqrt (1 / (x + 1)) = 1 / Real.sqrt (x * (x + 1)) := by
      rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, one_mul,
        Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hexp : (Real.sqrt (1 / x) - Real.sqrt (1 / (x + 1))) ^ 2 =
        1 / x + 1 / (x + 1) - 2 / Real.sqrt (x * (x + 1)) := by
      calc (Real.sqrt (1 / x) - Real.sqrt (1 / (x + 1))) ^ 2
          = (Real.sqrt (1 / x)) ^ 2 + (Real.sqrt (1 / (x + 1))) ^ 2 -
            2 * (Real.sqrt (1 / x) * Real.sqrt (1 / (x + 1))) := by ring
        _ = 1 / x + 1 / (x + 1) - 2 / Real.sqrt (x * (x + 1)) := by rw [hsqa, hsqb, hmul]; ring
    rw [hexp]
    set s : ℝ := Real.sqrt (x * (x + 1))
    have hpos_den : 0 < x * (x + 1) := by positivity
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos_den
    have hs2 : s ^ 2 = x * (x + 1) := Real.sq_sqrt hpos_den.le
    have hgt_sq : 2 * x - 1 < 2 * s := by
      by_contra hnot
      have hle' : 2 * s ≤ 2 * x - 1 := not_lt.mp hnot
      have hsq_le : (2 * s) ^ 2 ≤ (2 * x - 1) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (by positivity) hle'
      nlinarith [hs2, hx]
    have hid : (1 / x) * (1 / (x + 1)) - (1 / 2) * (1 / x + 1 / (x + 1) - 2 / s) =
        (2 * s - (2 * x - 1)) / (2 * (x * (x + 1))) := by
      have hx_ne : x ≠ 0 := by positivity
      have hx1_ne : x + 1 ≠ 0 := by positivity
      have hs_inv : 2 / s = 2 * s / (x * (x + 1)) := by
        rw [div_eq_div_iff hs_pos.ne' hpos_den.ne']
        nlinarith [hs2]
      rw [hs_inv]
      field_simp [hx_ne, hx1_ne]
      ring
    have hdiff_pos : 0 < (1 / x) * (1 / (x + 1)) - (1 / 2) * (1 / x + 1 / (x + 1) - 2 / s) := by
      rw [hid]
      exact div_pos (by linarith) (by positivity)
    linarith

lemma dsRad_pos {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : 0 < dsRad p q := by
  unfold dsRad; dsimp only
  set a : ℝ := 1 / ((p : ℝ) + 1)
  set b : ℝ := 1 / ((q : ℝ) + 1)
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have ha1 : a ≤ 1 / 2 := by
    dsimp [a]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hb1 : b ≤ 1 / 2 := by
    dsimp [b]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hsqa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha0.le
  have hsqb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb0.le
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- **Theorem 2.3(a) (Unique Maximization among Double Suns)**:
    For all $p, q \ge 1$ with $n = 2(p + q + 1)$, $\operatorname{RE}(DS_{p,q}) \le \operatorname{gfbRef}(n)$,
    with strict inequality iff $|p - q| \ge 2$ (and equality iff $|p - q| \le 1$). -/
theorem randicEnergy_doubleSunGraph_le_gfbRef {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    randicEnergy (doubleSunGraph p q) ≤ gfbRef (2 * (p + q + 1)) := by
  let n := 2 * (p + q + 1)
  have heven : n % 2 = 0 := by dsimp [n]; omega
  have hnot_odd : ¬(n % 2 = 1) := by omega
  let b0 := (n - 2) / 2
  have hb0_eq : b0 = p + q := by dsimp [b0, n]; omega
  let p0 := (n - 2) / 4
  let q0 := b0 - p0
  have hp0_eq : p0 = (p + q) / 2 := by dsimp [p0, n]; omega
  have hq0_eq : q0 = (p + q) - (p + q) / 2 := by dsimp [q0]; rw [hb0_eq, hp0_eq]
  have hp0_ge : 1 ≤ p0 := by omega
  have hq0_ge : 1 ≤ q0 := by omega
  have hsum : p0 + q0 = p + q := by omega
  unfold gfbRef
  rw [if_neg hnot_odd]
  change randicEnergy (doubleSunGraph p q) ≤ randicEnergy (doubleSunGraph p0 q0)
  rw [randicEnergy_doubleSunGraph hp hq, randicEnergy_doubleSunGraph hp0_ge hq0_ge]
  have hsum_r : (p0 : ℝ) + (q0 : ℝ) = (p : ℝ) + (q : ℝ) := by exact_mod_cast hsum
  rw [hsum_r]
  by_cases hbal : ((p : ℝ) - (q : ℝ)) ^ 2 ≤ ((p0 : ℝ) - (q0 : ℝ)) ^ 2
  · have h01 : ((p0 : ℤ) - (q0 : ℤ)) ^ 2 ≤ 1 := by
      have hlin : (q0 : ℤ) = p0 ∨ (q0 : ℤ) = p0 + 1 := by omega
      rcases hlin with h | h <;> { rw [h]; norm_num }
    have hcases : (p = p0 ∧ q = q0) ∨ (p = q0 ∧ q = p0) := by
      have hsq_nat : ((p : ℤ) - (q : ℤ)) ^ 2 ≤ 1 := by
        have : ((p : ℤ) - (q : ℤ)) ^ 2 ≤ ((p0 : ℤ) - (q0 : ℤ)) ^ 2 := by exact_mod_cast hbal
        linarith
      have hbnd : -1 ≤ (p : ℤ) - (q : ℤ) ∧ (p : ℤ) - (q : ℤ) ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    rcases hcases with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩
    · rw [hp_eq, hq_eq]
    · rw [hp_eq, hq_eq, dsRad_symm q0 p0]
  · push_neg at hbal
    have hlt := dsRad_lt_of_sq_diff_lt hp0_ge hq0_ge hp hq hsum hbal
    have hsq_lt := Real.sqrt_lt_sqrt (dsRad_pos hp hq).le hlt
    linarith

theorem randicEnergy_doubleSunGraph_lt_gfbRef_of_unbalanced {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hunbal : 2 ≤ |(p : ℤ) - (q : ℤ)|) :
    randicEnergy (doubleSunGraph p q) < gfbRef (2 * (p + q + 1)) := by
  let n := 2 * (p + q + 1)
  have hnot_odd : ¬(n % 2 = 1) := by dsimp [n]; omega
  let p0 := (n - 2) / 4
  let q0 := (n - 2) / 2 - p0
  have hp0_eq : p0 = (p + q) / 2 := by dsimp [p0, n]; omega
  have hq0_eq : q0 = (p + q) - (p + q) / 2 := by dsimp [q0, n]; omega
  have hp0_ge : 1 ≤ p0 := by omega
  have hq0_ge : 1 ≤ q0 := by omega
  have hsum : p0 + q0 = p + q := by omega
  unfold gfbRef
  rw [if_neg hnot_odd]
  change randicEnergy (doubleSunGraph p q) < randicEnergy (doubleSunGraph p0 q0)
  rw [randicEnergy_doubleSunGraph hp hq, randicEnergy_doubleSunGraph hp0_ge hq0_ge]
  have hsum_r : (p0 : ℝ) + (q0 : ℝ) = (p : ℝ) + (q : ℝ) := by exact_mod_cast hsum
  rw [hsum_r]
  have hdiff_z : ((p0 : ℤ) - (q0 : ℤ)) ^ 2 < ((p : ℤ) - (q : ℤ)) ^ 2 := by
    have h01 : ((p0 : ℤ) - (q0 : ℤ)) ^ 2 ≤ 1 := by
      have hlin : (q0 : ℤ) = p0 ∨ (q0 : ℤ) = p0 + 1 := by omega
      rcases hlin with h | h <;> { rw [h]; norm_num }
    have h4 : 4 ≤ ((p : ℤ) - (q : ℤ)) ^ 2 := by
      rw [← sq_abs]
      nlinarith
    linarith
  have hdiff_r : ((p0 : ℝ) - (q0 : ℝ)) ^ 2 < ((p : ℝ) - (q : ℝ)) ^ 2 := by exact_mod_cast hdiff_z
  have hlt := dsRad_lt_of_sq_diff_lt hp0_ge hq0_ge hp hq hsum hdiff_r
  have hsq_lt := Real.sqrt_lt_sqrt (dsRad_pos hp hq).le hlt
  linarith

theorem randicEnergy_doubleSunGraph_eq_gfbRef_of_balanced {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hbal : |(p : ℤ) - (q : ℤ)| ≤ 1) :
    randicEnergy (doubleSunGraph p q) = gfbRef (2 * (p + q + 1)) := by
  let n := 2 * (p + q + 1)
  have hnot_odd : ¬(n % 2 = 1) := by dsimp [n]; omega
  let p0 := (n - 2) / 4
  let q0 := (n - 2) / 2 - p0
  have hp0_eq : p0 = (p + q) / 2 := by dsimp [p0, n]; omega
  have hq0_eq : q0 = (p + q) - (p + q) / 2 := by dsimp [q0, n]; omega
  have hp0_ge : 1 ≤ p0 := by omega
  have hq0_ge : 1 ≤ q0 := by omega
  have hcases : (p = p0 ∧ q = q0) ∨ (p = q0 ∧ q = p0) := by
    rw [abs_le] at hbal; omega
  unfold gfbRef
  rw [if_neg hnot_odd]
  change randicEnergy (doubleSunGraph p q) = randicEnergy (doubleSunGraph p0 q0)
  rcases hcases with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩
  · rw [hp_eq, hq_eq]
  · rw [randicEnergy_doubleSunGraph hp hq, randicEnergy_doubleSunGraph hp0_ge hq0_ge,
        hp_eq, hq_eq, dsRad_symm]; ring

/-- **Equation (2.2) (`gfbRef_even_gt`)**:
    For every even $n \ge 4$, $\operatorname{gfbRef}(n) > 4 + \frac{n - 6}{\sqrt{2}}$. -/
theorem gfbRef_even_gt {n : ℕ} (heven : n % 2 = 0) (hn4 : 4 ≤ n) :
    4 + ((n : ℝ) - 6) / Real.sqrt 2 < gfbRef n := by
  by_cases hn_eq4 : n = 4
  · subst hn_eq4
    rw [gfbRef_four]
    have hdiv : ((4 : ℝ) - 6) / Real.sqrt 2 = -Real.sqrt 2 := by
      have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      rw [div_eq_iff hpos]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [sqrt2_gt]
  · have hn6 : 6 ≤ n := by omega
    have hnot_odd : ¬(n % 2 = 1) := by omega
    let p := (n - 2) / 4
    let q := (n - 2) / 2 - p
    have hp : 1 ≤ p := by dsimp [p]; omega
    have hq : 1 ≤ q := by dsimp [q, p]; omega
    have hbal : q = p ∨ q = p + 1 := by dsimp [q, p]; omega
    have hn_pq : 2 * (p + q + 1) = n := by dsimp [q, p]; omega
    unfold gfbRef
    rw [if_neg hnot_odd]
    change _ < randicEnergy (doubleSunGraph p q)
    rw [randicEnergy_doubleSunGraph hp hq]
    have hrad_gt : 1 < dsRad p q := dsRad_gt_one_of_balanced hp hq hbal
    have hsq_gt : 1 < Real.sqrt (dsRad p q) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hrad_gt
    have hlin : ((n : ℝ) - 6) / Real.sqrt 2 = Real.sqrt 2 * ((p : ℝ) + (q : ℝ) - 2) := by
      have hn_r : (n : ℝ) = 2 * ((p : ℝ) + (q : ℝ) + 1) := by exact_mod_cast hn_pq.symm
      rw [hn_r, div_eq_iff (by positivity : (Real.sqrt 2 : ℝ) ≠ 0)]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    linarith

/-- Unified strict floor for all $n \ge 4$ (both odd and even):
    $\operatorname{gfbRef}(n) > 4 + \frac{n - 6}{\sqrt{2}} = \frac{n}{\sqrt{2}} - (3\sqrt{2} - 4)$. -/
theorem gfbRef_gt_floor {n : ℕ} (hn4 : 4 ≤ n) :
    4 + ((n : ℝ) - 6) / Real.sqrt 2 < gfbRef n := by
  by_cases hpar : n % 2 = 1
  · rw [gfbRef_odd hpar (by omega)]
    have hdiff : (2 + ((n : ℝ) - 3) / Real.sqrt 2) - (4 + ((n : ℝ) - 6) / Real.sqrt 2) =
        3 * (1 / Real.sqrt 2) - 2 := by ring
    linarith [inv_sqrt2_gt]
  · exact gfbRef_even_gt (by omega) hn4

/-! ## 5. Proof of Theorem 2.3(b): Exact Formula and Strict Bound for $DS_{p,q}^{(1)}$ -/

private lemma randicMatrix_sds1_apply {p q : ℕ} (_hp : 1 ≤ p) (hq : 1 ≤ q)
    (i j : Fin (2 * (p + q + 1) + 1)) :
    let w2 := 2 * p + 1
    let u0 := 2 * (p + q + 1)
    randicMatrix (subdividedDoubleSunGraph p q 1) i j =
      if (i.val = 0 ∧ 1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) ∨
         (j.val = 0 ∧ 1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0) then
        1 / Real.sqrt (2 * ((p : ℝ) + 1))
      else if (1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ j.val = i.val + 1) ∨
              (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ i.val = j.val + 1) then
        1 / Real.sqrt 2
      else if (i.val = 0 ∧ j.val = u0) ∨ (j.val = 0 ∧ i.val = u0) then
        1 / Real.sqrt (2 * ((p : ℝ) + 1))
      else if (i.val = w2 ∧ j.val = u0) ∨ (j.val = w2 ∧ i.val = u0) then
        1 / Real.sqrt (2 * ((q : ℝ) + 1))
      else if (i.val = w2 ∧ 2 * p + 2 ≤ j.val ∧ j.val < 2 * p + 2 + 2 * q ∧ (j.val - (2 * p + 2)) % 2 = 0) ∨
              (j.val = w2 ∧ 2 * p + 2 ≤ i.val ∧ i.val < 2 * p + 2 + 2 * q ∧ (i.val - (2 * p + 2)) % 2 = 0) then
        1 / Real.sqrt (2 * ((q : ℝ) + 1))
      else if (2 * p + 2 ≤ i.val ∧ i.val < 2 * p + 2 + 2 * q ∧ (i.val - (2 * p + 2)) % 2 = 0 ∧ j.val = i.val + 1) ∨
              (2 * p + 2 ≤ j.val ∧ j.val < 2 * p + 2 + 2 * q ∧ (j.val - (2 * p + 2)) % 2 = 0 ∧ i.val = j.val + 1) then
        1 / Real.sqrt 2
      else 0 := by
  dsimp only
  have hi_lt := i.2; have hj_lt := j.2
  unfold randicMatrix
  by_cases c1 : (i.val = 0 ∧ 1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) ∨
      (j.val = 0 ∧ 1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0)
  · have hadj : (subdividedDoubleSunGraph p q 1).Adj i j := by
      change sdsDirAdj p q 1 i.val j.val ∨ sdsDirAdj p q 1 j.val i.val
      rcases c1 with ⟨hi0, hj1, hj2, hjp⟩ | ⟨hj0, hi1, hi2, hip⟩
      · exact Or.inl (sdsDirAdj_c1 hi0 hj1 (by omega) (by omega))
      · exact Or.inr (sdsDirAdj_c1 hj0 hi1 (by omega) (by omega))
    rw [if_pos hadj, if_pos c1]
    rcases c1 with ⟨hi0, hj1, hj2, hjp⟩ | ⟨hj0, hi1, hi2, hip⟩
    · have hdi : (subdividedDoubleSunGraph p q 1).degree i = p + 1 := by
        have heq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [heq]; exact sds_degree_hub1 p q 1
      rw [hdi, sds_degree_mid1 j ⟨hj1, hj2, hjp⟩]; congr 2; push_cast; ring
    · have hdj : (subdividedDoubleSunGraph p q 1).degree j = p + 1 := by
        have heq : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [heq]; exact sds_degree_hub1 p q 1
      rw [sds_degree_mid1 i ⟨hi1, hi2, hip⟩, hdj]; congr 2; push_cast; rfl
  · rw [if_neg c1]
    by_cases c2 : (1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ j.val = i.val + 1) ∨
        (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ i.val = j.val + 1)
    · have hadj : (subdividedDoubleSunGraph p q 1).Adj i j := by
        change sdsDirAdj p q 1 i.val j.val ∨ sdsDirAdj p q 1 j.val i.val
        rcases c2 with ⟨hi1, hi2, hip, hjeq⟩ | ⟨hj1, hj2, hjp, hieq⟩
        · exact Or.inl (sdsDirAdj_c2 hi1 (by omega) (by omega) hjeq)
        · exact Or.inr (sdsDirAdj_c2 hj1 (by omega) (by omega) hieq)
      rw [if_pos hadj, if_pos c2]
      rcases c2 with ⟨hi1, hi2, hip, hjeq⟩ | ⟨hj1, hj2, hjp, hieq⟩
      · rw [sds_degree_mid1 i ⟨hi1, hi2, hip⟩, sds_degree_leaf1 j ⟨by omega, by omega, by omega⟩]
        norm_num
      · rw [sds_degree_leaf1 i ⟨by omega, by omega, by omega⟩, sds_degree_mid1 j ⟨hj1, hj2, hjp⟩]
        norm_num
    · rw [if_neg c2]
      by_cases c3 : (i.val = 0 ∧ j.val = 2 * (p + q + 1)) ∨ (j.val = 0 ∧ i.val = 2 * (p + q + 1))
      · have hadj : (subdividedDoubleSunGraph p q 1).Adj i j := by
          change sdsDirAdj p q 1 i.val j.val ∨ sdsDirAdj p q 1 j.val i.val
          rcases c3 with ⟨hi0, hju⟩ | ⟨hj0, hiu⟩
          · exact Or.inl (sdsDirAdj_c6 le_rfl hi0 hju)
          · exact Or.inr (sdsDirAdj_c6 le_rfl hj0 hiu)
        rw [if_pos hadj, if_pos c3]
        rcases c3 with ⟨hi0, hju⟩ | ⟨hj0, hiu⟩
        · have hdi : (subdividedDoubleSunGraph p q 1).degree i = p + 1 := by
            have heq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [heq]; exact sds_degree_hub1 p q 1
          rw [hdi, sds_degree_subdiv j (by omega)]; congr 2; push_cast; ring
        · have hdj : (subdividedDoubleSunGraph p q 1).degree j = p + 1 := by
            have heq : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [heq]; exact sds_degree_hub1 p q 1
          rw [sds_degree_subdiv i (by omega), hdj]; congr 2; push_cast; rfl
      · rw [if_neg c3]
        by_cases c4 : (i.val = 2 * p + 1 ∧ j.val = 2 * (p + q + 1)) ∨
            (j.val = 2 * p + 1 ∧ i.val = 2 * (p + q + 1))
        · have hadj : (subdividedDoubleSunGraph p q 1).Adj i j := by
            change sdsDirAdj p q 1 i.val j.val ∨ sdsDirAdj p q 1 j.val i.val
            rcases c4 with ⟨hiw, hju⟩ | ⟨hjw, hiu⟩
            · exact Or.inr (sdsDirAdj_c8 le_rfl (by omega) hiw)
            · exact Or.inl (sdsDirAdj_c8 le_rfl (by omega) hjw)
          rw [if_pos hadj, if_pos c4]
          rcases c4 with ⟨hiw, hju⟩ | ⟨hjw, hiu⟩
          · have hdi : (subdividedDoubleSunGraph p q 1).degree i = q + 1 := by
              have heq : i = ⟨2 * p + 1, by omega⟩ := Fin.ext hiw; rw [heq]; exact sds_degree_hub2 p q 1
            rw [hdi, sds_degree_subdiv j (by omega)]; congr 2; push_cast; ring
          · have hdj : (subdividedDoubleSunGraph p q 1).degree j = q + 1 := by
              have heq : j = ⟨2 * p + 1, by omega⟩ := Fin.ext hjw; rw [heq]; exact sds_degree_hub2 p q 1
            rw [sds_degree_subdiv i (by omega), hdj]; congr 2; push_cast; rfl
        · rw [if_neg c4]
          by_cases c5 : (i.val = 2 * p + 1 ∧ 2 * p + 2 ≤ j.val ∧ j.val < 2 * p + 2 + 2 * q ∧ (j.val - (2 * p + 2)) % 2 = 0) ∨
              (j.val = 2 * p + 1 ∧ 2 * p + 2 ≤ i.val ∧ i.val < 2 * p + 2 + 2 * q ∧ (i.val - (2 * p + 2)) % 2 = 0)
          · have hadj : (subdividedDoubleSunGraph p q 1).Adj i j := by
              change sdsDirAdj p q 1 i.val j.val ∨ sdsDirAdj p q 1 j.val i.val
              rcases c5 with ⟨hiw, hj1, hj2, hjp⟩ | ⟨hjw, hi1, hi2, hip⟩
              · have : j.val - (2 * p + 1) = (j.val - (2 * p + 2)) + 1 := by omega
                exact Or.inl (sdsDirAdj_c3 hiw hj1 (by omega) (by omega))
              · have : i.val - (2 * p + 1) = (i.val - (2 * p + 2)) + 1 := by omega
                exact Or.inr (sdsDirAdj_c3 hjw hi1 (by omega) (by omega))
            rw [if_pos hadj, if_pos c5]
            rcases c5 with ⟨hiw, hj1, hj2, hjp⟩ | ⟨hjw, hi1, hi2, hip⟩
            · have hdi : (subdividedDoubleSunGraph p q 1).degree i = q + 1 := by
                have heq : i = ⟨2 * p + 1, by omega⟩ := Fin.ext hiw; rw [heq]; exact sds_degree_hub2 p q 1
              rw [hdi, sds_degree_mid2 j ⟨hj1, hj2, hjp⟩]; congr 2; push_cast; ring
            · have hdj : (subdividedDoubleSunGraph p q 1).degree j = q + 1 := by
                have heq : j = ⟨2 * p + 1, by omega⟩ := Fin.ext hjw; rw [heq]; exact sds_degree_hub2 p q 1
              rw [sds_degree_mid2 i ⟨hi1, hi2, hip⟩, hdj]; congr 2; push_cast; rfl
          · rw [if_neg c5]
            by_cases c6 : (2 * p + 2 ≤ i.val ∧ i.val < 2 * p + 2 + 2 * q ∧ (i.val - (2 * p + 2)) % 2 = 0 ∧ j.val = i.val + 1) ∨
                (2 * p + 2 ≤ j.val ∧ j.val < 2 * p + 2 + 2 * q ∧ (j.val - (2 * p + 2)) % 2 = 0 ∧ i.val = j.val + 1)
            · have hadj : (subdividedDoubleSunGraph p q 1).Adj i j := by
                change sdsDirAdj p q 1 i.val j.val ∨ sdsDirAdj p q 1 j.val i.val
                rcases c6 with ⟨hi1, hi2, hip, hjeq⟩ | ⟨hj1, hj2, hjp, hieq⟩
                · have : i.val - (2 * p + 1) = (i.val - (2 * p + 2)) + 1 := by omega
                  exact Or.inl (sdsDirAdj_c4 hi1 (by omega) (by omega) hjeq)
                · have : j.val - (2 * p + 1) = (j.val - (2 * p + 2)) + 1 := by omega
                  exact Or.inr (sdsDirAdj_c4 hj1 (by omega) (by omega) hieq)
              rw [if_pos hadj, if_pos c6]
              rcases c6 with ⟨hi1, hi2, hip, hjeq⟩ | ⟨hj1, hj2, hjp, hieq⟩
              · rw [sds_degree_mid2 i ⟨hi1, hi2, hip⟩, sds_degree_leaf2 j ⟨by omega, by omega, by omega⟩]
                norm_num
              · rw [sds_degree_leaf2 i ⟨by omega, by omega, by omega⟩, sds_degree_mid2 j ⟨hj1, hj2, hjp⟩]
                norm_num
            · have hnot : ¬(subdividedDoubleSunGraph p q 1).Adj i j := by
                change ¬(sdsDirAdj p q 1 i.val j.val ∨ sdsDirAdj p q 1 j.val i.val)
                unfold sdsDirAdj; dsimp only
                rintro ((⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | h | h | h | h) |
                        (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | h | h | h | h))
                · exact c1 (Or.inl ⟨h1, h2, by omega, by omega⟩)
                · exact c2 (Or.inl ⟨h1, by omega, by omega, h4⟩)
                · have : j.val - (2 * p + 1) = (j.val - (2 * p + 2)) + 1 := by omega
                  exact c5 (Or.inl ⟨h1, h2, by omega, by omega⟩)
                · have : i.val - (2 * p + 1) = (i.val - (2 * p + 2)) + 1 := by omega
                  exact c6 (Or.inl ⟨h1, by omega, by omega, h4⟩)
                · omega
                · exact c3 (Or.inl ⟨h.2.1, h.2.2⟩)
                · omega
                · exact c4 (Or.inr ⟨h.2.2, by omega⟩)
                · exact c1 (Or.inr ⟨h1, h2, by omega, by omega⟩)
                · exact c2 (Or.inr ⟨h1, by omega, by omega, h4⟩)
                · have : i.val - (2 * p + 1) = (i.val - (2 * p + 2)) + 1 := by omega
                  exact c5 (Or.inr ⟨h1, h2, by omega, by omega⟩)
                · have : j.val - (2 * p + 1) = (j.val - (2 * p + 2)) + 1 := by omega
                  exact c6 (Or.inr ⟨h1, by omega, by omega, h4⟩)
                · omega
                · exact c3 (Or.inr ⟨h.2.1, h.2.2⟩)
                · omega
                · exact c4 (Or.inl ⟨h.2.2, by omega⟩)
              rw [if_neg hnot, if_neg c6]

set_option maxHeartbeats 800000 in
/-- **Theorem 2.3(b) (`randicEnergy_subdividedDoubleSun_one`)**:
    For all $p, q \ge 1$, setting $a = \frac{1}{p+1}$ and $b = \frac{1}{q+1}$,
    $$\operatorname{RE}(DS_{p,q}^{(1)}) = 2\left(1 + \sqrt{1 + \sqrt{a + b - ab}}\right) + \sqrt{2}(p + q - 2).$$ -/
theorem randicEnergy_subdividedDoubleSun_one {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    let a := 1 / ((p : ℝ) + 1)
    let b := 1 / ((q : ℝ) + 1)
    randicEnergy (subdividedDoubleSunGraph p q 1) =
      2 * (1 + Real.sqrt (1 + Real.sqrt (a + b - a * b))) + Real.sqrt 2 * ((p : ℝ) + (q : ℝ) - 2) := by
  dsimp only
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hsp_ne : (1 / Real.sqrt p : ℝ) ≠ 0 := by positivity
  have hsq_ne : (1 / Real.sqrt q : ℝ) ≠ 0 := by positivity
  let n := 2 * (p + q + 1) + 1
  let u0 := 2 * (p + q + 1)
  have hfit : 2 * p + 2 + 2 * q ≤ n := by dsimp [n]; omega
  -- 7-column symmetric quotient basis Q7 : Fin n × (Fin 3 ⊕ Fin 4)
  -- Left (Fin 3): 0 = m₁, 1 = u₀ (2*(p+q+1)), 2 = m₂
  -- Right (Fin 4): 0 = l₁, 1 = w₁ (0), 2 = w₂ (2p+1), 3 = l₂
  let Q7 : Matrix (Fin n) (Fin 3 ⊕ Fin 4) ℝ := fun v c =>
    Sum.elim
      (fun r =>
        if r.val = 0 then
          if 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 0 then 1 / Real.sqrt p else 0
        else if r.val = 1 then
          if v.val = 2 * (p + q + 1) then 1 else 0
        else
          if 2 * p + 2 ≤ v.val ∧ v.val < 2 * p + 2 + 2 * q ∧ (v.val - (2 * p + 2)) % 2 = 0
          then 1 / Real.sqrt q else 0)
      (fun r =>
        if r.val = 0 then
          if 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 1 then 1 / Real.sqrt p else 0
        else if r.val = 1 then
          if v.val = 0 then 1 else 0
        else if r.val = 2 then
          if v.val = 2 * p + 1 then 1 else 0
        else
          if 2 * p + 2 ≤ v.val ∧ v.val < 2 * p + 2 + 2 * q ∧ (v.val - (2 * p + 2)) % 2 = 1
          then 1 / Real.sqrt q else 0) c
  have hQTQ : Q7ᵀ * Q7 = 1 := by
    apply orthonormal_of_disjoint_support Q7
    · intro v c₁ c₂ hne
      by_contra hboth
      push_neg at hboth
      rcases hboth with ⟨h1, h2⟩
      have hv_lt := v.2
      rcases c₁ with r₁ | r₁ <;> rcases c₂ with r₂ | r₂ <;>
        fin_cases r₁ <;> fin_cases r₂ <;>
        simp only [Q7, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Fin.val_two,
          fin4_val_three, Nat.reduceEqDiff, ↓reduceIte, ne_eq, ite_eq_right_iff, Classical.not_imp,
          one_ne_zero, hsp_ne, hsq_ne, not_false_eq_true, not_true_eq_false, and_true] at hne h1 h2
      all_goals first | contradiction | omega
    · intro c
      rcases c with r | r <;> fin_cases r <;>
        simp only [Q7, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Fin.val_two,
          fin4_val_three, Nat.reduceEqDiff, ↓reduceIte]
      · exact sum_sq_indicator_parity hp (by dsimp [n]; omega) (by norm_num)
      · exact sum_sq_indicator_singleton (by dsimp [n, u0]; omega)
      · exact sum_sq_indicator_parity hq hfit (by norm_num)
      · exact sum_sq_indicator_parity hp (by dsimp [n]; omega) (by norm_num)
      · exact sum_sq_indicator_singleton (by dsimp [n]; omega)
      · exact sum_sq_indicator_singleton (by dsimp [n]; omega)
      · exact sum_sq_indicator_parity hq hfit (by norm_num)
  have hPQ1 : p2AntiProj n 1 p * Q7 = 0 := by
    apply p2AntiProj_mul_eq_zero (by dsimp [n]; omega) Q7
    intro c
    rcases c with r | r <;> fin_cases r
    · refine ⟨1 / Real.sqrt p, 0, fun v hv => ?_⟩
      simp only [Q7, Sum.elim_inl, Fin.val_zero, ↓reduceIte]
      by_cases hp0 : (v.val - 1) % 2 = 0
      · rw [if_pos ⟨hv.1, hv.2, hp0⟩, if_pos hp0]
      · rw [if_neg (fun hh => hp0 hh.2.2), if_neg hp0]
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q7, Sum.elim_inl, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q7, Sum.elim_inl, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨0, 1 / Real.sqrt p, fun v hv => ?_⟩
      simp only [Q7, Sum.elim_inr, Fin.val_zero, ↓reduceIte]
      by_cases hp0 : (v.val - 1) % 2 = 0
      · have hnot : ¬(1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 1) := by omega
        rw [if_neg hnot, if_pos hp0]
      · have hpos : 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 1 := ⟨hv.1, hv.2, by omega⟩
        rw [if_pos hpos, if_neg hp0]
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q7, Sum.elim_inr, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q7, Sum.elim_inr, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q7, Sum.elim_inr, fin4_val_three, Nat.reduceEqDiff, ↓reduceIte, ite_self]
      exact if_neg (by omega)
  have hPQ2 : p2AntiProj n (2 * p + 2) q * Q7 = 0 := by
    apply p2AntiProj_mul_eq_zero hfit Q7
    intro c
    rcases c with r | r <;> fin_cases r
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q7, Sum.elim_inl, Fin.val_zero, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q7, Sum.elim_inl, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨1 / Real.sqrt q, 0, fun v hv => ?_⟩
      simp only [Q7, Sum.elim_inl, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte]
      by_cases hq0 : (v.val - (2 * p + 2)) % 2 = 0
      · rw [if_pos ⟨hv.1, hv.2, hq0⟩, if_pos hq0]
      · rw [if_neg (fun hh => hq0 hh.2.2), if_neg hq0]
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q7, Sum.elim_inr, Fin.val_zero, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q7, Sum.elim_inr, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨0, 0, fun v hv => ?_⟩
      simp only [Q7, Sum.elim_inr, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte, ite_self]
      exact if_neg (by omega)
    · refine ⟨0, 1 / Real.sqrt q, fun v hv => ?_⟩
      simp only [Q7, Sum.elim_inr, fin4_val_three, Nat.reduceEqDiff, ↓reduceIte]
      by_cases hq0 : (v.val - (2 * p + 2)) % 2 = 0
      · have hnot : ¬(2 * p + 2 ≤ v.val ∧ v.val < 2 * p + 2 + 2 * q ∧ (v.val - (2 * p + 2)) % 2 = 1) := by omega
        rw [if_neg hnot, if_pos hq0]
      · have hpos : 2 * p + 2 ≤ v.val ∧ v.val < 2 * p + 2 + 2 * q ∧ (v.val - (2 * p + 2)) % 2 = 1 :=
          ⟨hv.1, hv.2, by omega⟩
        rw [if_pos hpos, if_neg hq0]
  -- 3×4 biadjacency matrix N1 between {m₁, u₀, m₂} and {l₁, w₁, w₂, l₂}
  let e1 : ℝ := 1 / Real.sqrt 2
  let e2 : ℝ := Real.sqrt ((p : ℝ) / (2 * ((p : ℝ) + 1)))
  let e3 : ℝ := 1 / Real.sqrt (2 * ((p : ℝ) + 1))
  let e4 : ℝ := 1 / Real.sqrt (2 * ((q : ℝ) + 1))
  let e5 : ℝ := Real.sqrt ((q : ℝ) / (2 * ((q : ℝ) + 1)))
  let N1 : Matrix (Fin 3) (Fin 4) ℝ := fun r c =>
    if r.val = 0 ∧ c.val = 0 then e1
    else if r.val = 0 ∧ c.val = 1 then e2
    else if r.val = 1 ∧ c.val = 1 then e3
    else if r.val = 1 ∧ c.val = 2 then e4
    else if r.val = 2 ∧ c.val = 2 then e5
    else if r.val = 2 ∧ c.val = 3 then e1
    else 0
  let M7 : Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ := Matrix.fromBlocks 0 N1 N1ᵀ 0
  have hM7_symm : M7.IsSymm := by
    rw [Matrix.IsSymm]; simp [M7, Matrix.fromBlocks_transpose]
  have he2_div : (1 / Real.sqrt p) * e2 = e3 := by
    dsimp [e2, e3]
    rw [Real.sqrt_div hp_pos.le]
    have hp_sq_ne : (Real.sqrt p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    have hp1_sq_ne : (Real.sqrt (2 * ((p : ℝ) + 1))) ≠ 0 := by positivity
    field_simp [hp_sq_ne, hp1_sq_ne]
  have he5_div : (1 / Real.sqrt q) * e5 = e4 := by
    dsimp [e5, e4]
    rw [Real.sqrt_div hq_pos.le]
    have hq_sq_ne : (Real.sqrt q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hq1_sq_ne : (Real.sqrt (2 * ((q : ℝ) + 1))) ≠ 0 := by positivity
    field_simp [hq_sq_ne, hq1_sq_ne]
  have he1_p : (1 / Real.sqrt p) * e1 * (1 / Real.sqrt p) = 1 / (Real.sqrt 2 * (p : ℝ)) := by
    dsimp [e1]
    have hsq : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    calc (1 / Real.sqrt p) * (1 / Real.sqrt 2) * (1 / Real.sqrt p)
        = (1 / Real.sqrt 2) * ((1 / Real.sqrt p) * (1 / Real.sqrt p)) := by ring
      _ = 1 / (Real.sqrt 2 * (p : ℝ)) := by
          rw [div_mul_div_comm, one_mul, hsq, div_mul_div_comm, one_mul]
  have he1_q : (1 / Real.sqrt q) * e1 * (1 / Real.sqrt q) = 1 / (Real.sqrt 2 * (q : ℝ)) := by
    dsimp [e1]
    have hsq : Real.sqrt q * Real.sqrt q = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
    calc (1 / Real.sqrt q) * (1 / Real.sqrt 2) * (1 / Real.sqrt q)
        = (1 / Real.sqrt 2) * ((1 / Real.sqrt q) * (1 / Real.sqrt q)) := by ring
      _ = 1 / (Real.sqrt 2 * (q : ℝ)) := by
          rw [div_mul_div_comm, one_mul, hsq, div_mul_div_comm, one_mul]
  have hR_decomp : randicMatrix (subdividedDoubleSunGraph p q 1) =
      p2BranchAnti n 1 p + p2BranchAnti n (2 * p + 2) q + Q7 * M7 * Q7ᵀ := by
    ext i j
    simp only [Matrix.add_apply]
    have hfit1 : 1 + 2 * p ≤ n := by dsimp [n]; omega
    rw [randicMatrix_sds1_apply hp hq i j]
    have hQM : (Q7 * M7 * Q7ᵀ) i j =
        (Q7 i (Sum.inl 0) * e1 * Q7 j (Sum.inr 0) + Q7 j (Sum.inl 0) * e1 * Q7 i (Sum.inr 0)) +
        (Q7 i (Sum.inl 0) * e2 * Q7 j (Sum.inr 1) + Q7 j (Sum.inl 0) * e2 * Q7 i (Sum.inr 1)) +
        (Q7 i (Sum.inl 1) * e3 * Q7 j (Sum.inr 1) + Q7 j (Sum.inl 1) * e3 * Q7 i (Sum.inr 1)) +
        (Q7 i (Sum.inl 1) * e4 * Q7 j (Sum.inr 2) + Q7 j (Sum.inl 1) * e4 * Q7 i (Sum.inr 2)) +
        (Q7 i (Sum.inl 2) * e5 * Q7 j (Sum.inr 2) + Q7 j (Sum.inl 2) * e5 * Q7 i (Sum.inr 2)) +
        (Q7 i (Sum.inl 2) * e1 * Q7 j (Sum.inr 3) + Q7 j (Sum.inl 2) * e1 * Q7 i (Sum.inr 3)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fin.sum_univ_three, Fin.sum_univ_four, M7, N1,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, Nat.reduceEqDiff,
        and_self, and_false, false_and, ↓reduceIte]
      ring
    rw [hQM]
    have hi_lt : i.val < 2 * (p + q + 1) + 1 := i.2
    have hj_lt : j.val < 2 * (p + q + 1) + 1 := j.2
    have hi_part : i.val = 0 ∨ (1 ≤ i.val ∧ i.val < 1 + 2 * p) ∨ i.val = 2 * p + 1 ∨
        (2 * p + 2 ≤ i.val ∧ i.val < 2 * p + 2 + 2 * q) ∨ i.val = 2 * (p + q + 1) := by omega
    have hj_part : j.val = 0 ∨ (1 ≤ j.val ∧ j.val < 1 + 2 * p) ∨ j.val = 2 * p + 1 ∨
        (2 * p + 2 ≤ j.val ∧ j.val < 2 * p + 2 + 2 * q) ∨ j.val = 2 * (p + q + 1) := by omega
    have hQ7_0 : ∀ v : Fin n, v.val = 0 →
        Q7 v (Sum.inl 0) = 0 ∧ Q7 v (Sum.inl 1) = 0 ∧ Q7 v (Sum.inl 2) = 0 ∧
        Q7 v (Sum.inr 0) = 0 ∧ Q7 v (Sum.inr 1) = 1 ∧ Q7 v (Sum.inr 2) = 0 ∧ Q7 v (Sum.inr 3) = 0 := by
      intro v hv
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Q7, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Fin.val_two,
          fin4_val_three, Nat.reduceEqDiff, ↓reduceIte, hv, u0]
      all_goals exact if_neg (by omega)
    have hQ7_w : ∀ v : Fin n, v.val = 2 * p + 1 →
        Q7 v (Sum.inl 0) = 0 ∧ Q7 v (Sum.inl 1) = 0 ∧ Q7 v (Sum.inl 2) = 0 ∧
        Q7 v (Sum.inr 0) = 0 ∧ Q7 v (Sum.inr 1) = 0 ∧ Q7 v (Sum.inr 2) = 1 ∧ Q7 v (Sum.inr 3) = 0 := by
      intro v hv
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Q7, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Fin.val_two,
          fin4_val_three, Nat.reduceEqDiff, ↓reduceIte, hv, u0]
      all_goals exact if_neg (by omega)
    have hQ7_u : ∀ v : Fin n, v.val = 2 * (p + q + 1) →
        Q7 v (Sum.inl 0) = 0 ∧ Q7 v (Sum.inl 1) = 1 ∧ Q7 v (Sum.inl 2) = 0 ∧
        Q7 v (Sum.inr 0) = 0 ∧ Q7 v (Sum.inr 1) = 0 ∧ Q7 v (Sum.inr 2) = 0 ∧ Q7 v (Sum.inr 3) = 0 := by
      intro v hv
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Q7, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Fin.val_two,
          fin4_val_three, Nat.reduceEqDiff, ↓reduceIte, hv, u0]
      all_goals exact if_neg (by omega)
    have hQ7_b1 : ∀ v : Fin n, 1 ≤ v.val ∧ v.val < 1 + 2 * p →
        Q7 v (Sum.inl 0) = (if (v.val - 1) % 2 = 0 then 1 / Real.sqrt p else 0) ∧
        Q7 v (Sum.inl 1) = 0 ∧ Q7 v (Sum.inl 2) = 0 ∧
        Q7 v (Sum.inr 0) = (if (v.val - 1) % 2 = 1 then 1 / Real.sqrt p else 0) ∧
        Q7 v (Sum.inr 1) = 0 ∧ Q7 v (Sum.inr 2) = 0 ∧ Q7 v (Sum.inr 3) = 0 := by
      intro v hv
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Q7, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Fin.val_two,
          fin4_val_three, Nat.reduceEqDiff, ↓reduceIte, hv.1, hv.2, true_and, u0]
      all_goals exact if_neg (by omega)
    have hQ7_b2 : ∀ v : Fin n, 2 * p + 2 ≤ v.val ∧ v.val < 2 * p + 2 + 2 * q →
        Q7 v (Sum.inl 0) = 0 ∧ Q7 v (Sum.inl 1) = 0 ∧
        Q7 v (Sum.inl 2) = (if (v.val - (2 * p + 2)) % 2 = 0 then 1 / Real.sqrt q else 0) ∧
        Q7 v (Sum.inr 0) = 0 ∧ Q7 v (Sum.inr 1) = 0 ∧ Q7 v (Sum.inr 2) = 0 ∧
        Q7 v (Sum.inr 3) = (if (v.val - (2 * p + 2)) % 2 = 1 then 1 / Real.sqrt q else 0) := by
      intro v hv
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Q7, Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, Fin.val_two,
          fin4_val_three, Nat.reduceEqDiff, ↓reduceIte, hv.1, hv.2, true_and, u0]
      all_goals exact if_neg (by omega)
    clear hQTQ hPQ1 hPQ2 M7 hM7_symm hQM
    rcases hi_part with hi0 | hi_b1 | hiw | hi_b2 | hiu <;>
    rcases hj_part with hj0 | hj_b1 | hjw | hj_b2 | hju
    · rcases hQ7_0 i hi0 with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_0 j hj0 with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ7_0 i hi0 with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_b1 j hj_b1 with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      by_cases hjp1 : (j.val - 1) % 2 = 0
      · rw [if_pos (by omega), if_pos hjp1]
        simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, he2_div, e3]
      · rw [if_neg hjp1]
        simp only [mul_zero, zero_mul, add_zero, zero_add]
        repeat rw [if_neg (by omega)]
    · rcases hQ7_0 i hi0 with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_w j hjw with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ7_0 i hi0 with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_b2 j hj_b2 with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ7_0 i hi0 with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_u j hju with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, e3]
    · rcases hQ7_b1 i hi_b1 with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_0 j hj0 with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      by_cases hip1 : (i.val - 1) % 2 = 0
      · rw [if_pos (by omega), if_pos hip1]
        simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, he2_div, e3]
      · rw [if_neg hip1]
        simp only [mul_zero, zero_mul, add_zero, zero_add]
        repeat rw [if_neg (by omega)]
    · rcases hQ7_b1 i hi_b1 with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_b1 j hj_b1 with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      dsimp only [e1]
      rw [p2SymPair_eval hp, p2BranchAnti_add_symMode hp hfit1 i j hi_b1 hj_b1,
          if_neg (by omega)]
      by_cases hcond : (1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ j.val = i.val + 1) ∨
          (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ i.val = j.val + 1)
      · rw [if_pos hcond, if_pos (by omega)]
      · rw [if_neg hcond, if_neg (by omega)]
        repeat rw [if_neg (by omega)]
    · rcases hQ7_b1 i hi_b1 with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_w j hjw with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ7_b1 i hi_b1 with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_b2 j hj_b2 with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ7_b1 i hi_b1 with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_u j hju with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ7_w i hiw with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_0 j hj0 with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ7_w i hiw with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_b1 j hj_b1 with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ7_w i hiw with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_w j hjw with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ7_w i hiw with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_b2 j hj_b2 with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      by_cases hjp2 : (j.val - (2 * p + 2)) % 2 = 0
      · rw [if_pos (by omega), if_pos hjp2]
        simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, he5_div, e4]
      · rw [if_neg hjp2]
        simp only [mul_zero, zero_mul, add_zero, zero_add]
        repeat rw [if_neg (by omega)]
    · rcases hQ7_w i hiw with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_u j hju with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, e4]
    · rcases hQ7_b2 i hi_b2 with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_0 j hj0 with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ7_b2 i hi_b2 with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_b1 j hj_b1 with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ7_b2 i hi_b2 with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_w j hjw with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      by_cases hip2 : (i.val - (2 * p + 2)) % 2 = 0
      · rw [if_pos (by omega), if_pos hip2]
        simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, he5_div, e4]
      · rw [if_neg hip2]
        simp only [mul_zero, zero_mul, add_zero, zero_add]
        repeat rw [if_neg (by omega)]
    · rcases hQ7_b2 i hi_b2 with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_b2 j hj_b2 with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      dsimp only [e1]
      rw [p2SymPair_eval hq, p2BranchAnti_add_symMode hq hfit i j hi_b2 hj_b2,
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
      by_cases hcond : (2 * p + 2 ≤ i.val ∧ i.val < 2 * p + 2 + 2 * q ∧ (i.val - (2 * p + 2)) % 2 = 0 ∧ j.val = i.val + 1) ∨
          (2 * p + 2 ≤ j.val ∧ j.val < 2 * p + 2 + 2 * q ∧ (j.val - (2 * p + 2)) % 2 = 0 ∧ i.val = j.val + 1)
      · rw [if_pos hcond, if_pos (by omega)]
      · rw [if_neg hcond, if_neg (by omega)]
    · rcases hQ7_b2 i hi_b2 with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_u j hju with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ7_u i hiu with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_0 j hj0 with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, e3]
    · rcases hQ7_u i hiu with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_b1 j hj_b1 with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ7_u i hiu with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_w j hjw with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, e4]
    · rcases hQ7_u i hiu with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_b2 j hj_b2 with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
    · rcases hQ7_u i hiu with ⟨qi0, qi1, qi2, qi3, qi4, qi5, qi6⟩
      rcases hQ7_u j hju with ⟨qj0, qj1, qj2, qj3, qj4, qj5, qj6⟩
      rw [p2BranchAnti_eq_zero_of_not_mem hp hfit1 i j (by omega),
          p2BranchAnti_eq_zero_of_not_mem hq hfit i j (by omega),
          qi0, qi1, qi2, qi3, qi4, qi5, qi6, qj0, qj1, qj2, qj3, qj4, qj5, qj6]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      repeat rw [if_neg (by omega)]
  rw [randicEnergy_of_two_p2_quotient (subdividedDoubleSunGraph p q 1) hp hq hfit Q7 hQTQ hPQ1 hPQ2 M7 hM7_symm hR_decomp]
  -- Evaluate nuclearNorm M7 via 3×3 matrix E1 = (N1ᵀ)ᴴ * (N1ᵀ) = N1 * N1ᵀ
  let a : ℝ := 1 / ((p : ℝ) + 1)
  let b : ℝ := 1 / ((q : ℝ) + 1)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hM7_norm : nuclearNorm M7 =
      2 * (1 + Real.sqrt (1 + Real.sqrt (a + b - a * b))) := by
    rw [nuclearNorm_bipartite N1]
    have hNT_eq : Matrix.trace (posSemidef_conjTranspose_mul_self_real N1).sqrt =
        Matrix.trace (posSemidef_conjTranspose_mul_self_real N1ᵀ).sqrt :=
      (nuclearNorm_transpose N1).symm
    rw [hNT_eq]
    let hE1 := posSemidef_conjTranspose_mul_self_real N1ᵀ
    let E1 : Matrix (Fin 3) (Fin 3) ℝ := N1ᵀᴴ * N1ᵀ
    -- Squares and products of e1 .. e5
    have hs1 : e1 * e1 = 1 / 2 := by
      dsimp [e1]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    have hs2 : e2 * e2 = (p : ℝ) / (2 * ((p : ℝ) + 1)) := by
      dsimp [e2]; exact Real.mul_self_sqrt (by positivity)
    have hs3 : e3 * e3 = a / 2 := by
      dsimp [e3, a]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
      field_simp [hp1_pos.ne']; ring
    have hs4 : e4 * e4 = b / 2 := by
      dsimp [e4, b]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
      field_simp [hq1_pos.ne']; ring
    have hs5 : e5 * e5 = (q : ℝ) / (2 * ((q : ℝ) + 1)) := by
      dsimp [e5]; exact Real.mul_self_sqrt (by positivity)
    have hp23 : e2 * e3 = Real.sqrt p / (2 * ((p : ℝ) + 1)) := by
      dsimp [e2, e3]
      rw [Real.sqrt_div hp_pos.le, div_mul_div_comm, mul_one, Real.mul_self_sqrt (by positivity)]
    have hp45 : e4 * e5 = Real.sqrt q / (2 * ((q : ℝ) + 1)) := by
      dsimp [e4, e5]
      rw [Real.sqrt_div hq_pos.le, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
    have hE1_entries :
        E1 0 0 = 1 - a / 2 ∧ E1 0 1 = Real.sqrt p / (2 * ((p : ℝ) + 1)) ∧ E1 0 2 = 0 ∧
        E1 1 0 = Real.sqrt p / (2 * ((p : ℝ) + 1)) ∧ E1 1 1 = (a + b) / 2 ∧
        E1 1 2 = Real.sqrt q / (2 * ((q : ℝ) + 1)) ∧
        E1 2 0 = 0 ∧ E1 2 1 = Real.sqrt q / (2 * ((q : ℝ) + 1)) ∧ E1 2 2 = 1 - b / 2 := by
      have hexp : ∀ r c : Fin 3, E1 r c = ∑ x : Fin 4, N1 r x * N1 c x := by
        intro r c
        simp [E1, real_conjTranspose_eq_transpose, Matrix.mul_apply]
      simp only [hexp, Fin.sum_univ_four, N1, Fin.val_zero, Fin.val_one, Fin.val_two,
        fin4_val_three, Nat.reduceEqDiff, and_self, and_false, false_and, ↓reduceIte]
      refine ⟨?_, ?_, by ring, ?_, ?_, ?_, by ring, ?_, ?_⟩
      · rw [hs1, hs2]; dsimp [a]; field_simp [hp1_pos.ne']; ring
      · linarith [hp23]
      · rw [mul_comm e3 e2]; linarith [hp23]
      · rw [hs3, hs4]; ring
      · linarith [hp45]
      · rw [mul_comm e5 e4]; linarith [hp45]
      · rw [hs5, hs1]; dsimp [b]; field_simp [hq1_pos.ne']; ring
    rcases hE1_entries with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
    let u1 : Fin 3 → ℝ := fun i =>
      if i.val = 0 then Real.sqrt p else if i.val = 1 then 1 else Real.sqrt q
    have hu1_nz : u1 ≠ 0 := by
      intro h0; have := congr_fun h0 1
      simp only [u1, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte, Pi.zero_apply] at this
      exact one_ne_zero this
    have hu1_eig : E1 *ᵥ u1 = u1 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, u1,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte]
      fin_cases r
      · change E1 0 0 * Real.sqrt p + E1 0 1 * 1 + E1 0 2 * Real.sqrt q = Real.sqrt p
        rw [h00, h01, h02]; dsimp [a]; field_simp [hp1_pos.ne']; ring
      · change E1 1 0 * Real.sqrt p + E1 1 1 * 1 + E1 1 2 * Real.sqrt q = 1
        rw [h10, h11, h12]
        rw [div_mul_eq_mul_div (Real.sqrt p), Real.mul_self_sqrt hp_pos.le,
          div_mul_eq_mul_div (Real.sqrt q), Real.mul_self_sqrt hq_pos.le]
        dsimp [a, b]
        field_simp [hp1_pos.ne', hq1_pos.ne']; ring
      · change E1 2 0 * Real.sqrt p + E1 2 1 * 1 + E1 2 2 * Real.sqrt q = Real.sqrt q
        rw [h20, h21, h22]; dsimp [b]; field_simp [hq1_pos.ne']; ring
    rw [trace_psdSqrt_fin3_of_eigenvalue_one hE1 hu1_nz hu1_eig]
    have htrE1 : Matrix.trace E1 = 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, h00, h11, h22]; ring
    have hdetE1 : E1.det = (a + b - a * b) / 4 := by
      rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
      have hsq_p : (Real.sqrt p / (2 * ((p : ℝ) + 1))) * (Real.sqrt p / (2 * ((p : ℝ) + 1))) =
          a * (1 - a) / 4 := by
        rw [div_mul_div_comm, Real.mul_self_sqrt hp_pos.le]
        have ha1 : 1 - a = (p : ℝ) / ((p : ℝ) + 1) := by
          dsimp [a]; field_simp [hp1_pos.ne']
        rw [ha1]; dsimp [a]; rw [div_mul_div_comm, one_mul, div_div]; congr 1; ring
      have hsq_q : (Real.sqrt q / (2 * ((q : ℝ) + 1))) * (Real.sqrt q / (2 * ((q : ℝ) + 1))) =
          b * (1 - b) / 4 := by
        rw [div_mul_div_comm, Real.mul_self_sqrt hq_pos.le]
        have hb1 : 1 - b = (q : ℝ) / ((q : ℝ) + 1) := by
          dsimp [b]; field_simp [hq1_pos.ne']
        rw [hb1]; dsimp [b]; rw [div_mul_div_comm, one_mul, div_div]; congr 1; ring
      linear_combination -(1 - a / 2) * hsq_q - (1 - b / 2) * hsq_p
    have hab_nonneg : 0 ≤ a + b - a * b := by
      have ha1 : a ≤ 1 := by dsimp [a]; rw [div_le_one hp1_pos]; linarith
      nlinarith
    rw [htrE1, hdetE1, Real.sqrt_div hab_nonneg, (by norm_num : Real.sqrt 4 = (2 : ℝ))]
    congr 2; ring
  rw [hM7_norm]; dsimp [a, b]; ring

/-- **Theorem 2.3(b) (Strict Suboptimality of $DS_{p,q}^{(1)}$)**:
    For all $p, q \ge 1$, $\operatorname{RE}(DS_{p,q}^{(1)}) < \operatorname{RE}(S_{p+q+1})$. -/
theorem randicEnergy_subdividedDoubleSun_one_lt {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    randicEnergy (subdividedDoubleSunGraph p q 1) < randicEnergy (sunGraph (p + q + 1)) := by
  rw [randicEnergy_subdividedDoubleSun_one hp hq, randicEnergy_sunGraph (by omega)]
  set a : ℝ := 1 / ((p : ℝ) + 1)
  set b : ℝ := 1 / ((q : ℝ) + 1)
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hb0 : 0 < b := by dsimp [b]; positivity
  have ha1 : a < 1 := by
    dsimp [a]; rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hb1 : b < 1 := by
    dsimp [b]; rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hab_nonneg : 0 ≤ a + b - a * b := by nlinarith
  have hab_lt1 : a + b - a * b < 1 := by
    have : 1 - (a + b - a * b) = (1 - a) * (1 - b) := by ring
    nlinarith
  have hsq1 : Real.sqrt (a + b - a * b) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hab_nonneg hab_lt1
  have hsq2 : Real.sqrt (1 + Real.sqrt (a + b - a * b)) < Real.sqrt 2 :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  push_cast
  linarith

theorem gfbStrict_subdividedDoubleSun_one {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    GFBConjectureStrict (subdividedDoubleSunGraph p q 1) := by
  unfold GFBConjectureStrict
  rw [Fintype.card_fin]
  have hodd : (2 * (p + q + 1) + 1) % 2 = 1 := by omega
  unfold gfbRef
  rw [if_pos hodd]
  have hidx : (2 * (p + q + 1) + 1 - 1) / 2 = p + q + 1 := by omega
  rw [hidx]
  exact randicEnergy_subdividedDoubleSun_one_lt hp hq

end RandicEnergy
