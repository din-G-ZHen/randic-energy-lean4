import RandicEnergy.SpectralTools
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Paths and Cycles: Exact Spectra and Sharp Asymptotic Envelopes (Section 2, Lemma 2.2)

This module proves **Lemma 2.2 (`lem:PC`)** of the paper in full:
1. Exact Randić spectrum and energy of cycles $C_m$ ($m \ge 3$):
   $$\operatorname{RE}(C_m) = \sum_{k=0}^{m-1} \left|\cos\frac{2\pi k}{m}\right|
     = \frac{2\sin((2r+1)\pi/m)}{\sin(\pi/m)} \le \frac{2}{\sin(\pi/m)} < \frac{2m}{\pi} + 1,$$
   where $r = \lfloor(m-1)/4\rfloor$, with equality in $\le 2/\sin(\pi/m)$ iff $m \equiv 2 \pmod 4$.
2. Exact Randić spectrum and energy of paths $P_n$ ($n \ge 3$):
   $$\operatorname{RE}(P_n) = \sum_{k=0}^{n-1} \left|\cos\frac{k\pi}{n-1}\right|
     = 1 + \frac{1}{2}\operatorname{RE}(C_{2n-2}) \le 1 + \frac{1}{\sin(\pi/(2n-2))} < \frac{2n}{\pi} + 1.$$
3. Sharp consequences:
   - $\operatorname{RE}(C_n) < n/\sqrt{2}$ and $\operatorname{RE}(P_n) < n/\sqrt{2}$ for $n = 3$ and all $n \ge 5$;
   - $\operatorname{RE}(C_n) < 4 + (n-6)/\sqrt{2}$ and $\operatorname{RE}(P_n) < 4 + (n-6)/\sqrt{2}$ for all $n \ge 18$.
-/

namespace RandicEnergy

open scoped Matrix BigOperators

/-! ## 1. Neighbor Structure and Randić Matrix of `cycleGraph m` ($m \ge 3$) -/

def cycNext {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩

def cycPrev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩

lemma cycNext_val {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (cycNext hm i).val = if i.val + 1 = m then 0 else i.val + 1 := by
  dsimp [cycNext]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma cycPrev_val {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (cycPrev hm i).val = if i.val = 0 then m - 1 else i.val - 1 := by
  dsimp [cycPrev]
  split_ifs with h
  · rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · have heq : i.val + m - 1 = m + (i.val - 1) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

lemma cycNext_ne_self {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : cycNext hm i ≠ i := by
  intro h
  have hv := congr_arg Fin.val h
  rw [cycNext_val hm] at hv
  split_ifs at hv <;> omega

lemma cycPrev_ne_self {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : cycPrev hm i ≠ i := by
  intro h
  have hv := congr_arg Fin.val h
  rw [cycPrev_val hm] at hv
  split_ifs at hv <;> omega

lemma cycNext_ne_cycPrev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : cycNext hm i ≠ cycPrev hm i := by
  intro h
  have hv := congr_arg Fin.val h
  rw [cycNext_val hm, cycPrev_val hm] at hv
  split_ifs at hv <;> omega

lemma cycleGraph_adj_iff {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (cycleGraph m).Adj i j ↔ j = cycNext hm i ∨ j = cycPrev hm i := by
  unfold cycleGraph
  simp only [Fin.ext_iff, cycNext_val hm, cycPrev_val hm]
  have hmod_i : (i.val + 1) % m = if i.val + 1 = m then 0 else i.val + 1 := by
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hmod_j : (j.val + 1) % m = if j.val + 1 = m then 0 else j.val + 1 := by
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod_i, hmod_j]
  split_ifs <;> omega

lemma cycleGraph_neighborFinset {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (cycleGraph m).neighborFinset i = {cycNext hm i, cycPrev hm i} := by
  ext j
  simp [SimpleGraph.mem_neighborFinset, cycleGraph_adj_iff hm]

lemma cycleGraph_degree {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (cycleGraph m).degree i = 2 := by
  rw [← (cycleGraph m).card_neighborFinset_eq_degree, cycleGraph_neighborFinset hm]
  exact Finset.card_pair (cycNext_ne_cycPrev hm i)

lemma randicMatrix_cycleGraph_apply {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    randicMatrix (cycleGraph m) i j =
      if j = cycNext hm i ∨ j = cycPrev hm i then (1 / 2 : ℝ) else 0 := by
  unfold randicMatrix
  by_cases h : (cycleGraph m).Adj i j
  · have h' := (cycleGraph_adj_iff hm i j).mp h
    rw [if_pos h, if_pos h', cycleGraph_degree hm i, cycleGraph_degree hm j]
    have h4 : ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  · have h' : ¬(j = cycNext hm i ∨ j = cycPrev hm i) := fun hh => h ((cycleGraph_adj_iff hm i j).mpr hh)
    rw [if_neg h, if_neg h']

/-! ## 2. Complex DFT Diagonalization of `cycleGraph m` -/

noncomputable def dftMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  fun j k => (1 / Real.sqrt m : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (m : ℂ))

lemma dftMatrix_unitary {m : ℕ} (hm : 1 ≤ m) :
    (dftMatrix m)ᴴ * dftMatrix m = 1 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_c : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  ext k₁ k₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftMatrix]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [Matrix.one_apply_eq]
    have hterm : ∀ j : Fin m,
        star ((1 / Real.sqrt m : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k₁.val : ℂ) / (m : ℂ))) *
          ((1 / Real.sqrt m : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k₁.val : ℂ) / (m : ℂ))) =
          (1 / (m : ℂ)) := by
      intro j
      rw [RCLike.star_def, map_mul, ← Complex.exp_conj]
      have hconj_s : (starRingEnd ℂ) (1 / (Real.sqrt m : ℂ)) = 1 / (Real.sqrt m : ℂ) := by
        simp
      have hconj_e : (starRingEnd ℂ)
          (2 * Real.pi * Complex.I * (j.val : ℂ) * (k₁.val : ℂ) / (m : ℂ)) =
          -(2 * Real.pi * Complex.I * (j.val : ℂ) * (k₁.val : ℂ) / (m : ℂ)) := by
        simp [Complex.conj_I, map_ofNat]; ring
      rw [hconj_s, hconj_e]
      have hexp1 : Complex.exp (-(2 * Real.pi * Complex.I * (j.val : ℂ) * (k₁.val : ℂ) / (m : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k₁.val : ℂ) / (m : ℂ)) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      calc (1 / (Real.sqrt m : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (j.val : ℂ) * (k₁.val : ℂ) / (m : ℂ))) *
            ((1 / (Real.sqrt m : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k₁.val : ℂ) / (m : ℂ)))
          = (1 / (Real.sqrt m : ℂ)) * (1 / (Real.sqrt m : ℂ)) *
              (Complex.exp (-(2 * Real.pi * Complex.I * (j.val : ℂ) * (k₁.val : ℂ) / (m : ℂ))) *
                Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k₁.val : ℂ) / (m : ℂ))) := by ring
        _ = (1 / (Real.sqrt m : ℂ)) * (1 / (Real.sqrt m : ℂ)) := by rw [hexp1, mul_one]
        _ = 1 / (m : ℂ) := by
            have hsq : (Real.sqrt m) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
            have hsq_c : ((Real.sqrt m : ℂ)) * (Real.sqrt m : ℂ) = (m : ℂ) := by
              exact_mod_cast (sq (Real.sqrt m)).symm.trans hsq
            rw [div_mul_div_comm, one_mul, hsq_c]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_self hm_c]
  · rw [Matrix.one_apply_ne hk]
    let d : ℤ := (k₂.val : ℤ) - (k₁.val : ℤ)
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (m : ℂ))
    have hterm : ∀ j : Fin m,
        star ((1 / Real.sqrt m : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k₁.val : ℂ) / (m : ℂ))) *
          ((1 / Real.sqrt m : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k₂.val : ℂ) / (m : ℂ))) =
          ((1 / Real.sqrt m : ℂ) * (1 / Real.sqrt m : ℂ)) * ω ^ j.val := by
      intro j
      rw [RCLike.star_def, map_mul, ← Complex.exp_conj]
      have hconj_s : (starRingEnd ℂ) (1 / (Real.sqrt m : ℂ)) = 1 / (Real.sqrt m : ℂ) := by simp
      have hconj_e : (starRingEnd ℂ)
          (2 * Real.pi * Complex.I * (j.val : ℂ) * (k₁.val : ℂ) / (m : ℂ)) =
          -(2 * Real.pi * Complex.I * (j.val : ℂ) * (k₁.val : ℂ) / (m : ℂ)) := by
        simp [Complex.conj_I, map_ofNat]; ring
      rw [hconj_s, hconj_e]
      have hpow : ω ^ j.val =
          Complex.exp (-(2 * Real.pi * Complex.I * (j.val : ℂ) * (k₁.val : ℂ) / (m : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k₂.val : ℂ) / (m : ℂ)) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        simp only [d, Int.cast_sub, Int.cast_natCast]
        ring
      rw [hpow]; ring
    simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => ω ^ j) m]
    have hω_ne_one : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have h_eq_c : (d : ℂ) = (q : ℂ) * (m : ℂ) := by
        have hmul : (2 * Real.pi * Complex.I) * (d : ℂ) =
            (2 * Real.pi * Complex.I) * ((q : ℂ) * (m : ℂ)) := by
          calc (2 * Real.pi * Complex.I) * (d : ℂ)
              = (2 * Real.pi * Complex.I * (d : ℂ) / (m : ℂ)) * (m : ℂ) := by field_simp [hm_c]
            _ = (↑q * (2 * Real.pi * Complex.I)) * (m : ℂ) := by rw [hq]
            _ = (2 * Real.pi * Complex.I) * ((q : ℂ) * (m : ℂ)) := by ring
        exact mul_left_cancel₀ h2pi_ne hmul
      have h_eq_z : d = q * (m : ℤ) := by exact_mod_cast h_eq_c
      have hd_ne : d ≠ 0 := by
        dsimp [d]
        intro h0
        apply hk
        ext; omega
      have hd_lt : |d| < (m : ℤ) := by
        dsimp [d]
        rw [abs_lt]; constructor <;> omega
      rcases eq_or_ne q 0 with rfl | hq0
      · simp at h_eq_z; exact hd_ne h_eq_z
      · have hge : (m : ℤ) ≤ |d| := by
          rw [h_eq_z, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ m)]
          have : 1 ≤ |q| := Int.one_le_abs hq0
          nlinarith
        omega
    have hω_pow : ω ^ m = 1 := by
      dsimp [ω]
      rw [← Complex.exp_nat_mul]
      have hsimp : (m : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (m : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hm_c]; ring
      rw [hsimp]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [geom_sum_eq hω_ne_one, hω_pow, sub_self, zero_div, mul_zero]

/-- Exact eigenvalue sum formula for `cycleGraph m` ($m \ge 3$). -/
theorem randicEnergy_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    randicEnergy (cycleGraph m) =
      ∑ k : Fin m, |Real.cos (2 * Real.pi * (k.val : ℝ) / (m : ℝ))| := by
  have hm_c : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [randicEnergy_eq_nuclearNorm]
  apply nuclearNorm_eq_sum_abs_of_complex_unitary (randicMatrix_isSymm _) (dftMatrix m)
    (fun k => Real.cos (2 * Real.pi * (k.val : ℝ) / (m : ℝ)))
    (dftMatrix_unitary (by omega))
  ext j k
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  have hrow : ∀ x : Fin m,
      ((randicMatrix (cycleGraph m)).map Complex.ofReal) j x * dftMatrix m x k =
        if x = cycNext hm j ∨ x = cycPrev hm j then (1 / 2 : ℂ) * dftMatrix m x k else 0 := by
    intro x
    simp only [Matrix.map_apply, randicMatrix_cycleGraph_apply hm j x]
    split_ifs <;> simp
  simp_rw [hrow]
  have hne := cycNext_ne_cycPrev hm j
  have hsum2 : (∑ x : Fin m, if x = cycNext hm j ∨ x = cycPrev hm j then
        (1 / 2 : ℂ) * dftMatrix m x k else 0) =
      (1 / 2 : ℂ) * (dftMatrix m (cycNext hm j) k + dftMatrix m (cycPrev hm j) k) := by
    have hfilt : (Finset.univ.filter fun x : Fin m => x = cycNext hm j ∨ x = cycPrev hm j) =
        {cycNext hm j, cycPrev hm j} := by ext x; simp
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne, mul_add]
  rw [hsum2]
  -- Evaluate dftMatrix at cycNext and cycPrev
  have hexp_mul : ∀ a b c : ℂ, (a * Complex.exp b) * Complex.exp c = a * Complex.exp (b + c) := by
    intros; rw [mul_assoc, Complex.exp_add]
  have hnext : dftMatrix m (cycNext hm j) k =
      dftMatrix m j k * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ)) := by
    unfold dftMatrix
    rw [hexp_mul, cycNext_val hm]
    split_ifs with hj
    · simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_add]
      have hj_c : ((j.val : ℂ) + 1) = (m : ℂ) := by exact_mod_cast hj
      have hexp : 2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (m : ℂ) +
          2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ) =
          (k.val : ℂ) * (2 * Real.pi * Complex.I) := by
        calc _ = 2 * Real.pi * Complex.I * ((j.val : ℂ) + 1) * (k.val : ℂ) / (m : ℂ) := by ring
          _ = 2 * Real.pi * Complex.I * (m : ℂ) * (k.val : ℂ) / (m : ℂ) := by rw [hj_c]
          _ = (k.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hm_c]; ring
      rw [hexp, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_zero]
    · push_neg at hj
      congr 2
      push_cast
      ring
  have hprev : dftMatrix m (cycPrev hm j) k =
      dftMatrix m j k * Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ))) := by
    unfold dftMatrix
    rw [hexp_mul, cycPrev_val hm]
    split_ifs with hj
    · have hj0 : (j.val : ℂ) = 0 := by exact_mod_cast hj
      have hm1 : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      simp only [hj0, hm1, mul_zero, zero_mul, zero_div, zero_add]
      have hexp : 2 * Real.pi * Complex.I * ((m : ℂ) - 1) * (k.val : ℂ) / (m : ℂ) =
          (k.val : ℂ) * (2 * Real.pi * Complex.I) +
            (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ))) := by
        field_simp [hm_c]; ring
      rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
    · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj
      have hj_sub : ((j.val - 1 : ℕ) : ℂ) = (j.val : ℂ) - 1 := by
        rw [Nat.cast_sub hj1, Nat.cast_one]
      rw [hj_sub]
      congr 2
      ring
  rw [hnext, hprev]
  set θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (m : ℝ)
  have hθ_c : (θ : ℂ) * Complex.I = 2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ) := by
    dsimp [θ]; push_cast; ring
  rw [← hθ_c]
  simp only [Complex.ofReal_cos, Complex.cos, neg_mul]
  ring

/-! ## 3. Dirichlet Kernel Closed Form and Linear / $\sqrt{2}$ Upper Bounds for $C_m$ -/

/-- Telescoping Dirichlet kernel identity: $\sin\alpha \cdot (1 + 2\sum_{k=1}^r \cos(2k\alpha)) = \sin((2r+1)\alpha)$. -/
lemma dirichlet_kernel_sin (α : ℝ) (r : ℕ) :
    Real.sin α * (1 + 2 * ∑ k ∈ Finset.Icc 1 r, Real.cos (2 * (k : ℝ) * α)) =
      Real.sin ((2 * (r : ℝ) + 1) * α) := by
  induction r with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by decide
    rw [hempty]; simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hlin : Real.sin α * (1 + 2 * (Real.cos (2 * ((r + 1 : ℕ) : ℝ) * α) +
          ∑ k ∈ Finset.Icc 1 r, Real.cos (2 * (k : ℝ) * α))) =
        Real.sin α * (1 + 2 * ∑ k ∈ Finset.Icc 1 r, Real.cos (2 * (k : ℝ) * α)) +
          2 * Real.cos (2 * ((r : ℝ) + 1) * α) * Real.sin α := by
      push_cast; ring
    rw [hlin, ih]
    have hprod : 2 * Real.cos (2 * ((r : ℝ) + 1) * α) * Real.sin α =
        Real.sin ((2 * ((r + 1 : ℕ) : ℝ) + 1) * α) - Real.sin ((2 * (r : ℝ) + 1) * α) := by
      have ha : (2 * ((r + 1 : ℕ) : ℝ) + 1) * α = 2 * ((r : ℝ) + 1) * α + α := by push_cast; ring
      have hb : (2 * (r : ℝ) + 1) * α = 2 * ((r : ℝ) + 1) * α - α := by ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    linarith

/-- Sum of $\cos(2\pi k / m)$ over $0 \le k < m$ vanishes for $m \ge 2$. -/
lemma sum_cos_two_pi_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    ∑ k : Fin m, Real.cos (2 * Real.pi * (k.val : ℝ) / (m : ℝ)) = 0 := by
  have hu := dftMatrix_unitary (by omega : 1 ≤ m)
  let k0 : Fin m := ⟨0, by omega⟩
  let k1 : Fin m := ⟨1, by omega⟩
  have hne : k0 ≠ k1 := by intro h; have := congr_arg Fin.val h; simp [k0, k1] at this
  have h01 := congr_fun (congr_fun hu k0) k1
  rw [Matrix.one_apply_ne hne] at h01
  have hre := congr_arg Complex.re h01
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftMatrix, k0, k1,
    Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, Nat.cast_one,
    Complex.zero_re] at hre
  rw [complex_re_sum] at hre
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hterm : ∀ j : Fin m,
      (star (1 / (Real.sqrt m : ℂ)) *
        ((1 / (Real.sqrt m : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (m : ℂ)))).re =
        (1 / (m : ℝ)) * Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) := by
    intro j
    have hconj : star (1 / (Real.sqrt m : ℂ)) = (1 / Real.sqrt m : ℝ) := by simp
    have hmul : star (1 / (Real.sqrt m : ℂ)) *
        ((1 / (Real.sqrt m : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (m : ℂ))) =
        ((1 / (m : ℝ) : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (j.val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [hconj]
      have hsq : (1 / Real.sqrt m) * (1 / Real.sqrt m) = 1 / (m : ℝ) := by
        rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hm_pos.le]
      have h_ofR : ((1 / Real.sqrt m : ℝ) : ℂ) * (1 / (Real.sqrt m : ℂ)) = ((1 / (m : ℝ) : ℝ) : ℂ) := by
        calc ((1 / Real.sqrt m : ℝ) : ℂ) * (1 / (Real.sqrt m : ℂ))
            = (((1 / Real.sqrt m) * (1 / Real.sqrt m) : ℝ) : ℂ) := by push_cast; rfl
          _ = ((1 / (m : ℝ) : ℝ) : ℂ) := by rw [hsq]
      calc ((1 / Real.sqrt m : ℝ) : ℂ) *
              ((1 / (Real.sqrt m : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (m : ℂ)))
          = (((1 / Real.sqrt m : ℝ) : ℂ) * (1 / (Real.sqrt m : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (m : ℂ)) := by ring
        _ = ((1 / (m : ℝ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (j.val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
            rw [h_ofR]; congr 2; push_cast; ring
    rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm, ← Finset.mul_sum] at hre
  exact (mul_eq_zero.mp hre).resolve_left (one_div_ne_zero hm_pos.ne')

/-- **Lemma 2.2 (Cycle Closed Form)**:
    For all $m \ge 3$ and $r = \lfloor(m-1)/4\rfloor$,
    $$\operatorname{RE}(C_m) = \frac{2\sin((2r+1)\pi/m)}{\sin(\pi/m)}.$$ -/
theorem randicEnergy_cycleGraph_closed {m : ℕ} (hm : 3 ≤ m) :
    let r := (m - 1) / 4
    randicEnergy (cycleGraph m) =
      2 * Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (m : ℝ)) / Real.sin (Real.pi / (m : ℝ)) := by
  intro r
  have hr_def : r = (m - 1) / 4 := rfl
  rw [randicEnergy_cycleGraph hm]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let f : ℕ → ℝ := fun k => Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ))
  -- Partition Fin m into S_pos = {0} ∪ [1..r] ∪ [m-r..m-1] (where f k > 0) and complement (where f k ≤ 0)
  let S_pos : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => k.val ≤ r ∨ m - r ≤ k.val)
  have hsign_pos : ∀ k ∈ S_pos, 0 ≤ f k := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rcases hk.2 with h1 | h2
    · apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have hnn : (0 : ℝ) ≤ 2 * Real.pi * (k.val : ℝ) / (m : ℝ) := by positivity
        linarith [Real.pi_pos]
      · have h4r : 4 * k.val < m := by omega
        have h4r_r : (4 : ℝ) * (k.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_of_lt h4r)
        rw [div_le_iff₀ hm_pos]
        nlinarith [Real.pi_pos]
    · have hk_lt : k.val < m := k.2
      have hsym : f k = f (m - k.val) := by
        dsimp [f]
        have hsub : ((m - k.val : ℕ) : ℝ) = (m : ℝ) - (k.val : ℝ) := by
          exact_mod_cast Nat.cast_sub (le_of_lt hk_lt)
        rw [hsub]
        have hang : 2 * Real.pi * ((m : ℝ) - (k.val : ℝ)) / (m : ℝ) =
            2 * Real.pi - 2 * Real.pi * (k.val : ℝ) / (m : ℝ) := by
          field_simp [hm_pos.ne']; ring
        rw [hang, Real.cos_two_pi_sub]
      rw [hsym]
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have hnn : (0 : ℝ) ≤ 2 * Real.pi * ((m - k.val : ℕ) : ℝ) / (m : ℝ) := by positivity
        linarith [Real.pi_pos]
      · have h4 : 4 * (m - k.val) < m := by omega
        have h4_r : (4 : ℝ) * ((m - k.val : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_of_lt h4)
        rw [div_le_iff₀ hm_pos]
        nlinarith [Real.pi_pos]
  have hsign_neg : ∀ k ∈ S_posᶜ, f k ≤ 0 := by
    intro k hk
    rw [Finset.mem_compl, Finset.mem_filter] at hk
    have hk_bounds : r < k.val ∧ k.val < m - r := by
      have hnot : ¬(k.val ≤ r ∨ m - r ≤ k.val) := fun h => hk ⟨Finset.mem_univ k, h⟩
      omega
    have hlo4 : m ≤ 4 * k.val := by omega
    have hhi4 : 4 * k.val ≤ 3 * m := by omega
    have hlo_r : (m : ℝ) ≤ 4 * (k.val : ℝ) := by exact_mod_cast hlo4
    have hhi_r : 4 * (k.val : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hhi4
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · rw [le_div_iff₀ hm_pos]; nlinarith [Real.pi_pos]
    · have : 2 * Real.pi * (k.val : ℝ) / (m : ℝ) ≤ 3 * Real.pi / 2 := by
        rw [div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]
  -- Express ∑ |f k| = 2 * ∑_{k ∈ S_pos} f k using ∑ f k = 0
  have hsum_zero : ∑ k : Fin m, f k = 0 := sum_cos_two_pi_eq_zero (by omega)
  have hsum_abs : (∑ k : Fin m, |f k|) = 2 * ∑ k ∈ S_pos, f k := by
    have h1 : (∑ k : Fin m, |f k|) = (∑ k ∈ S_pos, |f k|) + (∑ k ∈ S_posᶜ, |f k|) :=
      (Finset.sum_add_sum_compl S_pos _).symm
    have h2 : (∑ k ∈ S_pos, f k) + (∑ k ∈ S_posᶜ, f k) = 0 := by
      rw [Finset.sum_add_sum_compl S_pos (fun k : Fin m => f k.val), hsum_zero]
    have hp : (∑ k ∈ S_pos, |f k|) = ∑ k ∈ S_pos, f k :=
      Finset.sum_congr rfl fun k hk => abs_of_nonneg (hsign_pos k hk)
    have hn : (∑ k ∈ S_posᶜ, |f k|) = -(∑ k ∈ S_posᶜ, f k) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k hk => abs_of_nonpos (hsign_neg k hk)
    linarith
  -- Evaluate ∑_{k ∈ S_pos} f k = 1 + 2 * ∑_{k ∈ Icc 1 r} f k
  have hS_eval : (∑ k ∈ S_pos, f k) = 1 + 2 * ∑ k ∈ Finset.Icc 1 r, f k := by
    let S₀ : Finset (Fin m) := {⟨0, by omega⟩}
    let S₁ : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => 1 ≤ k.val ∧ k.val ≤ r)
    let S₂ : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => m - r ≤ k.val ∧ 1 ≤ r)
    have hr2 : 2 * r < m := by omega
    have hdisj01 : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]; intro k hk0 hk1
      simp only [S₀, S₁, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hk0 hk1
      rw [hk0] at hk1; simp at hk1
    have hdisj012 : Disjoint (S₀ ∪ S₁) S₂ := by
      rw [Finset.disjoint_left]
      intro k hk01 hk2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, S₀, S₁, S₂] at hk01 hk2
      rcases hk01 with rfl | ⟨_, hkr⟩
      · simp at hk2; omega
      · omega
    have hS_union : S_pos = (S₀ ∪ S₁) ∪ S₂ := by
      ext k
      simp only [S_pos, S₀, S₁, S₂, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff]
      have hk_lt : k.val < m := k.2
      omega
    rw [hS_union, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
    have h0 : (∑ k ∈ S₀, f k) = 1 := by simp [S₀, f]
    have h1 : (∑ k ∈ S₁, f k) = ∑ k ∈ Finset.Icc 1 r, f k := by
      refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
      · intro k hk; simp [S₁] at hk; simp [hk]
      · intro a _ b _ hab; exact Fin.ext hab
      · intro b hb; rw [Finset.mem_Icc] at hb
        exact ⟨⟨b, by omega⟩, by simp [S₁, hb], rfl⟩
      · intro _ _; rfl
    have h2 : (∑ k ∈ S₂, f k) = ∑ k ∈ Finset.Icc 1 r, f k := by
      by_cases hr0 : r = 0
      · have hempty : Finset.Icc 1 r = ∅ := by rw [hr0]; decide
        have hS2_empty : S₂ = ∅ := by
          ext k; simp [S₂, hr0]
        rw [hS2_empty, hempty]; simp
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        refine Finset.sum_bij (fun k _ => m - k.val) ?_ ?_ ?_ ?_
        · intro k hk
          dsimp only [S₂] at hk ⊢
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hk_lt : k.val < m := k.2
          rw [Finset.mem_Icc]
          dsimp only [r] at hk hr1 ⊢
          omega
        · intro a ha b hb hab
          dsimp only at hab
          have ha_lt := a.2; have hb_lt := b.2
          ext; omega
        · intro b hb
          rw [Finset.mem_Icc] at hb
          refine ⟨⟨m - b, by omega⟩, ?_, ?_⟩
          · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · dsimp only; omega
        · intro k hk
          dsimp [f]
          have hk_lt : k.val < m := k.2
          have hsub : ((m - k.val : ℕ) : ℝ) = (m : ℝ) - (k.val : ℝ) :=
            Nat.cast_sub (le_of_lt hk_lt)
          rw [hsub]
          have hang : 2 * Real.pi * ((m : ℝ) - (k.val : ℝ)) / (m : ℝ) =
              2 * Real.pi - 2 * Real.pi * (k.val : ℝ) / (m : ℝ) := by
            field_simp [hm_pos.ne']; ring
          rw [hang, Real.cos_two_pi_sub]
    rw [h0, h1, h2]; ring
  change (∑ k : Fin m, |f k|) = _
  rw [hsum_abs, hS_eval]
  have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hm_pos]
    have : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    nlinarith [Real.pi_pos]
  have hdir := dirichlet_kernel_sin (Real.pi / (m : ℝ)) r
  have hf_match : (∑ k ∈ Finset.Icc 1 r, f k) =
      ∑ k ∈ Finset.Icc 1 r, Real.cos (2 * (k : ℝ) * (Real.pi / (m : ℝ))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [f]; congr 1; ring
  rw [hf_match, eq_div_iff hsin_pos.ne']
  have hang : (2 * (r : ℝ) + 1) * Real.pi / (m : ℝ) = (2 * (r : ℝ) + 1) * (Real.pi / (m : ℝ)) := by ring
  rw [hang]
  linarith

/-- **Lemma 2.2**: $\operatorname{RE}(C_m) \le \frac{2}{\sin(\pi/m)}$. -/
theorem randicEnergy_cycleGraph_le_two_div_sin {m : ℕ} (hm : 3 ≤ m) :
    randicEnergy (cycleGraph m) ≤ 2 / Real.sin (Real.pi / (m : ℝ)) := by
  rw [randicEnergy_cycleGraph_closed hm]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hm_pos]
    have : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    nlinarith [Real.pi_pos]
  rw [div_le_div_iff_of_pos_right hsin_pos]
  linarith [Real.sin_le_one ((2 * (((m - 1) / 4 : ℕ) : ℝ) + 1) * Real.pi / (m : ℝ))]

/-- **Lemma 2.2 (Equality Characterization)**:
    $\operatorname{RE}(C_m) = \frac{2}{\sin(\pi/m)} \iff m \equiv 2 \pmod 4$. -/
theorem randicEnergy_cycleGraph_eq_two_div_sin_iff {m : ℕ} (hm : 3 ≤ m) :
    randicEnergy (cycleGraph m) = 2 / Real.sin (Real.pi / (m : ℝ)) ↔ m % 4 = 2 := by
  rw [randicEnergy_cycleGraph_closed hm]
  set r := (m - 1) / 4
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hm_pos]
    have : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    nlinarith [Real.pi_pos]
  constructor
  · intro heq
    have hsin1 : Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (m : ℝ)) = 1 := by
      have hmul := congr_arg (· * Real.sin (Real.pi / (m : ℝ))) heq
      dsimp only at hmul
      rw [div_mul_cancel₀ _ hsin_pos.ne', div_mul_cancel₀ _ hsin_pos.ne'] at hmul
      linarith
    by_contra hmod
    -- If m % 4 ≠ 2, then 2 * (2 * r + 1) ≠ m, while 0 < (2r+1)*π/m < π, so sin ≠ 1
    have h2r_ne : 2 * (2 * r + 1) ≠ m := by dsimp [r]; omega
    have h2r_lt : 2 * r + 1 < m := by dsimp [r]; omega
    set θ := (2 * (r : ℝ) + 1) * Real.pi / (m : ℝ)
    have hθ_pos : 0 < θ := by positivity
    have hθ_lt_pi : θ < Real.pi := by
      dsimp [θ]
      rw [div_lt_iff₀ hm_pos]
      have : (2 * (r : ℝ) + 1) < (m : ℝ) := by exact_mod_cast h2r_lt
      nlinarith [Real.pi_pos]
    have hθ_ne : θ ≠ Real.pi / 2 := by
      intro hpi2
      dsimp [θ] at hpi2
      have hcross : 2 * (2 * (r : ℝ) + 1) * Real.pi = (m : ℝ) * Real.pi := by
        field_simp [hm_pos.ne'] at hpi2; linarith
      have hreal : 2 * (2 * (r : ℝ) + 1) = (m : ℝ) :=
        mul_right_cancel₀ Real.pi_ne_zero hcross
      have hnat : 2 * (2 * r + 1) = m := by exact_mod_cast hreal
      exact h2r_ne hnat
    rcases lt_or_gt_of_ne hθ_ne with hlt | hgt
    · have hlt1 : Real.sin θ < Real.sin (Real.pi / 2) :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt
      rw [Real.sin_pi_div_two] at hlt1
      linarith
    · have hsym : Real.sin θ = Real.sin (Real.pi - θ) := (Real.sin_pi_sub θ).symm
      have hlt1 : Real.sin (Real.pi - θ) < Real.sin (Real.pi / 2) :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith)
      rw [Real.sin_pi_div_two, ← hsym] at hlt1
      linarith
  · intro hmod
    have h2r_eq : 2 * (2 * r + 1) = m := by dsimp [r]; omega
    have h2r_r : (m : ℝ) = 2 * (2 * (r : ℝ) + 1) := by exact_mod_cast h2r_eq.symm
    have hang : (2 * (r : ℝ) + 1) * Real.pi / (m : ℝ) = Real.pi / 2 := by
      rw [h2r_r]
      have hne : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [hang, Real.sin_pi_div_two, mul_one]

/-- **Lemma 2.2**: $\operatorname{RE}(C_m) < \frac{2m}{\pi} + 1$ for all $m \ge 3$. -/
theorem randicEnergy_cycleGraph_lt_linear {m : ℕ} (hm : 3 ≤ m) :
    randicEnergy (cycleGraph m) < 2 * (m : ℝ) / Real.pi + 1 := by
  have hle := randicEnergy_cycleGraph_le_two_div_sin hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set x := Real.pi / (m : ℝ)
  have hx0 : 0 < x := by positivity
  have hpi_lt : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpi_gt : 3.141592 < Real.pi := Real.pi_gt_d6
  have hx_hi : x < 1.0472 := by
    dsimp [x]; rw [div_lt_iff₀ hm_pos]; nlinarith
  have hx6 : x ^ 2 < 6 := by nlinarith
  have htail := inv_sin_sub_inv_le hx0 hx6
  have htail_lt : x / (6 - x ^ 2) < 0.214 := by
    rw [div_lt_iff₀ (by nlinarith)]; nlinarith
  have hinv_x : 1 / x = (m : ℝ) / Real.pi := by dsimp [x]; rw [one_div_div]
  have h2sin : 2 / Real.sin x = 2 * (1 / Real.sin x) := by ring
  have h2m : 2 * (m : ℝ) / Real.pi = 2 * ((m : ℝ) / Real.pi) := by ring
  linarith

/-! ## 4. Exact Spectrum and Bounds for `pathGraph n` ($n \ge 3$) -/

lemma pathGraph_degree_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← (pathGraph n).card_neighborFinset_eq_degree]
  have hset : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext j; simp [SimpleGraph.mem_neighborFinset, pathGraph, Fin.ext_iff]; omega
  rw [hset, Finset.card_singleton]

lemma pathGraph_degree_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [← (pathGraph n).card_neighborFinset_eq_degree]
  have hset : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
    ext j; have := j.2; simp [SimpleGraph.mem_neighborFinset, pathGraph, Fin.ext_iff]; omega
  rw [hset, Finset.card_singleton]

lemma pathGraph_degree_interior {n : ℕ} (j : Fin n) (hj0 : 0 < j.val) (hjn : j.val + 1 < n) :
    (pathGraph n).degree j = 2 := by
  rw [← (pathGraph n).card_neighborFinset_eq_degree]
  let jm : Fin n := ⟨j.val - 1, by omega⟩
  let jp : Fin n := ⟨j.val + 1, by omega⟩
  have hne : jm ≠ jp := by intro h; have := congr_arg Fin.val h; dsimp [jm, jp] at this; omega
  have hset : (pathGraph n).neighborFinset j = {jm, jp} := by
    ext x; simp [SimpleGraph.mem_neighborFinset, pathGraph, Fin.ext_iff, jm, jp]; omega
  rw [hset, Finset.card_pair hne]

/-- **Lemma 2.2 (Path Eigenvalue Sum)**:
    For all $n \ge 3$, $\operatorname{RE}(P_n) = \sum_{k=0}^{n-1} \left|\cos\frac{k\pi}{n-1}\right|$. -/
theorem randicEnergy_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    randicEnergy (pathGraph n) =
      ∑ k : Fin n, |Real.cos ((k.val : ℝ) * Real.pi / ((n - 1 : ℕ) : ℝ))| := by
  rw [randicEnergy_eq_nuclearNorm]
  let N : ℝ := ((n - 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < n - 1)
  let μ : Fin n → ℝ := fun k => Real.cos ((k.val : ℝ) * Real.pi / N)
  let w : Fin n → ℝ := fun j => if j.val = 0 ∨ j.val = n - 1 then 1 else Real.sqrt 2
  let v : Fin n → Fin n → ℝ := fun k j => w j * Real.cos ((k.val : ℝ) * Real.pi * (j.val : ℝ) / N)
  apply nuclearNorm_eq_sum_abs_of_distinct_eigenvectors (randicMatrix_isSymm _) (Equiv.refl (Fin n)) v μ
  · -- Injectivity of μ via strictAntiOn_cos on [0, π]
    intro a b hab
    by_contra hne
    have ha_mem : (a.val : ℝ) * Real.pi / N ∈ Set.Icc 0 Real.pi := by
      constructor
      · positivity
      · rw [div_le_iff₀ hN_pos]
        have : (a.val : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (by omega : a.val ≤ n - 1)
        nlinarith [Real.pi_pos]
    have hb_mem : (b.val : ℝ) * Real.pi / N ∈ Set.Icc 0 Real.pi := by
      constructor
      · positivity
      · rw [div_le_iff₀ hN_pos]
        have : (b.val : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (by omega : b.val ≤ n - 1)
        nlinarith [Real.pi_pos]
    have hne_val : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hang_lt : (a.val : ℝ) * Real.pi / N < (b.val : ℝ) * Real.pi / N := by
        apply div_lt_div_of_pos_right _ hN_pos
        have : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hlt
        nlinarith [Real.pi_pos]
      have hcos_gt := Real.strictAntiOn_cos ha_mem hb_mem hang_lt
      exact hcos_gt.ne' hab
    · have hang_gt : (b.val : ℝ) * Real.pi / N < (a.val : ℝ) * Real.pi / N := by
        apply div_lt_div_of_pos_right _ hN_pos
        have : (b.val : ℝ) < (a.val : ℝ) := by exact_mod_cast hgt
        nlinarith [Real.pi_pos]
      have hcos_lt := Real.strictAntiOn_cos hb_mem ha_mem hang_gt
      exact hcos_lt.ne hab
  · -- v k ≠ 0 since v k 0 = 1
    intro k h0
    have hv0 := congr_fun h0 ⟨0, by omega⟩
    simp [v, w] at hv0
  · -- Check R *ᵥ v k = μ k • v k
    intro k
    ext j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hj_lt := j.2
    have hdeg_w : ∀ x : Fin n, ((pathGraph n).degree x : ℝ) = (w x) ^ 2 := by
      intro x
      have hx_lt := x.2
      by_cases hx0 : x.val = 0
      · have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0
        rw [hx_eq, pathGraph_degree_zero (by omega)]
        simp [w]
      · by_cases hxn : x.val = n - 1
        · have hx_eq : x = ⟨n - 1, by omega⟩ := Fin.ext hxn
          rw [hx_eq, pathGraph_degree_last (by omega)]
          simp [w]
        · rw [pathGraph_degree_interior x (by omega) (by omega)]
          have hw_eq : w x = Real.sqrt 2 := by simp [w, hx0, hxn]
          rw [hw_eq, Real.sq_sqrt (by norm_num)]
          norm_num
    have hw_pos : ∀ x : Fin n, 0 < w x := by
      intro x; dsimp [w]; split_ifs <;> positivity
    -- Simplify R_{j, x} * v k x = (if Adj j x then 1 / w j else 0) * cos(...)
    have hterm : ∀ x : Fin n, randicMatrix (pathGraph n) j x * v k x =
        if (pathGraph n).Adj j x then
          (1 / w j) * Real.cos ((k.val : ℝ) * Real.pi * (x.val : ℝ) / N)
        else 0 := by
      intro x
      unfold randicMatrix
      split_ifs with hadj
      · rw [hdeg_w j, hdeg_w x, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (hw_pos j).le, Real.sqrt_sq (hw_pos x).le]
        dsimp [v]
        have hwx_ne : w x ≠ 0 := (hw_pos x).ne'
        field_simp [hwx_ne]; ring
      · simp
    simp_rw [hterm]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq]
      have hfilt : (Finset.univ.filter fun x : Fin n => (pathGraph n).Adj ⟨0, by omega⟩ x) =
          {⟨1, by omega⟩} := by
        ext x; simp [pathGraph, Fin.ext_iff]; omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
      simp [w, v, μ]
    · by_cases hjn : j.val = n - 1
      · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext hjn
        rw [hj_eq]
        have hfilt : (Finset.univ.filter fun x : Fin n => (pathGraph n).Adj ⟨n - 1, by omega⟩ x) =
            {⟨n - 2, by omega⟩} := by
          ext x; have := x.2; simp [pathGraph, Fin.ext_iff]; omega
        rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
        have hw_last : w ⟨n - 1, by omega⟩ = 1 := by simp [w]
        dsimp [v, μ]
        rw [hw_last]
        have hn2 : ((n - 2 : ℕ) : ℝ) = N - 1 := by
          dsimp [N]
          have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
          linarith
        have hang1 : (k.val : ℝ) * Real.pi * ((n - 2 : ℕ) : ℝ) / N =
            (k.val : ℝ) * Real.pi - (k.val : ℝ) * Real.pi / N := by
          rw [hn2]; field_simp [hN_pos.ne']; ring
        have hang2 : (k.val : ℝ) * Real.pi * ((n - 1 : ℕ) : ℝ) / N = (k.val : ℝ) * Real.pi := by
          change (k.val : ℝ) * Real.pi * N / N = _; field_simp [hN_pos.ne']
        rw [hang1, hang2, Real.cos_sub, Real.sin_nat_mul_pi]
        ring
      · -- Interior vertex 0 < j < n - 1
        let jm : Fin n := ⟨j.val - 1, by omega⟩
        let jp : Fin n := ⟨j.val + 1, by omega⟩
        have hne : jm ≠ jp := by intro h; have := congr_arg Fin.val h; dsimp [jm, jp] at this; omega
        have hfilt : (Finset.univ.filter fun x : Fin n => (pathGraph n).Adj j x) = {jm, jp} := by
          ext x; simp [pathGraph, Fin.ext_iff, jm, jp]; omega
        rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
        have hw_int : w j = Real.sqrt 2 := by simp [w, hj0, hjn]
        dsimp [v, μ]
        rw [hw_int]
        have hjm_r : (jm.val : ℝ) = (j.val : ℝ) - 1 := by
          dsimp [jm]; rw [Nat.cast_sub (by omega : 1 ≤ j.val), Nat.cast_one]
        have hjp_r : (jp.val : ℝ) = (j.val : ℝ) + 1 := by dsimp [jp]; push_cast; rfl
        rw [hjm_r, hjp_r]
        have ha : (k.val : ℝ) * Real.pi * ((j.val : ℝ) - 1) / N =
            (k.val : ℝ) * Real.pi * (j.val : ℝ) / N - (k.val : ℝ) * Real.pi / N := by ring
        have hb : (k.val : ℝ) * Real.pi * ((j.val : ℝ) + 1) / N =
            (k.val : ℝ) * Real.pi * (j.val : ℝ) / N + (k.val : ℝ) * Real.pi / N := by ring
        rw [ha, hb, Real.cos_sub, Real.cos_add]
        have hsq2 : (1 / Real.sqrt 2) * 2 = Real.sqrt 2 := by
          have hpos : (0 : ℝ) < Real.sqrt 2 := by positivity
          rw [div_mul_eq_mul_div, one_mul, div_eq_iff hpos.ne', Real.mul_self_sqrt (by norm_num)]
        calc 1 / Real.sqrt 2 * (Real.cos ((k.val : ℝ) * Real.pi * (j.val : ℝ) / N) *
                Real.cos ((k.val : ℝ) * Real.pi / N) +
              Real.sin ((k.val : ℝ) * Real.pi * (j.val : ℝ) / N) *
                Real.sin ((k.val : ℝ) * Real.pi / N)) +
            1 / Real.sqrt 2 * (Real.cos ((k.val : ℝ) * Real.pi * (j.val : ℝ) / N) *
                Real.cos ((k.val : ℝ) * Real.pi / N) -
              Real.sin ((k.val : ℝ) * Real.pi * (j.val : ℝ) / N) *
                Real.sin ((k.val : ℝ) * Real.pi / N))
            = ((1 / Real.sqrt 2) * 2) * Real.cos ((k.val : ℝ) * Real.pi / N) *
                Real.cos ((k.val : ℝ) * Real.pi * (j.val : ℝ) / N) := by ring
          _ = Real.cos ((k.val : ℝ) * Real.pi / N) *
                (Real.sqrt 2 * Real.cos ((k.val : ℝ) * Real.pi * (j.val : ℝ) / N)) := by
                rw [hsq2]; ring

/-- **Lemma 2.2 (Path–Cycle Identity)**:
    For all $n \ge 3$, $\operatorname{RE}(P_n) = 1 + \frac{1}{2}\operatorname{RE}(C_{2n-2})$. -/
theorem randicEnergy_pathGraph_eq_cycle {n : ℕ} (hn : 3 ≤ n) :
    randicEnergy (pathGraph n) = 1 + (1 / 2 : ℝ) * randicEnergy (cycleGraph (2 * n - 2)) := by
  rw [randicEnergy_pathGraph hn, randicEnergy_cycleGraph (by omega)]
  let m := n - 1
  have hm_def : m = n - 1 := rfl
  have hm_ge : 2 ≤ m := by omega
  have h2n2 : 2 * n - 2 = 2 * m := by omega
  have hn_eq : n = m + 1 := by omega
  let g : ℕ → ℝ := fun k => |Real.cos ((k : ℝ) * Real.pi / (m : ℝ))|
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsumP : (∑ k : Fin n, |Real.cos ((k.val : ℝ) * Real.pi / ((n - 1 : ℕ) : ℝ))|) =
      ∑ k ∈ Finset.range (m + 1), g k := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => |Real.cos ((k : ℝ) * Real.pi / ((n - 1 : ℕ) : ℝ))|)]
    congr 1; exact congr_arg Finset.range hn_eq
  have hsumC : (∑ k : Fin (2 * n - 2), |Real.cos (2 * Real.pi * (k.val : ℝ) / ((2 * n - 2 : ℕ) : ℝ))|) =
      ∑ k ∈ Finset.range (2 * m), g k := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => |Real.cos (2 * Real.pi * (k : ℝ) / ((2 * n - 2 : ℕ) : ℝ))|), h2n2]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [g]
    congr 2
    have h2m_c : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [h2m_c]
    calc 2 * Real.pi * (k : ℝ) / (2 * (m : ℝ))
        = (2 * ((k : ℝ) * Real.pi)) / (2 * (m : ℝ)) := by ring
      _ = (k : ℝ) * Real.pi / (m : ℝ) := mul_div_mul_left _ _ two_ne_zero
  rw [hsumP, hsumC]
  -- Split range (2*m) = range (m + 1) + Ico (m + 1) (2*m), and reflect k ↦ 2*m - k
  have hsplitC : ∑ k ∈ Finset.range (2 * m), g k =
      (∑ k ∈ Finset.range (m + 1), g k) + ∑ k ∈ Finset.Ico (m + 1) (2 * m), g k := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ 2 * m)]
  have hrefl : ∑ k ∈ Finset.Ico (m + 1) (2 * m), g k = ∑ j ∈ Finset.Ico 1 m, g j := by
    refine Finset.sum_bij (fun k _ => 2 * m - k) ?_ ?_ ?_ ?_
    · intro k hk; dsimp only; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro a ha b hb hab; dsimp only at hab; rw [Finset.mem_Ico] at ha hb; omega
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨2 * m - j, by rw [Finset.mem_Ico]; omega, by dsimp only; omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      dsimp [g]
      have hsub : ((2 * m - k : ℕ) : ℝ) = 2 * (m : ℝ) - (k : ℝ) := by
        have h1 : ((2 * m - k : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) - (k : ℝ) := Nat.cast_sub (by omega : k ≤ 2 * m)
        rw [h1]; push_cast; rfl
      rw [hsub]
      have hang : (2 * (m : ℝ) - (k : ℝ)) * Real.pi / (m : ℝ) =
          2 * Real.pi - (k : ℝ) * Real.pi / (m : ℝ) := by
        field_simp [hm_pos.ne']; ring
      rw [hang, Real.cos_two_pi_sub]
  have hsplitP : ∑ k ∈ Finset.range (m + 1), g k = g 0 + (∑ j ∈ Finset.Ico 1 m, g j) + g m := by
    have h1 : ∑ k ∈ Finset.range (m + 1), g k = ∑ k ∈ Finset.range m, g k + g m :=
      Finset.sum_range_succ g m
    have h2 : ∑ k ∈ Finset.range m, g k = g 0 + ∑ j ∈ Finset.Ico 1 m, g j := by
      have := (Finset.sum_range_add_sum_Ico g (by omega : 1 ≤ m)).symm
      simpa using this
    linarith
  have hg0 : g 0 = 1 := by simp [g]
  have hgm : g m = 1 := by
    dsimp [g]
    rw [mul_div_cancel_left₀ _ hm_pos.ne', Real.cos_pi, abs_neg, abs_one]
  linarith

/-- **Lemma 2.2**: $\operatorname{RE}(P_n) \le 1 + \frac{1}{\sin(\pi/(2n-2))}$ for all $n \ge 3$. -/
theorem randicEnergy_pathGraph_le_one_add_inv_sin {n : ℕ} (hn : 3 ≤ n) :
    randicEnergy (pathGraph n) ≤ 1 + 1 / Real.sin (Real.pi / ((2 * n - 2 : ℕ) : ℝ)) := by
  rw [randicEnergy_pathGraph_eq_cycle hn]
  have h := randicEnergy_cycleGraph_le_two_div_sin (m := 2 * n - 2) (by omega)
  have hhalf : (1 / 2 : ℝ) * (2 / Real.sin (Real.pi / ((2 * n - 2 : ℕ) : ℝ))) =
      1 / Real.sin (Real.pi / ((2 * n - 2 : ℕ) : ℝ)) := by ring
  linarith

/-- **Lemma 2.2**: $\operatorname{RE}(P_n) < \frac{2n}{\pi} + 1$ for all $n \ge 3$. -/
theorem randicEnergy_pathGraph_lt_linear {n : ℕ} (hn : 3 ≤ n) :
    randicEnergy (pathGraph n) < 2 * (n : ℝ) / Real.pi + 1 := by
  rw [randicEnergy_pathGraph_eq_cycle hn]
  have h := randicEnergy_cycleGraph_lt_linear (m := 2 * n - 2) (by omega)
  have h2n : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
    have := Nat.cast_sub (R := ℝ) (by omega : 2 ≤ 2 * n)
    push_cast at this; exact this
  rw [h2n] at h
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hdiv : (1 : ℝ) / 2 < 2 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_lt_d6]
  have hlin : 1 + (1 / 2 : ℝ) * (2 * (2 * (n : ℝ) - 2) / Real.pi + 1) =
      2 * (n : ℝ) / Real.pi + 1 + (1 / 2 - 2 / Real.pi) := by
    field_simp [Real.pi_pos.ne']; ring
  linarith

/-! ## 5. Consequences: $< n/\sqrt{2}$ for $n = 3$ and $n \ge 5$, and $< 4 + (n-6)/\sqrt{2}$ for $n \ge 18$ -/

/-- **Lemma 2.2**: $\operatorname{RE}(C_n) < n/\sqrt{2}$ for $n = 3$ and all $n \ge 5$. -/
theorem randicEnergy_cycleGraph_lt_div_sqrt2 {n : ℕ} (hn : n = 3 ∨ 5 ≤ n) :
    randicEnergy (cycleGraph n) < (n : ℝ) / Real.sqrt 2 := by
  rcases hn with rfl | hn5
  · -- n = 3: RE(C_3) = 2 * sin(π/3) / sin(π/3) = 2 < 3 / √2
    rw [randicEnergy_cycleGraph_closed (by norm_num)]
    norm_num
    have : (3 : ℝ) / Real.sqrt 2 = 3 * (1 / Real.sqrt 2) := by ring
    linarith [inv_sqrt2_gt]
  · -- n ≥ 5: use 2 / sin(π/n) ≤ 2n/π + 2x/(6 - x^2) < 2n/π + 0.2244 < n/√2
    have hle := randicEnergy_cycleGraph_le_two_div_sin (by omega : 3 ≤ n)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn5_r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    set x := Real.pi / (n : ℝ)
    have hx0 : 0 < x := by positivity
    have hx_hi : x < 0.62832 := by
      dsimp [x]; rw [div_lt_iff₀ hn_pos]; linarith [Real.pi_lt_d6]
    have hx6 : x ^ 2 < 6 := by nlinarith
    have htail := inv_sin_sub_inv_le hx0 hx6
    have htail_lt : x / (6 - x ^ 2) < 0.11210 := by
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
    linarith

/-- **Lemma 2.2**: $\operatorname{RE}(P_n) < n/\sqrt{2}$ for $n = 3$ and all $n \ge 5$. -/
theorem randicEnergy_pathGraph_lt_div_sqrt2 {n : ℕ} (hn : n = 3 ∨ 5 ≤ n) :
    randicEnergy (pathGraph n) < (n : ℝ) / Real.sqrt 2 := by
  rcases hn with rfl | hn5
  · -- n = 3: RE(P_3) = 1 + 1/2 * RE(C_4) = 2 < 3/√2
    rw [randicEnergy_pathGraph_eq_cycle (by norm_num), randicEnergy_cycleGraph_closed (by norm_num)]
    norm_num
    have : (3 : ℝ) / Real.sqrt 2 = 3 * (1 / Real.sqrt 2) := by ring
    linarith [inv_sqrt2_gt]
  · by_cases hn5_eq : n = 5
    · subst hn5_eq
      rw [randicEnergy_pathGraph (by norm_num)]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => |Real.cos ((k : ℝ) * Real.pi / ((5 - 1 : ℕ) : ℝ))|)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h1 : ((5 - 1 : ℕ) : ℝ) = 4 := by norm_num
      rw [h1]
      simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, abs_one,
        Nat.cast_one, one_mul, Nat.cast_ofNat]
      have hc1 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
      have hc2 : Real.cos (2 * Real.pi / 4) = 0 := by
        have : 2 * Real.pi / 4 = Real.pi / 2 := by ring
        rw [this, Real.cos_pi_div_two]
      have hc3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
        have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
        rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
      have hc4 : Real.cos (4 * Real.pi / 4) = -1 := by
        have : 4 * Real.pi / 4 = Real.pi := by ring
        rw [this, Real.cos_pi]
      simp only [hc1, hc2, hc3, hc4, abs_zero, abs_neg, abs_one,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2)]
      have : (5 : ℝ) / Real.sqrt 2 = 5 * (1 / Real.sqrt 2) := by ring
      linarith [sqrt2_lt, inv_sqrt2_gt]
    · -- n ≥ 6: 1 + 1/sin(π/(2n-2)) < 1 + (2n-2)/π + 0.0566 < n/√2
      have hn6 : 6 ≤ n := by omega
      have hle := randicEnergy_pathGraph_le_one_add_inv_sin (by omega : 3 ≤ n)
      have hm_ge : (10 : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 10 ≤ 2 * n - 2)
      have hm_eq : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
        have := Nat.cast_sub (R := ℝ) (by omega : 2 ≤ 2 * n)
        push_cast at this; exact this
      have hm_pos : (0 : ℝ) < ((2 * n - 2 : ℕ) : ℝ) := by linarith
      set x := Real.pi / ((2 * n - 2 : ℕ) : ℝ)
      have hx0 : 0 < x := by positivity
      have hx_hi : x < 0.31416 := by
        dsimp [x]; rw [div_lt_iff₀ hm_pos]; linarith [Real.pi_lt_d6]
      have hx6 : x ^ 2 < 6 := by nlinarith
      have htail := inv_sin_sub_inv_le hx0 hx6
      have htail_lt : x / (6 - x ^ 2) < 0.05325 := by
        rw [div_lt_iff₀ (by nlinarith)]; nlinarith
      have hinv_x : 1 / x = (2 * (n : ℝ) - 2) / Real.pi := by dsimp [x]; rw [one_div_div, hm_eq]
      have hpi_lo : (0.636619 : ℝ) < 2 / Real.pi := by
        rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d6]
      have hpi_hi : 2 / Real.pi < (0.636621 : ℝ) := by
        rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d6]
      have hn6_r : (6 : ℝ) ≤ n := by exact_mod_cast hn6
      have hlin : (2 * (n : ℝ) - 2) / Real.pi = (2 / Real.pi) * (n : ℝ) - (2 / Real.pi) := by ring
      have hn_rs2 : 0.707106 * (n : ℝ) < (n : ℝ) / Real.sqrt 2 := by
        have : (n : ℝ) / Real.sqrt 2 = (1 / Real.sqrt 2) * (n : ℝ) := by ring
        rw [this]; nlinarith [inv_sqrt2_gt]
      nlinarith

/-- **Lemma 2.2**: For all $n \ge 18$, $\frac{2n}{\pi} + 1 < 4 + \frac{n-6}{\sqrt{2}}$. -/
lemma linear_pi_lt_gfb_floor {n : ℕ} (hn : 18 ≤ n) :
    2 * (n : ℝ) / Real.pi + 1 < 4 + ((n : ℝ) - 6) / Real.sqrt 2 := by
  have hn18 : (18 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi_hi : 2 / Real.pi < (0.636621 : ℝ) := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d6]
  have h1 : 2 * (n : ℝ) / Real.pi = (2 / Real.pi) * (n : ℝ) := by ring
  have h2 : ((n : ℝ) - 6) / Real.sqrt 2 = (1 / Real.sqrt 2) * ((n : ℝ) - 6) := by ring
  rw [h1, h2]
  nlinarith [inv_sqrt2_gt]

theorem randicEnergy_cycleGraph_lt_gfb_floor {n : ℕ} (hn : 18 ≤ n) :
    randicEnergy (cycleGraph n) < 4 + ((n : ℝ) - 6) / Real.sqrt 2 :=
  (randicEnergy_cycleGraph_lt_linear (by omega)).trans (linear_pi_lt_gfb_floor hn)

theorem randicEnergy_pathGraph_lt_gfb_floor {n : ℕ} (hn : 18 ≤ n) :
    randicEnergy (pathGraph n) < 4 + ((n : ℝ) - 6) / Real.sqrt 2 :=
  (randicEnergy_pathGraph_lt_linear (by omega)).trans (linear_pi_lt_gfb_floor hn)

end RandicEnergy
