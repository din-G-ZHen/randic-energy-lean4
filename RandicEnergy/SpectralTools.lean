import RandicEnergy.Defs

/-!
# Matrix Spectral Tools (Section 2, Lemma 2.1 & Equivalence Theorems)
-/

namespace RandicEnergy

open scoped Matrix BigOperators ComplexOrder

/-! ## 1. Cauchy–Schwarz for `dotProduct`, Adjoint Identity, and Row Contractions -/

lemma mulVec_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma mulVec_self_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
  rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]

/-- Elementary Cauchy–Schwarz inequality for `dotProduct` on `m → ℝ`. -/
lemma dotProduct_sq_le {m : Type*} [Fintype m] (u w : m → ℝ) :
    (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := by
  by_cases hw : w ⬝ᵥ w = 0
  · have hw0 : ∀ i, w i = 0 := by
      intro i
      have hsum : ∑ j : m, (w j) ^ 2 = 0 := by
        simpa [dotProduct, sq] using hw
      have hi : (w i) ^ 2 ≤ ∑ j : m, (w j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (hsum ▸ hi) (sq_nonneg _))
    have huw : u ⬝ᵥ w = 0 := by simp [dotProduct, hw0]
    rw [hw, huw]; norm_num
  · have hw_pos : 0 < w ⬝ᵥ w := by
      have hnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
      exact lt_of_le_of_ne hnn (Ne.symm hw)
    set t := (u ⬝ᵥ w) / (w ⬝ᵥ w)
    have hquad : 0 ≤ (u - t • w) ⬝ᵥ (u - t • w) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hexp : (u - t • w) ⬝ᵥ (u - t • w) =
        (u ⬝ᵥ u) - 2 * t * (u ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ w) := by
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      trans ∑ x : m, ((u x) ^ 2 - 2 * t * (u x * w x) + t ^ 2 * (w x) ^ 2)
      · refine Finset.sum_congr rfl fun x _ => by ring
      · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sq]
    rw [hexp] at hquad
    have hmul : 0 ≤ ((u ⬝ᵥ u) - 2 * t * (u ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ w)) * (w ⬝ᵥ w) :=
      mul_nonneg hquad hw_pos.le
    have hsimp : ((u ⬝ᵥ u) - 2 * t * (u ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ w)) * (w ⬝ᵥ w) =
        (u ⬝ᵥ u) * (w ⬝ᵥ w) - (u ⬝ᵥ w) ^ 2 := by
      change ((u ⬝ᵥ u) - 2 * ((u ⬝ᵥ w) / (w ⬝ᵥ w)) * (u ⬝ᵥ w) +
        ((u ⬝ᵥ w) / (w ⬝ᵥ w)) ^ 2 * (w ⬝ᵥ w)) * (w ⬝ᵥ w) = _
      field_simp [hw]
      ring
    linarith

lemma abs_dotProduct_le {m : Type*} [Fintype m] (u w : m → ℝ) :
    |u ⬝ᵥ w| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (w ⬝ᵥ w) := by
  have hu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hw : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [← Real.sqrt_mul hu]
  exact le_sqrt_of_sq_le (abs_nonneg _) (by simpa [sq_abs] using dotProduct_sq_le u w)

/-- A matrix `W : Matrix m n ℝ` is a contraction (`‖W‖₂ ≤ 1`) if `‖W x‖₂² ≤ ‖x‖₂²` for all `x`. -/
def IsContraction {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) : Prop :=
  ∀ x : n → ℝ, (W *ᵥ x) ⬝ᵥ (W *ᵥ x) ≤ x ⬝ᵥ x

/-! ## 2. Trace of Hermitian Matrices, PSD Square Roots, and Randić Energy Equivalence -/

/-- Over `ℝ`, `star U` for a square matrix `U` is `Uᵀ`. -/
lemma real_star_eq_transpose {n : Type*} (M : Matrix n n ℝ) : star M = Mᵀ :=
  Matrix.conjTranspose_eq_transpose_of_trivial M

lemma real_conjTranspose_eq_transpose {m n : Type*} (M : Matrix m n ℝ) : Mᴴ = Mᵀ :=
  Matrix.conjTranspose_eq_transpose_of_trivial M

lemma unitary_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℝ) : (U : Matrix n n ℝ)ᵀ * (U : Matrix n n ℝ) = 1 := by
  rw [← real_star_eq_transpose]
  exact (Matrix.mem_unitaryGroup_iff').mp U.2

lemma unitary_mul_transpose_self {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℝ) : (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ = 1 := by
  rw [← real_star_eq_transpose]
  exact (Matrix.mem_unitaryGroup_iff).mp U.2

/-- Congruence of `PosSemidef.sqrt` when two PSD matrices are equal. -/
lemma psdSqrt_congr {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : A = B) : hA.sqrt = hB.sqrt :=
  hA.posSemidef_sqrt.eq_sqrt_of_sq_eq hB (hA.sq_sqrt.trans h)

/-- The trace of a real Hermitian (symmetric) matrix equals the sum of its eigenvalues. -/
lemma trace_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    Matrix.trace A = ∑ i : n, hA.eigenvalues i := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Matrix.trace_mul_cycle, (Matrix.mem_unitaryGroup_iff').mp (hA.eigenvectorUnitary).2,
    Matrix.one_mul, Matrix.trace_diagonal]
  simp

/-- The trace of $M^{1/2}$ for $M \succeq 0$ equals $\sum_i \sqrt{\lambda_i(M)}$. -/
lemma trace_psdSqrt_eq_sum_sqrt_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    Matrix.trace hM.sqrt = ∑ i : n, Real.sqrt (hM.1.eigenvalues i) := by
  unfold Matrix.PosSemidef.sqrt
  rw [Matrix.trace_mul_cycle, (Matrix.mem_unitaryGroup_iff').mp (hM.1.eigenvectorUnitary).2,
    Matrix.one_mul, Matrix.trace_diagonal]
  simp

lemma trace_psdSqrt_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    0 ≤ Matrix.trace hM.sqrt := by
  rw [trace_psdSqrt_eq_sum_sqrt_eigenvalues]
  exact Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _

/-- Direct proof that diagonal of nonnegative reals is PSD. -/
lemma posSemidef_diagonal_real {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) : (Matrix.diagonal d).PosSemidef := by
  refine ⟨isHermitian_real_iff.mpr (Matrix.diagonal_transpose d), fun x => ?_⟩
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def, conj_trivial]
  exact Finset.sum_nonneg fun i _ => by nlinarith [hd i, sq_nonneg (x i)]

/-- For any real Hermitian (symmetric) matrix $R$, $\|R\|_* = \sum_i |\lambda_i(R)|$. -/
theorem nuclearNorm_eq_sum_abs_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.IsHermitian) :
    nuclearNorm R = ∑ i : n, |hR.eigenvalues i| := by
  unfold nuclearNorm
  let U : Matrix n n ℝ := hR.eigenvectorUnitary
  have hU_star_mul : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hR.eigenvectorUnitary.2
  let Dabs : Matrix n n ℝ := Matrix.diagonal (fun i => |hR.eigenvalues i|)
  let S : Matrix n n ℝ := U * Dabs * Uᴴ
  have hS_psd : S.PosSemidef :=
    (posSemidef_diagonal_real fun _ => abs_nonneg _).mul_mul_conjTranspose_same U
  have hS_sq : S ^ 2 = Rᴴ * R := by
    have hR_spec : R = U * Matrix.diagonal hR.eigenvalues * star U := by
      simpa using hR.spectral_theorem
    have hD_sq : Dabs * Dabs = Matrix.diagonal (fun i => (hR.eigenvalues i) ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]
      apply congr_arg Matrix.diagonal; ext i
      rw [← sq, sq_abs]
    have hD_eig : Matrix.diagonal hR.eigenvalues * Matrix.diagonal hR.eigenvalues =
        Matrix.diagonal (fun i => (hR.eigenvalues i) ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]
      apply congr_arg Matrix.diagonal; ext i; ring
    have hS_def : S = U * Dabs * star U := rfl
    calc S ^ 2 = (U * Dabs * star U) * (U * Dabs * star U) := by rw [sq, hS_def]
      _ = U * (Dabs * (star U * U) * Dabs) * star U := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hR.eigenvalues i) ^ 2) * star U := by
          rw [hU_star_mul, Matrix.mul_one, hD_sq]
      _ = (U * Matrix.diagonal hR.eigenvalues * star U) *
          (U * Matrix.diagonal hR.eigenvalues * star U) := by
          symm
          calc (U * Matrix.diagonal hR.eigenvalues * star U) *
              (U * Matrix.diagonal hR.eigenvalues * star U)
              = U * (Matrix.diagonal hR.eigenvalues * (star U * U) *
                  Matrix.diagonal hR.eigenvalues) * star U := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hU_star_mul, Matrix.mul_one, hD_eig]
      _ = R * R := by rw [← hR_spec]
      _ = Rᴴ * R := by rw [hR.eq]
  have heq := hS_psd.eq_sqrt_of_sq_eq (posSemidef_conjTranspose_mul_self_real R) hS_sq
  rw [← heq]
  change Matrix.trace (U * Dabs * star U) = _
  rw [Matrix.trace_mul_cycle, hU_star_mul, Matrix.one_mul, Matrix.trace_diagonal]

/-- Fundamental equivalence: $\operatorname{RE}(G) = \|R(G)\|_*$. -/
theorem randicEnergy_eq_nuclearNorm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicEnergy G = nuclearNorm (randicMatrix G) :=
  (nuclearNorm_eq_sum_abs_eigenvalues (randicMatrix_isHermitian G)).symm

/-- $R(G)^2$ is positive semidefinite. -/
lemma randicMatrix_sq_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((randicMatrix G) ^ 2).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self_real (randicMatrix G)
  rwa [(randicMatrix_isHermitian G).eq, ← sq] at h

/-- Fundamental equivalence: $\operatorname{RE}(G) = \operatorname{tr}((R(G)^2)^{1/2})$. -/
theorem randicEnergy_eq_trace_sqrt_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicEnergy G = Matrix.trace (randicMatrix_sq_posSemidef G).sqrt := by
  rw [randicEnergy_eq_nuclearNorm]
  unfold nuclearNorm
  congr 1
  apply psdSqrt_congr
  rw [(randicMatrix_isHermitian G).eq, sq]

/-! ## 3. Variational Characterization of the Nuclear Norm -/

/-- Upper half of variational formula: for any contraction $W$, $\operatorname{tr}(W^\top X) \le \|X\|_*$. -/
theorem trace_transpose_mul_le_nuclearNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) {W : Matrix m n ℝ} (hW : IsContraction W) :
    Matrix.trace (Wᵀ * X) ≤ nuclearNorm X := by
  let hXX := posSemidef_conjTranspose_mul_self_real X
  let U : Matrix n n ℝ := hXX.1.eigenvectorUnitary
  have hU_star_mul : Uᵀ * U = 1 := unitary_transpose_mul_self hXX.1.eigenvectorUnitary
  have hU_mul_star : U * Uᵀ = 1 := unitary_mul_transpose_self hXX.1.eigenvectorUnitary
  have htr : Matrix.trace (Wᵀ * X) = Matrix.trace (Uᵀ * (Wᵀ * X) * U) := by
    rw [Matrix.trace_mul_cycle Uᵀ (Wᵀ * X) U, hU_mul_star, Matrix.one_mul]
  rw [htr, nuclearNorm, trace_psdSqrt_eq_sum_sqrt_eigenvalues]
  rw [Matrix.trace]
  refine Finset.sum_le_sum fun i _ => ?_
  let ui : n → ℝ := fun k => U k i
  have hui_eq : U *ᵥ Pi.single i 1 = ui := by
    ext k; simp [ui, Matrix.mulVec_single_one]
  have hui_norm : ui ⬝ᵥ ui = 1 := by
    have h1 : (Uᵀ * U) i i = 1 := by rw [hU_star_mul]; simp
    simpa [Matrix.mul_apply, ui] using h1
  have hXui_norm : (X *ᵥ ui) ⬝ᵥ (X *ᵥ ui) = hXX.1.eigenvalues i := by
    have heig := hXX.1.mulVec_eigenvectorBasis i
    have hbasis : ⇑(hXX.1.eigenvectorBasis i) = ui := by
      rw [← hXX.1.eigenvectorUnitary_mulVec i]; exact hui_eq
    rw [hbasis] at heig
    calc (X *ᵥ ui) ⬝ᵥ (X *ᵥ ui) = ui ⬝ᵥ ((Xᵀ * X) *ᵥ ui) := mulVec_self_dotProduct X ui
      _ = ui ⬝ᵥ ((Xᴴ * X) *ᵥ ui) := by rw [real_conjTranspose_eq_transpose]
      _ = ui ⬝ᵥ (hXX.1.eigenvalues i • ui) := by rw [heig]
      _ = hXX.1.eigenvalues i * (ui ⬝ᵥ ui) := by simp [dotProduct_smul]
      _ = hXX.1.eigenvalues i := by rw [hui_norm, mul_one]
  have hWui_norm : (W *ᵥ ui) ⬝ᵥ (W *ᵥ ui) ≤ 1 := by
    linarith [hW ui]
  have hdiag : (Uᵀ * (Wᵀ * X) * U) i i = (W *ᵥ ui) ⬝ᵥ (X *ᵥ ui) := by
    have hsingle : ∀ (M : Matrix n n ℝ), M i i = Pi.single i 1 ⬝ᵥ (M *ᵥ Pi.single i 1) := by
      intro M
      simp [Matrix.mulVec_single_one]
    rw [hsingle (Uᵀ * (Wᵀ * X) * U)]
    calc Pi.single i 1 ⬝ᵥ ((Uᵀ * (Wᵀ * X) * U) *ᵥ Pi.single i 1)
        = Pi.single i 1 ⬝ᵥ (Uᵀ *ᵥ ((Wᵀ * X) *ᵥ (U *ᵥ Pi.single i 1))) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = ui ⬝ᵥ ((Wᵀ * X) *ᵥ ui) := by
            rw [hui_eq, ← mulVec_dotProduct_eq U (Pi.single i 1), hui_eq]
      _ = ui ⬝ᵥ (Wᵀ *ᵥ (X *ᵥ ui)) := by
            rw [← Matrix.mulVec_mulVec]
      _ = (W *ᵥ ui) ⬝ᵥ (X *ᵥ ui) := (mulVec_dotProduct_eq W ui (X *ᵥ ui)).symm
  rw [Matrix.diag_apply, hdiag]
  have hcs := abs_dotProduct_le (W *ᵥ ui) (X *ᵥ ui)
  have hle_abs : (W *ᵥ ui) ⬝ᵥ (X *ᵥ ui) ≤ |(W *ᵥ ui) ⬝ᵥ (X *ᵥ ui)| := le_abs_self _
  have hsqrtW : Real.sqrt ((W *ᵥ ui) ⬝ᵥ (W *ᵥ ui)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hWui_norm
  rw [hXui_norm] at hcs
  nlinarith [Real.sqrt_nonneg (hXX.1.eigenvalues i)]

/-- Attainment of variational formula: there exists a contraction $W_0$ with $\operatorname{tr}(W_0^\top X) = \|X\|_*$. -/
theorem exists_contraction_trace_eq_nuclearNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) :
    ∃ W₀ : Matrix m n ℝ, IsContraction W₀ ∧ Matrix.trace (W₀ᵀ * X) = nuclearNorm X := by
  let hXX := posSemidef_conjTranspose_mul_self_real X
  let U : Matrix n n ℝ := hXX.1.eigenvectorUnitary
  have hU_mul_star : U * Uᵀ = 1 := unitary_mul_transpose_self hXX.1.eigenvectorUnitary
  have hdiag_eq : Uᵀ * (Xᵀ * X) * U = Matrix.diagonal hXX.1.eigenvalues := by
    rw [← real_conjTranspose_eq_transpose X, ← real_star_eq_transpose U]
    simpa using hXX.1.star_mul_self_mul_eq_diagonal
  let σ : n → ℝ := fun i => Real.sqrt (hXX.1.eigenvalues i)
  let pinv : n → ℝ := fun i => if σ i = 0 then 0 else (σ i)⁻¹
  let Dp : Matrix n n ℝ := Matrix.diagonal pinv
  let W₀ : Matrix m n ℝ := X * U * Dp * Uᵀ
  refine ⟨W₀, ?_, ?_⟩
  · intro x
    have hWTW : W₀ᵀ * W₀ = U * Matrix.diagonal (fun i => if σ i = 0 then 0 else 1) * Uᵀ := by
      have hDpT : Dpᵀ = Dp := Matrix.diagonal_transpose pinv
      calc W₀ᵀ * W₀ = (U * Dpᵀ * Uᵀ * Xᵀ) * (X * U * Dp * Uᵀ) := by
            simp only [W₀, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = U * (Dp * (Uᵀ * (Xᵀ * X) * U) * Dp) * Uᵀ := by
            rw [hDpT]; simp only [Matrix.mul_assoc]
        _ = U * (Dp * Matrix.diagonal hXX.1.eigenvalues * Dp) * Uᵀ := by rw [hdiag_eq]
        _ = U * Matrix.diagonal (fun i => if σ i = 0 then 0 else 1) * Uᵀ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            apply congr_arg Matrix.diagonal; ext i
            simp only [pinv]
            split_ifs with h0
            · simp
            · have hnn : 0 ≤ hXX.1.eigenvalues i := hXX.eigenvalues_nonneg i
              have hsq : (σ i) ^ 2 = hXX.1.eigenvalues i := Real.sq_sqrt hnn
              rw [← hsq]; field_simp [h0]; ring
    let y : n → ℝ := Uᵀ *ᵥ x
    have hy_norm : y ⬝ᵥ y = x ⬝ᵥ x := by
      calc (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) = x ⬝ᵥ ((Uᵀᵀ * Uᵀ) *ᵥ x) := mulVec_self_dotProduct Uᵀ x
        _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [Matrix.transpose_transpose]
        _ = x ⬝ᵥ x := by rw [hU_mul_star, Matrix.one_mulVec]
    have hWx_norm : (W₀ *ᵥ x) ⬝ᵥ (W₀ *ᵥ x) = ∑ i : n, (if σ i = 0 then (0 : ℝ) else 1) * (y i) ^ 2 := by
      calc (W₀ *ᵥ x) ⬝ᵥ (W₀ *ᵥ x) = x ⬝ᵥ ((W₀ᵀ * W₀) *ᵥ x) := mulVec_self_dotProduct W₀ x
        _ = x ⬝ᵥ ((U * Matrix.diagonal (fun i => if σ i = 0 then (0 : ℝ) else 1) * Uᵀ) *ᵥ x) := by rw [hWTW]
        _ = x ⬝ᵥ (Uᵀᵀ *ᵥ (Matrix.diagonal (fun i => if σ i = 0 then (0 : ℝ) else 1) *ᵥ (Uᵀ *ᵥ x))) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.transpose_transpose]
        _ = (Uᵀ *ᵥ x) ⬝ᵥ (Matrix.diagonal (fun i => if σ i = 0 then (0 : ℝ) else 1) *ᵥ (Uᵀ *ᵥ x)) := by
            rw [← mulVec_dotProduct_eq]
        _ = ∑ i : n, (if σ i = 0 then (0 : ℝ) else 1) * (y i) ^ 2 := by
            simp only [y, dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun i _ => by ring
    rw [hWx_norm, ← hy_norm]
    simp only [dotProduct]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs <;> nlinarith [sq_nonneg (y i)]
  · have hDpT : Dpᵀ = Dp := Matrix.diagonal_transpose pinv
    have hWX : Matrix.trace (W₀ᵀ * X) = Matrix.trace (Dp * (Uᵀ * (Xᵀ * X) * U)) := by
      have h1 : W₀ᵀ * X = U * (Dp * Uᵀ * (Xᵀ * X)) := by
        simp only [W₀, Matrix.transpose_mul, Matrix.transpose_transpose, hDpT, Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm U (Dp * Uᵀ * (Xᵀ * X))]
      simp only [Matrix.mul_assoc]
    rw [hWX, hdiag_eq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      nuclearNorm, trace_psdSqrt_eq_sum_sqrt_eigenvalues]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [pinv]
    split_ifs with h0
    · simp [σ] at h0 ⊢
      exact h0.symm
    · have hnn : 0 ≤ hXX.1.eigenvalues i := hXX.eigenvalues_nonneg i
      have hsq : (σ i) ^ 2 = hXX.1.eigenvalues i := Real.sq_sqrt hnn
      rw [← hsq]; field_simp [h0]; ring

/-! ## 4. Proof of Lemma 2.1: Ky Fan Triangle Inequality, Hansen–Pedersen, and Weyl Monotonicity -/

/-- **Lemma 2.1(ii): Ky Fan nuclear-norm triangle inequality** $\|A + B\|_* \le \|A\|_* + \|B\|_*$. -/
theorem nuclearNorm_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) :
    nuclearNorm (A + B) ≤ nuclearNorm A + nuclearNorm B := by
  obtain ⟨W₀, hW₀, heq⟩ := exists_contraction_trace_eq_nuclearNorm (A + B)
  rw [← heq, Matrix.mul_add, Matrix.trace_add]
  exact add_le_add (trace_transpose_mul_le_nuclearNorm A hW₀)
    (trace_transpose_mul_le_nuclearNorm B hW₀)

lemma nuclearNorm_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    nuclearNorm (0 : Matrix m n ℝ) = 0 := by
  unfold nuclearNorm
  have heq : (posSemidef_conjTranspose_mul_self_real (0 : Matrix m n ℝ)).sqrt = 0 := by
    symm
    apply Matrix.PosSemidef.zero.eq_sqrt_of_sq_eq
    simp
  rw [heq, Matrix.trace_zero]

lemma nuclearNorm_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : nuclearNorm (-A) = nuclearNorm A := by
  unfold nuclearNorm
  congr 1
  apply psdSqrt_congr
  simp

lemma nuclearNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ nuclearNorm A :=
  trace_psdSqrt_nonneg _

/-- Reverse triangle inequality for the nuclear norm: $|\|A\|_* - \|B\|_*| \le \|A - B\|_*$. -/
lemma abs_nuclearNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) :
    |nuclearNorm A - nuclearNorm B| ≤ nuclearNorm (A - B) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := nuclearNorm_add_le (A - B) B
    rw [sub_add_cancel] at h; linarith
  · have h := nuclearNorm_add_le (B - A) A
    rw [sub_add_cancel] at h
    have hneg : nuclearNorm (B - A) = nuclearNorm (A - B) := by
      rw [← neg_sub A B, nuclearNorm_neg]
    linarith

/-- Finite sum triangle inequality for the nuclear norm. -/
lemma nuclearNorm_sum_le {ι m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix m n ℝ) :
    nuclearNorm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, nuclearNorm (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nuclearNorm_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (nuclearNorm_add_le _ _).trans (add_le_add_left ih _)

/-- Cauchy–Schwarz between nuclear norm and Frobenius norm: $\|M\|_* \le \sqrt{|n|}\,\|M\|_F$. -/
theorem nuclearNorm_le_sqrt_card_mul_frobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) :
    nuclearNorm M ≤ Real.sqrt (Fintype.card n : ℝ) * frobNorm M := by
  let hMM := posSemidef_conjTranspose_mul_self_real M
  let σ : n → ℝ := fun i => Real.sqrt (hMM.1.eigenvalues i)
  let ones : n → ℝ := fun _ => 1
  have hcs := abs_dotProduct_le ones σ
  have hsum_σ : ones ⬝ᵥ σ = nuclearNorm M := by
    simp [ones, σ, dotProduct, nuclearNorm, trace_psdSqrt_eq_sum_sqrt_eigenvalues]
  have hones_sq : ones ⬝ᵥ ones = (Fintype.card n : ℝ) := by
    simp [ones, dotProduct]
  have hσ_sq : σ ⬝ᵥ σ = frobNormSq M := by
    calc σ ⬝ᵥ σ = ∑ i : n, (Real.sqrt (hMM.1.eigenvalues i)) ^ 2 := by simp [σ, dotProduct, sq]
      _ = ∑ i : n, hMM.1.eigenvalues i :=
          Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hMM.eigenvalues_nonneg i)
      _ = Matrix.trace (Mᴴ * M) := (trace_eq_sum_eigenvalues hMM.1).symm
      _ = frobNormSq M := by rw [real_conjTranspose_eq_transpose, frobNormSq_eq_trace_transpose_mul]
  rw [hsum_σ, hones_sq, hσ_sq, abs_of_nonneg (nuclearNorm_nonneg M)] at hcs
  exact hcs

/-- Isometric conjugation preserves $\operatorname{tr}(M^{1/2})$. -/
theorem trace_psdSqrt_of_isometry_conj {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k]
    {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {B : Matrix k k ℝ} (hB : B.PosSemidef)
    (Q : Matrix n k ℝ) (hQ : Qᵀ * Q = 1) (hAB : A = Q * B * Qᵀ) :
    Matrix.trace hA.sqrt = Matrix.trace hB.sqrt := by
  let S : Matrix n n ℝ := Q * hB.sqrt * Qᴴ
  have hS_psd : S.PosSemidef := hB.posSemidef_sqrt.mul_mul_conjTranspose_same Q
  have hS_sq : S ^ 2 = A := by
    calc S ^ 2 = (Q * hB.sqrt * Qᵀ) * (Q * hB.sqrt * Qᵀ) := by
          rw [sq]; simp [S, real_conjTranspose_eq_transpose]
      _ = Q * (hB.sqrt * (Qᵀ * Q) * hB.sqrt) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (hB.sqrt * hB.sqrt) * Qᵀ := by rw [hQ, Matrix.mul_one]
      _ = Q * B * Qᵀ := by rw [hB.sqrt_mul_self]
      _ = A := hAB.symm
  have heq := hS_psd.eq_sqrt_of_sq_eq hA hS_sq
  rw [← heq]
  change Matrix.trace (Q * hB.sqrt * Qᴴ) = _
  rw [real_conjTranspose_eq_transpose, Matrix.trace_mul_cycle, hQ, Matrix.one_mul]

/-- Unitary/orthogonal invariance of nuclear norm on both sides. -/
lemma nuclearNorm_orthogonal_conj {n : Type*} [Fintype n] [DecidableEq n]
    (R Q : Matrix n n ℝ) (_hQ1 : Qᵀ * Q = 1) (hQ2 : Q * Qᵀ = 1) :
    nuclearNorm (Qᵀ * R * Q) = nuclearNorm R := by
  unfold nuclearNorm
  apply trace_psdSqrt_of_isometry_conj _ _ (Qᵀ)
  · rwa [Matrix.transpose_transpose]
  · simp only [real_conjTranspose_eq_transpose]
    have hL : (Qᵀ * R * Q)ᵀ * (Qᵀ * R * Q) = Qᵀ * (Rᵀ * (Q * Qᵀ) * R) * Q := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hL, hQ2, Matrix.mul_one, Matrix.transpose_transpose]

/-- **Lemma 2.1(i): Hansen–Pedersen / Rotfel'd block trace inequality**. -/
theorem trace_psdSqrt_le_sum_blocks {V ι : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosSemidef)
    (s : Finset ι) (B : ι → Finset V)
    (hpart : ∀ v : V, ∃! j, j ∈ s ∧ v ∈ B j) :
    Matrix.trace hM.sqrt ≤
      ∑ j ∈ s, Matrix.trace (hM.submatrix (Subtype.val : {v // v ∈ B j} → V)).sqrt := by
  let R : Matrix V V ℝ := hM.sqrt
  have hR_symm : Rᵀ = R := (isHermitian_real_iff.mp hM.posSemidef_sqrt.1)
  have hRR : Rᴴ * R = M := by
    rw [real_conjTranspose_eq_transpose, hR_symm, hM.sqrt_mul_self]
  have hM_tr : Matrix.trace hM.sqrt = nuclearNorm R := by
    unfold nuclearNorm
    congr 1
    exact psdSqrt_congr hM (posSemidef_conjTranspose_mul_self_real R) hRR.symm
  let P : ι → Matrix V V ℝ := fun j => Matrix.diagonal (fun v => if v ∈ B j then 1 else 0)
  have hsum_P : ∑ j ∈ s, P j = (1 : Matrix V V ℝ) := by
    ext u v
    rw [Matrix.sum_apply]
    by_cases huv : u = v
    · subst huv
      simp only [P, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      obtain ⟨j₀, ⟨hj₀s, huj₀⟩, huniq⟩ := hpart u
      rw [Finset.sum_eq_single j₀]
      · simp [huj₀]
      · intro j hjs hne
        have hnot : u ∉ B j := fun huj => hne (huniq j ⟨hjs, huj⟩)
        simp [hnot]
      · intro hj₀_not; exact absurd hj₀s hj₀_not
    · simp [P, huv]
  have hR_decomp : R = ∑ j ∈ s, R * P j := by
    rw [← Finset.mul_sum, hsum_P, Matrix.mul_one]
  rw [hM_tr, hR_decomp]
  refine (nuclearNorm_sum_le s (fun j => R * P j)).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  let Qj : Matrix V {v // v ∈ B j} ℝ := fun u v => if u = v.val then 1 else 0
  have hQj : Qjᵀ * Qj = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Qj]
    by_cases hab : a = b
    · subst hab; simp
    · have hval : a.val ≠ b.val := fun h => hab (Subtype.ext h)
      rw [Matrix.one_apply_ne hab]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hua : u = a.val
      · subst hua; simp [hval]
      · simp [hua]
  have hQj_outer : Qj * Qjᵀ = P j := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Qj, P]
    by_cases huv : u = v
    · subst huv
      simp only [Matrix.diagonal_apply_eq]
      by_cases huB : u ∈ B j
      · rw [if_pos huB, Finset.sum_eq_single ⟨u, huB⟩]
        · simp
        · intro b _ hne
          have hvne : u ≠ b.val := fun h => hne (Subtype.ext h.symm)
          simp [hvne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [if_neg huB]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hvne : u ≠ b.val := fun h => huB (h ▸ b.2)
        simp [hvne]
    · rw [Matrix.diagonal_apply_ne _ huv]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hub : u = b.val
      · subst hub
        have hvb : v ≠ b.val := Ne.symm huv
        simp [hvb]
      · simp [hub]
  have hRP_sq : (R * P j)ᴴ * (R * P j) = Qj * M.submatrix Subtype.val Subtype.val * Qjᵀ := by
    have hPT : (P j)ᵀ = P j := Matrix.diagonal_transpose _
    calc (R * P j)ᴴ * (R * P j) = P j * (Rᴴ * R) * P j := by
          simp only [real_conjTranspose_eq_transpose, Matrix.transpose_mul, hPT, Matrix.mul_assoc]
      _ = (Qj * Qjᵀ) * M * (Qj * Qjᵀ) := by rw [hRR, hQj_outer]
      _ = Qj * (Qjᵀ * M * Qj) * Qjᵀ := by simp only [Matrix.mul_assoc]
      _ = Qj * M.submatrix Subtype.val Subtype.val * Qjᵀ := by
          congr 2
          ext a b
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Qj]
          rw [Finset.sum_eq_single b.val]
          · simp only [↓reduceIte, mul_one]
            rw [Finset.sum_eq_single a.val]
            · simp
            · intro x _ hxa; simp [hxa]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · intro y _ hyb; simp [hyb]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
  exact le_of_eq (trace_psdSqrt_of_isometry_conj
    (posSemidef_conjTranspose_mul_self_real (R * P j))
    (hM.submatrix Subtype.val) Qj hQj hRP_sq)

/-- **Lemma 2.1(iii): Weyl monotonicity** for $\operatorname{tr}(M^{1/2})$. -/
theorem trace_psdSqrt_mono {n : Type*} [Fintype n] [DecidableEq n]
    {M₁ M₂ : Matrix n n ℝ} (hM₁ : M₁.PosSemidef) (hM₂ : M₂.PosSemidef)
    (hdiff : (M₂ - M₁).PosSemidef) :
    Matrix.trace hM₁.sqrt ≤ Matrix.trace hM₂.sqrt := by
  let X₁ : Matrix n n ℝ := hM₁.sqrt
  let Y : Matrix n n ℝ := hdiff.sqrt
  have hX₁_symm : ∀ x a, X₁ x a = X₁ a x := fun x a =>
    (isHermitian_real_iff.mp hM₁.posSemidef_sqrt.1).apply a x
  have hY_symm : ∀ x a, Y x a = Y a x := fun x a =>
    (isHermitian_real_iff.mp hdiff.posSemidef_sqrt.1).apply a x
  let Z : Matrix (n ⊕ n) n ℝ := fun ij k => Sum.elim (fun i => X₁ i k) (fun i => Y i k) ij
  have hZZ : Zᴴ * Z = M₂ := by
    ext a b
    simp only [real_conjTranspose_eq_transpose, Matrix.mul_apply, Matrix.transpose_apply, Z,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have h1 : (∑ x : n, X₁ x a * X₁ x b) = M₁ a b := by
      have h := congr_fun (congr_fun hM₁.sqrt_mul_self a) b
      simp only [Matrix.mul_apply] at h
      rw [← h]
      exact Finset.sum_congr rfl fun x _ => by rw [hX₁_symm x a]
    have h2 : (∑ x : n, Y x a * Y x b) = (M₂ - M₁) a b := by
      have h := congr_fun (congr_fun hdiff.sqrt_mul_self a) b
      simp only [Matrix.mul_apply] at h
      rw [← h]
      exact Finset.sum_congr rfl fun x _ => by rw [hY_symm x a]
    rw [h1, h2, Matrix.sub_apply, add_sub_cancel]
  have hX₁X₁ : X₁ᴴ * X₁ = M₁ := by
    rw [real_conjTranspose_eq_transpose, (isHermitian_real_iff.mp hM₁.posSemidef_sqrt.1).eq,
      hM₁.sqrt_mul_self]
  have htr₁ : Matrix.trace hM₁.sqrt = nuclearNorm X₁ := by
    unfold nuclearNorm; congr 1
    exact psdSqrt_congr hM₁ (posSemidef_conjTranspose_mul_self_real X₁) hX₁X₁.symm
  have htr₂ : Matrix.trace hM₂.sqrt = nuclearNorm Z := by
    unfold nuclearNorm; congr 1
    exact psdSqrt_congr hM₂ (posSemidef_conjTranspose_mul_self_real Z) hZZ.symm
  rw [htr₁, htr₂]
  obtain ⟨W₀, hW₀, heq₀⟩ := exists_contraction_trace_eq_nuclearNorm X₁
  let W_ext : Matrix (n ⊕ n) n ℝ := fun ij k => Sum.elim (fun i => W₀ i k) (fun _ => 0) ij
  have hW_ext : IsContraction W_ext := by
    intro x
    have hsum : (W_ext *ᵥ x) ⬝ᵥ (W_ext *ᵥ x) = (W₀ *ᵥ x) ⬝ᵥ (W₀ *ᵥ x) := by
      simp [dotProduct, Matrix.mulVec, W_ext, Fintype.sum_sum_type]
    rw [hsum]
    exact hW₀ x
  have hWX : W_extᵀ * Z = W₀ᵀ * X₁ := by
    ext a b
    simp [Matrix.mul_apply, W_ext, Z, Fintype.sum_sum_type]
  rw [← heq₀, ← hWX]
  exact trace_transpose_mul_le_nuclearNorm Z hW_ext

/-! ## 5. Exact $2 \times 2$ PSD Trace-Square-Root Formula & Block Direct Sums -/

/-- For any $2 \times 2$ PSD matrix $B$, $\operatorname{tr}(B^{1/2}) = \sqrt{\operatorname{tr} B + 2\sqrt{\det B}}$. -/
theorem trace_psdSqrt_fin2 {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosSemidef) :
    Matrix.trace hB.sqrt =
      Real.sqrt ((B 0 0 + B 1 1) + 2 * Real.sqrt (B 0 0 * B 1 1 - B 0 1 * B 1 0)) := by
  have htr_eig := trace_eq_sum_eigenvalues hB.1
  have hdet_eig := hB.1.det_eq_prod_eigenvalues
  have hsqrt_tr := trace_psdSqrt_eq_sum_sqrt_eigenvalues hB
  rw [Fin.sum_univ_two] at htr_eig hsqrt_tr
  rw [Fin.prod_univ_two] at hdet_eig
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet_eig
  have htrB : Matrix.trace B = B 0 0 + B 1 1 := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hdetB : B.det = B 0 0 * B 1 1 - B 0 1 * B 1 0 := Matrix.det_fin_two B
  have h0 : 0 ≤ hB.1.eigenvalues 0 := hB.eigenvalues_nonneg 0
  have h1 : 0 ≤ hB.1.eigenvalues 1 := hB.eigenvalues_nonneg 1
  rw [hsqrt_tr, ← htrB, htr_eig, ← hdetB, hdet_eig, Real.sqrt_mul h0]
  have hsq : (Real.sqrt (hB.1.eigenvalues 0) + Real.sqrt (hB.1.eigenvalues 1)) ^ 2 =
      hB.1.eigenvalues 0 + hB.1.eigenvalues 1 +
      2 * (Real.sqrt (hB.1.eigenvalues 0) * Real.sqrt (hB.1.eigenvalues 1)) := by
    nlinarith [Real.sq_sqrt h0, Real.sq_sqrt h1]
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- Direct sum of two PSD matrices has $\operatorname{tr}((A \oplus B)^{1/2}) = \operatorname{tr}(A^{1/2}) + \operatorname{tr}(B^{1/2})$. -/
theorem trace_psdSqrt_fromBlocks {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : (Matrix.fromBlocks A 0 0 B).PosSemidef) :
    Matrix.trace hAB.sqrt = Matrix.trace hA.sqrt + Matrix.trace hB.sqrt := by
  let S := Matrix.fromBlocks hA.sqrt 0 0 hB.sqrt
  have hS_psd : S.PosSemidef := by
    refine ⟨?_, ?_⟩
    · rw [isHermitian_real_iff]
      ext ij kl
      cases ij <;> cases kl <;> simp [S, (isHermitian_real_iff.mp hA.posSemidef_sqrt.1).apply,
        (isHermitian_real_iff.mp hB.posSemidef_sqrt.1).apply]
    · intro x
      let x₁ : m → ℝ := fun i => x (Sum.inl i)
      let x₂ : n → ℝ := fun j => x (Sum.inr j)
      have hsplit : star x ⬝ᵥ S *ᵥ x = star x₁ ⬝ᵥ hA.sqrt *ᵥ x₁ + star x₂ ⬝ᵥ hB.sqrt *ᵥ x₂ := by
        simp [dotProduct, Matrix.mulVec, S, x₁, x₂, Fintype.sum_sum_type]
      rw [hsplit]
      exact add_nonneg (hA.posSemidef_sqrt.2 x₁) (hB.posSemidef_sqrt.2 x₂)
  have hS_sq : S ^ 2 = Matrix.fromBlocks A 0 0 B := by
    rw [sq]
    simp [S, Matrix.fromBlocks_multiply, hA.sqrt_mul_self, hB.sqrt_mul_self]
  rw [← hS_psd.eq_sqrt_of_sq_eq hAB hS_sq]
  simp [S, Matrix.trace, Fintype.sum_sum_type]

/-! ## 6. Orthogonal Quotient Decompositions and Eigenbasis Diagonalization Tools -/

/-- Orthogonal decomposition of a PSD matrix $A = Q_1 B_1 Q_1^\top + Q_2 B_2 Q_2^\top$. -/
theorem trace_psdSqrt_orthogonal_add {V k₁ k₂ : Type*} [Fintype V] [Fintype k₁] [Fintype k₂]
    [DecidableEq V] [DecidableEq k₁] [DecidableEq k₂]
    {A : Matrix V V ℝ} (hA : A.PosSemidef)
    {B₁ : Matrix k₁ k₁ ℝ} (hB₁ : B₁.PosSemidef)
    {B₂ : Matrix k₂ k₂ ℝ} (hB₂ : B₂.PosSemidef)
    (Q₁ : Matrix V k₁ ℝ) (Q₂ : Matrix V k₂ ℝ)
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) (hQ₁₂ : Q₁ᵀ * Q₂ = 0)
    (hdecomp : A = Q₁ * B₁ * Q₁ᵀ + Q₂ * B₂ * Q₂ᵀ) :
    Matrix.trace hA.sqrt = Matrix.trace hB₁.sqrt + Matrix.trace hB₂.sqrt := by
  let Q : Matrix V (k₁ ⊕ k₂) ℝ := fun v ij => Sum.elim (Q₁ v) (Q₂ v) ij
  have hQ₂₁ : Q₂ᵀ * Q₁ = 0 := by
    have := congr_arg Matrix.transpose hQ₁₂
    simpa [Matrix.transpose_mul] using this
  have hQTQ : Qᵀ * Q = 1 := by
    ext ij kl
    cases ij with
    | inl i =>
      cases kl with
      | inl k =>
        have h := congr_fun (congr_fun hQ₁ i) k
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Sum.elim_inl, Matrix.one_apply,
          Sum.inl.injEq] at h ⊢
        exact h
      | inr l =>
        simpa [Matrix.mul_apply, Q] using congr_fun (congr_fun hQ₁₂ i) l
    | inr j =>
      cases kl with
      | inl k =>
        simpa [Matrix.mul_apply, Q] using congr_fun (congr_fun hQ₂₁ j) k
      | inr l =>
        have h := congr_fun (congr_fun hQ₂ j) l
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Sum.elim_inr, Matrix.one_apply,
          Sum.inr.injEq] at h ⊢
        exact h
  let B := Matrix.fromBlocks B₁ 0 0 B₂
  have hB_psd : B.PosSemidef := by
    refine ⟨?_, ?_⟩
    · rw [isHermitian_real_iff]
      ext ij kl
      cases ij <;> cases kl <;> simp [B, (isHermitian_real_iff.mp hB₁.1).apply,
        (isHermitian_real_iff.mp hB₂.1).apply]
    · intro x
      let x₁ : k₁ → ℝ := fun i => x (Sum.inl i)
      let x₂ : k₂ → ℝ := fun j => x (Sum.inr j)
      have hsplit : star x ⬝ᵥ B *ᵥ x = star x₁ ⬝ᵥ B₁ *ᵥ x₁ + star x₂ ⬝ᵥ B₂ *ᵥ x₂ := by
        simp [dotProduct, Matrix.mulVec, B, x₁, x₂, Fintype.sum_sum_type]
      rw [hsplit]
      exact add_nonneg (hB₁.2 x₁) (hB₂.2 x₂)
  have hQBQ : A = Q * B * Qᵀ := by
    rw [hdecomp]
    ext u v
    simp [Matrix.mul_apply, Q, B, Fintype.sum_sum_type, Finset.sum_add_distrib, add_mul]
  rw [trace_psdSqrt_of_isometry_conj hA hB_psd Q hQTQ hQBQ]
  exact trace_psdSqrt_fromBlocks hB₁ hB₂ hB_psd

/-- Orthogonal decomposition of a symmetric matrix $R = Q_1 R_1 Q_1^\top + Q_2 R_2 Q_2^\top$. -/
theorem nuclearNorm_orthogonal_add {V k₁ k₂ : Type*} [Fintype V] [Fintype k₁] [Fintype k₂]
    [DecidableEq V] [DecidableEq k₁] [DecidableEq k₂]
    {R : Matrix V V ℝ} (hR : R.IsSymm)
    {R₁ : Matrix k₁ k₁ ℝ} (hR₁ : R₁.IsSymm)
    {R₂ : Matrix k₂ k₂ ℝ} (hR₂ : R₂.IsSymm)
    (Q₁ : Matrix V k₁ ℝ) (Q₂ : Matrix V k₂ ℝ)
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) (hQ₁₂ : Q₁ᵀ * Q₂ = 0)
    (hdecomp : R = Q₁ * R₁ * Q₁ᵀ + Q₂ * R₂ * Q₂ᵀ) :
    nuclearNorm R = nuclearNorm R₁ + nuclearNorm R₂ := by
  unfold nuclearNorm
  have hQ₂₁ : Q₂ᵀ * Q₁ = 0 := by
    have := congr_arg Matrix.transpose hQ₁₂
    simpa [Matrix.transpose_mul] using this
  have hRR : Rᴴ * R = Q₁ * (R₁ᴴ * R₁) * Q₁ᵀ + Q₂ * (R₂ᴴ * R₂) * Q₂ᵀ := by
    simp only [real_conjTranspose_eq_transpose, hR.eq, hR₁.eq, hR₂.eq]
    rw [hdecomp, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have h11 : (Q₁ * R₁ * Q₁ᵀ) * (Q₁ * R₁ * Q₁ᵀ) = Q₁ * (R₁ * R₁) * Q₁ᵀ := by
      calc (Q₁ * R₁ * Q₁ᵀ) * (Q₁ * R₁ * Q₁ᵀ) = Q₁ * (R₁ * (Q₁ᵀ * Q₁) * R₁) * Q₁ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = Q₁ * (R₁ * R₁) * Q₁ᵀ := by rw [hQ₁, Matrix.mul_one]
    have h22 : (Q₂ * R₂ * Q₂ᵀ) * (Q₂ * R₂ * Q₂ᵀ) = Q₂ * (R₂ * R₂) * Q₂ᵀ := by
      calc (Q₂ * R₂ * Q₂ᵀ) * (Q₂ * R₂ * Q₂ᵀ) = Q₂ * (R₂ * (Q₂ᵀ * Q₂) * R₂) * Q₂ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = Q₂ * (R₂ * R₂) * Q₂ᵀ := by rw [hQ₂, Matrix.mul_one]
    have h12 : (Q₁ * R₁ * Q₁ᵀ) * (Q₂ * R₂ * Q₂ᵀ) = 0 := by
      calc (Q₁ * R₁ * Q₁ᵀ) * (Q₂ * R₂ * Q₂ᵀ) = Q₁ * R₁ * (Q₁ᵀ * Q₂) * R₂ * Q₂ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQ₁₂]; simp
    have h21 : (Q₂ * R₂ * Q₂ᵀ) * (Q₁ * R₁ * Q₁ᵀ) = 0 := by
      calc (Q₂ * R₂ * Q₂ᵀ) * (Q₁ * R₁ * Q₁ᵀ) = Q₂ * R₂ * (Q₂ᵀ * Q₁) * R₁ * Q₁ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQ₂₁]; simp
    rw [h11, h22, h12, h21]; simp
  exact trace_psdSqrt_orthogonal_add
    (posSemidef_conjTranspose_mul_self_real R)
    (posSemidef_conjTranspose_mul_self_real R₁)
    (posSemidef_conjTranspose_mul_self_real R₂)
    Q₁ Q₂ hQ₁ hQ₂ hQ₁₂ hRR

/-- Nuclear norm of a real diagonal matrix equals $\sum_i |\lambda_i|$. -/
lemma nuclearNorm_diagonal {n : Type*} [Fintype n] [DecidableEq n] (lam : n → ℝ) :
    nuclearNorm (Matrix.diagonal lam) = ∑ i : n, |lam i| := by
  unfold nuclearNorm
  let S : Matrix n n ℝ := Matrix.diagonal (fun i => |lam i|)
  have hS_psd : S.PosSemidef := posSemidef_diagonal_real fun i => abs_nonneg _
  have hS_sq : S ^ 2 = (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam := by
    rw [sq, real_conjTranspose_eq_transpose, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    apply congr_arg Matrix.diagonal; ext i
    rw [← sq, sq_abs, sq]
  rw [← hS_psd.eq_sqrt_of_sq_eq (posSemidef_conjTranspose_mul_self_real _) hS_sq]
  simp [S, Matrix.trace_diagonal]

/-- If a symmetric matrix $R \in \mathbb{R}^{n \times n}$ has $|m| = |n|$ nonzero eigenvectors $v_k$
    corresponding to **pairwise distinct** eigenvalues $\mu_k$, then $\|R\|_* = \sum_k |\mu_k|$. -/
theorem nuclearNorm_eq_sum_abs_of_distinct_eigenvectors {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {R : Matrix n n ℝ} (hR : R.IsSymm)
    (e : m ≃ n) (v : m → n → ℝ) (μ : m → ℝ)
    (hμ_inj : Function.Injective μ)
    (hv_nz : ∀ k, v k ≠ 0)
    (heig : ∀ k, R *ᵥ v k = μ k • v k) :
    nuclearNorm R = ∑ k : m, |μ k| := by
  have horth : ∀ a b : m, a ≠ b → v a ⬝ᵥ v b = 0 := by
    intro a b hab
    have h1 : (R *ᵥ v a) ⬝ᵥ v b = μ a * (v a ⬝ᵥ v b) := by rw [heig a, smul_dotProduct, smul_eq_mul]
    have h2 : (R *ᵥ v a) ⬝ᵥ v b = μ b * (v a ⬝ᵥ v b) := by
      calc (R *ᵥ v a) ⬝ᵥ v b = v a ⬝ᵥ (Rᵀ *ᵥ v b) := mulVec_dotProduct_eq R (v a) (v b)
        _ = v a ⬝ᵥ (R *ᵥ v b) := by rw [hR.eq]
        _ = μ b * (v a ⬝ᵥ v b) := by rw [heig b, dotProduct_smul, smul_eq_mul]
    have hne : μ a ≠ μ b := hμ_inj.ne hab
    have hsub : (μ a - μ b) * (v a ⬝ᵥ v b) = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  have hv_pos : ∀ k : m, 0 < v k ⬝ᵥ v k := by
    intro k
    by_contra hle
    push_neg at hle
    have hnn : 0 ≤ v k ⬝ᵥ v k := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hzero : v k ⬝ᵥ v k = 0 := le_antisymm hle hnn
    apply hv_nz k
    ext i
    have hi : (v k i) ^ 2 ≤ ∑ j : n, (v k j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hsum0 : ∑ j : n, (v k j) ^ 2 = 0 := by simpa [dotProduct, sq] using hzero
    exact sq_eq_zero_iff.mp (le_antisymm (hsum0 ▸ hi) (sq_nonneg _))
  let nrm : m → ℝ := fun k => Real.sqrt (v k ⬝ᵥ v k)
  let Q : Matrix n n ℝ := fun i j => v (e.symm j) i / nrm (e.symm j)
  have hQTQ : Qᵀ * Q = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [Matrix.one_apply_eq]
      have hdot : (∑ x : n, v (e.symm j₁) x / nrm (e.symm j₁) * (v (e.symm j₁) x / nrm (e.symm j₁))) =
          (v (e.symm j₁) ⬝ᵥ v (e.symm j₁)) / (nrm (e.symm j₁)) ^ 2 := by
        simp only [dotProduct, sq, div_mul_div_comm, ← Finset.sum_div]
      rw [hdot, Real.sq_sqrt (hv_pos _).le, div_self (hv_pos _).ne']
    · rw [Matrix.one_apply_ne hj]
      have hne_m : e.symm j₁ ≠ e.symm j₂ := e.symm.injective.ne hj
      have hdot : (∑ x : n, v (e.symm j₁) x / nrm (e.symm j₁) * (v (e.symm j₂) x / nrm (e.symm j₂))) =
          (v (e.symm j₁) ⬝ᵥ v (e.symm j₂)) / (nrm (e.symm j₁) * nrm (e.symm j₂)) := by
        simp only [dotProduct, div_mul_div_comm, ← Finset.sum_div]
      rw [hdot, horth _ _ hne_m, zero_div]
  have hQQT : Q * Qᵀ = 1 := Matrix.mul_eq_one_comm.mp hQTQ
  let μ' : n → ℝ := fun j => μ (e.symm j)
  have hRQ : R * Q = Q * Matrix.diagonal μ' := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hij := congr_fun (heig (e.symm j)) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hij
    calc (R * Q) i j = (∑ x : n, R i x * v (e.symm j) x) / nrm (e.symm j) := by
          simp only [Matrix.mul_apply, Q, ← mul_div_assoc, ← Finset.sum_div]
      _ = (μ (e.symm j) * v (e.symm j) i) / nrm (e.symm j) := by rw [hij]
      _ = Q i j * μ' j := by simp [Q, μ']; ring
  have hdiag : Qᵀ * R * Q = Matrix.diagonal μ' := by
    rw [Matrix.mul_assoc, hRQ, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
  rw [← nuclearNorm_orthogonal_conj R Q hQTQ hQQT, hdiag, nuclearNorm_diagonal]
  exact Fintype.sum_equiv e.symm _ (fun k => |μ k|) (fun _ => rfl)

lemma complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma complex_im_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Direct proof that a real nonnegative diagonal lifted to `ℂ` is PSD over `ℂ`. -/
lemma posSemidef_diagonal_complex_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i => Complex.ofReal (d i))).PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro x
    rw [RCLike.nonneg_iff]
    constructor
    · change 0 ≤ (∑ i : n, (star x) i * ((Matrix.diagonal fun k => Complex.ofReal (d k)) *ᵥ x) i).re
      rw [complex_re_sum]
      simp only [Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def]
      refine Finset.sum_nonneg fun i _ => ?_
      have hre : (starRingEnd ℂ (x i) * (Complex.ofReal (d i) * x i)).re =
          d i * Complex.normSq (x i) := by
        simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
        ring
      rw [hre]
      exact mul_nonneg (hd i) (Complex.normSq_nonneg _)
    · change (∑ i : n, (star x) i * ((Matrix.diagonal fun k => Complex.ofReal (d k)) *ᵥ x) i).im = 0
      rw [complex_im_sum]
      simp only [Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring

/-- Unitary diagonalization over `ℂ` for a real symmetric matrix $R$. -/
theorem nuclearNorm_eq_sum_abs_of_complex_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.IsSymm)
    (U : Matrix n n ℂ) (μ : n → ℝ)
    (hU : Uᴴ * U = 1)
    (heig : (R.map Complex.ofReal) * U = U * Matrix.diagonal (fun k => Complex.ofReal (μ k))) :
    nuclearNorm R = ∑ k : n, |μ k| := by
  let φ : ℝ →+* ℂ := Complex.ofRealHom
  let hRR := posSemidef_conjTranspose_mul_self_real R
  let S_R : Matrix n n ℝ := hRR.sqrt
  let S_C : Matrix n n ℂ := φ.mapMatrix S_R
  have hSC_psd : S_C.PosSemidef := by
    let V_R : Matrix n n ℝ := hRR.1.eigenvectorUnitary
    let d_R : n → ℝ := Real.sqrt ∘ hRR.1.eigenvalues
    have hSR_def : S_R = V_R * Matrix.diagonal d_R * V_Rᵀ := by
      change hRR.sqrt = _
      unfold Matrix.PosSemidef.sqrt
      rw [real_star_eq_transpose]
      rfl
    let V_C : Matrix n n ℂ := φ.mapMatrix V_R
    have hVC_adj : V_Cᴴ = φ.mapMatrix (V_Rᵀ) := by
      ext i j; simp [V_C, φ]
    have hSC_eq : φ.mapMatrix S_R =
        V_C * Matrix.diagonal (fun i => Complex.ofReal (d_R i)) * V_Cᴴ := by
      rw [hSR_def, map_mul, map_mul, hVC_adj]
      congr 2
      ext i j; by_cases h : i = j <;> simp [φ, h]
    change (φ.mapMatrix S_R).PosSemidef
    rw [hSC_eq]
    exact (posSemidef_diagonal_complex_ofReal fun _ => Real.sqrt_nonneg _).mul_mul_conjTranspose_same V_C
  have hSC_sq : S_C ^ 2 = (φ.mapMatrix R) ^ 2 := by
    change (φ.mapMatrix S_R) ^ 2 = _
    rw [← map_pow, hRR.sq_sqrt, real_conjTranspose_eq_transpose, hR.eq, ← sq, map_pow]
  have hUU : U * Uᴴ = 1 := Matrix.mul_eq_one_comm.mp hU
  let Dabs : Matrix n n ℂ := Matrix.diagonal (fun k => Complex.ofReal |μ k|)
  let T_C : Matrix n n ℂ := U * Dabs * Uᴴ
  have hTC_psd : T_C.PosSemidef :=
    (posSemidef_diagonal_complex_ofReal fun _ => abs_nonneg _).mul_mul_conjTranspose_same U
  have hRC_eq : φ.mapMatrix R = U * Matrix.diagonal (fun k => Complex.ofReal (μ k)) * Uᴴ := by
    have hmap : φ.mapMatrix R = R.map Complex.ofReal := rfl
    rw [hmap, ← Matrix.mul_one (R.map Complex.ofReal), ← hUU, ← Matrix.mul_assoc, heig]
  have hTC_sq : T_C ^ 2 = (φ.mapMatrix R) ^ 2 := by
    have hD_sq : Dabs * Dabs = Matrix.diagonal (fun k => Complex.ofReal (μ k)) *
        Matrix.diagonal (fun k => Complex.ofReal (μ k)) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      apply congr_arg Matrix.diagonal; ext k
      have hreal : |μ k| * |μ k| = μ k * μ k := by rw [← sq, sq_abs, sq]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal]
    calc T_C ^ 2 = U * (Dabs * (Uᴴ * U) * Dabs) * Uᴴ := by
          rw [sq]; simp only [T_C, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => Complex.ofReal (μ k)) * (Uᴴ * U) *
          Matrix.diagonal (fun k => Complex.ofReal (μ k))) * Uᴴ := by
          rw [hU, Matrix.mul_one, Matrix.mul_one, hD_sq]
      _ = (U * Matrix.diagonal (fun k => Complex.ofReal (μ k)) * Uᴴ) ^ 2 := by
          rw [sq]; simp only [Matrix.mul_assoc]
      _ = (φ.mapMatrix R) ^ 2 := by rw [← hRC_eq]
  have hSC_eq_TC : S_C = T_C := hSC_psd.eq_of_sq_eq_sq hTC_psd (hSC_sq.trans hTC_sq.symm)
  have htr_C : Complex.ofReal (Matrix.trace S_R) = ∑ k : n, Complex.ofReal |μ k| := by
    have htr_map : Complex.ofReal (Matrix.trace S_R) = Matrix.trace S_C := by
      simp [S_C, Matrix.trace, φ]
    rw [htr_map, hSC_eq_TC]
    change Matrix.trace (U * Dabs * Uᴴ) = _
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  exact htr_C

end RandicEnergy
