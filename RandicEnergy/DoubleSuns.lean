import RandicEnergy.PathsCycles

/-!
# Quotient Spectral Reduction Tools & Antisymmetric $P_2$-Branch Projector

This module establishes the core matrix-reduction tools used throughout Sections 2, 3, and 5:
1. `nuclearNorm_transpose`: $\|N^\top\|_* = \|N\|_*$ for any rectangular matrix $N$.
2. `nuclearNorm_bipartite`: for $B = \begin{pmatrix} 0 & N \\ N^\top & 0 \end{pmatrix}$,
   $\|B\|_* = 2\operatorname{tr}((N^\top N)^{1/2})$.
3. `trace_psdSqrt_peel_idempotent`: peeling an orthogonal symmetric idempotent $P^2 = P$
   gives $\operatorname{tr}((c^2 P + Q B Q^\top)^{1/2}) = c\operatorname{tr} P + \operatorname{tr}(B^{1/2})$.
4. `trace_psdSqrt_fin3_of_eigenvalue_one`: for $E \in \mathbb{R}^{3\times 3}$ PSD with $E u = u$ ($u \ne 0$),
   $\operatorname{tr}(E^{1/2}) = 1 + \sqrt{(\operatorname{tr} E - 1) + 2\sqrt{\det E}}$.
5. `p2AntiProj`: centered antisymmetric projector on $p$ disjoint $P_2$-branches, with symmetry,
   idempotence $P^2 = P$, and trace $\operatorname{tr} P = 2(p - 1)$.
-/

namespace RandicEnergy

open scoped Matrix BigOperators

/-! ## 1. Bipartite Nuclear Norm, Idempotent Mode Peeling, and $3\times 3$ Unit-Eigenvalue Formula -/

/-- The transpose of a contraction is a contraction. -/
lemma isContraction_transpose {m n : Type*} [Fintype m] [Fintype n]
    {W : Matrix m n ℝ} (hW : IsContraction W) : IsContraction Wᵀ := by
  intro y
  let x : n → ℝ := Wᵀ *ᵥ y
  have hxy : x ⬝ᵥ x = y ⬝ᵥ (W *ᵥ x) := by
    calc (Wᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (Wᵀᵀ *ᵥ x) := mulVec_dotProduct_eq Wᵀ y x
      _ = y ⬝ᵥ (W *ᵥ x) := by rw [Matrix.transpose_transpose]
  have hcs : (x ⬝ᵥ x) ^ 2 ≤ (y ⬝ᵥ y) * (x ⬝ᵥ x) := by
    calc (x ⬝ᵥ x) ^ 2 = (y ⬝ᵥ (W *ᵥ x)) ^ 2 := by rw [hxy]
      _ ≤ (y ⬝ᵥ y) * ((W *ᵥ x) ⬝ᵥ (W *ᵥ x)) := dotProduct_sq_le y (W *ᵥ x)
      _ ≤ (y ⬝ᵥ y) * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left (hW x)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  by_cases hx0 : x ⬝ᵥ x = 0
  · change x ⬝ᵥ x ≤ y ⬝ᵥ y
    rw [hx0]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  · have hx_pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne hx_nn (Ne.symm hx0)
    change x ⬝ᵥ x ≤ y ⬝ᵥ y
    nlinarith

private lemma nuclearNorm_le_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix m n ℝ) :
    nuclearNorm X ≤ nuclearNorm Xᵀ := by
  obtain ⟨W₀, hW₀, heq⟩ := exists_contraction_trace_eq_nuclearNorm X
  rw [← heq]
  have htr : Matrix.trace (W₀ᵀ * X) = Matrix.trace ((W₀ᵀ)ᵀ * Xᵀ) := by
    calc Matrix.trace (W₀ᵀ * X) = Matrix.trace ((W₀ᵀ * X)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (Xᵀ * W₀) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = Matrix.trace ((W₀ᵀ)ᵀ * Xᵀ) := by rw [Matrix.transpose_transpose, Matrix.trace_mul_comm]
  rw [htr]
  exact trace_transpose_mul_le_nuclearNorm Xᵀ (isContraction_transpose hW₀)

/-- Transpose invariance of nuclear norm: $\|N^\top\|_* = \|N\|_*$. -/
theorem nuclearNorm_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (N : Matrix m n ℝ) :
    nuclearNorm Nᵀ = nuclearNorm N :=
  le_antisymm (by simpa using nuclearNorm_le_transpose Nᵀ) (nuclearNorm_le_transpose N)

/-- For any bipartite symmetric matrix $B = \begin{pmatrix} 0 & N \\ N^\top & 0 \end{pmatrix}$,
    $\|B\|_* = 2\|N\|_* = 2\operatorname{tr}((N^\top N)^{1/2})$. -/
theorem nuclearNorm_bipartite {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (N : Matrix m n ℝ) :
    nuclearNorm (Matrix.fromBlocks (0 : Matrix m m ℝ) N Nᵀ (0 : Matrix n n ℝ)) =
      2 * Matrix.trace (posSemidef_conjTranspose_mul_self_real N).sqrt := by
  let B := Matrix.fromBlocks (0 : Matrix m m ℝ) N Nᵀ (0 : Matrix n n ℝ)
  have hBB : Bᴴ * B = Matrix.fromBlocks (Nᵀᴴ * Nᵀ) 0 0 (Nᴴ * N) := by
    simp [B, real_conjTranspose_eq_transpose, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply]
  have htr : nuclearNorm B =
      Matrix.trace (posSemidef_conjTranspose_mul_self_real Nᵀ).sqrt +
        Matrix.trace (posSemidef_conjTranspose_mul_self_real N).sqrt := by
    unfold nuclearNorm
    have hblk_psd : (Matrix.fromBlocks (Nᵀᴴ * Nᵀ) 0 0 (Nᴴ * N)).PosSemidef := by
      rw [← hBB]; exact posSemidef_conjTranspose_mul_self_real B
    rw [psdSqrt_congr (posSemidef_conjTranspose_mul_self_real B) hblk_psd hBB]
    exact trace_psdSqrt_fromBlocks
      (posSemidef_conjTranspose_mul_self_real Nᵀ)
      (posSemidef_conjTranspose_mul_self_real N) hblk_psd
  have hNT : Matrix.trace (posSemidef_conjTranspose_mul_self_real Nᵀ).sqrt =
      Matrix.trace (posSemidef_conjTranspose_mul_self_real N).sqrt :=
    nuclearNorm_transpose N
  rw [htr, hNT]; ring

/-- Peeling an orthogonal symmetric idempotent $P$ ($P^\top = P$, $P^2 = P$, $P Q = 0$, $Q^\top Q = 1$):
    if $M = c^2 P + Q B Q^\top$ with $c \ge 0$ and $B \succeq 0$, then
    $\operatorname{tr}(M^{1/2}) = c \operatorname{tr} P + \operatorname{tr}(B^{1/2})$. -/
theorem trace_psdSqrt_peel_idempotent {V k : Type*} [Fintype V] [Fintype k]
    [DecidableEq V] [DecidableEq k]
    {M : Matrix V V ℝ} (hM : M.PosSemidef)
    (P : Matrix V V ℝ) (hP_symm : P.IsSymm) (hP_idem : P * P = P)
    (Q : Matrix V k ℝ) (hQ : Qᵀ * Q = 1) (hPQ : P * Q = 0)
    {B : Matrix k k ℝ} (hB : B.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c)
    (hdecomp : M = (c ^ 2) • P + Q * B * Qᵀ) :
    Matrix.trace hM.sqrt = c * Matrix.trace P + Matrix.trace hB.sqrt := by
  have hQTP : Qᵀ * P = 0 := by
    have := congr_arg Matrix.transpose hPQ
    simpa [Matrix.transpose_mul, hP_symm.eq] using this
  have hP_psd : (c • P).PosSemidef := by
    refine ⟨isHermitian_real_iff.mpr (by rw [Matrix.IsSymm, Matrix.transpose_smul, hP_symm.eq]), fun x => ?_⟩
    have hsq : x ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
      rw [mulVec_self_dotProduct, hP_symm.eq, hP_idem]
    have hnn : 0 ≤ (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hstar : star x = x := by ext i; simp
    rw [hstar, Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul, hsq]
    exact mul_nonneg hc hnn
  let S : Matrix V V ℝ := c • P + Q * hB.sqrt * Qᴴ
  have hS_psd : S.PosSemidef :=
    hP_psd.add (hB.posSemidef_sqrt.mul_mul_conjTranspose_same Q)
  have hS_sq : S ^ 2 = M := by
    have h12 : (c • P) * (Q * hB.sqrt * Qᵀ) = 0 := by
      rw [Matrix.smul_mul]
      have : P * (Q * hB.sqrt * Qᵀ) = (P * Q) * hB.sqrt * Qᵀ := by simp only [Matrix.mul_assoc]
      rw [this, hPQ]; simp
    have h21 : (Q * hB.sqrt * Qᵀ) * (c • P) = 0 := by
      rw [Matrix.mul_smul]
      have : (Q * hB.sqrt * Qᵀ) * P = Q * hB.sqrt * (Qᵀ * P) := by simp only [Matrix.mul_assoc]
      rw [this, hQTP]; simp
    have h11 : (c • P) * (c • P) = (c ^ 2) • P := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hP_idem]
    have h22 : (Q * hB.sqrt * Qᵀ) * (Q * hB.sqrt * Qᵀ) = Q * B * Qᵀ := by
      calc (Q * hB.sqrt * Qᵀ) * (Q * hB.sqrt * Qᵀ)
          = Q * (hB.sqrt * (Qᵀ * Q) * hB.sqrt) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (hB.sqrt * hB.sqrt) * Qᵀ := by rw [hQ, Matrix.mul_one]
        _ = Q * B * Qᵀ := by rw [hB.sqrt_mul_self]
    calc S ^ 2 = (c • P + Q * hB.sqrt * Qᵀ) * (c • P + Q * hB.sqrt * Qᵀ) := by
          rw [sq]; simp [S, real_conjTranspose_eq_transpose]
      _ = (c • P) * (c • P) + (c • P) * (Q * hB.sqrt * Qᵀ) +
          ((Q * hB.sqrt * Qᵀ) * (c • P) + (Q * hB.sqrt * Qᵀ) * (Q * hB.sqrt * Qᵀ)) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← add_assoc]
      _ = (c ^ 2) • P + Q * B * Qᵀ := by rw [h11, h12, h21, h22]; simp
      _ = M := hdecomp.symm
  rw [← hS_psd.eq_sqrt_of_sq_eq hM hS_sq]
  simp only [S, real_conjTranspose_eq_transpose, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_cycle Q hB.sqrt Qᵀ, hQ, Matrix.one_mul]

/-- Polymorphic helper: if $E$ is Hermitian and $E u = u$ for $u \ne 0$, some eigenvalue of $E$ is $1$. -/
lemma exists_eigenvalue_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} (hE : E.IsHermitian) {u : n → ℝ} (hu_nz : u ≠ 0) (hu_eig : E *ᵥ u = u) :
    ∃ i : n, hE.eigenvalues i = 1 := by
  have hU_mul_star : (hE.eigenvectorUnitary : Matrix n n ℝ) *
      (hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 :=
    unitary_mul_transpose_self hE.eigenvectorUnitary
  have hdiag_eq : (hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ * E *
      (hE.eigenvectorUnitary : Matrix n n ℝ) = Matrix.diagonal hE.eigenvalues := by
    rw [← real_star_eq_transpose (hE.eigenvectorUnitary : Matrix n n ℝ)]
    simpa using hE.star_mul_self_mul_eq_diagonal
  generalize (hE.eigenvectorUnitary : Matrix n n ℝ) = U at hU_mul_star hdiag_eq
  generalize hE.eigenvalues = lam at hdiag_eq ⊢
  let y : n → ℝ := Uᵀ *ᵥ u
  have hy_nz : y ≠ 0 := by
    intro hy0
    apply hu_nz
    calc u = (U * Uᵀ) *ᵥ u := by rw [hU_mul_star, Matrix.one_mulVec]
      _ = U *ᵥ y := (Matrix.mulVec_mulVec u U Uᵀ).symm
      _ = 0 := by rw [hy0, Matrix.mulVec_zero]
  have hy_eig : Matrix.diagonal lam *ᵥ y = y := by
    rw [← hdiag_eq, Matrix.mul_assoc]
    calc (Uᵀ * (E * U)) *ᵥ y = Uᵀ *ᵥ ((E * U) *ᵥ (Uᵀ *ᵥ u)) := (Matrix.mulVec_mulVec y Uᵀ (E * U)).symm
      _ = Uᵀ *ᵥ (E *ᵥ ((U * Uᵀ) *ᵥ u)) := by
            rw [Matrix.mulVec_mulVec u (E * U) Uᵀ, Matrix.mul_assoc E U Uᵀ,
                ← Matrix.mulVec_mulVec u E (U * Uᵀ)]
      _ = Uᵀ *ᵥ (E *ᵥ u) := by rw [hU_mul_star, Matrix.one_mulVec]
      _ = y := by rw [hu_eig]
  obtain ⟨i₀, hi₀⟩ : ∃ i : n, y i ≠ 0 := Function.ne_iff.mp hy_nz
  refine ⟨i₀, ?_⟩
  have hi := congr_fun hy_eig i₀
  simp only [Matrix.mulVec_diagonal] at hi
  exact mul_right_cancel₀ hi₀ (hi.trans (one_mul (y i₀)).symm)

/-- For a $3 \times 3$ PSD matrix $E$ possessing a nonzero eigenvector $u$ with eigenvalue $1$ ($E u = u$),
    $$\operatorname{tr}(E^{1/2}) = 1 + \sqrt{(\operatorname{tr} E - 1) + 2\sqrt{\det E}}.$$ -/
theorem trace_psdSqrt_fin3_of_eigenvalue_one {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.PosSemidef)
    {u : Fin 3 → ℝ} (hu_nz : u ≠ 0) (hu_eig : E *ᵥ u = u) :
    Matrix.trace hE.sqrt =
      1 + Real.sqrt ((Matrix.trace E - 1) + 2 * Real.sqrt E.det) := by
  obtain ⟨i₀, heig_one⟩ := exists_eigenvalue_eq_one hE.1 hu_nz hu_eig
  have htr_eig := trace_eq_sum_eigenvalues hE.1
  have hdet_eig := hE.1.det_eq_prod_eigenvalues
  have hsqrt_tr := trace_psdSqrt_eq_sum_sqrt_eigenvalues hE
  rw [Fin.sum_univ_three] at htr_eig hsqrt_tr
  rw [Fin.prod_univ_three] at hdet_eig
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet_eig
  have h0 := hE.eigenvalues_nonneg 0
  have h1 := hE.eigenvalues_nonneg 1
  have h2 := hE.eigenvalues_nonneg 2
  have pair_id : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      Real.sqrt a + Real.sqrt b = Real.sqrt ((a + b) + 2 * Real.sqrt (a * b)) := by
    intro a b ha hb
    rw [Real.sqrt_mul ha]
    have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * (Real.sqrt a * Real.sqrt b) := by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  fin_cases i₀
  · change hE.1.eigenvalues 0 = 1 at heig_one
    rw [heig_one, Real.sqrt_one] at hsqrt_tr
    rw [heig_one, one_mul] at hdet_eig
    have hsum_ab : hE.1.eigenvalues 1 + hE.1.eigenvalues 2 = Matrix.trace E - 1 := by linarith
    have hprod_ab : hE.1.eigenvalues 1 * hE.1.eigenvalues 2 = E.det := hdet_eig.symm
    rw [hsqrt_tr, add_assoc, pair_id h1 h2, hsum_ab, hprod_ab]
  · change hE.1.eigenvalues 1 = 1 at heig_one
    rw [heig_one, Real.sqrt_one] at hsqrt_tr
    rw [heig_one, mul_one] at hdet_eig
    have hsum_ab : hE.1.eigenvalues 0 + hE.1.eigenvalues 2 = Matrix.trace E - 1 := by linarith
    have hprod_ab : hE.1.eigenvalues 0 * hE.1.eigenvalues 2 = E.det := hdet_eig.symm
    have hrearr : Real.sqrt (hE.1.eigenvalues 0) + 1 + Real.sqrt (hE.1.eigenvalues 2) =
        1 + (Real.sqrt (hE.1.eigenvalues 0) + Real.sqrt (hE.1.eigenvalues 2)) := by ring
    rw [hsqrt_tr, hrearr, pair_id h0 h2, hsum_ab, hprod_ab]
  · change hE.1.eigenvalues 2 = 1 at heig_one
    rw [heig_one, Real.sqrt_one] at hsqrt_tr
    rw [heig_one, mul_one] at hdet_eig
    have hsum_ab : hE.1.eigenvalues 0 + hE.1.eigenvalues 1 = Matrix.trace E - 1 := by linarith
    have hprod_ab : hE.1.eigenvalues 0 * hE.1.eigenvalues 1 = E.det := hdet_eig.symm
    have hrearr : Real.sqrt (hE.1.eigenvalues 0) + Real.sqrt (hE.1.eigenvalues 1) + 1 =
        1 + (Real.sqrt (hE.1.eigenvalues 0) + Real.sqrt (hE.1.eigenvalues 1)) := by ring
    rw [hsqrt_tr, hrearr, pair_id h0 h1, hsum_ab, hprod_ab]

/-! ## 2. Reusable Antisymmetric $P_2$-Branch Projector on `Fin n` -/

/-- Centered projector $I_p - \frac{1}{p}\mathbf{1}\mathbf{1}^\top$ embedded on $p$ disjoint $P_2$-branches
    at indices `offset + 2*k` (midpoint) and `offset + 2*k + 1` (leaf) inside `Fin n`. -/
noncomputable def p2AntiProj (n offset p : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if p = 0 then 0
  else fun i j =>
    if offset ≤ i.val ∧ i.val < offset + 2 * p ∧
       offset ≤ j.val ∧ j.val < offset + 2 * p ∧
       (i.val - offset) % 2 = (j.val - offset) % 2 then
      (if i = j then (1 : ℝ) else 0) - 1 / (p : ℝ)
    else 0

lemma p2AntiProj_isSymm (n offset p : ℕ) : (p2AntiProj n offset p).IsSymm := by
  ext i j
  unfold p2AntiProj
  split_ifs with hp <;> simp only [Matrix.transpose_apply, Matrix.zero_apply]
  by_cases h : offset ≤ j.val ∧ j.val < offset + 2 * p ∧
      offset ≤ i.val ∧ i.val < offset + 2 * p ∧
      (j.val - offset) % 2 = (i.val - offset) % 2
  · have h' : offset ≤ i.val ∧ i.val < offset + 2 * p ∧
        offset ≤ j.val ∧ j.val < offset + 2 * p ∧
        (i.val - offset) % 2 = (j.val - offset) % 2 :=
      ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩
    rw [if_pos h, if_pos h']
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · have h' : ¬(offset ≤ i.val ∧ i.val < offset + 2 * p ∧
        offset ≤ j.val ∧ j.val < offset + 2 * p ∧
        (i.val - offset) % 2 = (j.val - offset) % 2) := fun hh =>
      h ⟨hh.2.2.1, hh.2.2.2.1, hh.1, hh.2.1, hh.2.2.2.2.symm⟩
    rw [if_neg h, if_neg h']

lemma p2AntiProj_idem {n offset p : ℕ} (hfit : offset + 2 * p ≤ n) :
    p2AntiProj n offset p * p2AntiProj n offset p = p2AntiProj n offset p := by
  by_cases hp : p = 0
  · subst hp; simp [p2AntiProj]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  ext i j
  rw [Matrix.mul_apply]
  unfold p2AntiProj
  simp only [if_neg hp]
  by_cases hij_in : offset ≤ i.val ∧ i.val < offset + 2 * p ∧
      offset ≤ j.val ∧ j.val < offset + 2 * p ∧
      (i.val - offset) % 2 = (j.val - offset) % 2
  · rw [if_pos hij_in]
    let r := (i.val - offset) % 2
    have hr_lt : r < 2 := Nat.mod_lt _ (by norm_num)
    let emb : Fin p ↪ Fin n :=
      ⟨fun k => ⟨offset + 2 * k.val + r, by omega⟩, fun a b hab => by
        simp only [Fin.ext_iff] at hab; ext; omega⟩
    have hsupp : ∀ x : Fin n, x ∉ Finset.univ.map emb →
        (if offset ≤ i.val ∧ i.val < offset + 2 * p ∧ offset ≤ x.val ∧ x.val < offset + 2 * p ∧
            (i.val - offset) % 2 = (x.val - offset) % 2
          then (if i = x then (1 : ℝ) else 0) - 1 / (p : ℝ) else 0) *
        (if offset ≤ x.val ∧ x.val < offset + 2 * p ∧ offset ≤ j.val ∧ j.val < offset + 2 * p ∧
            (x.val - offset) % 2 = (j.val - offset) % 2
          then (if x = j then (1 : ℝ) else 0) - 1 / (p : ℝ) else 0) = 0 := by
      intro x hx
      by_cases hx_in : offset ≤ x.val ∧ x.val < offset + 2 * p ∧ (i.val - offset) % 2 = (x.val - offset) % 2
      · exfalso; apply hx
        rw [Finset.mem_map]
        refine ⟨⟨(x.val - offset) / 2, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp [emb, r]; omega
      · have hnot : ¬(offset ≤ i.val ∧ i.val < offset + 2 * p ∧ offset ≤ x.val ∧ x.val < offset + 2 * p ∧
            (i.val - offset) % 2 = (x.val - offset) % 2) := fun hh =>
          hx_in ⟨hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2⟩
        rw [if_neg hnot, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun x _ hx => hsupp x hx),
      Finset.sum_map]
    have hi_mem : ∃ ki : Fin p, emb ki = i :=
      ⟨⟨(i.val - offset) / 2, by omega⟩, by ext; dsimp [emb, r]; omega⟩
    have hj_mem : ∃ kj : Fin p, emb kj = j :=
      ⟨⟨(j.val - offset) / 2, by omega⟩, by ext; dsimp [emb, r]; omega⟩
    obtain ⟨ki, hki⟩ := hi_mem
    obtain ⟨kj, hkj⟩ := hj_mem
    rw [← hki, ← hkj]
    have hterm : ∀ k : Fin p,
        (if offset ≤ (emb ki).val ∧ (emb ki).val < offset + 2 * p ∧
            offset ≤ (emb k).val ∧ (emb k).val < offset + 2 * p ∧
            ((emb ki).val - offset) % 2 = ((emb k).val - offset) % 2
          then (if emb ki = emb k then (1 : ℝ) else 0) - 1 / (p : ℝ) else 0) *
        (if offset ≤ (emb k).val ∧ (emb k).val < offset + 2 * p ∧
            offset ≤ (emb kj).val ∧ (emb kj).val < offset + 2 * p ∧
            ((emb k).val - offset) % 2 = ((emb kj).val - offset) % 2
          then (if emb k = emb kj then (1 : ℝ) else 0) - 1 / (p : ℝ) else 0) =
        ((if ki = k then (1 : ℝ) else 0) - 1 / (p : ℝ)) *
          ((if k = kj then (1 : ℝ) else 0) - 1 / (p : ℝ)) := by
      intro k
      have hk1 : offset ≤ (emb ki).val ∧ (emb ki).val < offset + 2 * p ∧
          offset ≤ (emb k).val ∧ (emb k).val < offset + 2 * p ∧
          ((emb ki).val - offset) % 2 = ((emb k).val - offset) % 2 := by
        dsimp [emb]; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
      have hk2 : offset ≤ (emb k).val ∧ (emb k).val < offset + 2 * p ∧
          offset ≤ (emb kj).val ∧ (emb kj).val < offset + 2 * p ∧
          ((emb k).val - offset) % 2 = ((emb kj).val - offset) % 2 := by
        dsimp [emb]; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
      rw [if_pos hk1, if_pos hk2]
      simp only [emb.injective.eq_iff]
    simp_rw [hterm, emb.injective.eq_iff]
    have hexp : ∀ k : Fin p,
        ((if ki = k then (1 : ℝ) else 0) - 1 / (p : ℝ)) *
          ((if k = kj then (1 : ℝ) else 0) - 1 / (p : ℝ)) =
        (if k = ki ∧ k = kj then (1 : ℝ) else 0) -
          (if k = ki then 1 / (p : ℝ) else 0) -
          (if k = kj then 1 / (p : ℝ) else 0) +
          1 / ((p : ℝ) ^ 2) := by
      intro k
      by_cases h1 : k = ki
      · subst h1
        by_cases h2 : k = kj
        · subst h2; simp; ring
        · simp [h2]; ring
      · have h1' : ki ≠ k := Ne.symm h1
        by_cases h2 : k = kj
        · subst h2; simp [h1, h1']; ring
        · simp [h1, h1', h2]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hkij : ki = kj
    · subst hkij
      simp only [and_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      field_simp [hp_pos.ne']; ring
    · have hzero : (∑ x : Fin p, if x = ki ∧ x = kj then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with h
        · exact absurd (h.1.symm.trans h.2) hkij
        · rfl
      rw [hzero, if_neg hkij]
      field_simp [hp_pos.ne']; ring
  · rw [if_neg hij_in]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : offset ≤ i.val ∧ i.val < offset + 2 * p ∧
        offset ≤ x.val ∧ x.val < offset + 2 * p ∧
        (i.val - offset) % 2 = (x.val - offset) % 2
    · have h2 : ¬(offset ≤ x.val ∧ x.val < offset + 2 * p ∧
          offset ≤ j.val ∧ j.val < offset + 2 * p ∧
          (x.val - offset) % 2 = (j.val - offset) % 2) := fun hh =>
        hij_in ⟨h1.1, h1.2.1, hh.2.2.1, hh.2.2.2.1, h1.2.2.2.2.trans hh.2.2.2.2⟩
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma p2AntiProj_trace {n offset p : ℕ} (hp : 1 ≤ p) (hfit : offset + 2 * p ≤ n) :
    Matrix.trace (p2AntiProj n offset p) = 2 * ((p : ℝ) - 1) := by
  have hp0 : p ≠ 0 := by omega
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hdiag_sum : Matrix.trace (p2AntiProj n offset p) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => offset ≤ i.val ∧ i.val < offset + 2 * p),
        ((1 : ℝ) - 1 / (p : ℝ)) := by
    rw [Matrix.trace, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Matrix.diag_apply, p2AntiProj]
    rw [if_neg hp0]
    by_cases h : offset ≤ i.val ∧ i.val < offset + 2 * p
    · rw [if_pos ⟨h.1, h.2, h.1, h.2, rfl⟩, if_pos rfl, if_pos h]
    · have h' : ¬(offset ≤ i.val ∧ i.val < offset + 2 * p ∧ offset ≤ i.val ∧ i.val < offset + 2 * p ∧
          (i.val - offset) % 2 = (i.val - offset) % 2) := fun hh => h ⟨hh.1, hh.2.1⟩
      rw [if_neg h', if_neg h]
  rw [hdiag_sum, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun i : Fin n => offset ≤ i.val ∧ i.val < offset + 2 * p)).card =
      2 * p := by
    trans (Finset.range (2 * p)).card
    · refine Finset.card_bij (fun (i : Fin n) _ => i.val - offset) ?_ ?_ ?_
      · intro i hi; dsimp only; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_range]; omega
      · intro a ha b hb hab; dsimp only at hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; ext; omega
      · intro k hk; rw [Finset.mem_range] at hk
        refine ⟨⟨offset + k, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · dsimp only; omega
    · exact Finset.card_range (2 * p)
  rw [hcard]; push_cast; field_simp [hp_pos.ne']; ring

end RandicEnergy
