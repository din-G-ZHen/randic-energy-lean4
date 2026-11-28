import RandicEnergy.SpectralTools

/-!
# Spectral Norm Bound for $R(G)$ and Polar / Hoffman–Wielandt Nuclear-Norm Certificate (Appendix A)
-/

namespace RandicEnergy

open scoped Matrix BigOperators

/-! ## 1. Frobenius Norm Properties -/

lemma frobNormSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobNormSq (0 : Matrix m n ℝ) = 0 := by
  simp [frobNormSq]

lemma frobNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobNorm (0 : Matrix m n ℝ) = 0 := by
  simp [frobNorm, frobNormSq_zero]

lemma frobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm (-A) = frobNorm A := by
  unfold frobNorm frobNormSq; simp

/-- Triangle inequality for Frobenius norm: $\|A + B\|_F \le \|A\|_F + \|B\|_F$. -/
lemma frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  let a : m × n → ℝ := fun ij => A ij.1 ij.2
  let b : m × n → ℝ := fun ij => B ij.1 ij.2
  have ha_sq : a ⬝ᵥ a = frobNormSq A := by
    simp [dotProduct, a, frobNormSq, Fintype.sum_prod_type, sq]
  have hb_sq : b ⬝ᵥ b = frobNormSq B := by
    simp [dotProduct, b, frobNormSq, Fintype.sum_prod_type, sq]
  have hab_sq : frobNormSq (A + B) = a ⬝ᵥ a + 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
    calc frobNormSq (A + B) = ∑ ij : m × n, (a ij + b ij) ^ 2 := by
          simp [frobNormSq, a, b, Fintype.sum_prod_type]
      _ = ∑ ij : m × n, ((a ij) ^ 2 + 2 * (a ij * b ij) + (b ij) ^ 2) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = a ⬝ᵥ a + 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct, sq]
  have hcs := abs_dotProduct_le a b
  have hab_le : a ⬝ᵥ b ≤ frobNorm A * frobNorm B := by
    calc a ⬝ᵥ b ≤ |a ⬝ᵥ b| := le_abs_self _
      _ ≤ Real.sqrt (a ⬝ᵥ a) * Real.sqrt (b ⬝ᵥ b) := hcs
      _ = frobNorm A * frobNorm B := by rw [ha_sq, hb_sq]; rfl
  apply sqrt_le_of_sq_le (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))
  have hA2 : frobNorm A ^ 2 = frobNormSq A := Real.sq_sqrt (frobNormSq_nonneg A)
  have hB2 : frobNorm B ^ 2 = frobNormSq B := Real.sq_sqrt (frobNormSq_nonneg B)
  have hexp : (frobNorm A + frobNorm B) ^ 2 =
      frobNorm A ^ 2 + 2 * (frobNorm A * frobNorm B) + frobNorm B ^ 2 := by ring
  linarith

/-- If $W$ is a contraction ($\|W\|_2 \le 1$), then $\|W B\|_F \le \|B\|_F$. -/
lemma frobNorm_contraction_mul_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    {W : Matrix m n ℝ} (hW : IsContraction W) (B : Matrix n k ℝ) :
    frobNorm (W * B) ≤ frobNorm B := by
  have hsq : frobNormSq (W * B) ≤ frobNormSq B := by
    rw [frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_trace_transpose_mul]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_le_sum fun j _ => ?_
    let bj : n → ℝ := fun i => B i j
    have h1 : ((W * B)ᵀ * (W * B)) j j = (W *ᵥ bj) ⬝ᵥ (W *ᵥ bj) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, bj]
    have h2 : (Bᵀ * B) j j = bj ⬝ᵥ bj := by
      simp [Matrix.mul_apply, dotProduct, bj]
    rw [h1, h2]
    exact hW bj
  exact Real.sqrt_le_sqrt hsq

/-- For any diagonal matrix $\Lambda$ with $|\lambda_i| \le L$ ($L \ge 0$), $\|B \Lambda\|_F \le L \|B\|_F$. -/
lemma frobNorm_mul_diagonal_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) (lam : n → ℝ) {L : ℝ} (hL0 : 0 ≤ L) (hlam : ∀ i, |lam i| ≤ L) :
    frobNorm (B * Matrix.diagonal lam) ≤ L * frobNorm B := by
  have hsq : frobNormSq (B * Matrix.diagonal lam) ≤ L ^ 2 * frobNormSq B := by
    unfold frobNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.mul_diagonal]
    have hj : (lam j) ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs (lam j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hlam j) 2
    calc (B i j * lam j) ^ 2 = (B i j) ^ 2 * (lam j) ^ 2 := by ring
      _ ≤ (B i j) ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hj (sq_nonneg _)
      _ = L ^ 2 * (B i j) ^ 2 := by ring
  calc frobNorm (B * Matrix.diagonal lam)
      ≤ Real.sqrt (L ^ 2 * frobNormSq B) := Real.sqrt_le_sqrt hsq
    _ = L * frobNorm B := by rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL0]; rfl

/-! ## 2. Proof of Lemma A.1: Polar / Hoffman–Wielandt Nuclear-Norm Certificate -/

/-- **Lemma A.1 (Polar / Hoffman–Wielandt Nuclear-Norm Certificate)**. -/
theorem nuclearNorm_polar_certificate {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR_norm : IsContraction R)
    (V : Matrix n n ℝ) (lam : n → ℝ) {L : ℝ} (hL0 : 0 ≤ L) (hlam : ∀ i, |lam i| ≤ L)
    (h_defect : frobNorm (Vᵀ * V - 1) < 1) :
    |(nuclearNorm R - ∑ i : n, |lam i|)| ≤
      Real.sqrt (Fintype.card n : ℝ) *
        (frobNorm (R * V - V * Matrix.diagonal lam) + (1 + L) * frobNorm (Vᵀ * V - 1)) := by
  let hVV := posSemidef_conjTranspose_mul_self_real V
  let U : Matrix n n ℝ := hVV.1.eigenvectorUnitary
  have hU_star_mul : Uᵀ * U = 1 := unitary_transpose_mul_self hVV.1.eigenvectorUnitary
  have hU_mul_star : U * Uᵀ = 1 := unitary_mul_transpose_self hVV.1.eigenvectorUnitary
  have hdiag_eq : Uᵀ * (Vᵀ * V) * U = Matrix.diagonal hVV.1.eigenvalues := by
    rw [← real_conjTranspose_eq_transpose V, ← real_star_eq_transpose U]
    simpa using hVV.1.star_mul_self_mul_eq_diagonal
  let μ : n → ℝ := hVV.1.eigenvalues
  let σ : n → ℝ := fun i => Real.sqrt (μ i)
  have hdefect_sq_eq : ∑ i : n, (μ i - 1) ^ 2 = frobNormSq (Vᵀ * V - 1) := by
    have hconj : Uᵀ * (Vᵀ * V - 1) * U = Matrix.diagonal (fun i => μ i - 1) := by
      calc Uᵀ * (Vᵀ * V - 1) * U = Uᵀ * (Vᵀ * V) * U - Uᵀ * U := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        _ = Matrix.diagonal μ - 1 := by rw [hdiag_eq, hU_star_mul]
        _ = Matrix.diagonal (fun i => μ i - 1) := by
            ext i j; by_cases h : i = j <;> simp [h]
    have htr_diag : Matrix.trace ((Matrix.diagonal (fun i => μ i - 1))ᵀ *
        Matrix.diagonal (fun i => μ i - 1)) = ∑ i : n, (μ i - 1) ^ 2 := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      refine Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [← htr_diag, ← hconj, frobNormSq_eq_trace_transpose_mul]
    have hprod : (Uᵀ * (Vᵀ * V - 1) * U)ᵀ * (Uᵀ * (Vᵀ * V - 1) * U) =
        Uᵀ * ((Vᵀ * V - 1)ᵀ * (Vᵀ * V - 1) * U) := by
      calc (Uᵀ * (Vᵀ * V - 1) * U)ᵀ * (Uᵀ * (Vᵀ * V - 1) * U)
          = Uᵀ * (Vᵀ * V - 1)ᵀ * (U * Uᵀ) * (Vᵀ * V - 1) * U := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = Uᵀ * ((Vᵀ * V - 1)ᵀ * (Vᵀ * V - 1) * U) := by
              rw [hU_mul_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_comm Uᵀ _, Matrix.mul_assoc, hU_mul_star, Matrix.mul_one]
  have hdefect_sq_lt : frobNormSq (Vᵀ * V - 1) < 1 := by
    have := Real.sq_sqrt (frobNormSq_nonneg (Vᵀ * V - 1))
    change frobNorm (Vᵀ * V - 1) ^ 2 = _ at this
    nlinarith [frobNorm_nonneg (Vᵀ * V - 1)]
  have hσ_pos : ∀ i : n, 0 < σ i := by
    intro i
    have hi_le : (μ i - 1) ^ 2 ≤ ∑ j : n, (μ j - 1) ^ 2 :=
      Finset.single_le_sum (f := fun j => (μ j - 1) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hμ_pos : 0 < μ i := by
      by_contra hle; push_neg at hle; nlinarith
    exact Real.sqrt_pos.mpr hμ_pos
  let Dinv : Matrix n n ℝ := Matrix.diagonal (fun i => (σ i)⁻¹)
  let Q : Matrix n n ℝ := V * U * Dinv * Uᵀ
  have hDinvT : Dinvᵀ = Dinv := Matrix.diagonal_transpose _
  have hQTQ : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = U * (Dinv * (Uᵀ * (Vᵀ * V) * U) * Dinv) * Uᵀ := by
          simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, hDinvT, Matrix.mul_assoc]
      _ = U * (Dinv * Matrix.diagonal μ * Dinv) * Uᵀ := by rw [hdiag_eq]
      _ = U * 1 * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            have h0 : (σ i) ≠ 0 := (hσ_pos i).ne'
            have hsq : (σ i) ^ 2 = μ i := Real.sq_sqrt (hVV.eigenvalues_nonneg i)
            rw [← hsq]; field_simp [h0]; ring
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU_mul_star]
  have hQQT : Q * Qᵀ = 1 := Matrix.mul_eq_one_comm.mp hQTQ
  have hQT_contr : IsContraction Qᵀ := by
    intro x
    refine le_of_eq ?_
    calc (Qᵀ *ᵥ x) ⬝ᵥ (Qᵀ *ᵥ x) = x ⬝ᵥ ((Qᵀᵀ * Qᵀ) *ᵥ x) := mulVec_self_dotProduct Qᵀ x
      _ = x ⬝ᵥ ((Q * Qᵀ) *ᵥ x) := by rw [Matrix.transpose_transpose]
      _ = x ⬝ᵥ x := by rw [hQQT, Matrix.one_mulVec]
  have hQV_frob : frobNorm (Q - V) ≤ frobNorm (Vᵀ * V - 1) := by
    let Ddiff : Matrix n n ℝ := Matrix.diagonal (fun i => (σ i)⁻¹ - 1)
    have hQV_eq : Q - V = V * U * Ddiff * Uᵀ := by
      calc Q - V = Q - V * U * 1 * Uᵀ := by
            congr 1
            symm
            rw [Matrix.mul_one, Matrix.mul_assoc, hU_mul_star, Matrix.mul_one]
        _ = V * U * Ddiff * Uᵀ := by
            change V * U * Dinv * Uᵀ - V * U * 1 * Uᵀ = _
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
            congr 2
            ext i j; by_cases h : i = j <;> simp [Dinv, Ddiff, h]
    have hQV_sq : frobNormSq (Q - V) = ∑ i : n, (1 - σ i) ^ 2 := by
      have hDdiffT : Ddiffᵀ = Ddiff := Matrix.diagonal_transpose _
      rw [frobNormSq_eq_trace_transpose_mul, hQV_eq]
      have hprod : (V * U * Ddiff * Uᵀ)ᵀ * (V * U * Ddiff * Uᵀ) =
          U * (Ddiff * Matrix.diagonal μ * Ddiff) * Uᵀ := by
        calc (V * U * Ddiff * Uᵀ)ᵀ * (V * U * Ddiff * Uᵀ)
            = U * (Ddiff * (Uᵀ * (Vᵀ * V) * U) * Ddiff) * Uᵀ := by
                simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDdiffT, Matrix.mul_assoc]
          _ = U * (Ddiff * Matrix.diagonal μ * Ddiff) * Uᵀ := by rw [hdiag_eq]
      rw [hprod, Matrix.trace_mul_cycle, hU_star_mul, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h0 : σ i ≠ 0 := (hσ_pos i).ne'
      have hsq : (σ i) ^ 2 = μ i := Real.sq_sqrt (hVV.eigenvalues_nonneg i)
      rw [← hsq]; field_simp [h0]; ring
    unfold frobNorm
    apply Real.sqrt_le_sqrt
    rw [hQV_sq, ← hdefect_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : (σ i) ^ 2 = μ i := Real.sq_sqrt (hVV.eigenvalues_nonneg i)
    have hpos1 : 1 ≤ (1 + σ i) ^ 2 := by
      have := hσ_pos i; nlinarith
    calc (1 - σ i) ^ 2 = (1 - σ i) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (1 - σ i) ^ 2 * (1 + σ i) ^ 2 := mul_le_mul_of_nonneg_left hpos1 (sq_nonneg _)
      _ = (μ i - 1) ^ 2 := by rw [← hsq]; ring
  let Lam := Matrix.diagonal lam
  have hexpand : Qᵀ * R * Q - Lam =
      Qᵀ * ((R * V - V * Lam) + (R * (Q - V) + (-(Q - V) * Lam))) := by
    have hQLam : Qᵀ * Q * Lam = Lam := by rw [hQTQ, Matrix.one_mul]
    conv_lhs => rw [← hQLam]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
    abel
  have hfrob_err : frobNorm (Qᵀ * R * Q - Lam) ≤
      frobNorm (R * V - V * Lam) + (1 + L) * frobNorm (Vᵀ * V - 1) := by
    rw [hexpand]
    calc frobNorm (Qᵀ * ((R * V - V * Lam) + (R * (Q - V) + -(Q - V) * Lam)))
        ≤ frobNorm ((R * V - V * Lam) + (R * (Q - V) + -(Q - V) * Lam)) :=
          frobNorm_contraction_mul_le hQT_contr _
      _ ≤ frobNorm (R * V - V * Lam) + frobNorm (R * (Q - V) + -(Q - V) * Lam) :=
          frobNorm_add_le _ _
      _ ≤ frobNorm (R * V - V * Lam) + (frobNorm (R * (Q - V)) + frobNorm (-(Q - V) * Lam)) := by
          linarith [frobNorm_add_le (R * (Q - V)) (-(Q - V) * Lam)]
      _ ≤ frobNorm (R * V - V * Lam) + (frobNorm (Q - V) + L * frobNorm (Q - V)) := by
          have h1 := frobNorm_contraction_mul_le hR_norm (Q - V)
          have h2 : frobNorm (-(Q - V) * Lam) ≤ L * frobNorm (Q - V) := by
            rw [Matrix.neg_mul, frobNorm_neg]
            exact frobNorm_mul_diagonal_le (Q - V) lam hL0 hlam
          linarith
      _ ≤ frobNorm (R * V - V * Lam) + (1 + L) * frobNorm (Vᵀ * V - 1) := by
          nlinarith [hL0, hQV_frob]
  calc |(nuclearNorm R - ∑ i : n, |lam i|)|
      = |nuclearNorm (Qᵀ * R * Q) - nuclearNorm Lam| := by
        rw [nuclearNorm_orthogonal_conj R Q hQTQ hQQT, nuclearNorm_diagonal]
    _ ≤ nuclearNorm (Qᵀ * R * Q - Lam) := abs_nuclearNorm_sub_le _ _
    _ ≤ Real.sqrt (Fintype.card n : ℝ) * frobNorm (Qᵀ * R * Q - Lam) :=
        nuclearNorm_le_sqrt_card_mul_frobNorm _
    _ ≤ Real.sqrt (Fintype.card n : ℝ) *
        (frobNorm (R * V - V * Lam) + (1 + L) * frobNorm (Vᵀ * V - 1)) :=
        mul_le_mul_of_nonneg_left hfrob_err (Real.sqrt_nonneg _)

/-! ## 3. Spectral Radius & Contraction Property of `randicMatrix G` -/

/-- Quadratic form bound for the Randić matrix: $|x^\top R(G) x| \le x^\top x$. -/
lemma abs_quadratic_randicMatrix_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    |x ⬝ᵥ (randicMatrix G *ᵥ x)| ≤ x ⬝ᵥ x := by
  have hsum_deg : ∑ u : V, (∑ v : V, if G.Adj u v then (x u / Real.sqrt (G.degree u : ℝ)) ^ 2 else 0) ≤
      x ⬝ᵥ x := by
    simp only [dotProduct]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hdu : G.degree u = 0
    · have hno : ∀ v, ¬G.Adj u v := fun v huv => by
        have : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, huv⟩
        omega
      simp [hno, mul_self_nonneg]
    · have hpos : (0 : ℝ) < G.degree u := by exact_mod_cast Nat.pos_of_ne_zero hdu
      have hcard : (∑ v : V, if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
        classical
        rw [Finset.sum_boole, ← G.card_neighborFinset_eq_degree]
        congr 2; ext v; simp [G.mem_neighborFinset]
      refine le_of_eq ?_
      calc (∑ v : V, if G.Adj u v then (x u / Real.sqrt (G.degree u : ℝ)) ^ 2 else 0)
          = (∑ v : V, if G.Adj u v then (1 : ℝ) else 0) * ((x u) ^ 2 / (G.degree u : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => ?_
            split_ifs
            · rw [one_mul, div_pow, Real.sq_sqrt hpos.le]
            · simp
        _ = x u * x u := by rw [hcard, mul_div_cancel₀ _ hpos.ne', sq]
  have hsum_deg2 : ∑ u : V, (∑ v : V, if G.Adj u v then (x v / Real.sqrt (G.degree v : ℝ)) ^ 2 else 0) ≤
      x ⬝ᵥ x := by
    rw [Finset.sum_comm]
    have hsym : (∑ v : V, ∑ u : V, if G.Adj u v then (x v / Real.sqrt (G.degree v : ℝ)) ^ 2 else 0) =
        ∑ v : V, ∑ u : V, if G.Adj v u then (x v / Real.sqrt (G.degree v : ℝ)) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases h : G.Adj u v
      · rw [if_pos h, if_pos h.symm]
      · have h' : ¬G.Adj v u := fun hvu => h hvu.symm
        rw [if_neg h, if_neg h']
    rw [hsym]
    exact hsum_deg
  have hcross : ∑ u : V, (∑ v : V, if G.Adj u v then
        2 * (x u / Real.sqrt (G.degree u : ℝ)) * (x v / Real.sqrt (G.degree v : ℝ)) else 0) =
      2 * (x ⬝ᵥ (randicMatrix G *ᵥ x)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, randicMatrix]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · have hdu : 0 ≤ (G.degree u : ℝ) := by positivity
      rw [Real.sqrt_mul hdu]
      ring
    · ring
  rw [abs_le]
  constructor
  · have hnn : 0 ≤ ∑ u : V, ∑ v : V, if G.Adj u v then
        (x u / Real.sqrt (G.degree u : ℝ) + x v / Real.sqrt (G.degree v : ℝ)) ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hexp : (∑ u : V, ∑ v : V, if G.Adj u v then
        (x u / Real.sqrt (G.degree u : ℝ) + x v / Real.sqrt (G.degree v : ℝ)) ^ 2 else 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v then (x u / Real.sqrt (G.degree u : ℝ)) ^ 2 else 0) +
        (∑ u : V, ∑ v : V, if G.Adj u v then
          2 * (x u / Real.sqrt (G.degree u : ℝ)) * (x v / Real.sqrt (G.degree v : ℝ)) else 0) +
        (∑ u : V, ∑ v : V, if G.Adj u v then (x v / Real.sqrt (G.degree v : ℝ)) ^ 2 else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    linarith
  · have hnn : 0 ≤ ∑ u : V, ∑ v : V, if G.Adj u v then
        (x u / Real.sqrt (G.degree u : ℝ) - x v / Real.sqrt (G.degree v : ℝ)) ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hexp : (∑ u : V, ∑ v : V, if G.Adj u v then
        (x u / Real.sqrt (G.degree u : ℝ) - x v / Real.sqrt (G.degree v : ℝ)) ^ 2 else 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v then (x u / Real.sqrt (G.degree u : ℝ)) ^ 2 else 0) -
        (∑ u : V, ∑ v : V, if G.Adj u v then
          2 * (x u / Real.sqrt (G.degree u : ℝ)) * (x v / Real.sqrt (G.degree v : ℝ)) else 0) +
        (∑ u : V, ∑ v : V, if G.Adj u v then (x v / Real.sqrt (G.degree v : ℝ)) ^ 2 else 0) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    linarith

/-- Every eigenvalue $\rho_i$ of $R(G)$ satisfies $|\rho_i| \le 1$. -/
lemma abs_eigenvalue_randicMatrix_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    |(randicMatrix_isHermitian G).eigenvalues i| ≤ 1 := by
  let hR := randicMatrix_isHermitian G
  let ui : V → ℝ := ⇑(hR.eigenvectorBasis i)
  have hui_norm : ui ⬝ᵥ ui = 1 := by
    have hU_star_mul : (hR.eigenvectorUnitary : Matrix V V ℝ)ᵀ * hR.eigenvectorUnitary = 1 :=
      unitary_transpose_mul_self hR.eigenvectorUnitary
    have hii := congr_fun (congr_fun hU_star_mul i) i
    simpa [Matrix.mul_apply, ui, dotProduct] using hii
  have heig : hR.eigenvalues i = ui ⬝ᵥ (randicMatrix G *ᵥ ui) := by
    simpa [ui] using hR.eigenvalues_eq i
  rw [heig, ← hui_norm]
  exact abs_quadratic_randicMatrix_le G ui

/-- For every finite simple graph $G$, $\|R(G)\|_2 \le 1$ (`IsContraction (randicMatrix G)`). -/
theorem randicMatrix_isContraction {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsContraction (randicMatrix G) := by
  classical
  intro x
  let hR := randicMatrix_isHermitian G
  let U : Matrix V V ℝ := hR.eigenvectorUnitary
  have hU_star_mul : Uᵀ * U = 1 := unitary_transpose_mul_self hR.eigenvectorUnitary
  have hU_mul_star : U * Uᵀ = 1 := unitary_mul_transpose_self hR.eigenvectorUnitary
  have hR_spec : randicMatrix G = U * Matrix.diagonal hR.eigenvalues * Uᵀ := by
    have h := hR.spectral_theorem
    rw [real_star_eq_transpose] at h
    simpa using h
  have hR2 : (randicMatrix G)ᵀ * randicMatrix G =
      U * Matrix.diagonal (fun i => (hR.eigenvalues i) ^ 2) * Uᵀ := by
    rw [(randicMatrix_isSymm G).eq]
    calc randicMatrix G * randicMatrix G
        = (U * Matrix.diagonal hR.eigenvalues * Uᵀ) * (U * Matrix.diagonal hR.eigenvalues * Uᵀ) := by
            rw [← hR_spec]
      _ = U * (Matrix.diagonal hR.eigenvalues * (Uᵀ * U) * Matrix.diagonal hR.eigenvalues) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hR.eigenvalues i) ^ 2) * Uᵀ := by
            rw [hU_star_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2
            apply congr_arg Matrix.diagonal; ext i; ring
  let y : V → ℝ := Uᵀ *ᵥ x
  have hy_norm : y ⬝ᵥ y = x ⬝ᵥ x := by
    calc (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) = x ⬝ᵥ ((Uᵀᵀ * Uᵀ) *ᵥ x) := mulVec_self_dotProduct Uᵀ x
      _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [Matrix.transpose_transpose]
      _ = x ⬝ᵥ x := by rw [hU_mul_star, Matrix.one_mulVec]
  have hRx_norm : (randicMatrix G *ᵥ x) ⬝ᵥ (randicMatrix G *ᵥ x) =
      ∑ i : V, (hR.eigenvalues i) ^ 2 * (y i) ^ 2 := by
    calc (randicMatrix G *ᵥ x) ⬝ᵥ (randicMatrix G *ᵥ x)
        = x ⬝ᵥ (((randicMatrix G)ᵀ * randicMatrix G) *ᵥ x) := mulVec_self_dotProduct _ x
      _ = x ⬝ᵥ (Uᵀᵀ *ᵥ (Matrix.diagonal (fun i => (hR.eigenvalues i) ^ 2) *ᵥ (Uᵀ *ᵥ x))) := by
            rw [hR2, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.transpose_transpose]
      _ = y ⬝ᵥ (Matrix.diagonal (fun i => (hR.eigenvalues i) ^ 2) *ᵥ y) := by
            rw [← mulVec_dotProduct_eq]
      _ = ∑ i : V, (hR.eigenvalues i) ^ 2 * (y i) ^ 2 := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun i _ => by ring
  rw [hRx_norm, ← hy_norm]
  simp only [dotProduct]
  refine Finset.sum_le_sum fun i _ => ?_
  have heig_sq : (hR.eigenvalues i) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    have := abs_eigenvalue_randicMatrix_le_one G i
    nlinarith [abs_nonneg (hR.eigenvalues i)]
  nlinarith [sq_nonneg (y i)]

/-- Specialization of Lemma A.1 directly to `randicEnergy G`. -/
theorem randicEnergy_polar_certificate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Matrix V V ℝ) (lam : V → ℝ) {L : ℝ} (hL0 : 0 ≤ L) (hlam : ∀ i, |lam i| ≤ L)
    (h_defect : frobNorm (Wᵀ * W - 1) < 1) :
    |(randicEnergy G - ∑ i : V, |lam i|)| ≤
      Real.sqrt (Fintype.card V : ℝ) *
        (frobNorm (randicMatrix G * W - W * Matrix.diagonal lam) +
          (1 + L) * frobNorm (Wᵀ * W - 1)) := by
  rw [randicEnergy_eq_nuclearNorm]
  exact nuclearNorm_polar_certificate (randicMatrix_isContraction G) W lam hL0 hlam h_defect

end RandicEnergy
