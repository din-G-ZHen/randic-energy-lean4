import RandicEnergy.BlockDecomp
import RandicEnergy.P2Peel

/-!
# Hub Block Formula and Degree-$2$ Path / Cycle-Ear / Tail Excess Bounds (Section 3, Lemmas 3.1 & 3.2)

This module formalizes:
1. The Hansen–Pedersen block functional $\Phi(B) = \operatorname{tr}(((R^2)_{B,B})^{1/2})$ and
   excess $\Delta(B) = \Phi(B) - |B|/\sqrt{2}$, with global partition and sub-partition bounds.
2. **Lemma 3.1 (`lem:hub`)**:
   - Exact closed-form formula for $\Delta(B_w)$ in terms of $(p_w, s_w, d_w, c_w)$;
   - Analytical bounds (i)–(iv) and multi-hub $d_w \ge 4$ / $d_w = 3$ refinements via `AnalyticBounds`.
3. **Lemma 3.2 (`lem:paths`)**:
   - (i) Four-block saving $-Q = -(2\sqrt{2} - 1 - \sqrt{3}) < -0.096376$;
   - (ii) Internal path $P_L^{\mathrm{int}}$ ($L \ge 1$) and cycle-ear $P_M^{\mathrm{cyc}}$ ($M \ge 2$) bounds;
   - (iii) Pendant path $P_L^{\mathrm{pend}}$ ($L = 3, 4, 5$ and $L \ge 6$ via $5$-vertex tail $T_5$) bounds.
-/

namespace RandicEnergy

set_option linter.unusedSectionVars false

open scoped Matrix BigOperators

/-! ## 1. Block Functional $\Phi(B)$, Excess $\Delta(B)$, and Sub-Partition Monotonicity -/

section BlockFunctional

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Hansen–Pedersen block functional $\Phi(B) = \operatorname{tr}(((R(G)^2)_{B,B})^{1/2})$. -/
noncomputable def blockPhi (B : Finset V) : ℝ :=
  Matrix.trace ((randicMatrix_sq_posSemidef G).submatrix (Subtype.val : {v // v ∈ B} → V)).sqrt

/-- Block excess relative to the asymptotic slope $1/\sqrt{2}$: $\Delta(B) = \Phi(B) - |B|/\sqrt{2}$. -/
noncomputable def blockDelta (B : Finset V) : ℝ :=
  blockPhi G B - (B.card : ℝ) / Real.sqrt 2

/-- Equation (3.1): for any partition $V = \bigsqcup_{j \in s} B_j$,
    $\operatorname{RE}(G) - n/\sqrt{2} \le \sum_{j \in s} \Delta(B_j)$. -/
theorem randicEnergy_sub_le_sum_blockDelta {ι : Type*} (s : Finset ι) (B : ι → Finset V)
    (hpart : ∀ v : V, ∃! j, j ∈ s ∧ v ∈ B j) :
    randicEnergy G - (Fintype.card V : ℝ) / Real.sqrt 2 ≤ ∑ j ∈ s, blockDelta G (B j) := by
  have hhp := trace_psdSqrt_le_sum_blocks (randicMatrix_sq_posSemidef G) s B hpart
  rw [← randicEnergy_eq_trace_sqrt_sq G] at hhp
  have hcard : Fintype.card V = ∑ j ∈ s, (B j).card := by
    have huniv : (Finset.univ : Finset V) = s.biUnion B := by
      ext v; simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
      obtain ⟨j, ⟨hjs, hvj⟩, _⟩ := hpart v
      exact ⟨j, hjs, hvj⟩
    have hdisj : (s : Set ι).PairwiseDisjoint B := by
      intro i hi j hj hij
      change Disjoint (B i) (B j)
      rw [Finset.disjoint_left]
      intro v hvi hvj
      obtain ⟨k, _, huniq⟩ := hpart v
      exact hij ((huniq i ⟨hi, hvi⟩).trans (huniq j ⟨hj, hvj⟩).symm)
    rw [← Finset.card_univ, huniv, Finset.card_biUnion hdisj]
  have hcard_r : (Fintype.card V : ℝ) / Real.sqrt 2 = ∑ j ∈ s, ((B j).card : ℝ) / Real.sqrt 2 := by
    rw [hcard, Nat.cast_sum, Finset.sum_div]
  have hsum_delta : ∑ j ∈ s, blockDelta G (B j) =
      (∑ j ∈ s, blockPhi G (B j)) - ∑ j ∈ s, ((B j).card : ℝ) / Real.sqrt 2 := by
    simp only [blockDelta, Finset.sum_sub_distrib]
  change randicEnergy G ≤ ∑ j ∈ s, blockPhi G (B j) at hhp
  rw [hsum_delta, ← hcard_r]
  linarith

/-- Sub-partition monotonicity of $\Phi$: if $C = \bigsqcup_{j \in s} B_j$, then
    $\Phi(C) \le \sum_{j \in s} \Phi(B_j)$. -/
theorem blockPhi_le_sum_subpartition {ι : Type*} (C : Finset V) (s : Finset ι) (B : ι → Finset V)
    (hsub : ∀ j ∈ s, B j ⊆ C)
    (hpart : ∀ v ∈ C, ∃! j, j ∈ s ∧ v ∈ B j) :
    blockPhi G C ≤ ∑ j ∈ s, blockPhi G (B j) := by
  let M : Matrix {v // v ∈ C} {v // v ∈ C} ℝ :=
    ((randicMatrix G) ^ 2).submatrix Subtype.val Subtype.val
  have hM : M.PosSemidef := (randicMatrix_sq_posSemidef G).submatrix Subtype.val
  let B' : ι → Finset {v // v ∈ C} := fun j => Finset.univ.filter fun x => x.val ∈ B j
  have hpart' : ∀ x : {v // v ∈ C}, ∃! j, j ∈ s ∧ x ∈ B' j := by
    intro x
    obtain ⟨j, ⟨hjs, hxj⟩, huniq⟩ := hpart x.val x.2
    refine ⟨j, ⟨hjs, by simp [B', hxj]⟩, fun k ⟨hks, hxk⟩ => ?_⟩
    simp only [B', Finset.mem_filter, Finset.mem_univ, true_and] at hxk
    exact huniq k ⟨hks, hxk⟩
  have hhp := trace_psdSqrt_le_sum_blocks hM s B' hpart'
  refine hhp.trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
  -- Match `{x : {v // v ∈ C} // x ∈ B' j}` with `{v // v ∈ B j}` via an orthogonal permutation matrix
  let e : {x : {v // v ∈ C} // x ∈ B' j} ≃ {v // v ∈ B j} :=
    { toFun := fun y => ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
      invFun := fun z => ⟨⟨z.1, hsub j hj z.2⟩, by simp [B', z.2]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let P : Matrix {x : {v // v ∈ C} // x ∈ B' j} {v // v ∈ B j} ℝ :=
    fun a b => if e a = b then 1 else 0
  have hPTP : Pᵀ * P = 1 := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P]
    by_cases hb : b₁ = b₂
    · subst hb; simp only [Matrix.one_apply_eq]
      rw [Finset.sum_eq_single (e.symm b₁)]
      · simp [e.apply_symm_apply]
      · intro a _ ha; rw [if_neg (fun h => ha (by rw [← h, e.symm_apply_apply])), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Matrix.one_apply_ne hb]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h1 : e a = b₁
      · rw [if_pos h1, if_neg (by rw [h1]; exact hb), mul_zero]
      · rw [if_neg h1, zero_mul]
  have hconj : M.submatrix (Subtype.val : {x : {v // v ∈ C} // x ∈ B' j} → _) Subtype.val =
      P * (((randicMatrix G) ^ 2).submatrix (Subtype.val : {v // v ∈ B j} → V) Subtype.val) * Pᵀ := by
    ext a₁ a₂
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, P, M]
    rw [Finset.sum_eq_single (e a₂)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (e a₁)]
      · simp [e]
      · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  exact trace_psdSqrt_of_isometry_conj (hM.submatrix Subtype.val)
    ((randicMatrix_sq_posSemidef G).submatrix Subtype.val) P hPTP hconj

/-- Sub-partition monotonicity of $\Delta$: if $C = \bigsqcup_{j \in s} B_j$, then
    $\Delta(C) \le \sum_{j \in s} \Delta(B_j)$. -/
theorem blockDelta_le_sum_subpartition {ι : Type*} (C : Finset V) (s : Finset ι) (B : ι → Finset V)
    (hsub : ∀ j ∈ s, B j ⊆ C)
    (hpart : ∀ v ∈ C, ∃! j, j ∈ s ∧ v ∈ B j) :
    blockDelta G C ≤ ∑ j ∈ s, blockDelta G (B j) := by
  have hphi := blockPhi_le_sum_subpartition G C s B hsub hpart
  have hC_eq : C = s.biUnion B := by
    ext v; simp only [Finset.mem_biUnion]
    constructor
    · intro hv; obtain ⟨j, ⟨hjs, hvj⟩, _⟩ := hpart v hv; exact ⟨j, hjs, hvj⟩
    · rintro ⟨j, hjs, hvj⟩; exact hsub j hjs hvj
  have hdisj : (s : Set ι).PairwiseDisjoint B := by
    intro i hi j hj hij
    change Disjoint (B i) (B j)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    obtain ⟨k, _, huniq⟩ := hpart v (hsub i hi hvi)
    exact hij ((huniq i ⟨hi, hvi⟩).trans (huniq j ⟨hj, hvj⟩).symm)
  have hcard : C.card = ∑ j ∈ s, (B j).card := by
    rw [hC_eq, Finset.card_biUnion hdisj]
  have hcard_r : (C.card : ℝ) / Real.sqrt 2 = ∑ j ∈ s, ((B j).card : ℝ) / Real.sqrt 2 := by
    rw [hcard, Nat.cast_sum, Finset.sum_div]
  simp only [blockDelta, Finset.sum_sub_distrib]
  linarith

/-- Binary sub-partition of a disjoint union `A ∪ B`. -/
lemma blockDelta_union_le {A B : Finset V} (hdisj : Disjoint A B) :
    blockDelta G (A ∪ B) ≤ blockDelta G A + blockDelta G B := by
  let s : Finset (Fin 2) := Finset.univ
  let f : Fin 2 → Finset V := fun i => if i = 0 then A else B
  have h := blockDelta_le_sum_subpartition G (A ∪ B) s f
    (fun i _ => by fin_cases i <;> simp [f, Finset.subset_union_left, Finset.subset_union_right])
    (fun v hv => by
      rw [Finset.mem_union] at hv
      rcases hv with hA | hB
      · refine ⟨0, ⟨Finset.mem_univ _, by simpa [f] using hA⟩, fun j ⟨_, hj⟩ => ?_⟩
        fin_cases j
        · rfl
        · exfalso; simp [f] at hj; exact Finset.disjoint_left.mp hdisj hA hj
      · refine ⟨1, ⟨Finset.mem_univ _, by simpa [f] using hB⟩, fun j ⟨_, hj⟩ => ?_⟩
        fin_cases j
        · exfalso; simp [f] at hj; exact Finset.disjoint_left.mp hdisj hj hB
        · rfl)
  simpa [s, f, Fin.sum_univ_two] using h

/-- Indexing a block `B` by an injective map `f : Fin k → V` with image `B` computes `blockPhi G B`
    as `tr(M^{1/2})` where `M a b = (R^2) (f a) (f b)`. -/
lemma blockPhi_eq_of_fin_index {k : ℕ} {B : Finset V} (f : Fin k → V)
    (hinj : Function.Injective f) (himg : Finset.univ.image f = B)
    {M : Matrix (Fin k) (Fin k) ℝ}
    (hM_eq : ∀ a b : Fin k, M a b = ((randicMatrix G) ^ 2) (f a) (f b)) :
    ∃ hM : M.PosSemidef, blockPhi G B = Matrix.trace hM.sqrt := by
  have hM_sub : M = ((randicMatrix G) ^ 2).submatrix f f := by
    ext a b; exact hM_eq a b
  have hM : M.PosSemidef := hM_sub ▸ (randicMatrix_sq_posSemidef G).submatrix f
  refine ⟨hM, ?_⟩
  let e : Fin k ≃ {v // v ∈ B} := Equiv.ofBijective
    (fun i => ⟨f i, himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
    ⟨fun a b h => hinj (congr_arg Subtype.val h), fun ⟨v, hv⟩ => by
      rw [← himg, Finset.mem_image] at hv
      obtain ⟨i, _, rfl⟩ := hv
      exact ⟨i, rfl⟩⟩
  let P : Matrix {v // v ∈ B} (Fin k) ℝ := fun x i => if x = e i then 1 else 0
  have hPTP : Pᵀ * P = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P]
    by_cases hab : a = b
    · subst hab; simp only [Matrix.one_apply_eq]
      rw [Finset.sum_eq_single (e a)]
      · simp
      · intro x _ hx; rw [if_neg hx, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Matrix.one_apply_ne hab]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : x = e a
      · rw [if_pos h1, if_neg (by rw [h1]; exact e.injective.ne hab), mul_zero]
      · rw [if_neg h1, zero_mul]
  have hconj : ((randicMatrix G) ^ 2).submatrix (Subtype.val : {v // v ∈ B} → V) Subtype.val =
      P * M * Pᵀ := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, P]
    rw [Finset.sum_eq_single (e.symm y)]
    · simp only [e.apply_symm_apply, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (e.symm x)]
      · simp only [e.apply_symm_apply, ↓reduceIte, one_mul, hM_eq]
        have hx : f (e.symm x) = x.val := congr_arg Subtype.val (e.apply_symm_apply x)
        have hy : f (e.symm y) = y.val := congr_arg Subtype.val (e.apply_symm_apply y)
        rw [hx, hy]
      · intro i _ hi
        have hne : x ≠ e i := fun h => hi (by rw [h, e.symm_apply_apply])
        rw [if_neg hne, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro j _ hj
      have hne : y ≠ e j := fun h => hj (by rw [h, e.symm_apply_apply])
      rw [if_neg hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  exact trace_psdSqrt_of_isometry_conj ((randicMatrix_sq_posSemidef G).submatrix Subtype.val)
    hM P hPTP hconj

/-- Entry formula for $(R(G)^2)_{u,v}$ over common neighbors. -/
lemma randicMatrix_sq_apply_eq (u v : V) :
    ((randicMatrix G) ^ 2) u v =
      ∑ x ∈ G.neighborFinset u ∩ G.neighborFinset v,
        1 / ((G.degree x : ℝ) * Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ))) := by
  rw [sq, Matrix.mul_apply]
  have hterm : ∀ x : V,
      randicMatrix G u x * randicMatrix G x v =
        if x ∈ G.neighborFinset u ∩ G.neighborFinset v then
          1 / ((G.degree x : ℝ) * Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)))
        else 0 := by
    intro x
    simp only [Finset.mem_inter, mem_nb, randicMatrix]
    by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj x v
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2.symm⟩]
      have hdu : (0 : ℝ) ≤ G.degree u := by positivity
      have hdv : (0 : ℝ) ≤ G.degree v := by positivity
      have hdx : (0 : ℝ) ≤ G.degree x := by positivity
      rw [div_mul_div_comm, one_mul, Real.sqrt_mul hdu, Real.sqrt_mul hdx, Real.sqrt_mul hdu]
      congr 1
      have hsqx : Real.sqrt (G.degree x : ℝ) * Real.sqrt (G.degree x : ℝ) = (G.degree x : ℝ) :=
        Real.mul_self_sqrt hdx
      calc Real.sqrt (G.degree u : ℝ) * Real.sqrt (G.degree x : ℝ) *
            (Real.sqrt (G.degree x : ℝ) * Real.sqrt (G.degree v : ℝ))
          = (Real.sqrt (G.degree x : ℝ) * Real.sqrt (G.degree x : ℝ)) *
            (Real.sqrt (G.degree u : ℝ) * Real.sqrt (G.degree v : ℝ)) := by ring
        _ = (G.degree x : ℝ) * (Real.sqrt (G.degree u : ℝ) * Real.sqrt (G.degree v : ℝ)) := by rw [hsqx]
    · have hnot : ¬(G.Adj u x ∧ G.Adj v x) := fun h => h2 h.2.symm
      rw [if_pos h1, if_neg h2, if_neg hnot, mul_zero]
    · have hnot : ¬(G.Adj u x ∧ G.Adj v x) := fun h => h1 h.1
      rw [if_neg h1, if_neg hnot, zero_mul]
    · have hnot : ¬(G.Adj u x ∧ G.Adj v x) := fun h => h1 h.1
      rw [if_neg h1, if_neg hnot, zero_mul]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Diagonal entry of $R(G)^2$: $(R^2)_{u,u} = \frac{1}{d_u} \sum_{x \in N(u)} \frac{1}{d_x}$. -/
lemma randicMatrix_sq_diag (u : V) :
    ((randicMatrix G) ^ 2) u u =
      (1 / (G.degree u : ℝ)) * ∑ x ∈ G.neighborFinset u, (1 / (G.degree x : ℝ)) := by
  rw [randicMatrix_sq_apply_eq, Finset.inter_self, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hdu : (0 : ℝ) ≤ G.degree u := by positivity
  rw [Real.sqrt_mul_self hdu, div_mul_div_comm, one_mul, mul_comm (G.degree u : ℝ)]

/-- Off-diagonal entry of $R(G)^2$ when $N(u) \cap N(v) = \{x\}$. -/
lemma randicMatrix_sq_of_unique_common {u v x : V}
    (hinter : G.neighborFinset u ∩ G.neighborFinset v = {x}) :
    ((randicMatrix G) ^ 2) u v =
      1 / ((G.degree x : ℝ) * Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ))) := by
  rw [randicMatrix_sq_apply_eq, hinter, Finset.sum_singleton]

/-- Off-diagonal entry of $R(G)^2$ when $N(u)$ and $N(v)$ are disjoint. -/
lemma randicMatrix_sq_of_disjoint_nb {u v : V}
    (hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v)) :
    ((randicMatrix G) ^ 2) u v = 0 := by
  rw [randicMatrix_sq_apply_eq, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.sum_empty]

/-- Helper: a $1 \times 1$ nonnegative matrix is PSD with trace-sqrt equal to $\sqrt{a}$. -/
lemma trace_psdSqrt_fin1 {a : ℝ} (ha : 0 ≤ a) :
    ∃ hM : (Matrix.of ![![a]] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef,
      Matrix.trace hM.sqrt = Real.sqrt a := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![a]]
  have hM : M.PosSemidef := by
    refine ⟨isHermitian_real_iff.mpr (by ext i j; fin_cases i; fin_cases j; rfl), fun x => ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, RCLike.star_def,
      conj_trivial, M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    nlinarith [sq_nonneg (x 0)]
  refine ⟨hM, ?_⟩
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![Real.sqrt a]]
  have hS : S.PosSemidef := by
    refine ⟨isHermitian_real_iff.mpr (by ext i j; fin_cases i; fin_cases j; rfl), fun x => ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, RCLike.star_def,
      conj_trivial, S, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    nlinarith [sq_nonneg (x 0), Real.sqrt_nonneg a]
  have hsq : S ^ 2 = M := by
    ext i j; fin_cases i; fin_cases j
    simp [sq, Matrix.mul_apply, S, M, Real.mul_self_sqrt ha]
  rw [← hS.eq_sqrt_of_sq_eq hM hsq]
  simp [S, Matrix.trace]

/-- Helper: a symmetric $2 \times 2$ matrix with $a \ge 0$, $d \ge 0$, $ad - b^2 \ge 0$ is PSD. -/
lemma posSemidef_fin2_of_entries {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hdet : 0 ≤ a * d - b ^ 2) :
    (Matrix.of ![![a, b], ![b, d]] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine ⟨isHermitian_real_iff.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl), fun x => ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
    conj_trivial, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  have hexp : x 0 * (a * x 0 + b * x 1) + x 1 * (b * x 0 + d * x 1) =
      a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + d * (x 1) ^ 2 := by ring
  rw [hexp]
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b = 0 := by nlinarith
    subst hb0
    nlinarith [sq_nonneg (x 1)]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hmul : 0 ≤ a * (a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + d * (x 1) ^ 2) := by
      have hid : a * (a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + d * (x 1) ^ 2) =
          (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * (x 1) ^ 2 := by ring
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
    nlinarith

/-- Helper: block-diagonal direct sum of two PSD matrices is PSD. -/
lemma posSemidef_fromBlocks {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  refine ⟨isHermitian_real_iff.mpr ?_, fun x => ?_⟩
  · ext ij kl
    cases ij <;> cases kl <;>
      simp [(isHermitian_real_iff.mp hA.1).apply, (isHermitian_real_iff.mp hB.1).apply]
  · let x₁ : m → ℝ := fun i => x (Sum.inl i)
    let x₂ : n → ℝ := fun j => x (Sum.inr j)
    have hsp : star x ⬝ᵥ Matrix.fromBlocks A 0 0 B *ᵥ x =
        star x₁ ⬝ᵥ A *ᵥ x₁ + star x₂ ⬝ᵥ B *ᵥ x₂ := by
      simp [dotProduct, Matrix.mulVec, x₁, x₂, Fintype.sum_sum_type]
    rw [hsp]
    exact add_nonneg (hA.2 x₁) (hB.2 x₂)

/-- Helper: nonnegative scalar multiple of a real PSD matrix is PSD. -/
lemma posSemidef_smul {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  refine ⟨isHermitian_real_iff.mpr (by
    rw [Matrix.IsSymm, Matrix.transpose_smul, (isHermitian_real_iff.mp hM.1).eq]), fun x => ?_⟩
  rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (hM.2 x)

/-- Helper: `s ∩ {a} = {a}` when `a ∈ s`. -/
lemma inter_singleton_eq_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (h : a ∈ s) :
    s ∩ {a} = {a} := by
  ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
  exact ⟨fun hx => hx.2, fun hx => ⟨hx ▸ h, hx⟩⟩

/-- Singleton block functional: $\Phi(\{v\}) = \sqrt{(R^2)_{v,v}}$. -/
lemma blockPhi_singleton (v : V) :
    blockPhi G {v} = Real.sqrt (((randicMatrix G) ^ 2) v v) := by
  have hdiag_nn : 0 ≤ ((randicMatrix G) ^ 2) v v := by
    rw [randicMatrix_sq_diag]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  obtain ⟨hM, htr⟩ := blockPhi_eq_of_fin_index G (B := {v}) (fun _ : Fin 1 => v)
    (fun a b _ => Subsingleton.elim a b) (by ext x; simp [eq_comm])
    (M := Matrix.of ![![((randicMatrix G) ^ 2) v v]])
    (fun a b => by fin_cases a; fin_cases b; rfl)
  obtain ⟨hM1, htr1⟩ := trace_psdSqrt_fin1 hdiag_nn
  rw [htr, psdSqrt_congr hM hM1 rfl, htr1]

/-- Pair block functional for distinct `u ≠ v`. -/
lemma blockPhi_pair {u v : V} (hne : u ≠ v) :
    blockPhi G {u, v} =
      Real.sqrt ((((randicMatrix G) ^ 2) u u + ((randicMatrix G) ^ 2) v v) +
        2 * Real.sqrt (((randicMatrix G) ^ 2) u u * ((randicMatrix G) ^ 2) v v -
          (((randicMatrix G) ^ 2) u v) ^ 2)) := by
  let f : Fin 2 → V := ![u, v]
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    · exact absurd hab hne
    · exact absurd hab.symm hne
  have himg : Finset.univ.image f = {u, v} := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  let a := ((randicMatrix G) ^ 2) u u
  let d := ((randicMatrix G) ^ 2) v v
  let b := ((randicMatrix G) ^ 2) u v
  have hsym : ((randicMatrix G) ^ 2) v u = b := by
    have hR2s : ((randicMatrix G) ^ 2).IsSymm := isHermitian_real_iff.mp (randicMatrix_sq_posSemidef G).1
    exact hR2s.apply u v
  obtain ⟨hM, htr⟩ := blockPhi_eq_of_fin_index G (B := {u, v}) f hinj himg
    (M := Matrix.of ![![a, b], ![b, d]])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [f, a, b, d, hsym])
  rw [htr, trace_psdSqrt_fin2 hM]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  rw [← sq b]

end BlockFunctional

/-! ## 2. Lemma 3.1: Exact Hub Block Formula and Analytical Bounds -/

section Lemma31

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Core parameter $c_w$ is nonnegative. -/
lemma hubCoreParam_nonneg (w : V) : 0 ≤ hubCoreParam G w := by
  unfold hubCoreParam
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

/-- Sharp degree-weighted upper bound on $c_w$:
    $c_w \le \frac{r_w / 2 + (k_w - r_w) / 3}{d_w}$. -/
lemma hubCoreParam_le_weighted (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (w : V) :
    hubCoreParam G w ≤
      ((coreDeg2Neighbors G w).card / (2 : ℝ) + (coreHubNeighbors G w).card / (3 : ℝ)) /
        (G.degree w : ℝ) := by
  unfold hubCoreParam
  have hdisj : Disjoint (coreDeg2Neighbors G w) (coreHubNeighbors G w) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [coreDeg2Neighbors, coreHubNeighbors, Finset.mem_filter] at h1 h2
    omega
  have hunion : coreNeighbors G w = coreDeg2Neighbors G w ∪ coreHubNeighbors G w := by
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
  rw [hunion, Finset.sum_union hdisj]
  have hs1 : ∑ u ∈ coreDeg2Neighbors G w, (1 / (G.degree u : ℝ)) =
      (coreDeg2Neighbors G w).card / (2 : ℝ) := by
    have hterm : ∀ u ∈ coreDeg2Neighbors G w, (1 / (G.degree u : ℝ)) = 1 / 2 := by
      intro u hu
      have hd := (Finset.mem_filter.mp hu).2
      rw [hd]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
  have hs2 : ∑ u ∈ coreHubNeighbors G w, (1 / (G.degree u : ℝ)) ≤
      (coreHubNeighbors G w).card / (3 : ℝ) := by
    calc ∑ u ∈ coreHubNeighbors G w, (1 / (G.degree u : ℝ))
        ≤ ∑ _u ∈ coreHubNeighbors G w, (1 / (3 : ℝ)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hd3 : (3 : ℝ) ≤ (G.degree u : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hu).2
          exact one_div_le_one_div_of_le (by norm_num) hd3
      _ = (coreHubNeighbors G w).card / (3 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hs1]
  have hmul : (1 / (G.degree w : ℝ)) * ((coreDeg2Neighbors G w).card / (2 : ℝ) +
        ∑ u ∈ coreHubNeighbors G w, 1 / (G.degree u : ℝ)) ≤
      (1 / (G.degree w : ℝ)) * ((coreDeg2Neighbors G w).card / (2 : ℝ) + (coreHubNeighbors G w).card / (3 : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [show (1 / (G.degree w : ℝ)) * ((coreDeg2Neighbors G w).card / (2 : ℝ) + (coreHubNeighbors G w).card / (3 : ℝ)) =
    ((coreDeg2Neighbors G w).card / (2 : ℝ) + (coreHubNeighbors G w).card / (3 : ℝ)) / (G.degree w : ℝ) by ring]

/-- Explicit $(1 + 2p + s) \times (1 + 2p + s)$ model matrix for $(R^2)_{B_w, B_w}$. -/
private noncomputable def hubTargetMatrix (d_nat p s : ℕ) (c : ℝ) :
    Matrix (Fin (1 + 2 * p + s)) (Fin (1 + 2 * p + s)) ℝ :=
  let d : ℝ := (d_nat : ℝ)
  let α : ℝ := (p : ℝ) / d
  let β : ℝ := (s : ℝ) / d
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then α / 2 + β + c
    else if (i.val = 0 ∧ 1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) ∨
            (j.val = 0 ∧ 1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1) then
      1 / (2 * Real.sqrt d)
    else if 1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧
            1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 then
      (if i = j then (1 / 2 : ℝ) else 0) + 1 / (2 * d)
    else if 1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1 ∧
            1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1 then
      if i = j then (1 / 2 : ℝ) else 0
    else if (1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ j.val) ∨
            (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ i.val) then
      1 / (Real.sqrt 2 * d)
    else if 1 + 2 * p ≤ i.val ∧ 1 + 2 * p ≤ j.val then
      1 / d
    else 0

set_option maxHeartbeats 600000 in
/-- Pure matrix trace-sqrt evaluation of `hubTargetMatrix` (Equation (3.2)). -/
private theorem trace_psdSqrt_hubTargetMatrix {d_nat p s : ℕ} (hd : 1 ≤ d_nat)
    {c : ℝ} (hc_nn : 0 ≤ c) (hM : (hubTargetMatrix d_nat p s c).PosSemidef) :
    let d : ℝ := (d_nat : ℝ)
    let α : ℝ := (p : ℝ) / d
    let β : ℝ := (s : ℝ) / d
    Matrix.trace hM.sqrt - ((1 + 2 * p + s : ℕ) : ℝ) / Real.sqrt 2 =
      if 1 ≤ p then
        Real.sqrt ((1 + α) / 2 + β + c + Real.sqrt (2 * (β + c))) +
          Real.sqrt ((1 + α) / 2 + β + Real.sqrt (2 * β)) -
          (3 + (s : ℝ)) / Real.sqrt 2
      else
        Real.sqrt (β + c) + Real.sqrt β - (1 + (s : ℝ)) / Real.sqrt 2 := by
  set n := 1 + 2 * p + s
  set d : ℝ := (d_nat : ℝ)
  set α : ℝ := (p : ℝ) / d
  set β : ℝ := (s : ℝ) / d
  have hd_pos : 0 < d := by dsimp [d]; exact_mod_cast hd
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hβ_nn : 0 ≤ β := by dsimp [β]; positivity
  have hsum_dleaf : 1 ≤ s →
      ∑ v : Fin n, (if 1 + 2 * p ≤ v.val then 1 / Real.sqrt (s : ℝ) else (0 : ℝ)) ^ 2 = 1 := by
    intro hs1
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
    have hsq : (1 / Real.sqrt (s : ℝ)) ^ 2 = 1 / (s : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt hs_pos.le]
    have hfilt : (∑ v : Fin n, (if 1 + 2 * p ≤ v.val then 1 / Real.sqrt (s : ℝ) else (0 : ℝ)) ^ 2) =
        ∑ _v ∈ Finset.univ.filter (fun v : Fin n => 1 + 2 * p ≤ v.val), (1 / (s : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp [hsq]
    have hcard : (Finset.univ.filter (fun v : Fin n => 1 + 2 * p ≤ v.val)).card = s := by
      trans (Finset.range s).card
      · refine Finset.card_bij (fun (v : Fin n) _ => v.val - (1 + 2 * p)) ?_ ?_ ?_
        · intro v hv; have hv_lt := v.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rw [Finset.mem_range]; dsimp only; omega
        · intro a ha b hb hab
          have ha_lt := a.isLt; have hb_lt := b.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          dsimp only at hab
          exact Fin.ext (by omega)
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨⟨1 + 2 * p + k, by omega⟩, by simp, by dsimp only; omega⟩
      · exact Finset.card_range s
    rw [hfilt, Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div, div_self hs_pos.ne']
  dsimp only
  by_cases hp1 : 1 ≤ p
  · rw [if_pos hp1]
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
    have hfit : 1 + 2 * p ≤ n := by omega
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![α / 2 + β + c, Real.sqrt α / 2], ![Real.sqrt α / 2, 1 / 2]]
    have hA₁_det : (α / 2 + β + c) * (1 / 2) - (Real.sqrt α / 2) ^ 2 = (β + c) / 2 := by
      rw [div_pow, Real.sq_sqrt hα_nn]; ring
    have hA₁_psd : A₁.PosSemidef :=
      posSemidef_fin2_of_entries (by linarith) (by norm_num) (by rw [hA₁_det]; linarith)
    have hA₁_tr : Matrix.trace hA₁_psd.sqrt =
        Real.sqrt ((1 + α) / 2 + β + c + Real.sqrt (2 * (β + c))) := by
      rw [trace_psdSqrt_fin2 hA₁_psd]
      simp only [A₁, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
      have hd_eq : (α / 2 + β + c) * (1 / 2) - Real.sqrt α / 2 * (Real.sqrt α / 2) = (β + c) / 2 := by
        rw [← sq]; exact hA₁_det
      rw [hd_eq]
      have h2sq : 2 * Real.sqrt ((β + c) / 2) = Real.sqrt (2 * (β + c)) := by
        have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        rw [h4, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
      rw [h2sq]; congr 1; ring
    have hp2_cancel : (1 / Real.sqrt 2) * (2 * ((p : ℝ) - 1)) -
        (((1 + 2 * p + s : ℕ) : ℝ) / Real.sqrt 2) = -((3 + (s : ℝ)) / Real.sqrt 2) := by
      push_cast; ring
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hsqp : (1 / Real.sqrt p) * (1 / Real.sqrt p) = 1 / (p : ℝ) := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hp_pos.le]
    have hrad1 : (Real.sqrt α / 2) * (1 / Real.sqrt p) = 1 / (2 * Real.sqrt d) := by
      dsimp only [α]
      rw [Real.sqrt_div hp_pos.le]
      have hsp_ne : Real.sqrt (p : ℝ) ≠ 0 := by positivity
      have hsd_ne : Real.sqrt d ≠ 0 := by positivity
      field_simp [hsp_ne, hsd_ne]; ring
    by_cases hs1 : 1 ≤ s
    · have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
      let A₂ : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of ![![(1 + α) / 2, Real.sqrt (α * β / 2)], ![Real.sqrt (α * β / 2), β]]
      have hA₂_det : (1 + α) / 2 * β - (Real.sqrt (α * β / 2)) ^ 2 = β / 2 := by
        rw [Real.sq_sqrt (by positivity)]; ring
      have hA₂_psd : A₂.PosSemidef :=
        posSemidef_fin2_of_entries (by linarith) hβ_nn (by rw [hA₂_det]; linarith)
      have hA₂_tr : Matrix.trace hA₂_psd.sqrt =
          Real.sqrt ((1 + α) / 2 + β + Real.sqrt (2 * β)) := by
        rw [trace_psdSqrt_fin2 hA₂_psd]
        simp only [A₂, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons]
        have hd_eq : (1 + α) / 2 * β - Real.sqrt (α * β / 2) * Real.sqrt (α * β / 2) = β / 2 := by
          rw [← sq]; exact hA₂_det
        rw [hd_eq]
        have h2sq : 2 * Real.sqrt (β / 2) = Real.sqrt (2 * β) := by
          have h4 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          rw [h4, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
        rw [h2sq]
      let B := Matrix.fromBlocks A₁ 0 0 A₂
      have hB_psd : B.PosSemidef := posSemidef_fromBlocks hA₁_psd hA₂_psd
      let Q : Matrix (Fin n) (Fin 2 ⊕ Fin 2) ℝ := fun v col =>
        match col with
        | Sum.inl 0 => if v.val = 0 then 1 else 0
        | Sum.inl 1 => if 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 1 then 1 / Real.sqrt p else 0
        | Sum.inr 0 => if 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 0 then 1 / Real.sqrt p else 0
        | Sum.inr 1 => if 1 + 2 * p ≤ v.val then 1 / Real.sqrt s else 0
      have hQTQ : Qᵀ * Q = 1 := by
        apply orthonormal_of_disjoint_support
        · intro v c₁ c₂ hne
          rcases c₁ with i₁ | i₁ <;> rcases c₂ with i₂ | i₂ <;>
            fin_cases i₁ <;> fin_cases i₂ <;>
            first | exact absurd rfl hne | (simp only [Q]; split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega)
        · intro col
          rcases col with i | i <;> fin_cases i
          · exact sum_sq_indicator_singleton (by omega)
          · exact sum_sq_indicator_parity hp1 hfit (by norm_num)
          · exact sum_sq_indicator_parity hp1 hfit (by norm_num)
          · exact hsum_dleaf hs1
      have hPQ : p2AntiProj n 1 p * Q = 0 := by
        apply p2AntiProj_mul_eq_zero hfit Q
        intro col
        rcases col with i | i <;> fin_cases i
        · refine ⟨0, 0, fun v hv => by dsimp only [Q]; rw [if_neg (by omega)]; split_ifs <;> rfl⟩
        · refine ⟨0, 1 / Real.sqrt p, fun v hv => ?_⟩
          dsimp only [Q]; by_cases hpar : (v.val - 1) % 2 = 0
          · rw [if_pos hpar, if_neg (by omega)]
          · rw [if_neg hpar, if_pos ⟨hv.1, hv.2, by omega⟩]
        · refine ⟨1 / Real.sqrt p, 0, fun v hv => ?_⟩
          dsimp only [Q]; by_cases hpar : (v.val - 1) % 2 = 0
          · rw [if_pos hpar, if_pos ⟨hv.1, hv.2, hpar⟩]
          · rw [if_neg hpar, if_neg (by omega)]
        · refine ⟨0, 0, fun v hv => by dsimp only [Q]; rw [if_neg (by omega)]; split_ifs <;> rfl⟩
      have hsqs : (1 / Real.sqrt s) * (1 / Real.sqrt s) = 1 / (s : ℝ) := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hs_pos.le]
      have hrad2 : (1 / Real.sqrt p) * Real.sqrt (α * β / 2) * (1 / Real.sqrt s) =
          1 / (Real.sqrt 2 * d) := by
        have hab : α * β / 2 = ((p : ℝ) * (s : ℝ)) / (2 * d ^ 2) := by dsimp only [α, β]; ring
        rw [hab, Real.sqrt_div (by positivity), Real.sqrt_mul hp_pos.le,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hd_pos.le]
        have hsp_ne : Real.sqrt (p : ℝ) ≠ 0 := by positivity
        have hss_ne : Real.sqrt (s : ℝ) ≠ 0 := by positivity
        field_simp [hsp_ne, hss_ne]; ring
      have hdecomp : hubTargetMatrix d_nat p s c =
          ((1 / Real.sqrt 2) ^ 2) • p2AntiProj n 1 p + Q * B * Qᵀ := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hsq2,
          Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          B, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, A₁, A₂, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          mul_zero, zero_mul, add_zero, zero_add]
        unfold p2AntiProj hubTargetMatrix
        rw [if_neg (by omega : p ≠ 0)]
        dsimp only [Q]
        change _ = _
        by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
        · simp [hi0, hj0, α, β, d]
        · by_cases hj1 : j.val < 1 + 2 * p
          · by_cases hjp : (j.val - 1) % 2 = 0
            · simp [hi0, hj0, hj1, hjp, show ¬(1 ≤ i.val) by omega,
                show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega,
                show (j.val - 1) % 2 ≠ 1 by omega]
            · simp [hi0, hj0, hj1, hjp, show (j.val - 1) % 2 = 1 by omega,
                show 1 ≤ j.val by omega, show ¬(1 ≤ i.val) by omega,
                show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega]
              simpa [d, one_div, mul_inv_rev] using hrad1.symm
          · simp [hi0, hj0, hj1, show ¬(1 ≤ i.val) by omega,
              show ¬(1 + 2 * p ≤ i.val) by omega, show 1 + 2 * p ≤ j.val by omega]
        · by_cases hi1 : i.val < 1 + 2 * p
          · by_cases hip : (i.val - 1) % 2 = 0
            · simp [hi0, hj0, hi1, hip, show ¬(1 ≤ j.val) by omega,
                show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega,
                show (i.val - 1) % 2 ≠ 1 by omega]
            · simp [hi0, hj0, hi1, hip, show (i.val - 1) % 2 = 1 by omega,
                show 1 ≤ i.val by omega, show ¬(1 ≤ j.val) by omega,
                show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega]
              rw [mul_comm (Real.sqrt (p : ℝ))⁻¹]
              simpa [d, one_div, mul_inv_rev] using hrad1.symm
          · simp [hi0, hj0, hi1, show ¬(1 ≤ j.val) by omega,
              show ¬(1 + 2 * p ≤ j.val) by omega, show 1 + 2 * p ≤ i.val by omega]
        · by_cases hi1 : i.val < 1 + 2 * p <;> by_cases hj1 : j.val < 1 + 2 * p
          · by_cases hip : (i.val - 1) % 2 = 0 <;> by_cases hjp : (j.val - 1) % 2 = 0
            · simp [hi0, hj0, hi1, hj1, hip, hjp, show 1 ≤ i.val by omega, show 1 ≤ j.val by omega,
                show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega,
                show (i.val - 1) % 2 ≠ 1 by omega, show (j.val - 1) % 2 ≠ 1 by omega]
              have hsqp' : (Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
                simpa [one_div] using hsqp
              have hterm : (Real.sqrt (p : ℝ))⁻¹ * ((1 + α) / 2) * (Real.sqrt (p : ℝ))⁻¹ =
                  2⁻¹ * (p : ℝ)⁻¹ + (d_nat : ℝ)⁻¹ * 2⁻¹ := by
                calc (Real.sqrt (p : ℝ))⁻¹ * ((1 + α) / 2) * (Real.sqrt (p : ℝ))⁻¹
                    = ((1 + (p : ℝ) / d) / 2) * ((Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹) := by ring
                  _ = ((1 + (p : ℝ) / d) / 2) * (p : ℝ)⁻¹ := by rw [hsqp']
                  _ = 2⁻¹ * (p : ℝ)⁻¹ + (d_nat : ℝ)⁻¹ * 2⁻¹ := by
                      dsimp only [d]; field_simp [hp_pos.ne', hd_pos.ne']; ring
              rw [hterm]; split_ifs <;> ring
            · simp [hi0, hj0, hi1, hj1, hip, hjp, show 1 ≤ i.val by omega, show 1 ≤ j.val by omega,
                show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega,
                show (i.val - 1) % 2 ≠ 1 by omega, show (j.val - 1) % 2 = 1 by omega]
            · simp [hi0, hj0, hi1, hj1, hip, hjp, show 1 ≤ i.val by omega, show 1 ≤ j.val by omega,
                show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega,
                show (i.val - 1) % 2 = 1 by omega, show (j.val - 1) % 2 ≠ 1 by omega]
            · simp [hi0, hj0, hi1, hj1, hip, hjp, show (i.val - 1) % 2 = 1 by omega,
                show (j.val - 1) % 2 = 1 by omega, show 1 ≤ i.val by omega, show 1 ≤ j.val by omega,
                show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega]
              have hsqp' : (Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
                simpa [one_div] using hsqp
              have hterm : (Real.sqrt (p : ℝ))⁻¹ * 2⁻¹ * (Real.sqrt (p : ℝ))⁻¹ = 2⁻¹ * (p : ℝ)⁻¹ := by
                calc (Real.sqrt (p : ℝ))⁻¹ * 2⁻¹ * (Real.sqrt (p : ℝ))⁻¹
                    = 2⁻¹ * ((Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹) := by ring
                  _ = 2⁻¹ * (p : ℝ)⁻¹ := by rw [hsqp']
              rw [hterm]; split_ifs <;> ring
          · by_cases hip : (i.val - 1) % 2 = 0
            · simp [hi0, hj0, hi1, hj1, hip, show 1 ≤ i.val by omega,
                show ¬(1 + 2 * p ≤ i.val) by omega, show 1 + 2 * p ≤ j.val by omega,
                show (i.val - 1) % 2 ≠ 1 by omega]
              simpa [d, one_div, mul_inv_rev, Real.sqrt_div (by positivity : (0 : ℝ) ≤ α * β)] using hrad2.symm
            · simp [hi0, hj0, hi1, hj1, hip, show 1 ≤ i.val by omega,
                show ¬(1 + 2 * p ≤ i.val) by omega, show 1 + 2 * p ≤ j.val by omega,
                show (i.val - 1) % 2 = 1 by omega]
          · by_cases hjp : (j.val - 1) % 2 = 0
            · simp [hi0, hj0, hi1, hj1, hjp, show 1 ≤ j.val by omega,
                show 1 + 2 * p ≤ i.val by omega, show ¬(1 + 2 * p ≤ j.val) by omega,
                show (j.val - 1) % 2 ≠ 1 by omega]
              have : (Real.sqrt (s : ℝ))⁻¹ * (Real.sqrt (α * β) / Real.sqrt 2) * (Real.sqrt (p : ℝ))⁻¹ =
                  (Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (α * β) / Real.sqrt 2) * (Real.sqrt (s : ℝ))⁻¹ := by ring
              rw [this]
              simpa [d, one_div, mul_inv_rev, Real.sqrt_div (by positivity : (0 : ℝ) ≤ α * β)] using hrad2.symm
            · simp [hi0, hj0, hi1, hj1, hjp, show 1 ≤ j.val by omega,
                show 1 + 2 * p ≤ i.val by omega, show ¬(1 + 2 * p ≤ j.val) by omega,
                show (j.val - 1) % 2 = 1 by omega]
          · simp [hi0, hj0, hi1, hj1, show 1 + 2 * p ≤ i.val by omega,
              show 1 + 2 * p ≤ j.val by omega]
            have hsqs' : (Real.sqrt (s : ℝ))⁻¹ * (Real.sqrt (s : ℝ))⁻¹ = (s : ℝ)⁻¹ := by
              simpa [one_div] using hsqs
            calc (d_nat : ℝ)⁻¹ = β * (s : ℝ)⁻¹ := by dsimp only [β, d]; field_simp [hs_pos.ne', hd_pos.ne']
              _ = β * ((Real.sqrt (s : ℝ))⁻¹ * (Real.sqrt (s : ℝ))⁻¹) := by rw [hsqs']
              _ = (Real.sqrt (s : ℝ))⁻¹ * β * (Real.sqrt (s : ℝ))⁻¹ := by ring
      rw [trace_psdSqrt_peel_idempotent hM (p2AntiProj n 1 p) (p2AntiProj_isSymm n 1 p)
        (p2AntiProj_idem hfit) Q hQTQ hPQ hB_psd (by positivity) hdecomp,
        p2AntiProj_trace hp1 hfit, trace_psdSqrt_fromBlocks hA₁_psd hA₂_psd hB_psd, hA₁_tr, hA₂_tr]
      linarith
    · have hs0 : s = 0 := by omega
      have hβ0 : β = 0 := by dsimp only [β]; rw [hs0]; simp
      obtain ⟨hA₂_psd, hA₂_tr⟩ := trace_psdSqrt_fin1 (a := (1 + α) / 2) (by linarith)
      let A₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 + α) / 2]]
      let B := Matrix.fromBlocks A₁ 0 0 A₂
      have hB_psd : B.PosSemidef := posSemidef_fromBlocks hA₁_psd hA₂_psd
      let Q : Matrix (Fin n) (Fin 2 ⊕ Fin 1) ℝ := fun v col =>
        match col with
        | Sum.inl 0 => if v.val = 0 then 1 else 0
        | Sum.inl 1 => if 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 1 then 1 / Real.sqrt p else 0
        | Sum.inr 0 => if 1 ≤ v.val ∧ v.val < 1 + 2 * p ∧ (v.val - 1) % 2 = 0 then 1 / Real.sqrt p else 0
      have hQTQ : Qᵀ * Q = 1 := by
        apply orthonormal_of_disjoint_support
        · intro v c₁ c₂ hne
          rcases c₁ with i₁ | i₁ <;> rcases c₂ with i₂ | i₂ <;>
            fin_cases i₁ <;> fin_cases i₂ <;>
            first | exact absurd rfl hne | (simp only [Q]; split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega)
        · intro col
          rcases col with i | i <;> fin_cases i
          · exact sum_sq_indicator_singleton (by omega)
          · exact sum_sq_indicator_parity hp1 hfit (by norm_num)
          · exact sum_sq_indicator_parity hp1 hfit (by norm_num)
      have hPQ : p2AntiProj n 1 p * Q = 0 := by
        apply p2AntiProj_mul_eq_zero hfit Q
        intro col
        rcases col with i | i <;> fin_cases i
        · refine ⟨0, 0, fun v hv => by dsimp only [Q]; rw [if_neg (by omega)]; split_ifs <;> rfl⟩
        · refine ⟨0, 1 / Real.sqrt p, fun v hv => ?_⟩
          dsimp only [Q]; by_cases hpar : (v.val - 1) % 2 = 0
          · rw [if_pos hpar, if_neg (by omega)]
          · rw [if_neg hpar, if_pos ⟨hv.1, hv.2, by omega⟩]
        · refine ⟨1 / Real.sqrt p, 0, fun v hv => ?_⟩
          dsimp only [Q]; by_cases hpar : (v.val - 1) % 2 = 0
          · rw [if_pos hpar, if_pos ⟨hv.1, hv.2, hpar⟩]
          · rw [if_neg hpar, if_neg (by omega)]
      have hdecomp : hubTargetMatrix d_nat p s c =
          ((1 / Real.sqrt 2) ^ 2) • p2AntiProj n 1 p + Q * B * Qᵀ := by
        ext i j
        have hi_lt : i.val < 1 + 2 * p := by have := i.isLt; omega
        have hj_lt : j.val < 1 + 2 * p := by have := j.isLt; omega
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hsq2,
          Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
          Fin.sum_univ_one, B, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, A₁, A₂,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, mul_zero, zero_mul, add_zero, zero_add]
        unfold p2AntiProj hubTargetMatrix
        rw [if_neg (by omega : p ≠ 0)]
        dsimp only [Q]
        by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
        · simp [hi0, hj0, α, β, d]
        · by_cases hjp : (j.val - 1) % 2 = 0
          · simp [hi0, hj0, hj_lt, hjp, show ¬(1 ≤ i.val) by omega,
              show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega,
              show (j.val - 1) % 2 ≠ 1 by omega]
          · simp [hi0, hj0, hj_lt, hjp, show (j.val - 1) % 2 = 1 by omega,
              show 1 ≤ j.val by omega, show ¬(1 ≤ i.val) by omega,
              show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega]
            simpa [d, one_div, mul_inv_rev] using hrad1.symm
        · by_cases hip : (i.val - 1) % 2 = 0
          · simp [hi0, hj0, hi_lt, hip, show ¬(1 ≤ j.val) by omega,
              show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega,
              show (i.val - 1) % 2 ≠ 1 by omega]
          · simp [hi0, hj0, hi_lt, hip, show (i.val - 1) % 2 = 1 by omega,
              show 1 ≤ i.val by omega, show ¬(1 ≤ j.val) by omega,
              show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega]
            rw [mul_comm (Real.sqrt (p : ℝ))⁻¹]
            simpa [d, one_div, mul_inv_rev] using hrad1.symm
        · by_cases hip : (i.val - 1) % 2 = 0 <;> by_cases hjp : (j.val - 1) % 2 = 0
          · simp [hi0, hj0, hi_lt, hj_lt, hip, hjp, show 1 ≤ i.val by omega, show 1 ≤ j.val by omega,
              show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega,
              show (i.val - 1) % 2 ≠ 1 by omega, show (j.val - 1) % 2 ≠ 1 by omega]
            have hsqp' : (Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
              simpa [one_div] using hsqp
            have hterm : (Real.sqrt (p : ℝ))⁻¹ * ((1 + α) / 2) * (Real.sqrt (p : ℝ))⁻¹ =
                2⁻¹ * (p : ℝ)⁻¹ + (d_nat : ℝ)⁻¹ * 2⁻¹ := by
              calc (Real.sqrt (p : ℝ))⁻¹ * ((1 + α) / 2) * (Real.sqrt (p : ℝ))⁻¹
                  = ((1 + (p : ℝ) / d) / 2) * ((Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹) := by ring
                _ = ((1 + (p : ℝ) / d) / 2) * (p : ℝ)⁻¹ := by rw [hsqp']
                _ = 2⁻¹ * (p : ℝ)⁻¹ + (d_nat : ℝ)⁻¹ * 2⁻¹ := by
                    dsimp only [d]; field_simp [hp_pos.ne', hd_pos.ne']; ring
            rw [hterm]; split_ifs <;> ring
          · simp [hi0, hj0, hi_lt, hj_lt, hip, hjp, show 1 ≤ i.val by omega, show 1 ≤ j.val by omega,
              show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega,
              show (i.val - 1) % 2 ≠ 1 by omega, show (j.val - 1) % 2 = 1 by omega]
          · simp [hi0, hj0, hi_lt, hj_lt, hip, hjp, show 1 ≤ i.val by omega, show 1 ≤ j.val by omega,
              show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega,
              show (i.val - 1) % 2 = 1 by omega, show (j.val - 1) % 2 ≠ 1 by omega]
          · simp [hi0, hj0, hi_lt, hj_lt, hip, hjp, show (i.val - 1) % 2 = 1 by omega,
              show (j.val - 1) % 2 = 1 by omega, show 1 ≤ i.val by omega, show 1 ≤ j.val by omega,
              show ¬(1 + 2 * p ≤ i.val) by omega, show ¬(1 + 2 * p ≤ j.val) by omega]
            have hsqp' : (Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹ = (p : ℝ)⁻¹ := by
              simpa [one_div] using hsqp
            have hterm : (Real.sqrt (p : ℝ))⁻¹ * 2⁻¹ * (Real.sqrt (p : ℝ))⁻¹ = 2⁻¹ * (p : ℝ)⁻¹ := by
              calc (Real.sqrt (p : ℝ))⁻¹ * 2⁻¹ * (Real.sqrt (p : ℝ))⁻¹
                  = 2⁻¹ * ((Real.sqrt (p : ℝ))⁻¹ * (Real.sqrt (p : ℝ))⁻¹) := by ring
                _ = 2⁻¹ * (p : ℝ)⁻¹ := by rw [hsqp']
            rw [hterm]; split_ifs <;> ring
      rw [trace_psdSqrt_peel_idempotent hM (p2AntiProj n 1 p) (p2AntiProj_isSymm n 1 p)
        (p2AntiProj_idem hfit) Q hQTQ hPQ hB_psd (by positivity) hdecomp,
        p2AntiProj_trace hp1 hfit, trace_psdSqrt_fromBlocks hA₁_psd hA₂_psd hB_psd, hA₁_tr, hA₂_tr]
      have hsimp2 : Real.sqrt ((1 + α) / 2 + β + Real.sqrt (2 * β)) = Real.sqrt ((1 + α) / 2) := by
        rw [hβ0]; simp
      rw [hsimp2]
      linarith
  · rw [if_neg hp1]
    have hp0 : p = 0 := by omega
    have hα0 : α = 0 := by dsimp only [α]; rw [hp0]; simp
    by_cases hs1 : 1 ≤ s
    · have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
      let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![β + c, β]
      have hB_psd : B.PosSemidef := posSemidef_diagonal_real (fun i => by
        fin_cases i <;> simp <;> linarith)
      let Q : Matrix (Fin n) (Fin 2) ℝ := fun v col =>
        match col with
        | 0 => if v.val = 0 then 1 else 0
        | 1 => if 1 + 2 * p ≤ v.val then 1 / Real.sqrt s else 0
      have hQTQ : Qᵀ * Q = 1 := by
        apply orthonormal_of_disjoint_support
        · intro v c₁ c₂ hne
          fin_cases c₁ <;> fin_cases c₂ <;>
            first | exact absurd rfl hne | (simp only [Q]; split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega)
        · intro col; fin_cases col
          · exact sum_sq_indicator_singleton (by omega)
          · exact hsum_dleaf hs1
      have hdecomp : hubTargetMatrix d_nat p s c = Q * B * Qᵀ := by
        have hsqs : (1 / Real.sqrt s) * (1 / Real.sqrt s) = 1 / (s : ℝ) := by
          rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hs_pos.le]
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, B,
          Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, zero_ne_one, one_ne_zero, ↓reduceIte, mul_zero, zero_mul,
          add_zero, zero_add]
        unfold hubTargetMatrix
        dsimp only [Q]
        by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
        · simp [hi0, hj0, hp0, β, d]
        · simp [hi0, hj0, hp0, show 1 ≤ j.val by omega]
        · simp [hi0, hj0, hp0, show 1 ≤ i.val by omega]
        · simp [hi0, hj0, hp0, show 1 ≤ i.val by omega, show 1 ≤ j.val by omega]
          have hsqs' : (Real.sqrt (s : ℝ))⁻¹ * (Real.sqrt (s : ℝ))⁻¹ = (s : ℝ)⁻¹ := by
            simpa [one_div] using hsqs
          calc (d_nat : ℝ)⁻¹ = β * (s : ℝ)⁻¹ := by dsimp only [β, d]; field_simp [hs_pos.ne', hd_pos.ne']
            _ = β * ((Real.sqrt (s : ℝ))⁻¹ * (Real.sqrt (s : ℝ))⁻¹) := by rw [hsqs']
            _ = (Real.sqrt (s : ℝ))⁻¹ * β * (Real.sqrt (s : ℝ))⁻¹ := by ring
      rw [trace_psdSqrt_of_isometry_conj hM hB_psd Q hQTQ hdecomp, trace_psdSqrt_fin2 hB_psd]
      simp only [B, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, zero_ne_one, one_ne_zero, ↓reduceIte, mul_zero, sub_zero]
      have hpair : Real.sqrt (β + c + β + 2 * Real.sqrt ((β + c) * β)) =
          Real.sqrt (β + c) + Real.sqrt β := by
        rw [Real.sqrt_mul (by linarith : 0 ≤ β + c)]
        have hsq : (Real.sqrt (β + c) + Real.sqrt β) ^ 2 =
            β + c + β + 2 * (Real.sqrt (β + c) * Real.sqrt β) := by
          nlinarith [Real.sq_sqrt (by linarith : 0 ≤ β + c), Real.sq_sqrt hβ_nn]
        rw [← hsq, Real.sqrt_sq (by positivity)]
      rw [hpair, hp0]; push_cast; ring
    · have hs0 : s = 0 := by omega
      have hβ0 : β = 0 := by dsimp only [β]; rw [hs0]; simp
      have hn1 : n = 1 := by omega
      let e1 : Fin n ≃ Fin 1 := finCongr hn1
      let P : Matrix (Fin n) (Fin 1) ℝ := fun i j => if e1 i = j then 1 else 0
      have hPTP : Pᵀ * P = 1 := by
        ext a b; fin_cases a; fin_cases b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.one_apply_eq]
        rw [Finset.sum_eq_single (e1.symm 0)]
        · simp [e1.apply_symm_apply]
        · intro x _ hx; exfalso; apply hx; apply e1.injective
          rw [e1.apply_symm_apply]; exact Subsingleton.elim _ _
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      obtain ⟨hM1, htr1⟩ := trace_psdSqrt_fin1 hc_nn
      have hconj : hubTargetMatrix d_nat p s c = P * (Matrix.of ![![c]]) * Pᵀ := by
        ext i j
        have hi0 : i.val = 0 := by have := i.isLt; omega
        have hj0 : j.val = 0 := by have := j.isLt; omega
        have hei : e1 i = 0 := Subsingleton.elim _ _
        have hej : e1 j = 0 := Subsingleton.elim _ _
        unfold hubTargetMatrix
        simp [P, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
          hi0, hj0, hp0, hs0, hei, hej]
      rw [trace_psdSqrt_of_isometry_conj hM hM1 P hPTP hconj, htr1, hp0, hs0]
      simp

/-- **Lemma 3.1 (Equation (3.2))**: Exact closed-form formula for $\Delta(B_w)$ for every hub
    $w \in V_{\ge 3}(G)$. -/
theorem blockDelta_hubBlock_eq {w : V} (hw : w ∈ hubFinset G) :
    let d : ℝ := (G.degree w : ℝ)
    let p := (pendantP2Mids G w).card
    let s := (directLeaves G w).card
    let α : ℝ := (p : ℝ) / d
    let β : ℝ := (s : ℝ) / d
    let c : ℝ := hubCoreParam G w
    blockDelta G (hubBlock G w) =
      if 1 ≤ p then
        Real.sqrt ((1 + α) / 2 + β + c + Real.sqrt (2 * (β + c))) +
          Real.sqrt ((1 + α) / 2 + β + Real.sqrt (2 * β)) -
          (3 + (s : ℝ)) / Real.sqrt 2
      else
        Real.sqrt (β + c) + Real.sqrt β - (1 + (s : ℝ)) / Real.sqrt 2 := by
  have hdw3 : 3 ≤ G.degree w := (mem_hubFinset_iff G w).mp hw
  set d_nat := G.degree w
  set d : ℝ := (d_nat : ℝ)
  have hd_pos : 0 < d := by dsimp [d]; exact_mod_cast (by omega : 0 < d_nat)
  set p := (pendantP2Mids G w).card
  set s := (directLeaves G w).card
  set α : ℝ := (p : ℝ) / d
  set β : ℝ := (s : ℝ) / d
  set c : ℝ := hubCoreParam G w
  have hc_nn : 0 ≤ c := hubCoreParam_nonneg G w
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hβ_nn : 0 ≤ β := by dsimp [β]; positivity
  -- Index `hubBlock G w` by `Fin (1 + 2 * p + s)`
  let em : Fin p ≃ {m // m ∈ pendantP2Mids G w} := (Finset.equivFin (pendantP2Mids G w)).symm
  let ed : Fin s ≃ {l // l ∈ directLeaves G w} := (Finset.equivFin (directLeaves G w)).symm
  let n := 1 + 2 * p + s
  let idxV : Fin n → V := fun i =>
    if hi0 : i.val = 0 then w
    else if hi1 : i.val < 1 + 2 * p then
      let m := (em ⟨(i.val - 1) / 2, by omega⟩).val
      if (i.val - 1) % 2 = 0 then m else nextDeg2 G w m
    else
      (ed ⟨i.val - (1 + 2 * p), by omega⟩).val
  -- Helper lemmas for `idxV`
  have hidx_w : idxV ⟨0, by omega⟩ = w := by simp [idxV]
  have hidx_deg : ∀ i : Fin n,
      (i.val = 0 → idxV i = w) ∧
      (1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 →
        idxV i ∈ pendantP2Mids G w ∧ G.degree (idxV i) = 2) ∧
      (1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1 →
        idxV i ∈ pendantP2Leaves G w ∧ G.degree (idxV i) = 1) ∧
      (1 + 2 * p ≤ i.val →
        idxV i ∈ directLeaves G w ∧ G.degree (idxV i) = 1) := by
    intro i
    refine ⟨fun h => by dsimp only [idxV]; rw [dif_pos h], fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_, fun h1 => ?_⟩
    · have hne0 : i.val ≠ 0 := by omega
      dsimp only [idxV]; rw [dif_neg hne0, dif_pos h2, if_pos h3]
      have hm := (em ⟨(i.val - 1) / 2, by omega⟩).2
      exact ⟨hm, ((mem_pendantP2Mids_iff G w _).mp hm).2.1⟩
    · have hne0 : i.val ≠ 0 := by omega
      have hne_par : (i.val - 1) % 2 ≠ 0 := by omega
      dsimp only [idxV]; rw [dif_neg hne0, dif_pos h2, if_neg hne_par]
      have hm := (em ⟨(i.val - 1) / 2, by omega⟩).2
      exact ⟨Finset.mem_image_of_mem _ hm, (pendantP2_leaf_spec G hw hm).2.2⟩
    · have hne0 : i.val ≠ 0 := by omega
      have hnot2 : ¬(i.val < 1 + 2 * p) := by omega
      dsimp only [idxV]; rw [dif_neg hne0, dif_neg hnot2]
      have hd := (ed ⟨i.val - (1 + 2 * p), by omega⟩).2
      exact ⟨hd, ((mem_directLeaves_iff G w _).mp hd).2⟩
  have hidx_inj : Function.Injective idxV := by
    intro a b hab
    have hda := hidx_deg a
    have hdb := hidx_deg b
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · exfalso; rw [hda.1 ha0] at hab
      by_cases hb1 : b.val < 1 + 2 * p
      · by_cases hbp : (b.val - 1) % 2 = 0
        · have := (hdb.2.1 ⟨by omega, hb1, hbp⟩).2; rw [← hab] at this; omega
        · have := (hdb.2.2.1 ⟨by omega, hb1, by omega⟩).2; rw [← hab] at this; omega
      · have := (hdb.2.2.2 (by omega)).2; rw [← hab] at this; omega
    · exfalso; rw [hdb.1 hb0] at hab
      by_cases ha1 : a.val < 1 + 2 * p
      · by_cases hap : (a.val - 1) % 2 = 0
        · have := (hda.2.1 ⟨by omega, ha1, hap⟩).2; rw [hab] at this; omega
        · have := (hda.2.2.1 ⟨by omega, ha1, by omega⟩).2; rw [hab] at this; omega
      · have := (hda.2.2.2 (by omega)).2; rw [hab] at this; omega
    · by_cases ha1 : a.val < 1 + 2 * p <;> by_cases hb1 : b.val < 1 + 2 * p
      · by_cases hap : (a.val - 1) % 2 = 0 <;> by_cases hbp : (b.val - 1) % 2 = 0
        · simp only [idxV, dif_neg ha0, dif_neg hb0, dif_pos ha1, dif_pos hb1,
            if_pos hap, if_pos hbp] at hab
          have hsub := em.injective (Subtype.ext hab)
          have hval := congr_arg Fin.val hsub
          dsimp only at hval
          exact Fin.ext (by omega)
        · exfalso
          have h1 := (hda.2.1 ⟨by omega, ha1, hap⟩).2
          have h2 := (hdb.2.2.1 ⟨by omega, hb1, by omega⟩).2
          rw [hab] at h1; omega
        · exfalso
          have h1 := (hda.2.2.1 ⟨by omega, ha1, by omega⟩).2
          have h2 := (hdb.2.1 ⟨by omega, hb1, hbp⟩).2
          rw [hab] at h1; omega
        · simp only [idxV, dif_neg ha0, dif_neg hb0, dif_pos ha1, dif_pos hb1,
            if_neg hap, if_neg hbp] at hab
          have hm := pendantP2_leaf_injOn G hw (em _).2 (em _).2 hab
          have hsub := em.injective (Subtype.ext hm)
          have hval := congr_arg Fin.val hsub
          dsimp only at hval
          exact Fin.ext (by omega)
      · exfalso
        have hd_b := (hdb.2.2.2 (by omega)).1
        by_cases hap : (a.val - 1) % 2 = 0
        · have h1 := (hda.2.1 ⟨by omega, ha1, hap⟩).2
          have h2 := (hdb.2.2.2 (by omega)).2
          rw [hab] at h1; omega
        · have hl_a := (hda.2.2.1 ⟨by omega, ha1, by omega⟩).1
          obtain ⟨hd1, m, hm, hml, _⟩ := mem_pendantP2Leaves_spec G hw hl_a
          rw [hab] at hml hd1
          have hdl := (mem_directLeaves_iff G w _).mp hd_b
          have huniq := existsUnique_adj_of_degree_eq_one G hd1
          have hmw : m = w := huniq.unique hml.symm hdl.1.symm
          have hdm := ((mem_pendantP2Mids_iff G w m).mp hm).2.1
          rw [hmw] at hdm; omega
      · exfalso
        have hd_a := (hda.2.2.2 (by omega)).1
        by_cases hbp : (b.val - 1) % 2 = 0
        · have h1 := (hda.2.2.2 (by omega)).2
          have h2 := (hdb.2.1 ⟨by omega, hb1, hbp⟩).2
          rw [hab] at h1; omega
        · have hl_b := (hdb.2.2.1 ⟨by omega, hb1, by omega⟩).1
          obtain ⟨hd1, m, hm, hml, _⟩ := mem_pendantP2Leaves_spec G hw hl_b
          rw [← hab] at hml hd1
          have hdl := (mem_directLeaves_iff G w _).mp hd_a
          have huniq := existsUnique_adj_of_degree_eq_one G hd1
          have hmw : m = w := huniq.unique hml.symm hdl.1.symm
          have hdm := ((mem_pendantP2Mids_iff G w m).mp hm).2.1
          rw [hmw] at hdm; omega
      · simp only [idxV, dif_neg ha0, dif_neg hb0, dif_neg ha1, dif_neg hb1] at hab
        have hsub := ed.injective (Subtype.ext hab)
        have hval := congr_arg Fin.val hsub
        dsimp only at hval
        exact Fin.ext (by omega)
  have hidx_img : Finset.univ.image idxV = hubBlock G w := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨i, _, rfl⟩ := hv
      have hdi := hidx_deg i
      unfold hubBlock
      by_cases hi0 : i.val = 0
      · rw [hdi.1 hi0]; simp
      · by_cases hi1 : i.val < 1 + 2 * p
        · by_cases hip : (i.val - 1) % 2 = 0
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (hdi.2.1 ⟨by omega, hi1, hip⟩).1))
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (hdi.2.2.1 ⟨by omega, hi1, by omega⟩).1)
        · exact Finset.mem_union_right _ (hdi.2.2.2 (by omega)).1
    · rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin,
        card_hubBlock G hw]
  -- Explicit target matrix `M = hubTargetMatrix d_nat p s c` on `Fin n`
  let M : Matrix (Fin n) (Fin n) ℝ := hubTargetMatrix d_nat p s c
  -- Verify `M i j = (R^2) (idxV i) (idxV j)` for all `i j : Fin n`
  have hnb_mid : ∀ (k : Fin p),
      G.neighborFinset (em k).val = {w, nextDeg2 G w (em k).val} := by
    intro k
    have hm := (em k).2
    have hsp := (mem_pendantP2Mids_iff G w _).mp hm
    have hlsp := pendantP2_leaf_spec G hw hm
    exact neighborFinset_eq_pair_of_degree_eq_two G hsp.2.1 hsp.1.symm hlsp.1 hlsp.2.1.symm
  have hnb_p2leaf : ∀ (k : Fin p),
      G.neighborFinset (nextDeg2 G w (em k).val) = {(em k).val} := by
    intro k
    have hlsp := pendantP2_leaf_spec G hw (em k).2
    have huniq := existsUnique_adj_of_degree_eq_one G hlsp.2.2
    ext x; rw [mem_nb, Finset.mem_singleton]
    exact ⟨fun h => huniq.unique h hlsp.1.symm, fun h => h ▸ hlsp.1.symm⟩
  have hnb_dleaf : ∀ (l : Fin s), G.neighborFinset (ed l).val = {w} := by
    intro l
    have hsp := (mem_directLeaves_iff G w _).mp (ed l).2
    have huniq := existsUnique_adj_of_degree_eq_one G hsp.2
    ext x; rw [mem_nb, Finset.mem_singleton]
    exact ⟨fun h => huniq.unique h hsp.1.symm, fun h => h ▸ hsp.1.symm⟩
  have hdiag_w : ((randicMatrix G) ^ 2) w w = α / 2 + β + c := by
    rw [randicMatrix_sq_diag]
    have hdisj1 : Disjoint (directLeaves G w) (pendantP2Mids G w) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := ((mem_directLeaves_iff G w v).mp h1).2
      have := ((mem_pendantP2Mids_iff G w v).mp h2).2.1; omega
    have hsub : directLeaves G w ∪ pendantP2Mids G w ⊆ G.neighborFinset w := by
      intro v hv; rw [Finset.mem_union] at hv
      rcases hv with h | h
      · exact mem_nb.mpr ((mem_directLeaves_iff G w v).mp h).1
      · exact mem_nb.mpr ((mem_pendantP2Mids_iff G w v).mp h).1
    have hsplit : G.neighborFinset w =
        (directLeaves G w ∪ pendantP2Mids G w) ∪ coreNeighbors G w := by
      rw [coreNeighbors, Finset.union_sdiff_of_subset hsub]
    have hdisj2 : Disjoint (directLeaves G w ∪ pendantP2Mids G w) (coreNeighbors G w) := by
      rw [coreNeighbors]; exact Finset.disjoint_sdiff
    rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hsum_s : ∑ x ∈ directLeaves G w, (1 / (G.degree x : ℝ)) = (s : ℝ) := by
      have ht : ∀ x ∈ directLeaves G w, (1 / (G.degree x : ℝ)) = 1 := fun x hx => by
        rw [((mem_directLeaves_iff G w x).mp hx).2]; norm_num
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_p : ∑ x ∈ pendantP2Mids G w, (1 / (G.degree x : ℝ)) = (p : ℝ) / 2 := by
      have ht : ∀ x ∈ pendantP2Mids G w, (1 / (G.degree x : ℝ)) = 1 / 2 := fun x hx => by
        rw [((mem_pendantP2Mids_iff G w x).mp hx).2.1]; norm_num
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsum_s, hsum_p, mul_add, mul_add]
    change (1 / d) * (s : ℝ) + (1 / d) * ((p : ℝ) / 2) + c = α / 2 + β + c
    dsimp only [α, β]; ring
  have hM_eq : ∀ i j : Fin n, M i j = ((randicMatrix G) ^ 2) (idxV i) (idxV j) := by
    -- Helper: classify each index into 4 roles
    have hsym_R2 : ∀ u v, ((randicMatrix G) ^ 2) u v = ((randicMatrix G) ^ 2) v u := fun u v =>
      (isHermitian_real_iff.mp (randicMatrix_sq_posSemidef G).1).apply v u
    have hw_p2leaf : ∀ k : Fin p,
        ((randicMatrix G) ^ 2) w (nextDeg2 G w (em k).val) = 1 / (2 * Real.sqrt d) := by
      intro k
      have hm := (em k).2
      have hsp := (mem_pendantP2Mids_iff G w _).mp hm
      have hlsp := pendantP2_leaf_spec G hw hm
      have hinter : G.neighborFinset w ∩ G.neighborFinset (nextDeg2 G w (em k).val) = {(em k).val} := by
        rw [hnb_p2leaf k]; exact inter_singleton_eq_of_mem (mem_nb.mpr hsp.1)
      rw [randicMatrix_sq_of_unique_common G hinter, hsp.2.1, hlsp.2.2]
      push_cast
      change 1 / ((2 : ℝ) * Real.sqrt (d * 1)) = 1 / (2 * Real.sqrt d)
      rw [mul_one]
    have hw_mid_zero : ∀ k : Fin p, ((randicMatrix G) ^ 2) w (em k).val = 0 := by
      intro k
      apply randicMatrix_sq_of_disjoint_nb
      rw [hnb_mid k, Finset.disjoint_right]
      intro x hx hxw
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_nb] at hxw
      rcases hx with rfl | rfl
      · exact G.loopless x hxw
      · have hlsp := pendantP2_leaf_spec G hw (em k).2
        have huniq := existsUnique_adj_of_degree_eq_one G hlsp.2.2
        have hmw : (em k).val = w := huniq.unique hlsp.1.symm hxw.symm
        have hdm := ((mem_pendantP2Mids_iff G w _).mp (em k).2).2.1
        rw [hmw] at hdm; omega
    have hw_dleaf_zero : ∀ l : Fin s, ((randicMatrix G) ^ 2) w (ed l).val = 0 := by
      intro l
      apply randicMatrix_sq_of_disjoint_nb
      rw [hnb_dleaf l, Finset.disjoint_singleton_right, mem_nb]
      exact G.loopless w
    have hmid_mid : ∀ k₁ k₂ : Fin p,
        ((randicMatrix G) ^ 2) (em k₁).val (em k₂).val =
          (if k₁ = k₂ then (1 / 2 : ℝ) else 0) + 1 / (2 * d) := by
      intro k₁ k₂
      have hd1 := ((mem_pendantP2Mids_iff G w _).mp (em k₁).2).2.1
      have hd2 := ((mem_pendantP2Mids_iff G w _).mp (em k₂).2).2.1
      have hl1 := pendantP2_leaf_spec G hw (em k₁).2
      have hl2 := pendantP2_leaf_spec G hw (em k₂).2
      by_cases hk : k₁ = k₂
      · subst hk
        rw [if_pos rfl, randicMatrix_sq_diag, hnb_mid k₁, Finset.sum_pair hl1.2.1.symm,
          hd1, hl1.2.2]
        push_cast
        change (1 / (2 : ℝ)) * (1 / d + 1 / 1) = 1 / 2 + 1 / (2 * d)
        field_simp [hd_pos.ne']; ring
      · rw [if_neg hk]
        have hne_l : nextDeg2 G w (em k₁).val ≠ nextDeg2 G w (em k₂).val := fun h =>
          hk (em.injective (Subtype.ext (pendantP2_leaf_injOn G hw (em k₁).2 (em k₂).2 h)))
        have hinter : G.neighborFinset (em k₁).val ∩ G.neighborFinset (em k₂).val = {w} := by
          rw [hnb_mid k₁, hnb_mid k₂]
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx1 | hx1, hx2 | hx2⟩
            · exact hx1
            · exact absurd (hx1.symm.trans hx2).symm hl2.2.1
            · exact absurd (hx2.symm.trans hx1).symm hl1.2.1
            · exact absurd (hx1.symm.trans hx2) hne_l
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        rw [randicMatrix_sq_of_unique_common G hinter, hd1, hd2]
        push_cast
        have hsq4 : Real.sqrt ((2 : ℝ) * 2) = 2 := by
          rw [← sq, Real.sqrt_sq (by norm_num)]
        change 1 / (d * Real.sqrt (2 * 2)) = 0 + 1 / (2 * d)
        rw [hsq4]; ring
    have hmid_p2leaf_zero : ∀ k₁ k₂ : Fin p,
        ((randicMatrix G) ^ 2) (em k₁).val (nextDeg2 G w (em k₂).val) = 0 := by
      intro k₁ k₂
      apply randicMatrix_sq_of_disjoint_nb
      rw [hnb_mid k₁, hnb_p2leaf k₂, Finset.disjoint_singleton_right, Finset.mem_insert,
        Finset.mem_singleton]
      have hdm2 := ((mem_pendantP2Mids_iff G w _).mp (em k₂).2).2.1
      have hl1 := pendantP2_leaf_spec G hw (em k₁).2
      rintro (h1 | h2)
      · rw [h1] at hdm2; omega
      · rw [h2] at hdm2; omega
    have hmid_dleaf : ∀ (k : Fin p) (l : Fin s),
        ((randicMatrix G) ^ 2) (em k).val (ed l).val = 1 / (Real.sqrt 2 * d) := by
      intro k l
      have hdm := ((mem_pendantP2Mids_iff G w _).mp (em k).2).2.1
      have hdl := ((mem_directLeaves_iff G w _).mp (ed l).2).2
      have hinter : G.neighborFinset (em k).val ∩ G.neighborFinset (ed l).val = {w} := by
        rw [hnb_mid k, hnb_dleaf l]; exact inter_singleton_eq_of_mem (Finset.mem_insert_self _ _)
      rw [randicMatrix_sq_of_unique_common G hinter, hdm, hdl]
      push_cast
      change 1 / (d * Real.sqrt (2 * 1)) = 1 / (Real.sqrt 2 * d)
      rw [mul_one, mul_comm]
    have hp2leaf_p2leaf : ∀ k₁ k₂ : Fin p,
        ((randicMatrix G) ^ 2) (nextDeg2 G w (em k₁).val) (nextDeg2 G w (em k₂).val) =
          if k₁ = k₂ then (1 / 2 : ℝ) else 0 := by
      intro k₁ k₂
      have hl1 := pendantP2_leaf_spec G hw (em k₁).2
      have hdm1 := ((mem_pendantP2Mids_iff G w _).mp (em k₁).2).2.1
      by_cases hk : k₁ = k₂
      · subst hk
        rw [if_pos rfl, randicMatrix_sq_diag, hnb_p2leaf k₁, Finset.sum_singleton, hl1.2.2, hdm1]
        norm_num
      · rw [if_neg hk]
        apply randicMatrix_sq_of_disjoint_nb
        rw [hnb_p2leaf k₁, hnb_p2leaf k₂, Finset.disjoint_singleton]
        exact fun h => hk (em.injective (Subtype.ext h))
    have hp2leaf_dleaf_zero : ∀ (k : Fin p) (l : Fin s),
        ((randicMatrix G) ^ 2) (nextDeg2 G w (em k).val) (ed l).val = 0 := by
      intro k l
      apply randicMatrix_sq_of_disjoint_nb
      rw [hnb_p2leaf k, hnb_dleaf l, Finset.disjoint_singleton]
      have hdm := ((mem_pendantP2Mids_iff G w _).mp (em k).2).2.1
      intro h; rw [h] at hdm; omega
    have hdleaf_dleaf : ∀ l₁ l₂ : Fin s,
        ((randicMatrix G) ^ 2) (ed l₁).val (ed l₂).val = 1 / d := by
      intro l₁ l₂
      have hd1 := ((mem_directLeaves_iff G w _).mp (ed l₁).2).2
      have hd2 := ((mem_directLeaves_iff G w _).mp (ed l₂).2).2
      have hinter : G.neighborFinset (ed l₁).val ∩ G.neighborFinset (ed l₂).val = {w} := by
        rw [hnb_dleaf l₁, hnb_dleaf l₂, Finset.inter_self]
      rw [randicMatrix_sq_of_unique_common G hinter, hd1, hd2]
      push_cast
      change 1 / (d * Real.sqrt (1 * 1)) = 1 / d
      simp
    intro i j
    dsimp only [M, hubTargetMatrix]
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · -- (w, w)
      rw [if_pos (And.intro hi0 hj0)]
      dsimp only [idxV]; rw [dif_pos hi0, dif_pos hj0]
      exact hdiag_w.symm
    · -- (w, non-w)
      have hne00 : ¬(i.val = 0 ∧ j.val = 0) := fun h => hj0 h.2
      by_cases hj1 : j.val < 1 + 2 * p
      · by_cases hjp : (j.val - 1) % 2 = 0
        · simp only [M, idxV, dif_pos hi0, dif_neg hj0, dif_pos hj1, if_pos hjp]
          have hc1 : ¬((i.val = 0 ∧ 1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) ∨
              (j.val = 0 ∧ 1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1)) := by omega
          have hc2 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) := by omega
          have hc3 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) := by omega
          have hc4 : ¬((1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ j.val) ∨
              (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ i.val)) := by omega
          have hc5 : ¬(1 + 2 * p ≤ i.val ∧ 1 + 2 * p ≤ j.val) := by omega
          rw [if_neg hne00, if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4, if_neg hc5]
          exact (hw_mid_zero _).symm
        · simp only [M, idxV, dif_pos hi0, dif_neg hj0, dif_pos hj1, if_neg hjp]
          have hc1 : (i.val = 0 ∧ 1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) ∨
              (j.val = 0 ∧ 1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1) :=
            Or.inl ⟨hi0, by omega, hj1, by omega⟩
          rw [if_neg hne00, if_pos hc1]
          exact (hw_p2leaf _).symm
      · simp only [M, idxV, dif_pos hi0, dif_neg hj0, dif_neg hj1]
        have hc1 : ¬((i.val = 0 ∧ 1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) ∨
            (j.val = 0 ∧ 1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1)) := by omega
        have hc2 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧
            1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) := by omega
        have hc3 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1 ∧
            1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) := by omega
        have hc4 : ¬((1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ j.val) ∨
            (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ i.val)) := by omega
        have hc5 : ¬(1 + 2 * p ≤ i.val ∧ 1 + 2 * p ≤ j.val) := by omega
        rw [if_neg hne00, if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4, if_neg hc5]
        exact (hw_dleaf_zero _).symm
    · -- (non-w, w)
      have hne00 : ¬(i.val = 0 ∧ j.val = 0) := fun h => hi0 h.1
      by_cases hi1 : i.val < 1 + 2 * p
      · by_cases hip : (i.val - 1) % 2 = 0
        · simp only [M, idxV, dif_neg hi0, dif_pos hj0, dif_pos hi1, if_pos hip]
          have hc1 : ¬((i.val = 0 ∧ 1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) ∨
              (j.val = 0 ∧ 1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1)) := by omega
          have hc2 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) := by omega
          have hc3 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) := by omega
          have hc4 : ¬((1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ j.val) ∨
              (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ i.val)) := by omega
          have hc5 : ¬(1 + 2 * p ≤ i.val ∧ 1 + 2 * p ≤ j.val) := by omega
          rw [if_neg hne00, if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4, if_neg hc5, hsym_R2]
          exact (hw_mid_zero _).symm
        · simp only [M, idxV, dif_neg hi0, dif_pos hj0, dif_pos hi1, if_neg hip]
          have hc1 : (i.val = 0 ∧ 1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) ∨
              (j.val = 0 ∧ 1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1) :=
            Or.inr ⟨hj0, by omega, hi1, by omega⟩
          rw [if_neg hne00, if_pos hc1, hsym_R2]
          exact (hw_p2leaf _).symm
      · simp only [M, idxV, dif_neg hi0, dif_pos hj0, dif_neg hi1]
        have hc1 : ¬((i.val = 0 ∧ 1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) ∨
            (j.val = 0 ∧ 1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1)) := by omega
        have hc2 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧
            1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) := by omega
        have hc3 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1 ∧
            1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) := by omega
        have hc4 : ¬((1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ j.val) ∨
            (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ i.val)) := by omega
        have hc5 : ¬(1 + 2 * p ≤ i.val ∧ 1 + 2 * p ≤ j.val) := by omega
        rw [if_neg hne00, if_neg hc1, if_neg hc2, if_neg hc3, if_neg hc4, if_neg hc5, hsym_R2]
        exact (hw_dleaf_zero _).symm
    · -- (non-w, non-w)
      have hne00 : ¬(i.val = 0 ∧ j.val = 0) := fun h => hi0 h.1
      have hc1 : ¬((i.val = 0 ∧ 1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) ∨
          (j.val = 0 ∧ 1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1)) := by omega
      by_cases hi1 : i.val < 1 + 2 * p <;> by_cases hj1 : j.val < 1 + 2 * p
      · by_cases hip : (i.val - 1) % 2 = 0 <;> by_cases hjp : (j.val - 1) % 2 = 0
        · -- (mid, mid)
          simp only [M, idxV, dif_neg hi0, dif_neg hj0, dif_pos hi1, dif_pos hj1,
            if_pos hip, if_pos hjp, if_neg hne00, if_neg hc1]
          rw [if_pos ⟨by omega, hi1, hip, by omega, hj1, hjp⟩, hmid_mid]
          have hiff : i = j ↔ (⟨(i.val - 1) / 2, by omega⟩ : Fin p) = ⟨(j.val - 1) / 2, by omega⟩ := by
            simp only [Fin.ext_iff]; omega
          simp only [hiff]; rfl
        · -- (mid, p2leaf)
          simp only [M, idxV, dif_neg hi0, dif_neg hj0, dif_pos hi1, dif_pos hj1,
            if_pos hip, if_neg hjp, if_neg hne00, if_neg hc1]
          have hc2 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) := by omega
          have hc3 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) := by omega
          have hc4 : ¬((1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ j.val) ∨
              (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ i.val)) := by omega
          have hc5 : ¬(1 + 2 * p ≤ i.val ∧ 1 + 2 * p ≤ j.val) := by omega
          rw [if_neg hc2, if_neg hc3, if_neg hc4, if_neg hc5]
          exact (hmid_p2leaf_zero _ _).symm
        · -- (p2leaf, mid)
          simp only [M, idxV, dif_neg hi0, dif_neg hj0, dif_pos hi1, dif_pos hj1,
            if_neg hip, if_pos hjp, if_neg hne00, if_neg hc1]
          have hc2 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) := by omega
          have hc3 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) := by omega
          have hc4 : ¬((1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ j.val) ∨
              (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ i.val)) := by omega
          have hc5 : ¬(1 + 2 * p ≤ i.val ∧ 1 + 2 * p ≤ j.val) := by omega
          rw [if_neg hc2, if_neg hc3, if_neg hc4, if_neg hc5, hsym_R2]
          exact (hmid_p2leaf_zero _ _).symm
        · -- (p2leaf, p2leaf)
          simp only [M, idxV, dif_neg hi0, dif_neg hj0, dif_pos hi1, dif_pos hj1,
            if_neg hip, if_neg hjp, if_neg hne00, if_neg hc1]
          have hc2 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) := by omega
          rw [if_neg hc2, if_pos ⟨by omega, hi1, by omega, by omega, hj1, by omega⟩, hp2leaf_p2leaf]
          have hiff : i = j ↔ (⟨(i.val - 1) / 2, by omega⟩ : Fin p) = ⟨(j.val - 1) / 2, by omega⟩ := by
            simp only [Fin.ext_iff]; omega
          simp only [hiff]
      · -- (p2, dleaf)
        by_cases hip : (i.val - 1) % 2 = 0
        · simp only [M, idxV, dif_neg hi0, dif_neg hj0, dif_pos hi1, dif_neg hj1,
            if_pos hip, if_neg hne00, if_neg hc1]
          have hc2 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) := by omega
          have hc3 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) := by omega
          rw [if_neg hc2, if_neg hc3, if_pos (Or.inl ⟨by omega, hi1, hip, by omega⟩)]
          exact (hmid_dleaf _ _).symm
        · simp only [M, idxV, dif_neg hi0, dif_neg hj0, dif_pos hi1, dif_neg hj1,
            if_neg hip, if_neg hne00, if_neg hc1]
          have hc2 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) := by omega
          have hc3 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) := by omega
          have hc4 : ¬((1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ j.val) ∨
              (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ i.val)) := by omega
          have hc5 : ¬(1 + 2 * p ≤ i.val ∧ 1 + 2 * p ≤ j.val) := by omega
          rw [if_neg hc2, if_neg hc3, if_neg hc4, if_neg hc5]
          exact (hp2leaf_dleaf_zero _ _).symm
      · -- (dleaf, p2)
        by_cases hjp : (j.val - 1) % 2 = 0
        · simp only [M, idxV, dif_neg hi0, dif_neg hj0, dif_neg hi1, dif_pos hj1,
            if_pos hjp, if_neg hne00, if_neg hc1]
          have hc2 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) := by omega
          have hc3 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) := by omega
          rw [if_neg hc2, if_neg hc3, if_pos (Or.inr ⟨by omega, hj1, hjp, by omega⟩), hsym_R2]
          exact (hmid_dleaf _ _).symm
        · simp only [M, idxV, dif_neg hi0, dif_neg hj0, dif_neg hi1, dif_pos hj1,
            if_neg hjp, if_neg hne00, if_neg hc1]
          have hc2 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) := by omega
          have hc3 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1 ∧
              1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) := by omega
          have hc4 : ¬((1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ j.val) ∨
              (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ i.val)) := by omega
          have hc5 : ¬(1 + 2 * p ≤ i.val ∧ 1 + 2 * p ≤ j.val) := by omega
          rw [if_neg hc2, if_neg hc3, if_neg hc4, if_neg hc5, hsym_R2]
          exact (hp2leaf_dleaf_zero _ _).symm
      · -- (dleaf, dleaf)
        simp only [M, idxV, dif_neg hi0, dif_neg hj0, dif_neg hi1, dif_neg hj1,
          if_neg hne00, if_neg hc1]
        have hc2 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧
            1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0) := by omega
        have hc3 : ¬(1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 1 ∧
            1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 1) := by omega
        have hc4 : ¬((1 ≤ i.val ∧ i.val < 1 + 2 * p ∧ (i.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ j.val) ∨
            (1 ≤ j.val ∧ j.val < 1 + 2 * p ∧ (j.val - 1) % 2 = 0 ∧ 1 + 2 * p ≤ i.val)) := by omega
        rw [if_neg hc2, if_neg hc3, if_neg hc4, if_pos ⟨by omega, by omega⟩]
        exact (hdleaf_dleaf _ _).symm
  obtain ⟨hM, hphi_eq⟩ := blockPhi_eq_of_fin_index G idxV hidx_inj hidx_img hM_eq
  unfold blockDelta
  rw [hphi_eq, card_hubBlock G hw]
  exact trace_psdSqrt_hubTargetMatrix (by omega : 1 ≤ d_nat) hc_nn hM

set_option maxHeartbeats 400000 in
/-- **Lemma 3.1(i)**: If $k_w \ge 1$ and $s_w \ge 1$, then $\Delta(B_w) < -0.047502$ ($r_w = 0$)
    and $\Delta(B_w) < -0.008692$ ($r_w \ge 1$). -/
theorem hubBlock_bound_s_ge_one (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {w : V} (hw : w ∈ hubFinset G)
    (hk1 : 1 ≤ (coreNeighbors G w).card) (hs1 : 1 ≤ (directLeaves G w).card) :
    ((coreDeg2Neighbors G w).card = 0 → blockDelta G (hubBlock G w) < -0.047502) ∧
    blockDelta G (hubBlock G w) < -0.008692 := by
  have hdw3 : 3 ≤ G.degree w := (mem_hubFinset_iff G w).mp hw
  have hdeg_split := degree_eq_p_add_s_add_k G w
  have hcore_split := coreNeighbors_card_split G hconn hn w
  have hc_w := hubCoreParam_le_weighted G hconn hn w
  have hc_nn := hubCoreParam_nonneg G w
  set d : ℝ := (G.degree w : ℝ)
  set p := (pendantP2Mids G w).card
  set s := (directLeaves G w).card
  set k := (coreNeighbors G w).card
  set r := (coreDeg2Neighbors G w).card
  set α : ℝ := (p : ℝ) / d
  set β : ℝ := (s : ℝ) / d
  set c : ℝ := hubCoreParam G w
  have hd_pos : 0 < d := by dsimp [d]; exact_mod_cast (by omega : 0 < G.degree w)
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hβ_pos : 0 < β := by dsimp [β]; exact div_pos (by exact_mod_cast hs1) hd_pos
  have hsum_eq : α + β + (k : ℝ) / d = 1 := by
    dsimp only [α, β, d]
    have hnat : (p : ℝ) + (s : ℝ) + (k : ℝ) = (G.degree w : ℝ) := by exact_mod_cast hdeg_split.symm
    field_simp [hd_pos.ne']; linarith
  have hc_half : c ≤ (1 - α - β) / 2 := by
    have h1 : (r : ℝ) / 2 + ((coreHubNeighbors G w).card : ℝ) / 3 ≤ (k : ℝ) / 2 := by
      have hk_r : (r : ℝ) + ((coreHubNeighbors G w).card : ℝ) = (k : ℝ) := by exact_mod_cast hcore_split.symm
      linarith
    have h2 : ((r : ℝ) / 2 + ((coreHubNeighbors G w).card : ℝ) / 3) / d ≤ ((k : ℝ) / 2) / d :=
      div_le_div_of_nonneg_right h1 hd_pos.le
    have h3 : ((k : ℝ) / 2) / d = (1 - α - β) / 2 := by
      have : ((k : ℝ) / 2) / d = ((k : ℝ) / d) / 2 := by ring
      linarith [hsum_eq]
    linarith
  have hc_third : r = 0 → c ≤ (1 - α - β) / 3 := by
    intro hr0
    have hkh : (coreHubNeighbors G w).card = k := by omega
    have h1 : ((r : ℝ) / 2 + ((coreHubNeighbors G w).card : ℝ) / 3) / d = (1 - α - β) / 3 := by
      rw [hr0, hkh]; push_cast
      have : ((0 : ℝ) / 2 + (k : ℝ) / 3) / d = ((k : ℝ) / d) / 3 := by ring
      linarith [hsum_eq]
    linarith
  have hex := blockDelta_hubBlock_eq G hw
  dsimp only at hex
  rw [hex]
  by_cases hp1 : 1 ≤ p
  · rw [if_pos hp1]
    by_cases hs2 : 2 ≤ s
    · -- s ≥ 2: both r = 0 and general satisfy < -0.1213 < -0.047502 < -0.008692
      have hβ_lt1 : β < 1 := by
        dsimp only [β, d]; rw [div_lt_one hd_pos]
        change (s : ℝ) < (G.degree w : ℝ); exact_mod_cast (by omega : s < G.degree w)
      have harg1 : (1 + α) / 2 + β + c + Real.sqrt (2 * (β + c)) ≤ 3 / 2 + Real.sqrt 2 := by
        have hbc : β + c ≤ 1 := by linarith
        have hsq : Real.sqrt (2 * (β + c)) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
        linarith
      have harg2 : (1 + α) / 2 + β + Real.sqrt (2 * β) ≤ 3 / 2 + Real.sqrt 2 := by
        have hsq : Real.sqrt (2 * β) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
        have hαβ : α + β ≤ 1 := by
          have : 0 ≤ (k : ℝ) / d := by positivity
          linarith
        linarith
      have hs_ge2 : (5 : ℝ) ≤ 3 + (s : ℝ) := by
        have : (2 : ℝ) ≤ s := by exact_mod_cast hs2
        linarith
      have hroot : Real.sqrt (3 / 2 + Real.sqrt 2) < 1.70711 := by
        apply sqrt_lt_of_sq_lt (by norm_num)
        linarith [sqrt2_lt]
      have hdiv : 5 * (1 / Real.sqrt 2) ≤ (3 + (s : ℝ)) / Real.sqrt 2 := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hs_ge2 (by positivity)
      have h1 := Real.sqrt_le_sqrt harg1
      have h2 := Real.sqrt_le_sqrt harg2
      have hmain : Real.sqrt ((1 + α) / 2 + β + c + Real.sqrt (2 * (β + c))) +
          Real.sqrt ((1 + α) / 2 + β + Real.sqrt (2 * β)) - (3 + (s : ℝ)) / Real.sqrt 2 < -0.1213 := by
        linarith [inv_sqrt2_gt]
      exact ⟨fun _ => by linarith, by linarith⟩
    · -- s = 1, p ≥ 1: apply `omega_vertex_max_r0` and `omega_vertex_max_rk`!
      have hs_eq1 : s = 1 := by omega
      have hβα : β ≤ α := by
        dsimp only [α, β]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : s ≤ p)) hd_pos.le
      have hsum2 : α + 2 * β ≤ 1 := by
        have hcomb : α + 2 * β = ((p : ℝ) + 2 * (s : ℝ)) / d := by dsimp only [α, β]; ring
        have hnat : (p : ℝ) + 2 * (s : ℝ) ≤ d := by
          dsimp only [d]; exact_mod_cast (by omega : p + 2 * s ≤ G.degree w)
        rw [hcomb]; exact (div_le_one hd_pos).mpr hnat
      have h4_eq : (3 + (s : ℝ)) / Real.sqrt 2 = 2 * Real.sqrt 2 := by
        rw [hs_eq1]; push_cast
        have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
        rw [div_eq_iff hpos]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h4_eq]
      constructor
      · intro hr0
        have hc3 := hc_third hr0
        have hmono : Real.sqrt ((1 + α) / 2 + β + c + Real.sqrt (2 * (β + c))) ≤
            Real.sqrt ((1 + α) / 2 + β + (1 - α - β) / 3 + Real.sqrt (2 * (β + (1 - α - β) / 3))) :=
          Real.sqrt_le_sqrt (by linarith [Real.sqrt_le_sqrt (by linarith : 2 * (β + c) ≤ 2 * (β + (1 - α - β) / 3))])
        have hmax := omega_vertex_max_r0 hβ_pos.le hβα hsum2
        linarith
      · have hmono : Real.sqrt ((1 + α) / 2 + β + c + Real.sqrt (2 * (β + c))) ≤
            Real.sqrt ((1 + α) / 2 + β + (1 - α - β) / 2 + Real.sqrt (2 * (β + (1 - α - β) / 2))) :=
          Real.sqrt_le_sqrt (by linarith [Real.sqrt_le_sqrt (by linarith : 2 * (β + c) ≤ 2 * (β + (1 - α - β) / 2))])
        have hmax := omega_vertex_max_rk hβ_pos.le hβα hsum2
        linarith
  · -- p = 0
    rw [if_neg hp1]
    have hp0 : p = 0 := by omega
    have hα0 : α = 0 := by dsimp only [α]; rw [hp0]; simp
    by_cases hs2 : 2 ≤ s
    · have hβ_lt1 : β < 1 := by
        dsimp only [β, d]; rw [div_lt_one hd_pos]
        change (s : ℝ) < (G.degree w : ℝ); exact_mod_cast (by omega : s < G.degree w)
      have hs1_le : Real.sqrt (β + c) ≤ 1 :=
        sqrt_le_of_sq_le (by norm_num) (by linarith)
      have hs2_le : Real.sqrt β ≤ 1 :=
        sqrt_le_of_sq_le (by norm_num) (by linarith)
      have hdiv : 3 * (1 / Real.sqrt 2) ≤ (1 + (s : ℝ)) / Real.sqrt 2 := by
        rw [mul_one_div]
        have hs2_r : (2 : ℝ) ≤ s := by exact_mod_cast hs2
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hmain : Real.sqrt (β + c) + Real.sqrt β - (1 + (s : ℝ)) / Real.sqrt 2 < -0.1213 := by
        linarith [inv_sqrt2_gt]
      exact ⟨fun _ => by linarith, by linarith⟩
    · have hs_eq1 : s = 1 := by omega
      have hβ_le : β ≤ 1 / 3 := by
        dsimp only [β, d]; rw [hs_eq1]; push_cast
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hdw3)
      have h2_eq : (1 + (s : ℝ)) / Real.sqrt 2 = Real.sqrt 2 := by
        rw [hs_eq1]; push_cast
        rw [div_eq_iff (by positivity : (Real.sqrt 2 : ℝ) ≠ 0)]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h2_eq]
      constructor
      · intro hr0
        have hc3 := hc_third hr0
        have h1 : Real.sqrt (β + c) < 0.745356 :=
          sqrt_lt_of_sq_lt (by norm_num) (by linarith)
        have h2 : Real.sqrt β < 0.577351 :=
          sqrt_lt_of_sq_lt (by norm_num) (by linarith)
        linarith [sqrt2_gt]
      · have h1 : Real.sqrt (β + c) < 0.816497 :=
          sqrt_lt_of_sq_lt (by norm_num) (by linarith)
        have h2 : Real.sqrt β < 0.577351 :=
          sqrt_lt_of_sq_lt (by norm_num) (by linarith)
        linarith [sqrt2_gt]

/-- **Lemma 3.1(ii)**: If $s_w = 0$ and $p_w = 0$, then $\Delta(B_w) \le 0$, and
    $\Delta(B_w) < -0.129756$ when $r_w = 0$. -/
theorem hubBlock_bound_s0_p0 (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {w : V} (hw : w ∈ hubFinset G)
    (hs0 : (directLeaves G w).card = 0) (hp0 : (pendantP2Mids G w).card = 0) :
    blockDelta G (hubBlock G w) ≤ 0 ∧
    ((coreDeg2Neighbors G w).card = 0 → blockDelta G (hubBlock G w) < -0.129756) := by
  have hdw3 : 3 ≤ G.degree w := (mem_hubFinset_iff G w).mp hw
  have hdeg_split := degree_eq_p_add_s_add_k G w
  have hcore_split := coreNeighbors_card_split G hconn hn w
  have hc_w := hubCoreParam_le_weighted G hconn hn w
  set d : ℝ := (G.degree w : ℝ)
  have hd_pos : 0 < d := by dsimp [d]; exact_mod_cast (by omega : 0 < G.degree w)
  have hex := blockDelta_hubBlock_eq G hw
  dsimp only at hex
  rw [hex, if_neg (by omega), hs0]
  simp only [Nat.cast_zero, zero_div, zero_add, Real.sqrt_zero, add_zero]
  have hc_half : hubCoreParam G w ≤ 1 / 2 := by
    have h1 : ((coreDeg2Neighbors G w).card : ℝ) / 2 + ((coreHubNeighbors G w).card : ℝ) / 3 ≤ d / 2 := by
      have hnat : ((coreDeg2Neighbors G w).card : ℝ) + ((coreHubNeighbors G w).card : ℝ) = d := by
        dsimp [d]
        exact_mod_cast (by omega : (coreDeg2Neighbors G w).card + (coreHubNeighbors G w).card = G.degree w)
      linarith
    have h2 : (((coreDeg2Neighbors G w).card : ℝ) / 2 + ((coreHubNeighbors G w).card : ℝ) / 3) / d ≤ (d / 2) / d :=
      div_le_div_of_nonneg_right h1 hd_pos.le
    rw [div_div_cancel_left' hd_pos.ne'] at h2
    linarith
  have hsq2_eq : Real.sqrt (1 / 2) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  constructor
  · have := Real.sqrt_le_sqrt hc_half
    linarith
  · intro hr0
    have hc_third : hubCoreParam G w ≤ 1 / 3 := by
      have hkh : (coreHubNeighbors G w).card = G.degree w := by omega
      have h1 : (((coreDeg2Neighbors G w).card : ℝ) / 2 + ((coreHubNeighbors G w).card : ℝ) / 3) / d = 1 / 3 := by
        rw [hr0, hkh]; push_cast
        have hdd : (G.degree w : ℝ) = d := rfl
        rw [hdd]; field_simp [hd_pos.ne']; ring
      linarith
    have hsq3 : Real.sqrt (hubCoreParam G w) ≤ 1 / Real.sqrt 3 := by
      rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      exact Real.sqrt_le_sqrt hc_third
    linarith [inv_sqrt3_sub_inv_sqrt2_lt]

/-- Helper connecting $s_w = 0, p_w \ge 1$ hub excess to `FGamma γ α` whenever $c_w \le \gamma(1 - \alpha)$. -/
lemma hubBlock_le_FGamma {w : V} (hw : w ∈ hubFinset G)
    (hs0 : (directLeaves G w).card = 0) (hp1 : 1 ≤ (pendantP2Mids G w).card)
    {γ : ℝ} (hc_le : hubCoreParam G w ≤ γ * (1 - ((pendantP2Mids G w).card : ℝ) / (G.degree w : ℝ))) :
    blockDelta G (hubBlock G w) ≤ FGamma γ (((pendantP2Mids G w).card : ℝ) / (G.degree w : ℝ)) := by
  have hex := blockDelta_hubBlock_eq G hw
  dsimp only at hex
  rw [hex, if_pos hp1, hs0]
  simp only [Nat.cast_zero, zero_div, add_zero, zero_add, mul_zero, Real.sqrt_zero]
  unfold FGamma
  have hmono : Real.sqrt ((1 + ((pendantP2Mids G w).card : ℝ) / (G.degree w : ℝ)) / 2 +
        hubCoreParam G w + Real.sqrt (2 * hubCoreParam G w)) ≤
      Real.sqrt ((1 + ((pendantP2Mids G w).card : ℝ) / (G.degree w : ℝ)) / 2 +
        γ * (1 - ((pendantP2Mids G w).card : ℝ) / (G.degree w : ℝ)) +
        Real.sqrt (2 * γ * (1 - ((pendantP2Mids G w).card : ℝ) / (G.degree w : ℝ)))) := by
    apply Real.sqrt_le_sqrt
    have h2 : 2 * hubCoreParam G w ≤ 2 * γ * (1 - ((pendantP2Mids G w).card : ℝ) / (G.degree w : ℝ)) := by
      linarith
    linarith [Real.sqrt_le_sqrt h2]
  linarith

/-- **Lemma 3.1(iii) & (iv) + Theorem 3.3(b) hub bounds** for $s_w = 0, p_w \ge 1, k_w \ge 1$. -/
theorem hubBlock_bounds_s0_p_ge_one (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {w : V} (hw : w ∈ hubFinset G)
    (hs0 : (directLeaves G w).card = 0) (hp1 : 1 ≤ (pendantP2Mids G w).card)
    (hk1 : 1 ≤ (coreNeighbors G w).card) :
    let d := G.degree w
    let p := (pendantP2Mids G w).card
    let k := (coreNeighbors G w).card
    let r := (coreDeg2Neighbors G w).card
    (r = 0 → blockDelta G (hubBlock G w) < -0.016826) ∧
    (blockDelta G (hubBlock G w) < 0.051864) ∧
    (4 ≤ d → r = 1 → k = 1 → blockDelta G (hubBlock G w) < 0.038840) ∧
    (4 ≤ d → r = 1 → 2 ≤ k → blockDelta G (hubBlock G w) < 0.016497) ∧
    (d = 3 → p = 1 → k = 2 → r = 1 → blockDelta G (hubBlock G w) < -0.004900) ∧
    (d = 3 → p = 1 → k = 2 → r = 2 → blockDelta G (hubBlock G w) < 0.042951) ∧
    (d = 3 → p = 2 → k = 1 → r = 1 → blockDelta G (hubBlock G w) < 0.047477) := by
  have hdw3 : 3 ≤ G.degree w := (mem_hubFinset_iff G w).mp hw
  have hdeg_split := degree_eq_p_add_s_add_k G w
  have hcore_split := coreNeighbors_card_split G hconn hn w
  have hc_w := hubCoreParam_le_weighted G hconn hn w
  set d_r : ℝ := (G.degree w : ℝ)
  set α : ℝ := ((pendantP2Mids G w).card : ℝ) / d_r
  have hd_pos : 0 < d_r := by dsimp [d_r]; exact_mod_cast (by omega : 0 < G.degree w)
  have hα0 : 0 ≤ α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := by
    dsimp [α, d_r]; rw [div_le_one hd_pos]
    change ((pendantP2Mids G w).card : ℝ) ≤ (G.degree w : ℝ)
    exact_mod_cast (by omega : (pendantP2Mids G w).card ≤ G.degree w)
  have h1mα : 1 - α = ((coreNeighbors G w).card : ℝ) / d_r := by
    dsimp only [α, d_r]
    have hnat : ((pendantP2Mids G w).card : ℝ) + ((coreNeighbors G w).card : ℝ) = (G.degree w : ℝ) := by
      exact_mod_cast (by omega : (pendantP2Mids G w).card + (coreNeighbors G w).card = G.degree w)
    field_simp [hd_pos.ne']; linarith
  have hc_half : hubCoreParam G w ≤ (1 / 2) * (1 - α) := by
    rw [h1mα]
    have h1 : ((coreDeg2Neighbors G w).card : ℝ) / 2 + ((coreHubNeighbors G w).card : ℝ) / 3 ≤
        ((coreNeighbors G w).card : ℝ) / 2 := by
      have hk_r : ((coreDeg2Neighbors G w).card : ℝ) + ((coreHubNeighbors G w).card : ℝ) =
          ((coreNeighbors G w).card : ℝ) := by exact_mod_cast hcore_split.symm
      linarith
    have h2 := div_le_div_of_nonneg_right h1 hd_pos.le
    have h3 : (((coreNeighbors G w).card : ℝ) / 2) / d_r = (1 / 2) * (((coreNeighbors G w).card : ℝ) / d_r) := by ring
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- r = 0
    intro hr0
    have hc3 : hubCoreParam G w ≤ (1 / 3) * (1 - α) := by
      rw [h1mα]
      have hkh : (coreHubNeighbors G w).card = (coreNeighbors G w).card := by omega
      have h1 : (((coreDeg2Neighbors G w).card : ℝ) / 2 + ((coreHubNeighbors G w).card : ℝ) / 3) / d_r =
          (1 / 3) * (((coreNeighbors G w).card : ℝ) / d_r) := by
        rw [hr0, hkh]; push_cast; ring
      linarith
    exact (hubBlock_le_FGamma G hw hs0 hp1 hc3).trans_lt (FGamma_one_third_lt hα0 hα1)
  · -- general
    exact (hubBlock_le_FGamma G hw hs0 hp1 hc_half).trans_lt (FGamma_one_half_lt hα0 hα1)
  · -- d ≥ 4, r = 1, k = 1
    intro hd4 _ hk_eq1
    have hα_ge : 3 / 4 ≤ α := by
      have hd4_r : (4 : ℝ) ≤ d_r := by dsimp [d_r]; exact_mod_cast hd4
      have h1 : 1 / d_r ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hd4_r
      rw [hk_eq1] at h1mα; push_cast at h1mα; linarith
    exact (hubBlock_le_FGamma G hw hs0 hp1 hc_half).trans_lt (FGamma_one_half_ge_three_fourths_lt hα_ge hα1)
  · -- d ≥ 4, r = 1, k ≥ 2
    intro _ hr1 hk2
    have hc512 : hubCoreParam G w ≤ (5 / 12) * (1 - α) := by
      rw [h1mα]
      have hkh : ((coreHubNeighbors G w).card : ℝ) = ((coreNeighbors G w).card : ℝ) - 1 := by
        have : (coreHubNeighbors G w).card + 1 = (coreNeighbors G w).card := by omega
        have : ((coreHubNeighbors G w).card : ℝ) + 1 = ((coreNeighbors G w).card : ℝ) := by exact_mod_cast this
        linarith
      have hk2_r : (2 : ℝ) ≤ (coreNeighbors G w).card := by exact_mod_cast hk2
      have h1 : ((coreDeg2Neighbors G w).card : ℝ) / 2 + ((coreHubNeighbors G w).card : ℝ) / 3 ≤
          (5 / 12) * ((coreNeighbors G w).card : ℝ) := by
        rw [hr1, hkh]; push_cast; linarith
      have h2 := div_le_div_of_nonneg_right h1 hd_pos.le
      have h3 : ((5 / 12) * ((coreNeighbors G w).card : ℝ)) / d_r =
          (5 / 12) * (((coreNeighbors G w).card : ℝ) / d_r) := by ring
      linarith
    exact (hubBlock_le_FGamma G hw hs0 hp1 hc512).trans_lt (FGamma_five_twelfths_lt hα0 hα1)
  · -- d = 3, (1, 2, 1)
    intro hd3 hp_eq1 hk_eq2 hr_eq1
    have hex := blockDelta_hubBlock_eq G hw; dsimp only at hex
    rw [hex, if_pos hp1, hs0, hd3, hp_eq1]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_div, add_zero, zero_add,
      mul_zero, Real.sqrt_zero]
    have hc518 : hubCoreParam G w ≤ 5 / 18 := by
      have hkh : (coreHubNeighbors G w).card = 1 := by omega
      have h1 : (((coreDeg2Neighbors G w).card : ℝ) / 2 + ((coreHubNeighbors G w).card : ℝ) / 3) / d_r = 5 / 18 := by
        dsimp only [d_r]; rw [hr_eq1, hkh, hd3]; norm_num
      linarith
    have hmono := Real.sqrt_le_sqrt (by
      linarith [Real.sqrt_le_sqrt (by linarith : 2 * hubCoreParam G w ≤ 2 * (5 / 18 : ℝ))] :
      (1 + 1 / (3 : ℝ)) / 2 + hubCoreParam G w + Real.sqrt (2 * hubCoreParam G w) ≤
        (1 + 1 / (3 : ℝ)) / 2 + 5 / 18 + Real.sqrt (2 * (5 / 18 : ℝ)))
    linarith [hub_d3_121_lt]
  · -- d = 3, (1, 2, 2)
    intro hd3 hp_eq1 hk_eq2 hr_eq2
    have hex := blockDelta_hubBlock_eq G hw; dsimp only at hex
    rw [hex, if_pos hp1, hs0, hd3, hp_eq1]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_div, add_zero, zero_add,
      mul_zero, Real.sqrt_zero]
    have hc13 : hubCoreParam G w ≤ 1 / 3 := by
      have hkh : (coreHubNeighbors G w).card = 0 := by omega
      have h1 : (((coreDeg2Neighbors G w).card : ℝ) / 2 + ((coreHubNeighbors G w).card : ℝ) / 3) / d_r = 1 / 3 := by
        dsimp only [d_r]; rw [hr_eq2, hkh, hd3]; norm_num
      linarith
    have hmono := Real.sqrt_le_sqrt (by
      linarith [Real.sqrt_le_sqrt (by linarith : 2 * hubCoreParam G w ≤ 2 * (1 / 3 : ℝ))] :
      (1 + 1 / (3 : ℝ)) / 2 + hubCoreParam G w + Real.sqrt (2 * hubCoreParam G w) ≤
        (1 + 1 / (3 : ℝ)) / 2 + 1 / 3 + Real.sqrt (2 * (1 / 3 : ℝ)))
    linarith [hub_d3_122_lt]
  · -- d = 3, (2, 1, 1)
    intro hd3 hp_eq2 hk_eq1 hr_eq1
    have hex := blockDelta_hubBlock_eq G hw; dsimp only at hex
    rw [hex, if_pos hp1, hs0, hd3, hp_eq2]
    simp only [Nat.cast_zero, Nat.cast_ofNat, zero_div, add_zero, zero_add,
      mul_zero, Real.sqrt_zero]
    have hc16 : hubCoreParam G w ≤ 1 / 6 := by
      have hkh : (coreHubNeighbors G w).card = 0 := by omega
      have h1 : (((coreDeg2Neighbors G w).card : ℝ) / 2 + ((coreHubNeighbors G w).card : ℝ) / 3) / d_r = 1 / 6 := by
        dsimp only [d_r]; rw [hr_eq1, hkh, hd3]; norm_num
      linarith
    have hmono := Real.sqrt_le_sqrt (by
      linarith [Real.sqrt_le_sqrt (by linarith : 2 * hubCoreParam G w ≤ 2 * (1 / 6 : ℝ))] :
      (1 + 2 / (3 : ℝ)) / 2 + hubCoreParam G w + Real.sqrt (2 * hubCoreParam G w) ≤
        (1 + 2 / (3 : ℝ)) / 2 + 1 / 6 + Real.sqrt (2 * (1 / 6 : ℝ)))
    linarith [hub_d3_211_lt]

end Lemma31

/-! ## 3. Lemma 3.2: Four-Blocks, Internal Paths, Cycle-Ears, Pendant Paths, and Tail $T_5$ -/

section Lemma32

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An interior degree-$2$ vertex whose two neighbors both have degree $2$ has $\Delta(\{v\}) = 0$. -/
lemma blockDelta_singleton_interior {v a b : V} (hdv : G.degree v = 2)
    (hnb : G.neighborFinset v = {a, b}) (hne : a ≠ b) (hda : G.degree a = 2) (hdb : G.degree b = 2) :
    blockDelta G {v} = 0 := by
  unfold blockDelta
  rw [blockPhi_singleton, randicMatrix_sq_diag, hnb, Finset.sum_pair hne, hdv, hda, hdb,
    Finset.card_singleton]
  have h12 : (1 / (2 : ℝ)) * (1 / 2 + 1 / 2) = 1 / 2 := by norm_num
  push_cast
  rw [h12, Real.sqrt_div (by norm_num), Real.sqrt_one]; ring

/-- A degree-$2$ endpoint vertex with neighbors of degrees $d$ and $2$ has $\Delta(\{v\}) = e_1(d)$. -/
lemma blockDelta_singleton_endpoint {v a b : V} (hdv : G.degree v = 2)
    (hnb : G.neighborFinset v = {a, b}) (hne : a ≠ b) (hdb : G.degree b = 2) :
    blockDelta G {v} = e1Excess (G.degree a) := by
  unfold blockDelta e1Excess
  rw [blockPhi_singleton, randicMatrix_sq_diag, hnb, Finset.sum_pair hne, hdv, hdb,
    Finset.card_singleton]
  push_cast
  have harg : (1 / (2 : ℝ)) * (1 / (G.degree a : ℝ) + 1 / 2) = 1 / 4 + 1 / (2 * (G.degree a : ℝ)) := by
    ring
  rw [harg]

/-- Distance-$2$ pair of interior degree-$2$ vertices with unique degree-$2$ common neighbor
    has $\Delta(\{u, v\}) = -Q / 2$. -/
lemma blockDelta_dist2_pair {u m v : V} (hne : u ≠ v)
    (hdu : G.degree u = 2) (hdm : G.degree m = 2) (hdv : G.degree v = 2)
    (hru : ((randicMatrix G) ^ 2) u u = 1 / 2) (hrv : ((randicMatrix G) ^ 2) v v = 1 / 2)
    (hinter : G.neighborFinset u ∩ G.neighborFinset v = {m}) :
    blockDelta G {u, v} = -(fourBlockQ / 2) := by
  unfold blockDelta fourBlockQ
  rw [blockPhi_pair G hne, hru, hrv, randicMatrix_sq_of_unique_common G hinter, hdu, hdm, hdv,
    Finset.card_pair hne]
  have hsq4 : Real.sqrt ((2 : ℝ) * 2) = 2 := by rw [← sq, Real.sqrt_sq (by norm_num)]
  push_cast
  rw [hsq4]
  have hdet : (1 / 2 : ℝ) * (1 / 2) - (1 / (2 * 2)) ^ 2 = 3 / 16 := by norm_num
  rw [hdet, Real.sqrt_div (by norm_num), (by norm_num : Real.sqrt 16 = (4 : ℝ))]
  have houter : Real.sqrt (1 / 2 + 1 / 2 + 2 * (Real.sqrt 3 / 4)) = (1 + Real.sqrt 3) / 2 := by
    have hsq : ((1 + Real.sqrt 3) / 2) ^ 2 = 1 / 2 + 1 / 2 + 2 * (Real.sqrt 3 / 4) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  rw [houter]
  have h2div : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff (by positivity : (Real.sqrt 2 : ℝ) ≠ 0)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h2div]; ring

/-- **Lemma 3.2(i)**: Four consecutive interior degree-$2$ vertices split into two distance-$2$ pairs
    with combined excess $\le -Q < -0.096376$. -/
lemma blockDelta_fourBlock {v₁ v₂ v₃ v₄ : V}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (hd1 : G.degree v₁ = 2) (hd2 : G.degree v₂ = 2) (hd3 : G.degree v₃ = 2) (hd4 : G.degree v₄ = 2)
    (hr1 : ((randicMatrix G) ^ 2) v₁ v₁ = 1 / 2) (hr2 : ((randicMatrix G) ^ 2) v₂ v₂ = 1 / 2)
    (hr3 : ((randicMatrix G) ^ 2) v₃ v₃ = 1 / 2) (hr4 : ((randicMatrix G) ^ 2) v₄ v₄ = 1 / 2)
    (hi13 : G.neighborFinset v₁ ∩ G.neighborFinset v₃ = {v₂})
    (hi24 : G.neighborFinset v₂ ∩ G.neighborFinset v₄ = {v₃}) :
    blockDelta G ({v₁, v₂, v₃, v₄} : Finset V) ≤ -fourBlockQ := by
  have hunion : ({v₁, v₂, v₃, v₄} : Finset V) = ({v₁, v₃} : Finset V) ∪ ({v₂, v₄} : Finset V) := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hdisj : Disjoint ({v₁, v₃} : Finset V) ({v₂, v₄} : Finset V) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact h12 h
    · exact h14 h
    · exact h23 h.symm
    · exact h34 h
  rw [hunion]
  calc blockDelta G ({v₁, v₃} ∪ {v₂, v₄})
      ≤ blockDelta G {v₁, v₃} + blockDelta G {v₂, v₄} := blockDelta_union_le G hdisj
    _ = -(fourBlockQ / 2) + -(fourBlockQ / 2) := by
        rw [blockDelta_dist2_pair G h13 hd1 hd2 hd3 hr1 hr3 hi13,
          blockDelta_dist2_pair G h24 hd2 hd3 hd4 hr2 hr4 hi24]
    _ = -fourBlockQ := by ring

/-- Generic interior degree-$2$ segment sub-partition bound:
    a segment `g 0, ..., g (t - 1)` of interior degree-$2$ vertices along a chain satisfies
    $\Delta \le -Q \lfloor t / 4 \rfloor$. -/
lemma blockDelta_interior_segment (t : ℕ) (g : ℕ → V)
    (hinj : ∀ a b, a < t → b < t → g a = g b → a = b)
    (hdeg : ∀ i < t, G.degree (g i) = 2)
    (hdiag : ∀ i < t, ((randicMatrix G) ^ 2) (g i) (g i) = 1 / 2)
    (hinter : ∀ i, i + 2 < t → G.neighborFinset (g i) ∩ G.neighborFinset (g (i + 2)) = {g (i + 1)}) :
    blockDelta G ((Finset.range t).image g) ≤ -(fourBlockQ * ((t / 4 : ℕ) : ℝ)) := by
  induction t using Nat.strong_induction_on generalizing g with
  | h t ih =>
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Finset.range_zero, Finset.image_empty, Nat.zero_div, Nat.cast_zero, mul_zero, neg_zero]
      unfold blockDelta blockPhi
      simp only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, Matrix.trace]
      exact le_of_eq (Finset.sum_eq_zero fun x _ => absurd x.2 (Finset.not_mem_empty _))
    · by_cases ht4 : t < 4
      · have hdiv0 : t / 4 = 0 := Nat.div_eq_of_lt ht4
        rw [hdiv0, Nat.cast_zero, mul_zero, neg_zero]
        -- Partition into singletons `{g i}`, each with `blockDelta = 0`!
        have hpart : ∀ v ∈ (Finset.range t).image g,
            ∃! i, i ∈ Finset.range t ∧ v ∈ ({g i} : Finset V) := by
          intro v hv
          rw [Finset.mem_image] at hv
          obtain ⟨i, hi, rfl⟩ := hv
          refine ⟨i, ⟨hi, Finset.mem_singleton_self _⟩, fun j ⟨hj, hvj⟩ => ?_⟩
          rw [Finset.mem_singleton] at hvj
          exact hinj j i (Finset.mem_range.mp hj) (Finset.mem_range.mp hi) hvj.symm
        have hsub : ∀ i ∈ Finset.range t, ({g i} : Finset V) ⊆ (Finset.range t).image g :=
          fun i hi => Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem g hi)
        calc blockDelta G ((Finset.range t).image g)
            ≤ ∑ i ∈ Finset.range t, blockDelta G {g i} :=
              blockDelta_le_sum_subpartition G _ (Finset.range t) (fun i => {g i}) hsub hpart
          _ = ∑ _i ∈ Finset.range t, (0 : ℝ) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              unfold blockDelta
              rw [blockPhi_singleton, hdiag i (Finset.mem_range.mp hi), Finset.card_singleton]
              push_cast; rw [Real.sqrt_div (by norm_num), Real.sqrt_one]; ring
          _ = 0 := by simp
      · -- t ≥ 4: peel off `{g 0, g 1, g 2, g 3}` and recurse on `g (· + 4)` of length `t - 4`!
        have ht_ge4 : 4 ≤ t := by omega
        let F4 : Finset V := {g 0, g 1, g 2, g 3}
        let R : Finset V := (Finset.range (t - 4)).image (fun k => g (k + 4))
        have hunion : (Finset.range t).image g = F4 ∪ R := by
          ext v; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, F4, R]
          constructor
          · rintro ⟨i, hi, rfl⟩
            by_cases h0 : i = 0; · exact Or.inl (Or.inl (by rw [h0]))
            by_cases h1 : i = 1; · exact Or.inl (Or.inr (Or.inl (by rw [h1])))
            by_cases h2 : i = 2; · exact Or.inl (Or.inr (Or.inr (Or.inl (by rw [h2]))))
            by_cases h3 : i = 3; · exact Or.inl (Or.inr (Or.inr (Or.inr (by rw [h3]))))
            exact Or.inr ⟨i - 4, by omega, by congr 1; omega⟩
          · rintro ((rfl | rfl | rfl | rfl) | ⟨k, hk, rfl⟩)
            · exact ⟨0, by omega, rfl⟩
            · exact ⟨1, by omega, rfl⟩
            · exact ⟨2, by omega, rfl⟩
            · exact ⟨3, by omega, rfl⟩
            · exact ⟨k + 4, by omega, rfl⟩
        have hdisj : Disjoint F4 R := by
          rw [Finset.disjoint_left]; intro v hv1 hv2
          simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hv1
          rw [Finset.mem_image] at hv2
          obtain ⟨k, hk, rfl⟩ := hv2
          rw [Finset.mem_range] at hk
          rcases hv1 with h | h | h | h
          · have := hinj (k + 4) 0 (by omega) (by omega) h; omega
          · have := hinj (k + 4) 1 (by omega) (by omega) h; omega
          · have := hinj (k + 4) 2 (by omega) (by omega) h; omega
          · have := hinj (k + 4) 3 (by omega) (by omega) h; omega
        have hF4 : blockDelta G F4 ≤ -fourBlockQ :=
          blockDelta_fourBlock G
            (fun h => by have := hinj 0 1 (by omega) (by omega) h; omega)
            (fun h => by have := hinj 0 2 (by omega) (by omega) h; omega)
            (fun h => by have := hinj 0 3 (by omega) (by omega) h; omega)
            (fun h => by have := hinj 1 2 (by omega) (by omega) h; omega)
            (fun h => by have := hinj 1 3 (by omega) (by omega) h; omega)
            (fun h => by have := hinj 2 3 (by omega) (by omega) h; omega)
            (hdeg 0 (by omega)) (hdeg 1 (by omega)) (hdeg 2 (by omega)) (hdeg 3 (by omega))
            (hdiag 0 (by omega)) (hdiag 1 (by omega)) (hdiag 2 (by omega)) (hdiag 3 (by omega))
            (hinter 0 (by omega)) (hinter 1 (by omega))
        have hR : blockDelta G R ≤ -(fourBlockQ * (((t - 4) / 4 : ℕ) : ℝ)) :=
          ih (t - 4) (by omega) (fun k => g (k + 4))
            (fun a b ha hb h => by have := hinj (a + 4) (b + 4) (by omega) (by omega) h; omega)
            (fun i hi => hdeg (i + 4) (by omega))
            (fun i hi => hdiag (i + 4) (by omega))
            (fun i hi => by
              have := hinter (i + 4) (by omega)
              simpa [add_assoc] using this)
        have hdiv : (t / 4 : ℕ) = (t - 4) / 4 + 1 := by omega
        rw [hunion, hdiv, Nat.cast_add, Nat.cast_one]
        linarith [blockDelta_union_le G hdisj]

/-- Helper: neighbors of a degree-$2$ chain vertex `f k` (`1 ≤ k < chainStop G w u`). -/
lemma chain_neighborFinset_eq {w u : V} (hst : (w, u) ∈ stubFinset G)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < chainStop G w u) :
    G.neighborFinset (deg2Seq G w u k) =
      {deg2Seq G w u (k - 1), deg2Seq G w u (k + 1)} := by
  have ⟨_, hadj, _, _⟩ := stub_adj_and_deg G hst
  have ⟨_, _, _, hdeg_mid⟩ := chainStop_spec G hst
  have hprops := deg2Seq_adj_and_ne G hadj (chainStop G w u - 1) (fun t h1 h2 => hdeg_mid t h1 (by omega))
  have hadj1 : G.Adj (deg2Seq G w u k) (deg2Seq G w u (k - 1)) := by
    have := hprops.1 (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk1] at this; exact this.symm
  have hadj2 : G.Adj (deg2Seq G w u k) (deg2Seq G w u (k + 1)) := hprops.1 k (by omega)
  have hne : deg2Seq G w u (k + 1) ≠ deg2Seq G w u (k - 1) := hprops.2 k hk1 (by omega)
  exact neighborFinset_eq_pair_of_degree_eq_two G (hdeg_mid k hk1 hkm) hadj1 hadj2 hne.symm

/-- **Lemma 3.2(ii) (Internal path)**: Every internal path $P_L^{\mathrm{int}}$ ($L \ge 1$) between hubs
    $w, w' \in V_{\ge 3}$ satisfies $\Delta(P_L^{\mathrm{int}}) < -0.123218$ (and $\le e_1(d_w) + e_1(d_{w'}) - Q\lfloor(L-2)/4\rfloor$ for $L \ge 2$). -/
theorem blockDelta_internalPath_lt (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {w u : V} (hst : (w, u) ∈ stubFinset G) (hkind : stubKind G w u = ChainKind.internalPath) :
    let m := chainStop G w u
    let w' := deg2Seq G w u m
    let L := chainLen G w u
    (L = 1 → blockDelta G (chainVertices G w u) ≤ 1 / Real.sqrt 3 - 1 / Real.sqrt 2) ∧
    (2 ≤ L → blockDelta G (chainVertices G w u) ≤
      e1Excess (G.degree w) + e1Excess (G.degree w') - fourBlockQ * (((L - 2) / 4 : ℕ) : ℝ)) ∧
    blockDelta G (chainVertices G w u) < -0.123218 := by
  have ⟨hdw, hadj, _, _⟩ := stub_adj_and_deg G hst
  have ⟨hm2, _, _, hdeg_mid⟩ := chainStop_spec G hst
  have hinv := chain_invariants G hconn hn hst
  have hkc := hinv.2.2.2.2.2.2
  rw [hkind] at hkc
  rcases hkc with ⟨hL1, hLm, hw'_hub, hw'_ne, hadj_end, hdL⟩
  have hdw' : 3 ≤ G.degree (deg2Seq G w u (chainStop G w u)) := (mem_hubFinset_iff G _).mp hw'_hub
  set m := chainStop G w u
  set w' := deg2Seq G w u m
  set L := chainLen G w u
  set f := deg2Seq G w u
  have hL1_bound : L = 1 → blockDelta G (chainVertices G w u) ≤ 1 / Real.sqrt 3 - 1 / Real.sqrt 2 := by
    intro hL_eq
    have hm_eq2 : m = 2 := by omega
    have hset : chainVertices G w u = {f 1} := by
      unfold chainVertices
      change (Finset.range L).image (chainVertex G w u) = {f 1}
      rw [hL_eq]; simp [chainVertex, f]
    rw [hset]
    unfold blockDelta
    have hnb1 := chain_neighborFinset_eq G hst (le_refl 1) (by omega)
    have hne02 : deg2Seq G w u (1 - 1) ≠ deg2Seq G w u (1 + 1) := by
      simpa [f, w', hm_eq2] using hw'_ne.symm
    rw [blockPhi_singleton, randicMatrix_sq_diag, hnb1, Finset.sum_pair hne02,
      hdeg_mid 1 (le_refl 1) (by omega), Finset.card_singleton]
    push_cast
    have hdw_r : (3 : ℝ) ≤ (G.degree w : ℝ) := by exact_mod_cast hdw
    have hdw'_r : (3 : ℝ) ≤ (G.degree w' : ℝ) := by exact_mod_cast hdw'
    have h1 : 1 / (G.degree w : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hdw_r
    have h2 : 1 / (G.degree w' : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hdw'_r
    have harg : (1 / (2 : ℝ)) * (1 / (G.degree (f 0) : ℝ) + 1 / (G.degree (f 2) : ℝ)) ≤ 1 / 3 := by
      have hf0 : f 0 = w := rfl
      have hf2 : f 2 = w' := by dsimp only [w', f]; rw [hm_eq2]
      rw [hf0, hf2]; linarith
    have hsq : Real.sqrt ((1 / (2 : ℝ)) * (1 / (G.degree (f 0) : ℝ) + 1 / (G.degree (f 2) : ℝ))) ≤
        1 / Real.sqrt 3 := by
      have h13 : (1 : ℝ) / Real.sqrt 3 = Real.sqrt (1 / 3) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [h13]
      exact Real.sqrt_le_sqrt harg
    linarith
  have hL2_bound : 2 ≤ L → blockDelta G (chainVertices G w u) ≤
      e1Excess (G.degree w) + e1Excess (G.degree w') - fourBlockQ * (((L - 2) / 4 : ℕ) : ℝ) := by
    intro hL2
    let S_int : Finset V := (Finset.range (L - 2)).image (fun k => f (k + 2))
    have hsplit : chainVertices G w u = ({f 1} : Finset V) ∪ ({f L} ∪ S_int) := by
      ext v; simp only [chainVertices, Finset.mem_image, Finset.mem_range, Finset.mem_union,
        Finset.mem_singleton, chainVertex, S_int, f]
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases hi0 : i = 0
        · exact Or.inl (by rw [hi0])
        · by_cases hiL : i + 1 = L
          · exact Or.inr (Or.inl (by rw [hiL]))
          · exact Or.inr (Or.inr ⟨i - 1, by omega, by congr 1; omega⟩)
      · rintro (rfl | rfl | ⟨k, hk, rfl⟩)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨L - 1, by omega, by congr 1; omega⟩
        · exact ⟨k + 1, by omega, rfl⟩
    have hd1 : Disjoint ({f 1} : Finset V) ({f L} ∪ S_int) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
      rintro (heq | ⟨k, hk, heq⟩)
      · have := hinv.2.2.1 0 (L - 1) (by omega) (by omega) (by simpa [Nat.sub_add_cancel hL1] using heq)
        omega
      · rw [Finset.mem_range] at hk
        have := hinv.2.2.1 (k + 1) 0 (by omega) (by omega) (by simpa using heq)
        omega
    have hd2 : Disjoint ({f L} : Finset V) S_int := by
      rw [Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨k, hk, heq⟩
      rw [Finset.mem_range] at hk
      have := hinv.2.2.1 (k + 1) (L - 1) (by omega) (by omega) (by simpa [Nat.sub_add_cancel hL1] using heq)
      omega
    have h_end1 : blockDelta G {f 1} = e1Excess (G.degree w) := by
      apply blockDelta_singleton_endpoint G (hdeg_mid 1 (le_refl 1) (by omega))
        (chain_neighborFinset_eq G hst (le_refl 1) (by omega))
        (fun h => hinv.2.2.2.1 1 (by omega) h.symm)
        (hdeg_mid 2 (by omega) (by omega))
    have h_end2 : blockDelta G {f L} = e1Excess (G.degree w') := by
      have hnbL := chain_neighborFinset_eq G hst (by omega : 1 ≤ L) (by omega)
      have hnbL' : G.neighborFinset (f L) = {w', f (L - 1)} := by
        rw [hnbL]; dsimp only [w', f]; rw [show L + 1 = m by omega]; exact Finset.pair_comm _ _
      have hne_end : w' ≠ f (L - 1) := fun h => by
        have := hdeg_mid (L - 1) (by omega) (by omega)
        rw [← h] at this; omega
      exact blockDelta_singleton_endpoint G hdL hnbL' hne_end (hdeg_mid (L - 1) (by omega) (by omega))
    have h_int : blockDelta G S_int ≤ -(fourBlockQ * (((L - 2) / 4 : ℕ) : ℝ)) := by
      apply blockDelta_interior_segment G (L - 2) (fun k => f (k + 2))
      · intro a b ha hb h
        have := hinv.2.2.1 (a + 1) (b + 1) (by omega) (by omega) (by simpa using h)
        omega
      · intro i hi; exact hdeg_mid (i + 2) (by omega) (by omega)
      · intro i hi
        have hnb := chain_neighborFinset_eq G hst (by omega : 1 ≤ i + 2) (by omega)
        have hnb' : G.neighborFinset (f (i + 2)) = {f (i + 1), f (i + 3)} := by
          have h1 : i + 2 - 1 = i + 1 := by omega
          have h2 : i + 2 + 1 = i + 3 := by omega
          rwa [h1, h2] at hnb
        have hne : f (i + 1) ≠ f (i + 3) := fun h => by
          have := hinv.2.2.1 i (i + 2) (by omega) (by omega) (by simpa using h); omega
        rw [randicMatrix_sq_diag, hnb', Finset.sum_pair hne,
          hdeg_mid (i + 2) (by omega) (by omega),
          hdeg_mid (i + 1) (by omega) (by omega),
          hdeg_mid (i + 3) (by omega) (by omega)]
        norm_num
      · intro i hi
        have hnb1 := chain_neighborFinset_eq G hst (by omega : 1 ≤ i + 2) (by omega)
        have hnb2 := chain_neighborFinset_eq G hst (by omega : 1 ≤ i + 4) (by omega)
        rw [hnb1, hnb2]
        have h1 : i + 2 - 1 = i + 1 := by omega
        have h2 : i + 2 + 1 = i + 3 := by omega
        have h3 : i + 4 - 1 = i + 3 := by omega
        have h4 : i + 4 + 1 = i + 5 := by omega
        rw [h1, h2, h3, h4]
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hright | hright⟩
          · exfalso; have := hinv.2.2.1 i (i + 2) (by omega) (by omega) (by simpa using hright); omega
          · exfalso; have := hinv.2.2.1 i (i + 4) (by omega) (by omega) (by simpa using hright); omega
          · rfl
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
    calc blockDelta G (chainVertices G w u)
        ≤ blockDelta G {f 1} + blockDelta G ({f L} ∪ S_int) := by
          rw [hsplit]; exact blockDelta_union_le G hd1
      _ ≤ blockDelta G {f 1} + (blockDelta G {f L} + blockDelta G S_int) := by
          linarith [blockDelta_union_le G hd2]
      _ ≤ e1Excess (G.degree w) + e1Excess (G.degree w') - fourBlockQ * (((L - 2) / 4 : ℕ) : ℝ) := by
          rw [h_end1, h_end2]; linarith
  refine ⟨hL1_bound, hL2_bound, ?_⟩
  by_cases hL_eq1 : L = 1
  · linarith [hL1_bound hL_eq1, inv_sqrt3_sub_inv_sqrt2_lt]
  · have hL2 : 2 ≤ L := by omega
    have hq_nn : 0 ≤ fourBlockQ * (((L - 2) / 4 : ℕ) : ℝ) :=
      mul_nonneg (by linarith [fourBlockQ_gt]) (by positivity)
    have he1 := (e1Excess_anti (by omega : 1 ≤ 3) hdw).trans_lt e1Excess_three_lt
    have he2 := (e1Excess_anti (by omega : 1 ≤ 3) hdw').trans_lt e1Excess_three_lt
    linarith [hL2_bound hL2]

/-- **Lemma 3.2(ii) (Cycle-ear)**: Every cycle-ear $P_M^{\mathrm{cyc}}$ ($M \ge 2$) at hub $w \in V_{\ge 3}$
    satisfies $\Delta(P_M^{\mathrm{cyc}}) \le 2 e_1(d_w) - Q\lfloor(M-2)/4\rfloor < -0.123218$. -/
theorem blockDelta_cycleEar_lt (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {w u : V} (hst : (w, u) ∈ stubFinset G) (hkind : stubKind G w u = ChainKind.cycleEar) :
    let M := chainLen G w u
    blockDelta G (chainVertices G w u) ≤
      2 * e1Excess (G.degree w) - fourBlockQ * (((M - 2) / 4 : ℕ) : ℝ) ∧
    blockDelta G (chainVertices G w u) < -0.123218 := by
  have ⟨hdw, _, _, _⟩ := stub_adj_and_deg G hst
  have ⟨_, _, _, hdeg_mid⟩ := chainStop_spec G hst
  have hinv := chain_invariants G hconn hn hst
  have hkc := hinv.2.2.2.2.2.2
  rw [hkind] at hkc
  rcases hkc with ⟨hM2, hMm, hfm_w, _, hdM, _⟩
  set m := chainStop G w u
  set M := chainLen G w u
  set f := deg2Seq G w u
  let S_int : Finset V := (Finset.range (M - 2)).image (fun k => f (k + 2))
  have hsplit : chainVertices G w u = ({f 1} : Finset V) ∪ ({f M} ∪ S_int) := by
    ext v; simp only [chainVertices, Finset.mem_image, Finset.mem_range, Finset.mem_union,
      Finset.mem_singleton, chainVertex, S_int, f]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hi0 : i = 0
      · exact Or.inl (by rw [hi0])
      · by_cases hiM : i + 1 = M
        · exact Or.inr (Or.inl (by rw [hiM]))
        · exact Or.inr (Or.inr ⟨i - 1, by omega, by congr 1; omega⟩)
    · rintro (rfl | rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨M - 1, by omega, by congr 1; omega⟩
      · exact ⟨k + 1, by omega, rfl⟩
  have hd1 : Disjoint ({f 1} : Finset V) ({f M} ∪ S_int) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    rintro (heq | ⟨k, hk, heq⟩)
    · have := hinv.2.2.1 0 (M - 1) (by omega) (by omega) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ M)] using heq)
      omega
    · rw [Finset.mem_range] at hk
      have := hinv.2.2.1 (k + 1) 0 (by omega) (by omega) (by simpa using heq)
      omega
  have hd2 : Disjoint ({f M} : Finset V) S_int := by
    rw [Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨k, hk, heq⟩
    rw [Finset.mem_range] at hk
    have := hinv.2.2.1 (k + 1) (M - 1) (by omega) (by omega) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ M)] using heq)
    omega
  have h_end1 : blockDelta G {f 1} = e1Excess (G.degree w) :=
    blockDelta_singleton_endpoint G (hdeg_mid 1 (le_refl 1) (by omega))
      (chain_neighborFinset_eq G hst (le_refl 1) (by omega))
      (fun h => hinv.2.2.2.1 1 (by omega) h.symm)
      (hdeg_mid 2 (by omega) (by omega))
  have h_end2 : blockDelta G {f M} = e1Excess (G.degree w) := by
    have hnbM := chain_neighborFinset_eq G hst (by omega : 1 ≤ M) (by omega)
    have hnbM' : G.neighborFinset (f M) = {w, f (M - 1)} := by
      change G.neighborFinset (f M) = {f (M - 1), f (M + 1)} at hnbM
      rw [hnbM, show M + 1 = m by omega, hfm_w]; exact Finset.pair_comm _ _
    have hne_end : w ≠ f (M - 1) := fun h => hinv.2.2.2.1 (M - 2) (by omega) (by
      have hidx : M - 2 + 1 = M - 1 := by omega
      rw [hidx]; exact h.symm)
    exact blockDelta_singleton_endpoint G hdM hnbM' hne_end (hdeg_mid (M - 1) (by omega) (by omega))
  have h_int : blockDelta G S_int ≤ -(fourBlockQ * (((M - 2) / 4 : ℕ) : ℝ)) := by
    apply blockDelta_interior_segment G (M - 2) (fun k => f (k + 2))
    · intro a b ha hb h
      have := hinv.2.2.1 (a + 1) (b + 1) (by omega) (by omega) (by simpa using h)
      omega
    · intro i hi; exact hdeg_mid (i + 2) (by omega) (by omega)
    · intro i hi
      have hnb := chain_neighborFinset_eq G hst (by omega : 1 ≤ i + 2) (by omega)
      have hnb' : G.neighborFinset (f (i + 2)) = {f (i + 1), f (i + 3)} := by
        have h1 : i + 2 - 1 = i + 1 := by omega
        have h2 : i + 2 + 1 = i + 3 := by omega
        rwa [h1, h2] at hnb
      have hne : f (i + 1) ≠ f (i + 3) := fun h => by
        have := hinv.2.2.1 i (i + 2) (by omega) (by omega) (by simpa using h); omega
      rw [randicMatrix_sq_diag, hnb', Finset.sum_pair hne,
        hdeg_mid (i + 2) (by omega) (by omega),
        hdeg_mid (i + 1) (by omega) (by omega),
        hdeg_mid (i + 3) (by omega) (by omega)]
      norm_num
    · intro i hi
      have hnb1 := chain_neighborFinset_eq G hst (by omega : 1 ≤ i + 2) (by omega)
      have hnb2 := chain_neighborFinset_eq G hst (by omega : 1 ≤ i + 4) (by omega)
      rw [hnb1, hnb2]
      have h1 : i + 2 - 1 = i + 1 := by omega
      have h2 : i + 2 + 1 = i + 3 := by omega
      have h3 : i + 4 - 1 = i + 3 := by omega
      have h4 : i + 4 + 1 = i + 5 := by omega
      rw [h1, h2, h3, h4]
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hright | hright⟩
        · exfalso; have := hinv.2.2.1 i (i + 2) (by omega) (by omega) (by simpa using hright); omega
        · exfalso; have := hinv.2.2.1 i (i + 4) (by omega) (by omega) (by simpa using hright); omega
        · rfl
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
  have hmain : blockDelta G (chainVertices G w u) ≤
      2 * e1Excess (G.degree w) - fourBlockQ * (((M - 2) / 4 : ℕ) : ℝ) := by
    calc blockDelta G (chainVertices G w u)
        ≤ blockDelta G {f 1} + blockDelta G ({f M} ∪ S_int) := by
          rw [hsplit]; exact blockDelta_union_le G hd1
      _ ≤ blockDelta G {f 1} + (blockDelta G {f M} + blockDelta G S_int) := by
          linarith [blockDelta_union_le G hd2]
      _ ≤ 2 * e1Excess (G.degree w) - fourBlockQ * (((M - 2) / 4 : ℕ) : ℝ) := by
          rw [h_end1, h_end2]; linarith
  have hq_nn : 0 ≤ fourBlockQ * (((M - 2) / 4 : ℕ) : ℝ) :=
    mul_nonneg (by linarith [fourBlockQ_gt]) (by positivity)
  have he1 := (e1Excess_anti (by omega : 1 ≤ 3) hdw).trans_lt e1Excess_three_lt
  exact ⟨hmain, by linarith⟩

/-- Auxiliary $3 \times 3$ matrix $O_3(a)$ from Lemma 3.2(iii). -/
noncomputable def o3Matrix (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![a, 1 / 4, 0],
      ![1 / 4, 1 / 2, 1 / (2 * Real.sqrt 2)],
      ![0, 1 / (2 * Real.sqrt 2), 1 / 2]]

/-- For $a \ge 1/4$, $O_3(a)$ is positive semidefinite. -/
lemma o3Matrix_posSemidef {a : ℝ} (ha : 1 / 4 ≤ a) : (o3Matrix a).PosSemidef := by
  refine ⟨isHermitian_real_iff.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl), fun x => ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, RCLike.star_def,
    conj_trivial, o3Matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, zero_mul,
    mul_zero, add_zero, zero_add]
  have hsq2 : (1 / (2 * Real.sqrt 2)) ^ 2 = (1 / 8 : ℝ) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hid : x 0 * (a * x 0 + 1 / 4 * x 1) +
      x 1 * (1 / 4 * x 0 + 1 / 2 * x 1 + 1 / (2 * Real.sqrt 2) * x 2) +
      x 2 * (1 / (2 * Real.sqrt 2) * x 1 + 1 / 2 * x 2) =
      (a - 1 / 4) * (x 0) ^ 2 + (1 / 2 * x 0 + 1 / 2 * x 1) ^ 2 +
      (1 / 2 * x 1 + 1 / Real.sqrt 2 * x 2) ^ 2 := by
    have hs : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hmul : (1 / 2 : ℝ) * (1 / Real.sqrt 2) = 1 / (2 * Real.sqrt 2) := by ring
    linear_combination -(x 2) ^ 2 * hs - 2 * x 1 * x 2 * hmul
  rw [hid]
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)

/-- Exact trace-sqrt of $O_3(1/2)$ via `trace_psdSqrt_fin3_of_eigenvalue_one`:
    $\operatorname{tr}(O_3(1/2)^{1/2}) = \frac{1 + \sqrt{3}}{\sqrt{2}}$. -/
lemma trace_psdSqrt_o3_half :
    Matrix.trace (o3Matrix_posSemidef (a := 1 / 2) (by norm_num)).sqrt =
      (1 + Real.sqrt 3) / Real.sqrt 2 := by
  let M := o3Matrix (1 / 2)
  have hM := o3Matrix_posSemidef (a := 1 / 2) (by norm_num)
  let E : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • M
  have hE : E.PosSemidef := posSemidef_smul hM (by norm_num : (0 : ℝ) ≤ 2)
  let u : Fin 3 → ℝ := ![-Real.sqrt 2, 0, 1]
  have hu_nz : u ≠ 0 := by
    intro h0; have := congr_fun h0 2; simp [u] at this
  have hu_eig : E *ᵥ u = u := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i
    · change E 0 0 * u 0 + E 0 1 * u 1 + E 0 2 * u 2 = u 0
      simp [E, M, o3Matrix, u]
    · change E 1 0 * u 0 + E 1 1 * u 1 + E 1 2 * u 2 = u 1
      simp only [E, M, o3Matrix, u, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Matrix.cons_val_fin_one]
      have hcancel : 2 * (1 / (2 * Real.sqrt 2)) = Real.sqrt 2 / 2 := by
        have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
        field_simp [hpos]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    · change E 2 0 * u 0 + E 2 1 * u 1 + E 2 2 * u 2 = u 2
      simp [E, M, o3Matrix, u]
  have htrE : Matrix.trace E = 3 := by
    simp [Matrix.trace, Fin.sum_univ_three, E, M, o3Matrix]; norm_num
  have hdetE : E.det = 1 / 4 := by
    rw [Matrix.det_fin_three]
    simp only [E, M, o3Matrix, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hsq : (2 * (1 / (2 * Real.sqrt 2))) * (2 * (1 / (2 * Real.sqrt 2))) = 1 / 2 := by
      have hpos : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linear_combination -1 * hsq
  have hE_sqrt := trace_psdSqrt_fin3_of_eigenvalue_one hE hu_nz hu_eig
  rw [htrE, hdetE, Real.sqrt_div (by norm_num), Real.sqrt_one,
    (by norm_num : Real.sqrt 4 = (2 : ℝ))] at hE_sqrt
  have hsqrt_scale : hE.sqrt = Real.sqrt 2 • hM.sqrt := by
    symm
    apply (posSemidef_smul hM.posSemidef_sqrt (Real.sqrt_nonneg 2)).eq_sqrt_of_sq_eq hE
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (by norm_num),
      hM.sqrt_mul_self]
  rw [hsqrt_scale, Matrix.trace_smul, smul_eq_mul] at hE_sqrt
  have h13 : (3 : ℝ) - 1 + 2 * (1 / 2) = 3 := by norm_num
  rw [h13] at hE_sqrt
  rw [eq_div_iff (by positivity : (Real.sqrt 2 : ℝ) ≠ 0)]
  linarith

/-- Polynomial upper bound certificate for $\operatorname{tr}(O_3(a)^{1/2})$ via `three_eigen_sum_lt_of_poly`. -/
lemma trace_psdSqrt_o3_lt_of_poly {a s₀ : ℝ} (ha : 1 / 4 ≤ a)
    (hs₀ : Real.sqrt (a + 1) < s₀)
    (hpoly : 4 * ((a + 1 / 16) + 2 * Real.sqrt (a / 8 - 1 / 32) * s₀) < (s₀ ^ 2 - (a + 1)) ^ 2) :
    Matrix.trace (o3Matrix_posSemidef ha).sqrt < s₀ := by
  let M := o3Matrix a
  have hM := o3Matrix_posSemidef ha
  rw [trace_psdSqrt_eq_sum_sqrt_eigenvalues hM, Fin.sum_univ_three]
  set l0 := hM.1.eigenvalues 0
  set l1 := hM.1.eigenvalues 1
  set l2 := hM.1.eigenvalues 2
  have hl0 : 0 ≤ l0 := hM.eigenvalues_nonneg 0
  have hl1 : 0 ≤ l1 := hM.eigenvalues_nonneg 1
  have hl2 : 0 ≤ l2 := hM.eigenvalues_nonneg 2
  have htr : l0 + l1 + l2 = a + 1 := by
    have h1 := trace_eq_sum_eigenvalues hM.1
    rw [Fin.sum_univ_three] at h1
    have h2 : Matrix.trace M = a + 1 := by
      simp [Matrix.trace, Fin.sum_univ_three, M, o3Matrix]; ring
    linarith
  have hdet : l0 * l1 * l2 = a / 8 - 1 / 32 := by
    have h1 := hM.1.det_eq_prod_eigenvalues
    rw [Fin.prod_univ_three] at h1
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    have h2 : M.det = a / 8 - 1 / 32 := by
      rw [Matrix.det_fin_three]
      simp only [M, o3Matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hsq : (1 / (2 * Real.sqrt 2)) * (1 / (2 * Real.sqrt 2)) = 1 / 8 := by
        rw [div_mul_div_comm, one_mul]
        have : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [this]
      linear_combination -a * hsq
    linarith
  have htr2 : l0 ^ 2 + l1 ^ 2 + l2 ^ 2 = a ^ 2 + 7 / 8 := by
    -- `tr(M^2) = ∑ l_i^2` via spectral theorem!
    have hspec : Matrix.trace (M * M) = l0 ^ 2 + l1 ^ 2 + l2 ^ 2 := by
      let U : Matrix (Fin 3) (Fin 3) ℝ := hM.1.eigenvectorUnitary
      have hU : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hM.1.eigenvectorUnitary.2
      have hM_eq : M = U * Matrix.diagonal hM.1.eigenvalues * star U := by
        simpa using hM.1.spectral_theorem
      have hMM : M * M = U * Matrix.diagonal (fun i => (hM.1.eigenvalues i) ^ 2) * star U := by
        calc M * M = U * (Matrix.diagonal hM.1.eigenvalues * (star U * U) *
              Matrix.diagonal hM.1.eigenvalues) * star U := by
              conv_lhs => rw [hM_eq]
              simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => (hM.1.eigenvalues i) ^ 2) * star U := by
              rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              congr 2; ext i; ring
      rw [hMM, Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal, Fin.sum_univ_three]
    have hcomp : Matrix.trace (M * M) = a ^ 2 + 7 / 8 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, M, o3Matrix,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hsq : (1 / (2 * Real.sqrt 2)) * (1 / (2 * Real.sqrt 2)) = 1 / 8 := by
        rw [div_mul_div_comm, one_mul]
        have : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [this]
      linear_combination 2 * hsq
    linarith
  have hS2 : l0 * l1 + l1 * l2 + l2 * l0 = a + 1 / 16 := by nlinarith
  apply three_eigen_sum_lt_of_poly (Real.sqrt_nonneg l0) (Real.sqrt_nonneg l1) (Real.sqrt_nonneg l2)
  · rwa [Real.sq_sqrt hl0, Real.sq_sqrt hl1, Real.sq_sqrt hl2, htr]
  · rw [Real.sq_sqrt hl0, Real.sq_sqrt hl1, Real.sq_sqrt hl2, htr, hS2]
    have hprod : Real.sqrt l0 * Real.sqrt l1 * Real.sqrt l2 = Real.sqrt (a / 8 - 1 / 32) := by
      rw [← Real.sqrt_mul hl0, ← Real.sqrt_mul (mul_nonneg hl0 hl1), hdet]
    rwa [hprod]

/-- Monotonicity of $\operatorname{tr}(O_3(a)^{1/2})$ in $a$: if $1/4 \le a_1 \le a_2$, then
    $\operatorname{tr}(O_3(a_1)^{1/2}) \le \operatorname{tr}(O_3(a_2)^{1/2})$. -/
lemma trace_psdSqrt_o3_mono {a₁ a₂ : ℝ} (ha₁ : 1 / 4 ≤ a₁) (hle : a₁ ≤ a₂) :
    Matrix.trace (o3Matrix_posSemidef ha₁).sqrt ≤
      Matrix.trace (o3Matrix_posSemidef (ha₁.trans hle)).sqrt := by
  apply trace_psdSqrt_mono
  have hdiff : o3Matrix a₂ - o3Matrix a₁ = Matrix.diagonal ![a₂ - a₁, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [o3Matrix]
  rw [hdiff]
  exact posSemidef_diagonal_real (fun i => by fin_cases i <;> simp; linarith)

/-- Helper: trace-sqrt of the $2 \times 2$ block `!![1/2, 1/4; 1/4, 3/4]` equals $\sqrt{5 + 2\sqrt{5}} / 2$. -/
lemma trace_psdSqrt_tail22 :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 4], ![1 / 4, 3 / 4]]
    ∃ hB : B.PosSemidef, Matrix.trace hB.sqrt = Real.sqrt (5 + 2 * Real.sqrt 5) / 2 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 4], ![1 / 4, 3 / 4]]
  have hB : B.PosSemidef := posSemidef_fin2_of_entries (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hB, ?_⟩
  rw [trace_psdSqrt_fin2 hB]
  simp only [B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  have hdet : (1 / 2 : ℝ) * (3 / 4) - 1 / 4 * (1 / 4) = 5 / 16 := by norm_num
  rw [hdet, Real.sqrt_div (by norm_num), (by norm_num : Real.sqrt 16 = (4 : ℝ))]
  have hsq : (Real.sqrt (5 + 2 * Real.sqrt 5) / 2) ^ 2 = 1 / 2 + 3 / 4 + 2 * (Real.sqrt 5 / 4) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- Helper: block excess of a $5$-vertex pendant segment `{v₀, v₁, v₂, v₃, v₄}` whose degrees are
    `(2, 2, 2, 2, 1)` with `v₀` having diagonal `(R^2)_{v₀,v₀} = a` and standard chain neighborhoods. -/
lemma blockDelta_pendant5_eq {v₀ v₁ v₂ v₃ v₄ : V} {a : ℝ} (ha : 1 / 4 ≤ a)
    (hinj : Function.Injective ![v₀, v₁, v₂, v₃, v₄])
    (hd0 : G.degree v₀ = 2) (hd1 : G.degree v₁ = 2) (hd2 : G.degree v₂ = 2)
    (hd3 : G.degree v₃ = 2) (hd4 : G.degree v₄ = 1)
    (hnb0 : ∀ x, x ∈ G.neighborFinset v₀ → x ≠ v₁ →
      x ∉ G.neighborFinset v₁ ∧ x ∉ G.neighborFinset v₂ ∧ x ∉ G.neighborFinset v₃ ∧ x ∉ G.neighborFinset v₄)
    (hnb1 : G.neighborFinset v₁ = {v₀, v₂})
    (hnb2 : G.neighborFinset v₂ = {v₁, v₃})
    (hnb3 : G.neighborFinset v₃ = {v₂, v₄})
    (hnb4 : G.neighborFinset v₄ = {v₃})
    (hdiag0 : ((randicMatrix G) ^ 2) v₀ v₀ = a) :
    blockDelta G ({v₀, v₁, v₂, v₃, v₄} : Finset V) =
      Real.sqrt (5 + 2 * Real.sqrt 5) / 2 + Matrix.trace (o3Matrix_posSemidef ha).sqrt -
        5 / Real.sqrt 2 := by
  let f : Fin 5 → V := ![v₀, v₂, v₄, v₁, v₃]
  have hne : ∀ i j : Fin 5, i ≠ j → (![v₀, v₁, v₂, v₃, v₄] : Fin 5 → V) i ≠ ![v₀, v₁, v₂, v₃, v₄] j :=
    fun i j h => hinj.ne h
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by
        simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        first
        | exact hne 0 1 (by decide) | exact hne 0 2 (by decide) | exact hne 0 3 (by decide) | exact hne 0 4 (by decide)
        | exact hne 1 0 (by decide) | exact hne 1 2 (by decide) | exact hne 1 3 (by decide) | exact hne 1 4 (by decide)
        | exact hne 2 0 (by decide) | exact hne 2 1 (by decide) | exact hne 2 3 (by decide) | exact hne 2 4 (by decide)
        | exact hne 3 0 (by decide) | exact hne 3 1 (by decide) | exact hne 3 2 (by decide) | exact hne 3 4 (by decide)
        | exact hne 4 0 (by decide) | exact hne 4 1 (by decide) | exact hne 4 2 (by decide) | exact hne 4 3 (by decide))
  have hf_img : Finset.univ.image f = {v₀, v₁, v₂, v₃, v₄} := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨2, rfl⟩
  have h01 : v₀ ≠ v₁ := hne 0 1 (by decide)
  have h02 : v₀ ≠ v₂ := hne 0 2 (by decide)
  have h03 : v₀ ≠ v₃ := hne 0 3 (by decide)
  have h04 : v₀ ≠ v₄ := hne 0 4 (by decide)
  have h12 : v₁ ≠ v₂ := hne 1 2 (by decide)
  have h13 : v₁ ≠ v₃ := hne 1 3 (by decide)
  have h14 : v₁ ≠ v₄ := hne 1 4 (by decide)
  have h23 : v₂ ≠ v₃ := hne 2 3 (by decide)
  have h24 : v₂ ≠ v₄ := hne 2 4 (by decide)
  have h34 : v₃ ≠ v₄ := hne 3 4 (by decide)
  have h1_in_0 : v₁ ∈ G.neighborFinset v₀ := by
    rw [mem_nb]; exact (mem_nb.mp (by rw [hnb1]; simp)).symm
  -- Compute all 15 distinct entries of `(R^2)` on `{v₀, v₁, v₂, v₃, v₄}`
  have hsq4 : Real.sqrt ((2 : ℝ) * 2) = 2 := by rw [← sq, Real.sqrt_sq (by norm_num)]
  have hr11 : ((randicMatrix G) ^ 2) v₁ v₁ = 1 / 2 := by
    rw [randicMatrix_sq_diag, hnb1, Finset.sum_pair h02, hd1, hd0, hd2]; norm_num
  have hr22 : ((randicMatrix G) ^ 2) v₂ v₂ = 1 / 2 := by
    rw [randicMatrix_sq_diag, hnb2, Finset.sum_pair h13, hd2, hd1, hd3]; norm_num
  have hr33 : ((randicMatrix G) ^ 2) v₃ v₃ = 3 / 4 := by
    rw [randicMatrix_sq_diag, hnb3, Finset.sum_pair h24, hd3, hd2, hd4]; norm_num
  have hr44 : ((randicMatrix G) ^ 2) v₄ v₄ = 1 / 2 := by
    rw [randicMatrix_sq_diag, hnb4, Finset.sum_singleton, hd4, hd3]; norm_num
  have hr02 : ((randicMatrix G) ^ 2) v₀ v₂ = 1 / 4 := by
    have hinter : G.neighborFinset v₀ ∩ G.neighborFinset v₂ = {v₁} := by
      ext x; rw [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx0, hx2⟩
        by_cases hx1 : x = v₁
        · exact hx1
        · exact absurd hx2 (hnb0 x hx0 hx1).2.1
      · rintro rfl; exact ⟨h1_in_0, by rw [hnb2]; simp⟩
    rw [randicMatrix_sq_of_unique_common G hinter, hd1, hd0, hd2]; push_cast; rw [hsq4]; norm_num
  have hr24 : ((randicMatrix G) ^ 2) v₂ v₄ = 1 / (2 * Real.sqrt 2) := by
    have hinter : G.neighborFinset v₂ ∩ G.neighborFinset v₄ = {v₃} := by
      rw [hnb2, hnb4]; exact inter_singleton_eq_of_mem (by simp)
    rw [randicMatrix_sq_of_unique_common G hinter, hd3, hd2, hd4]; push_cast; rw [mul_one]
  have hr13 : ((randicMatrix G) ^ 2) v₁ v₃ = 1 / 4 := by
    have hinter : G.neighborFinset v₁ ∩ G.neighborFinset v₃ = {v₂} := by
      rw [hnb1, hnb3]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h | h⟩
        · exact absurd h h02
        · exact absurd h h04
        · rfl
        · exact absurd h h24
      · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
    rw [randicMatrix_sq_of_unique_common G hinter, hd2, hd1, hd3]; push_cast; rw [hsq4]; norm_num
  have hr01 : ((randicMatrix G) ^ 2) v₀ v₁ = 0 := by
    apply randicMatrix_sq_of_disjoint_nb
    rw [Finset.disjoint_left]; intro x hx0 hx1
    by_cases hxv : x = v₁
    · subst hxv; exact G.loopless x (mem_nb.mp hx1)
    · exact (hnb0 x hx0 hxv).1 hx1
  have hr03 : ((randicMatrix G) ^ 2) v₀ v₃ = 0 := by
    apply randicMatrix_sq_of_disjoint_nb
    rw [Finset.disjoint_left]; intro x hx0 hx3
    by_cases hxv : x = v₁
    · subst hxv; rw [hnb3] at hx3; simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
      exact hx3.elim h12 h14
    · exact (hnb0 x hx0 hxv).2.2.1 hx3
  have hr04 : ((randicMatrix G) ^ 2) v₀ v₄ = 0 := by
    apply randicMatrix_sq_of_disjoint_nb
    rw [Finset.disjoint_left]; intro x hx0 hx4
    by_cases hxv : x = v₁
    · subst hxv; rw [hnb4] at hx4; exact h13 (Finset.mem_singleton.mp hx4)
    · exact (hnb0 x hx0 hxv).2.2.2 hx4
  have hr12 : ((randicMatrix G) ^ 2) v₁ v₂ = 0 := by
    apply randicMatrix_sq_of_disjoint_nb
    rw [hnb1, hnb2, Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact h01 h
    · exact h03 h
    · exact h12 h.symm
    · exact h23 h
  have hr14 : ((randicMatrix G) ^ 2) v₁ v₄ = 0 := by
    apply randicMatrix_sq_of_disjoint_nb
    rw [hnb1, hnb4, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact h03 h.symm
    · exact h23 h.symm
  have hr23 : ((randicMatrix G) ^ 2) v₂ v₃ = 0 := by
    apply randicMatrix_sq_of_disjoint_nb
    rw [hnb2, hnb3, Finset.disjoint_left]; intro x hx2 hx3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 hx3
    rcases hx2 with rfl | rfl <;> rcases hx3 with h | h
    · exact h12 h
    · exact h14 h
    · exact h23 h.symm
    · exact h34 h
  have hr34 : ((randicMatrix G) ^ 2) v₃ v₄ = 0 := by
    apply randicMatrix_sq_of_disjoint_nb
    rw [hnb3, hnb4, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact h23 h.symm
    · exact h34 h
  have hsym : ∀ x y, ((randicMatrix G) ^ 2) x y = ((randicMatrix G) ^ 2) y x := fun x y =>
    (isHermitian_real_iff.mp (randicMatrix_sq_posSemidef G).1).apply y x
  -- Block-diagonal matrix on `Fin 3 ⊕ Fin 2`, conjugated to `Fin 5`
  let B22 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 4], ![1 / 4, 3 / 4]]
  obtain ⟨hB22, hB22_tr⟩ := trace_psdSqrt_tail22
  let Mblk := Matrix.fromBlocks (o3Matrix a) 0 0 B22
  have hMblk : Mblk.PosSemidef := posSemidef_fromBlocks (o3Matrix_posSemidef ha) hB22
  let e5 : Fin 5 ≃ Fin 3 ⊕ Fin 2 :=
    { toFun := fun i => match i with
        | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inl 2 | 3 => Sum.inr 0 | 4 => Sum.inr 1
      invFun := fun s => match s with
        | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inl 2 => 2 | Sum.inr 0 => 3 | Sum.inr 1 => 4
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }
  let M5 : Matrix (Fin 5) (Fin 5) ℝ := Mblk.submatrix e5 e5
  have hM5_eq : ∀ i j : Fin 5, M5 i j = ((randicMatrix G) ^ 2) (f i) (f j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [M5, e5, Mblk, o3Matrix, B22, f, hdiag0, hr11, hr22, hr33, hr44,
        hr02, hr24, hr13, hr01, hr03, hr04, hr12, hr14, hr23, hr34,
        hsym v₂ v₀, hsym v₄ v₂, hsym v₃ v₁, hsym v₁ v₀, hsym v₃ v₀, hsym v₄ v₀,
        hsym v₂ v₁, hsym v₄ v₁, hsym v₃ v₂, hsym v₄ v₃]
  obtain ⟨hM5, hphi⟩ := blockPhi_eq_of_fin_index G f hf_inj hf_img hM5_eq
  let P5 : Matrix (Fin 5) (Fin 3 ⊕ Fin 2) ℝ := fun i s => if e5 i = s then 1 else 0
  have hP5 : P5ᵀ * P5 = 1 := by
    ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, P5]
    by_cases hab : a = b
    · subst hab; simp only [Matrix.one_apply_eq]
      rw [Finset.sum_eq_single (e5.symm a)]
      · simp [e5.apply_symm_apply]
      · intro x _ hx; rw [if_neg (fun h => hx (by rw [← h, e5.symm_apply_apply])), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Matrix.one_apply_ne hab]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : e5 x = a
      · rw [if_pos h1, if_neg (by rw [h1]; exact hab), mul_zero]
      · rw [if_neg h1, zero_mul]
  have hconj : M5 = P5 * Mblk * P5ᵀ := by
    ext i j
    simp only [M5, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, P5]
    rw [Finset.sum_eq_single (e5 j)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (e5 i)]
      · simp
      · intro x _ hx; rw [if_neg (Ne.symm hx), zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro y _ hy; rw [if_neg (Ne.symm hy), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hcard5 : ({v₀, v₁, v₂, v₃, v₄} : Finset V).card = 5 := by
    rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  unfold blockDelta
  rw [hphi, hcard5, trace_psdSqrt_of_isometry_conj hM5 hMblk P5 hP5 hconj,
    trace_psdSqrt_fromBlocks (o3Matrix_posSemidef ha) hB22 hMblk, hB22_tr]
  push_cast; ring

set_option maxHeartbeats 800000 in
/-- **Lemma 3.2(iii)**: Pendant path $P_L^{\mathrm{pend}}$ ($L \ge 3$) attached to hub $w$ of degree
    $d_w \ge 3$ satisfies all sharp bounds for $L = 3, 4, 5$ and $L \ge 6$ (with tail $T_5$). -/
theorem blockDelta_pendantPath_bounds (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {w u : V} (hst : (w, u) ∈ stubFinset G) (hkind : stubKind G w u = ChainKind.pendantPath) :
    let d := G.degree w
    let L := chainLen G w u
    (d = 3 → blockDelta G (chainVertices G w u) < -0.032995) ∧
    (d = 3 → 4 ≤ L → blockDelta G (chainVertices G w u) < -0.049904) ∧
    (d = 3 → L = 5 → blockDelta G (chainVertices G w u) < -0.144543) ∧
    (4 ≤ d → blockDelta G (chainVertices G w u) < -0.082690) ∧
    (4 ≤ d → L = 4 → blockDelta G (chainVertices G w u) < -0.086449) ∧
    (4 ≤ d → L = 5 → blockDelta G (chainVertices G w u) < -0.190961) ∧
    (6 ≤ L → blockDelta G (chainVertices G w u) ≤
      e1Excess d + tailT5Excess - fourBlockQ * (((L - 6) / 4 : ℕ) : ℝ)) := by
  have ⟨hdw, hadj, _, _⟩ := stub_adj_and_deg G hst
  have ⟨_, _, _, hdeg_mid⟩ := chainStop_spec G hst
  have hinv := chain_invariants G hconn hn hst
  have hkc := hinv.2.2.2.2.2.2
  rw [hkind] at hkc
  rcases hkc with ⟨hL3, hLm, hdL1⟩
  set L := chainLen G w u
  set f := deg2Seq G w u
  set a_d : ℝ := 1 / 4 + 1 / (2 * (G.degree w : ℝ))
  have ha_ge : 1 / 4 ≤ a_d := by
    dsimp only [a_d]
    have hnn : (0 : ℝ) ≤ 1 / (2 * (G.degree w : ℝ)) := by positivity
    linarith
  have ha_d3 : G.degree w = 3 → a_d = 5 / 12 := fun h => by dsimp only [a_d]; rw [h]; norm_num
  have ha_d4 : 4 ≤ G.degree w → a_d ≤ 3 / 8 := fun h => by
    dsimp only [a_d]
    have h4 : (8 : ℝ) ≤ 2 * (G.degree w : ℝ) := by
      have : (4 : ℝ) ≤ G.degree w := by exact_mod_cast h
      linarith
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) h4
    linarith
  have hnb_leaf : G.neighborFinset (f L) = {f (L - 1)} := by
    have hadjL : G.Adj (f L) (f (L - 1)) := by
      have := hinv.2.2.2.2.2.1 (L - 2) (by omega)
      have h1 : L - 2 + 1 = L - 1 := by omega
      have h2 : L - 2 + 2 = L := by omega
      rw [h1, h2] at this; exact this.symm
    have huniq := existsUnique_adj_of_degree_eq_one G hdL1
    ext x; rw [mem_nb, Finset.mem_singleton]
    exact ⟨fun h => huniq.unique h hadjL, fun h => h ▸ hadjL⟩
  have hdiag1 : ((randicMatrix G) ^ 2) (f 1) (f 1) = a_d := by
    have hnb1 := chain_neighborFinset_eq G hst (le_refl 1) (by omega)
    have hne : f 0 ≠ f 2 := fun h => hinv.2.2.2.1 1 (by omega) h.symm
    rw [randicMatrix_sq_diag, hnb1, Finset.sum_pair hne,
      hdeg_mid 1 (le_refl 1) (by omega), hdeg_mid 2 (by omega) (by omega)]
    change (1 / (2 : ℝ)) * (1 / (G.degree w : ℝ) + 1 / 2) = a_d
    dsimp only [a_d]; ring
  -- Helper: distinctness of `f 1, ..., f L` and `f 0 = w`
  have hf_ne : ∀ i j, 1 ≤ i → i ≤ L → 1 ≤ j → j ≤ L → i ≠ j → f i ≠ f j := by
    intro i j hi1 hiL hj1 hjL hne heq
    have := hinv.2.2.1 (i - 1) (j - 1) (by omega) (by omega)
      (by rwa [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hj1])
    omega
  have hf_ne_w : ∀ i, 1 ≤ i → i ≤ L → f i ≠ w := fun i hi1 hiL => by
    have := hinv.2.2.2.1 (i - 1) (by omega)
    rwa [Nat.sub_add_cancel hi1] at this
  -- First establish the 4 exact case bounds: L = 3, L = 4, L = 5, L ≥ 6
  have hcase3 : L = 3 →
      blockDelta G (chainVertices G w u) =
        Real.sqrt (a_d + 1 / 2 + Real.sqrt (2 * a_d - 1 / 2)) + Real.sqrt 3 / 2 - 3 / Real.sqrt 2 := by
    intro hL_eq
    have hset : chainVertices G w u = {f 1, f 2, f 3} := by
      ext v; simp only [chainVertices, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton, chainVertex, f]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hi3 : i < 3 := by omega
        interval_cases i <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
    have h12 : f 1 ≠ f 2 := hf_ne 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h13 : f 1 ≠ f 3 := hf_ne 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h23 : f 2 ≠ f 3 := hf_ne 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hnb1 := chain_neighborFinset_eq G hst (le_refl 1) (by omega)
    have hnb2 := chain_neighborFinset_eq G hst (by omega : 1 ≤ 2) (by omega)
    have hnb3 : G.neighborFinset (f 3) = {f 2} := by rw [hL_eq] at hnb_leaf; exact hnb_leaf
    have hd1 : G.degree (f 1) = 2 := hdeg_mid 1 (by omega) (by omega)
    have hd2 : G.degree (f 2) = 2 := hdeg_mid 2 (by omega) (by omega)
    have hd3 : G.degree (f 3) = 1 := by rwa [hL_eq] at hdL1
    have hr22 : ((randicMatrix G) ^ 2) (f 2) (f 2) = 3 / 4 := by
      rw [randicMatrix_sq_diag, hnb2, Finset.sum_pair h13, hd2, hd1, hd3]; norm_num
    have hr33 : ((randicMatrix G) ^ 2) (f 3) (f 3) = 1 / 2 := by
      rw [randicMatrix_sq_diag, hnb3, Finset.sum_singleton, hd3, hd2]; norm_num
    have hr13 : ((randicMatrix G) ^ 2) (f 1) (f 3) = 1 / (2 * Real.sqrt 2) := by
      have hinter : G.neighborFinset (f 1) ∩ G.neighborFinset (f 3) = {f 2} := by
        rw [hnb1, hnb3]; exact inter_singleton_eq_of_mem (by simp [f])
      rw [randicMatrix_sq_of_unique_common G hinter, hd2, hd1, hd3]; push_cast; rw [mul_one]
    have hr12 : ((randicMatrix G) ^ 2) (f 1) (f 2) = 0 := by
      apply randicMatrix_sq_of_disjoint_nb
      rw [hnb1, hnb2, Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hf_ne_w 1 (by omega) (by omega) h.symm
      · exact hf_ne_w 3 (by omega) (by omega) h.symm
      · exact h12 h.symm
      · exact h23 h
    have hr23 : ((randicMatrix G) ^ 2) (f 2) (f 3) = 0 := by
      apply randicMatrix_sq_of_disjoint_nb
      rw [hnb2, hnb3, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton]
      exact fun h => h.elim h12.symm h23
    have hsym : ∀ x y, ((randicMatrix G) ^ 2) x y = ((randicMatrix G) ^ 2) y x := fun x y =>
      (isHermitian_real_iff.mp (randicMatrix_sq_posSemidef G).1).apply y x
    let g3 : Fin 3 → V := ![f 1, f 3, f 2]
    have hg3_inj : Function.Injective g3 := by
      intro i j hij; fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij (by simp [g3]; first | exact h12 | exact h13 | exact h23 | exact h12.symm | exact h13.symm | exact h23.symm)
    have hg3_img : Finset.univ.image g3 = {f 1, f 2, f 3} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [g3]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
    let A2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a_d, 1 / (2 * Real.sqrt 2)], ![1 / (2 * Real.sqrt 2), 1 / 2]]
    have hA2_det : a_d * (1 / 2) - (1 / (2 * Real.sqrt 2)) ^ 2 = (2 * a_d - 1 / 2) / 4 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have hA2_psd : A2.PosSemidef := posSemidef_fin2_of_entries ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans ha_ge) (by norm_num) (by rw [hA2_det]; linarith [ha_ge])
    obtain ⟨hA1_psd, hA1_tr⟩ := trace_psdSqrt_fin1 (a := 3 / 4) (by norm_num)
    let Mblk := Matrix.fromBlocks A2 0 0 (Matrix.of ![![(3 / 4 : ℝ)]])
    have hMblk : Mblk.PosSemidef := posSemidef_fromBlocks hA2_psd hA1_psd
    let e3 : Fin 3 ≃ Fin 2 ⊕ Fin 1 :=
      { toFun := fun i => match i with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0
        invFun := fun s => match s with | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }
    let M3 : Matrix (Fin 3) (Fin 3) ℝ := Mblk.submatrix e3 e3
    have hM3_eq : ∀ i j : Fin 3, M3 i j = ((randicMatrix G) ^ 2) (g3 i) (g3 j) := by
      intro i j; fin_cases i <;> fin_cases j <;>
        simp [M3, e3, Mblk, A2, g3, hdiag1, hr22, hr33, hr13, hr12, hr23,
          hsym (f 3) (f 1), hsym (f 2) (f 1), hsym (f 3) (f 2)]
    obtain ⟨hM3, hphi⟩ := blockPhi_eq_of_fin_index G g3 hg3_inj hg3_img hM3_eq
    let P3 : Matrix (Fin 3) (Fin 2 ⊕ Fin 1) ℝ := fun i s => if e3 i = s then 1 else 0
    have hP3 : P3ᵀ * P3 = 1 := by
      ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, P3]
      by_cases hab : a = b
      · subst hab; simp only [Matrix.one_apply_eq]
        rw [Finset.sum_eq_single (e3.symm a)]
        · simp [e3.apply_symm_apply]
        · intro x _ hx; rw [if_neg (fun h => hx (by rw [← h, e3.symm_apply_apply])), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [Matrix.one_apply_ne hab]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases h1 : e3 x = a
        · rw [if_pos h1, if_neg (by rw [h1]; exact hab), mul_zero]
        · rw [if_neg h1, zero_mul]
    have hconj : M3 = P3 * Mblk * P3ᵀ := by
      ext i j; simp only [M3, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, P3]
      rw [Finset.sum_eq_single (e3 j)]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (e3 i)]
        · simp
        · intro x _ hx; rw [if_neg (Ne.symm hx), zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro y _ hy; rw [if_neg (Ne.symm hy), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    unfold blockDelta
    rw [hset, hphi, show ({f 1, f 2, f 3} : Finset V).card = 3 by
      rw [← hg3_img, Finset.card_image_of_injective _ hg3_inj, Finset.card_univ, Fintype.card_fin],
      trace_psdSqrt_of_isometry_conj hM3 hMblk P3 hP3 hconj,
      trace_psdSqrt_fromBlocks hA2_psd hA1_psd hMblk, trace_psdSqrt_fin2 hA2_psd, hA1_tr]
    simp only [A2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Nat.cast_ofNat]
    have hd_eq : a_d * (1 / 2) - 1 / (2 * Real.sqrt 2) * (1 / (2 * Real.sqrt 2)) = (2 * a_d - 1 / 2) / 4 := by
      rw [← sq]; exact hA2_det
    rw [hd_eq, Real.sqrt_div (by linarith [ha_ge]), (by norm_num : Real.sqrt 4 = (2 : ℝ)),
      Real.sqrt_div (by norm_num), (by norm_num : Real.sqrt 4 = (2 : ℝ))]
    ring_nf
  have hcase4 : L = 4 →
      blockDelta G (chainVertices G w u) =
        Real.sqrt (a_d + 3 / 4 + Real.sqrt (3 * a_d - 1 / 4)) +
          Real.sqrt (1 + 1 / Real.sqrt 2) - 4 / Real.sqrt 2 := by
    intro hL_eq
    have hset : chainVertices G w u = {f 1, f 2, f 3, f 4} := by
      ext v; simp only [chainVertices, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton, chainVertex, f]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hi4 : i < 4 := by omega
        interval_cases i <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
        · exact ⟨3, by omega, rfl⟩
    have h12 : f 1 ≠ f 2 := hf_ne 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h13 : f 1 ≠ f 3 := hf_ne 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h14 : f 1 ≠ f 4 := hf_ne 1 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h23 : f 2 ≠ f 3 := hf_ne 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h24 : f 2 ≠ f 4 := hf_ne 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h34 : f 3 ≠ f 4 := hf_ne 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hnb1 := chain_neighborFinset_eq G hst (le_refl 1) (by omega)
    have hnb2 := chain_neighborFinset_eq G hst (by omega : 1 ≤ 2) (by omega)
    have hnb3 := chain_neighborFinset_eq G hst (by omega : 1 ≤ 3) (by omega)
    have hnb4 : G.neighborFinset (f 4) = {f 3} := by rw [hL_eq] at hnb_leaf; exact hnb_leaf
    have hd1 : G.degree (f 1) = 2 := hdeg_mid 1 (by omega) (by omega)
    have hd2 : G.degree (f 2) = 2 := hdeg_mid 2 (by omega) (by omega)
    have hd3 : G.degree (f 3) = 2 := hdeg_mid 3 (by omega) (by omega)
    have hd4 : G.degree (f 4) = 1 := by rwa [hL_eq] at hdL1
    have hsq4 : Real.sqrt ((2 : ℝ) * 2) = 2 := by rw [← sq, Real.sqrt_sq (by norm_num)]
    have hr22 : ((randicMatrix G) ^ 2) (f 2) (f 2) = 1 / 2 := by
      rw [randicMatrix_sq_diag, hnb2, Finset.sum_pair h13, hd2, hd1, hd3]; norm_num
    have hr33 : ((randicMatrix G) ^ 2) (f 3) (f 3) = 3 / 4 := by
      rw [randicMatrix_sq_diag, hnb3, Finset.sum_pair h24, hd3, hd2, hd4]; norm_num
    have hr44 : ((randicMatrix G) ^ 2) (f 4) (f 4) = 1 / 2 := by
      rw [randicMatrix_sq_diag, hnb4, Finset.sum_singleton, hd4, hd3]; norm_num
    have hr13 : ((randicMatrix G) ^ 2) (f 1) (f 3) = 1 / 4 := by
      have hinter : G.neighborFinset (f 1) ∩ G.neighborFinset (f 3) = {f 2} := by
        rw [hnb1, hnb3]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h | h⟩
          · exact absurd h.symm (hf_ne_w 2 (by omega) (by omega))
          · exact absurd h.symm (hf_ne_w 4 (by omega) (by omega))
          · rfl
          · exact absurd h h24
        · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
      rw [randicMatrix_sq_of_unique_common G hinter, hd2, hd1, hd3]; push_cast; rw [hsq4]; norm_num
    have hr24 : ((randicMatrix G) ^ 2) (f 2) (f 4) = 1 / (2 * Real.sqrt 2) := by
      have hinter : G.neighborFinset (f 2) ∩ G.neighborFinset (f 4) = {f 3} := by
        rw [hnb2, hnb4]; exact inter_singleton_eq_of_mem (by simp [f])
      rw [randicMatrix_sq_of_unique_common G hinter, hd3, hd2, hd4]; push_cast; rw [mul_one]
    have hr12 : ((randicMatrix G) ^ 2) (f 1) (f 2) = 0 := by
      apply randicMatrix_sq_of_disjoint_nb
      rw [hnb1, hnb2, Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hf_ne_w 1 (by omega) (by omega) h.symm
      · exact hf_ne_w 3 (by omega) (by omega) h.symm
      · exact h12 h.symm
      · exact h23 h
    have hr14 : ((randicMatrix G) ^ 2) (f 1) (f 4) = 0 := by
      apply randicMatrix_sq_of_disjoint_nb
      rw [hnb1, hnb4, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton]
      exact fun h => h.elim (hf_ne_w 3 (by omega) (by omega)) h23.symm
    have hr23 : ((randicMatrix G) ^ 2) (f 2) (f 3) = 0 := by
      apply randicMatrix_sq_of_disjoint_nb
      rw [hnb2, hnb3, Finset.disjoint_left]; intro x hx2 hx3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 hx3
      rcases hx2 with rfl | rfl <;> rcases hx3 with h | h
      · exact h12 h
      · exact h14 h
      · exact h23 h.symm
      · exact h34 h
    have hr34 : ((randicMatrix G) ^ 2) (f 3) (f 4) = 0 := by
      apply randicMatrix_sq_of_disjoint_nb
      rw [hnb3, hnb4, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton]
      exact fun h => h.elim h23.symm h34
    have hsym : ∀ x y, ((randicMatrix G) ^ 2) x y = ((randicMatrix G) ^ 2) y x := fun x y =>
      (isHermitian_real_iff.mp (randicMatrix_sq_posSemidef G).1).apply y x
    let g4 : Fin 4 → V := ![f 1, f 3, f 2, f 4]
    have hg4_inj : Function.Injective g4 := by
      intro i j hij; fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij (by simp [g4]; first | exact h12 | exact h13 | exact h14 | exact h23 | exact h24 | exact h34 | exact h12.symm | exact h13.symm | exact h14.symm | exact h23.symm | exact h24.symm | exact h34.symm)
    have hg4_img : Finset.univ.image g4 = {f 1, f 2, f 3, f 4} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [g4]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
    let B1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a_d, 1 / 4], ![1 / 4, 3 / 4]]
    have hB1_det : a_d * (3 / 4) - (1 / 4) ^ 2 = (3 * a_d - 1 / 4) / 4 := by ring
    have hB1_psd : B1.PosSemidef := posSemidef_fin2_of_entries ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans ha_ge) (by norm_num) (by rw [hB1_det]; linarith [ha_ge])
    let B2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / (2 * Real.sqrt 2)], ![1 / (2 * Real.sqrt 2), 1 / 2]]
    have hB2_det : (1 / 2 : ℝ) * (1 / 2) - (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / 8 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hB2_psd : B2.PosSemidef := posSemidef_fin2_of_entries (by norm_num) (by norm_num) (by rw [hB2_det]; norm_num)
    let Mblk := Matrix.fromBlocks B1 0 0 B2
    have hMblk : Mblk.PosSemidef := posSemidef_fromBlocks hB1_psd hB2_psd
    let e4 : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
      { toFun := fun i => match i with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1
        invFun := fun s => match s with | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }
    let M4 : Matrix (Fin 4) (Fin 4) ℝ := Mblk.submatrix e4 e4
    have hM4_eq : ∀ i j : Fin 4, M4 i j = ((randicMatrix G) ^ 2) (g4 i) (g4 j) := by
      intro i j; fin_cases i <;> fin_cases j <;>
        simp [M4, e4, Mblk, B1, B2, g4, hdiag1, hr22, hr33, hr44,
          hr13, hr24, hr12, hr14, hr23, hr34,
          hsym (f 3) (f 1), hsym (f 4) (f 2), hsym (f 2) (f 1), hsym (f 4) (f 1),
          hsym (f 3) (f 2), hsym (f 4) (f 3)]
    obtain ⟨hM4, hphi⟩ := blockPhi_eq_of_fin_index G g4 hg4_inj hg4_img hM4_eq
    let P4 : Matrix (Fin 4) (Fin 2 ⊕ Fin 2) ℝ := fun i s => if e4 i = s then 1 else 0
    have hP4 : P4ᵀ * P4 = 1 := by
      ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, P4]
      by_cases hab : a = b
      · subst hab; simp only [Matrix.one_apply_eq]
        rw [Finset.sum_eq_single (e4.symm a)]
        · simp [e4.apply_symm_apply]
        · intro x _ hx; rw [if_neg (fun h => hx (by rw [← h, e4.symm_apply_apply])), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [Matrix.one_apply_ne hab]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases h1 : e4 x = a
        · rw [if_pos h1, if_neg (by rw [h1]; exact hab), mul_zero]
        · rw [if_neg h1, zero_mul]
    have hconj : M4 = P4 * Mblk * P4ᵀ := by
      ext i j; simp only [M4, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, P4]
      rw [Finset.sum_eq_single (e4 j)]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (e4 i)]
        · simp
        · intro x _ hx; rw [if_neg (Ne.symm hx), zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro y _ hy; rw [if_neg (Ne.symm hy), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    unfold blockDelta
    rw [hset, hphi, show ({f 1, f 2, f 3, f 4} : Finset V).card = 4 by
      rw [← hg4_img, Finset.card_image_of_injective _ hg4_inj, Finset.card_univ, Fintype.card_fin],
      trace_psdSqrt_of_isometry_conj hM4 hMblk P4 hP4 hconj,
      trace_psdSqrt_fromBlocks hB1_psd hB2_psd hMblk, trace_psdSqrt_fin2 hB1_psd, trace_psdSqrt_fin2 hB2_psd]
    simp only [B1, B2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Nat.cast_ofNat]
    have hd1_eq : a_d * (3 / 4) - 1 / 4 * (1 / 4) = (3 * a_d - 1 / 4) / 4 := by ring
    have hd2_eq : (1 / 2 : ℝ) * (1 / 2) - 1 / (2 * Real.sqrt 2) * (1 / (2 * Real.sqrt 2)) = 1 / 8 := by
      have hs : 1 / (2 * Real.sqrt 2) * (1 / (2 * Real.sqrt 2)) = (1 / (2 * Real.sqrt 2)) ^ 2 := (sq _).symm
      rw [hs]; exact hB2_det
    rw [hd1_eq, hd2_eq, Real.sqrt_div (by linarith [ha_ge]), (by norm_num : Real.sqrt 4 = (2 : ℝ))]
    have h2s8 : 2 * Real.sqrt (1 / 8 : ℝ) = 1 / Real.sqrt 2 := by
      have hsq : (2 * Real.sqrt (1 / 8 : ℝ)) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hpos1 : 0 ≤ 2 * Real.sqrt (1 / 8 : ℝ) := by positivity
      have hpos2 : 0 ≤ 1 / Real.sqrt 2 := by positivity
      nlinarith
    rw [h2s8]; ring_nf
  have hcase5 : L = 5 →
      blockDelta G (chainVertices G w u) =
        Real.sqrt (5 + 2 * Real.sqrt 5) / 2 + Matrix.trace (o3Matrix_posSemidef ha_ge).sqrt -
          5 / Real.sqrt 2 := by
    intro hL_eq
    have hset : chainVertices G w u = {f 1, f 2, f 3, f 4, f 5} := by
      ext v; simp only [chainVertices, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton, chainVertex, f]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hi5 : i < 5 := by omega
        interval_cases i <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
        · exact ⟨3, by omega, rfl⟩
        · exact ⟨4, by omega, rfl⟩
    rw [hset]
    apply blockDelta_pendant5_eq G ha_ge
    · intro i j hij
      have hval : ∀ k : Fin 5, (![f 1, f 2, f 3, f 4, f 5] : Fin 5 → V) k = f (k.val + 1) := by
        intro k; fin_cases k <;> rfl
      rw [hval i, hval j] at hij
      exact Fin.ext (by
        apply Classical.byContradiction; intro hne
        exact hf_ne (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega) (by omega) (by omega) hij)
    · exact hdeg_mid 1 (by omega) (by omega)
    · exact hdeg_mid 2 (by omega) (by omega)
    · exact hdeg_mid 3 (by omega) (by omega)
    · exact hdeg_mid 4 (by omega) (by omega)
    · rwa [hL_eq] at hdL1
    · intro x hx0 hne2
      have hnb1 := chain_neighborFinset_eq G hst (le_refl 1) (by omega)
      rw [hnb1, Finset.mem_insert, Finset.mem_singleton] at hx0
      have hxw : x = w := hx0.elim id (fun h => absurd h hne2)
      subst hxw
      have hnb2 := chain_neighborFinset_eq G hst (by omega : 1 ≤ 2) (by omega)
      have hnb3 := chain_neighborFinset_eq G hst (by omega : 1 ≤ 3) (by omega)
      have hnb4 := chain_neighborFinset_eq G hst (by omega : 1 ≤ 4) (by omega)
      have hnb5 : G.neighborFinset (f 5) = {f 4} := by rw [hL_eq] at hnb_leaf; exact hnb_leaf
      rw [hnb2, hnb3, hnb4, hnb5]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      · exact ⟨fun h => hf_ne_w 1 (by omega) (by omega) h.symm, fun h => hf_ne_w 3 (by omega) (by omega) h.symm⟩
      · exact ⟨fun h => hf_ne_w 2 (by omega) (by omega) h.symm, fun h => hf_ne_w 4 (by omega) (by omega) h.symm⟩
      · exact ⟨fun h => hf_ne_w 3 (by omega) (by omega) h.symm, fun h => hf_ne_w 5 (by omega) (by omega) h.symm⟩
      · exact fun h => hf_ne_w 4 (by omega) (by omega) h.symm
    · exact chain_neighborFinset_eq G hst (by omega : 1 ≤ 2) (by omega)
    · exact chain_neighborFinset_eq G hst (by omega : 1 ≤ 3) (by omega)
    · exact chain_neighborFinset_eq G hst (by omega : 1 ≤ 4) (by omega)
    · rw [hL_eq] at hnb_leaf; exact hnb_leaf
    · exact hdiag1
  have hcase6 : 6 ≤ L →
      blockDelta G (chainVertices G w u) ≤
        e1Excess (G.degree w) + tailT5Excess - fourBlockQ * (((L - 6) / 4 : ℕ) : ℝ) := by
    intro hL6
    let S_int : Finset V := (Finset.range (L - 6)).image (fun k => f (k + 2))
    let T5 : Finset V := {f (L - 4), f (L - 3), f (L - 2), f (L - 1), f L}
    have hsplit : chainVertices G w u = ({f 1} : Finset V) ∪ (S_int ∪ T5) := by
      ext v; simp only [chainVertices, Finset.mem_image, Finset.mem_range, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, chainVertex, S_int, T5, f]
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases hi0 : i = 0
        · exact Or.inl (by rw [hi0])
        · by_cases hi_int : i + 1 ≤ L - 5
          · exact Or.inr (Or.inl ⟨i - 1, by omega, by congr 1; omega⟩)
          · right; right
            have hcases : i + 1 = L - 4 ∨ i + 1 = L - 3 ∨ i + 1 = L - 2 ∨ i + 1 = L - 1 ∨ i + 1 = L := by omega
            rcases hcases with h | h | h | h | h <;> simp [h]
      · rintro (rfl | ⟨k, hk, rfl⟩ | (rfl | rfl | rfl | rfl | rfl))
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨k + 1, by omega, rfl⟩
        · exact ⟨L - 5, by omega, by congr 1; omega⟩
        · exact ⟨L - 4, by omega, by congr 1; omega⟩
        · exact ⟨L - 3, by omega, by congr 1; omega⟩
        · exact ⟨L - 2, by omega, by congr 1; omega⟩
        · exact ⟨L - 1, by omega, by congr 1; omega⟩
    have hd1 : Disjoint ({f 1} : Finset V) (S_int ∪ T5) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_image]
      simp only [T5, Finset.mem_insert, Finset.mem_singleton]
      rintro (⟨k, hk, heq⟩ | (h | h | h | h | h))
      · rw [Finset.mem_range] at hk
        exact hf_ne (k + 2) 1 (by omega) (by omega) (by omega) (by omega) (by omega) heq
      · exact hf_ne 1 (L - 4) (by omega) (by omega) (by omega) (by omega) (by omega) h
      · exact hf_ne 1 (L - 3) (by omega) (by omega) (by omega) (by omega) (by omega) h
      · exact hf_ne 1 (L - 2) (by omega) (by omega) (by omega) (by omega) (by omega) h
      · exact hf_ne 1 (L - 1) (by omega) (by omega) (by omega) (by omega) (by omega) h
      · exact hf_ne 1 L (by omega) (by omega) (by omega) (by omega) (by omega) h
    have hd2 : Disjoint S_int T5 := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      rw [Finset.mem_image] at hv1
      obtain ⟨k, hk, rfl⟩ := hv1
      rw [Finset.mem_range] at hk
      simp only [T5, Finset.mem_insert, Finset.mem_singleton] at hv2
      rcases hv2 with h | h | h | h | h
      · exact hf_ne (k + 2) (L - 4) (by omega) (by omega) (by omega) (by omega) (by omega) h
      · exact hf_ne (k + 2) (L - 3) (by omega) (by omega) (by omega) (by omega) (by omega) h
      · exact hf_ne (k + 2) (L - 2) (by omega) (by omega) (by omega) (by omega) (by omega) h
      · exact hf_ne (k + 2) (L - 1) (by omega) (by omega) (by omega) (by omega) (by omega) h
      · exact hf_ne (k + 2) L (by omega) (by omega) (by omega) (by omega) (by omega) h
    have h_end1 : blockDelta G {f 1} = e1Excess (G.degree w) :=
      blockDelta_singleton_endpoint G (hdeg_mid 1 (le_refl 1) (by omega))
        (chain_neighborFinset_eq G hst (le_refl 1) (by omega))
        (fun h => hf_ne_w 2 (by omega) (by omega) h.symm)
        (hdeg_mid 2 (by omega) (by omega))
    have h_int : blockDelta G S_int ≤ -(fourBlockQ * (((L - 6) / 4 : ℕ) : ℝ)) := by
      apply blockDelta_interior_segment G (L - 6) (fun k => f (k + 2))
      · intro a b ha hb h; apply Classical.byContradiction; intro hne
        exact hf_ne (a + 2) (b + 2) (by omega) (by omega) (by omega) (by omega) (by omega) h
      · intro i hi; exact hdeg_mid (i + 2) (by omega) (by omega)
      · intro i hi
        have hnb := chain_neighborFinset_eq G hst (by omega : 1 ≤ i + 2) (by omega)
        have hnb' : G.neighborFinset (f (i + 2)) = {f (i + 1), f (i + 3)} := by
          have h1 : i + 2 - 1 = i + 1 := by omega
          have h2 : i + 2 + 1 = i + 3 := by omega
          rwa [h1, h2] at hnb
        have hne := hf_ne (i + 1) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [randicMatrix_sq_diag, hnb', Finset.sum_pair hne,
          hdeg_mid (i + 2) (by omega) (by omega),
          hdeg_mid (i + 1) (by omega) (by omega),
          hdeg_mid (i + 3) (by omega) (by omega)]
        norm_num
      · intro i hi
        have hnb1 := chain_neighborFinset_eq G hst (by omega : 1 ≤ i + 2) (by omega)
        have hnb2 := chain_neighborFinset_eq G hst (by omega : 1 ≤ i + 4) (by omega)
        rw [hnb1, hnb2]
        have h1 : i + 2 - 1 = i + 1 := by omega
        have h2 : i + 2 + 1 = i + 3 := by omega
        have h3 : i + 4 - 1 = i + 3 := by omega
        have h4 : i + 4 + 1 = i + 5 := by omega
        rw [h1, h2, h3, h4]
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hright | hright⟩
          · exact absurd hright (hf_ne (i + 1) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega))
          · exact absurd hright (hf_ne (i + 1) (i + 5) (by omega) (by omega) (by omega) (by omega) (by omega))
          · rfl
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
    have h_T5 : blockDelta G T5 = tailT5Excess := by
      have hdiag_t0 : ((randicMatrix G) ^ 2) (f (L - 4)) (f (L - 4)) = 1 / 2 := by
        have hnb := chain_neighborFinset_eq G hst (by omega : 1 ≤ L - 4) (by omega)
        have h1 : L - 4 - 1 = L - 5 := by omega
        have h2 : L - 4 + 1 = L - 3 := by omega
        rw [h1, h2] at hnb
        have hne := hf_ne (L - 5) (L - 3) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [randicMatrix_sq_diag, hnb, Finset.sum_pair hne,
          hdeg_mid (L - 4) (by omega) (by omega),
          hdeg_mid (L - 5) (by omega) (by omega),
          hdeg_mid (L - 3) (by omega) (by omega)]
        norm_num
      have ht5 := blockDelta_pendant5_eq G (a := 1 / 2) (by norm_num)
        (v₀ := f (L - 4)) (v₁ := f (L - 3)) (v₂ := f (L - 2)) (v₃ := f (L - 1)) (v₄ := f L)
        (by
          intro i j hij; fin_cases i <;> fin_cases j <;>
            first | rfl | exact absurd hij (by
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons]
              exact hf_ne _ _ (by omega) (by omega) (by omega) (by omega) (by omega)))
        (hdeg_mid (L - 4) (by omega) (by omega))
        (hdeg_mid (L - 3) (by omega) (by omega))
        (hdeg_mid (L - 2) (by omega) (by omega))
        (hdeg_mid (L - 1) (by omega) (by omega))
        hdL1
        (by
          intro x hx0 hne1
          have hnb := chain_neighborFinset_eq G hst (by omega : 1 ≤ L - 4) (by omega)
          have h1 : L - 4 - 1 = L - 5 := by omega
          have h2 : L - 4 + 1 = L - 3 := by omega
          rw [h1, h2] at hnb
          rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hx0
          have hx_eq : x = f (L - 5) := hx0.elim id (fun h => absurd h hne1)
          subst hx_eq
          have hnb1 := chain_neighborFinset_eq G hst (by omega : 1 ≤ L - 3) (by omega)
          have hnb2 := chain_neighborFinset_eq G hst (by omega : 1 ≤ L - 2) (by omega)
          have hnb3 := chain_neighborFinset_eq G hst (by omega : 1 ≤ L - 1) (by omega)
          rw [hnb1, hnb2, hnb3, hnb_leaf]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          · exact ⟨hf_ne (L - 5) _ (by omega) (by omega) (by omega) (by omega) (by omega),
              hf_ne (L - 5) _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩
          · exact ⟨hf_ne (L - 5) _ (by omega) (by omega) (by omega) (by omega) (by omega),
              hf_ne (L - 5) _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩
          · exact ⟨hf_ne (L - 5) _ (by omega) (by omega) (by omega) (by omega) (by omega),
              hf_ne (L - 5) _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩
          · exact hf_ne (L - 5) _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (by
          have h := chain_neighborFinset_eq G hst (by omega : 1 ≤ L - 3) (by omega)
          have h1 : L - 3 - 1 = L - 4 := by omega
          have h2 : L - 3 + 1 = L - 2 := by omega
          rwa [h1, h2] at h)
        (by
          have h := chain_neighborFinset_eq G hst (by omega : 1 ≤ L - 2) (by omega)
          have h1 : L - 2 - 1 = L - 3 := by omega
          have h2 : L - 2 + 1 = L - 1 := by omega
          rwa [h1, h2] at h)
        (by
          have h := chain_neighborFinset_eq G hst (by omega : 1 ≤ L - 1) (by omega)
          have h1 : L - 1 - 1 = L - 2 := by omega
          have h2 : L - 1 + 1 = L := by omega
          rwa [h1, h2] at h)
        hnb_leaf hdiag_t0
      rw [ht5, trace_psdSqrt_o3_half]
      unfold tailT5Excess; ring
    calc blockDelta G (chainVertices G w u)
        ≤ blockDelta G {f 1} + blockDelta G (S_int ∪ T5) := by
          rw [hsplit]; exact blockDelta_union_le G hd1
      _ ≤ blockDelta G {f 1} + (blockDelta G S_int + blockDelta G T5) := by
          linarith [blockDelta_union_le G hd2]
      _ ≤ e1Excess (G.degree w) + tailT5Excess - fourBlockQ * (((L - 6) / 4 : ℕ) : ℝ) := by
          rw [h_end1, h_T5]; linarith
  -- Numerical bounds for L = 3, 4, 5, ≥ 6
  have hnum3_d3 : G.degree w = 3 → L = 3 → blockDelta G (chainVertices G w u) < -0.032995 := by
    intro hd3 hL_eq
    rw [hcase3 hL_eq, ha_d3 hd3]
    have hr1 : Real.sqrt (2 * (5 / 12 : ℝ) - 1 / 2) < 0.57735027 :=
      sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
    generalize Real.sqrt (2 * (5 / 12 : ℝ) - 1 / 2) = r₁ at hr1 ⊢
    have hs1 : Real.sqrt (5 / 12 + 1 / 2 + r₁) < 1.2222999 := by
      apply sqrt_lt_of_sq_lt (by norm_num); linarith
    have h3s2 : (3 : ℝ) / Real.sqrt 2 = 3 * (1 / Real.sqrt 2) := by ring
    linarith [sqrt3_lt, inv_sqrt2_gt]
  have hnum3_d4 : 4 ≤ G.degree w → L = 3 → blockDelta G (chainVertices G w u) < -0.082690 := by
    intro hd4 hL_eq
    rw [hcase3 hL_eq]
    have ha38 := ha_d4 hd4
    have hmono : Real.sqrt (a_d + 1 / 2 + Real.sqrt (2 * a_d - 1 / 2)) ≤
        Real.sqrt (3 / 8 + 1 / 2 + Real.sqrt (2 * (3 / 8 : ℝ) - 1 / 2)) :=
      Real.sqrt_le_sqrt (by linarith [Real.sqrt_le_sqrt (by linarith : 2 * a_d - 1 / 2 ≤ 2 * (3 / 8 : ℝ) - 1 / 2)])
    have hr1 : Real.sqrt (2 * (3 / 8 : ℝ) - 1 / 2) = 1 / 2 := by
      have : 2 * (3 / 8 : ℝ) - 1 / 2 = (1 / 2) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hr1] at hmono
    have hs1 : Real.sqrt (3 / 8 + 1 / 2 + (1 / 2 : ℝ)) < 1.1726040 :=
      sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
    have h3s2 : (3 : ℝ) / Real.sqrt 2 = 3 * (1 / Real.sqrt 2) := by ring
    linarith [sqrt3_lt, inv_sqrt2_gt]
  have hnum4_d3 : G.degree w = 3 → L = 4 → blockDelta G (chainVertices G w u) < -0.049904 := by
    intro hd3 hL_eq
    rw [hcase4 hL_eq, ha_d3 hd3]
    have hr1 : Real.sqrt (3 * (5 / 12 : ℝ) - 1 / 4) = 1 := by norm_num
    rw [hr1]
    have hs1 : Real.sqrt (5 / 12 + 3 / 4 + (1 : ℝ)) < 1.47196015 :=
      sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
    have hs2 : Real.sqrt (1 + 1 / Real.sqrt 2) < 1.30656297 := by
      apply sqrt_lt_of_sq_lt (by norm_num); linarith [inv_sqrt2_lt]
    have h4s2 : (4 : ℝ) / Real.sqrt 2 = 4 * (1 / Real.sqrt 2) := by ring
    linarith [inv_sqrt2_gt]
  have hnum4_d4 : 4 ≤ G.degree w → L = 4 → blockDelta G (chainVertices G w u) < -0.086449 := by
    intro hd4 hL_eq
    rw [hcase4 hL_eq]
    have ha38 := ha_d4 hd4
    have hmono : Real.sqrt (a_d + 3 / 4 + Real.sqrt (3 * a_d - 1 / 4)) ≤
        Real.sqrt (3 / 8 + 3 / 4 + Real.sqrt (3 * (3 / 8 : ℝ) - 1 / 4)) :=
      Real.sqrt_le_sqrt (by linarith [Real.sqrt_le_sqrt (by linarith : 3 * a_d - 1 / 4 ≤ 3 * (3 / 8 : ℝ) - 1 / 4)])
    have hr1 : Real.sqrt (3 * (3 / 8 : ℝ) - 1 / 4) < 0.9354144 :=
      sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
    generalize Real.sqrt (3 * (3 / 8 : ℝ) - 1 / 4) = r₁ at hr1 hmono
    have hs1 : Real.sqrt (3 / 8 + 3 / 4 + r₁) < 1.4354144 := by
      apply sqrt_lt_of_sq_lt (by norm_num); linarith
    have hs2 : Real.sqrt (1 + 1 / Real.sqrt 2) < 1.3065630 := by
      apply sqrt_lt_of_sq_lt (by norm_num); linarith [inv_sqrt2_lt]
    have h4s2 : (4 : ℝ) / Real.sqrt 2 = 4 * (1 / Real.sqrt 2) := by ring
    linarith [inv_sqrt2_gt]
  have htail22_lt : Real.sqrt (5 + 2 * Real.sqrt 5) / 2 < 1.5388418 := by
    have hs : Real.sqrt (5 + 2 * Real.sqrt 5) < 3.0776836 := by
      apply sqrt_lt_of_sq_lt (by norm_num); linarith [sqrt5_lt]
    linarith
  have hnum5_d3 : G.degree w = 3 → L = 5 → blockDelta G (chainVertices G w u) < -0.144543 := by
    intro hd3 hL_eq
    rw [hcase5 hL_eq]
    have ho3_le : Matrix.trace (o3Matrix_posSemidef ha_ge).sqrt ≤
        Matrix.trace (o3Matrix_posSemidef (a := 5 / 12) (by norm_num)).sqrt :=
      trace_psdSqrt_o3_mono ha_ge (le_of_eq (ha_d3 hd3))
    have ho3_lt : Matrix.trace (o3Matrix_posSemidef (a := 5 / 12) (by norm_num)).sqrt < 1.852149 := by
      apply trace_psdSqrt_o3_lt_of_poly (by norm_num)
      · exact sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
      · have hr : Real.sqrt ((5 / 12 : ℝ) / 8 - 1 / 32) < 0.1443376 :=
          sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
        linarith
    have h5s2 : (5 : ℝ) / Real.sqrt 2 = 5 * (1 / Real.sqrt 2) := by ring
    linarith [inv_sqrt2_gt]
  have hnum5_d4 : 4 ≤ G.degree w → L = 5 → blockDelta G (chainVertices G w u) < -0.190961 := by
    intro hd4 hL_eq
    rw [hcase5 hL_eq]
    have ho3_le : Matrix.trace (o3Matrix_posSemidef ha_ge).sqrt ≤
        Matrix.trace (o3Matrix_posSemidef (a := 3 / 8) (by norm_num)).sqrt :=
      trace_psdSqrt_o3_mono ha_ge (ha_d4 hd4)
    have ho3_lt : Matrix.trace (o3Matrix_posSemidef (a := 3 / 8) (by norm_num)).sqrt < 1.8057311 := by
      apply trace_psdSqrt_o3_lt_of_poly (by norm_num)
      · exact sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
      · have hr : Real.sqrt ((3 / 8 : ℝ) / 8 - 1 / 32) < 0.1250001 :=
          sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
        linarith
    have h5s2 : (5 : ℝ) / Real.sqrt 2 = 5 * (1 / Real.sqrt 2) := by ring
    linarith [inv_sqrt2_gt]
  have hnum6_d3 : G.degree w = 3 → 6 ≤ L → blockDelta G (chainVertices G w u) < -0.126449 := by
    intro hd3 hL6
    have hq_nn : 0 ≤ fourBlockQ * (((L - 6) / 4 : ℕ) : ℝ) :=
      mul_nonneg (by linarith [fourBlockQ_gt]) (by positivity)
    have h6 := hcase6 hL6
    rw [hd3] at h6
    linarith [e1Excess_three_lt, tailT5Excess_lt]
  have hnum6_d4 : 4 ≤ G.degree w → 6 ≤ L → blockDelta G (chainVertices G w u) < -0.159574 := by
    intro hd4 hL6
    have hq_nn : 0 ≤ fourBlockQ * (((L - 6) / 4 : ℕ) : ℝ) :=
      mul_nonneg (by linarith [fourBlockQ_gt]) (by positivity)
    have he4 := (e1Excess_anti (by omega : 1 ≤ 4) hd4).trans_lt e1Excess_four_lt
    linarith [hcase6 hL6, tailT5Excess_lt]
  refine ⟨?_, ?_, hnum5_d3, ?_, hnum4_d4, hnum5_d4, hcase6⟩
  · intro hd3
    have hcases : L = 3 ∨ L = 4 ∨ L = 5 ∨ 6 ≤ L := by omega
    rcases hcases with h | h | h | h
    · exact hnum3_d3 hd3 h
    · linarith [hnum4_d3 hd3 h]
    · linarith [hnum5_d3 hd3 h]
    · linarith [hnum6_d3 hd3 h]
  · intro hd3 hL4
    have hcases : L = 4 ∨ L = 5 ∨ 6 ≤ L := by omega
    rcases hcases with h | h | h
    · exact hnum4_d3 hd3 h
    · linarith [hnum5_d3 hd3 h]
    · linarith [hnum6_d3 hd3 h]
  · intro hd4
    have hcases : L = 3 ∨ L = 4 ∨ L = 5 ∨ 6 ≤ L := by omega
    rcases hcases with h | h | h | h
    · exact hnum3_d4 hd4 h
    · linarith [hnum4_d4 hd4 h]
    · linarith [hnum5_d4 hd4 h]
    · linarith [hnum6_d4 hd4 h]

end Lemma32

end RandicEnergy
