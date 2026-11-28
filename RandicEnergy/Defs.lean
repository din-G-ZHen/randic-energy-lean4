import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import RandicEnergy.AnalyticBounds

/-!
# Core Definitions: Randić Matrix, Randić Energy, Graph Families, and the GFB Conjecture

This module formalizes Section 1 of the paper:
- The Randić matrix $R(G) = D(G)^{-1/2} A(G) D(G)^{-1/2}$ of a finite simple graph $G$.
- The nuclear (trace) norm $\|M\|_* = \operatorname{tr}((M^\top M)^{1/2})$ and Frobenius norm $\|M\|_F$.
- The Randić energy $\operatorname{RE}(G) = \sum_{i=1}^n |\rho_i|$ and general Randić index $R_{-1}(G)$.
- Explicit graph families: paths $P_n$, cycles $C_m$, stars $K_{1,s}$, $p$-suns $S_p$,
  $(p,q)$-double suns $DS_{p,q}$, $L$-subdivided double suns $DS_{p,q}^{(L)}$, and lollipops $L_{m,1}$.
- The Gutman–Furtula–Bozkurt Conjecture (Conjecture 1.2).
-/

namespace RandicEnergy

open scoped Matrix BigOperators

/-! ## 1. Matrix Norms: Nuclear Norm and Frobenius Norm -/

/-- Over `ℝ`, a matrix is Hermitian iff it is symmetric. -/
lemma isHermitian_real_iff {n : Type*} {A : Matrix n n ℝ} : A.IsHermitian ↔ A.IsSymm := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.IsSymm]

/-- Direct proof that $M^\dagger M = M^\top M$ is positive semidefinite over `ℝ`. -/
lemma posSemidef_conjTranspose_mul_self_real {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : (Mᴴ * M).PosSemidef := by
  refine ⟨Matrix.isHermitian_transpose_mul_self M, fun x => ?_⟩
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- Nuclear (trace) norm $\|M\|_* = \operatorname{tr}((M^\top M)^{1/2})$ of a real matrix. -/
noncomputable def nuclearNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : ℝ :=
  Matrix.trace (posSemidef_conjTranspose_mul_self_real M).sqrt

/-- Squared Frobenius norm $\|M\|_F^2 = \sum_{i,j} M_{ij}^2$ of a real matrix. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (M i j) ^ 2

/-- Frobenius norm $\|M\|_F = \sqrt{\sum_{i,j} M_{ij}^2}$ of a real matrix. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  Real.sqrt (frobNormSq M)

lemma frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

lemma frobNormSq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : frobNormSq M = Matrix.trace (Mᵀ * M) := by
  unfold frobNormSq Matrix.trace
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.mul_apply, sq]

/-! ## 2. Randić Matrix, Randić Energy, and $R_{-1}(G)$ -/

/-- The Randić matrix $R(G)$ of a finite simple graph $G$, with $(u, v)$-entry
    $(d_u d_v)^{-1/2}$ if $u \sim v$ and $0$ otherwise. -/
noncomputable def randicMatrix {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  fun u v =>
    if G.Adj u v then
      1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ))
    else 0

@[simp]
lemma randicMatrix_diag {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    randicMatrix G v v = 0 := by
  simp [randicMatrix, G.loopless v]

lemma randicMatrix_isSymm {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (randicMatrix G).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, randicMatrix]
  by_cases h : G.Adj v u
  · rw [if_pos h, if_pos h.symm, mul_comm (G.degree v : ℝ)]
  · have h' : ¬G.Adj u v := fun huv => h huv.symm
    rw [if_neg h, if_neg h']

lemma randicMatrix_isHermitian {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (randicMatrix G).IsHermitian :=
  isHermitian_real_iff.mpr (randicMatrix_isSymm G)

/-- The Randić energy $\operatorname{RE}(G) = \sum_{i=1}^n |\rho_i|$ of a finite simple graph $G$,
    defined directly as the sum of the absolute values of the eigenvalues of $R(G)$. -/
noncomputable def randicEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ i : V, |(randicMatrix_isHermitian G).eigenvalues i|

/-- General Randić index $R_{-1}(G) = \sum_{uv \in E(G)} \frac{1}{d_u d_v}$. -/
noncomputable def randicIndexMinusOne {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    if G.Adj u v then 1 / ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0

lemma trace_randicMatrix_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix.trace ((randicMatrix G) ^ 2) = 2 * randicIndexMinusOne G := by
  unfold randicIndexMinusOne
  rw [← mul_assoc, (by norm_num : (2 : ℝ) * (1 / 2) = 1), one_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sq, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v
  · have hs : G.Adj v u := h.symm
    simp only [randicMatrix, if_pos h, if_pos hs, mul_comm (G.degree v : ℝ)]
    have hprod_nonneg : 0 ≤ (G.degree u : ℝ) * (G.degree v : ℝ) := by positivity
    rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hprod_nonneg]
  · simp only [randicMatrix, if_neg h, zero_mul]

/-- Graph isomorphism preserves vertex degrees. -/
lemma degree_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (u : V) :
    G.degree u = H.degree (e u) := by
  classical
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
  · intro v hv
    rw [G.mem_neighborFinset] at hv
    rw [H.mem_neighborFinset]
    exact e.map_rel_iff.mpr hv
  · intro v₁ _ v₂ _ heq
    exact e.injective heq
  · intro w hw
    rw [H.mem_neighborFinset] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [G.mem_neighborFinset, ← e.map_rel_iff, e.apply_symm_apply]
    exact hw

/-- Invariance of Randić matrix under graph isomorphism. -/
lemma randicMatrix_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    randicMatrix G = (randicMatrix H).submatrix e e := by
  ext u v
  simp only [Matrix.submatrix_apply, randicMatrix]
  by_cases h : G.Adj u v
  · have h' : H.Adj (e u) (e v) := e.map_rel_iff.mpr h
    rw [if_pos h, if_pos h', degree_eq_of_iso e u, degree_eq_of_iso e v]
  · have h' : ¬H.Adj (e u) (e v) := fun hh => h (e.map_rel_iff.mp hh)
    rw [if_neg h, if_neg h']

/-! ## 3. Vertex Degree Subsets and Structural Graph Classes -/

/-- The set $V_{\ge 3}(G) = \{v \in V(G) : d_v \ge 3\}$ of hubs of $G$. -/
def hubFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v => 3 ≤ G.degree v

/-- Number of hubs $|V_{\ge 3}(G)|$. -/
def hubCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (hubFinset G).card

/-- Predicate that $G$ contains no $(1,2)$-edge (an edge between a vertex of degree $1$ and a vertex of degree $2$). -/
def HasNo12Edge {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v : V, G.Adj u v → ¬(G.degree u = 1 ∧ G.degree v = 2)

/-- Predicate that $G$ is a chemical graph ($\Delta(G) \le 4$). -/
def IsChemicalGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v ≤ 4

/-! ## 4. Canonical Extremal and Reference Graph Families (Definition 1.1) -/

/-- Path graph $P_n$ on `Fin n`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  symm _ _ h := h.symm
  loopless i h := by omega

instance (n : ℕ) : DecidableRel (pathGraph n).Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val + 1 = j.val) ∨ (j.val + 1 = i.val)))

/-- Cycle graph $C_m$ on `Fin m` ($m \ge 3$). -/
def cycleGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ (((i.val + 1) % m = j.val) ∨ ((j.val + 1) % m = i.val))
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

instance (m : ℕ) : DecidableRel (cycleGraph m).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (((i.val + 1) % m = j.val) ∨ ((j.val + 1) % m = i.val))))

/-- Star graph $K_{1,s}$ on `Fin (s + 1)` with hub `0`. -/
def starGraph (s : ℕ) : SimpleGraph (Fin (s + 1)) where
  Adj i j := (i.val = 0 ∧ 0 < j.val) ∨ (j.val = 0 ∧ 0 < i.val)
  symm _ _ h := h.symm
  loopless _ h := by omega

instance (s : ℕ) : DecidableRel (starGraph s).Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val = 0 ∧ 0 < j.val) ∨ (j.val = 0 ∧ 0 < i.val)))

/-- The $p$-sun $S_p$ of odd order $2p + 1$: central hub `0` with $p$ pendant $P_2$-paths
    `(0 — (2k+1) — (2k+2))` for `0 ≤ k < p`. -/
def sunAdj (p : ℕ) (i j : Fin (2 * p + 1)) : Prop :=
  (i.val = 0 ∧ j.val % 2 = 1) ∨
  (j.val = 0 ∧ i.val % 2 = 1) ∨
  (0 < i.val ∧ i.val % 2 = 1 ∧ j.val = i.val + 1) ∨
  (0 < j.val ∧ j.val % 2 = 1 ∧ i.val = j.val + 1)

instance (p : ℕ) : DecidableRel (sunAdj p) := fun i j => by
  unfold sunAdj; infer_instance

def sunGraph (p : ℕ) : SimpleGraph (Fin (2 * p + 1)) where
  Adj := sunAdj p
  symm i j h := by
    unfold sunAdj at h ⊢
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))
  loopless i h := by
    unfold sunAdj at h
    omega

instance (p : ℕ) : DecidableRel (sunGraph p).Adj := inferInstanceAs (DecidableRel (sunAdj p))

/-- Directed adjacency helper for $DS_{p,q}^{(L)}$ on `Fin (2 * (p + q + 1) + L)`. -/
def sdsDirAdj (p q L : ℕ) (a b : ℕ) : Prop :=
  let w2 := 2 * p + 1
  let base := 2 * (p + q + 1)
  (a = 0 ∧ 1 ≤ b ∧ b ≤ 2 * p ∧ b % 2 = 1) ∨
  (1 ≤ a ∧ a ≤ 2 * p ∧ a % 2 = 1 ∧ b = a + 1) ∨
  (a = w2 ∧ w2 + 1 ≤ b ∧ b ≤ w2 + 2 * q ∧ (b - w2) % 2 = 1) ∨
  (w2 + 1 ≤ a ∧ a ≤ w2 + 2 * q ∧ (a - w2) % 2 = 1 ∧ b = a + 1) ∨
  (L = 0 ∧ a = 0 ∧ b = w2) ∨
  (1 ≤ L ∧ a = 0 ∧ b = base) ∨
  (1 ≤ L ∧ base ≤ a ∧ a + 1 < base + L ∧ b = a + 1) ∨
  (1 ≤ L ∧ a + 1 = base + L ∧ b = w2)

instance (p q L : ℕ) (a b : ℕ) : Decidable (sdsDirAdj p q L a b) := by
  unfold sdsDirAdj; infer_instance

lemma sdsDirAdj_irrefl (p q L a : ℕ) : ¬sdsDirAdj p q L a a := by
  unfold sdsDirAdj
  dsimp only
  omega

/-- The $L$-subdivided $(p,q)$-double sun $DS_{p,q}^{(L)}$ of order $2(p + q + 1) + L$. -/
def subdividedDoubleSunGraph (p q L : ℕ) : SimpleGraph (Fin (2 * (p + q + 1) + L)) where
  Adj i j := sdsDirAdj p q L i.val j.val ∨ sdsDirAdj p q L j.val i.val
  symm _ _ h := h.symm
  loopless i h := by
    rcases h with h1 | h2
    · exact sdsDirAdj_irrefl p q L i.val h1
    · exact sdsDirAdj_irrefl p q L i.val h2

instance (p q L : ℕ) : DecidableRel (subdividedDoubleSunGraph p q L).Adj := fun i j =>
  inferInstanceAs (Decidable (sdsDirAdj p q L i.val j.val ∨ sdsDirAdj p q L j.val i.val))

/-- The $(p,q)$-double sun $DS_{p,q} = DS_{p,q}^{(0)}$ of even order $2(p + q + 1)$. -/
abbrev doubleSunGraph (p q : ℕ) : SimpleGraph (Fin (2 * (p + q + 1))) :=
  subdividedDoubleSunGraph p q 0

/-- The lollipop graph $L_{m, 1}$ of order $m + 1$ ($C_m$ on `0 .. m - 1` with pendant leaf `m` attached to `0`). -/
def lollipopGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj i j :=
    i ≠ j ∧
      ((i.val < m ∧ j.val < m ∧ (((i.val + 1) % m = j.val) ∨ ((j.val + 1) % m = i.val))) ∨
       (i.val = 0 ∧ j.val = m) ∨
       (j.val = 0 ∧ i.val = m))
  symm _ _ h := by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨hi, hj, hcyc⟩ | h1 | h2
    · exact Or.inl ⟨hj, hi, hcyc.symm⟩
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)
  loopless _ h := h.1 rfl

instance (m : ℕ) : DecidableRel (lollipopGraph m).Adj := fun i j => by
  unfold lollipopGraph; dsimp only; infer_instance

/-! ## 5. The Gutman–Furtula–Bozkurt Conjecture (Conjecture 1.2) -/

/-- Extremal reference Randić energy $\operatorname{RE}_{\mathrm{ref}}(n)$ from Conjecture 1.2:
    - For odd $n$, $\operatorname{RE}(S_{(n-1)/2})$;
    - For even $n$, $\operatorname{RE}(DS_{\lfloor(n-2)/4\rfloor, \lceil(n-2)/4\rceil})$. -/
noncomputable def gfbRef (n : ℕ) : ℝ :=
  if n % 2 = 1 then
    randicEnergy (sunGraph ((n - 1) / 2))
  else
    randicEnergy (doubleSunGraph ((n - 2) / 4) ((n - 2) / 2 - (n - 2) / 4))

/-- Statement that Conjecture 1.2 holds for a finite graph $G$. -/
def GFBConjectureHolds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  randicEnergy G ≤ gfbRef (Fintype.card V)

/-- Statement that Conjecture 1.2 holds strictly for a finite graph $G$. -/
def GFBConjectureStrict {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  randicEnergy G < gfbRef (Fintype.card V)

end RandicEnergy
