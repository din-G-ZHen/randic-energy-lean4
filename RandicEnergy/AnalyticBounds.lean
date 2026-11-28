import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Analytical Radical, Concavity-Tangent, and Trigonometric Bounds

This module establishes all continuous optimization bounds, exact radical enclosures,
concave tangent-line certificates, cubic polynomial root certificates (for $P_5$),
and trigonometric tail bounds used across Sections 2–5 of the paper.
-/

namespace RandicEnergy

/-! ## 1. Elementary Square-Root Enclosure and Algebraic Tangent Lemmas -/

lemma sqrt_lt_of_sq_lt {a b : ℝ} (hb : 0 < b) (h : a < b ^ 2) : Real.sqrt a < b := by
  by_cases ha : 0 ≤ a
  · calc Real.sqrt a < Real.sqrt (b ^ 2) := Real.sqrt_lt_sqrt ha h
      _ = b := Real.sqrt_sq hb.le
  · push_neg at ha
    rw [Real.sqrt_eq_zero_of_nonpos ha.le]
    exact hb

lemma lt_sqrt_of_sq_lt {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < b) : a < Real.sqrt b := by
  calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
    _ < Real.sqrt b := Real.sqrt_lt_sqrt (sq_nonneg a) h

lemma sqrt_le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ b ^ 2) : Real.sqrt a ≤ b := by
  by_cases ha : 0 ≤ a
  · calc Real.sqrt a ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt h
      _ = b := Real.sqrt_sq hb
  · push_neg at ha
    rw [Real.sqrt_eq_zero_of_nonpos ha.le]
    exact hb

lemma le_sqrt_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ b) : a ≤ Real.sqrt b := by
  calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
    _ ≤ Real.sqrt b := Real.sqrt_le_sqrt h

/-- Exact algebraic tangent upper bound for `Real.sqrt` on `[0, ∞)`. -/
lemma sqrt_le_tangent {u u₀ : ℝ} (hu : 0 ≤ u) (hu₀ : 0 < u₀) :
    Real.sqrt u ≤ Real.sqrt u₀ + (u - u₀) / (2 * Real.sqrt u₀) := by
  have hsq : 0 < 2 * Real.sqrt u₀ := by positivity
  rw [← sub_nonneg]
  have key : Real.sqrt u₀ + (u - u₀) / (2 * Real.sqrt u₀) - Real.sqrt u =
      (Real.sqrt u - Real.sqrt u₀) ^ 2 / (2 * Real.sqrt u₀) := by
    rw [eq_div_iff hsq.ne']
    have hdiv : (u - u₀) / (2 * Real.sqrt u₀) * (2 * Real.sqrt u₀) = u - u₀ :=
      div_mul_cancel₀ (u - u₀) hsq.ne'
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hu₀.le]
  rw [key]
  exact div_nonneg (sq_nonneg _) hsq.le

/-! ## 2. High-Precision Certified Enclosures of Fundamental Radicals -/

lemma sqrt2_gt : (1.41421356237 : ℝ) < Real.sqrt 2 :=
  lt_sqrt_of_sq_lt (by norm_num) (by norm_num)

lemma sqrt2_lt : Real.sqrt 2 < (1.4142135624 : ℝ) :=
  sqrt_lt_of_sq_lt (by norm_num) (by norm_num)

lemma inv_sqrt2_gt : (0.70710678118 : ℝ) < 1 / Real.sqrt 2 := by
  have hpos : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 < (1.414213562374 : ℝ) := sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  rw [lt_div_iff₀ hpos]
  linarith

lemma inv_sqrt2_lt : 1 / Real.sqrt 2 < (0.7071067813 : ℝ) := by
  have hpos : 0 < Real.sqrt 2 := by positivity
  rw [div_lt_iff₀ hpos]
  linarith [sqrt2_gt]

lemma sqrt3_gt : (1.7320508075 : ℝ) < Real.sqrt 3 :=
  lt_sqrt_of_sq_lt (by norm_num) (by norm_num)

lemma sqrt3_lt : Real.sqrt 3 < (1.7320508076 : ℝ) :=
  sqrt_lt_of_sq_lt (by norm_num) (by norm_num)

lemma sqrt5_gt : (2.2360679774 : ℝ) < Real.sqrt 5 :=
  lt_sqrt_of_sq_lt (by norm_num) (by norm_num)

lemma sqrt5_lt : Real.sqrt 5 < (2.2360679775 : ℝ) :=
  sqrt_lt_of_sq_lt (by norm_num) (by norm_num)

lemma sqrt6_gt : (2.4494897427 : ℝ) < Real.sqrt 6 :=
  lt_sqrt_of_sq_lt (by norm_num) (by norm_num)

lemma sqrt6_lt : Real.sqrt 6 < (2.4494897428 : ℝ) :=
  sqrt_lt_of_sq_lt (by norm_num) (by norm_num)

lemma sqrt7_gt : (2.6457513110 : ℝ) < Real.sqrt 7 :=
  lt_sqrt_of_sq_lt (by norm_num) (by norm_num)

lemma sqrt7_lt : Real.sqrt 7 < (2.6457513111 : ℝ) :=
  sqrt_lt_of_sq_lt (by norm_num) (by norm_num)

/-! ## 3. Constants $e_1(d)$, $Q$, $\Delta(T_5)$, and GFB Thresholds -/

/-- Endpoint excess function $e_1(d) = \sqrt{1/4 + 1/(2d)} - 1/\sqrt{2}$ from Lemma 3.2. -/
noncomputable def e1Excess (d : ℕ) : ℝ :=
  Real.sqrt (1 / 4 + 1 / (2 * (d : ℝ))) - 1 / Real.sqrt 2

/-- Distance-2 four-block saving constant $Q = 2\sqrt{2} - 1 - \sqrt{3}$ from Lemma 3.2. -/
noncomputable def fourBlockQ : ℝ :=
  2 * Real.sqrt 2 - 1 - Real.sqrt 3

/-- Five-vertex pendant tail excess $\Delta(T_5)$ from Lemma 3.2(iii). -/
noncomputable def tailT5Excess : ℝ :=
  Real.sqrt (5 + 2 * Real.sqrt 5) / 2 + (1 + Real.sqrt 3 - 5) / Real.sqrt 2

lemma e1Excess_three_lt : e1Excess 3 < -0.061609 := by
  unfold e1Excess
  have hs : Real.sqrt (1 / 4 + 1 / (2 * (3 : ℝ))) < 0.64549723 :=
    sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  linarith [inv_sqrt2_gt]

lemma e1Excess_four_lt : e1Excess 4 < -0.094734 := by
  unfold e1Excess
  have hs : Real.sqrt (1 / 4 + 1 / (2 * (4 : ℝ))) < 0.61237244 :=
    sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  linarith [inv_sqrt2_gt]

lemma e1Excess_anti {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (h : d₁ ≤ d₂) :
    e1Excess d₂ ≤ e1Excess d₁ := by
  unfold e1Excess
  have h1 : (0 : ℝ) < 2 * (d₁ : ℝ) := by positivity
  have h2 : (2 * (d₁ : ℝ)) ≤ 2 * (d₂ : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 h
  have hdiv : 1 / (2 * (d₂ : ℝ)) ≤ 1 / (2 * (d₁ : ℝ)) := one_div_le_one_div_of_le h1 h2
  linarith [Real.sqrt_le_sqrt (by linarith : (1 : ℝ) / 4 + 1 / (2 * d₂) ≤ 1 / 4 + 1 / (2 * d₁))]

lemma fourBlockQ_gt : (0.096376 : ℝ) < fourBlockQ := by
  unfold fourBlockQ
  linarith [sqrt2_gt, sqrt3_lt]

lemma tailT5Excess_lt : tailT5Excess < -0.064840 := by
  unfold tailT5Excess
  have hs : Real.sqrt (5 + 2 * Real.sqrt 5) < 3.07768354 := by
    apply sqrt_lt_of_sq_lt (by norm_num)
    linarith [sqrt5_lt]
  have hdiv : (1 + Real.sqrt 3 - 5) / Real.sqrt 2 < -1.60368220 := by
    have hpos : 0 < Real.sqrt 2 := by positivity
    rw [div_lt_iff₀ hpos]
    linarith [sqrt2_lt, sqrt3_lt]
  linarith

lemma inv_sqrt3_sub_inv_sqrt2_lt : 1 / Real.sqrt 3 - 1 / Real.sqrt 2 < -0.129756 := by
  have h3 : 1 / Real.sqrt 3 < 0.57735027 := by
    have hpos : 0 < Real.sqrt 3 := by positivity
    rw [div_lt_iff₀ hpos]
    linarith [sqrt3_gt]
  linarith [inv_sqrt2_gt]

lemma tau_odd_val : 3 / Real.sqrt 2 - 2 < 0.121321 ∧ (0.121320 : ℝ) < 3 / Real.sqrt 2 - 2 := by
  have heq : (3 : ℝ) / Real.sqrt 2 = 3 * (1 / Real.sqrt 2) := by ring
  constructor <;> linarith [inv_sqrt2_lt, inv_sqrt2_gt]

lemma tau_even_val : 3 * Real.sqrt 2 - 4 < 0.242641 ∧ (0.242640 : ℝ) < 3 * Real.sqrt 2 - 4 := by
  constructor <;> linarith [sqrt2_lt, sqrt2_gt]

/-! ## 4. Concave Radical Function $F_\gamma(\alpha)$ and Rational Tangent Certificates (Lemma 3.1) -/

/-- The univariate hub-excess envelope $F_\gamma(\alpha)$ from Equation (3.3). -/
noncomputable def FGamma (γ α : ℝ) : ℝ :=
  Real.sqrt ((1 + α) / 2) +
    Real.sqrt ((1 + α) / 2 + γ * (1 - α) + Real.sqrt (2 * γ * (1 - α))) -
    3 / Real.sqrt 2

/-- Algebraic concavity tangent upper bound for $F_\gamma(\alpha)$ on $[0, 1]$ at any $\alpha_0 \in (0, 1)$. -/
lemma FGamma_le_tangent {γ α₀ α : ℝ} (hγ : 0 < γ) (hα₀_lo : 0 < α₀) (hα₀_hi : α₀ < 1)
    (hα_lo : 0 ≤ α) (hα_hi : α ≤ 1) :
    let s₁ := Real.sqrt ((1 + α₀) / 2)
    let r₀ := Real.sqrt (2 * γ * (1 - α₀))
    let h₀ := (1 + α₀) / 2 + γ * (1 - α₀) + r₀
    let s₂ := Real.sqrt h₀
    let m₀ := 1 / 2 - γ - γ / r₀
    FGamma γ α ≤ (s₁ + s₂ - 3 / Real.sqrt 2) + (1 / (4 * s₁) + m₀ / (2 * s₂)) * (α - α₀) := by
  dsimp only
  unfold FGamma
  have hu₁ : 0 ≤ (1 + α) / 2 := by linarith
  have hu₁₀ : 0 < (1 + α₀) / 2 := by linarith
  have hv : 0 ≤ 2 * γ * (1 - α) := by nlinarith
  have hv₀ : 0 < 2 * γ * (1 - α₀) := by nlinarith
  have hb1_raw := sqrt_le_tangent hu₁ hu₁₀
  have hbin_raw := sqrt_le_tangent hv hv₀
  generalize hs₁_def : Real.sqrt ((1 + α₀) / 2) = s₁ at hb1_raw ⊢
  generalize hr₀_def : Real.sqrt (2 * γ * (1 - α₀)) = r₀ at hbin_raw ⊢
  have hs₁ : 0 < s₁ := by rw [← hs₁_def]; exact Real.sqrt_pos.mpr hu₁₀
  have hr₀ : 0 < r₀ := by rw [← hr₀_def]; exact Real.sqrt_pos.mpr hv₀
  have hh₀_pos : 0 < (1 + α₀) / 2 + γ * (1 - α₀) + r₀ := by nlinarith
  have hb1 : Real.sqrt ((1 + α) / 2) ≤ s₁ + (α - α₀) / (4 * s₁) := by
    have heq : ((1 + α) / 2 - (1 + α₀) / 2) / (2 * s₁) = (α - α₀) / (4 * s₁) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      ring
    linarith
  have hb_in : Real.sqrt (2 * γ * (1 - α)) ≤ r₀ - (γ / r₀) * (α - α₀) := by
    have heq : (2 * γ * (1 - α) - 2 * γ * (1 - α₀)) / (2 * r₀) = -(γ / r₀) * (α - α₀) := by
      have h2r : (2 * r₀ : ℝ) ≠ 0 := by positivity
      rw [div_eq_iff h2r]
      field_simp [hr₀.ne']
      ring
    linarith
  have hh_nonneg : 0 ≤ (1 + α) / 2 + γ * (1 - α) + Real.sqrt (2 * γ * (1 - α)) := by
    have : 0 ≤ γ * (1 - α) := by nlinarith
    have : 0 ≤ Real.sqrt (2 * γ * (1 - α)) := Real.sqrt_nonneg _
    linarith
  have hh_le_L : (1 + α) / 2 + γ * (1 - α) + Real.sqrt (2 * γ * (1 - α)) ≤
      ((1 + α₀) / 2 + γ * (1 - α₀) + r₀) + (1 / 2 - γ - γ / r₀) * (α - α₀) := by
    linarith
  have hL_nonneg : 0 ≤ ((1 + α₀) / 2 + γ * (1 - α₀) + r₀) + (1 / 2 - γ - γ / r₀) * (α - α₀) :=
    le_trans hh_nonneg hh_le_L
  have htan2 := sqrt_le_tangent hL_nonneg hh₀_pos
  generalize hs₂_def : Real.sqrt ((1 + α₀) / 2 + γ * (1 - α₀) + r₀) = s₂ at htan2 ⊢
  have hb2 : Real.sqrt ((1 + α) / 2 + γ * (1 - α) + Real.sqrt (2 * γ * (1 - α))) ≤
      s₂ + ((1 / 2 - γ - γ / r₀) / (2 * s₂)) * (α - α₀) := by
    have hle := Real.sqrt_le_sqrt hh_le_L
    have heq : (((1 + α₀) / 2 + γ * (1 - α₀) + r₀ + (1 / 2 - γ - γ / r₀) * (α - α₀)) -
        ((1 + α₀) / 2 + γ * (1 - α₀) + r₀)) / (2 * s₂) =
        ((1 / 2 - γ - γ / r₀) / (2 * s₂)) * (α - α₀) := by ring
    linarith
  have hcomb : (α - α₀) / (4 * s₁) + ((1 / 2 - γ - γ / r₀) / (2 * s₂)) * (α - α₀) =
      (1 / (4 * s₁) + (1 / 2 - γ - γ / r₀) / (2 * s₂)) * (α - α₀) := by ring
  linarith

/-- Affine function upper bound on a closed interval $[a, b]$. -/
lemma affine_le_max_endpoints {c m α₀ a b α : ℝ} (ha : a ≤ α) (hb : α ≤ b)
    {M : ℝ} (hL : c + m * (a - α₀) ≤ M) (hR : c + m * (b - α₀) ≤ M) :
    c + m * (α - α₀) ≤ M := by
  by_cases hm : 0 ≤ m
  · calc c + m * (α - α₀) ≤ c + m * (b - α₀) := by nlinarith
      _ ≤ M := hR
  · push_neg at hm
    calc c + m * (α - α₀) ≤ c + m * (a - α₀) := by nlinarith
      _ ≤ M := hL

/-- Lemma 3.1(iii): $F_{1/3}(\alpha) < -0.016826$ for all $\alpha \in [0, 1]$ (tangent at $\alpha_0 = 14/19$). -/
lemma FGamma_one_third_lt {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    FGamma (1 / 3) α < -0.016826 := by
  have htan := FGamma_le_tangent (γ := 1 / 3) (α₀ := 14 / 19)
    (by norm_num) (by norm_num) (by norm_num) h0 h1
  dsimp only at htan
  have hs₁_lo_raw : (0.93189111 : ℝ) < Real.sqrt ((1 + (14 / 19 : ℝ)) / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs₁_hi_raw : Real.sqrt ((1 + (14 / 19 : ℝ)) / 2) < (0.93189112 : ℝ) :=
    sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  have hr₀_lo_raw : (0.41885390 : ℝ) < Real.sqrt (2 * (1 / 3 : ℝ) * (1 - 14 / 19)) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr₀_hi_raw : Real.sqrt (2 * (1 / 3 : ℝ) * (1 - 14 / 19)) < (0.41885391 : ℝ) :=
    sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize hs₁_eq : Real.sqrt ((1 + (14 / 19 : ℝ)) / 2) = s₁ at htan hs₁_lo_raw hs₁_hi_raw
  generalize hr₀_eq : Real.sqrt (2 * (1 / 3 : ℝ) * (1 - 14 / 19)) = r₀ at htan hr₀_lo_raw hr₀_hi_raw
  have hs₂_lo_raw : (1.17260148 : ℝ) < Real.sqrt ((1 + (14 / 19 : ℝ)) / 2 + (1 / 3 : ℝ) * (1 - 14 / 19) + r₀) := by
    apply lt_sqrt_of_sq_lt (by norm_num); linarith
  have hs₂_hi_raw : Real.sqrt ((1 + (14 / 19 : ℝ)) / 2 + (1 / 3 : ℝ) * (1 - 14 / 19) + r₀) < (1.17260150 : ℝ) := by
    apply sqrt_lt_of_sq_lt (by norm_num); linarith
  generalize hs₂_eq : Real.sqrt ((1 + (14 / 19 : ℝ)) / 2 + (1 / 3 : ℝ) * (1 - 14 / 19) + r₀) = s₂ at htan hs₂_lo_raw hs₂_hi_raw
  have hd1_lo : (0.26827168 : ℝ) < 1 / (4 * s₁) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hd1_hi : 1 / (4 * s₁) < (0.26827170 : ℝ) := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hdiv_r0_hi : (1 / 3 : ℝ) / r₀ < 0.79582245 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hdiv_r0_lo : (0.79582240 : ℝ) < (1 / 3 : ℝ) / r₀ := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hd2_lo : (-0.26827355 : ℝ) < (1 / 2 - 1 / 3 - (1 / 3) / r₀) / (2 * s₂) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hd2_hi : (1 / 2 - 1 / 3 - (1 / 3) / r₀) / (2 * s₂) < (-0.26827330 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hc_hi : s₁ + s₂ - 3 / Real.sqrt 2 < -0.01682770 := by
    have : (3 : ℝ) / Real.sqrt 2 = 3 * (1 / Real.sqrt 2) := by ring
    linarith [inv_sqrt2_gt]
  have hbound : (s₁ + s₂ - 3 / Real.sqrt 2) +
      (1 / (4 * s₁) + (1 / 2 - 1 / 3 - (1 / 3) / r₀) / (2 * s₂)) * (α - 14 / 19) ≤ -0.0168261 := by
    apply affine_le_max_endpoints h0 h1 <;> linarith
  linarith

/-- Lemma 3.1(iv): $F_{1/2}(\alpha) < 0.051864$ for all $\alpha \in [0, 1]$ (tangent at $\alpha_0 = 13/24$). -/
lemma FGamma_one_half_lt {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    FGamma (1 / 2) α < 0.051864 := by
  have htan := FGamma_le_tangent (γ := 1 / 2) (α₀ := 13 / 24)
    (by norm_num) (by norm_num) (by norm_num) h0 h1
  dsimp only at htan
  have hs₁_lo_raw : (0.87797114 : ℝ) < Real.sqrt ((1 + (13 / 24 : ℝ)) / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs₁_hi_raw : Real.sqrt ((1 + (13 / 24 : ℝ)) / 2) < (0.87797116 : ℝ) :=
    sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  have hr₀_lo_raw : (0.67700319 : ℝ) < Real.sqrt (2 * (1 / 2 : ℝ) * (1 - 13 / 24)) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr₀_hi_raw : Real.sqrt (2 * (1 / 2 : ℝ) * (1 - 13 / 24)) < (0.67700321 : ℝ) :=
    sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize hs₁_eq : Real.sqrt ((1 + (13 / 24 : ℝ)) / 2) = s₁ at htan hs₁_lo_raw hs₁_hi_raw
  generalize hr₀_eq : Real.sqrt (2 * (1 / 2 : ℝ) * (1 - 13 / 24)) = r₀ at htan hr₀_lo_raw hr₀_hi_raw
  have hs₂_lo_raw : (1.29499157 : ℝ) < Real.sqrt ((1 + (13 / 24 : ℝ)) / 2 + (1 / 2 : ℝ) * (1 - 13 / 24) + r₀) := by
    apply lt_sqrt_of_sq_lt (by norm_num); linarith
  have hs₂_hi_raw : Real.sqrt ((1 + (13 / 24 : ℝ)) / 2 + (1 / 2 : ℝ) * (1 - 13 / 24) + r₀) < (1.29499160 : ℝ) := by
    apply sqrt_lt_of_sq_lt (by norm_num); linarith
  generalize hs₂_eq : Real.sqrt ((1 + (13 / 24 : ℝ)) / 2 + (1 / 2 : ℝ) * (1 - 13 / 24) + r₀) = s₂ at htan hs₂_lo_raw hs₂_hi_raw
  have hd1_lo : (0.28474738 : ℝ) < 1 / (4 * s₁) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hd1_hi : 1 / (4 * s₁) < (0.28474742 : ℝ) := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hdiv_r0_hi : (1 / 2 : ℝ) / r₀ < 0.73854896 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hdiv_r0_lo : (0.73854893 : ℝ) < (1 / 2 : ℝ) / r₀ := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hd2_lo : (-0.28515590 : ℝ) < (1 / 2 - 1 / 2 - (1 / 2) / r₀) / (2 * s₂) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hd2_hi : (1 / 2 - 1 / 2 - (1 / 2) / r₀) / (2 * s₂) < (-0.28515587 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hc_hi : s₁ + s₂ - 3 / Real.sqrt 2 < 0.05164243 := by
    have : (3 : ℝ) / Real.sqrt 2 = 3 * (1 / Real.sqrt 2) := by ring
    linarith [inv_sqrt2_gt]
  have hbound : (s₁ + s₂ - 3 / Real.sqrt 2) +
      (1 / (4 * s₁) + (1 / 2 - 1 / 2 - (1 / 2) / r₀) / (2 * s₂)) * (α - 13 / 24) ≤ 0.05186395 := by
    apply affine_le_max_endpoints h0 h1 <;> linarith
  linarith

/-- Theorem 3.3(b): $F_{1/2}(\alpha) < 0.038840$ for all $\alpha \in [3/4, 1]$ (tangent at $\alpha_0 = 3/4$). -/
lemma FGamma_one_half_ge_three_fourths_lt {α : ℝ} (h0 : 3 / 4 ≤ α) (h1 : α ≤ 1) :
    FGamma (1 / 2) α < 0.038840 := by
  have htan := FGamma_le_tangent (γ := 1 / 2) (α₀ := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) h1
  dsimp only at htan
  have hr₀_eq : Real.sqrt (2 * (1 / 2 : ℝ) * (1 - 3 / 4)) = 1 / 2 := by
    have : (2 : ℝ) * (1 / 2) * (1 - 3 / 4) = (1 / 2) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [hr₀_eq] at htan
  have hs₁_lo_raw : (0.9354143 : ℝ) < Real.sqrt ((1 + (3 / 4 : ℝ)) / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs₁_hi_raw : Real.sqrt ((1 + (3 / 4 : ℝ)) / 2) < (0.9354144 : ℝ) :=
    sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  have hs₂_lo_raw : (1.2247448 : ℝ) < Real.sqrt ((1 + (3 / 4 : ℝ)) / 2 + (1 / 2 : ℝ) * (1 - 3 / 4) + 1 / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs₂_hi_raw : Real.sqrt ((1 + (3 / 4 : ℝ)) / 2 + (1 / 2 : ℝ) * (1 - 3 / 4) + 1 / 2) < (1.2247449 : ℝ) :=
    sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize hs₁_eq : Real.sqrt ((1 + (3 / 4 : ℝ)) / 2) = s₁ at htan hs₁_lo_raw hs₁_hi_raw
  generalize hs₂_eq : Real.sqrt ((1 + (3 / 4 : ℝ)) / 2 + (1 / 2 : ℝ) * (1 - 3 / 4) + 1 / 2) = s₂ at htan hs₂_lo_raw hs₂_hi_raw
  have hd1_hi : 1 / (4 * s₁) < 0.2672613 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hd2_hi : ((1 / 2 : ℝ) - 1 / 2 - (1 / 2) / (1 / 2)) / (2 * s₂) < -0.4082482 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hc_hi : s₁ + s₂ - 3 / Real.sqrt 2 < 0.0388390 := by
    have : (3 : ℝ) / Real.sqrt 2 = 3 * (1 / Real.sqrt 2) := by ring
    linarith [inv_sqrt2_gt]
  nlinarith

/-- Theorem 3.3(b): $F_{5/12}(\alpha) < 0.016497$ for all $\alpha \in [0, 1]$ (tangent at $\alpha_0 = 9/14$). -/
lemma FGamma_five_twelfths_lt {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    FGamma (5 / 12) α < 0.016497 := by
  have htan := FGamma_le_tangent (γ := 5 / 12) (α₀ := 9 / 14)
    (by norm_num) (by norm_num) (by norm_num) h0 h1
  dsimp only at htan
  have hs₁_lo_raw : (0.90632696 : ℝ) < Real.sqrt ((1 + (9 / 14 : ℝ)) / 2) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hs₁_hi_raw : Real.sqrt ((1 + (9 / 14 : ℝ)) / 2) < (0.90632698 : ℝ) :=
    sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  have hr₀_lo_raw : (0.54554472 : ℝ) < Real.sqrt (2 * (5 / 12 : ℝ) * (1 - 9 / 14)) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr₀_hi_raw : Real.sqrt (2 * (5 / 12 : ℝ) * (1 - 9 / 14)) < (0.54554473 : ℝ) :=
    sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize hs₁_eq : Real.sqrt ((1 + (9 / 14 : ℝ)) / 2) = s₁ at htan hs₁_lo_raw hs₁_hi_raw
  generalize hr₀_eq : Real.sqrt (2 * (5 / 12 : ℝ) * (1 - 9 / 14)) = r₀ at htan hr₀_lo_raw hr₀_hi_raw
  have hs₂_lo_raw : (1.23117131 : ℝ) < Real.sqrt ((1 + (9 / 14 : ℝ)) / 2 + (5 / 12 : ℝ) * (1 - 9 / 14) + r₀) := by
    apply lt_sqrt_of_sq_lt (by norm_num); linarith
  have hs₂_hi_raw : Real.sqrt ((1 + (9 / 14 : ℝ)) / 2 + (5 / 12 : ℝ) * (1 - 9 / 14) + r₀) < (1.23117133 : ℝ) := by
    apply sqrt_lt_of_sq_lt (by norm_num); linarith
  generalize hs₂_eq : Real.sqrt ((1 + (9 / 14 : ℝ)) / 2 + (5 / 12 : ℝ) * (1 - 9 / 14) + r₀) = s₂ at htan hs₂_lo_raw hs₂_hi_raw
  have hd1_lo : (0.27583863 : ℝ) < 1 / (4 * s₁) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hd1_hi : 1 / (4 * s₁) < (0.27583865 : ℝ) := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hdiv_r0_hi : (5 / 12 : ℝ) / r₀ < 0.76376263 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hdiv_r0_lo : (0.76376260 : ℝ) < (5 / 12 : ℝ) / r₀ := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hd2_lo : (-0.27633414 : ℝ) < (1 / 2 - 5 / 12 - (5 / 12) / r₀) / (2 * s₂) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hd2_hi : (1 / 2 - 5 / 12 - (5 / 12) / r₀) / (2 * s₂) < (-0.27633410 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hc_hi : s₁ + s₂ - 3 / Real.sqrt 2 < 0.01617800 := by
    have : (3 : ℝ) / Real.sqrt 2 = 3 * (1 / Real.sqrt 2) := by ring
    linarith [inv_sqrt2_gt]
  have hbound : (s₁ + s₂ - 3 / Real.sqrt 2) +
      (1 / (4 * s₁) + (1 / 2 - 5 / 12 - (5 / 12) / r₀) / (2 * s₂)) * (α - 9 / 14) ≤ 0.01649690 := by
    apply affine_le_max_endpoints h0 h1 <;> linarith
  linarith

/-! ## 5. Two-Variable Triangle $\Omega$ Concavity Extrema (Lemma 3.1(i)) -/

/-- Lemma 3.1(i) on $\Omega = \{0 \le \beta \le 1/3,\; \beta \le \alpha \le 1 - 2\beta\}$ for $\gamma = 1/3$. -/
lemma omega_vertex_max_r0 {α β : ℝ} (hβ0 : 0 ≤ β) (hβα : β ≤ α) (hsum : α + 2 * β ≤ 1) :
    Real.sqrt ((1 + α) / 2 + β + (1 - α - β) / 3 + Real.sqrt (2 * (β + (1 - α - β) / 3))) +
      Real.sqrt ((1 + α) / 2 + β + Real.sqrt (2 * β)) - 2 * Real.sqrt 2 < -0.047502 := by
  have hu₁ : 0 ≤ 1 - α - 2 * β := by linarith
  have hu₂ : 0 ≤ α - β := by linarith
  have hv2 : 0 ≤ 2 * β := by linarith
  have hv20 : (0 : ℝ) < 2 * (1 / 3) := by norm_num
  have htan2 := sqrt_le_tangent hv2 hv20
  have hr₂_lo_raw : (0.816496580 : ℝ) < Real.sqrt (2 * (1 / 3 : ℝ)) := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr₂_hi_raw : Real.sqrt (2 * (1 / 3 : ℝ)) < (0.816496581 : ℝ) := sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize hr₂_eq : Real.sqrt (2 * (1 / 3 : ℝ)) = r₂ at htan2 hr₂_lo_raw hr₂_hi_raw
  have hh2_le : (1 + α) / 2 + β + Real.sqrt (2 * β) ≤ 1 + r₂ := by
    have hnonpos : (2 * β - 2 * (1 / 3 : ℝ)) / (2 * r₂) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  have hv1 : 0 ≤ 2 * (β + (1 - α - β) / 3) := by linarith
  have hv10 : (0 : ℝ) < 2 * (1 / 3 + (1 - 1 / 3 - 1 / 3) / 3) := by norm_num
  have htan1 := sqrt_le_tangent hv1 hv10
  have hr₁_lo_raw : (0.942809041 : ℝ) < Real.sqrt (2 * (1 / 3 + (1 - (1 / 3 : ℝ) - 1 / 3) / 3)) :=
    lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr₁_hi_raw : Real.sqrt (2 * (1 / 3 + (1 - (1 / 3 : ℝ) - 1 / 3) / 3)) < (0.942809042 : ℝ) :=
    sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize hr₁_eq : Real.sqrt (2 * (1 / 3 + (1 - (1 / 3 : ℝ) - 1 / 3) / 3)) = r₁ at htan1 hr₁_lo_raw hr₁_hi_raw
  have hh1_le : (1 + α) / 2 + β + (1 - α - β) / 3 + Real.sqrt (2 * (β + (1 - α - β) / 3)) ≤
      10 / 9 + r₁ := by
    have hmul : ((1 + α) / 2 + β + (1 - α - β) / 3 - 10 / 9) * (2 * r₁) +
        (2 * (β + (1 - α - β) / 3) - 2 * (1 / 3 + (1 - (1 / 3 : ℝ) - 1 / 3) / 3)) ≤ 0 := by
      have hid : ((1 + α) / 2 + β + (1 - α - β) / 3 - 10 / 9) * (2 * r₁) +
          (2 * (β + (1 - α - β) / 3) - 2 * (1 / 3 + (1 - (1 / 3 : ℝ) - 1 / 3) / 3)) =
          -(1 - α - 2 * β) * (5 * r₁ / 9 + 2 / 9) - (α - β) * (2 * r₁ / 9 + 8 / 9) := by ring
      rw [hid]
      nlinarith
    have hpos2r : 0 < 2 * r₁ := by linarith
    have hdiv : (2 * (β + (1 - α - β) / 3) - 2 * (1 / 3 + (1 - (1 / 3 : ℝ) - 1 / 3) / 3)) / (2 * r₁) ≤
        10 / 9 - ((1 + α) / 2 + β + (1 - α - β) / 3) := by
      rw [div_le_iff₀ hpos2r]
      linarith
    linarith
  have hs1 : Real.sqrt (10 / 9 + r₁) < 1.433150430 := by
    apply sqrt_lt_of_sq_lt (by norm_num); linarith
  have hs2 : Real.sqrt (1 + r₂) < 1.347774678 := by
    apply sqrt_lt_of_sq_lt (by norm_num); linarith
  have hle1 := Real.sqrt_le_sqrt hh1_le
  have hle2 := Real.sqrt_le_sqrt hh2_le
  generalize Real.sqrt ((1 + α) / 2 + β + (1 - α - β) / 3 + Real.sqrt (2 * (β + (1 - α - β) / 3))) = x₁ at hle1 ⊢
  generalize Real.sqrt ((1 + α) / 2 + β + Real.sqrt (2 * β)) = x₂ at hle2 ⊢
  generalize Real.sqrt (10 / 9 + r₁) = y₁ at hle1 hs1
  generalize Real.sqrt (1 + r₂) = y₂ at hle2 hs2
  linarith [sqrt2_gt]

/-- Lemma 3.1(i) on $\Omega = \{0 \le \beta \le 1/3,\; \beta \le \alpha \le 1 - 2\beta\}$ for $\gamma = 1/2$. -/
lemma omega_vertex_max_rk {α β : ℝ} (hβ0 : 0 ≤ β) (hβα : β ≤ α) (hsum : α + 2 * β ≤ 1) :
    Real.sqrt ((1 + α) / 2 + β + (1 - α - β) / 2 + Real.sqrt (2 * (β + (1 - α - β) / 2))) +
      Real.sqrt ((1 + α) / 2 + β + Real.sqrt (2 * β)) - 2 * Real.sqrt 2 < -0.008692 := by
  have hu₁ : 0 ≤ 1 - α - 2 * β := by linarith
  have hu₂ : 0 ≤ α - β := by linarith
  have hv2 : 0 ≤ 2 * β := by linarith
  have hv20 : (0 : ℝ) < 2 * (1 / 3) := by norm_num
  have htan2 := sqrt_le_tangent hv2 hv20
  have hr₂_lo_raw : (0.8164965 : ℝ) < Real.sqrt (2 * (1 / 3 : ℝ)) := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have hr₂_hi_raw : Real.sqrt (2 * (1 / 3 : ℝ)) < (0.8164966 : ℝ) := sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize hr₂_eq : Real.sqrt (2 * (1 / 3 : ℝ)) = r₂ at htan2 hr₂_lo_raw hr₂_hi_raw
  have hh2_le : (1 + α) / 2 + β + Real.sqrt (2 * β) ≤ 1 + r₂ := by
    have hnonpos : (2 * β - 2 * (1 / 3 : ℝ)) / (2 * r₂) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  have hv1 : 0 ≤ 2 * (β + (1 - α - β) / 2) := by linarith
  have hv10 : (0 : ℝ) < 2 * (1 / 3 + (1 - 1 / 3 - 1 / 3) / 2) := by norm_num
  have htan1 := sqrt_le_tangent hv1 hv10
  have hr₁_eq : Real.sqrt (2 * (1 / 3 + (1 - (1 / 3 : ℝ) - 1 / 3) / 2)) = 1 := by
    have : (2 : ℝ) * (1 / 3 + (1 - 1 / 3 - 1 / 3) / 2) = 1 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [hr₁_eq] at htan1
  have hh1_le : (1 + α) / 2 + β + (1 - α - β) / 2 + Real.sqrt (2 * (β + (1 - α - β) / 2)) ≤ 13 / 6 := by
    have hid : (1 + α) / 2 + β + (1 - α - β) / 2 +
        (1 + (2 * (β + (1 - α - β) / 2) - 2 * (1 / 3 + (1 - (1 / 3 : ℝ) - 1 / 3) / 2)) / (2 * 1)) =
        13 / 6 - (1 - α - 2 * β) / 6 - 2 * (α - β) / 3 := by ring
    linarith
  have hs1 : Real.sqrt (13 / 6 : ℝ) < 1.4719602 := sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt (1 + r₂) < 1.3477747 := by
    apply sqrt_lt_of_sq_lt (by norm_num); linarith
  have hle1 := Real.sqrt_le_sqrt hh1_le
  have hle2 := Real.sqrt_le_sqrt hh2_le
  generalize Real.sqrt ((1 + α) / 2 + β + (1 - α - β) / 2 + Real.sqrt (2 * (β + (1 - α - β) / 2))) = x₁ at hle1 ⊢
  generalize Real.sqrt ((1 + α) / 2 + β + Real.sqrt (2 * β)) = x₂ at hle2 ⊢
  generalize Real.sqrt (13 / 6 : ℝ) = y₁ at hle1 hs1
  generalize Real.sqrt (1 + r₂) = y₂ at hle2 hs2
  linarith [sqrt2_gt]

/-! ## 6. Specific $d_w = 3$ Hub Values, Pendant Path $L \in \{3,4,5\}$, and Merged Block $m(p)$ -/

lemma hub_d3_121_lt :
    Real.sqrt ((1 + (1 / 3 : ℝ)) / 2 + 5 / 18 + Real.sqrt (2 * (5 / 18 : ℝ))) +
      Real.sqrt ((1 + (1 / 3 : ℝ)) / 2) - 3 / Real.sqrt 2 < -0.004900 := by
  have hr : Real.sqrt (2 * (5 / 18 : ℝ)) < 0.7453560 := sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize hr_eq : Real.sqrt (2 * (5 / 18 : ℝ)) = r at hr ⊢
  have hs1 : Real.sqrt ((1 + (1 / 3 : ℝ)) / 2 + 5 / 18 + r) < 1.2999233 := by
    apply sqrt_lt_of_sq_lt (by norm_num); linarith
  have hs2 : Real.sqrt ((1 + (1 / 3 : ℝ)) / 2) < 0.8164966 := sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize Real.sqrt ((1 + (1 / 3 : ℝ)) / 2 + 5 / 18 + r) = s₁ at hs1 ⊢
  generalize Real.sqrt ((1 + (1 / 3 : ℝ)) / 2) = s₂ at hs2 ⊢
  have : (3 : ℝ) / Real.sqrt 2 = 3 * (1 / Real.sqrt 2) := by ring
  linarith [inv_sqrt2_gt]

lemma hub_d3_122_lt :
    Real.sqrt ((1 + (1 / 3 : ℝ)) / 2 + 1 / 3 + Real.sqrt (2 * (1 / 3 : ℝ))) +
      Real.sqrt ((1 + (1 / 3 : ℝ)) / 2) - 3 / Real.sqrt 2 < 0.042951 := by
  have hr : Real.sqrt (2 * (1 / 3 : ℝ)) < 0.8164966 := sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize hr_eq : Real.sqrt (2 * (1 / 3 : ℝ)) = r at hr ⊢
  have hs1 : Real.sqrt ((1 + (1 / 3 : ℝ)) / 2 + 1 / 3 + r) < 1.3477747 := by
    apply sqrt_lt_of_sq_lt (by norm_num); linarith
  have hs2 : Real.sqrt ((1 + (1 / 3 : ℝ)) / 2) < 0.8164966 := sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize Real.sqrt ((1 + (1 / 3 : ℝ)) / 2 + 1 / 3 + r) = s₁ at hs1 ⊢
  generalize Real.sqrt ((1 + (1 / 3 : ℝ)) / 2) = s₂ at hs2 ⊢
  have : (3 : ℝ) / Real.sqrt 2 = 3 * (1 / Real.sqrt 2) := by ring
  linarith [inv_sqrt2_gt]

lemma hub_d3_211_lt :
    Real.sqrt ((1 + (2 / 3 : ℝ)) / 2 + 1 / 6 + Real.sqrt (2 * (1 / 6 : ℝ))) +
      Real.sqrt ((1 + (2 / 3 : ℝ)) / 2) - 3 / Real.sqrt 2 < 0.047477 := by
  have hr : Real.sqrt (2 * (1 / 6 : ℝ)) < 0.5773503 := sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize hr_eq : Real.sqrt (2 * (1 / 6 : ℝ)) = r at hr ⊢
  have hs1 : Real.sqrt ((1 + (2 / 3 : ℝ)) / 2 + 1 / 6 + r) < 1.2559261 := by
    apply sqrt_lt_of_sq_lt (by norm_num); linarith
  have hs2 : Real.sqrt ((1 + (2 / 3 : ℝ)) / 2) < 0.9128710 := sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize Real.sqrt ((1 + (2 / 3 : ℝ)) / 2 + 1 / 6 + r) = s₁ at hs1 ⊢
  generalize Real.sqrt ((1 + (2 / 3 : ℝ)) / 2) = s₂ at hs2 ⊢
  have : (3 : ℝ) / Real.sqrt 2 = 3 * (1 / Real.sqrt 2) := by ring
  linarith [inv_sqrt2_gt]

/-- Cubic trace-sqrt polynomial certificate for $3\times 3$ PSD matrices (Lemma 3.2(iii)). -/
lemma three_eigen_sum_lt_of_poly {x y z s₀ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs₀ : Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) < s₀)
    (hpoly : 4 * ((x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) + 2 * (x * y * z) * s₀) <
      (s₀ ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2) :
    x + y + z < s₀ := by
  by_contra hge
  push_neg at hge
  have hs₀_pos : 0 < s₀ := lt_of_le_of_lt (Real.sqrt_nonneg _) hs₀
  have hT0 : 0 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by positivity
  have hS₂0 : 0 ≤ x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 := by positivity
  have hT_lt : x ^ 2 + y ^ 2 + z ^ 2 < s₀ ^ 2 := by
    calc x ^ 2 + y ^ 2 + z ^ 2 = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 := (Real.sq_sqrt hT0).symm
      _ < s₀ ^ 2 := by nlinarith [Real.sqrt_nonneg (x ^ 2 + y ^ 2 + z ^ 2)]
  have hid : ((x + y + z) ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 -
      4 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) =
      8 * (x * y * z) * (x + y + z) := by ring
  generalize hs_eq : x + y + z = s at hge hid
  generalize hT_eq : x ^ 2 + y ^ 2 + z ^ 2 = T at hT0 hT_lt hid hpoly
  generalize hS₂_eq : x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 = S₂ at hS₂0 hid hpoly
  have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hge
  have hss₀ : T < s * s₀ := by nlinarith
  have hsum3 : T < s ^ 2 + s * s₀ + s₀ ^ 2 - 2 * T := by nlinarith
  have hbrack : 0 ≤ s * s₀ * (s ^ 2 + s * s₀ + s₀ ^ 2 - 2 * T) - T ^ 2 + 4 * S₂ := by nlinarith
  have hfac : s₀ * ((s ^ 2 - T) ^ 2 - 4 * S₂) - s * ((s₀ ^ 2 - T) ^ 2 - 4 * S₂) =
      (s - s₀) * (s * s₀ * (s ^ 2 + s * s₀ + s₀ ^ 2 - 2 * T) - T ^ 2 + 4 * S₂) := by ring
  have hnonneg_prod : 0 ≤ (s - s₀) * (s * s₀ * (s ^ 2 + s * s₀ + s₀ ^ 2 - 2 * T) - T ^ 2 + 4 * S₂) :=
    mul_nonneg (by linarith) hbrack
  have hpoly' : 8 * (x * y * z) * s₀ < (s₀ ^ 2 - T) ^ 2 - 4 * S₂ := by linarith
  have hmul_lt : s * (8 * (x * y * z) * s₀) < s * ((s₀ ^ 2 - T) ^ 2 - 4 * S₂) :=
    mul_lt_mul_of_pos_left hpoly' hs_pos
  have heq_rhs : s₀ * ((s ^ 2 - T) ^ 2 - 4 * S₂) = s * (8 * (x * y * z) * s₀) := by
    rw [hid]; ring
  linarith

/-- Merged block excess bound $m(p)$ from Theorem 5.2 (Section 5.2). -/
noncomputable def mergedBlockM (p : ℕ) : ℝ :=
  Real.sqrt (1 + 1 / Real.sqrt ((p : ℝ) + 1)) +
    Real.sqrt (5 / 4 + Real.sqrt (1 + 1 / (2 * ((p : ℝ) + 1)))) -
    2 * Real.sqrt 2

lemma mergedBlockM_anti {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) : mergedBlockM p₂ ≤ mergedBlockM p₁ := by
  unfold mergedBlockM
  have hp1 : (0 : ℝ) < (p₁ : ℝ) + 1 := by positivity
  have hp_le : ((p₁ : ℝ) + 1) ≤ (p₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  have hsq_le : Real.sqrt ((p₁ : ℝ) + 1) ≤ Real.sqrt ((p₂ : ℝ) + 1) := Real.sqrt_le_sqrt hp_le
  have hd1 : 1 / Real.sqrt ((p₂ : ℝ) + 1) ≤ 1 / Real.sqrt ((p₁ : ℝ) + 1) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp1) hsq_le
  have hd2 : 1 / (2 * ((p₂ : ℝ) + 1)) ≤ 1 / (2 * ((p₁ : ℝ) + 1)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hr2 : Real.sqrt (1 + 1 / (2 * ((p₂ : ℝ) + 1))) ≤ Real.sqrt (1 + 1 / (2 * ((p₁ : ℝ) + 1))) :=
    Real.sqrt_le_sqrt (by linarith)
  have ht1 := Real.sqrt_le_sqrt (by linarith : 1 + 1 / Real.sqrt ((p₂ : ℝ) + 1) ≤ 1 + 1 / Real.sqrt ((p₁ : ℝ) + 1))
  have ht2 := Real.sqrt_le_sqrt (by linarith : 5 / 4 + Real.sqrt (1 + 1 / (2 * ((p₂ : ℝ) + 1))) ≤
    5 / 4 + Real.sqrt (1 + 1 / (2 * ((p₁ : ℝ) + 1))))
  linarith

lemma mergedBlockM_two_lt : mergedBlockM 2 < -0.046026 := by
  unfold mergedBlockM
  have h1 : 1 / Real.sqrt ((2 : ℝ) + 1) < 0.57735027 := by
    have : (2 : ℝ) + 1 = 3 := by norm_num
    rw [this, div_lt_iff₀ (by positivity)]
    linarith [sqrt3_gt]
  generalize h1_eq : 1 / Real.sqrt ((2 : ℝ) + 1) = a₁ at h1 ⊢
  have hs1 : Real.sqrt (1 + a₁) < 1.25592607 := by
    apply sqrt_lt_of_sq_lt (by norm_num); linarith
  have hr2 : Real.sqrt (1 + 1 / (2 * ((2 : ℝ) + 1))) < 1.08012345 :=
    sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize hr2_eq : Real.sqrt (1 + 1 / (2 * ((2 : ℝ) + 1))) = r₂ at hr2 ⊢
  have hs2 : Real.sqrt (5 / 4 + r₂) < 1.52647420 := by
    apply sqrt_lt_of_sq_lt (by norm_num); linarith
  generalize Real.sqrt (1 + a₁) = s₁ at hs1 ⊢
  generalize Real.sqrt (5 / 4 + r₂) = s₂ at hs2 ⊢
  linarith [sqrt2_gt]

lemma mergedBlockM_six_lt : mergedBlockM 6 < -0.142905 := by
  unfold mergedBlockM
  have h1 : 1 / Real.sqrt ((6 : ℝ) + 1) < 0.37796448 := by
    have : (6 : ℝ) + 1 = 7 := by norm_num
    rw [this, div_lt_iff₀ (by positivity)]
    linarith [sqrt7_gt]
  generalize h1_eq : 1 / Real.sqrt ((6 : ℝ) + 1) = a₁ at h1 ⊢
  have hs1 : Real.sqrt (1 + a₁) < 1.17386732 := by
    apply sqrt_lt_of_sq_lt (by norm_num); linarith
  have hr2 : Real.sqrt (1 + 1 / (2 * ((6 : ℝ) + 1))) < 1.03509834 :=
    sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize hr2_eq : Real.sqrt (1 + 1 / (2 * ((6 : ℝ) + 1))) = r₂ at hr2 ⊢
  have hs2 : Real.sqrt (5 / 4 + r₂) < 1.51165418 := by
    apply sqrt_lt_of_sq_lt (by norm_num); linarith
  generalize Real.sqrt (1 + a₁) = s₁ at hs1 ⊢
  generalize Real.sqrt (5 / 4 + r₂) = s₂ at hs2 ⊢
  linarith [sqrt2_gt]

lemma mergedBlockM_fourteen_lt : mergedBlockM 14 < -0.201232 := by
  unfold mergedBlockM
  have hs15 : (3.872983346 : ℝ) < Real.sqrt 15 := lt_sqrt_of_sq_lt (by norm_num) (by norm_num)
  have h1 : 1 / Real.sqrt ((14 : ℝ) + 1) < 0.258198890 := by
    have : (14 : ℝ) + 1 = 15 := by norm_num
    rw [this, div_lt_iff₀ (by positivity)]
    linarith
  generalize h1_eq : 1 / Real.sqrt ((14 : ℝ) + 1) = a₁ at h1 ⊢
  have hs1 : Real.sqrt (1 + a₁) < 1.12169466 := by
    apply sqrt_lt_of_sq_lt (by norm_num); linarith
  have hr2 : Real.sqrt (1 + 1 / (2 * ((14 : ℝ) + 1))) < 1.01653005 :=
    sqrt_lt_of_sq_lt (by norm_num) (by norm_num)
  generalize hr2_eq : Real.sqrt (1 + 1 / (2 * ((14 : ℝ) + 1))) = r₂ at hr2 ⊢
  have hs2 : Real.sqrt (5 / 4 + r₂) < 1.50549994 := by
    apply sqrt_lt_of_sq_lt (by norm_num); linarith
  generalize Real.sqrt (1 + a₁) = s₁ at hs1 ⊢
  generalize Real.sqrt (5 / 4 + r₂) = s₂ at hs2 ⊢
  linarith [sqrt2_gt]

/-! ## 7. Sharp Cubic Lower Bound $\sin x > x - x^3 / 6$ and Reciprocal Tail (Equation (2.1)) -/

/-- For every $x > 0$, $x - x^3 / 6 < \sin x$. Proved via monotonicity of $\sin y - (y - y^3/6)$,
    whose derivative is $\cos y - (1 - y^2/2) > 0$ (`Real.one_sub_sq_div_two_lt_cos`). -/
theorem sin_gt_sub_cube_div_six {x : ℝ} (hx : 0 < x) : x - x ^ 3 / 6 < Real.sin x := by
  let g : ℝ → ℝ := fun y => Real.sin y - (y - y ^ 3 / 6)
  have hg_cont : ContinuousOn g (Set.Ici 0) := by fun_prop
  have hg_deriv : ∀ y ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv g y := by
    intro y hy
    rw [interior_Ici] at hy
    have hy0 : (y : ℝ) ≠ 0 := ne_of_gt hy
    have hd : HasDerivAt g (Real.cos y - (1 - y ^ 2 / 2)) y := by
      have h1 := Real.hasDerivAt_sin y
      have h2 := hasDerivAt_id y
      have h3 : HasDerivAt (fun z : ℝ => z ^ 3 / 6) (y ^ 2 / 2) y := by
        convert (hasDerivAt_pow 3 y).div_const (6 : ℝ) using 1
        ring
      exact h1.sub (h2.sub h3)
    rw [hd.deriv]
    linarith [Real.one_sub_sq_div_two_lt_cos hy0]
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici 0) hg_cont hg_deriv
  have hlt := hmono (Set.left_mem_Ici) (Set.mem_Ici.mpr hx.le) hx
  dsimp only [g] at hlt
  rw [Real.sin_zero] at hlt
  linarith

/-- Equation (2.1) of the paper: for $x \in (0, \sqrt{6})$, $\frac{1}{\sin x} - \frac{1}{x} \le \frac{x}{6 - x^2}$. -/
lemma inv_sin_sub_inv_le {x : ℝ} (hx0 : 0 < x) (hx6 : x ^ 2 < 6) :
    1 / Real.sin x - 1 / x ≤ x / (6 - x ^ 2) := by
  have hcube : x - x ^ 3 / 6 < Real.sin x := sin_gt_sub_cube_div_six hx0
  have h6 : 0 < 6 - x ^ 2 := by linarith
  have hpos_sub : 0 < x - x ^ 3 / 6 := by
    have : x - x ^ 3 / 6 = x * (6 - x ^ 2) / 6 := by ring
    rw [this]
    positivity
  have hinv : 1 / Real.sin x ≤ 1 / (x - x ^ 3 / 6) :=
    one_div_le_one_div_of_le hpos_sub hcube.le
  have heq : 1 / (x - x ^ 3 / 6) - 1 / x = x / (6 - x ^ 2) := by
    have hsub_ne : x - x ^ 3 / 6 ≠ 0 := hpos_sub.ne'
    have hx_ne : x ≠ 0 := hx0.ne'
    have h6_ne : 6 - x ^ 2 ≠ 0 := h6.ne'
    rw [div_sub_div _ _ hsub_ne hx_ne, div_eq_div_iff (mul_ne_zero hsub_ne hx_ne) h6_ne]
    ring
  linarith

end RandicEnergy
