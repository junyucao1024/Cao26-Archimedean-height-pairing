module

public import ArchimedeanHeightPairing.Tate.Logarithm
public import TauCeti.Analysis.Analytic.OfScalars
public import TauCeti.Analysis.SpecialFunctions.Elliptic.TateUniformization
import Mathlib.Tactic

/-!
# The first-order inverse of the modular parameter at the nodal cubic
-/

public section
noncomputable section

open Set Filter Metric TauCeti WeierstrassCurve
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Cubic

variable {n k : ℕ} {s q t z w u v d : ℂ}


open ArithmeticFunction FormalMultilinearSeries
open scoped ArithmeticFunction.sigma

theorem series (k : ℕ) : HasFPowerSeriesOnBall (divisorSumAt k)
    (ofScalars ℂ (fun n : ℕ => (((σ k n : ℕ) : ℤ) : ℂ))) 0 1 := by
  refine hasFPowerSeriesOnBall_of_hasSum_mul_pow one_pos fun z hz => ?_
  rw [divisorSumAt_def]
  exact (summable_divisorSumSeries k (q := z)
    (by simpa only [mem_eball_zero_iff,← ofReal_norm,ENNReal.ofReal_lt_one] using hz)).hasSum

theorem sum_analytic (k : ℕ) (hq : ‖q‖ < 1) : AnalyticAt ℂ (divisorSumAt k) q :=
  (series k).analyticAt_of_mem (by
    simpa only [mem_eball_zero_iff,← ofReal_norm,ENNReal.ofReal_lt_one] using hq)

@[simp] theorem sum_zero (k : ℕ) : divisorSumAt k (0 : ℂ) = 0 := by
  simpa [ofScalars_apply_eq] using ((series k).coeff_zero (fun _ => (1:ℂ))).symm

theorem sum_first (k : ℕ) : HasDerivAt (divisorSumAt k) 1 (0 : ℂ) := by
  have h : deriv (divisorSumAt k) (0 : ℂ) = 1 := by
    simpa [ofScalars_apply_eq] using ((series k).deriv_ofScalars.coeff_zero
      (fun _ => (1:ℂ))).symm
  exact h ▸ (sum_analytic k (q := 0) (by simp)).differentiableAt.hasDerivAt

@[expose] def A (q : ℂ) := (complexTateCurve q).c₄
@[expose] def B (q : ℂ) := (complexTateCurve q).c₆

theorem A_eq : A = fun q => 1 + 240 * divisorSumAt 3 q := by
  ext1 x
  simp [A,c₄,b₂,b₄]
  ring

theorem B_eq : B = fun q => -1 + 504 * divisorSumAt 5 q := by
  ext1 x
  simp [B,c₆,b₂,b₄,b₆]
  ring

@[simp] theorem A_zero : A 0 = 1 := by simp [A_eq]
@[simp] theorem B_zero : B 0 = -1 := by simp [B_eq]

theorem A_analytic (hq : ‖q‖ < 1) : AnalyticAt ℂ A q := by
  rw [A_eq]
  exact analyticAt_const.add (analyticAt_const.mul (sum_analytic 3 hq))

theorem B_analytic (hq : ‖q‖ < 1) : AnalyticAt ℂ B q := by
  rw [B_eq]
  exact analyticAt_const.add (analyticAt_const.mul (sum_analytic 5 hq))

theorem A_first : HasDerivAt A 240 0 := by
  simpa [A_eq] using ((sum_first 3).const_mul 240).const_add 1

theorem B_first : HasDerivAt B 504 0 := by
  simpa [B_eq] using ((sum_first 5).const_mul 504).const_add (-1)

@[expose] def ratio (a b : ℂ → ℂ) (t : ℂ) := (1 - b t ^ 2 / a t ^ 3) / 1728

theorem ratio_first {a b : ℂ → ℂ} {a' b' : ℂ} (ha : HasDerivAt a a' 0)
    (hb : HasDerivAt b b' 0) (h₁ : a 0 = 1) (h₂ : b 0 = -1) :
    HasDerivAt (ratio a b) ((2 * b' + 3 * a') / 1728) 0 := by
  have h := (((hb.pow 2).div (ha.pow 3) (by simp [h₁])).const_sub 1).div_const 1728
  convert h using 1
  · rfl
  norm_num [h₁,h₂]
  ring

theorem ratio_analytic {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a t) (hb : AnalyticAt ℂ b t)
    (hn : a t ≠ 0) : AnalyticAt ℂ (ratio a b) t :=
  (analyticAt_const.sub ((hb.pow 2).div (ha.pow 3) (pow_ne_zero _ hn))).div
    analyticAt_const (by norm_num)

theorem ratio_eq (W : WeierstrassCurve ℂ) (h : W.c₄ ≠ 0) :
    (1 - W.c₆ ^ 2 / W.c₄ ^ 3) / 1728 = W.Δ / W.c₄ ^ 3 := by
  field_simp
  linear_combination -W.c_relation

@[expose] def inverseJ := ratio A B

@[simp] theorem inverseJ_zero : inverseJ 0 = 0 := by norm_num [inverseJ,ratio]

theorem inverseJ_first : HasDerivAt inverseJ 1 0 := by
  convert ratio_first A_first B_first A_zero B_zero using 1
  · rfl
  norm_num

theorem inverseJ_analytic : AnalyticAt ℂ inverseJ 0 :=
  ratio_analytic (A_analytic (by simp)) (B_analytic (by simp)) (by simp)

end ArchimedeanHeightPairing.Cubic
