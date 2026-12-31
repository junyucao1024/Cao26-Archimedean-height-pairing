module

public import ArchimedeanHeightPairing.Cubic.Change
public import ArchimedeanHeightPairing.NonHolder.AppendixC.RemarkC2
public import ArchimedeanHeightPairing.NonHolder.AppendixC.WeierstrassInvariants
import Mathlib.Tactic

/-!
# The two equations of Appendix C in the coordinate t = sⁿ
-/

public section
noncomputable section

open Set Filter Metric TauCeti WeierstrassCurve
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Cubic

variable {n k : ℕ} {s q t z w u v d : ℂ}


open ArchimedeanHeightPairing.NonHolder.Core

@[expose] def normal (a b c : ℂ) : WeierstrassCurve ℂ where
  a₁ := a
  a₂ := 0
  a₃ := 0
  a₄ := b
  a₆ := c

@[expose] def model (n : ℕ) (s : ℂ) := normal 1 (-(s ^ n)) (2 * s ^ n - 6 * s ^ 6 + s ^ 12)

@[expose] def opposite (n : ℕ) (w : ℂ) :=
  normal (w ^ 2) (-(w ^ (8-n))) (2 * w ^ (12-n) - 6 * w ^ 6 + 1)

theorem model_two (s : ℂ) : model 2 s = appCWeierstrassCurve s := rfl

theorem opposite_zero (hn : n = 1 ∨ n = 2) : opposite n 0 = infinityFiberCurve := by
  rcases hn with rfl|rfl <;> ext <;> norm_num [opposite,normal,infinityFiberCurve]

@[expose] def reduced (k : ℕ) (t : ℂ) := normal 1 (-t) (2 * t - 6 * t ^ k + t ^ (k * 2))

theorem model_reduced (hk : n * k = 6) (s : ℂ) : model n s = reduced k (s ^ n) := by
  simp only [reduced,model,← pow_mul,← mul_assoc,hk]
  rfl

theorem normal_c₄ (a b c : ℂ) : (normal a b c).c₄ = a ^ 4 - 48 * b := by
  simp only [c₄,b₂,b₄,normal]
  ring

theorem normal_c₆ (a b c : ℂ) : (normal a b c).c₆ = -a ^ 6 + 72 * a ^ 2 * b - 864 * c := by
  simp only [c₆,b₂,b₄,b₆,normal]
  ring

theorem model_c₄ (n : ℕ) (s : ℂ) : (model n s).c₄ = 1 + 48 * s ^ n := by
  rw [model,normal_c₄]
  ring

theorem model_c₆ (n : ℕ) (s : ℂ) :
    (model n s).c₆ = -1 - 1800 * s ^ n + 5184 * s ^ 6 - 864 * s ^ 12 := by
  rw [model,normal_c₆]
  ring

@[expose] def a (k : ℕ) (t : ℂ) := (reduced k t).c₄
@[expose] def b (k : ℕ) (t : ℂ) := (reduced k t).c₆

theorem a_eq (k : ℕ) : a k = fun t => 1 + 48 * t := by
  ext1 t
  rw [a,reduced,normal_c₄]
  ring

theorem b_eq (k : ℕ) : b k =
    fun t => -1 - 1800 * t + 5184 * t ^ k - 864 * t ^ (k * 2) := by
  ext1 t
  rw [b,reduced,normal_c₆]
  ring

@[simp] theorem a_zero (k : ℕ) : a k 0 = 1 := by simp [a_eq]

theorem b_zero (hk : 2 ≤ k) : b k 0 = -1 := by
  simp [b_eq,zero_pow (show k ≠ 0 by omega),zero_pow (show k * 2 ≠ 0 by omega)]

theorem a_analytic (k : ℕ) : AnalyticAt ℂ (a k) t := by
  rw [a_eq]
  fun_prop

theorem b_analytic (k : ℕ) : AnalyticAt ℂ (b k) t := by
  rw [b_eq]
  fun_prop

theorem a_first (k : ℕ) : HasDerivAt (a k) 48 0 := by
  simpa [a_eq] using ((hasDerivAt_id' (0:ℂ)).const_mul 48).const_add 1

theorem b_first (hk : 2 ≤ k) : HasDerivAt (b k) (-1800) 0 := by
  have h := ((((hasDerivAt_id' (0:ℂ)).const_mul 1800).const_sub (-1)).add
    ((hasDerivAt_pow k (0:ℂ)).const_mul 5184)).sub
    ((hasDerivAt_pow (k*2) (0:ℂ)).const_mul 864)
  simpa [b_eq,zero_pow (show k - 1 ≠ 0 by omega),zero_pow (show k * 2 - 1 ≠ 0 by omega)] using! h

theorem reduced_first (hk : 2 ≤ k) : HasDerivAt (ratio (a k) (b k)) (-2) 0 := by
  convert ratio_first (a_first k) (b_first hk) (a_zero k) (b_zero hk) using 1
  norm_num

/-- The Tate parameter is uniquely determined as a germ by the
reciprocal of the modular invariant. -/
theorem parameter (hk : 2 ≤ k) : ∃ Q : ℂ → ℂ,
    AnalyticAt ℂ Q 0 ∧ Q 0 = 0 ∧ deriv Q 0 = -2 ∧
    ∀ᶠ t in 𝓝 0, inverseJ (Q t) = ratio (a k) (b k) t := by
  obtain ⟨g,hg,hg₀,hd,he⟩ := solve inverseJ_analytic (by rw [inverseJ_first.deriv]; norm_num)
  rw [inverseJ_zero] at hg hg₀ hd he
  rw [inverseJ_first.deriv,inv_one] at hd
  have hf := ratio_analytic (a_analytic k) (b_analytic k) (t := 0) (by simp)
  have h₀ : ratio (a k) (b k) 0 = 0 := by norm_num [ratio,b_zero hk]
  rw [← h₀] at hg hd he
  refine ⟨g ∘ ratio (a k) (b k),hg.comp hf,by rw [Function.comp_apply,h₀,hg₀],
    ?_,hf.continuousAt.eventually he⟩
  rw [(hd.comp (0:ℂ) (reduced_first hk)).deriv,one_mul]

theorem local_model (hn : n = 1 ∨ n = 2) :
    ∃ ψ D : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ AnalyticAt ℂ D 0 ∧ ψ 0 = -2 ∧ D 0 = 1 ∧
      ∀ᶠ s in 𝓝 0, Match (model n s) (s ^ n * ψ s) (D s) := by
  obtain ⟨k,hk,h⟩ : ∃ k, 2 ≤ k ∧ n * k = 6 := by
    rcases hn with rfl|rfl
    · exact ⟨6,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩
  obtain ⟨Q,hQ,h₀,h₁,he⟩ := parameter hk
  obtain ⟨D,hD,hD₀,hm⟩ := match_scale (W := reduced k) (a_analytic k) (b_analytic k)
    (a_zero k) (b_zero hk) hQ h₀ he
  have hz : ((0:ℂ)^n) = 0 := zero_pow (by omega)
  have hp : AnalyticAt ℂ (fun s : ℂ => s ^ n) 0 := by fun_prop
  have hd := hQ.dslope 0
  have hp₀ : Tendsto (fun s : ℂ => s ^ n) (𝓝 0) (𝓝 0) := by
    simpa only [hz] using hp.continuousAt.tendsto
  refine ⟨fun s => dslope Q 0 (s ^ n),fun s => D (s ^ n),?_,?_,
    by simp [hz,h₁],by simp [hz,hD₀],?_⟩
  · exact hd.comp_of_eq hp hz
  · exact hD.comp_of_eq hp hz
  filter_upwards [hp₀.eventually hm] with s hs
  have hu : s ^ n * dslope Q 0 (s ^ n) = Q (s ^ n) := by
    simpa [h₀] using sub_smul_dslope Q 0 (s ^ n)
  rw [hu,model_reduced h]
  exact hs

end ArchimedeanHeightPairing.Cubic
