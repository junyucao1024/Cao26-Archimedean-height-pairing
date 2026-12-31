module

public import ArchimedeanHeightPairing.Correlation.Error
public import ArchimedeanHeightPairing.Correlation.Component
import Mathlib.Tactic

/-!
# Approximation of a form with constant trace on each component

First estimate the missing part of the neck. Then sum the errors
of the localized traces. This argument is valid for signed forms.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry.Snc Resolution
open scoped Classical

namespace Branches

variable {R : Resolution B Y D 0} (A : Branches B R.π)
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

open Correlation

variable [MeasurableSpace X] [BorelSpace X]

variable {F J : DiscForm Y} {i : A.Index}

omit [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X] [T2Space Y] in
theorem den_offset (hs : Admissible 0 s) (hF : ∀ y, DiscForm.SmoothAt B F y) (c : ℝ)
    (x : level D.π (s+0)) :
    R.den s (F - c • R.area) x = R.den s F x - c := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  rw [((R.traces hs hF).sub ((R.traces_area hs.1).smul c)).den_eq G]
  simp

theorem missing (hF : ∀ y, DiscForm.SmoothAt B F y) :
    Rapid (fun s => R.mass F s -
      ∑ i, ∫ x, A.cut i s x * |R.den s F x| ∂vol (D := D) (t := 0) s) := by
  have h := Specializes.sum Finset.univ
    (fun i s => ∫ x, A.cut i s x * |R.den s F x| ∂vol (D := D) (t := 0) s)
    (A.share F) (fun i _ => A.cut_mass hF i)
  rw [A.sum_share] at h
  have h' := (A.absolute hF).sub h
  rw [sub_self] at h'
  exact h'.rapid

theorem localized (hF : ∀ y, DiscForm.SmoothAt B F y) {c : ℝ}
    (hz : A.share (F - c • R.area) i = 0) :
    Rapid (fun s => ∫ x, A.cut i s x * |R.den s F x - c| ∂vol (D := D) (t := 0) s) := by
  have h := A.cut_mass (fun y => (hF y).sub (scale_smooth R.area_smooth c y)) i
  rw [hz] at h
  apply h.rapid.congr
  filter_upwards [admissible_near R.inside] with s hs
  simp_rw [den_offset hs hF]

@[expose] def mixture (a : A.Index → ℝ) (s : ℂ) := combine (fun i => A.cut i s) a

theorem compare (hF : ∀ y, DiscForm.SmoothAt B F y) (a : A.Index → ℝ)
    (hz : ∀ i, A.share (F - a i • R.area) i = 0) :
    Rapid (fun s => ∫ x, |R.den s F x - A.mixture a s x| ∂vol (D := D) (t := 0) s) := by
  have h := Rapid.sum Finset.univ
    (fun i s => ∫ x, A.cut i s x * |R.den s F x - a i| ∂vol (D := D) (t := 0) s)
    (fun i _ => A.localized hF (hz i))
  apply ((A.missing hF).add h).mono
  filter_upwards [admissible_near R.inside, A.cut_continuous, A.cut_sum] with s hs hc he
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.atlas
  let := G.manifold
  let := G.compact
  simp only [Resolution.mass, vol_eq hs G]
  rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact aggregate (μ := G.g.volume) (R.den_continuous hs hF) a hc (fun i => A.cut_nonneg i s) he

@[expose] def coefficients (F : DiscForm Y) (C : Irreducible D) :=
  A.average F (A.strictTransform C) / A.weight C

omit [MeasurableSpace X] [BorelSpace X] in
theorem reconstruction (h : A.Supported (A.deg F)) (s : ℂ) :
    A.mixture (A.average F) s = combine (fun C => A.isolated.upsilon C s) (A.coefficients F) := by
  ext x
  have hd := (A.average_supported h).dot (fun i => A.cut i s x)
  rw [dotProduct, dotProduct] at hd
  rw [mixture, combine_apply, combine_apply]
  simp_rw [mul_comm (A.average F _) (A.cut _ _ _)]
  rw [hd]
  refine Finset.sum_congr rfl fun C _ => ?_
  change A.cut (A.strictTransform C) s x * A.average F (A.strictTransform C) =
    (A.average F (A.strictTransform C) / A.weight C) *
    (A.weight C * A.cut (A.strictTransform C) s x)
  have hp := A.weight_pos C
  field_simp

omit [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B]
    [SecondCountableTopology Y] in
theorem coefficients_eq (F : DiscForm Y) (C : Irreducible D) :
    A.coefficients F C = A.weight C *
      ((A.mult (A.strictTransform C) : ℝ) * A.deg F (A.strictTransform C)) := by
  have hd := (A.strictTransform_strict C).positive
  have hp := A.weight_pos C
  have he : A.weight C ^ 2 * A.componentArea C = 1 := by
    rw [weight, inv_pow, Real.sq_sqrt (A.area_pos C).le, inv_mul_cancel₀ (A.area_pos C).ne']
  rw [coefficients, average, div_eq_iff hp.ne', div_eq_iff hd.ne']
  rw [componentArea] at he
  linear_combination -A.deg F (A.strictTransform C) * he

end Branches
end ArchimedeanHeightPairing
