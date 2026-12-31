module

public import ArchimedeanHeightPairing.Curve.Coordinate
import all CalabiYau.Geometry.Kahler.Volume
import Mathlib.Tactic

/-!
# Integration and the trace equation on abstract curves

This is the form of change of variables used on each branch of the
normalization. The density is positive there regardless of the rank
of the map down to the original total space.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ContinuousAlternatingMap
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Curve

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Line M] [IsManifold 𝓘(ℂ, Line) ω M]

variable {g : KahlerForm 1 M} {x : M} {w : ℂ}
local notation "χ" => extChartAt 𝓘(ℝ, Line)

theorem trace_centre {a u : M → ℝ} (hu : Potential g a u) (x : M) :
    minusDDC (u ∘ (chart x).symm) (chart x x) 1 = area g x (chart x x) * a x := by
  let z := χ x x
  let v := u ∘ (χ x).symm
  have hs : ContDiffAt ℝ ∞ v z := Realizes.smooth_coord (hu.1 x)
  have ht : toLine (chart x x) = z := toLine.apply_symm_apply _
  have he : fderiv ℂ toLine (chart x x) 1 = axis := by
    rw [show fderiv ℂ toLine (chart x x) = toLine.toContinuousLinearEquiv.toContinuousLinearMap
      from toLine.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv]
    rfl
  have h := trace_area (B := (ddbar v z).coeffMatrix) (isPositive_iff.mp (g.isPositive x)).2
  have htr : ((g x).coeffMatrix⁻¹ * (ddbar v z).coeffMatrix).trace.re = -(2 * Real.pi) * a x :=
    hu.2 x
  rw [htr] at h
  change minusDDC (v ∘ toLine) (chart x x) 1 = _
  rw [minusDDC_comp (by rwa [ht] : ContDiffAt ℝ ∞ v (toLine (chart x x)))
    toLine_analytic.contDiffAt, he, ht, minusDDC, axis_levi
    (leviMatrix_ddbar (hs.of_le (by simp))), ← h, area, ht, KahlerForm.volumeDensityInChart]
  have hm : g.metricInChart x z = (g x).coeffMatrix := by
    rw [KahlerForm.metricInChart, FormField.chartRep_self]
  rw [hm]
  change _ = (2 : ℝ) ^ 1 * (g x).coeffMatrix.det.re * a x
  field_simp

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

theorem chart_change (g : KahlerForm 1 M) (x : M) {U : Set ℂ}
    (ho : IsOpen U) (hs : U ⊆ (chart x).target) {f : M → ℝ} (hf : Integrable f g.volume) :
    IntegrableOn (fun z => area g x z * f ((chart x).symm z)) U ∧
    (∫ y in (chart x).symm '' U, f y ∂g.volume) =
      ∫ z in U, area g x z * f ((chart x).symm z) := by
  let W := (chart x).symm '' U
  have hw : IsOpen W := (chart x).isOpen_image_symm_of_subset_target ho hs
  have hu : W ⊆ (chartAt Line x).source := image_subset_iff.mpr fun _ h =>
    (chart x).map_target (hs h)
  have he : g.volume.restrict W = (g.chartVolume x).restrict W := by
    rw [← Measure.restrict_restrict_of_subset (μ := g.volume) hu,
      ← g.chartVolume_restrict_chartSource_eq_volume_restrict x,
      Measure.restrict_restrict_of_subset hu]
  have him : χ x '' W = toLine '' U := by
    unfold W
    rw [image_image]
    exact image_congr fun _ hz => (chartAt Line x).right_inv (hs hz)
  have hi : toLine '' U ⊆ (χ x).target := image_subset_iff.mpr fun _ hz => ext_target (hs hz)
  have hJ : ContinuousOn (g.volumeDensityInChart x) (toLine '' U) :=
    (g.volumeDensityInChart_continuousOn x).mono hi
  have hq : ContinuousOn (χ x).symm (toLine '' U) := fun _ h =>
    (continuousAt_extChartAt_symm'' (hi h)).continuousWithinAt
  have hh := signed_change_of_integrable (μ := g.volume.restrict W) (ν := volume)
    (toLine_embedding.measurableSet_image' ho.measurableSet) hq hJ
    (fun _ hz => (g.volumeDensityInChart_pos _ (hi hz)).le)
    (fun F hF => by rw [he, g.chartVolume_lintegral_U_eq_image x hw hu hF, him]) hf.integrableOn
  have h₁ := (toLine_volume.integrableOn_comp_preimage toLine_embedding).mpr hh.1
  rw [preimage_image_eq _ toLine.injective] at h₁
  exact ⟨h₁,hh.2.trans (toLine_volume.setIntegral_image_emb toLine_embedding _ _)⟩

theorem chart_integral (g : KahlerForm 1 M) (x : M) {U : Set ℂ}
    (ho : IsOpen U) (hs : U ⊆ (chart x).target) {f : M → ℝ} (hf : Continuous f) :
    (∫ y in (chart x).symm '' U, f y ∂g.volume) =
      ∫ z in U, area g x z * f ((chart x).symm z) := by
  exact (chart_change g x ho hs
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).2

end ArchimedeanHeightPairing.Curve
