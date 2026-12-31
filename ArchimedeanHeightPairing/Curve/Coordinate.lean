module

public import ArchimedeanHeightPairing.Curve.Metric
public import ArchimedeanHeightPairing.Fibre.Disc
import all CalabiYau.Geometry.Kahler.Volume
import Mathlib.Tactic

/-!
# Local densities on an abstract compact curve

In coordinate w the measure is J(w) times ordinary planar area. Under
holomorphic changes of parameter J acquires the factor |dw/dz|². We
use this formula for smooth forms, even on exceptional components.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ContinuousAlternatingMap
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Curve

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Line M] [IsManifold 𝓘(ℂ, Line) ω M]

local notation "χ" => chartAt Line

@[expose] def chart (x : M) : OpenPartialHomeomorph M ℂ :=
  (χ x).transHomeomorph toLine.symm.toHomeomorph

omit [IsManifold 𝓘(ℂ, Line) ω M] in
theorem source (x : M) : x ∈ (chart x).source := mem_chart_source _ _

omit [IsManifold 𝓘(ℂ, Line) ω M] in
theorem target (x : M) : chart x x ∈ (chart x).target := (chart x).map_source (source x)

variable {x y : M} {w : ℂ}

theorem forward (hy : y ∈ (chart x).source) :
    ContMDiffAt 𝓘(ℂ, Line) 𝓘(ℂ) ω (chart x) y :=
  fromLine_analytic.contDiffAt.contMDiffAt.comp (f := χ x) y
    (contMDiffOn_chart.contMDiffAt ((χ x).open_source.mem_nhds hy))

theorem backward (hw : w ∈ (chart x).target) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Line) ω (chart x).symm w :=
  (contMDiffOn_chart_symm.contMDiffAt ((χ x).open_target.mem_nhds
    (show toLine w ∈ (χ x).target from hw))).comp w toLine_analytic.contDiffAt.contMDiffAt

theorem transition (hw : w ∈ (chart x).target) (hy : (chart x).symm w ∈ (chart y).source) :
    ContDiffAt ℂ ω (chart y ∘ (chart x).symm) w :=
  ((forward hy).comp w (backward hw)).contDiffAt

theorem smooth_forward (hy : y ∈ (chart x).source) :
    ContMDiffAt 𝓘(ℝ, Line) 𝓘(ℝ, ℂ) ∞ (chart x) y :=
  ((fromLine_analytic.of_le (m := ∞) (by simp)).restrict_scalars ℝ).contDiffAt.contMDiffAt.comp
    (f := χ x) y (contMDiffOn_chart.contMDiffAt ((χ x).open_source.mem_nhds hy))

theorem smooth_backward (hw : w ∈ (chart x).target) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Line) ∞ (chart x).symm w :=
  (contMDiffOn_chart_symm.contMDiffAt ((χ x).open_target.mem_nhds
    (show toLine w ∈ (χ x).target from hw))).comp w
    ((toLine_analytic.of_le (m := ∞) (by simp)).restrict_scalars ℝ).contDiffAt.contMDiffAt

theorem smooth_iff {f : M → ℝ} :
    Smooth 1 f ↔ ∀ x, ContDiffAt ℝ ∞ (f ∘ (chart x).symm) (chart x x) := by
  constructor
  · intro h x
    exact ((h x).comp_of_eq (smooth_backward (target x))
      ((chart x).left_inv (source x))).contDiffAt
  · intro h x
    apply ((h x).contMDiffAt.comp x (smooth_forward (source x))).congr_of_eventuallyEq
    filter_upwards [(chart x).open_source.eventually_mem (source x)] with y hy
    exact congrArg f ((chart x).left_inv hy).symm

theorem change_derivative (hw : w ∈ (chart x).target)
    (hy : (chart x).symm w ∈ (chart y).source) :
    fderiv ℂ (chart y ∘ (chart x).symm) w 1 =
    (EuclideanSpace.clmMatrix (tangentCoordChange 𝓘(ℂ, Line) x y ((chart x).symm w))).det := by
  have he : toLine w ∈ (χ x).target := hw
  let F := χ y ∘ (χ x).symm
  have hf : ContDiffAt ℂ ω F (toLine w) := by
    have hp : ContMDiffAt 𝓘(ℂ, Line) 𝓘(ℂ, Line) ω (χ x).symm (toLine w) :=
      contMDiffOn_chart_symm.contMDiffAt ((χ x).open_target.mem_nhds he)
    have hq : ContMDiffAt 𝓘(ℂ, Line) 𝓘(ℂ, Line) ω (χ y) ((χ x).symm (toLine w)) :=
      contMDiffOn_chart.contMDiffAt ((χ y).open_source.mem_nhds hy)
    exact (hq.comp _ hp).contDiffAt
  have hc : tangentCoordChange 𝓘(ℂ, Line) x y ((chart x).symm w) =
      fderiv ℂ F (toLine w) := by
    rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    change fderiv ℂ F (χ x ((χ x).symm (toLine w))) = _
    rw [(χ x).right_inv he]
  have hu : EuclideanSpace.single (0 : Fin 1) (1 : ℂ) = axis := by
    ext i
    fin_cases i
    simp
  rw [hc, Matrix.det_fin_one, EuclideanSpace.clmMatrix, Matrix.of_apply, hu]
  change fderiv ℂ (toLine.symm ∘ F ∘ toLine) w 1 = _
  have h₁ := toLine.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := w)
  have h₂ := (hf.differentiableAt (by simp)).hasFDerivAt.comp w h₁
  have h₃ := toLine.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp w h₂
  exact congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) h₃.fderiv

variable (g : KahlerForm 1 M)

@[expose] def area (x : M) (z : ℂ) := g.volumeDensityInChart x (toLine z)

omit [IsManifold 𝓘(ℂ, Line) ω M] in
theorem ext_target (hw : w ∈ (chart x).target) :
    toLine w ∈ (extChartAt 𝓘(ℝ, Line) x).target := by
  rw [extChartAt_target]
  exact ⟨hw, _, rfl⟩

theorem area_pos (hw : w ∈ (chart x).target) : 0 < area g x w :=
  g.volumeDensityInChart_pos x (ext_target hw)

theorem area_smooth (hw : w ∈ (chart x).target) : ContDiffAt ℝ ∞ (area g x) w := by
  have h := (g.contDiffOn_metricInChart x 0 0).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (ext_target hw))
  have h' := h.comp (f := toLine) w
    ((toLine_analytic.of_le (m := ∞) (by simp)).restrict_scalars ℝ).contDiffAt
  have he : area g x = fun z => 2 * (g.metricInChart x (toLine z) 0 0).re := by
    funext z
    rw [area, KahlerForm.volumeDensityInChart, Matrix.det_fin_one, pow_one]
    rfl
  rw [he]
  exact contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp _ h')

theorem area_change (hw : w ∈ (chart x).target)
    (hy : (chart x).symm w ∈ (chart y).source) :
    area g x w = ‖fderiv ℂ (chart y ∘ (chart x).symm) w 1‖ ^ 2 *
      area g y (chart y ((chart x).symm w)) := by
  let p := (chart x).symm w
  have h := g.volumeDensityInChart_transition_normSq x y ((chart x).map_target hw) hy
  have he (v : M) : toLine (chart v p) = χ v p := toLine.apply_symm_apply _
  rw [change_derivative hw hy, Complex.sq_norm, area, area, he y]
  have h' : χ x p = toLine w := (χ x).right_inv hw
  rwa [← h']

end ArchimedeanHeightPairing.Curve
