module

public import ArchimedeanHeightPairing.Fibre.Form
public import ArchimedeanHeightPairing.FibreAnalysis.Regular.TopPower
public import ArchimedeanHeightPairing.FibreAnalysis.Geometry.Wave
import Mathlib.Tactic

/-!
# Regular fibre charts

Only a germ of a holomorphic inverse is required for the parametrizations
of the paper. This condition is open. We also record the change of parameter
to the metric chart, including the equality of the germs in the total space.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

theorem holomorphic_near {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] [IsManifold 𝓘(ℂ, B) ω Y] {f : X → Y} {x : X}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, B) ω f x) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, B) ω f y := by
  let e := chartAt E x
  let d := chartAt B (f x)
  have he : x ∈ e.source := mem_chart_source _ _
  have hd : f x ∈ d.source := mem_chart_source _ _
  have h₁ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm (e x) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source he))
  have h₂ : ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, B) ω d (f x) :=
    contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hd)
  let q := (d ∘ f) ∘ e.symm
  have hq : ContDiffAt ℂ ω q (e x) :=
    ((h₂.comp x hf).comp_of_eq h₁ (e.left_inv he)).contDiffAt
  have eq : f =ᶠ[𝓝 x] d.symm ∘ q ∘ e := by
    filter_upwards [e.open_source.eventually_mem he,
      hf.continuousAt.eventually (d.open_source.eventually_mem hd)] with y hy hy'
    simp only [Function.comp_apply, q, e.left_inv hy, d.left_inv hy']
  filter_upwards [e.open_source.eventually_mem he,
    hf.continuousAt.eventually (d.open_source.eventually_mem hd),
    (e.continuousAt he).eventually (hq.eventually (by simp)), eq.eventuallyEq_nhds]
    with y hy hy' hq' h
  have h₃ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e y :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hy)
  have h₄ : ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, B) ω d.symm (q (e y)) := by
    simp only [q, Function.comp_apply, e.left_inv hy]
    exact contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds (d.map_source hy'))
  exact (h₄.comp y (hq'.contMDiffAt.comp y h₃)).congr_of_eventuallyEq h

variable {D : Degeneration E X 1} {s : ℂ} {q : Line → level D.π s} {z : Line}
    {V : Frame X}

theorem param_near {π : X → ℂ} {q : Line → level π s} (hq : Param E q z) :
    ∀ᶠ w in 𝓝 z, Param E q w := by
  obtain ⟨hf, r, hr, he⟩ := hq
  filter_upwards [holomorphic_near hf, hf.continuousAt.eventually (holomorphic_near hr),
    he.eventuallyEq_nhds] with w h h' he'
  exact ⟨h, r, h', he'⟩

theorem param_positive (D : Degeneration E X 1) {q : Line → level D.π s}
    (hq : Param E q z) (hv : V ∈ D.frames) (hx : (q z).val ∈ V.domain) :
    0 < levi (V.pot ∘ Subtype.val ∘ q) z axis := by
  obtain ⟨hf, r, hr, he⟩ := hq
  exact D.kahler.positive_pull hf hr he hv hx axis_ne

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem through (G : MetricFibre D s) (x : level D.π s) :
    ∃ (p : Line → level D.π s) (w : Line), Param E p w ∧ p w = x ∧
      ∀ q : Line → level D.π s, ∀ z : Line, Param E q z → q z = x →
        ∃ f : Line → Line, ContDiffAt ℂ ω f z ∧ f z = w ∧ p ∘ f =ᶠ[𝓝 z] q := by
  let := G.atlas
  let := G.manifold
  let e := extChartAt 𝓘(ℝ, Line) x
  refine ⟨e.symm, e x, G.realizes.param x, e.left_inv (mem_extChartAt_source _), ?_⟩
  rintro q z hq rfl
  exact ⟨_, G.realizes.holomorphic hq, rfl,
    Realizes.change_inverse (Homeomorph.refl _) hq⟩

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem smooth_on_fibre (G : MetricFibre D s) {u : level D.π s → ℝ}
    (hu : ∀ q z, Param (n := 1) E q z → ContDiffAt ℝ ∞ (u ∘ q) z) :
    let := G.atlas
    let := G.manifold
    Smooth 1 u := by
  intro _ _ x
  exact contMDiffAt_iff_source.mpr (hu _ _ (G.realizes.param x)).contMDiffAt.contMDiffWithinAt

end ArchimedeanHeightPairing
