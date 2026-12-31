module

public import ArchimedeanHeightPairing.Hodge.Closed
public import ArchimedeanHeightPairing.Fibre.Measurable
public import ArchimedeanHeightPairing.NonHolder.AppendixB.Pairing2D
import Mathlib.Tactic

/-!
# Extending the annular form

A real quadratic evaluation specified by smooth local potentials defines
a closed form. In particular, the primitives on the two ends of the
annulus need not take the same constant value.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Tate

open ArchimedeanHeightPairing.NonHolder.Core

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

theorem of_local_potentials (A : TangentBundle 𝓘(ℂ, E) X → ℝ)
    (h : ∀ x : X, ∃ g : X → ℝ, ∀ᶠ y in 𝓝 x,
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ g y ∧
      ∀ v, A ⟨y, v⟩ = Form.ddEval E g ⟨y, v⟩) :
    ∃ α : Form E X, α.eval = A ∧ α.Closed := by
  have hs : Form.SmoothEval A := by
    intro x v
    obtain ⟨g,hg⟩ := h x
    let e := chartAt E x
    have hx : e x ∈ e.target := e.map_source (mem_chart_source _ _)
    have he (y) (hy : y ∈ e.target) : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm y :=
      contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hy)
    have hd : Tendsto (fun r : E × E => e.symm r.1) (𝓝 (e x,v)) (𝓝 x) := by
      have hh : Tendsto (fun r : E × E => e.symm r.1) (𝓝 (e x,v)) (𝓝 (e.symm (e x))) :=
        (he _ hx).continuousAt.tendsto.comp (continuousAt_fst (p := (e x,v))).tendsto
      rwa [e.left_inv (mem_chart_source _ _)] at hh
    have hw : ContDiffAt ℝ ∞ (g ∘ e.symm) (e x) :=
      (hg.self_of_nhds.1.comp_of_eq (hol_smooth (he _ hx)) (e.left_inv (mem_chart_source _ _))).contDiffAt
    apply ((Form.levi_joint hw v).neg.div_const (4 * Real.pi)).congr_of_eventuallyEq
    filter_upwards [hd.eventually hg, (continuousAt_fst (p := (e x,v))).eventually
      (e.open_target.eventually_mem hx)] with r hr hr'
    exact (hr.2 _).trans (Form.eval_pull_at hr.1 (he _ hr') r.2)
  have hm (x) (v : TangentSpace 𝓘(ℂ,E) (x : X)) (c : ℂ) :
      A ⟨x,c • v⟩ = ‖c‖^2 * A ⟨x,v⟩ := by
    obtain ⟨g,hg⟩ := h x
    simp only [hg.self_of_nhds.2,Form.ddEval,map_smul]
    exact Form.dd_smul _ _ _ c
  have hq (x) (v w : TangentSpace 𝓘(ℂ,E) (x : X)) :
      A ⟨x,v+w⟩ + A ⟨x,v-w⟩ = 2 * A ⟨x,v⟩ + 2 * A ⟨x,w⟩ := by
    obtain ⟨g,hg⟩ := h x
    simp only [hg.self_of_nhds.2,Form.ddEval,map_add,map_sub]
    exact Form.dd_quad _ _ _ _
  refine ⟨⟨A,hs.continuous,hm,hq,hs⟩,rfl,fun x => ?_⟩
  obtain ⟨g,hg⟩ := h x
  refine ⟨g,?_⟩
  filter_upwards [hg] with y hy
  refine ⟨hy.1,?_⟩
  rintro p z rfl hp
  exact (hy.2 _).trans (Form.eval_pull_at hy.1 hp 1)

theorem density_eq (f : ℂ → ℝ) (z : ℂ) :
    minusDDC f z 1 = -ddcDensity1D f z := by
  simp only [minusDDC, levi, second, ddcDensity1D, planarLaplacian, smul_eq_mul, mul_one]
  ring

end ArchimedeanHeightPairing.Tate
