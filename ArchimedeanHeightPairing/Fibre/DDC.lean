module

public import ArchimedeanHeightPairing.Fibre.Tangent
public import ArchimedeanHeightPairing.Fibre.Disc
import Mathlib.Tactic

/-!
# The form −ddᶜ f on the total space

The definition is intrinsic via pullbacks by holomorphic maps, including
at ramification points. Its restriction to every regular fibre is the
curvature computed by the fibre Laplacian.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing
namespace Form

variable {E X A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    {f : X → ℝ} {p : A → X} {z : A}

@[expose] def ddEval (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (f : X → ℝ) (w : TangentBundle 𝓘(ℂ, E) X) : ℝ :=
  let e := chartAt E w.proj
  minusDDC (f ∘ e.symm) (e w.proj) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e w.proj w.2 : E)

variable (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)

theorem eval_pull_at (hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ f (p z))
    (hp : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω p z) (v : A) :
    ddEval E f ⟨p z, mfderiv 𝓘(ℂ, A) 𝓘(ℂ, E) p z v⟩ = minusDDC (f ∘ p) z v := by
  let e := chartAt E (p z)
  have hx : p z ∈ e.source := mem_chart_source _ _
  have ha : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e (p z) :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hx)
  have he : f ∘ p =ᶠ[𝓝 z] (f ∘ e.symm) ∘ (e ∘ p) := by
    filter_upwards [hp.continuousAt.eventually (e.open_source.eventually_mem hx)] with w hw
    exact congrArg f (e.left_inv hw).symm
  have hd : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm ((e ∘ p) z) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have hh : ContDiffAt ℝ ∞ (f ∘ e.symm) ((e ∘ p) z) :=
    (hs.comp_of_eq (hol_smooth hd) (e.left_inv hx)).contDiffAt
  have ht := mfderiv_comp z (ha.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at ht
  rw [minusDDC_congr he, minusDDC_comp hh (ha.comp z hp).contDiffAt]
  exact congrArg (minusDDC (f ∘ e.symm) (e (p z))) (congrArg (fun l => l v) ht.symm)

include hf in
theorem eval_pull (hp : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω p z) (v : A) :
    ddEval E f ⟨p z, mfderiv 𝓘(ℂ, A) 𝓘(ℂ, E) p z v⟩ = minusDDC (f ∘ p) z v :=
  eval_pull_at (hf _) hp v

include hf in
theorem dd_smooth : SmoothEval (ddEval E f) := by
  intro x v
  let e := chartAt E x
  have hx : e x ∈ e.target := e.map_source (mem_chart_source _ _)
  have he (y) (hy : y ∈ e.target) : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm y :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hy)
  have h := levi_joint ((hf _).comp _ (hol_smooth (he _ hx))).contDiffAt v
  refine (h.neg.div_const (4 * Real.pi)).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_fst (p := (e x, v))).eventually
    (e.open_target.eventually_mem hx)] with w hw
  exact eval_pull hf (he w.1 hw) w.2

theorem dd_smul (g : E → ℝ) (x v : E) (c : ℂ) :
    minusDDC g x (c • v) = ‖c‖^2 * minusDDC g x v := by
  rw [minusDDC, levi_complex, minusDDC]
  ring

theorem dd_quad (g : E → ℝ) (x u v : E) :
    minusDDC g x (u+v) + minusDDC g x (u-v) =
      2 * minusDDC g x u + 2 * minusDDC g x v := by
  simp only [minusDDC, ← add_div, ← neg_add, levi_quad]
  ring

@[expose] def dd (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) : Form E X where
  eval := ddEval E f
  continuous := (dd_smooth hf).continuous
  homogeneous x v c := by
    simp only [ddEval, map_smul]
    exact dd_smul _ _ _ c
  quadratic x u v := by
    simp only [ddEval, map_add, map_sub]
    exact dd_quad _ _ _ _
  smooth := dd_smooth hf

theorem dd_pull (hp : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω p z) (v : A) :
    (dd hf).pull p z v = minusDDC (f ∘ p) z v := eval_pull hf hp v

end Form
end ArchimedeanHeightPairing
