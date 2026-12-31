module

public import ArchimedeanHeightPairing.Fibre.DDC
public import ArchimedeanHeightPairing.Fibre.Linear
public import ArchimedeanHeightPairing.Fibre.Integral
public import ArchimedeanHeightPairing.Regular.Extension
import Mathlib.Tactic

/-!
# Multiplication by smooth functions and restrictions of exact forms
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

@[expose] def weight (α : Form E X) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) : Form E X where
  eval := fun w => f w.proj * α.eval w
  homogeneous x v c := by rw [α.homogeneous, mul_left_comm]
  quadratic x u v := by
    dsimp only
    rw [← mul_add, α.quadratic]
    ring
  smooth x v := by
    have h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (chartAt E x).symm (chartAt E x x) :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds
        ((chartAt E x).map_source (mem_chart_source _ _)))
    exact (((hf _).comp _ (hol_smooth h)).contDiffAt.comp (chartAt E x x,v)
      contDiffAt_fst).mul (α.smooth x v)
  continuous := (hf.continuous.comp (FiberBundle.continuous_proj _ _)).mul α.continuous

variable {D : Degeneration E X 1} {s : ℂ} {α : Form E X} {a : level D.π s → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)

theorem weight_density (ha : IsDensity α D s a) :
    IsDensity (α.weight hf) D s (fun y => f y.val * a y) := by
  intro q z hq V hv hx v
  change f (q z).val * α.pull (Subtype.val ∘ q) z v = _
  rw [ha q z hq V hv hx v, mul_assoc]

theorem dd_restriction (G : MetricFibre D s) :
    let := G.atlas; let := G.manifold
    Potential G.g (Fibre.density D (dd hf) s) (f ∘ Subtype.val) := by
  apply (curvature_iff G (Regular.smooth_restriction G hf)).mpr
  intro q z hq V hv hx
  exact (dd_pull hf hq.1 axis).symm.trans
    (Fibre.represents D (dd hf) G q z hq V hv hx axis)

end Form
end ArchimedeanHeightPairing
