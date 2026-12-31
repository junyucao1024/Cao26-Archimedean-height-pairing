module

public import ArchimedeanHeightPairing.BaseChange.Integral
public import ArchimedeanHeightPairing.Pairing.Bilinear
import Mathlib.Tactic

/-!
# Pulling back real (1,1)-forms by an analytic map

All pullbacks are defined by the tangent map. On a parametrized disc
the formula reduces to the chain rule.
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

open ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction ArchimedeanHeightPairing.FibreAnalysis.Spectral
variable {D' : Degeneration B Y 1}

variable [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ, B) ω Y]
    {f : X → Y} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, B) ω f)

namespace Form

@[expose] def pullback (α : Form B Y) : Form E X where
  eval := α.eval ∘ tangentMap 𝓘(ℂ, E) 𝓘(ℂ, B) f
  continuous := α.continuous.comp (hf.continuous_tangentMap (by simp))
  homogeneous x v c := by
    change α.eval ⟨f x, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, B) f x (c • v)⟩ =
      ‖c‖ ^ 2 * α.eval ⟨f x, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, B) f x v⟩
    rw [map_smul, α.homogeneous]
  quadratic x v w := by
    let d := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, B) f x
    change α.eval ⟨f x, d (v + w)⟩ + α.eval ⟨f x, d (v - w)⟩ =
      2 * α.eval ⟨f x, d v⟩ + 2 * α.eval ⟨f x, d w⟩
    rw [map_add, map_sub, α.quadratic]
  smooth x v := by
    let c := chartAt E x
    have he (z) (hz : z ∈ c.target) :
        ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm z :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz)
    have hx := c.map_source (mem_chart_source E x)
    apply (α.pull_smooth ((hf _).comp (c x) (he _ hx)) v).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p := (c x, v))).eventually
      (c.open_target.eventually_mem hx)] with p hp
    rw [pull, mfderiv_comp _ ((hf _).mdifferentiableAt (by simp))
      ((he _ hp).mdifferentiableAt (by simp))]
    rfl

theorem pullback_apply (α : Form B Y) {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {q : A → X} {z : A} (hq : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω q z) (v : A) :
    (pullback hf α).pull q z v = α.pull (f ∘ q) z v := by
  rw [pull, pull, mfderiv_comp _ ((hf _).mdifferentiableAt (by simp))
    (hq.mdifferentiableAt (by simp))]
  rfl

end Form

theorem FibreMap.pulls (p : FibreMap D D' s t) (h : ∀ x, (p.e x).val = f x.val)
    (α : Form B Y) : p.Pulls α (Form.pullback hf α) := by
  intro q z hq
  rw [Form.pullback_apply hf α hq.1]
  exact α.pull_congr (Eventually.of_forall fun _ => (h _).symm) _

end ArchimedeanHeightPairing
