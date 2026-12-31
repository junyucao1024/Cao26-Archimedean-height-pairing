module

public import ArchimedeanHeightPairing.Fibre.Height
import Mathlib.Tactic

/-!
# Linear operations on the smooth forms and their traces
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open ArchimedeanHeightPairing.FibreAnalysis.Spectral

variable {D : Degeneration E X 1} {s : ℂ} {α β : Form E X} {a b : level D.π s → ℝ}

namespace Form

@[expose] def plus (α β : Form E X) : Form E X where
  eval := α.eval + β.eval
  continuous := α.continuous.add β.continuous
  homogeneous x v c := by simp only [Pi.add_apply, α.homogeneous, β.homogeneous, mul_add]
  quadratic x u v := by
    simp only [Pi.add_apply]
    linarith only [α.quadratic x u v, β.quadratic x u v]
  smooth x v := (α.smooth x v).add (β.smooth x v)

@[expose] def scale (r : ℝ) (α : Form E X) : Form E X where
  eval := fun x => r * α.eval x
  continuous := continuous_const.mul α.continuous
  homogeneous x v c := by rw [α.homogeneous, mul_left_comm]
  quadratic x u v := by rw [← mul_add, α.quadratic]; ring
  smooth x v := contDiffAt_const.mul (α.smooth x v)

instance : Add (Form E X) := ⟨plus⟩
instance : SMul ℝ (Form E X) := ⟨scale⟩
instance : Sub (Form E X) := ⟨fun u v => u + (-1 : ℝ) • v⟩

theorem add_eval (α β : Form E X) (x : TangentBundle 𝓘(ℂ, E) X) :
    (α + β).eval x = α.eval x + β.eval x := rfl
theorem smul_eval (r : ℝ) (α : Form E X) (x : TangentBundle 𝓘(ℂ, E) X) :
    (r • α).eval x = r * α.eval x := rfl
theorem sub_eval (α β : Form E X) (x : TangentBundle 𝓘(ℂ, E) X) :
    (α - β).eval x = α.eval x - β.eval x := by
  change α.eval x + -1 * β.eval x = _
  ring

end Form

namespace IsDensity

theorem add (ha : IsDensity α D s a) (hb : IsDensity β D s b) :
    IsDensity (α + β) D s (a + b) := by
  intro q z h V hv hx v
  rw [Form.pull, Form.add_eval, Pi.add_apply, add_mul]
  exact congrArg₂ (· + ·) (ha q z h V hv hx v) (hb q z h V hv hx v)

theorem smul (ha : IsDensity α D s a) (r : ℝ) :
    IsDensity (r • α) D s (r • a) := by
  intro q z h V hv hx v
  rw [Form.pull, Form.smul_eval, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact congrArg (r * ·) (ha q z h V hv hx v)

theorem sub (ha : IsDensity α D s a) (hb : IsDensity β D s b) :
    IsDensity (α - β) D s (a - b) := by
  intro q z h V hv hx v
  rw [Form.pull, Form.sub_eval, Pi.sub_apply, sub_mul]
  exact congrArg₂ (· - ·) (ha q z h V hv hx v) (hb q z h V hv hx v)

end IsDensity

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

namespace FibreTrivial

theorem of_potential (h : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ G : MetricFibre D s,
    let := G.atlas
    let := G.manifold
    ∃ a u, IsDensity α D s a ∧ Potential G.g a u) : FibreTrivial D α := by
  intro s hs ht μ hμ a ha
  obtain ⟨G⟩ := D.metric hs ht
  let := G.atlas
  let := G.manifold
  let := G.compact
  obtain ⟨b, u, hb, hu⟩ := h s hs ht G
  rw [G.topPower_unique hs hμ (volume_top G), ha.unique G hb]
  exact hu.degree

theorem add (ha : FibreTrivial D α) (hb : FibreTrivial D β) : FibreTrivial D (α + β) := by
  apply of_potential
  intro s hs ht G
  let := G.atlas
  let := G.manifold
  obtain ⟨a, h⟩ := density_exists G α
  obtain ⟨b, h'⟩ := density_exists G β
  obtain ⟨u, hu, _⟩ := ha.preferred hs ht G h
  obtain ⟨v, hv, _⟩ := hb.preferred hs ht G h'
  exact ⟨_, _, h.add h', hu.1.add hv.1⟩

theorem smul (ha : FibreTrivial D α) (r : ℝ) : FibreTrivial D (r • α) := by
  apply of_potential
  intro s hs ht G
  let := G.atlas
  let := G.manifold
  obtain ⟨a, h⟩ := density_exists G α
  obtain ⟨u, hu, _⟩ := ha.preferred hs ht G h
  exact ⟨_, _, h.smul r, hu.1.smul r⟩

theorem sub (ha : FibreTrivial D α) (hb : FibreTrivial D β) : FibreTrivial D (α - β) :=
  ha.add (hb.smul (-1))

end FibreTrivial
end ArchimedeanHeightPairing
