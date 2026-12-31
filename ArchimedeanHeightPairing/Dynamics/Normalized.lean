module

public import ArchimedeanHeightPairing.Dynamics.Action
public import ArchimedeanHeightPairing.Model.Volume
import ArchimedeanHeightPairing.FibreAnalysis.Volume.Constancy
import Mathlib.Tactic

/-!
# A normalized auxiliary Kähler form

Realize the frame metric as a tangent quadratic form, then use
ArchimedeanHeightPairing.FibreAnalysis' first variation theorem to divide by a single positive
constant on the whole punctured disc.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {π : X → B} {D : Degeneration E X 1} {s : ℂ} {α β Ω : Form E X}
    {f : X → ℝ} {a u : level D.π s → ℝ}

open ArchimedeanHeightPairing.LocalGeometry.TestFunction

namespace MetricForm

variable {F : Set (Frame X)} (b : LocalPotentials E F)

@[expose] def eval (w : TangentBundle 𝓘(ℂ, E) X) :=
  -(2 * Real.pi) * Form.ddEval E (frame b w.proj).pot w

theorem param {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {p : A → X} {z : A} {V : Frame X} (hp : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω p z)
    (hv : V ∈ F) (hx : p z ∈ V.domain) (v : A) :
    eval b ⟨p z, mfderiv 𝓘(ℂ, A) 𝓘(ℂ, E) p z v⟩ = levi (V.pot ∘ p) z v / 2 := by
  have h : frame b (p z) ∈ F ∧ p z ∈ (frame b (p z)).domain := (b.cover _).choose_spec
  rw [eval, Form.eval_pull_at (potential b h.1 h.2).self hp, minusDDC,
    b.agree_pull hp h.1 h.2 hv hx]
  have := Real.pi_pos
  field_simp
  ring

theorem regular : Form.SmoothEval (eval b) := by
  intro x v
  obtain ⟨V,hv,hx⟩ := b.cover x
  let e := chartAt E x
  have hm : x ∈ e.source := mem_chart_source _ _
  have ht := e.map_source hm
  have hn : e.symm (e x) ∈ V.domain := by rwa [e.left_inv hm]
  refine ((Form.levi_joint (b.smooth _ hv x hx) v).div_const 2).congr_of_eventuallyEq ?_
  have h : Tendsto (Prod.fst : E × E → E) (𝓝 (e x,v)) (𝓝 (e x)) := continuousAt_fst
  filter_upwards [h.eventually (e.open_target.eventually_mem ht),
    h.eventually ((e.continuousAt_symm ht).eventually (V.isOpen.eventually_mem hn))] with p hp hp'
  exact param b (contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hp)) hv hp' p.2

@[expose] def ambient : Form E X where
  eval := eval b
  continuous := (regular b).continuous
  smooth := regular b
  homogeneous x v c := by
    simp only [eval, Form.ddEval, map_smul]
    rw [mul_left_comm (‖c‖^2)]
    exact congrArg (-(2 * Real.pi) * ·) (Form.dd_smul _ _ _ c)
  quadratic x u v := by
    simp only [eval, Form.ddEval, map_add, map_sub, ← mul_add]
    rw [mul_left_comm 2, mul_add 2]
    exact congrArg (-(2 * Real.pi) * ·) (Form.dd_quad _ _ _ _)

theorem density (D : Degeneration E X 1) (s : ℂ) :
    IsDensity (ambient D.kahler.toLocalPotentials) D s 1 := by
  intro q z hq V hv hx v
  rw [Pi.one_apply, one_mul]
  exact param _ hq.1 hv hx v

end MetricForm

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

@[expose] def UnitMass (D : Degeneration E X 1) (Ω : Form E X) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ G : MetricFibre D s,
    (∫ x, Fibre.density D Ω s x ∂G.volume) = 1

theorem unit_mass [SecondCountableTopology X] (D : Degeneration E X 1) :
    ∃ Ω : Form E X, UnitMass D Ω := by
  obtain ⟨V,hv,h⟩ := FibreVolume.constant (D.kahler.relative 1 D.π)
  refine ⟨V⁻¹ • MetricForm.ambient D.kahler.toLocalPotentials, fun s hs ht G => ?_⟩
  rw [(Fibre.represents D _ G).unique G ((MetricForm.density D s).smul _)]
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, integral_const,
    Measure.real, h _ hs ht G, ENNReal.toReal_ofReal hv.le, mul_inv_cancel₀ hv.ne']

end ArchimedeanHeightPairing
