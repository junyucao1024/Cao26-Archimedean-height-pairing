module

public import ArchimedeanHeightPairing.Current.Parts
import Mathlib.Tactic

/-!
# Evaluating transported forms against a test

The weak derivative of a continuous function only uses its values, whereas
the identity with the smooth form uses integration by parts.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {π : X → B} {b : B} {s : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Current

variable {F : Fibration E X B} {P : Over E F.π} {γ : Form ℂ B}
    {u : B → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f}

namespace Test

variable (Q : Test E X)

@[expose] def read (α : Form E X) : ℝ :=
  ∫ z, Q.χ z * α.pull Q.p z Q.v

@[expose] def curvature (g : X → ℝ) : ℝ :=
  ∫ z, Q.L z * g (Q.p z)

@[expose] def limit (F : Fibration E X B) (γ : Form ℂ B) (u : B → ℝ) : ℝ :=
  Q.read (Form.pullback F.hol γ) - Q.curvature (u ∘ F.π)

theorem read_integrable (α : Form E X) :
    Integrable (fun z => Q.χ z * α.pull Q.p z Q.v) :=
  Q.integrable_mul Q.smooth.continuous Subset.rfl
    (fun z hz => (α.pull_fixed (Q.hol z hz) Q.v).continuousAt)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem curvature_integrable (h : Continuous f) :
    Integrable (fun z => Q.L z * f (Q.p z)) :=
  Q.integrable_mul Q.continuous_L Q.support_L
    (fun z hz => h.continuousAt.comp (Q.hol z hz).continuousAt)

theorem read_eq (h : ∀ z ∈ Q.K, α.pull Q.p z Q.v = β.pull Q.p z Q.v) :
    Q.read α = Q.read β := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ Q.K
  · exact congrArg (Q.χ z * ·) (h z hz)
  · simp [(Q.off hz).1]

theorem read_sub (α β : Form E X) :
    Q.read (α - β) = Q.read α - Q.read β := by
  unfold read
  rw [← integral_sub (Q.read_integrable _) (Q.read_integrable _)]
  simp only [Form.pull, Form.sub_eval, mul_sub]

omit [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B] in
theorem at_zero (P : Over E π) (α : Form E X) :
    Q.read (P.transport 0 α) = Q.read α := by
  apply Q.read_eq
  intro z hz
  rw [P.transport_pull 0 (Q.hol _ hz)]
  rfl

omit [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B] in
theorem step (P : Over E π) (α : Form E X) (n : ℕ) :
    Q.read (P.transport n (P.push α)) = Q.read (P.transport (n+1) α) := by
  apply Q.read_eq
  intro z hz
  rw [P.transport_pull n (Q.hol _ hz), P.transport_pull _ (Q.hol _ hz),
    Over.push, Form.pullback_apply _ _ (((P.iter_hol n) _).comp z (Q.hol _ hz)),
    Function.iterate_succ']
  rfl

omit [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B] in
theorem sub (P : Over E π) (α β : Form E X) (n : ℕ) :
    Q.read (P.transport n (α - β)) =
      Q.read (P.transport n α) - Q.read (P.transport n β) := by
  rw [← Q.read_sub]
  apply Q.read_eq
  intro z hz
  simp only [Form.pull, Form.sub_eval, Over.transport, Form.pullback, Function.comp_apply]

theorem base (P : Over E F.π) (γ : Form ℂ B) (n : ℕ) :
    Q.read (P.transport n (Form.pullback F.hol γ)) =
      Q.read (Form.pullback F.hol γ) := by
  apply Q.read_eq
  intro z hz
  rw [P.transport_pull n (Q.hol _ hz), Form.pullback_apply _ _
    (((P.iter_hol n) _).comp z (Q.hol _ hz)), Form.pullback_apply _ _ (Q.hol _ hz)]
  exact γ.pull_congr (Eventually.of_forall (fun w => P.iter_base n (Q.p w))) Q.v

omit [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B] in
theorem transport_dd (P : Over E π) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (n : ℕ) :
    Q.read (P.transport n (Form.dd hf)) = Q.curvature (f ∘ P.e^[n]) := by
  have hs (z) (hz : z ∈ Q.K) : SmoothNear Plane (f ∘ P.e^[n] ∘ Q.p) z := by
    filter_upwards [Q.hol_near hz] with w hw
    exact (hf _).comp w (hol_smooth (((P.iter_hol n) _).comp w hw))
  change _ = ∫ z, Q.L z * (f ∘ P.e^[n] ∘ Q.p) z
  rw [← Q.parts hs]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ Q.K
  · exact congrArg (Q.χ z * ·) ((P.transport_pull n (Q.hol _ hz) Q.v).trans
      (Form.dd_pull hf (((P.iter_hol n) _).comp z (Q.hol _ hz)) Q.v))
  · simp [(Q.off hz).1]

end Test
end Current
end ArchimedeanHeightPairing
