module

public import ArchimedeanHeightPairing.Fibration.Degeneration
public import ArchimedeanHeightPairing.Dynamics.Extension
import Mathlib.Tactic

/-!
# Restricting the cohomological identity

Equality in Bott–Chern classes means equality of representatives
modulo the curvature of a global smooth real function. The base
summand vanishes on every vertical parameter.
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

namespace Fibration

variable [CompactSpace X] [T2Space B]
    {F : Fibration E X B} {P : Over E F.π} {γ : Form ℂ B}
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f}

@[expose] def Split (F : Fibration E X B) (P : Over E F.π) (α : Form E X) (γ : Form ℂ B)
    {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) : Prop :=
  P.push α - α = Form.pullback F.hol γ - Form.dd hf

namespace Chart

variable (c : F.Chart b)

omit [CompactSpace X] [T2Space B] [IsManifold 𝓘(ℂ) ω B] in
theorem restrict_sub (α β : Form E X) :
    c.restrict (α - β) = c.restrict α - c.restrict β := by
  apply Form.ext_eval
  funext w
  rw [Form.sub_eval]
  exact Form.sub_eval α β _

omit [IsManifold 𝓘(ℂ) ω B] [IsManifold 𝓘(ℂ, E) ω X] in
theorem map_base (x : level c.family.π s) : F.π x.val.val = c.x s :=
  (c.fibre x.val).symm.trans (congrArg c.x x.property)

omit [CompactSpace X] [T2Space B] [IsManifold 𝓘(ℂ) ω B] [IsManifold 𝓘(ℂ, E) ω X] in
theorem smooth (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y : c.region => f y.val) :=
  hf.comp (fun x => hol_smooth (contMDiff_subtypeVal x))

theorem equation (he : F.Split P α γ hf) :
    (c.action P).Equation (c.restrict α) (fun y => f y.val) := by
  intro s _ _ q z hq
  let w := Subtype.val ∘ q
  let p := Subtype.val ∘ w
  have hp : ContMDiffAt 𝓘(ℂ, Line) 𝓘(ℂ, E) ω p z :=
    (contMDiff_subtypeVal _).comp z hq.1
  have h := congrArg (fun θ : Form E X => θ.pull p z axis) he
  change (P.push α - α).pull p z axis = (Form.pullback F.hol γ - Form.dd hf).pull p z axis at h
  have sub (θ η : Form E X) :
      (θ - η).pull p z axis = θ.pull p z axis - η.pull p z axis := Form.sub_eval _ _ _
  have hz : F.π ∘ p = fun _ => c.x s := funext fun y => c.map_base (q y)
  have hc : γ.pull (fun _ : Line => c.x s) z axis = 0 := by
    have h' := γ.homogeneous (c.x s) 0 0
    simp at h'
    rw [Form.pull, mfderiv_const]
    exact h'
  rw [sub, sub, Form.pullback_apply F.hol _ hp, hz, hc, Form.dd_pull hf hp] at h
  rw [← c.restrict_push, restrict, restrict, Form.pullback_apply _ _ hq.1,
    Form.pullback_apply _ _ hq.1]
  change (P.push α).pull p z axis + minusDDC (f ∘ p) z axis = α.pull p z axis
  linarith

end Chart

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

@[expose] def Trivial (F : Fibration E X B) (α : Form E X) : Prop :=
  ∀ (b : B) (c : F.Chart b), FibreTrivial c.family (c.restrict α)

omit [IsManifold 𝓘(ℂ) ω B] in
theorem difference (P : Over E F.π) (Ω : Form E X) : F.Trivial (P.push Ω - Ω) := by
  intro b c
  rw [c.restrict_sub, c.restrict_push]
  exact (c.action P).difference _

end Fibration
end ArchimedeanHeightPairing
