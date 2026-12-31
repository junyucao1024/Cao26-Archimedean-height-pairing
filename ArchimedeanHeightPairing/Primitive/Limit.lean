module

public import ArchimedeanHeightPairing.Primitive.Exact
import Mathlib.Tactic

/-!
# Bounded self-pairing of the defect at singular fibres

This is where the analytic projection argument uses the main
height theorem. Each component degree vanishes separately, even
if the fibre is reducible and carries multiplicities.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {α β Ω : Form E X} {f : X → ℝ} {x : X}
    {S : Symplectic E X} {A B : FormField V X 2}


open Components
open ArchimedeanHeightPairing.FibreAnalysis.Spectral

namespace Defect

variable [CompactSpace X] {F : Surface E X} {P : Over E F.π} {γ : Form ℂ Base}
    {c : ℝ} {hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f} {b : Base}

@[expose] def shift (γ : Form ℂ Base) (c : ℝ) {f : X → ℝ}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) (F : Surface E X) :=
  Form.dd hf - c • Form.pullback F.hol γ

theorem in_chart (d : F.Chart b) : d.restrict (form P α γ c hf) =
    (d.action P).push (d.restrict α) - d.restrict α + d.restrict (shift γ c hf F) := by
  have he : form P α γ c hf = P.push α - α + shift γ c hf F := by
    apply Form.ext_eval
    funext w
    simp only [form,shift,Form.add_eval,Form.sub_eval]
    ring
  rw [he,← d.restrict_push,← d.restrict_sub]
  rfl

theorem vertical (d : F.Chart b) :
    VerticalExact d.family (d.restrict (shift γ c hf F)) (f ∘ Subtype.val) := by
  refine ⟨d.smooth hf, ?_⟩
  intro Z _ _ p z hp t he v
  have hh := (contMDiff_subtypeVal _).comp z hp
  have hu : F.π ∘ Subtype.val ∘ p = fun _ => d.x t :=
    funext fun w => (d.fibre (p w)).symm.trans (congrArg d.x (he w))
  rw [Fibration.Chart.restrict, Form.pullback_apply _ _ hp]
  have hs (q : Z → X) (x : Z) (w : Z) :
      (shift γ c hf F).pull q x w = (Form.dd hf).pull q x w -
        c * (Form.pullback F.hol γ).pull q x w := Form.sub_eval _ _ _
  rw [hs, Form.pullback_apply F.hol γ hh, hu, Form.dd_pull hf hh]
  have hz := γ.homogeneous (d.x t) 0 0
  simp at hz
  rw [Form.pull, mfderiv_const]
  change minusDDC (f ∘ Subtype.val ∘ p) z v - c * γ.eval ⟨d.x t,0⟩ = minusDDC (f ∘ Subtype.val ∘ p) z v
  rw [hz,mul_zero,sub_zero]

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem trivial : F.Trivial (form P α γ c hf) := by
  intro b d
  rw [in_chart]
  exact ((d.action P).difference _).add (vertical d).trivial

variable [SecondCountableTopology X]

theorem degree_zero (d : F.Chart b) (hp : action d P = 1) (C : Irreducible d.family) :
    IsDegree d.family (d.restrict (form P α γ c hf)) C 0 := by
  rw [in_chart]
  exact difference (T := d.action P) hp _ (vertical d) C

theorem removable (d : F.Chart b) (hp : action d P = 1) {h : ℂ → ℝ}
    (hh : Height d.family (d.restrict (form P α γ c hf)) (d.restrict (form P α γ c hf)) h) :
    Extends h 0 := by
  have ht := trivial (P := P) (α := α) (γ := γ) (c := c) (hf := hf) b d
  obtain ⟨_,hi,_⟩ := intrinsic_matrix d.family
  have hd := degree_zero (α := α) (γ := γ) (c := c) (hf := hf) d hp
  simpa using hh.intrinsic_formula ht ht (v := 0) (w := 0) hd hd hi

end Defect

end ArchimedeanHeightPairing.Elliptic
