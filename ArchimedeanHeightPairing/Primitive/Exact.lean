module

public import ArchimedeanHeightPairing.Primitive.Invariance
import Mathlib.Tactic

/-!
# Forms admitting a single potential along the fibres

A base summand is invisible to every vertical test. This remains
true on the normalization of a singular component.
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


open ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry.Reduction

namespace Components

variable {D : Degeneration E X 1} {T : Over E D.π}

@[expose] def VerticalExact (D : Degeneration E X 1) (α : Form E X) (u : X → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u ∧
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℂ Z] (p : Z → X) (z : Z),
    ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,E) ω p z → ∀ t, (∀ w, D.π (p w) = t) →
      ∀ v : Z, α.pull p z v = minusDDC (u ∘ p) z v

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem VerticalExact.trivial (h : VerticalExact D α f) : FibreTrivial D α := by
  apply FibreTrivial.of_potential
  intro t _ _ G
  refine ⟨_,_,Fibre.represents D α G, (curvature_iff G (Regular.smooth_restriction G h.1)).mpr ?_⟩
  intro q z hq V hv hx
  exact (h.2 Line _ z hq.1 t (fun w => (q w).property) axis).symm.trans
    (Fibre.represents D α G q z hq V hv hx axis)

variable [SecondCountableTopology X]

theorem VerticalExact.degree (h : VerticalExact D α f) (C : Irreducible D) :
    IsDegree D α C 0 := by
  obtain ⟨Z,⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  let i := A.strictTransform C
  have hs : Smooth 1 (f ∘ A.curve i) :=
    fun x => (h.1 _).comp x (hol_smooth (A.curve_hol i x))
  rw [A.degree_iff, A.degree_eq]
  refine (Curve.degree_dd (A.metric i) hs).symm.trans ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  let q := (Curve.chart z).symm
  have hq := (A.curve_hol i _).comp _ (Curve.backward (Curve.target z))
  exact congrArg (· / _) (h.2 ℂ (A.curve i ∘ q) _ hq 0
    (fun w => A.curve_base i (q w)) 1).symm

theorem difference (h : permutation T = 1) (α : Form E X) (hβ : VerticalExact D β f)
    (C : Irreducible D) : IsDegree D (T.push α - α + β) C 0 := by
  obtain ⟨Z,⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  have hi := (A.degree_iff _ C).mp (invariant h ((A.degree_iff α C).mpr rfl))
  have he := (A.degree_iff _ C).mp (hβ.degree C)
  have hb : T.push α - α + β = T.push α - α - (-1:ℝ) • β := by
    apply Form.ext_eval
    funext w
    rw [Form.add_eval,Form.sub_eval _ ((-1:ℝ) • β), Form.smul_eval]
    ring
  rw [A.degree_iff,hb,A.degree_sub,A.degree_sub,A.degree_scale,← he,← hi]
  ring

end Components

end ArchimedeanHeightPairing.Elliptic
