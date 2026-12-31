module

public import ArchimedeanHeightPairing.Tate.Modulus
public import ArchimedeanHeightPairing.Statements.Height
import Mathlib.Tactic

/-!
# Appendix B in the height formalism

The integral of a form on a component can also be read from its
self-pairing. Since the explicitly evaluated self-pairing is continuous,
the intersection form criterion forces every component degree to vanish.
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

variable {D : Degeneration E X 1} {r R : ℝ} {a b : ℝ → ℝ} {z s q : ℂ}
    {α β : Form E X}

/-- A Tate family over the unit disc after shrinking and rescaling the base.
The base coordinate need not normalize the unit in the Tate parameter. -/
structure Family (D : Degeneration E X 1) (n : ℕ) (r R : ℝ) extends Tube D r R where
  Q : ℂ → ℂ
  order : HasOrder Q n
  uniformize : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∃ C : Cover D s (Q s), Compatible toTube C

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}

namespace Family

variable (A : Family D n r R)

theorem trivial (ha : IsZeroMeanBumpOn r R a) : FibreTrivial D (A.form ha) := by
  intro s hs ht μ hμ f hf
  obtain ⟨C,hC⟩ := A.uniformize s hs ht
  obtain ⟨G⟩ := D.metric hs ht
  rw [G.topPower_unique hs hμ (volume_top G)]
  exact hC.zero ht G ha hf

theorem height (ha : IsZeroMeanBumpOn r R a) (hb : IsZeroMeanBumpOn r R b) :
    Height D (A.form ha) (A.form hb) (fun s => value a b (A.Q s)) := by
  intro s hs ht μ hμ f g hf hg u hu
  obtain ⟨C,hC⟩ := A.uniformize s hs ht
  obtain ⟨G⟩ := D.metric hs ht
  rw [G.topPower_unique hs hμ (volume_top G)]
  exact (hC.formula ht G ha hb hf hg hu).symm

/-- The equality with the old integral uses an actual solution on the original fibre. -/
theorem comparison (ha : IsZeroMeanBumpOn r R a) (hb : IsZeroMeanBumpOn r R b)
    {h : ℂ → ℝ} (hh : Height D (A.form ha) (A.form hb) h)
    (hs : s ≠ 0) (ht : ‖s‖ < 1) :
    ∃ (C : Cover D s (A.Q s)) (u : level D.π s → ℝ),
      Compatible A.toTube C ∧
      TraceEq E 1 D.π D.frames s u (fun x => -(2 * Real.pi) * Fibre.density D (A.form ha) s x) ∧
      IsTateFiberPotential r 1 a (A.Q s) (u ∘ C.p) ∧
      h s = tateFiberPairingIntegral r 1 b (A.Q s) (u ∘ C.p) := by
  obtain ⟨C,hC⟩ := A.uniformize s hs ht
  obtain ⟨G⟩ := D.metric hs ht
  obtain ⟨u,⟨hu,_⟩,_⟩ := normalized_potential (A.trivial ha) s hs ht
  let := G.atlas
  let := G.manifold
  have hv := Fibre.represents D (A.form ha) G
  have hw := Fibre.represents D (A.form hb) G
  refine ⟨C,u,hC,hu,hC.solution ht ha hv hu,?_⟩
  exact (hh s hs ht _ (volume_top G) _ _ hv hw _ hu).trans
    (hC.integral ht G hb hw (G.trace_iff.mp hu).1.continuous)

variable [SecondCountableTopology X]

theorem continuous (ha : IsZeroMeanBumpOn r R a) (hb : IsZeroMeanBumpOn r R b) :
    ContinuousOn (fun s => value a b (A.Q s)) (ball 0 1) := by
  intro s hs
  by_cases he : s = 0
  · subst s
    exact (A.order.modulus A.inner A.outer ha hb).1.continuousWithinAt
  exact ((A.height ha hb).regular (A.trivial ha) (A.trivial hb) he
    (mem_ball_zero_iff.mp hs)).continuousWithinAt

theorem component (ha : IsZeroMeanBumpOn r R a) (C : Irreducible D) :
    IsDegree D (A.form ha) C 0 := by
  have he : Extends (fun s => value a a (A.Q s)) 0 :=
    ⟨_,A.continuous ha ha,fun _ _ _ => by rw [zero_mul,zero_add]⟩
  exact ((A.height ha ha).self_coefficient (A.trivial ha) he).2.mp rfl C

/-- A smooth closed form with a continuous self-height that is not Hölder of
any positive order at the singular value. -/
theorem obstruction :
    ∃ (α : Form E X) (h : ℂ → ℝ) (c d : ℝ),
      0 < d ∧ α.Closed ∧ FibreTrivial D α ∧ (∀ C, IsDegree D α C 0) ∧
      Height D α α h ∧ (∀ s, h s = c - d / width (A.Q s)) ∧
      ContinuousOn h (ball 0 1) ∧ IsLogHolderNearZero h ∧ ¬ IsHolderAtZero h := by
  obtain ⟨χ,_,_,_,_,_,ha,hp⟩ :=
    ArchimedeanHeightPairing.NonHolder.AppendixB.exists_nonneg_bump_witness A.inner A.outer
  have hm := A.order.modulus A.inner A.outer ha ha
  refine ⟨A.form ha,_,pairingConst (deriv χ) (deriv χ),_,half_pos hp,
    A.closed ha,A.trivial ha,A.component ha,A.height ha ha,fun s => ?_,
    A.continuous ha ha,hm.2.1,hm.2.2 hp.ne'⟩
  rw [value,mul_one_div]

end Family
end ArchimedeanHeightPairing.Tate
