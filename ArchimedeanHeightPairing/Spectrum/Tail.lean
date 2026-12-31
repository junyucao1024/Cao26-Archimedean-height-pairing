module

public import ArchimedeanHeightPairing.Spectrum.HighTrace
import Mathlib.Tactic

/-!
# An intrinsic description of the high projection

Use the ordered eigenvalues with multiplicities, starting at zero,
and the Parseval identity on the actual level. There is no metric
atlas or choice of resolution in the definition of the remainder.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {D : Degeneration E X 1} {α β : Form E X} {U T : X → ℝ}

namespace Central

@[expose] def inner (D : Degeneration E X 1) (s : ℂ) (f g : level D.π s → ℝ) :=
  ∫ x, f x * g x ∂Fibre.μ D s

@[expose] def Tail (D : Degeneration E X 1) (α : Form E X) (H : X → ℝ) (s : ℂ) : Prop :=
  ∃ (v : level D.π s → ℝ) (a : ℕ → ℝ) (e : ℕ → level D.π s → ℝ),
    TraceEq E 1 D.π D.frames s v (fun x => -((↑(2 : ℕ) : ℝ) * Real.pi) * Fibre.density D α s x) ∧
    (∫ x, v x ∂Fibre.μ D s) = 0 ∧ Monotone a ∧ Tendsto a atTop atTop ∧
    (∀ i, 0 ≤ a i ∧ TraceEq E 1 D.π D.frames s (e i) (fun x => -a i * e i x)) ∧
    (∀ i j, inner D s (e i) (e j) = if i = j then 1 else 0) ∧
    (∀ f g, MemLp f (↑(2 : ℕ) : ENNReal) (Fibre.μ D s) → MemLp g (↑(2 : ℕ) : ENNReal) (Fibre.μ D s) →
      HasSum (fun i => inner D s f (e i) * inner D s (e i) g) (inner D s f g)) ∧
    ∀ x : level D.π s, H x.val = v x -
      ∑ i ∈ Finset.range (Nat.card (Irreducible D)), inner D s v (e i) * e i x

end Central

namespace Resolution.Family.Modes

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {s : ℂ}
    {R : Resolution B Y D 0}
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {α β : Form E X} {A : Branches B R.π} {U : R.Family α} {V : R.Family β} (P : U.Modes)

variable [SecondCountableTopology X]

theorem spectral_tail (hr : Reduced D) (hs : Admissible 0 s) :
    Central.Tail D α P.highTotal s := by
  obtain ⟨G,W,he,_⟩ := P.spectrum s hs
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hu := U.preferred s hs G
  rw [← add_zero s,Central.Tail]
  refine ⟨U.u s,W.value,W.vec,?_,?_,W.mono,W.unbounded,?_,?_,?_,?_⟩
  · rw [(Fibre.represents D α G).unique G (R.ambient_density hs α)]
    exact G.trace_iff.mpr hu.1
  · rw [Fibre.μ_eq D G hs.2.1]
    exact hu.2
  · exact fun i => ⟨W.nonneg i,G.trace_iff.mpr ⟨W.smooth i,fun x => congrFun (W.equation i) x⟩⟩
  · unfold Central.inner
    rw [Fibre.μ_eq D G hs.2.1]
    exact W.orth
  · unfold Central.inner
    rw [Fibre.μ_eq D G hs.2.1]
    exact fun _ _ hf hg => W.parseval hf hg
  intro x
  rw [highTotal,ArchimedeanHeightPairing.Central.assemble_eq,high,Pi.sub_apply,he,proj_apply,Branches.count_reduced hr,
    Nat.card_eq_fintype_card]
  unfold Central.inner
  rw [Fibre.μ_eq D G hs.2.1]
  rfl

end Resolution.Family.Modes

end ArchimedeanHeightPairing
