module

public import ArchimedeanHeightPairing.Primitive.Limit
public import ArchimedeanHeightPairing.Tate.Global
import Mathlib.Tactic

/-!
# Component degrees of the two dynamical differences
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.SemiFlat

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open Elliptic Elliptic.Components ArchimedeanHeightPairing.LocalGeometry.Reduction

variable {F : Surface E X} {P : Over E F.π} {Ω α β : Form E X} {b : Base} {c : F.Chart b}
    {s z : ℂ} {C : Patch F} {t : ℂ → ℂ} {f : X → ℝ}


variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

theorem zero (hp : action c P = 1) (Ω : Form E X) (Z : Irreducible c.family) :
    IsDegree c.family (c.restrict (P.push Ω - Ω)) Z 0 := by
  rw [c.restrict_sub,c.restrict_push]
  obtain ⟨Y,⟨R⟩⟩ := Resolution.exists_zero c.family
  obtain ⟨A⟩ := R.branches
  have hi := (A.degree_iff _ Z).mp (invariant (T := c.action P) hp
    ((A.degree_iff (c.restrict Ω) Z).mpr rfl))
  rw [A.degree_iff,A.degree_sub,← hi,sub_self]

/-- In the pullback convention for `Over`, the inverse map represents the
pushforward in the manuscript. Both differences are globally closed. -/
theorem differences (hp : action c P = 1) (hΩ : Ω.Kahler) :
    (P.push Ω - Ω).Closed ∧ (P.flip.push Ω - Ω).Closed ∧
    F.Trivial (P.push Ω - Ω) ∧ F.Trivial (P.flip.push Ω - Ω) ∧
    ∀ Z : Irreducible c.family, IsDegree c.family (c.restrict (P.push Ω - Ω)) Z 0 ∧
      IsDegree c.family (c.restrict (P.flip.push Ω - Ω)) Z 0 := by
  have hi : action c P⁻¹ = 1 := by rw [map_inv,hp,inv_one]
  exact ⟨(hΩ.1.push P).sub hΩ.1,(hΩ.1.push P.flip).sub hΩ.1,
    F.difference _ _,F.difference _ _,fun Z => ⟨zero hp Ω Z,zero hi Ω Z⟩⟩

end ArchimedeanHeightPairing.SemiFlat
