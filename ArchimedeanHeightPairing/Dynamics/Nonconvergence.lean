module

public import ArchimedeanHeightPairing.Period.Finite
public import ArchimedeanHeightPairing.Period.Vanish
import Mathlib.Tactic

/-!
# The obstruction to locally uniform convergence

A stationary Betti atlas for a translation of infinite order would
supply a nonzero holomorphic period differential of finite energy on
the punctured sphere. This proves the needed special case of Betti
rigidity directly, including on an isotrivial fibration.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {s w z : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

open Betti

variable {C D : Patch F} {a b a' b' : ℝ}

variable (S : Symplectic E X) [T2Space X] [CompactSpace X] [PreconnectedSpace X]

include S

theorem nonstationary (hp : ¬ IsOfFinOrder P) : ¬ locus F ⊆ Patch.stationary P := by
  intro h
  obtain ⟨A⟩ := Atlas.exists_atlas h
  obtain ⟨χ,hχ⟩ := A.detect S hp
  obtain ⟨s,hs⟩ := (connected_locus F).1
  exact hχ s hs (Square.vanish (by simpa [locus] using finite_punctures F)
    (A.hol S χ) (A.square S χ hχ) hs)

theorem nonconvergence (hu : Uniformized F) (hm : Mixed F)
    (hp : ¬ IsOfFinOrder P) (hΩ : Ω.Positive) : ¬ F.C0Loc P Ω :=
  fun h => nonstationary S hp (Patch.stationary_of_limit S hu hm hp hΩ h)

end Elliptic
end ArchimedeanHeightPairing
