module

public import ArchimedeanHeightPairing.Symplectic.Multiplicity
import Mathlib.Tactic

/-!
# A nonflat smooth fibre on an elliptic surface

We need no selected singular fibre or point of a simple component.
If all regular fibres were flat, their common length function would
first force equal multiplicity. Primitivity of the fibre forces that
multiplicity to be one, contradictory at a critical value.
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

open Two

variable {m n : ℕ} {v : Plane}

variable [CompactSpace X] [T2Space X] (S : Symplectic E X)
include S

theorem exists_nonflat (hu : Uniformized F) (hd : Discriminant F) (hn : NoMultiple F)
    (hΩ : Ω.Positive) : ∃ (C : Patch F) (r : ℂ), r ∈ C.U ∧ ¬ C.Flat Ω r := by
  by_contra! hall
  obtain ⟨s,hs⟩ := S.bad_affine hu
  obtain ⟨m,⟨R⟩,_⟩ := hn s hs 2 (by decide)
  have he : m = 1 := by
    have hp := R.pos
    by_contra h
    obtain ⟨n,⟨T⟩,ht⟩ := hn s hs m (by omega)
    have e : m = n := le_antisymm (T.compare S hu hΩ hall R) (R.compare S hu hΩ hall T)
    exact ht (dvd_of_eq e)
  subst m
  obtain ⟨x,hx,he⟩ := hd s hs
  have hm : Mixed F := ⟨s,x,R.p 0,hx,R.center,he,R.simple S hΩ⟩
  obtain ⟨C,r,hr,h⟩ := nonflat S hu hm hΩ
  exact h (hall C r hr)

end Elliptic
end ArchimedeanHeightPairing
