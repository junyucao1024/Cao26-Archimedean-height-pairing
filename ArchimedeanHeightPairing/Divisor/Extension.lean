module

public import ArchimedeanHeightPairing.Divisor.Reduction
public import ArchimedeanHeightPairing.Holder.Integral
public import ArchimedeanHeightPairing.Strict.Formula
import Mathlib.Tactic

/-!
# Extension of the Archimedean height pairing of divisors

The correction is locally Hölder on the open disc. The logarithmic
coefficient of the classical height is minus one half that of the
pairing of the two Chern forms, with log |s|² used throughout.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s : ℂ} {x : X} {q : ℂ → level D.π s}
    {z : ℂ} {v b u : level D.π s → ℝ}

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

namespace Cartier

variable (C B : Cartier D)

theorem holder (hd : Disjoint C.S B.S) :
    ∃ H, Holder.Local H ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → C.correction B s = H s := by
  obtain ⟨γ, hγ⟩ := C.reduce B hd
  obtain ⟨H,hh,he⟩ := Fibre.extend D γ
  exact ⟨H,hh,fun s hs ht => (hγ s hs ht).trans (he s hs ht)⟩

variable (hc : C.DegreeZero) (hb : B.DegreeZero) (hd : Disjoint C.S B.S)
    {d h : ℂ → ℝ}

include hc hb hd

theorem exists_pairings :
    ∃ h d : ℂ → ℝ, ArchimedeanHeightPairing.Height D C.θ B.θ h ∧ C.Height B d := by
  obtain ⟨h,hh⟩ := height_exists (α := C.θ) (B.trivial hb)
  exact ⟨h,_,hh,C.exists_height B hc hd hh⟩

theorem extension (hh : ArchimedeanHeightPairing.Height D C.θ B.θ h) (he : C.Height B d) :
    ∃ H, Holder.Local H ∧ (∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      H s = C.correction B s ∧ h s = -2 * d s + H s) ∧
    (∀ c : ℝ, Extends h c → Extends d (-c / 2)) ∧ (∃! c, Extends d c) := by
  obtain ⟨H,hH,h₁⟩ := C.holder B hd
  have h₂ (s) (hs : s ≠ 0) (ht : ‖s‖ < 1) : h s = -2 * d s + H s :=
    (C.comparison B hc hb hd hh he hs ht).trans (by rw [h₁ s hs ht])
  have h₃ (c) (h : Extends h c) : Extends d (-c / 2) := by
    obtain ⟨u,hu,hq⟩ := h
    refine ⟨fun s => (H s - u s) / 2, (hH.continuous.sub hu).div_const _, fun s hs ht => ?_⟩
    linarith [h₂ s hs ht, hq s hs ht]
  obtain ⟨c,hc,_⟩ := hh.extension (C.trivial hc) (B.trivial hb)
  exact ⟨H,hH,fun s hs ht => ⟨(h₁ s hs ht).symm,h₂ s hs ht⟩,
    h₃,_,h₃ _ hc,fun _ h' => h'.unique (h₃ _ hc)⟩

theorem coefficient {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace Y] [ChartedSpace A Y] [IsManifold 𝓘(ℂ, A) ω Y] [T2Space Y]
    [SecondCountableTopology Y] [FiniteDimensional ℂ A]
    {R : Resolution A Y D 0} (L : Branches A R.π) (he : C.Height B d) :
    Extends d (-(L.slope C.θ B.θ) / 2) := by
  obtain ⟨h,_,hh,_⟩ := C.exists_pairings B hc hb hd
  obtain ⟨_,_,_,h₃,_⟩ := C.extension B hc hb hd hh he
  exact h₃ _ (ArchimedeanHeightPairing.Height.original_formula L hh (C.trivial hc) (B.trivial hb))

end Cartier
end ArchimedeanHeightPairing
