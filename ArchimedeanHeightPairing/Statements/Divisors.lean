module

public import ArchimedeanHeightPairing.Divisor.Extension
public import ArchimedeanHeightPairing.Horizontal.Section
public import ArchimedeanHeightPairing.Statements.Height
import Mathlib.Tactic

/-!
# The divisor comparison and the horizontal logarithm

Use just parametrizations and the top wedge in the statement of the
weak Green equation. Normalization by an additive constant drops out
because the second divisor has degree zero.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {D : Degeneration E X 1} {H : X → ℝ}

theorem horizontal_log (h : Horizontal.Section D H) (α : Form E X) :
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), Integrable (Fibre.test D α H s) (Fibre.μ D s)) ∧
    ∃ (f : ℂ → ℝ) (r p C : ℝ), 0 < r ∧ 0 < p ∧ 0 ≤ C ∧
      (∀ s : ℂ, s ≠ 0 → f s = Fibre.integral D α H s) ∧
      ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r, |f s - f t| ≤ C * ‖s - t‖ ^ p := by
  obtain ⟨b,hb⟩ := h.extend α
  obtain ⟨r,p,C,hr,hp,hc,he⟩ := hb.extend
  refine ⟨?_,_,r,p,C,hr,hp,hc,fun _ hs => Holder.fill_of_ne hs,he⟩
  filter_upwards [((h.atFibre 0).estimate (by simp) α).1] with s h
  rwa [add_zero] at h

namespace Cartier

variable (C B : Cartier D)

@[expose] def CycleHeight (d : ℂ → ℝ) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∃ f : level D.π s → ℝ,
    (∀ a u : level D.π s → ℝ, TraceEq E 1 D.π D.frames s u (fun x => -((↑(2 : ℕ) : ℝ) * Real.pi) * a x) →
      Integrable (fun z => f z * a z) (Fibre.μ D s) ∧
      (∫ z, f z * a z ∂Fibre.μ D s) = -((C.Z s).eval u) / (↑(2 : ℕ) : ℝ)) ∧
    (∀ x ∈ (B.Z s).support, ∀ᶠ z in 𝓝 x, ContinuousAt f z) ∧ d s = (B.Z s).eval f

variable {h d : ℂ → ℝ}

omit [SecondCountableTopology X] in
theorem cycle_iff : C.CycleHeight B d ↔ C.Height B d := by
  constructor
  · intro h s hs ht G
    let := G.atlas
    let := G.manifold
    let := G.compact
    obtain ⟨f,hf,hc,he⟩ := h s hs ht
    rw [Fibre.μ_eq D G hs] at hf
    exact ⟨f,fun a u hu => hf a u (G.trace_iff.mpr hu),hc,he⟩
  · intro h s hs ht
    obtain ⟨G⟩ := D.metric hs ht
    let := G.atlas
    let := G.manifold
    let := G.compact
    obtain ⟨f,hf,hc,he⟩ := h s hs ht G
    rw [Fibre.μ_eq D G hs]
    exact ⟨f,fun a u hu => hf a u (G.trace_iff.mp hu),hc,he⟩

variable (hc : C.DegreeZero) (hb : B.DegreeZero) (hd : Disjoint C.S B.S)
include hc hb hd

theorem pairings :
    ∃ h d : ℂ → ℝ, ArchimedeanHeightPairing.Height D C.θ B.θ h ∧ C.CycleHeight B d := by
  obtain ⟨h,d,hh,he⟩ := C.exists_pairings B hc hb hd
  exact ⟨h,d,hh,(C.cycle_iff B).mpr he⟩

theorem height_formula (hh : ArchimedeanHeightPairing.Height D C.θ B.θ h) (he : C.CycleHeight B d) :
    ∃ H, Holder.Local H ∧ (∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      H s = C.correction B s ∧ h s = -2 * d s + H s) ∧
    (∀ c : ℝ, Extends h c → Extends d (-c / 2)) ∧ (∃! c, Extends d c) :=
  C.extension B hc hb hd hh ((C.cycle_iff B).mp he)

end Cartier
end ArchimedeanHeightPairing
