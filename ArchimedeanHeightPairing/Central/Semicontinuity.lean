module

public import ArchimedeanHeightPairing.Central.Dirichlet
import Mathlib.Tactic

/-!
# Lower semicontinuity for arbitrary positive powers

An extended real liminf keeps the statement valid without a uniform
bound. For the derivative the squared norm is computed in the same
product charts as the local convergence.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X}
    {L q : ℝ} {e : X → ℝ}

variable [SecondCountableTopology X]

namespace Volume

variable (H : Volume D ν) (hb : Tendsto b atTop (𝓝[≠] 0))
include H hb

theorem lower_integral (hu : Joint D b U u)
    (hc : ∀ᶠ n in atTop, Continuous (U ∘ (Subtype.val : level D.π (b n) → X)))
    (hn : ∀ᶠ n in atTop, ∀ y, D.π y = b n → 0 ≤ U y) :
    (∫⁻ x, ENNReal.ofReal (u x) ∂ν) ≤
      liminf (fun n => ENNReal.ofReal (mean D U (b n))) atTop := by
  by_contra! he
  obtain ⟨r,hr,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
  have hl : ∃ᶠ n in atTop, mean D U (b n) ≤ (r : ℝ) :=
    (frequently_lt_of_liminf_lt (h := hr)).mono fun _ h => ENNReal.ofReal_le_coe.mp h.le
  obtain ⟨hi,hr'⟩ := H.fatou hb hu hc hn hl
  have h₀ : 0 ≤ᵐ[ν] u := H.regular.mono fun _ hx => hu.nonneg hb hn hx
  rw [← ofReal_integral_eq_lintegral_ofReal hi h₀] at ht
  exact not_lt_of_ge (ENNReal.ofReal_le_coe.mpr hr') ht

theorem power (hu : Joint D b U u)
    (hc : ∀ᶠ n in atTop, Continuous (U ∘ (Subtype.val : level D.π (b n) → X)))
    (hq : 0 < q) :
    (∫⁻ x, ENNReal.ofReal (|u x| ^ q) ∂ν) ≤
      liminf (fun n => ENNReal.ofReal (mean D (fun x => |U x| ^ q) (b n))) atTop :=
  H.lower_integral hb (fun _ hx => (hu _ hx).abs.rpow_const (Or.inr hq.le))
    (hc.mono fun _ h => h.abs.rpow_const fun _ => Or.inr hq.le)
    (Eventually.of_forall fun _ _ _ => by positivity)

theorem gradient_power (h : Hypotheses D U T) (hu : LocalLimit D b U T u) :
    ∃ e, Differential D u e ∧ ∀ q : ℝ, 0 < q →
      (∫⁻ x, ENNReal.ofReal (|e x| ^ (q/2)) ∂ν) ≤ liminf (fun n =>
        ENNReal.ofReal (mean D (fun x => |action D U T x| ^ (q/2)) (b n))) atTop := by
  obtain ⟨_,hh⟩ := h.bounds
  obtain ⟨e,he,hd,_⟩ := differential h hb hu
  exact ⟨e,hd,fun _ hq => H.power hb he
    ((hb.eventually hh).mono fun _ hs => hs.differential.1) (half_pos hq)⟩

end Volume

end ArchimedeanHeightPairing.Central
