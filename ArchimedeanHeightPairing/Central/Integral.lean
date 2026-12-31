module

public import ArchimedeanHeightPairing.Statements.Integrability
import Mathlib.Tactic

/-!
# Finite energy and convergence for arbitrary ambient two-forms

The energy bound passes by Fatou. For the integral against a smooth
form we use the uniform bound on its vertical trace to apply the
signed convergence theorem. The subsequence is independent of the test.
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

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X} {L : ℝ}

/-- For a C¹ function on the regular curve the two integrability
requirements here are precisely the global W¹,² condition. -/
@[expose] def FiniteEnergy (D : Degeneration E X 1) (ν : Measure X) (u : X → ℝ) :=
  MemLp u (↑(2 : ℕ) : ENNReal) ν ∧ ∃ e : X → ℝ, Differential D u e ∧ Integrable e ν

variable [SecondCountableTopology X]
    (H : Volume D ν) (h : Hypotheses D U T) (hb : Tendsto b atTop (𝓝[≠] 0))
    (hu : Joint D b U u)

include H h hb hu

theorem energy (hl : LocalLimit D b U T u) : FiniteEnergy D ν u := by
  obtain ⟨L,hL⟩ := h.bounds
  have hh := hb.eventually hL
  obtain ⟨e,he,hd,_⟩ := differential h hb hl
  have hs := H.square hb hu (hh.mono fun _ hn => hn.continuous)
    (L := L) (hh.mono fun _ hn => hn.value)
  have hg := H.fatou hb he (hh.mono fun _ hn => hn.differential.1)
    (hh.mono fun _ hn y hy => hn.differential.2.1 ⟨y,hy⟩)
    (L := L) (hh.mono fun _ hn => hn.differential.2.2).frequently
  exact ⟨hs.1,e,hd,hg.1⟩

theorem tests (hr : Reduced D) : Tests D ν b U u := by
  obtain ⟨L,hL⟩ := h.bounds
  have hh := hb.eventually hL
  refine fiber_integral_of_Lp_bound hr H hb hu (hh.mono fun _ hn => hn.continuous)
    (p := 2) (K := ENNReal.ofReal (Real.sqrt L)) (by norm_num) ENNReal.ofReal_ne_top ?_
  filter_upwards [hh] with n hn
  have hm : MemLp (U ∘ Subtype.val) 2 (Fibre.μ D (b n)) :=
    (memLp_two_iff_integrable_sq hn.continuous.aestronglyMeasurable).mpr
      (moving_integrable (D := D) (U := fun x => U x ^ 2) hn.ne hn.lt (hn.continuous.pow 2))
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hm]
  simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat,Real.norm_eq_abs,sq_abs,
    ← one_div,← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hn.value)

end ArchimedeanHeightPairing.Central
