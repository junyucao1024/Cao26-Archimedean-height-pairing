module

public import ArchimedeanHeightPairing.BaseChange.Power
public import ArchimedeanHeightPairing.Strict.Formula
import Mathlib.Tactic

/-!
# Descent through the cyclic base map

There is no continuous branch of the d-th root on a punctured disc.
Every choice of roots tends to zero, which is the only property
needed for the finite part. The logarithmic coefficient divides by d.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction ArchimedeanHeightPairing.FibreAnalysis.Spectral
variable {D' : Degeneration B Y 1}

variable {h : ℂ → ℝ} {c : ℝ} {d : ℕ}

theorem root_tendsto (hd : 0 < d) {r : ℂ → ℂ} (hr : ∀ z, r z ^ d = z) :
    Tendsto r (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (ball_mem_nhds (0 : ℂ) (pow_pos hε d))] with z hz
    rw [dist_zero_right]
    apply lt_of_not_ge
    intro he
    have hh := pow_le_pow_left₀ hε.le he d
    rw [← norm_pow, hr] at hh
    exact not_le_of_gt (mem_ball_zero_iff.mp hz) hh
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact fun he => hz (by change z = 0; rw [← hr z, show r z = 0 from he, zero_pow hd.ne'])

theorem FinitePart.descend (hd : 0 < d) (hh : FinitePart (fun z => h (z ^ d)) c) :
    FinitePart h (c / d) := by
  choose r hr using (fun z : ℂ => IsAlgClosed.exists_pow_nat_eq z hd)
  obtain ⟨b, hb⟩ := hh
  refine ⟨b, (hb.comp (root_tendsto hd hr)).congr' <| Eventually.of_forall fun z => ?_⟩
  dsimp only [Function.comp_apply]
  have he : (c / d) * ell z = c * ell (r z) := by
    rw [← hr z, ell_pow, hr, ← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast hd.ne')]
  rw [he, hr]

variable [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ, B) ω Y]
    [T2Space X] [T2Space Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    {α β : Form B Y} (p : PowerChange D D' d)

namespace PowerChange

omit [SecondCountableTopology X] in
theorem descend (ha : FibreTrivial D' α) (hb : FibreTrivial D' β) (hh : Height D' α β h)
    {k : ℂ → ℝ} (hk : Height D (Form.pullback p.hol α) (Form.pullback p.hol β) k)
    (he : Extends k c) : Extends h (c / d) := by
  apply hh.extends_of_finite ha hb
  apply FinitePart.descend p.pos
  obtain ⟨b, h'⟩ := he.finite
  refine ⟨b, h'.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ball_mem_nhds (0 : ℂ) one_pos)] with z hz hr
  exact congrArg (· - c * ell z) (hk.unique (p.height ha hb hh) (p.trivial ha) hz
    (mem_ball_zero_iff.mp hr))

variable {B₁ Y₁ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℂ B₁]
    [TopologicalSpace Y₁] [ChartedSpace B₁ Y₁] [IsManifold 𝓘(ℂ, B₁) ω Y₁]
    [T2Space Y₁] [FiniteDimensional ℂ B₁] [SecondCountableTopology Y₁]
    {R : Resolution B₁ Y₁ D 0} (A : Branches B₁ R.π)

/-- One can compute the coefficient on any semistable model. -/
theorem formula (ha : FibreTrivial D' α) (hb : FibreTrivial D' β) (hh : Height D' α β h) :
    Extends h (A.slope (Form.pullback p.hol α) (Form.pullback p.hol β) / d) := by
  have he := p.height ha hb hh
  exact p.descend ha hb hh he (he.original_formula A (p.trivial ha) (p.trivial hb))

end PowerChange
end ArchimedeanHeightPairing
