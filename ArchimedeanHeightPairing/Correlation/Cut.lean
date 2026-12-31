module

public import ArchimedeanHeightPairing.Correlation.Approximation
import Mathlib.Tactic

/-!
# Localizing total variation at a component

Use a label for each component upstairs, including the exceptional
ones. The integral with absolute values is needed here because a form
of zero degree need not have zero restriction.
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

open ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry.Snc Resolution
open scoped Classical

namespace Branches

variable {R : Resolution B Y D 0} (A : Branches B R.π)
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

open Correlation

variable [MeasurableSpace X] [BorelSpace X]

variable {F J : DiscForm Y} {i : A.Index}

@[expose] def labelTest (i : A.Index) (j : A.Index) : ℝ := if j = i then 1 else 0

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y]
    [FiniteDimensional ℂ B] [SecondCountableTopology Y] [MeasurableSpace X] [BorelSpace X] in
theorem binary (i j : A.Index) : A.labelTest i j = 0 ∨ A.labelTest i j = 1 := by
  unfold labelTest
  split <;> simp

@[expose] def ramp (i : A.Index) := (vertical (A.labelTest i)).L

@[expose] def cut (i : A.Index) (s : ℂ) (x : level D.π (s+0)) :=
  ArchimedeanHeightPairing.Model.step (R.lifted (A.ramp i).H s x / ell s)

omit [MeasurableSpace X] [BorelSpace X] in
theorem cut_nonneg (i : A.Index) (s : ℂ) (x : level D.π (s+0)) :
    0 ≤ A.cut i s x := ArchimedeanHeightPairing.Model.nonneg _

omit [MeasurableSpace X] [BorelSpace X] in
theorem cut_continuous :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i, Continuous (A.cut i s) := by
  apply eventually_all.mpr
  intro j
  filter_upwards [lift_continuous (A.ramp j) (A.constants_smooth _)] with s hs
  exact ArchimedeanHeightPairing.Model.smooth.continuous.comp (hs.div_const _)

omit [MeasurableSpace X] [BorelSpace X] in
theorem cut_separated (i j : A.Index) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x, A.cut i s x ≠ 0 → j ≠ i → A.cut j s x = 0 := by
  by_cases he : j = i
  · exact Eventually.of_forall fun _ _ _ h => (h he).elim
  have hh (k : A.Index) : A.labelTest i k + A.labelTest j k ≤ 1 := by
    by_cases h : k = i
    · simp [labelTest, h, Ne.symm he]
    rw [labelTest, ite_eq_right h, zero_add]
    rcases A.binary j k with h'|h' <;> simp [h']
  filter_upwards [(A.ramp i).separation (A.ramp j) hh] with s hs x hx _
  have hi : ¬ R.lifted (A.ramp i).H s x / ell s ≤ 2 / 3 := fun h => hx (ArchimedeanHeightPairing.Model.zero h)
  exact ArchimedeanHeightPairing.Model.zero (by linarith [hs x])

omit [MeasurableSpace X] [BorelSpace X] in
theorem cut_sum : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x, ∑ i, A.cut i s x ≤ 1 := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (A.cut_separated i)]
    with s hs x
  by_cases h : ∀ i, A.cut i s x = 0
  · simp [h]
  obtain ⟨i, hi⟩ := not_forall.mp h
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => hs i j x hi hj)]
  exact ArchimedeanHeightPairing.Model.le_one _

@[expose] def share (F : DiscForm Y) (i : A.Index) :=
  (A.mult i : ℝ) * ∫ z, |A.density F i z| ∂(A.metric i).volume

theorem cut_mass (hF : ∀ y, DiscForm.SmoothAt B F y) (i : A.Index) :
    Specializes (fun s => ∫ x, A.cut i s x * |R.den s F x| ∂vol (D := D) (t := 0) s)
      (A.share F i) := by
  refine (clipping_mode (A.ramp i) hF (A.binary i) (d := 1) one_ne_zero true).congr ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    apply integral_congr_ae
    filter_upwards with x
    simp only [lift_clip hs, pow_one]
    rfl
  rw [value, Branches.total, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have he (z : A.part i) : A.integrand F true (A.labelTest i ∘ A.label) i z =
        |A.density F i z| := by
      simp [integrand, A.mem_part.mp z.property, labelTest, mode]
    simp only [he, share]
  intro j _ hj
  have he (z : A.part j) : A.integrand F true (A.labelTest i ∘ A.label) j z = 0 := by
    simp [integrand, A.mem_part.mp z.property, labelTest, mode, hj]
  simp only [he, integral_zero, mul_zero]

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [IsManifold 𝓘(ℂ, B) ω Y]
    [FiniteDimensional ℂ B] [SecondCountableTopology Y] [MeasurableSpace X] [BorelSpace X] in
theorem sum_share (F : DiscForm Y) :
    ∑ i, A.share F i = A.value F true (fun _ => 1) := by
  simp only [share, value, Branches.total, integrand, one_mul, mode, ite_true]

end Branches
end ArchimedeanHeightPairing
