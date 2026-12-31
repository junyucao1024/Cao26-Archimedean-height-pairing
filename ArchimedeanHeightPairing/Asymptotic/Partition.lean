module

public import ArchimedeanHeightPairing.Asymptotic.Local
import Mathlib.Tactic

/-!
# Finite partition of unity on the whole family

Properness gives one punctured disc on which the partition is a
partition of unity on each whole fibre. On the central level we pull
the same cutoffs back to the normalization.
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

open ArchimedeanHeightPairing.LocalGeometry.Snc Resolution

namespace Branches

variable {R : Resolution B Y D t} {A : Branches B R.π} {i : level R.π 0}
    {v : A.Point → ℝ} {r : ℝ} {F : DiscForm Y} {H p q w : Y → ℝ}

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [T2Space Y]

variable {U : level R.π 0 → Set Y} (P : Partition B (level R.π 0) U)

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem sum_value (a : Bool) (hF : ∀ y, DiscForm.SmoothAt B F y) (hv : Continuous v) :
    ∑ i, A.value F a (weighted (P.χ i) v) = A.value F a v := by
  classical
  rw [value, total]
  simp only [value, total]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  apply congrArg (fun x : ℝ => (A.mult j : ℝ) * x)
  have hi (i : P.centres) (_ : i ∈ Finset.univ) :=
    integrand_integrable hF a (weighted_continuous (P.smooth i).continuous hv) j
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have he (i : P.centres) : A.integrand F a (weighted (P.χ i) v) j z =
      P.χ i z.val.val * A.integrand F a v j z := by
    rw [integrand, weighted, mul_assoc, mode_mul _ (P.nonneg _ _), integrand]
  simp_rw [he, ← Finset.sum_mul, (P.sum _ z.val.central).self_of_nhds, one_mul]

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [T2Space Y] in
theorem sum_up :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x, ∑ i, P.χ i (R.up s x) = 1 := by
  filter_upwards [self_mem_nhdsWithin,
    (R.nearby (fun y => ∑ i, P.χ i y = 1) P.sum).filter_mono nhdsWithin_le_nhds] with s hs h x
  exact h _ (R.up_base hs x)

omit [T2Space Y] in
theorem sum_ordinary (a : Bool) (hF : ∀ y, DiscForm.SmoothAt B F y) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (∑ i, ∫ x, mode a (P.χ i (R.up s x) * R.den s F x) ∂vol (D := D) (t := t) s) =
      ∫ x, mode a (R.den s F x) ∂vol (D := D) (t := t) s := by
  filter_upwards [admissible_near R.inside, sum_up P] with s hs h
  have hi (i : P.centres) (_ : i ∈ Finset.univ) : Integrable
      (fun x => mode a (P.χ i (R.up s x) * R.den s F x)) (vol (D := D) (t := t) s) :=
    Resolution.integrable hs ((mode_continuous a).comp
      (((P.smooth i).continuous.comp (R.up_continuous hs.1)).mul (R.den_continuous hs hF)))
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp_rw [mode_mul _ (P.nonneg _ _), ← Finset.sum_mul, h, one_mul]

omit [T2Space Y] in
theorem sum_logarithmic (hF : ∀ y, DiscForm.SmoothAt B F y)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Continuous (R.lifted H s)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (∑ i, ∫ x, P.χ i (R.up s x) * R.lifted H s x * R.den s F x ∂vol (D := D) (t := t) s) =
      R.integral F H s := by
  filter_upwards [admissible_near R.inside, sum_up P, hc] with s hs h hc'
  have hi (i : P.centres) (_ : i ∈ Finset.univ) : Integrable
      (fun x => P.χ i (R.up s x) * R.lifted H s x * R.den s F x) (vol (D := D) (t := t) s) :=
    Resolution.integrable hs ((((P.smooth i).continuous.comp (R.up_continuous hs.1)).mul hc').mul
      (R.den_continuous hs hF))
  rw [← integral_finsetSum _ hi, Resolution.integral]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Finset.sum_mul, ← Finset.sum_mul, h, one_mul]
  rfl

variable [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem system (hF : ∀ y, DiscForm.SmoothAt B F y) (L : A.Bridge v) :
    ∃ U, ∃ P : Partition B (level R.π 0) U, ∀ i : P.centres,
      ∃ r, LocalData F v L.H i.val r ∧ A.Cutoff i.val r (P.χ i) := by
  choose r hr using local_data hF L
  let U (i : level R.π 0) := A.window i (r i)
  obtain ⟨S⟩ := Partition.exists_near B A.compact (U := U)
    (fun i => window_mem (hr i).primary.axis (hr i).alternate.axis)
  exact ⟨U, S, fun i => ⟨_, hr i.val, S.smooth i, S.nonneg i, S.support i⟩⟩

theorem specialize (hF : ∀ y, DiscForm.SmoothAt B F y) (A : Branches B R.π) (a : Bool) :
    Holder.Value (fun s => ∫ x, mode a (R.den s F x) ∂vol (D := D) (t := t) s)
      (A.value F a (fun _ => 1)) := by
  obtain ⟨L⟩ := A.bridge_exists (fun _ => 0) contMDiff_const
  obtain ⟨U, S, h⟩ := system hF L
  refine (Holder.Value.sum (Finset.univ : Finset S.centres)
    (fun i s => ∫ x, mode a (S.χ i (R.up s x) * R.den s F x) ∂vol (D := D) (t := t) s)
    (fun i => A.value F a (weighted (S.χ i) (fun _ => 1))) ?_).congr
      (sum_ordinary S a hF) (sum_value S a hF continuous_const)
  intro i _
  obtain ⟨r, hr, hw⟩ := h i
  exact hr.ordinary hw hF a

theorem bridge_expansion (hF : ∀ y, DiscForm.SmoothAt B F y)
    (L : A.Bridge v) (hv : Continuous v)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Continuous (R.lifted L.H s)) :
    Holder.Expansion (R.integral F L.H) (A.value F false v) := by
  obtain ⟨U, S, h⟩ := system hF L
  refine (Holder.Expansion.sum (Finset.univ : Finset S.centres)
    (fun i s => ∫ x, S.χ i (R.up s x) * R.lifted L.H s x * R.den s F x
      ∂vol (D := D) (t := t) s)
    (fun i => A.value F false (weighted (S.χ i) v)) ?_).congr
      (sum_logarithmic S hF hc) (sum_value S false hF hv)
  intro i _
  obtain ⟨r, hr, hw⟩ := h i
  exact hr.logarithmic hw hF hv hc

end Branches
end ArchimedeanHeightPairing
