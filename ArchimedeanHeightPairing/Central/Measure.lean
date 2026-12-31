module

public import ArchimedeanHeightPairing.Central.Branches
import Mathlib.Tactic

/-!
# The area measure on the reduced central fibre

Sum the pushforwards of the pulled-back area on the normalizations.
This also records the integration formula for Borel weights without
any boundedness hypothesis beyond integrability.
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

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {R : Resolution B Y D 0}
    {A : Branches B R.π} {i : A.Index} [T2Space X] [T2Space Y]

variable (A) (i)

@[expose] def mass : Measure (A.part i) :=
  (A.metric i).volume.withDensity fun z => ENNReal.ofReal (A.density R.area i z)

variable [MeasurableSpace X] [BorelSpace X]

@[expose] def branch : Measure X := (mass A i).map (A.curve i)

@[expose] def measure : Measure X := ∑ i : A.Index, branch A i

@[expose] def weight (u : X → ℝ) (z : A.part i) :=
  u (A.curve i z) * A.density R.area i z

omit [T2Space X] [BorelSpace X] [MeasurableSpace X] in
theorem mass_finite : IsFiniteMeasure (mass A i) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (Poisson.integrable _ (area_continuous A i))
    (Eventually.of_forall (area_positive_weak A i))]
  exact ENNReal.ofReal_ne_top

omit [T2Space X] [BorelSpace X] in
theorem finite : IsFiniteMeasure (measure A) := by
  let (i : A.Index) : IsFiniteMeasure (branch A i) := by
    let := mass_finite A i
    exact Measure.isFiniteMeasure_map _ _
  unfold measure
  infer_instance

theorem regular (hr : Reduced D) : ∀ᵐ x ∂measure A, x ∈ reg D := by
  refine ae_finsetSum_measure_iff.mpr fun j _ => ?_
  rw [branch,ae_map_iff (A.curve_hol _).continuous.measurable.aemeasurable
    (show MeasurableSet {x | x ∈ reg D} from measurable_reg D)]
  by_cases hj : A.Strict j
  · exact (regular_ae hr hj).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  simp [mass,contracted A j hj]

omit [T2Space X] in
theorem branch_integral (hu : AEStronglyMeasurable u (branch A i)) :
    (∫ x, u x ∂branch A i) = ∫ z, weight A i u z ∂(A.metric i).volume := by
  rw [branch,integral_map (A.curve_hol i).continuous.measurable.aemeasurable hu,mass,
    integral_withDensity_eq_integral_toReal_smul (area_continuous A i).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (area_positive_weak A i z),smul_eq_mul,mul_comm]
  rfl

omit [T2Space X] in
theorem branch_integrable (hu : Integrable u (branch A i)) :
    Integrable (weight A i u) (A.metric i).volume := by
  have hi := hu.comp_measurable (A.curve_hol i).continuous.measurable
  rw [mass,integrable_withDensity_iff_integrable_smul'
    (area_continuous A i).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (area_positive_weak A i z),smul_eq_mul,mul_comm]
  rfl

omit [T2Space X] in
theorem weight_integrable (hu : Integrable u (measure A)) :
    Integrable (weight A i u) (A.metric i).volume :=
  branch_integrable A i (integrable_finsetSum_measure.mp hu i (Finset.mem_univ _))

omit [T2Space X] in
theorem sum_integral (hu : Integrable u (measure A)) :
    (∫ x, u x ∂measure A) = ∑ i, ∫ z, weight A i u z ∂(A.metric i).volume := by
  have hi := integrable_finsetSum_measure.mp hu
  rw [measure,integral_finsetSum_measure hi]
  exact Finset.sum_congr rfl fun j hj => branch_integral A j (hi j hj).aestronglyMeasurable

end ArchimedeanHeightPairing.Central
