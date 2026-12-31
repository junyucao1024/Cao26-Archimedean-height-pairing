module

public import ArchimedeanHeightPairing.Central.Weak
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

/-!
# Uniqueness of central volume

The weak characterization by smooth ambient tests determines the
measure on all Borel sets. To recover a closed set integrate powers
of a smooth function peaking exactly on that set.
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

variable [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {ν μ : Measure X}

theorem Volume.unique (h : Volume D ν) (h' : Volume D μ) : ν = μ := by
  let := h.finite
  let := h'.finite
  let : FiniteDimensional ℂ E := D.coordinates.symm.finiteDimensional
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  apply Measure.ext_of_generateFrom_of_iUnion {s | IsClosed s} (fun _ => univ)
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    (iUnion_const _) (fun _ => isClosed_univ) (fun _ => measure_ne_top _ _)
  intro S hs
  change IsClosed S at hs
  obtain ⟨f,hf,hb,_,he⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed
    𝓘(ℝ,E) (n := ⊤) isClosed_empty hs (by simp)
  have hm (x : X) : f x ∈ Icc 0 1 := hb (mem_range_self x)
  have hl (ρ : Measure X) [IsFiniteMeasure ρ] :
      Tendsto (fun n : ℕ => ∫ x, f x ^ n ∂ρ) atTop (𝓝 (ρ.real S)) := by
    rw [← integral_indicator_one hs.measurableSet]
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (hf.continuous.pow n).aestronglyMeasurable) (integrable_const 1)
    · exact fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,Pi.pow_apply,abs_of_nonneg (pow_nonneg (hm x).1 n)]
        exact pow_le_one₀ (hm x).1 (hm x).2
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S
    · simp [(he x).mp hx,hx]
    rw [indicator_of_notMem hx]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (hm x).1
      (lt_of_le_of_ne (hm x).2 (mt (he x).mpr hx))
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν S) (measure_ne_top μ S)).mp
  refine tendsto_nhds_unique ((hl ν).congr' ?_) (hl μ)
  exact Eventually.of_forall fun n =>
    tendsto_nhds_unique (h.smooth _ (hf.pow n)) (h'.smooth _ (hf.pow n))

end ArchimedeanHeightPairing.Central
