module

public import ArchimedeanHeightPairing.Smooth.Equation
import Mathlib.Tactic

/-!
# The maximum principle for the normalized averaging operator

At global maxima and minima the constant discrepancy has opposite
signs. When it vanishes the maximum set is open by strict positivity
of the kernel on the diagonal and full support of the measure.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Regular

open MeasureTheory

namespace Sections

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [ConnectedSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {u : K → ℝ} {M : K → K → ℝ}

theorem maximum (hc : Continuous u) (hm : ∀ x, Continuous (M x))
    (hn : ∀ x y, 0 ≤ M x y) (hd : ∀ x, 0 < M x x) (ho : ∀ x, (∫ y, M x y ∂μ) = 1)
    (he : ∀ x, (∫ y, (M x y - 1) * u y ∂μ) = u x) : u = 0 := by
  have hi {f : K → ℝ} (h : Continuous f) : Integrable f μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h (x : K) : (∫ y, M x y * (u x - u y) ∂μ) = -(∫ y, u y ∂μ) := by
    have ha := he x
    simp only [sub_mul, one_mul] at ha
    rw [integral_sub (hi (f := fun y => M x y * u y) ((hm x).mul hc)) (hi hc)] at ha
    simp only [mul_sub]
    rw [integral_sub ((hi (hm x)).mul_const _) (hi (f := fun y => M x y * u y) ((hm x).mul hc)), integral_mul_const,
      ho, one_mul]
    linarith
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have hz : -(∫ y, u y ∂μ) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [← h y]
      exact integral_nonpos fun z => mul_nonpos_of_nonneg_of_nonpos (hn y z)
        (sub_nonpos.mpr (hy (mem_univ z)))
    · rw [← h x]
      exact integral_nonneg fun z => mul_nonneg (hn x z)
        (sub_nonneg.mpr (hx (mem_univ z)))
  have hop : IsOpen (u ⁻¹' {u x}) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro w hw
    change u w = u x at hw
    have heq (z : K) : M w z * (u w - u z) = 0 := by
      by_contra ha
      have hh : Continuous (fun p => M w p * (u w - u p)) := (hm w).mul (continuous_const.sub hc)
      exact ((integral_pos_of_integrable_nonneg_ne_zero hh (hi hh)
        (fun p => mul_nonneg (hn w p) (sub_nonneg.mpr (by rw [hw]; exact hx (mem_univ p))))
        ha).ne' ((h w).trans hz))
    filter_upwards [(hm w).continuousAt.eventually (lt_mem_nhds (hd w))] with z hz'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (heq z)).resolve_left (ne_of_gt hz'))).symm.trans hw
  have H : IsClopen (u ⁻¹' {u x}) := ⟨isClosed_singleton.preimage hc, hop⟩
  have hu : u = fun _ => u x := by
    funext z
    exact (show z ∈ u ⁻¹' {u x} by rw [H.eq_univ ⟨x,rfl⟩]; trivial)
  have hp : 0 < μ.real univ := measureReal_univ_pos
  have heq := neg_eq_zero.mp hz
  rw [hu, integral_const, smul_eq_mul] at heq
  exact hu.trans (funext fun _ => (mul_eq_zero.mp heq).resolve_left hp.ne')

end Sections

end ArchimedeanHeightPairing.Regular
