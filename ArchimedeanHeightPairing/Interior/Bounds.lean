module

public import ArchimedeanHeightPairing.Interior.Plane
import Mathlib.Tactic

/-!
# Local uniform bounds for sequences of smooth functions

The initial terms of a sequence may have smaller chart domains.
All bounds therefore concern a tail.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

variable {f g : ℕ → ℂ → ℝ} {p q : ℝ} {K L : Set ℂ} {χ : ℂ → ℝ} {z : ℂ}


@[expose] def Bound (p : ℝ) (K : Set ℂ) (f : ℕ → ℂ → ℝ) : Prop :=
  ∃ C : ENNReal, C < ⊤ ∧ ∀ᶠ n in atTop, eLpNorm (f n) (ENNReal.ofReal p) (volume.restrict K) ≤ C

@[expose] def Regular (K : Set ℂ) (f : ℕ → ℂ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ z ∈ K, ContDiffAt ℝ ∞ (f n) z

theorem Regular.cont (hf : Regular K f) :
    ∀ᶠ n in atTop, ContinuousOn (f n) K :=
  hf.mono fun _ hn z hz => (hn z hz).continuousAt.continuousWithinAt

theorem smooth_at {u : ℂ → ℝ} (hu : ContDiffAt ℝ ∞ u z) (i : Fin 2) :
    ContDiffAt ℝ ∞ (D i u) z :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem Regular.der (hf : Regular K f) (i : Fin 2) :
    Regular K (fun n => D i (f n)) :=
  hf.mono fun _ hn z hz => smooth_at (hn z hz) _

theorem Regular.laplacian (hf : Regular K f) : Regular K (fun n => lap (f n)) :=
  hf.mono fun _ hn z hz =>
    (smooth_at (smooth_at (hn z hz) _) _).add (smooth_at (smooth_at (hn z hz) _) _)

theorem Regular.subset (hf : Regular K f) (h : L ⊆ K) : Regular L f :=
  hf.mono fun _ hn z hz => hn z (h hz)

namespace Bound

theorem global : Bound p univ f ↔
    ∃ C : ENNReal, C < ⊤ ∧ ∀ᶠ n in atTop, eLpNorm (f n) (ENNReal.ofReal p) ≤ C := by
  simp [Bound]

theorem congr (hf : Bound p K f) (hm : MeasurableSet K)
    (he : ∀ᶠ n in atTop, EqOn (f n) (g n) K) : Bound p K g := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h,he] with n hn he'
  have hfg : f n =ᵐ[volume.restrict K] g n :=
    (ae_restrict_mem hm).mono fun _ hx => he' hx
  rwa [← eLpNorm_congr_ae hfg]

theorem subset (hf : Bound p K f) (h : L ⊆ K) : Bound p L f := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,hf.mono fun _ hn =>
    (eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl)).trans hn⟩

theorem add (hf : Bound p K f) (hg : Bound p K g) (hp : 1 ≤ p) :
    Bound p K (fun n x => f n x + g n x) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨C',hC',h'⟩ := hg
  exact ⟨C+C',ENNReal.add_lt_top.mpr ⟨hC,hC'⟩,(h.and h').mono fun _ hn =>
    (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans (add_le_add hn.1 hn.2)⟩

theorem multiply (hf : Bound p K f) (hk : IsCompact K) (hr : Regular K f)
    (hχ : Continuous χ) : Bound p K (fun n x => χ x * f n x) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hχ.continuousOn
  refine ⟨ENNReal.ofReal M * C,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC,?_⟩
  filter_upwards [h,hr.cont] with n hn hn'
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((hχ.continuousOn.mul hn').aestronglyMeasurable hk.measurableSet) ?_ _).trans
    (mul_le_mul_right hn _)
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)

theorem extend (hf : Bound p K f) (he : ∀ᶠ n in atTop, Continuous (f n) ∧
    tsupport (f n) ⊆ K) : Bound p univ f := by
  obtain ⟨C,hC,h⟩ := hf
  refine global.mpr ⟨C,hC,?_⟩
  filter_upwards [he,h] with n hn hn'
  rwa [eLpNorm_restrict_eq_of_support_subset hn.1.aestronglyMeasurable
    ((subset_tsupport _).trans hn.2)] at hn'

theorem lower (hf : Bound p K f) (hk : IsCompact K) (hr : Regular K f)
    (hq : 0 < q) (hl : q ≤ p) : Bound q K f := by
  obtain ⟨C,hC,h⟩ := hf
  let μ : Measure ℂ := volume.restrict K
  have hm : μ univ < ⊤ := by
    rw [show μ = volume.restrict K from rfl,Measure.restrict_apply_univ]
    exact hk.measure_lt_top
  have hn : 0 ≤ 1 / (ENNReal.ofReal q).toReal - 1 / (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal hq.le,ENNReal.toReal_ofReal (hq.le.trans hl)]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hq hl)
  refine ⟨_,ENNReal.mul_lt_top hC (ENNReal.rpow_lt_top_of_nonneg hn hm.ne),?_⟩
  filter_upwards [h,hr.cont] with n hn' hh
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hl)
    (hh.aestronglyMeasurable hk.measurableSet)).trans (mul_le_mul_left hn' _)

theorem of_sup (hk : IsCompact K) (hr : Regular K f) {C : ℝ}
    (h : ∀ᶠ n in atTop, ∀ z ∈ K, ‖f n z‖ ≤ C) : Bound p K f := by
  have hm : volume.restrict K univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top
  refine ⟨_,ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg
    (show 0 ≤ (ENNReal.ofReal p).toReal⁻¹ by positivity) hm.ne) (ENNReal.ofReal_lt_top (r := C)),?_⟩
  filter_upwards [h,hr.cont] with n hn hh
  exact eLpNorm_le_of_ae_bound (hh.aestronglyMeasurable hk.measurableSet)
    ((ae_restrict_mem hk.measurableSet).mono fun _ hz => hn _ hz)

end Bound

end ArchimedeanHeightPairing.Interior
