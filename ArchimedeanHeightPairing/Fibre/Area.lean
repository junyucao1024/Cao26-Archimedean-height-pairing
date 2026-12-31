module

public import ArchimedeanHeightPairing.Fibre.Height
public import ArchimedeanHeightPairing.FibreAnalysis.Geometry.Area
import Mathlib.Tactic

/-!
# Signed integrals on measurable pieces of fibre charts

A parameter may be injective only on the integration set. This permits
cutting a monomial chart along sectors, including their boundary rays.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [T2Space X] [MeasurableSpace X] [BorelSpace X]

open scoped ENNReal

section Change

variable {A Y : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} {ν : Measure A} {K : Set A} {q : A → Y} {J : A → ℝ}

/-- Ordinary change of variables from its positive-measure version. -/
theorem signed_change_of_integrable (hk : MeasurableSet K) (hq : ContinuousOn q K)
    (hj : ContinuousOn J K) (hp : ∀ z ∈ K, 0 ≤ J z)
    (h : ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y, f y ∂μ) = ∫⁻ z in K, ENNReal.ofReal (J z) * f (q z) ∂ν)
    {f : Y → ℝ} (hi : Integrable f μ) :
    IntegrableOn (fun z => J z * f (q z)) K ν ∧
      (∫ y, f y ∂μ) = ∫ z in K, J z * f (q z) ∂ν := by
  let W := fun z => ENNReal.ofReal (J z)
  have hJ : AEMeasurable W (ν.restrict K) := (hj.aemeasurable hk).ennreal_ofReal
  have hq' := hq.aemeasurable (μ := ν) hk
  have hq'' := hq'.mono_ac (withDensity_absolutelyContinuous _ W)
  have he : μ = ((ν.restrict K).withDensity W).map q := by
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [lintegral_map' hg.aemeasurable hq'',
      lintegral_withDensity_eq_lintegral_mul₀ (g := fun z => g (q z)) hJ (hg.comp_aemeasurable hq')]
    exact h g hg
  have hW : ∀ᵐ z ∂ν.restrict K, W z < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he' : (fun z => (W z).toReal • f (q z)) =ᵐ[ν.restrict K] fun z => J z * f (q z) := by
    filter_upwards [ae_restrict_mem hk] with z hz
    rw [show (W z).toReal = J z from ENNReal.toReal_ofReal (hp _ hz),smul_eq_mul]
  rw [he] at hi ⊢
  have hh := hi.comp_aemeasurable hq''
  rw [integrable_withDensity_iff_integrable_smul₀' hJ hW] at hh
  rw [integral_map hq'' hi.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul₀ hJ hW]
  exact ⟨hh.congr he',integral_congr_ae he'⟩

/-- Ordinary change of variables from its positive-measure version. -/
theorem signed_change (hk : MeasurableSet K) (hq : ContinuousOn q K)
    (hj : ContinuousOn J K) (hp : ∀ z ∈ K, 0 ≤ J z)
    (h : ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y, f y ∂μ) = ∫⁻ z in K, ENNReal.ofReal (J z) * f (q z) ∂ν)
    {f : Y → ℝ} (_hf : Continuous f) (hi : Integrable f μ) :
    IntegrableOn (fun z => J z * f (q z)) K ν ∧
      (∫ y, f y ∂μ) = ∫ z in K, J z * f (q z) ∂ν := by
  exact signed_change_of_integrable hk hq hj hp h hi

end Change

variable {D : Degeneration E X 1} {s : ℂ} {q : Line → level D.π s} {V : Frame X}
    {K : Set Line}

@[expose] def weight (V : Frame X) (q : Line → level D.π s) (z : Line) :=
  levi (V.pot ∘ Subtype.val ∘ q) z axis / 2

theorem patch_area (G : MetricFibre D s) (hk : MeasurableSet K)
    (hq : ∀ z ∈ K, Param E q z) (hi : InjOn q K) (hv : V ∈ D.frames)
    (hx : ∀ z ∈ K, (q z).val ∈ V.domain) :
    MeasurableSet (q '' K) ∧ ∀ f : level D.π s → ℝ≥0∞, Measurable f →
      (∫⁻ x in q '' K, f x ∂G.volume) =
        ∫⁻ z in K, ENNReal.ofReal (weight (D := D) V q z) * f (q z) := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let U := {z | Param E q z ∧ (q z).val ∈ V.domain}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h =>
    (param_near h.1).and (h.1.1.continuousAt.eventually (V.isOpen.eventually_mem h.2))
  have hs : K ⊆ U := fun z hz => ⟨hq z hz, hx z hz⟩
  obtain ⟨hm, h⟩ := G.realizes.area_eq ho (fun _ hu => hu.1) hv (fun _ hu => hu.2) hk hs hi
  refine ⟨hm, fun f hf => (h _ hf).trans (setLIntegral_congr_fun hk ?_)⟩
  intro z hz
  have hd := (D.kahler.smooth_pull (hq z hz).1 hv (hx z hz)).of_le (m := 2) (by simp)
  have he : jacobian (V.pot ∘ Subtype.val ∘ q) z = weight (D := D) V q z := by
    rw [jacobian, weight, axis_levi (leviMatrix_ddbar hd)]
    ring
  exact congrArg (fun y => ENNReal.ofReal y * f (q z)) he

theorem patch_integral (G : MetricFibre D s) (hk : MeasurableSet K)
    (hq : ∀ z ∈ K, Param E q z) (hi : InjOn q K) (hv : V ∈ D.frames)
    (hx : ∀ z ∈ K, (q z).val ∈ V.domain) {f : level D.π s → ℝ} (hf : Continuous f) :
    IntegrableOn (fun z => weight (D := D) V q z * f (q z)) K ∧
      (∫ x in q '' K, f x ∂G.volume) =
        ∫ z in K, weight (D := D) V q z * f (q z) := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hj : ContinuousOn (weight (D := D) V q) K := by
    intro z hz
    have hd := D.kahler.smooth_pull (hq z hz).1 hv (hx z hz)
    exact ((levi_smooth hd axis).div_const 2).continuousAt.continuousWithinAt
  exact signed_change hk (fun z hz => (hq z hz).continuousAt.continuousWithinAt) hj
    (fun z hz => (half_pos (param_positive D (hq z hz) hv (hx z hz))).le)
    (patch_area G hk hq hi hv hx).2 hf (hf.integrable_of_hasCompactSupport
      (μ := G.g.volume) (HasCompactSupport.of_compactSpace _)).integrableOn

end ArchimedeanHeightPairing
