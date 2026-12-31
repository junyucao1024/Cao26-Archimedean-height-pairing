module

public import ArchimedeanHeightPairing.Fibre.Reparam
import Mathlib.Tactic

/-!
# Change of variables for integrable logarithmic singularities

Integrability is proved on the source of the parameter. No bound
or continuity at the punctures is assumed.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]


open scoped ENNReal

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {K : Set ℂ}
    {D : Degeneration E X 1} {V : Frame X} {s : ℂ} {q : ℂ → level D.π s}

theorem fibre_null (G : MetricFibre D s) : NullSingletonClass G.volume := by
  constructor
  intro x
  obtain ⟨p, w, hp, rfl, _⟩ := through G x
  obtain ⟨V, hv, hx⟩ := D.kahler.cover (p w).val
  have hh := (patch_area (q := p) G (measurableSet_singleton w)
    (by rintro _ rfl; exact hp) (injOn_singleton _ _) hv
    (by rintro _ rfl; exact hx)).2 (fun _ => 1) measurable_const
  simpa using hh

theorem disc_area (G : MetricFibre D s) (hk : MeasurableSet K)
    (hq : ∀ z ∈ K, Disc E q z) (hi : InjOn q K) (hv : V ∈ D.frames)
    (hx : ∀ z ∈ K, (q z).val ∈ V.domain) :
    MeasurableSet (q '' K) ∧ ∀ f : level D.π s → ℝ≥0∞, Measurable f →
      (∫⁻ x in q '' K, f x ∂G.volume) = ∫⁻ z in K, ENNReal.ofReal (areaFactor V q z) * f (q z) := by
  have hk' := toLine_embedding.measurableSet_image' hk
  have hq' : ∀ w ∈ toLine '' K, Param E (liftLine q) w := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hq z hz).param
  have hi' : InjOn (liftLine q) (toLine '' K) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [liftLine_apply, liftLine_apply] at h
    exact congrArg _ (hi hz hw h)
  have hx' : ∀ w ∈ toLine '' K, (liftLine q w).val ∈ V.domain := by
    rintro _ ⟨z, hz, rfl⟩
    rw [liftLine_apply]
    exact hx z hz
  have him : liftLine q '' (toLine '' K) = q '' K := by
    rw [image_image]
    simp only [liftLine_apply]
  obtain ⟨hm, h⟩ := patch_area G hk' hq' hi' hv hx'
  rw [him] at hm h
  refine ⟨hm, fun f hf => ?_⟩
  rw [h f hf, ← toLine_volume.setLIntegral_comp_emb toLine_embedding]
  refine setLIntegral_congr_fun hk fun z hz => ?_
  simp only [(hq z hz).factor hv (hx z hz), liftLine_apply]

theorem disc_measurable (G : MetricFibre D s) (hk : MeasurableSet K)
    (hq : ∀ z ∈ K, Disc E q z) (hi : InjOn q K) (hv : V ∈ D.frames)
    (hx : ∀ z ∈ K, (q z).val ∈ V.domain) {f : level D.π s → ℝ} (hf : Measurable f)
    {F : ℂ → ℝ} (hF : IntegrableOn F K)
    (he : ∀ z ∈ K, areaFactor V q z * f (q z) = F z) :
    MeasurableSet (q '' K) ∧ IntegrableOn f (q '' K) G.volume ∧
      (∫ x in q '' K, f x ∂G.volume) = ∫ z in K, F z := by
  obtain ⟨hm, h⟩ := disc_area G hk hq hi hv hx
  have hpos (z) (hz : z ∈ K) := (area_positive (hq z hz) hv (hx z hz)).le
  have e (u : level D.π s → ℝ) (hu : Measurable u) (v : ℂ → ℝ)
      (hev : ∀ z ∈ K, areaFactor V q z * u (q z) = v z) :
      (∫⁻ x in q '' K, ENNReal.ofReal (u x) ∂G.volume) = ∫⁻ z in K, ENNReal.ofReal (v z) := by
    rw [h _ hu.ennreal_ofReal]
    exact setLIntegral_congr_fun hk fun z hz =>
      (ENNReal.ofReal_mul (hpos z hz)).symm.trans (congrArg ENNReal.ofReal (hev z hz))
  have hint : IntegrableOn f (q '' K) G.volume := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm, e _ hf.norm (fun z => ‖F z‖) (by
      intro z hz
      rw [← he z hz, norm_mul, Real.norm_of_nonneg (hpos z hz)])]
    exact (hasFiniteIntegral_iff_norm F).mp hF.hasFiniteIntegral
  refine ⟨hm, hint, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hF, e _ hf F he,
    e (fun x => -f x) hf.neg (fun z => -F z) (fun z hz => by rw [mul_neg, he z hz])]

end ArchimedeanHeightPairing
