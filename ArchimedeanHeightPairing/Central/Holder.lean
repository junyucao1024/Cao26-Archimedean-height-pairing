module

public import ArchimedeanHeightPairing.Central.Away
public import ArchimedeanHeightPairing.Central.OpenVolume
import Mathlib.Tactic

/-!
# Hölder's inequality in shrinking neighbourhoods

The exponent of the area in the bound is 1 − 1/p, including at
p = ∞. In variable volume this gives exactly the required order of
quantifiers in the smallness condition.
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

variable {S : Set X} {r ε M L q : ℝ}

variable {p K : ENNReal}

theorem holder_exponent (hp : 1 < p) : 0 < 1 - p.toReal⁻¹ := by
  by_cases h : p = ⊤
  · simp [h]
  have hh := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top h).mpr hp
  rw [ENNReal.toReal_one] at hh
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hh)

theorem area_bound {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} (T : Set Y) (hp : 1 < p) (hk : K ≠ ⊤)
    (hf : AEStronglyMeasurable f μ) (hb : eLpNorm f p μ ≤ K) :
    (∫ y in T, |f y| ∂μ) ≤ K.toReal * μ.real T ^ (1 - p.toReal⁻¹) := by
  have ht := hf.restrict (s := T)
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.le ht
  rw [Measure.restrict_apply_univ,ENNReal.toReal_one,div_one,one_div] at hh
  have he := hh.trans (mul_le_mul_left ((eLpNorm_restrict_le f p μ T).trans hb) _)
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top hk
    (ENNReal.rpow_ne_top_of_nonneg (holder_exponent hp).le (measure_ne_top μ T)))
    (lintegral_eNorm_le_eLpNorm_one.trans he)
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,← integral_norm_eq_lintegral_eNorm ht] at hl
  simpa only [Real.norm_eq_abs,Measure.real] using hl

variable [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X}

theorem Volume.no_concentration (H : Volume D ν) (hd : Reduced D)
    (hb : Tendsto b atTop (𝓝[≠] 0)) (hp : 1 < p) (hk : K ≠ ⊤)
    (hl : ∀ᶠ n in atTop, eLpNorm (U ∘ Subtype.val) p (Fibre.μ D (b n)) ≤ K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ᶠ n in atTop, contribution D U (b n) (neighborhood D r) ≤ ε := by
  intro ε he
  obtain ⟨B,hB,h⟩ := H.tube hd
  have ha := holder_exponent hp
  have ht : Tendsto (fun r : ℝ => K.toReal * (B * r^2) ^ (1 - p.toReal⁻¹))
      (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [id_eq,zero_pow two_ne_zero,mul_zero,Real.zero_rpow ha.ne'] using
      (((hz.pow 2).const_mul B).rpow_const (Or.inr ha.le)).const_mul K.toReal
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds he)] with r hr hr' he'
  filter_upwards [hl,eventually_regular hb] with n hn hs
  let := moving_finite (D := D) hs.1 hs.2
  have hm : MemLp (U ∘ Subtype.val) p (Fibre.μ D (b n)) :=
    (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp)).mpr (hn.trans_lt hk.lt_top)
  exact (area_bound _ hp hk hm.aestronglyMeasurable hn).trans
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg
      ((h r hr hr'.le).2 _ hs.1 hs.2) ha.le) ENNReal.toReal_nonneg).trans he'.le)

theorem Volume.small_contribution (H : Volume D ν) (hd : Reduced D)
    (hb : Tendsto b atTop (𝓝[≠] 0)) (hp : 1 < p) (hk : K ≠ ⊤)
    (hl : ∀ᶠ n in atTop, eLpNorm (U ∘ Subtype.val) p (Fibre.μ D (b n)) ≤ K) :
    SmallContribution D b U := by
  intro ε he
  obtain ⟨r,hh,hr⟩ := ((H.no_concentration hd hb hp hk hl ε he).and self_mem_nhdsWithin).exists
  exact ⟨_,neighborhood_open D r,neighborhood_contains D hr,hh⟩

end ArchimedeanHeightPairing.Central
