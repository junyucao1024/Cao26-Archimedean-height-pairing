module

public import ArchimedeanHeightPairing.Interior.Cauchy
import Mathlib.Tactic

/-!
# The Poisson equation for a C¹ limit

Classical first derivatives are available from the uniform limit.
Each second derivative is identified by integration against compactly
supported tests. Taking the trace gives the equation almost everywhere.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

variable {f g : ℕ → ℂ → ℝ} {p q : ℝ} {K L : Set ℂ} {χ : ℂ → ℝ} {z : ℂ}

variable {u v : ℂ → ℝ}

@[expose] def Solves (K : Set ℂ) (u v : ℂ → ℝ) (p : ℝ) : Prop :=
  ∃ H : Fin 2 → Fin 2 → ℂ → ℝ,
    (∀ i j, MemLp (H i j) (ENNReal.ofReal p) (volume.restrict K) ∧
      ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
        (∫ z, H i j z * ψ z) = -∫ z, D i u z * D j ψ z) ∧
    ∀ᵐ z ∂volume.restrict K, H 0 0 z + H 1 1 z = v z

theorem uniform_test (hk : IsCompact K) {w : ℂ → ℝ} (hw : Continuous w)
    (hf : ∀ n, Continuous (f n)) (hu : ContinuousOn u K)
    (he : TendstoUniformlyOn f u atTop K) :
    Tendsto (fun n => ∫ x in K, f n x * w x) atTop (𝓝 (∫ x in K, u x * w x)) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall fun n => ((hf n).mul hw).aestronglyMeasurable
  · obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hu
    obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hw.continuousOn
    refine ⟨(C+1)*M,?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp he _ zero_lt_one] with n hn
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    rw [norm_mul]
    have h' : ‖f n x‖ ≤ C + 1 := by
      have ht := hn x hx
      rw [dist_comm,dist_eq_norm] at ht
      linarith [norm_sub_norm_le (f n x) (u x),hC x hx]
    exact mul_le_mul h' (hM x hx) (norm_nonneg _) ((norm_nonneg _).trans h')
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  exact (he.tendsto_at hx).mul_const _

theorem restrict_test (φ : ℂ → ℝ) {ψ : ℂ → ℝ} (h : tsupport ψ ⊆ K) :
    (∫ z in K, φ z * ψ z) = ∫ z, φ z * ψ z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have he : ψ z = 0 := by_contra fun hn => hz (h (subset_tsupport _ hn))
  rw [he,mul_zero]

theorem weak (hk : IsCompact K) (hp : 2 ≤ p)
    (hc : ∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ K)
    (h : TendstoUniformlyOn (fun n => lap (f n)) v atTop K)
    (hd : ∀ i, TendstoUniformlyOn (fun n => D i (f n)) (D i u) atTop K) :
    Solves K u v p := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  choose H hm ht using lp_converge hk hp hc h
  refine ⟨H,fun i j => ⟨hm i j,?_⟩,identify_sum (by linarith) hk h ht⟩
  intro ψ hψ hψc hψs
  have h₁ := test (by linarith : 1 ≤ p) hψ.continuous hψc
    (fun n => compact_mem hk (hc n).1 (hc n).2 i j _) (hm i j) (ht i j)
  have hv (n) := (smooth (hc n).1 i).continuous
  have h₂ := uniform_test hk (smooth hψ j).continuous hv
    ((hd i).continuousOn (Eventually.of_forall fun n => (hv n).continuousOn).frequently) (hd i)
  rw [← restrict_test (H i j) hψs,← restrict_test (D i u) ((support _ j).trans hψs)]
  refine tendsto_nhds_unique h₁ (h₂.neg.congr' (Eventually.of_forall fun n => ?_))
  dsimp only
  rw [restrict_test _ hψs,restrict_test _ ((support _ j).trans hψs)]
  have he := Lelong.parts hψ (smooth (hc n).1 i) hψc (axis j)
  symm
  simpa only [D,mul_comm] using he

theorem Solves.restrict {u' v' : ℂ → ℝ} (h : Solves K u v p) (hL : L ⊆ K)
    (hm : MeasurableSet L) (hu : ∀ x ∈ L, u =ᶠ[𝓝 x] u') (hv : EqOn v v' L) :
    Solves L u' v' p := by
  obtain ⟨H,hH,h⟩ := h
  refine ⟨H,fun i j => ⟨(hH i j).1.mono_measure (Measure.restrict_mono hL le_rfl),?_⟩,?_⟩
  · intro ψ hψ hψc hψs
    rw [(hH i j).2 _ hψ hψc (hψs.trans hL)]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    by_cases hx : x ∈ L
    · rw [d_eq (hu x hx)]
    have he : D j ψ x = 0 := by_contra fun hn =>
      hx (hψs (support ψ j (subset_tsupport _ hn)))
    rw [he,mul_zero,mul_zero]
  filter_upwards [h.filter_mono (ae_mono (Measure.restrict_mono hL le_rfl)),
    ae_restrict_mem hm] with x hx hx'
  exact hx.trans (hv hx')

theorem Solves.lower (h : Solves K u v p) (hk : IsCompact K) (hq : q ≤ p) :
    Solves K u v q := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  obtain ⟨H,hH,h⟩ := h
  exact ⟨H,fun i j => ⟨(hH i j).1.mono_exponent (ENNReal.ofReal_le_ofReal hq),(hH i j).2⟩,h⟩

end ArchimedeanHeightPairing.Interior
