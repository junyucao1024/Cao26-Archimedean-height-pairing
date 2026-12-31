module

public import ArchimedeanHeightPairing.Interior.Convergence
import Mathlib.Tactic

/-!
# The Hessians of localized solutions converge in Lᵖ

The common compact set need only contain the supports. Outside
that set the Laplacians vanish, so the full-plane estimate can
be used on pairs of terms in the sequence.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

variable {f g : ℕ → ℂ → ℝ} {p q : ℝ} {K L : Set ℂ} {χ : ℂ → ℝ} {z : ℂ}

variable {u v : ℂ → ℝ}

theorem d_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : Fin 2) :
    D i (u - v) = D i u - D i v := by
  funext x
  rw [D,Lelong.dir,((hu.differentiable (by simp) x).hasFDerivAt.sub
    (hv.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

theorem lap_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    lap (u - v) = lap u - lap v := by
  funext x
  simp only [lap,d_sub hu hv,d_sub (smooth hu _) (smooth hv _),Pi.sub_apply]
  ring

theorem compact_mem (hk : IsCompact K) (h : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ K)
    (i j : Fin 2) (p : ENNReal) : MemLp (D j (D i u)) p (volume.restrict K) :=
  ((smooth (smooth h i) j).continuous.memLp_of_hasCompactSupport (compact (compact
    (hk.of_isClosed_subset (isClosed_tsupport _) hs) i) j)).restrict _

theorem lp_converge (hk : IsCompact K) (hp : 2 ≤ p)
    (hc : ∀ n, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ K)
    (h : TendstoUniformlyOn (fun n => lap (f n)) v atTop K) (i j : Fin 2) :
    ∃ u, MemLp u (ENNReal.ofReal p) (volume.restrict K) ∧
      Tendsto (fun n => eLpNorm (D j (D i (f n)) - u) (ENNReal.ofReal p)
        (volume.restrict K)) atTop (𝓝 0) := by
  let P := ENNReal.ofReal p
  have hs (n : ℕ) : tsupport (lap (f n)) ⊆ K := by
    have hh : Cut K (fun _ => f n) := Eventually.of_forall fun _ => hc n
    exact hh.lap.exists.choose_spec.2
  have ht := cauchy hk (fun n => (lap_smooth (hc n).1).continuous) h P
  obtain ⟨C,hC,hb⟩ := estimate hp
  have hl := ENNReal.Tendsto.const_mul ht (Or.inr hC.ne)
  rw [mul_zero] at hl
  apply complete (ENNReal.one_le_ofReal.mpr (by linarith))
    (fun n => compact_mem hk (hc n).1 (hc n).2 i j P)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => bot_le) ?_
  refine Eventually.of_forall fun w => ?_
  obtain ⟨a,ha⟩ := hc w.1
  obtain ⟨b,hb'⟩ := hc w.2
  have h₁ : HasCompactSupport (f w.1) := hk.of_isClosed_subset (isClosed_tsupport _) ha
  have h₂ : HasCompactSupport (f w.2) := hk.of_isClosed_subset (isClosed_tsupport _) hb'
  have he := hb (f w.1 - f w.2) (a.sub b) (h₁.sub h₂) i j
  rw [lap_sub a b,d_sub a b,d_sub (smooth a _) (smooth b _)] at he
  have hh : Function.support (lap (f w.1) - lap (f w.2)) ⊆ K := by
    intro x hx
    by_contra hn
    have H (n) : lap (f n) x = 0 := by_contra fun h => hn (hs n (subset_tsupport _ h))
    exact hx (by simp [H])
  rw [eLpNorm_restrict_eq_of_support_subset
    ((lap_smooth a).continuous.sub (lap_smooth b).continuous).aestronglyMeasurable hh]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans he

theorem identify_sum {v : ℂ → ℝ} {H : Fin 2 → Fin 2 → ℂ → ℝ}
    (hp : 0 < p) (hk : IsCompact K)
    (h : TendstoUniformlyOn (fun n => lap (f n)) v atTop K)
    (hh : ∀ i j, Tendsto (fun n => eLpNorm (D j (D i (f n)) - H i j) (ENNReal.ofReal p)
        (volume.restrict K)) atTop (𝓝 0)) :
    ∀ᵐ z ∂volume.restrict K, H 0 0 z + H 1 1 z = v z := by
  have hn := (ENNReal.ofReal_pos.mpr hp).ne'
  obtain ⟨σ,hσ,h₀⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hn (hh 0 0)).exists_seq_tendsto_ae
  obtain ⟨τ,hτ,h₁⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hn ((hh 1 1).comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h₀,h₁,ae_restrict_mem hk.measurableSet] with z hz hz' hz''
  exact tendsto_nhds_unique ((hz.comp hτ.tendsto_atTop).add hz')
    ((h.tendsto_at hz'').comp (hσ.comp hτ).tendsto_atTop)

end ArchimedeanHeightPairing.Interior
