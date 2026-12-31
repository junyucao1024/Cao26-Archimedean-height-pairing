module

public import ArchimedeanHeightPairing.Surface.Chart
public import ArchimedeanHeightPairing.FibreAnalysis.Normalization.Norm
import ArchimedeanHeightPairing.LocalGeometry.Reduction.Analytic
import Mathlib.Tactic

/-!
# Equation of a parametrized plane branch

In coordinates the map is w ↦ (w^m, g w). The product of the m
linear equations in the second coordinate is invariant under the
choice of the root. The bounded extension theorem supplies a
holomorphic equation also on the axis.
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Curve

namespace Orbit

open Rotation

variable {m : ℕ} [Fintype (rootsOfUnity m ℂ)] {g : ℂ → ℂ}

@[expose] def product (m : ℕ) [Fintype (rootsOfUnity m ℂ)] (g : ℂ → ℂ) (p : Plane) :=
  ∏ ζ : rootsOfUnity m ℂ, (p.2 - g (scalar ζ * p.1))

theorem invariant (g : ℂ → ℂ) (ζ : rootsOfUnity m ℂ) (p : Plane) :
    product m g (scalar ζ * p.1, p.2) = product m g p := by
  refine Fintype.prod_equiv (Equiv.mulRight ζ) _ _ fun η => ?_
  simp only [Equiv.coe_mulRight, scalar_mul, mul_assoc]

theorem analytic (m : ℕ) [Fintype (rootsOfUnity m ℂ)] (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (product m g) 0 := by
  refine Finset.analyticAt_fun_prod _ fun ζ _ => analyticAt_snd.sub ?_
  exact hg.comp_of_eq (analyticAt_const.mul analyticAt_fst) (by simp)

omit [Fintype (rootsOfUnity m ℂ)] in
theorem factor (hm : 0 < m) {a b : ℂ} (he : a ^ m = b ^ m) :
    ∃ ζ : rootsOfUnity m ℂ, b = scalar ζ * a := by
  by_cases ha : a = 0
  · have hb := (pow_eq_zero_iff hm.ne').mp (he.symm.trans (by rw [ha, zero_pow hm.ne']))
    exact ⟨1, by rw [ha, hb, mul_zero]⟩
  exact exists_scalar ha (fun hb => pow_ne_zero _ ha (by rw [he, hb, zero_pow hm.ne'])) he

@[expose] def equation (hm : 0 < m) (g : ℂ → ℂ) (p : Plane) :=
  product m g (root hm p.1, p.2)

theorem equation_pow (hm : 0 < m) (g : ℂ → ℂ) {w : ℂ} {p : Plane} (he : w ^ m = p.1) :
    equation hm g p = product m g (w, p.2) := by
  obtain ⟨ζ, hζ⟩ := factor hm (he.trans (root_pow hm _).symm)
  rw [equation, hζ]
  exact invariant g ζ (w, p.2)

theorem analytic_off (hm : 0 < m) {p : Plane} (hp : p.1 ≠ 0)
    (ha : AnalyticAt ℂ (product m g) (root hm p.1, p.2)) :
    AnalyticAt ℂ (equation hm g) p := by
  obtain ⟨u, hu, _, he⟩ := analytic_root (analyticAt_fst (𝕜 := ℂ) (p := p)) hp hm
  obtain ⟨ζ, hζ⟩ := factor hm (he.self_of_nhds.trans (root_pow hm _).symm)
  let v := fun q : Plane => (scalar ζ * u q, q.2)
  have hv : AnalyticAt ℂ v p := (analyticAt_const.mul hu).prod analyticAt_snd
  apply (ha.comp_of_eq hv (by simp [v, hζ])).congr
  filter_upwards [he] with q hq
  exact (invariant g ζ (u q, q.2)).trans (equation_pow hm g hq).symm

theorem continuous_on_axis (hm : 0 < m) {p : Plane} (hp : p.1 = 0)
    (ha : AnalyticAt ℂ (product m g) (root hm p.1, p.2)) :
    ContinuousAt (equation hm g) p := by
  have hz : root hm p.1 = 0 := (pow_eq_zero_iff hm.ne').mp ((root_pow hm _).trans hp)
  have ht : Tendsto (fun q : Plane => root hm q.1) (𝓝 p) (𝓝 (root hm p.1)) := by
    rw [hz]
    exact tendsto_root hm (hp ▸ continuousAt_fst.tendsto)
  exact ha.continuousAt.tendsto.comp (ht.prodMk_nhds continuousAt_snd.tendsto)

theorem analytic_equation (hm : 0 < m) (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (equation hm g) 0 := by
  have ha := analytic m hg
  have ht : Tendsto (fun q : Plane => (root hm q.1, q.2)) (𝓝 0) (𝓝 0) :=
    (tendsto_root hm continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  have hh := ht.eventually ha.eventually_analyticAt
  have hb := ht.eventually (ha.continuousAt.norm.eventually
    (gt_mem_nhds (lt_add_one ‖product m g 0‖)))
  have he : ∀ᶠ y in 𝓝 (0 : Plane), y.1 ≠ 0 → AnalyticAt ℂ (equation hm g) y ∧
      ‖equation hm g y‖ ≤ ‖product m g 0‖ + 1 :=
    (hh.and hb).mono fun _ h hn => ⟨analytic_off hm hn h.1, le_of_lt h.2⟩
  obtain ⟨f, hf, hfe⟩ := ArchimedeanHeightPairing.FibreAnalysis.Analytic.bounded_extension analyticAt_fst he
  apply hf.congr
  filter_upwards [hf.eventually_analyticAt, eventually_eventually_nhds.mpr hfe, hh] with p h h' h''
  by_cases hn : p.1 = 0
  · have hv : Tendsto (fun w : ℂ => (w, p.2)) (𝓝[≠] 0) (𝓝 p) := by
      have hq := (continuous_id.prodMk (continuous_const (y := p.2))).tendsto (0 : ℂ)
      rw [show (id (0 : ℂ), p.2) = p from Prod.ext hn.symm rfl] at hq
      exact hq.mono_left nhdsWithin_le_nhds
    apply tendsto_nhds_unique_of_eventuallyEq (h.continuousAt.tendsto.comp hv)
      ((continuous_on_axis hm hn h'').tendsto.comp hv)
    filter_upwards [hv.eventually h', self_mem_nhdsWithin] with w hw hw'
    exact (hw hw').symm
  exact (h'.self_of_nhds hn).symm

theorem zero_of_param (hm : 0 < m) (g : ℂ → ℂ) (w : ℂ) :
    equation hm g (w ^ m, g w) = 0 := by
  rw [equation_pow hm g (w := w) rfl]
  unfold product
  apply Finset.prod_eq_zero (Finset.mem_univ (1 : rootsOfUnity m ℂ))
  change g w - g (1 * w) = 0
  simp

theorem param_of_zero (hm : 0 < m) (g : ℂ → ℂ) {U : Set ℂ} (hu : U ∈ 𝓝 0) :
    ∀ᶠ p in 𝓝 (0 : Plane), equation hm g p = 0 → ∃ w ∈ U, (w ^ m, g w) = p := by
  have ht : ∀ᶠ p in 𝓝 (0 : Plane), ∀ ζ : rootsOfUnity m ℂ, scalar ζ * root hm p.1 ∈ U := by
    refine eventually_all.mpr fun ζ => ?_
    have h : Tendsto (fun p : Plane => scalar ζ * root hm p.1) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := scalar ζ)).mul
        (tendsto_root hm (continuous_fst (X := ℂ) (Y := ℂ) |>.tendsto 0))
    exact h.eventually hu
  filter_upwards [ht] with p hp he
  unfold equation product at he
  obtain ⟨ζ, _, hz⟩ := Finset.prod_eq_zero_iff.mp he
  refine ⟨_, hp ζ, Prod.ext ?_ (sub_eq_zero.mp hz).symm⟩
  simp only [mul_pow, scalar_pow, one_mul, root_pow]

end Orbit
end ArchimedeanHeightPairing.Curve
