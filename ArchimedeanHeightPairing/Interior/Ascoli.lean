module

public import ArchimedeanHeightPairing.Interior.Morrey
public import CalabiYau.Mathlib.Topology.ContinuousMap.Compactness.PointwiseCompact
public import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Tactic

/-!
# Extracting one subsequence for a function and its gradient

The pointwise bound comes from comparison with a point outside the
common compact support. A tail is enough for each extraction.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

variable {f g : ℕ → ℂ → ℝ} {p q : ℝ} {K L : Set ℂ} {χ : ℂ → ℝ} {z : ℂ}

variable {a : ℝ} {σ : ℕ → ℕ}

theorem Cut.comp (h : Cut K f) (hσ : StrictMono σ) : Cut K (f ∘ σ) :=
  hσ.tendsto_atTop.eventually h

theorem Modulus.comp (h : Modulus a f) (hσ : StrictMono σ) : Modulus a (f ∘ σ) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,hσ.tendsto_atTop.eventually h⟩

theorem uniform_comp {Y : Type*} [PseudoMetricSpace Y] {f : ℕ → ℂ → Y} {u : ℂ → Y}
    (h : TendstoUniformly f u atTop) (hσ : StrictMono σ) :
    TendstoUniformly (f ∘ σ) u atTop :=
  Metric.tendstoUniformly_iff.mpr fun ε hε =>
    hσ.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.mp h ε hε)

theorem extract (hk : IsCompact K) (ha : 0 < a) (hc : Cut K f) (hm : Modulus a f) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u, TendstoUniformly (f ∘ σ) u atTop := by
  obtain ⟨C,hC,h⟩ := hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hc.and h)
  have ht (n : ℕ) := hN (n+N) (Nat.le_add_left _ _)
  have hz (n : ℕ) {z} (he : z ∉ K) : f (n+N) z = 0 :=
    by_contra fun h => he ((ht n).1.2 (subset_tsupport _ h))
  let := isCompact_iff_compactSpace.mp hk
  let F : ℕ → C(K,ℝ) := fun n => ⟨fun z => f (n+N) z, (ht n).1.1.continuous.comp continuous_subtypeVal⟩
  have he : Equicontinuous (fun n => (F n : K → ℝ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hd : ContinuousAt (fun y : K => C * dist (x:ℂ) (y:ℂ) ^ a) x :=
      continuousAt_const.mul ((continuous_const.dist continuous_subtypeVal).continuousAt.rpow_const
        (Or.inr ha.le))
    filter_upwards [hd.eventually (gt_mem_nhds (a := ε) (by
      simp [Real.zero_rpow ha.ne',hε]))] with y hy n
    rw [dist_eq_norm]
    exact ((ht n).2 _ _).trans_lt hy
  have hx : ∃ z, z ∉ K := by
    by_contra! hn
    exact hk.ne_univ (eq_univ_of_forall hn)
  obtain ⟨z,hz'⟩ := hx
  have hb (x : K) : ∃ S, IsCompact S ∧ ∀ n, F n x ∈ S := by
    refine ⟨_,isCompact_closedBall 0 (C * dist (x:ℂ) z ^ a),fun n => ?_⟩
    have H := (ht n).2 x z
    rw [hz n hz',sub_zero] at H
    exact mem_closedBall_zero_iff.mpr H
  have hh := CalabiYau.arzela_ascoli_isCompact_closure_of_pointwise_compact F he hb
  obtain ⟨u,_,τ,hτ,hl⟩ := hh.tendsto_subseq (x := F)
    (fun _ => subset_closure (mem_range_self _))
  refine ⟨_,hτ.add_const N,fun x => if hx : x ∈ K then u ⟨x,hx⟩ else 0,?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp hl
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with n hn x
  by_cases hx : x ∈ K
  · rw [dite_eq_left hx]
    exact hn ⟨x,hx⟩
  rw [dite_eq_right hx,Function.comp_apply,hz _ hx,dist_self]
  exact hε

theorem triple (hk : IsCompact K) (ha : 0 < a)
    (hc : Cut K f) (hm : Modulus a f) (hd : ∀ i, Modulus a (fun n => D i (f n))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u v w : ℂ → ℝ,
      TendstoUniformly (f ∘ σ) u atTop ∧
      TendstoUniformly (fun n => D 0 (f (σ n))) v atTop ∧
      TendstoUniformly (fun n => D 1 (f (σ n))) w atTop := by
  obtain ⟨σ,hσ,u,hu⟩ := extract hk ha hc hm
  obtain ⟨τ,hτ,v,hv⟩ := extract hk ha ((hc.der 0).comp hσ) ((hd 0).comp hσ)
  obtain ⟨ρ,hρ,w,hw⟩ := extract hk ha ((hc.der 1).comp (hσ.comp hτ)) ((hd 1).comp (hσ.comp hτ))
  have hu' := uniform_comp hu (hτ.comp hρ)
  have hv' := uniform_comp hv hρ
  exact ⟨_,(hσ.comp hτ).comp hρ,_,_,_,hu',hv',hw⟩

end ArchimedeanHeightPairing.Interior
