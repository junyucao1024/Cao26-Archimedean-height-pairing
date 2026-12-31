module

public import ArchimedeanHeightPairing.Holder.Vertical
public import ArchimedeanHeightPairing.FibreAnalysis.Central.Factor
import Mathlib.Tactic

/-!
# Factors of a normal-crossings equation
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Central
open scoped Topology ContDiff

namespace ArchimedeanHeightPairing.AppendixA

variable {f g u : Plane → ℂ}


theorem cancel (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ p in 𝓝 (0 : Plane), p.2 * f p = p.2 * g p) :
    ∀ᶠ p in 𝓝 (0 : Plane), f p = g p := by
  filter_upwards [eventually_eventually_nhds.mpr he,hf.eventually_analyticAt,
    hg.eventually_analyticAt] with p hp h1 h2
  by_cases hz : p.2 = 0
  · have ht : Tendsto (fun z : ℂ => (p.1,z)) (𝓝[≠] 0) (𝓝 p) := by
      rw [← hz]
      exact ((tendsto_const_nhds (x := p.1)).prodMk_nhds
        (tendsto_id.mono_left nhdsWithin_le_nhds))
    apply tendsto_nhds_unique_of_eventuallyEq (h1.continuousAt.tendsto.comp ht)
      (h2.continuousAt.tendsto.comp ht)
    filter_upwards [self_mem_nhdsWithin,ht.eventually hp] with z hz' he'
    exact mul_left_cancel₀ (show z ≠ 0 from hz') he'
  exact mul_left_cancel₀ hz hp.self_of_nhds

theorem peel (m : ℕ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hu : AnalyticAt ℂ u 0) (he : ∀ᶠ p in 𝓝 (0 : Plane), f p * g p = p.2 ^ m * u p) :
    ∃ (a : ℕ) (F G : Plane → ℂ), a ≤ m ∧ AnalyticAt ℂ F 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ᶠ p in 𝓝 (0 : Plane), f p = F p * p.2 ^ a ∧ F p * G p = u p := by
  induction m generalizing f g with
  | zero =>
    refine ⟨0,f,g,le_rfl,hf,hg,?_⟩
    simpa using he
  | succ m ih =>
    let L := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
    have h : ∀ᶠ z in 𝓝 (0 : ℂ), f (z,0) * g (z,0) = 0 := by
      filter_upwards [(continuousAt_id.prodMk_nhds
        (continuousAt_const (y := (0:ℂ)))).eventually he] with z hz
      simpa using hz
    have hor : (∀ᶠ z in 𝓝 (0:ℂ), f (z,0) = 0) ∨ (∀ᶠ z in 𝓝 (0:ℂ), g (z,0) = 0) := by
      have hv : AnalyticAt ℂ (fun z => f (z,0)) 0 :=
        hf.comp (f := fun z => (z,0)) (analyticAt_id.prod analyticAt_const)
      rcases hv.eventually_eq_zero_or_eventually_ne_zero with h₀ | h₀
      · exact Or.inl h₀
      have hh : (fun z => g (z,0)) =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => 0) := by
        filter_upwards [h₀,h.filter_mono nhdsWithin_le_nhds] with z hz hz'
        exact (mul_eq_zero.mp hz').resolve_left hz
      have hc : ContinuousAt (fun z => g (z,0)) 0 :=
        hg.continuousAt.comp (f := fun z => (z,0)) (continuousAt_id.prodMk_nhds continuousAt_const)
      exact Or.inr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE hh
        (tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.mono_left nhdsWithin_le_nhds)
          tendsto_const_nhds hh))
    have fac {k : Plane → ℂ} (ha : AnalyticAt ℂ k 0) (hz : ∀ᶠ z in 𝓝 (0:ℂ), k (z,0) = 0) :
        ∃ v, AnalyticAt ℂ v (0:Plane) ∧ ∀ᶠ p in 𝓝 (0:Plane), k p = p.2 * v p := by
      apply divide_axis L (x := (0:ℂ)) ha
      filter_upwards [(continuousAt_fst (p := ((0:ℂ),(0:ℂ)))).eventually hz] with p hp hp'
      rwa [← Prod.eta p,hp']
    have hA : AnalyticAt ℂ (fun p : Plane => p.2 ^ m * u p) 0 :=
      (analyticAt_snd.pow m).mul hu
    rcases hor with h₀ | h₀
    · obtain ⟨v,hv,hev⟩ := fac hf h₀
      have hd := cancel (hv.mul hg) hA (by
        filter_upwards [he,hev] with p hp hp'
        rw [hp',pow_succ] at hp
        simp only [Pi.mul_apply]
        linear_combination hp)
      obtain ⟨a,F,G,ha,hF,hG,hFG⟩ := ih hv hg hd
      refine ⟨a+1,F,G,Nat.succ_le_succ ha,hF,hG,?_⟩
      filter_upwards [hev,hFG] with p hp hh
      exact ⟨by rw [hp,hh.1,pow_succ]; ring,hh.2⟩
    · obtain ⟨v,hv,hev⟩ := fac hg h₀
      have hd := cancel (hf.mul hv) hA (by
        filter_upwards [he,hev] with p hp hp'
        rw [hp',pow_succ] at hp
        simp only [Pi.mul_apply]
        linear_combination hp)
      obtain ⟨a,F,G,ha,hF,hG,hFG⟩ := ih hf hv hd
      exact ⟨a,F,G,ha.trans (Nat.le_succ _),hF,hG,hFG⟩

theorem monomial {m n : ℕ} {a : ℂ} (ha : a ≠ 0) (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ p in 𝓝 (0 : Plane), f p * g p = a * p.1 ^ m * p.2 ^ n) :
    ∃ (i j : ℕ) (u : Plane → ℂ), i ≤ m ∧ j ≤ n ∧ AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ p in 𝓝 (0 : Plane), f p = u p * p.1 ^ i * p.2 ^ j := by
  obtain ⟨j,F,G,hj,hF,hG,h'⟩ := peel n hf hg
    (u := fun p => a * p.1^m) (analyticAt_const.mul (analyticAt_fst.pow _))
    (he.mono fun p h => h.trans (mul_comm _ _))
  let σ := ContinuousLinearEquiv.prodComm ℂ ℂ ℂ
  have hs : Tendsto σ (𝓝 0) (𝓝 0) := by simpa using σ.continuous.tendsto 0
  obtain ⟨i,U,V,hi,hU,_,hu⟩ := peel m (hF.comp (f := σ) (σ.analyticAt 0))
    (hG.comp (f := σ) (σ.analyticAt 0)) (u := fun _ => a) analyticAt_const
    ((hs.eventually h').mono fun p h => h.2.trans (mul_comm _ _))
  refine ⟨i,j,U ∘ σ,hi,hj,hU.comp (f := σ) (σ.analyticAt 0),
    left_ne_zero_of_mul (hu.self_of_nhds.2.trans_ne ha),?_⟩
  filter_upwards [h',hs.eventually hu] with p hp hp'
  exact hp.1.trans (congrArg (· * p.2 ^ j) hp'.1)

end ArchimedeanHeightPairing.AppendixA
