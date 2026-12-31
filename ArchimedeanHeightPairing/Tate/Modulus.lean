module

public import ArchimedeanHeightPairing.Tate.Pairing
public import ArchimedeanHeightPairing.NonHolder.AppendixB.TubularInverse
public import ArchimedeanHeightPairing.NonHolder.Modulus.HolderObstruction
import Mathlib.Tactic

/-!
# The exact logarithmic modulus in any base coordinate
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.NonHolder.Core ArchimedeanHeightPairing.NonHolder.Modulus ArchimedeanHeightPairing.NonHolder.AppendixB
open scoped Topology

namespace ArchimedeanHeightPairing.Tate


/-- Vanishing of the Tate parameter with order n. -/
@[expose] def HasOrder (Q : ℂ → ℂ) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ (d : ℝ) (ψ : ℂ → ℂ), 0 < d ∧ IsHolomorphicUnitOn (openDisk d) ψ ∧
    ∀ s ∈ openDisk d, Q s = s ^ n * ψ s

variable {Q : ℂ → ℂ} {n : ℕ} {a b : ℝ → ℝ} {r R : ℝ}

theorem HasOrder.chart (h : HasOrder Q n) :
    ∃ (d : ℝ) (t : ℂ → ℂ), 0 < d ∧ DifferentiableOn ℂ t (openDisk d) ∧
    t 0 = 0 ∧ deriv t 0 ≠ 0 ∧ ∀ s ∈ openDisk d, Q s = t s ^ n := by
  obtain ⟨hn,ε,ψ,hε,hψ,hq⟩ := h
  obtain ⟨d,W,t,g,hd,hle,_,_,ht,_,hz,hder,_,_,_,he⟩ :=
    tubularInverseAndBaseCoordStep_proof.1 n ε ψ hn hε hψ
  exact ⟨d,t,hd,ht,hz,hder,fun s hs => (hq _ (openDisk_mono hle hs)).trans (he s hs).symm⟩

theorem HasOrder.zero (h : HasOrder Q n) : Q 0 = 0 := by
  obtain ⟨d,t,hd,_,hz,_,he⟩ := h.chart
  rw [he 0 (zero_mem_openDisk hd),hz,zero_pow (Nat.ne_of_gt h.1)]

theorem HasOrder.continuous (h : HasOrder Q n) : ContinuousAt Q 0 := by
  obtain ⟨d,t,hd,ht,_,_,he⟩ := h.chart
  have hn : openDisk d ∈ 𝓝 0 := ball_mem_nhds _ hd
  apply ((ht.continuousOn.continuousAt hn).pow n).congr
  filter_upwards [hn] with z hz
  exact (he z hz).symm

theorem width_pow (z : ℂ) (n : ℕ) : width (z^n) = n * width z := by
  rw [width,width,norm_pow,Real.log_inv,Real.log_pow,Real.log_inv,mul_neg]

theorem value_pow (a b : ℝ → ℝ) (n : ℕ) (z : ℂ) :
    value a b (z^n) =
      if z = 0 then pairingConst a b else pairingConst a b -
        firstMoment a * firstMoment b / (2 * n) * (1 / Real.log ‖z‖⁻¹) := by
  rw [value,width_pow]
  by_cases hz : z = 0
  · simp [hz,width]
  rw [ite_eq_right hz,width]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem HasOrder.modulus (h : HasOrder Q n) (hr : 1 < r) (hR : r < R)
    (ha : IsZeroMeanBumpOn r R a) (hb : IsZeroMeanBumpOn r R b) :
    ContinuousAt (fun s => value a b (Q s)) 0 ∧
    IsLogHolderNearZero (fun s => value a b (Q s)) ∧
    (firstMoment a * firstMoment b ≠ 0 → ¬ IsHolderAtZero (fun s => value a b (Q s))) := by
  obtain ⟨d,t,hd,ht,hz,hder,he⟩ := h.chart
  let ε := r / R
  have hp := zero_lt_one.trans hr
  have hε := div_pos hp (hp.trans hR)
  have hε' := (div_lt_one (hp.trans hR)).mpr hR
  have hsmall : ε ^ n ≤ r / R := pow_le_of_le_one hε.le hε'.le (Nat.ne_of_gt h.1)
  let F := fun z : ℂ => if z = 0 then pairingConst a b else pairingConst a b -
    firstMoment a * firstMoment b / (2 * n) * (1 / Real.log ‖z‖⁻¹)
  obtain ⟨hc,hl,hh⟩ := (propNonHolderExample_proof.1 n r R ε a b h.1 hr hR hε hε'
    hsmall ha hb).2.2.1
  have he' : ∀ s ∈ openDisk d, value a b (Q s) = (F ∘ t) s := by
    intro s hs
    rw [he s hs]
    exact value_pow a b n _
  have hn : openDisk d ∈ 𝓝 0 := ball_mem_nhds _ hd
  have h₀ : ContinuousAt F (t 0) :=
    hc.continuousAt (by rw [hz]; exact ball_mem_nhds _ hε)
  refine ⟨(h₀.comp (ht.continuousOn.continuousAt hn)).congr ?_,
    isLogHolderNearZero_congr_on hd (fun s hs => (he' s hs).symm)
      ((isLogHolderNearZero_comp_holo hd ht hz hder).mp hl),fun hne hbad => ?_⟩
  · filter_upwards [hn] with s hs
    exact (he' s hs).symm
  exact (hh hne).1 ((isHolderAtZero_comp_holo hd ht hz hder).mpr
    (isHolderAtZero_congr_on hd he' hbad))

end ArchimedeanHeightPairing.Tate
