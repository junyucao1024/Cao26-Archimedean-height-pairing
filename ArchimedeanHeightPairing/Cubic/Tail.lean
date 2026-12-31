module

public import ArchimedeanHeightPairing.Cubic.Model
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Tactic

/-!
# Normal convergence of the two tails of the Tate series
-/

public section
noncomputable section

open Set Filter Metric TauCeti WeierstrassCurve
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Cubic

variable {n k : ℕ} {s q t z w u v d : ℂ}


/-- The central term is separated before summing. The same bound works
for the three remaining rational functions of qⁿz. -/
@[expose] def tail (k l : ℕ) (q z : ℂ) :=
  ∑' n : ℕ, (q ^ (n+1) * z) ^ (k+1) / (1 - q ^ (n+1) * z) ^ l

variable {ρ : ℝ} {l : ℕ}

theorem power_bound (hq : ‖q‖ < ρ) (hz : ‖q * z‖ < ρ) (n : ℕ) :
    ‖q ^ (n+1) * z‖ < ρ ^ (n+1) := by
  have hp := (norm_nonneg q).trans_lt hq
  rw [pow_succ,pow_succ,mul_assoc,norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq.le n)
    (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hz (pow_pos hp _))

theorem bound (hq : ‖q‖ < ρ) (hz : ‖q * z‖ < ρ) (hρ : ρ < 1) (n : ℕ) :
    ‖q ^ (n+1) * z‖ < ρ :=
  (power_bound hq hz n).trans_le (pow_le_of_le_one ((norm_nonneg q).trans hq.le)
    hρ.le (Nat.succ_ne_zero n))

theorem denom (hq : ‖q‖ < ρ) (hz : ‖q * z‖ < ρ) (hρ : ρ < 1) (n : ℕ) :
    1 - ρ < ‖1 - q ^ (n+1) * z‖ := by
  have h := norm_sub_norm_le (1:ℂ) (q ^ (n+1) * z)
  rw [norm_one] at h
  exact (sub_lt_sub_left (bound hq hz hρ n) _).trans_le h

theorem term_bound (hq : ‖q‖ < ρ) (hz : ‖q * z‖ < ρ) (hρ : ρ < 1) (k l n : ℕ) :
    ‖(q ^ (n+1) * z) ^ (k+1) / (1 - q ^ (n+1) * z) ^ l‖ ≤ ρ ^ n / (1 - ρ) ^ l := by
  have hp := (norm_nonneg q).trans_lt hq
  have h := denom hq hz hρ n
  rw [norm_div,norm_pow,norm_pow]
  refine div_le_div₀ (pow_nonneg hp.le _) ?_ (pow_pos (sub_pos.mpr hρ) _)
    (pow_le_pow_left₀ (sub_nonneg.mpr hρ.le) h.le _)
  exact (pow_le_of_le_one (norm_nonneg _) ((bound hq hz hρ n).trans hρ).le
    (Nat.succ_ne_zero k)).trans ((power_bound hq hz n).le.trans
      (pow_le_pow_of_le_one hp.le hρ.le (Nat.le_succ _)))

theorem analytic_tail (hq : ‖q‖ < 1) (hz : ‖q * z‖ < 1) (k l : ℕ) :
    AnalyticAt ℂ (fun x : Plane => tail k l x.1 x.2) (q,z) := by
  obtain ⟨ρ,hl,hρ⟩ := exists_between (max_lt hq hz)
  have hp := (norm_nonneg q).trans_lt ((le_max_left _ _).trans_lt hl)
  let U := {x : Plane | ‖x.1‖ < ρ ∧ ‖x.1 * x.2‖ < ρ}
  have ho : IsOpen U := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt (continuous_fst.mul continuous_snd).norm continuous_const)
  let f := fun (n : ℕ) (x : Plane) =>
    (x.1 ^ (n+1) * x.2) ^ (k+1) / (1 - x.1 ^ (n+1) * x.2) ^ l
  have hf (n : ℕ) : DifferentiableOn ℂ (f n) U := by
    intro x hx
    have hn := norm_pos_iff.mp ((sub_pos.mpr hρ).trans (denom hx.1 hx.2 hρ n))
    apply DifferentiableAt.differentiableWithinAt
    unfold f
    have h : (1 - x.1 ^ (n+1) * x.2) ^ l ≠ 0 := pow_ne_zero _ hn
    fun_prop (disch := assumption)
  have hu := (summable_geometric_of_lt_one hp.le hρ).div_const ((1 - ρ)^l)
  exact analyticOnNhd_tsum_of_summable_norm_of_finiteDimensional hu hf ho
    (fun n _ hx => term_bound hx.1 hx.2 hρ k l n) _ (max_lt_iff.mp hl)

@[simp] theorem tail_zero (k l : ℕ) (z : ℂ) : tail k l 0 z = 0 := by
  simp [tail]

/-- Domain where the Laurent expansions converge with no poles in their tails. -/
structure Band (q z : ℂ) : Prop where
  small : ‖q‖ < 1
  nz : z ≠ 0
  plus : ‖q * z‖ < 1
  minus : ‖q * z⁻¹‖ < 1

theorem Band.center (hz : z ≠ 0) : Band 0 z := ⟨by simp,hz,by simp,by simp⟩

theorem Band.opened : IsOpen {x : Plane | Band x.1 x.2} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hy : ContinuousAt (fun y : Plane => y.1 * y.2⁻¹) x :=
    continuousAt_fst.mul (continuousAt_snd.inv₀ hx.nz)
  filter_upwards [continuousAt_fst.norm.eventually (gt_mem_nhds hx.small),
    continuousAt_snd.eventually_ne hx.nz,
    (continuousAt_fst.mul continuousAt_snd).norm.eventually (gt_mem_nhds hx.plus),
    hy.norm.eventually (gt_mem_nhds hx.minus)] with y h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem Band.tail_inv (h : Band q z) (k l : ℕ) :
    AnalyticAt ℂ (fun x : Plane => tail k l x.1 x.2⁻¹) (q,z) :=
  (analytic_tail h.small h.minus k l).comp₂ (f := Prod.fst) (g := fun x : Plane => x.2⁻¹)
    (x := (q,z)) analyticAt_fst (analyticAt_snd.inv h.nz)

end ArchimedeanHeightPairing.Cubic
