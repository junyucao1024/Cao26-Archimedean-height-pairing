module

public import ArchimedeanHeightPairing.Interior.Weak
import Mathlib.Tactic

/-!
# Passing the equation to a local limit

The equation is known only in a chart. Localize once more inside
the region of C¹ convergence. All terms in the localized equation
now converge uniformly, including the derivatives of the cutoff.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

variable {f g : ℕ → ℂ → ℝ} {p q : ℝ} {K L : Set ℂ} {χ : ℂ → ℝ} {z : ℂ}

variable {u v : ℂ → ℝ} {a : ℂ} {r : ℝ}

theorem times (hk : IsCompact K) (hχ : Continuous χ)
    (h : TendstoUniformlyOn f u atTop K) :
    TendstoUniformlyOn (fun n x => χ x * f n x) (fun x => χ x * u x) atTop K := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hχ.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hp : 0 < |M|+1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ (div_pos hε hp)] with n hn x hx
  have h' := (lt_div_iff₀' hp).mp (hn x hx)
  rw [dist_eq_norm,← mul_sub,norm_mul]
  rw [← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_right ((hM x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right
    zero_le_one))) dist_nonneg).trans_lt h'

theorem localized (hk : IsCompact K) (hf : Regular K f) (hχ : ContDiff ℝ ∞ χ)
    (hu : ContDiff ℝ 1 u) (h : TendstoUniformlyOn f u atTop K)
    (hd : ∀ i, TendstoUniformlyOn (fun n => D i (f n)) (D i u) atTop K)
    (hl : TendstoUniformlyOn (fun n => lap (f n)) v atTop K) :
    (∀ i, TendstoUniformlyOn (fun n => D i (cut χ f n)) (D i (χ * u)) atTop K) ∧
    TendstoUniformlyOn (fun n => lap (cut χ f n)) (fun x => χ x * v x + lap χ x * u x +
      2 * D 0 χ x * D 0 u x + 2 * D 1 χ x * D 1 u x) atTop K := by
  constructor
  · intro i
    have he : D i (χ * u) = fun z => χ z * D i u z + D i χ z * u z := by
      funext z
      rw [d_product (hχ.differentiable (by simp) z) (hu.differentiable one_ne_zero z),
        mul_comm (u z)]
    rw [he]
    apply ((times hk hχ.continuous (hd i)).add (times hk (smooth hχ i).continuous h)).congr
    filter_upwards [hf] with n hn x hx
    simp only [Pi.add_apply,cut,d_product (hχ.differentiable (by simp) x)
      ((hn x hx).differentiableAt (by simp)),mul_comm (f n x)]
  have h₁ := times hk hχ.continuous hl
  have h₂ := times hk (lap_smooth hχ).continuous h
  have h₃ i := times hk ((continuous_const (y := (2:ℝ))).mul (smooth hχ i).continuous) (hd i)
  apply (((h₁.add h₂).add (h₃ 0)).add (h₃ 1)).congr
  filter_upwards [hf] with n hn x hx
  exact (lap_product hχ.contDiffAt (hn _ hx)).symm

theorem shift {N : ℕ} (h : TendstoUniformlyOn f u atTop K) :
    TendstoUniformlyOn (fun n => f (n+N)) u atTop K :=
  Metric.tendstoUniformlyOn_iff.mpr fun _ hε =>
    (strictMono_id.add_const N).tendsto_atTop.eventually
      (Metric.tendstoUniformlyOn_iff.mp h _ hε)

theorem equation (hr : 0 < r) (hf : Regular (closedBall a r) f)
    (hu : ContDiff ℝ 1 u) (h : TendstoUniformlyOn f u atTop (closedBall a r))
    (hd : ∀ i, TendstoUniformlyOn (fun n => D i (f n)) (D i u) atTop (closedBall a r))
    (hl : TendstoUniformlyOn (fun n => lap (f n)) v atTop (closedBall a r))
    (p : ℝ) : Solves (closedBall a (r/2)) u v p := by
  obtain ⟨χ,hχ,hs,he⟩ := smaller a hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cut_smooth hf hχ hs)
  have hk := isCompact_closedBall a r
  obtain ⟨h₁,h₂⟩ := localized hk hf hχ hu h hd hl
  have H := weak hk (le_max_left 2 p) (f := fun n => cut χ f (n+N))
    (fun n => hN _ (Nat.le_add_left _ _)) (shift (N := N) h₂)
    (fun i => shift (N := N) (h₁ i))
  apply (H.lower hk (le_max_right 2 p)).restrict
    (closedBall_subset_closedBall (half_le_self hr.le)) measurableSet_closedBall
  · intro x hx
    exact cut_agree (he _ hx) (fun _ => u) 0
  intro x hx
  have hχ' := he x hx
  have hz (i) : D i χ =ᶠ[𝓝 x] 0 := by
    apply (d_germ hχ' i).trans
    exact Eventually.of_forall fun z => by simp [D,Lelong.dir,Pi.one_def]
  have hh : lap χ x = 0 := by
    rw [lap,d_eq (hz 0),d_eq (hz 1)]
    simp [D,Lelong.dir,Pi.zero_def]
  dsimp only
  rw [hh,(hz 0).self_of_nhds,(hz 1).self_of_nhds,hχ'.self_of_nhds]
  simp

end ArchimedeanHeightPairing.Interior
