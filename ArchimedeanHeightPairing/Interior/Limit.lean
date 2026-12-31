module

public import ArchimedeanHeightPairing.Interior.Ascoli
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic

/-!
# Identifying the limit and retaining the Hölder exponent

The Morrey estimate is taken at an exponent strictly above the
requested one. Separate nearby pairs from pairs at positive distance
to obtain convergence of the Hölder seminorm.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

variable {f g : ℕ → ℂ → ℝ} {p q : ℝ} {K L : Set ℂ} {χ : ℂ → ℝ} {z : ℂ}

variable {a b : ℝ} {u v w : ℂ → ℝ}

@[expose] def linear (v w : ℂ → ℝ) (x : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.smulRight (v x) + Complex.imCLM.smulRight (w x)

@[simp] theorem linear_one (v w : ℂ → ℝ) (x : ℂ) : linear v w x 1 = v x := by
  simp [linear]

@[simp] theorem linear_I (v w : ℂ → ℝ) (x : ℂ) : linear v w x Complex.I = w x := by
  simp [linear]

theorem derivative_limit (hv : TendstoUniformly (fun n => D 0 (f n)) v atTop)
    (hw : TendstoUniformly (fun n => D 1 (f n)) w atTop) :
    TendstoUniformly (fun n => fderiv ℝ (f n)) (linear v w) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hv _ (half_pos hε),
    Metric.tendstoUniformly_iff.mp hw _ (half_pos hε)] with n h₁ h₂ x
  rw [dist_eq_norm]
  refine (norm_axes _).trans_lt ?_
  rw [sub_apply,sub_apply,linear_one,linear_I,
    ← dist_eq_norm,← dist_eq_norm]
  exact (add_lt_add (h₁ x) (h₂ x)).trans_eq (add_halves ε)

theorem identify (hc : Cut K f) (hu : TendstoUniformly f u atTop)
    (hv : TendstoUniformly (fun n => D 0 (f n)) v atTop)
    (hw : TendstoUniformly (fun n => D 1 (f n)) w atTop) :
    ContDiff ℝ 1 u ∧ (∀ i, TendstoUniformly (fun n => D i (f n)) (D i u) atTop) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  have hm := strictMono_id.add_const N
  have h := derivative_limit hv hw
  have hr : ∀ x, HasFDerivAt u (linear v w x) x :=
    hasFDerivAt_of_tendstoUniformly (uniform_comp h hm)
      (fun n x => ((hN (n+N) (Nat.le_add_left _ _)).1.differentiable (by simp) x).hasFDerivAt)
      (uniform_comp hu hm).tendsto_at
  have he : fderiv ℝ u = linear v w := funext fun x => (hr x).fderiv
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hr x).differentiableAt,?_⟩,?_⟩
  · rw [he]
    exact h.continuous (hc.mono fun _ hh => hh.1.continuous_fderiv (by simp)).frequently
  intro i
  fin_cases i
  · exact (show D 0 u = v by ext; simp [D,Lelong.dir,he,axis]).symm ▸ hv
  exact (show D 1 u = w by ext; simp [D,Lelong.dir,he,axis]).symm ▸ hw

@[expose] def Seminorm (a : ℝ) (K : Set ℂ) (u : ℂ → ℝ) (C : ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ‖u x - u y‖ ≤ C * dist x y ^ a

theorem interpolate (ha : 0 < a) (hab : a < b) (hm : Modulus b f)
    (hu : TendstoUniformly f u atTop) :
    (∃ C : ℝ, 0 ≤ C ∧ Seminorm b univ u C) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, Seminorm a univ (f n - u) ε := by
  obtain ⟨M,hM,h⟩ := hm
  have h' (x y : ℂ) : ‖u x - u y‖ ≤ M * dist x y ^ b :=
    le_of_tendsto ((hu.tendsto_at x).sub (hu.tendsto_at y)).norm
      (h.mono fun _ hn => hn x y)
  refine ⟨⟨M,hM,fun x _ y _ => h' x y⟩,fun ε hε => ?_⟩
  have hg : ContinuousAt (fun r : ℝ => (M+M) * r ^ (b-a)) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (sub_nonneg.mpr hab.le)))
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.mp
    (hg.eventually (gt_mem_nhds (a := ε) (by simp [Real.zero_rpow (sub_pos.mpr hab).ne',hε])))
  have hpos : 0 < (ε * δ ^ a) / 2 := by positivity
  filter_upwards [h,Metric.tendstoUniformly_iff.mp hu _ hpos] with n hn hv x _ y _
  simp only [Pi.sub_apply]
  rcases lt_or_ge (dist x y) δ with hd|hd
  · have hh : (M+M) * dist x y ^ (b-a) < ε :=
      hsmall (mem_ball_zero_iff.mpr (by simpa [abs_of_nonneg dist_nonneg] using hd))
    rw [show f n x - u x - (f n y - u y) = (f n x - f n y) - (u x - u y) by ring]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hn x y) (h' x y)).trans
    rw [← add_mul]
    have hb : dist x y ^ b = dist x y ^ (b-a) * dist x y ^ a := by
      by_cases he : x = y
      · simp [he,Real.zero_rpow (ha.trans hab).ne',Real.zero_rpow ha.ne']
      rw [← Real.rpow_add (dist_pos.mpr he),sub_add_cancel]
    rw [hb,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh.le (by positivity)
  have he (z : ℂ) : ‖f n z - u z‖ < (ε * δ ^ a) / 2 := by
    rw [← dist_eq_norm,dist_comm]
    exact hv z
  exact (norm_sub_le _ _).trans (((add_lt_add (he x) (he y)).le.trans_eq
    (add_halves _)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hδ.le hd ha.le) hε.le))

end ArchimedeanHeightPairing.Interior
