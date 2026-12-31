module

public import ArchimedeanHeightPairing.SemiFlat.Deck
import Mathlib.Tactic

/-!
# The relative curvature formula in a varying lattice
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical Pointwise

namespace ArchimedeanHeightPairing.SemiFlat

open Elliptic Two Elliptic.Curvature Lelong ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {τ t : ℂ → ℂ} {s z : ℂ} {p : Plane} {f : Plane → ℝ} {T : Plane → Plane → ℝ}



@[expose] def cylinder (τ : ℂ → ℂ) (f : Plane → ℝ) (s : ℂ) :=
  (τ s).im * mean (fun w => f (s,lin (τ s) w))

theorem unity (hi : 0 < (τ s).im) (hp : Invariant τ f s)
    (hz : ‖betti (τ s) z‖ < 2) :
    ∑ l ∈ Cut.shifts 2, weighted τ f (deck τ l (s,z)) = f (s,z) := by
  have he (l : Grid) : realPoint τ (deck τ l (s,z)) = l.val + betti (τ s) z := by
    change betti (τ s) (z + lin (τ s) l.val) = _
    rw [betti_add,betti_lin hi,add_comm]
  simp only [weighted,hp _ _,he,← Finset.sum_mul,Cut.unity hz,one_mul]

theorem cylinder_eq (ha : AnalyticAt ℂ τ s) (hi : 0 < (τ s).im)
    (hf : ∀ z, Reg f (s,z)) (hp : Invariant τ f s) :
    cylinder τ f s = Curvature.push (weighted τ f) s := by
  have hw (z : ℂ) := weighted_reg (p := (s,z)) ha hi (hf z)
  rw [Curvature.push,unfold_integral hi (slice_reg hw).continuous
    (fun z hz => (weighted_far (p := (s,z)) ha hi hz).eq_of_nhds),cylinder]
  refine congrArg (_ * ·) (setIntegral_congr_fun tile_measurable fun w hw => ?_)
  have h := unity (z := lin (τ s) w) hi hp (by rw [betti_lin hi]; exact tile_bound hw)
  simp_rw [deck_lin] at h
  exact h.symm

theorem reg_comp {q : Plane → Plane} (hf : Reg f (q p))
    (hq : ContDiffAt ℂ ω q p) : Reg (f ∘ q) p := by
  filter_upwards [hq.continuousAt.eventually hf, hq.eventually (by simp)] with x h h'
  exact h.comp x ((h'.of_le (show ∞ ≤ ω by simp)).restrict_scalars ℝ)

theorem sum_second (ha : AnalyticAt ℂ τ s) (hi : 0 < (τ s).im)
    (hf : ∀ z, Reg f (s,z)) (hp : ∀ᶠ t in 𝓝 s, Invariant τ f t)
    (hz : ‖betti (τ s) z‖ < 2) :
    ∑ l ∈ Cut.shifts 2, minusDDC (weighted τ f ∘ deck τ l) (s,z) = minusDDC f (s,z) := by
  have hr (l : Grid) : Reg (weighted τ f ∘ deck τ l) (s,z) :=
    reg_comp (weighted_reg (p := deck τ l (s,z)) ha hi (hf _)) (deck_hol (p := (s,z)) ha l)
  have he : (∑ l ∈ Cut.shifts 2, weighted τ f ∘ deck τ l) =ᶠ[𝓝 (s,z)] f := by
    filter_upwards [continuousAt_fst.tendsto.eventually hp,continuousAt_fst.tendsto.eventually
      ((Complex.continuous_im.continuousAt.comp ha.continuousAt).eventually
        (eventually_gt_nhds hi)),(smoothPoint (p := (s,z)) ha hi).continuousAt.norm.eventually
          (eventually_lt_nhds hz)] with q hq hq' hw
    rw [Finset.sum_apply]
    exact unity hq' hq hw
  rw [sum_dd _ _ hr]
  exact funext (minusDDC_congr he)

theorem mixed_sum (ha : AnalyticAt ℂ τ s) (hi : 0 < (τ s).im)
    (hf : ∀ z, Reg f (s,z)) (hp : ∀ᶠ t in 𝓝 s, Invariant τ f t)
    (hT : ∀ z, Local T (s,z)) (hd : Descends τ T s)
    (hz : ‖betti (τ s) z‖ < 2) :
    (∑ l ∈ Cut.shifts 2, mixed (minusDDC (weighted τ f) (deck τ l (s,z)))
      (T (deck τ l (s,z)))) = mixed (minusDDC f (s,z)) (T (s,z)) := by
  have he (l : Grid) : mixed (minusDDC (weighted τ f) (deck τ l (s,z))) (T (deck τ l (s,z))) =
      mixed (minusDDC (weighted τ f ∘ deck τ l) (s,z)) (T (s,z)) := by
    have hr := weighted_reg (p := deck τ l (s,z)) ha hi (hf (z + period τ l s))
    have hq : Local T (deck τ l (s,z)) := hT _
    rw [← mixed_tilt (Quadratic.dd _ _) hq.quadratic (deriv (period τ l) s), hd z l]
    congr 1
    funext v
    rw [minusDDC_comp hr.here (deck_hol (p := (s,z)) ha l),deck_der (p := (s,z)) ha]
    rfl
  simp_rw [he]
  rw [sum_mixed,sum_second ha hi hf hp hz]

theorem mixed_continuous (hf : ∀ z, Reg f (s,z)) (hT : ∀ z, Local T (s,z)) :
    Continuous (fun z => mixed (minusDDC f (s,z)) (T (s,z))) := by
  have hg (z : ℂ) := Local.derived (hf z)
  have h (z : ℂ) : Reg (fun p => mixed (minusDDC f p) (T p)) (s,z) :=
    ((((hg z).hreg.mul (hT z).vreg).add ((hg z).vreg.mul (hT z).hreg))).sub
      ((Reg.const 2).mul ((((hg z).areg.mul (hT z).areg).add ((hg z).breg.mul (hT z).breg))))
  exact (slice_reg (f := fun p => mixed (minusDDC f p) (T p)) h).continuous

theorem cylinder_mixed (ha : AnalyticAt ℂ τ s) (hi : 0 < (τ s).im)
    (hf : ∀ z, Reg f (s,z)) (hp : ∀ᶠ t in 𝓝 s, Invariant τ f t)
    (hT : ∀ z, Local T (s,z)) (hd : Descends τ T s) :
    cylinder τ (fun p => mixed (minusDDC f p) (T p)) s =
      ∫ z, mixed (minusDDC (weighted τ f) (s,z)) (T (s,z)) := by
  have hw (z : ℂ) := weighted_reg (p := (s,z)) ha hi (hf z)
  have hz (z : ℂ) (h : 3 < ‖betti (τ s) z‖) :
      mixed (minusDDC (weighted τ f) (s,z)) (T (s,z)) = 0 := by
    have he : minusDDC (weighted τ f) (s,z) = fun _ => 0 :=
      funext fun v => (vanish (f := weighted τ f) (weighted_far (p := (s,z)) ha hi h) v).2.2
    rw [he]
    simp [mixed,R,J]
  rw [unfold_integral hi (mixed_continuous hw hT) hz,cylinder]
  refine congrArg (_ * ·) (setIntegral_congr_fun tile_measurable fun w hw => ?_)
  have h := mixed_sum (z := lin (τ s) w) ha hi hf hp hT hd
    (by rw [betti_lin hi]; exact tile_bound hw)
  simp_rw [deck_lin] at h
  exact h.symm

/-- Differentiating fibre integrals of functions times closed forms.
The integrals are over the true period parallelograms. -/
theorem curvature (ha : AnalyticAt ℂ τ s) (hi : 0 < (τ s).im)
    (hf : ∀ᶠ t in 𝓝 s, ∀ z, Reg f (t,z)) (hp : ∀ᶠ t in 𝓝 s, Invariant τ f t)
    (hT : ∀ᶠ t in 𝓝 s, ∀ z, Local T (t,z)) (hd : ∀ᶠ t in 𝓝 s, Descends τ T t) :
    ContDiffAt ℝ ∞ (cylinder τ (fun p => f p * Vt T p)) s ∧
    dd (cylinder τ (fun p => f p * Vt T p)) s =
      cylinder τ (fun p => mixed (minusDDC f p) (T p)) s := by
  have he : cylinder τ (fun p => f p * Vt T p) =ᶠ[𝓝 s]
      Curvature.push (fun p => weighted τ f p * Vt T p) := by
    filter_upwards [ha.eventually_analyticAt,
      (Complex.continuous_im.continuousAt.comp ha.continuousAt).eventually
        (eventually_gt_nhds hi),hf,hp,hT,hd] with t ht ht' h h' hh hh'
    rw [cylinder_eq (f := fun p => f p * Vt T p) ht ht' (fun z => (h z).mul (hh z).vreg)
      (fun z l => by simp only [h' _ _,hh'.vertical z l])]
    simp only [weighted,mul_assoc]
    rfl
  have hw (z : ℂ) := weighted_reg (p := (s,z)) ha hi (hf.self_of_nhds z)
  obtain ⟨hs,he'⟩ := Curvature.integrate (weighted_bounded ha hi f) hw hT.self_of_nhds
  refine ⟨hs.congr_of_eventuallyEq he,?_⟩
  rw [dd,minusDDC_congr he,← dd,he',cylinder_mixed ha hi hf.self_of_nhds hp
    hT.self_of_nhds hd.self_of_nhds]

end ArchimedeanHeightPairing.SemiFlat
