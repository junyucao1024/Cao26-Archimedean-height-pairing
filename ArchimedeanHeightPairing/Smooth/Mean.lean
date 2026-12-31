module

public import ArchimedeanHeightPairing.Smooth.Kernel
public import ArchimedeanHeightPairing.Surface.Cutoff
import Mathlib.Tactic

/-!
# The local mean identity with a compactly supported kernel

The planar Poincaré–Lelong identity applies to a test function
supported in a small disc. An extension equal to the given function
near the closed integration ball makes the identity local.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Regular

open MeasureTheory ArchimedeanHeightPairing.Lelong
open scoped Manifold

namespace Profile

variable {r : ℝ} {f : ℂ → ℝ}

theorem identity_compact (hr : 0 < r) (hb : 2*r ≤ 1/2)
    (hf : ContDiff ℝ ∞ f) (hu : tsupport f ⊆ ball 0 (2*r)) :
    f 0 - (∫ z in closedBall (0:ℂ) r, f z * average r z) =
      ∫ z in closedBall (0:ℂ) r, dd f z * weight r z := by
  have hc : HasCompactSupport f :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (hu.trans ball_subset_closedBall)
  have he := (local_identity hf hc hb hu (smooth_radial hr) (-1)).2
  have hh : (fun z => radial r z + -1 * ell z) = weight r :=
    funext fun z => by simp [weight,sub_eq_add_neg]
  change (∫ z in ball (0:ℂ) (2*r), dd f z * (fun u => radial r u + -1 * ell u) z) = _ at he
  rw [hh, cut_integral (dd_support.trans hu), cut_integral hu] at he
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z => f z * average r z)
    (fun z hz => by rw [average_zero hr (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hz)),mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z => dd f z * weight r z)
    (fun z hz => by rw [weight_zero hr (le_of_not_ge (mt mem_closedBall_zero_iff.mpr hz)),mul_zero])]
  simp only [average,mul_neg,integral_neg]
  linarith

theorem identity (hr : 0 < r) (hb : 2*r ≤ 1/2)
    (hf : ∀ z ∈ ball (0:ℂ) (2*r), ContDiffAt ℝ ∞ f z) :
    f 0 - (∫ z in closedBall (0:ℂ) r, f z * average r z) =
      ∫ z in closedBall (0:ℂ) r, dd f z * weight r z := by
  have hd : Disjoint (ball (0:ℂ) (2*r))ᶜ (closedBall 0 r) :=
    disjoint_compl_left_iff_subset.mpr (closedBall_subset_ball (by linarith))
  obtain ⟨g,hg,hg₀,hg₁⟩ := smooth_extension (B := ℂ) (f := f)
    isOpen_ball.isClosed_compl isClosed_closedBall hd (fun z hz =>
      (hf z (not_not.mp hz)).contMDiffAt)
  have hu : tsupport g ⊆ ball (0:ℂ) (2*r) := by
    intro z hz
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hg₀ z hn)) hz
  have he := identity_compact hr hb hg.contDiff hu
  have he₁ : (∫ z in closedBall (0:ℂ) r, g z * average r z) =
      ∫ z in closedBall (0:ℂ) r, f z * average r z :=
    setIntegral_congr_fun measurableSet_closedBall fun z hz =>
      congrArg (· * average r z) (hg₁ z hz).eq_of_nhds
  have he₂ : (∫ z in closedBall (0:ℂ) r, dd g z * weight r z) =
      ∫ z in closedBall (0:ℂ) r, dd f z * weight r z :=
    setIntegral_congr_fun measurableSet_closedBall fun z hz =>
      congrArg (· * weight r z) (minusDDC_congr (hg₁ z hz) 1)
  rwa [he₁,he₂,(hg₁ _ (mem_closedBall_self hr.le)).eq_of_nhds] at he

theorem mass (hr : 0 < r) (hb : 2*r ≤ 1/2) :
    (∫ z in closedBall (0:ℂ) r, average r z) = 1 := by
  have h := identity (f := fun _ => 1) hr hb fun _ _ => contDiffAt_const
  symm
  simpa [dd,sub_eq_zero] using h

end Profile

end ArchimedeanHeightPairing.Regular
