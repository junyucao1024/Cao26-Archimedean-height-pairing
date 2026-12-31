module

public import ArchimedeanHeightPairing.SemiFlat.Partition
import Mathlib.Tactic

/-!
# Unfolding a compactly supported density on the universal cover
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical Pointwise

namespace ArchimedeanHeightPairing.SemiFlat


theorem grid_integral {g : ℂ → ℝ} (hg : Continuous g) (hz : ∀ z, 3 < ‖z‖ → g z = 0) :
    (∫ w, g w) = mean (fun w => ∑ l ∈ Cut.shifts 2, g (l.val+w)) := by
  have hh : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall 0 3)
    fun w hw => hz w (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hw))
  have hd : IsAddFundamentalDomain Grid tile volume :=
    ZSpan.isAddFundamentalDomain Complex.basisOneI volume
  let : VAddInvariantMeasure Grid ℂ volume :=
    inferInstanceAs (VAddInvariantMeasure Grid.toAddSubgroup ℂ volume)
  have hs (l : Grid) : IntegrableOn (fun w => g (l.val+w)) tile :=
    integrable (hg.comp (continuous_const.add continuous_id))
  rw [hd.integral_eq_tsum'' g (hg.integrable_of_hasCompactSupport hh),
    tsum_eq_sum (s := Cut.shifts 2) ?_,mean,integral_finsetSum _ (fun l _ => hs l)]
  · rfl
  intro l hl
  refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
  exact hz _ (Cut.far (tile_bound hw) hl)

theorem unfold_integral {g : ℂ → ℝ} {τ : ℂ} (h : 0 < τ.im) (hg : Continuous g)
    (hz : ∀ z, 3 < ‖betti τ z‖ → g z = 0) :
    (∫ z, g z) =
      τ.im * mean (fun w => ∑ l ∈ Cut.shifts 2, g (lin τ (l.val+w))) := by
  have htop : lin τ '' univ = univ :=
    image_univ_of_surjective (fun w => ⟨_,lin_betti h w⟩)
  have he := change h g MeasurableSet.univ
  rw [htop,setIntegral_univ,setIntegral_univ,grid_integral (g := fun w => g (lin τ w))
    (hg.comp (lin τ).continuous) (fun w hw => hz _ (by rwa [betti_lin h]))] at he
  exact he

end ArchimedeanHeightPairing.SemiFlat
