module

public import ArchimedeanHeightPairing.AppendixA.Orders
import Mathlib.Tactic

/-!
# Descent of the two chart orders to the components
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.AppendixA

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {H : Y → ℝ}
    {A : Branches B π} {c : Cross B π} {x : Y} {a b : ℝ}


theorem Model.simple (M : Model c H) (hn : c.n = 0) :
    Slope π H c.centre (M.i / (c.m : ℝ)) :=
  M.near.self_of_nhds (Or.inr hn)

variable (M : ∀ c : Cross B π, Model c H)

theorem continuous_order (hc : Continuous π) :
    Continuous (fun z : A.Point => (M z.cross).i) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply continuousAt_const.congr
  have he := (M z.cross).near
  rw [z.centre] at he
  filter_upwards [z.patch_open.eventually_mem z.patch_mem,
    Branches.Point.continuous_val.continuousAt.eventually he] with p hp he'
  by_cases hn : Node B π p.val
  · rw [z.patch_node hp hn]
  have h₁ := (M p.cross).simple (not_not.mp (mt p.is_node.mpr hn))
  rw [p.centre,Branches.Point.order_eq hp] at h₁
  have hi := (he' (z.patch_simple hp hn)).unique h₁ A p.central hc
  exact_mod_cast (div_left_inj₀ (by exact_mod_cast z.cross.pos.ne' : (z.cross.m:ℝ) ≠ 0)).mp hi

@[expose] def ordersOn (A : Branches B π) (k : A.Index) : ℝ :=
  (M (A.label_surjective k).choose.cross).i

theorem value (hc : Continuous π) (z : A.Point) :
    ordersOn M A (A.label z) = (M z.cross).i := by
  have h : (A.label_surjective (A.label z)).choose ∈ connectedComponent z := by
    rw [← A.part_eq]
    exact (A.label_surjective (A.label z)).choose_spec
  exact congrArg Nat.cast (isConnected_connectedComponent.2.constant
    (continuous_order M hc (A := A)).continuousOn h mem_connectedComponent)

theorem weight (hc : Continuous π) (i : level π 0) :
    ∃ q, A.Weight (ordersOn M A) H i q := by
  let c := A.atCentre i
  have hj : (if c.n = 0 then (0 : ℝ) else ordersOn M A (A.label (A.alternate i))) = (M c).j := by
    split
    · rename_i hn
      rw [(M c).off hn,Nat.cast_zero]
    · rename_i hn
      rw [value M hc,A.alternate_cross i hn]
      exact congrArg Nat.cast ((M (c.flip hn)).equal ((M c).flip hn) A hc)
  have hq := (M c).smooth
  have he := (M c).eq
  rw [show c.centre = i.val from A.centre_at i] at hq he
  refine ⟨_,hq,?_⟩
  filter_upwards [he] with y hy hn
  rw [hy hn,Branches.logs,value M hc,A.primary_cross,← hj]
  ring

end ArchimedeanHeightPairing.AppendixA
