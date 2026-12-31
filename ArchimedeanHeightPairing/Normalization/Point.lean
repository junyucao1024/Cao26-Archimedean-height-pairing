module

public import ArchimedeanHeightPairing.Surface.Node
import Mathlib.Tactic

/-!
# Separating the two branches of each node

At every point of the central support choose one centred monomial chart.
The first point over the centre represents the branch x = 0. At a node
there is also a second point, with the two coordinates interchanged.
The chart at a point of the normalization always parametrizes its own
branch by the second coordinate.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

structure Branches (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [ChartedSpace B Y] (π : Y → ℂ) where
  chart : ∀ y, π y = 0 → Cross B π
  centre : ∀ y h, (chart y h).centre = y
  compact : IsCompact (level π 0)

namespace Branches

variable (A : Branches B π)

@[ext] structure Point where
  val : Y
  central : π val = 0
  other : Bool
  node : other = true → (A.chart val central).n ≠ 0

@[expose] def first (x : Y) (hx : π x = 0) : A.Point :=
  ⟨x, hx, false, by simp⟩

@[expose] def second (x : Y) (hx : π x = 0) (hn : (A.chart x hx).n ≠ 0) : A.Point :=
  ⟨x, hx, true, fun _ => hn⟩

variable {A}

namespace Point

variable (z : A.Point) {w : ℂ}

theorem other_node (h : z.other = true) : Node B π z.val :=
  ⟨_, A.centre z.val z.central, z.node h⟩

theorem eq_first (h : ¬ Node B π z.val) : z = A.first z.val z.central := by
  ext
  · rfl
  · exact Bool.eq_false_iff.mpr (mt z.other_node h)

theorem unique {z z' : A.Point} (he : z.val = z'.val) (hn : ¬Node B π z.val) : z = z' := by
  have hn' : ¬Node B π z'.val := he ▸ hn
  exact (z.eq_first hn).trans ((by congr 1 : A.first z.val z.central =
    A.first z'.val z'.central).trans (z'.eq_first hn').symm)

@[expose] def cross : Cross B π :=
  if h : z.other = true then (A.chart z.val z.central).flip (z.node h)
  else A.chart z.val z.central

@[simp] theorem first_cross (A : Branches B π) (hx : π x = 0) :
    (A.first x hx).cross = A.chart x hx := by simp [first, cross]

@[simp] theorem second_cross (A : Branches B π) (hx : π x = 0) (hn) :
    (A.second x hx hn).cross = (A.chart x hx).flip hn := by simp [second, cross]

@[simp] theorem centre : z.cross.centre = z.val := by
  rw [cross]
  split <;> exact A.centre _ _

theorem mem : z.val ∈ z.cross.e.source := z.centre ▸ z.cross.mem

theorem at_val : z.cross.e z.val = 0 := by rw [← z.centre, z.cross.at_centre]

theorem is_node : Node B π z.val ↔ z.cross.n ≠ 0 := by
  rw [z.cross.node_iff z.mem, z.centre, and_iff_right rfl]

@[expose] def domain := {w : ℂ | (0, w) ∈ z.cross.e.target}

theorem domain_open : IsOpen z.domain :=
  z.cross.e.open_target.preimage (continuous_const.prodMk continuous_id)

theorem zero : (0 : ℂ) ∈ z.domain := z.cross.zero

/-- Only values in the domain of the chart matter. -/
@[expose] def param (w : ℂ) : A.Point := by
  classical
  exact if h : w ∈ z.domain ∧ w ≠ 0 then
    A.first (z.cross.left w) (z.cross.left_base h.1)
  else z

@[expose] def coord (y : A.Point) : ℂ := (z.cross.e y.val).2

@[simp] theorem param_zero : z.param 0 = z := by simp [param]

@[simp] theorem coord_self : z.coord z = 0 := by simp [coord, z.at_val]

theorem param_val (hw : w ∈ z.domain) : (z.param w).val = z.cross.left w := by
  by_cases h : w = 0
  · simp [h]
  rw [param, dite_eq_left ⟨hw, h⟩]
  rfl

theorem chart_param (hw : w ∈ z.domain) : z.cross.e (z.param w).val = (0, w) := by
  rw [z.param_val hw]
  exact z.cross.left_chart hw

theorem param_mem (hw : w ∈ z.domain) : (z.param w).val ∈ z.cross.e.source := by
  rw [z.param_val hw]
  exact z.cross.e.map_target hw

theorem coord_param (hw : w ∈ z.domain) : z.coord (z.param w) = w :=
  congrArg Prod.snd (z.chart_param hw)

theorem inj : InjOn z.param z.domain := fun _ hw _ hw' h =>
  (z.coord_param hw).symm.trans ((congrArg z.coord h).trans (z.coord_param hw'))

theorem node_param (hw : w ∈ z.domain) (hn : Node B π (z.param w).val) : w = 0 := by
  have he := ((z.cross.node_iff (z.param_mem hw)).mp hn).1
  have h := z.chart_param hw
  rw [he, z.cross.at_centre] at h
  exact congrArg Prod.snd h.symm

theorem val_inj {u : ℂ} (hw : w ∈ z.domain) (hu : u ∈ z.domain)
    (he : (z.param w).val = (z.param u).val) : w = u :=
  (z.coord_param hw).symm.trans ((congrArg (fun p => (z.cross.e p).2) he).trans
    (z.coord_param hu))

theorem val_hol (hw : w ∈ z.domain) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω (Point.val ∘ z.param) w := by
  apply (z.cross.left_hol hw).congr_of_eventuallyEq
  exact (z.domain_open.eventually_mem hw).mono fun _ h => z.param_val h

theorem coord_mem {y : A.Point} (hy : y.val ∈ z.cross.e.source)
    (he : (z.cross.e y.val).1 = 0) : z.coord y ∈ z.domain := by
  change (0, (z.cross.e y.val).2) ∈ z.cross.e.target
  rw [← he, Prod.mk.eta]
  exact z.cross.e.map_source hy

theorem recover {y : A.Point} (hy : y.val ∈ z.cross.e.source)
    (he : (z.cross.e y.val).1 = 0) (hn : ¬Node B π y.val) :
    z.param (z.coord y) = y := by
  apply Eq.symm
  apply unique _ hn
  rw [z.param_val (z.coord_mem hy he)]
  exact (z.cross.left_rep hy he).symm

end Point
end Branches
end ArchimedeanHeightPairing
