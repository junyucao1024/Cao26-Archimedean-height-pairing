module

public import ArchimedeanHeightPairing.Asymptotic.Axis
import Mathlib.Tactic

/-!
# Cutoffs in a coordinate neighbourhood

Shrink the support once, so it is inside both the surface polydisc
and the chosen discs on the normalization. In the nodal case the two
discs are disjoint even when both belong to the same component.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

namespace Branches

variable {A : Branches B π} {r : ℝ} {z : A.Point}

variable (A) (i : level π 0)

@[expose] def slices (r : ℝ) :=
  (A.primary i).segment r ∪ (A.alternate i).segment r

@[expose] def window (r : ℝ) : Set Y :=
  {y | y ∈ (A.atCentre i).e.source ∧ (A.atCentre i).e y ∈ ball (0 : Plane) r ∧
    ∀ p : A.Point, p.val = y → p ∈ A.slices i r}

variable {A i}

theorem window_mem (h : (A.primary i).Radius r) (h' : (A.alternate i).Radius r) :
    A.window i r ∈ 𝓝 i.val := by
  have ho : IsOpen (A.slices i r) := h.isOpen.union h'.isOpen
  have hi : ∀ p : A.Point, p.val = i.val → p ∈ A.slices i r := by
    apply A.over_point i.property (P := fun z => z ∈ A.slices i r) (Or.inl h.centre)
    intro hn
    change (A.atCentre i).n ≠ 0 at hn
    have hh : A.alternate i = A.second i.val i.property hn := by
      rw [alternate, dite_eq_left hn]
    exact Or.inr (show A.second i.val i.property hn ∈ (A.alternate i).segment r by
      rw [← hh]; exact h'.centre)
  have hc := (A.atCentre i).e.continuousAt (A.chart_source i.property)
  exact inter_mem ((A.atCentre i).e.open_source.mem_nhds (A.chart_source i.property))
    (inter_mem (hc (isOpen_ball.mem_nhds (by rw [A.coord_at]; exact mem_ball_self h.pos)))
      (A.over_near i.property (fun p hp => ho.eventually_mem (hi p hp))))

theorem slices_disjoint (hn : (A.atCentre i).n ≠ 0)
    (h : (A.primary i).Radius r) (h' : (A.alternate i).Radius r) :
    Disjoint ((A.primary i).segment r) ((A.alternate i).segment r) := by
  apply Disjoint.mono h.subset h'.subset
  rw [alternate, dite_eq_left hn]
  exact Point.disjoint A i.property hn

structure Cutoff (i : level π 0) (r : ℝ) (w : Y → ℝ) (A : Branches B π) : Prop where
  smooth : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ) ∞ w
  nonneg : ∀ y, 0 ≤ w y
  support : tsupport w ⊆ A.window i r

variable {w : Y → ℝ} {v : A.Point → ℝ}

@[expose] def weighted (w : Y → ℝ) (v : A.Point → ℝ) (z : A.Point) := w z.val * v z

theorem weighted_continuous (hw : Continuous w) (hv : Continuous v) :
    Continuous (weighted w v) := (hw.comp Point.continuous_val).mul hv

namespace Cutoff

variable (hw : A.Cutoff i r w)
include hw

theorem mem {y : Y} (hy : w y ≠ 0) : y ∈ A.window i r := hw.support (subset_tsupport w hy)

variable [T2Space Y] {F : DiscForm Y}

theorem portion (F : DiscForm Y) (a : Bool) (v : A.Point → ℝ) :
    A.value F a (weighted w v) = A.portion F a (weighted w v) (A.slices i r) := by
  apply congrArg A.total
  funext j
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
  have he : w p.val.val = 0 := by
    by_contra hn
    exact hp ((hw.mem hn).2.2 p.val rfl)
  cases a <;> simp [integrand, mode, weighted, he]

theorem single (hn : (A.atCentre i).n = 0) (F : DiscForm Y) (a : Bool) (v : A.Point → ℝ) :
    A.value F a (weighted w v) = A.portion F a (weighted w v) ((A.primary i).segment r) := by
  rw [hw.portion, slices, alternate, dite_eq_right (not_not.mpr hn), union_self]

theorem pair (hn : (A.atCentre i).n ≠ 0)
    (h : (A.primary i).Radius r) (h' : (A.alternate i).Radius r)
    (hF : ∀ y, DiscForm.SmoothAt B F y) (a : Bool) (hv : Continuous v) :
    A.value F a (weighted w v) =
      A.portion F a (weighted w v) ((A.primary i).segment r) +
        A.portion F a (weighted w v) ((A.alternate i).segment r) := by
  rw [hw.portion, Branches.portion, Branches.portion, Branches.portion, total, total, total, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := integrand_integrable hF a (weighted_continuous hw.smooth.continuous hv) j
  rw [slices, preimage_union, setIntegral_union ((slices_disjoint hn h h').preimage _)
    (h'.isOpen.measurableSet.preimage measurable_subtypeVal)
    hi.integrableOn hi.integrableOn, mul_add]

end Cutoff
end Branches
end ArchimedeanHeightPairing
