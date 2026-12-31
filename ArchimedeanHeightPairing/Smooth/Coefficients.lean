module

public import ArchimedeanHeightPairing.Smooth.Disc
import Mathlib.Tactic

/-!
# The local averaging kernel and the inhomogeneous term

The density of the fibre metric appears only in the denominator of the
kernel. The right hand side only sees the vertical coefficient of the
given form.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Regular

open MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s t : ℂ} {V : Frame X} {α β : Form E X}
    {a b u : level D.π t → ℝ} {p : X → ℝ}

namespace Tile

variable (P : Tile D s) {x y : X}

@[expose] def M (x y : X) := if y ∈ P.C.chart.source then
    P.χ x * Profile.average P.δ (offset (P.C.coord x) (P.C.coord y)) /
      areaValue P.C P.V (P.C.chart y) else 0

@[expose] def integrand (α : Form E X) (w : ProductSpace) (z : ℂ) :=
  formValue P.C α (w.1, move w.2 z)

@[expose] def term (α : Form E X) (w : ProductSpace) :=
  ∫ z in closedBall (0:ℂ) P.δ, P.integrand α w z * Profile.weight P.δ z

@[expose] def g (α : Form E X) (x : X) := P.χ x * P.term α (P.C.chart x)

@[expose] def region := P.C.chart.symm '' closedBall (s,P.z) P.r

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem compact_region : IsCompact P.region :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (P.C.chart.continuousOn_symm.mono (fun _ h => (P.valid _ h).1))

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem in_region (hy : y ∈ P.region) :
    y ∈ P.C.chart.source ∧ P.C.chart y ∈ closedBall (s,P.z) P.r := by
  obtain ⟨w, hw, rfl⟩ := hy
  exact ⟨P.C.chart.map_target (P.valid w hw).1,
    by rwa [P.C.chart.right_inv (P.valid w hw).1]⟩

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem nonzero (h : P.M x y ≠ 0) :
    P.χ x ≠ 0 ∧ y ∈ P.C.chart.source ∧
      offset (P.C.coord x) (P.C.coord y) ∈ closedBall (0:ℂ) P.δ := by
  unfold M at h
  split at h
  next hy =>
    have h' := (div_ne_zero_iff.mp h).1
    refine ⟨left_ne_zero_of_mul h', hy, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun hh => right_ne_zero_of_mul h' (Profile.average_zero P.positive hh)
  exact False.elim (h rfl)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem region_of_ne (hy : D.π y ∈ ball s P.r) (h : P.M x y ≠ 0) : y ∈ P.region := by
  obtain ⟨hx, hh, hw⟩ := P.nonzero h
  have hm := P.shifted (subset_tsupport _ hx)
    (closedBall_subset_closedBall (show P.δ ≤ 2*P.δ by linarith [P.positive]) hw)
  rw [← move, move_offset] at hm
  refine ⟨P.C.chart y, ?_, P.C.chart.left_inv hh⟩
  rw [← P.C.at_level hh (rfl : D.π y = D.π y), ← closedBall_prod_same]
  exact ⟨ball_subset_closedBall hy, hm⟩

theorem area (hy : y ∈ P.region) :
    0 < areaValue P.C P.V (P.C.chart y) := by
  obtain ⟨_, hw⟩ := P.in_region hy
  exact area_pos P.C (P.valid _ hw).1 P.frame (P.valid _ hw).2

theorem nonneg_M (hy : D.π y ∈ ball s P.r) (x : X) : 0 ≤ P.M x y := by
  by_cases hh : P.M x y = 0
  · exact hh.ge
  have h := P.region_of_ne hy hh
  rw [M, ite_eq_left (P.in_region h).1]
  exact div_nonneg (mul_nonneg (P.nonneg _) (Profile.average_nonneg P.positive _)) (P.area h).le

theorem diagonal (hy : D.π y ∈ ball s P.r) (h : P.χ y ≠ 0) : 0 < P.M y y := by
  have hh := P.inner_mem h
  have hz : P.C.coord y ∈ P.K :=
    ball_subset_closedBall (ball_subset_ball (show P.r/4 ≤ P.r by linarith [P.pos]) hh.2)
  have hr : y ∈ P.region := by
    refine ⟨P.C.chart y, ?_, P.C.chart.left_inv hh.1⟩
    rw [← P.C.at_level hh.1 (rfl : D.π y = D.π y), ← closedBall_prod_same]
    exact ⟨ball_subset_closedBall hy, hz⟩
  rw [M, ite_eq_left hh.1, offset, sub_self, map_zero]
  exact div_pos (mul_pos (lt_of_le_of_ne' (P.nonneg y) h)
    (Profile.average_pos P.positive)) (P.area hr)

end Tile

end ArchimedeanHeightPairing.Regular
