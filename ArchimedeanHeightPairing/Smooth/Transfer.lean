module

public import ArchimedeanHeightPairing.Smooth.Joint
import Mathlib.Tactic

/-!
# Transferring the weighted average from the plane to a fibre

The Jacobian in the area integral cancels exactly against the
denominator in the two-point kernel.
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

variable (P : Tile D s) [Nonempty (level D.π t)] {x : X} {w : ℂ}

omit [IsManifold 𝓘(ℂ, E) ω X] [Nonempty (level D.π t)] in
theorem moves_inside (ht : t ∈ ball s P.r) (hx : P.χ x ≠ 0)
    (hw : w ∈ closedBall (0:ℂ) (2*P.δ)) :
    move (P.C.coord x) w ∈ P.C.domain t ∧
    P.C.point t (move (P.C.coord x) w) ∈ P.V.domain :=
  P.mem (ball_subset_closedBall ht) (P.shifted (subset_tsupport _ hx) hw)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem inside (ht : t ∈ ball s P.r) (hx : P.χ x ≠ 0)
    (hw : w ∈ closedBall (0:ℂ) P.δ) :
    move (P.C.coord x) w ∈ P.C.domain t ∧ (P.disc t x w).val ∈ P.V.domain := by
  obtain ⟨h, hv⟩ := P.moves_inside ht hx (closedBall_subset_closedBall
    (show P.δ ≤ 2*P.δ by linarith [P.positive]) hw)
  exact ⟨h, by rwa [disc, Function.comp_apply, P.C.lift_val h]⟩

theorem cancellation (ht : t ∈ ball s P.r) (hx : P.χ x ≠ 0)
    (hw : w ∈ closedBall (0:ℂ) P.δ) :
    areaFactor P.V (P.disc t x) w * P.M x (P.disc t x w).val =
      P.χ x * Profile.average P.δ w := by
  obtain ⟨h, hv⟩ := P.inside ht hx hw
  have hh : (P.disc t x w).val ∈ P.C.chart.source := (P.C.slice t).map_target h
  have ha := area_pos P.C h P.frame (by rw [disc, Function.comp_apply, P.C.lift_val h] at hv; exact hv)
  rw [P.area_disc h hv, M, ite_eq_left hh, Box.coord, Box.coord, P.chart_disc h]
  change _ * (P.χ x * Profile.average P.δ (offset (P.C.coord x) (move (P.C.coord x) w)) / _) = _
  rw [offset_move]
  exact mul_div_cancel₀ _ ha.ne'

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem transfer (ht : t ∈ ball s P.r) (G : MetricFibre D t) (x : X) (hv : Continuous u) :
    (∫ y, P.M x y.val * u y ∂G.volume) =
      P.χ x * ∫ w in closedBall (0:ℂ) P.δ, u (P.disc t x w) * Profile.average P.δ w := by
  by_cases hx : P.χ x = 0
  · have hz (y : X) : P.M x y = 0 := by simp [M,hx]
    simp [hz,hx]
  have hq := fun w hw => P.isDisc (P.inside ht hx (w := w) hw).1
  have hi : InjOn (P.disc t x) (closedBall (0:ℂ) P.δ) := by
    intro w hw z hz h
    have he := (P.C.lift_injective t) (P.inside ht hx hw).1 (P.inside ht hx hz).1 h
    exact toLine.injective (add_left_cancel he)
  have hh := disc_integral G measurableSet_closedBall hq hi P.frame
    (fun _ hw => (P.inside ht hx hw).2) ((P.continuous_M ht x).mul hv)
    (F := fun w => P.χ x * (u (P.disc t x w) * Profile.average P.δ w)) (by
      intro w hw
      rw [Pi.mul_apply, ← mul_assoc, P.cancellation ht hx hw, mul_assoc, mul_comm _ (u _)])
  rw [← integral_const_mul, ← hh.2.2]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  by_contra hn
  obtain ⟨_, h, hw⟩ := P.nonzero (left_ne_zero_of_mul hn)
  apply hy
  refine ⟨_, hw, ?_⟩
  rw [disc,Function.comp_apply,move_offset]
  exact (P.C.slice t).left_inv h

omit [Nonempty (level D.π t)] in
theorem mass (ht : t ∈ ball s P.r) (G : MetricFibre D t) (x : X) :
    (∫ y, P.M x y.val ∂G.volume) = P.χ x := by
  let := G.connected
  simpa only [mul_one,one_mul,Profile.mass P.positive P.bound] using
    P.transfer ht G x (continuous_const (y := (1:ℝ)))

end Tile

end ArchimedeanHeightPairing.Regular
