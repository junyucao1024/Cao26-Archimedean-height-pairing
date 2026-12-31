module

public import ArchimedeanHeightPairing.Smooth.Cover
import Mathlib.Tactic

/-!
# Translated discs inside the submersion chart

Both the area factor and the curvature on such a disc are the vertical
coefficients used by the fixed-domain integrals.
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

@[expose] def move (z : Line) (w : ℂ) := z + toLine w

theorem move_hol (z : Line) : ContDiff ℂ ω (move z) :=
  contDiff_const.add toLine_analytic

theorem move_vector (z : Line) (w : ℂ) : fderiv ℂ (move z) w 1 = axis := by
  rw [show fderiv ℂ (move z) w = _ from
    (toLine.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.const_add z).fderiv]
  rfl

@[expose] def offset (z y : Line) := toLine.symm (y - z)

theorem offset_hol (z : Line) : ContDiff ℂ ω (offset z) :=
  fromLine_analytic.comp (contDiff_id.sub contDiff_const)

theorem move_offset (z y : Line) : move z (offset z y) = y := by
  rw [move, offset, toLine.apply_symm_apply, add_sub_cancel]

theorem offset_move (z : Line) (w : ℂ) : offset z (move z w) = w := by
  rw [offset, move, add_sub_cancel_left, toLine.symm_apply_apply]

variable (P : Tile D s) [Nonempty (level D.π t)] {x : X} {w : ℂ}

@[expose] def disc (t : ℂ) [Nonempty (level D.π t)] (x : X) :=
  P.C.lift t ∘ move (P.C.coord x)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem chart_disc (hw : move (P.C.coord x) w ∈ P.C.domain t) :
    P.C.chart (P.disc t x w).val = (t, move (P.C.coord x) w) := by
  rw [disc, Function.comp_apply, P.C.lift_val hw, P.C.coordinate hw]

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem isDisc (hw : move (P.C.coord x) w ∈ P.C.domain t) : Disc E (P.disc t x) w := by
  obtain ⟨hf, r, hr, he⟩ := P.C.param hw
  refine ⟨hf.comp w (move_hol _).contDiffAt.contMDiffAt,
    offset (P.C.coord x) ∘ r, (offset_hol _).contDiffAt.contMDiffAt.comp _ hr, ?_⟩
  filter_upwards [(move_hol _).continuous.continuousAt.eventually he] with y hy
  exact (congrArg (offset _) hy).trans (offset_move _ _)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem at_zero {x : level D.π t} (hx : P.χ x.val ≠ 0) : P.disc t x.val 0 = x := by
  rw [disc, Function.comp_apply, move, map_zero, add_zero]
  exact (P.C.slice t).left_inv (P.inner_mem hx).1

theorem form_disc (hw : move (P.C.coord x) w ∈ P.C.domain t) (α : Form E X) :
    α.pull (Subtype.val ∘ P.disc t x) w 1 =
      formValue P.C α (t, move (P.C.coord x) w) := by
  rw [disc, ← Function.comp_assoc, α.pull_comp (move_hol _).contDiffAt (P.C.param hw).1,
    move_vector, form_slice P.C hw]

theorem area_disc (hw : move (P.C.coord x) w ∈ P.C.domain t)
    (hv : (P.disc t x w).val ∈ P.V.domain) :
    areaFactor P.V (P.disc t x) w = areaValue P.C P.V (t, move (P.C.coord x) w) := by
  have hd := D.kahler.smooth_pull (P.C.param hw).1 P.frame hv
  change levi ((P.V.pot ∘ Subtype.val ∘ P.C.lift t) ∘ move (P.C.coord x)) w 1 / 2 = _
  rw [levi_comp (hd.of_le (by simp)) ((move_hol _).contDiffAt.of_le (by simp)),
    move_vector, area_slice P.C hw P.frame hv]

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem smooth_disc (hw : move (P.C.coord x) w ∈ P.C.domain t)
    (hu : TraceEq E 1 D.π D.frames t u (fun x => -(2 * Real.pi) * a x)) :
    ContDiffAt ℝ ∞ (u ∘ P.disc t x) w :=
  (hu _ _ (P.C.param hw)).1.comp w (((move_hol _).of_le
    (m := ∞) (by simp)).restrict_scalars ℝ).contDiffAt

end Tile

end ArchimedeanHeightPairing.Regular
