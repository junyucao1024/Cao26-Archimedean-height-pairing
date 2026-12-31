module

public import ArchimedeanHeightPairing.Smooth.Coefficients
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Tactic

/-!
# Smoothness across chart boundaries

For the kernel, the second point either lies in a fixed compact
subset of the chart or has a neighbourhood where the coefficient
vanishes. The same argument in the first point uses the partition.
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

variable (P : Tile D s) {x : X}

theorem area_smooth {w : ProductSpace} (hw : w ∈ closedBall (s, P.z) P.r) :
    ContDiffAt ℝ ∞ (areaValue P.C P.V) w :=
  (levi_smooth (D.kahler.smooth_pull (backward P.C (P.valid _ hw).1)
    P.frame (P.valid _ hw).2) vertical).div_const _

theorem term_smooth (α : Form E X) (hx : x ∈ tsupport P.χ) (ht : D.π x ∈ ball s P.r) :
    ContDiffAt ℝ ∞ (P.term α) (P.C.chart x) := by
  apply Sections.under_integral (g := P.integrand α) (isCompact_closedBall _ _)
    measurableSet_closedBall (Profile.weight_integrable P.positive (by linarith [P.bound]))
  intro z hz
  have h := P.shifted hx (closedBall_subset_closedBall
    (show P.δ ≤ 2*P.δ by linarith [P.positive]) hz)
  have he := (P.mem (ball_subset_closedBall ht) h).1
  change (D.π x, P.C.coord x + toLine z) ∈ P.C.chart.target at he
  rw [← P.C.base x (P.support hx).1] at he
  have hc : ContDiff ℝ ∞ (fun a : ProductSpace × ℂ => (a.1.1, a.1.2 + toLine a.2)) :=
    (contDiff_fst.fst).prodMk (contDiff_fst.snd.add
      (((toLine_analytic.of_le (m := ∞) (by simp)).restrict_scalars ℝ).comp contDiff_snd))
  exact (α.pull_fixed (backward P.C he) vertical).comp
    (f := fun a : ProductSpace × ℂ => (a.1.1, a.1.2 + toLine a.2)) (P.C.chart x,z) hc.contDiffAt

theorem smooth_g (α : Form E X) (ht : D.π x ∈ ball s P.r) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (P.g α) x := by
  by_cases hx : x ∈ tsupport P.χ
  · exact (P.smooth x).mul ((P.term_smooth α hx ht).contMDiffAt.comp _
      (hol_smooth (P.C.forward.contMDiffAt (P.C.chart.open_source.mem_nhds (P.support hx).1))))
  apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  rw [g, hy, Pi.zero_apply, zero_mul]

variable [T2Space X] {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace Y] [ChartedSpace A Y] {p q : Y → X} {z : Y}

theorem smooth_M (hp : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω p z)
    (hq : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω q z) (ht : D.π (q z) ∈ ball s P.r) :
    ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ) ∞ (fun w => P.M (p w) (q w)) z := by
  by_cases hx : p z ∈ tsupport P.χ
  case neg =>
    apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hp.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hx)] with w hw
    exact by_contra fun h => (P.nonzero h).1 hw
  by_cases hy : q z ∈ P.region
  case neg =>
    apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hq.continuousAt.eventually (P.compact_region.isClosed.isOpen_compl.eventually_mem hy),
      (D.continuous.continuousAt.comp hq.continuousAt).eventually (isOpen_ball.eventually_mem ht)]
      with w hw hw'
    exact by_contra fun h => hw (P.region_of_ne hw' h)
  obtain ⟨hh, hw⟩ := P.in_region hy
  have h₁ := hol_smooth ((P.C.analytic_coord (P.support hx).1).comp z hp)
  have h₂ := hol_smooth ((P.C.analytic_coord hh).comp z hq)
  have h₃ := hol_smooth ((P.C.forward.contMDiffAt
    (P.C.chart.open_source.mem_nhds hh)).comp z hq)
  have ho := hol_smooth (fromLine_analytic.contDiffAt.contMDiffAt
    (x := P.C.coord (q z) - P.C.coord (p z)))
  have hρ := (Profile.smooth_average P.positive).contDiffAt.contMDiffAt.comp z
    (ho.comp z (h₂.sub h₁))
  refine ((((P.smooth _).comp z (hol_smooth hp)).mul hρ).div₀
    ((P.area_smooth hw).contMDiffAt.comp z h₃)
      (show (areaValue P.C P.V ∘ P.C.chart ∘ q) z ≠ 0 from (P.area hy).ne')).congr_of_eventuallyEq ?_
  filter_upwards [hq.continuousAt.eventually (P.C.chart.open_source.eventually_mem hh)] with u hu
  rw [M, ite_eq_left hu]
  rfl

theorem continuous_M (ht : t ∈ ball s P.r) (x : X) :
    Continuous (fun y : level D.π t => P.M x y.val) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have he : D.π y.val ∈ ball s P.r := (show D.π y.val = t from y.property).symm ▸ ht
  exact (P.smooth_M (p := fun _ => x) (q := id) (A := E) contMDiffAt_const
    contMDiffAt_id he).continuousAt.comp continuous_subtypeVal.continuousAt

end Tile

end ArchimedeanHeightPairing.Regular
