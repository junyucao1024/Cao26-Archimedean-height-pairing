module

public import ArchimedeanHeightPairing.Horizontal.Zone
public import ArchimedeanHeightPairing.Fibre.Integral
import Mathlib.Tactic

/-!
# Localizing a logarithmic integral upstairs

Push forward the cutoff only over the open set where the inverse
is holomorphic. The resulting Borel function is defined to be zero
elsewhere. Its integrability is established below on the sectors.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Horizontal

universe u v

variable {E : Type v} {X : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {D : Degeneration E X 1} {H : X → ℝ} {s t : ℂ}
variable {Q : Equation D H} {Y : AnalyticManifold.{u} ℂ E}

open ArchimedeanHeightPairing.Cross ArchimedeanHeightPairing.LocalGeometry.Snc
variable [IsManifold 𝓘(ℂ, E) ω X]
namespace Model

variable (R : Model Q t Y) {α : Form E X} {r : ℝ} {V : Frame X}

variable (c : Cross E R.π) {j d : Bool} {i k : Bool × ℂ} {y z : ℂ}

variable [Nonempty Y] [T2Space X] [MeasurableSpace X] [BorelSpace X] {w : Y → ℝ}

@[expose] def part (α : Form E X) (w : Y → ℝ) (s : ℂ) :=
  (Subtype.val ⁻¹' Q.good t : Set (level D.π (s+t))).indicator
    (fun x => w (R.inv x.val) * H x.val * Fibre.density D α (s+t) x)

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem part_good {x : level D.π (s+t)} (hx : x.val ∈ Q.good t) :
    R.part α w s x = w (R.inv x.val) * H x.val * Fibre.density D α (s+t) x :=
  by rw [part, indicator_of_mem (show x ∈ Subtype.val ⁻¹' Q.good t from hx)]

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem part_bad {x : level D.π (s+t)} (hx : x.val ∉ Q.good t) :
    R.part α w s x = 0 :=
  by rw [part, indicator_of_notMem (show x ∉ Subtype.val ⁻¹' Q.good t from hx)]

theorem part_measurable (α : Form E X) (hw : Continuous w) (hs : Admissible t s) :
    Measurable (R.part α w s) := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  have hc : ContinuousOn H (Q.good t) := by
    intro x hx
    have hu := (ell_smooth hx.2.2).continuousAt.comp (Q.hol _ hx.1).continuousAt
    exact ((hu.add (Q.smooth _ hx.1).continuousAt).congr_of_eventuallyEq
      (((Q.good_open t).eventually_mem hx).mono (fun z hz => Q.eq z hz.1 hz.2.2))).continuousWithinAt
  have h : ContinuousOn (fun x : level D.π (s+t) =>
      w (R.inv x.val) * H x.val * Fibre.density D α (s+t) x)
      (Subtype.val ⁻¹' Q.good t) := by
    refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) (Fibre.continuous D α G).continuousOn
    · exact fun x hx => (hw.continuousAt.comp ((R.inv_hol hx).continuousAt.comp
        continuous_subtypeVal.continuousAt)).continuousWithinAt
    exact hc.comp continuous_subtypeVal.continuousOn (fun _ hh => hh)
  exact h.measurable_piecewise continuousOn_const
    ((Q.good_open t).preimage continuous_subtypeVal).measurableSet

variable {R c}

namespace Panel

variable (P : R.Panel c r α) (hs : Admissible t s) (he : c.scale s < r)
include hs he

omit [MeasurableSpace X] [BorelSpace X] in
theorem trace (hi : i ∈ c.labels) (hy : y ∈ P.domain s j i.1) :
    areaFactor P.V (R.sheet c hs i) y * R.part α w s (R.sheet c hs i y) =
      w (R.chartPoint c s i y) * H (R.f (R.chartPoint c s i y)) *
        P.J.coeff (c.sample s i.1 i.2 y) := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  have hg := P.germ hs he hi hy
  have h : (R.sheet c hs i y).val = R.f (R.chartPoint c s i y) := hg.eq_of_nhds
  rw [R.part_good (by rw [h]; exact P.good hs he hi hy), P.up hs he hi hy,
    mul_left_comm, (Fibre.represents D α G).disc (P.disc hs he hi hy)
      P.frame (P.frame_mem hs he hi hy), α.pull_congr hg, h]
  exact congrArg _ (P.J.sample hs.1 he (c.label_mem.mp hi) hy.1)

end Panel
end Model
end ArchimedeanHeightPairing.Horizontal
