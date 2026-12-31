module

public import ArchimedeanHeightPairing.Asymptotic.Presentation
import Mathlib.Tactic

/-!
# Local specialization, including self-intersections
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.LocalGeometry.Snc Resolution

namespace Branches

variable {R : Resolution B Y D t} {A : Branches B R.π} {i : level R.π 0}
    {v : A.Point → ℝ} {r : ℝ} {F : DiscForm Y} {H p q w : Y → ℝ}

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [T2Space Y]

namespace SectorData

variable {z : A.Point} (h : SectorData F v H z r)
include h

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [T2Space Y] in
theorem weight (hw : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ) ∞ w) : z.cross.Weight r w :=
  fun x hx => ((hw _).comp x (hol_smooth (z.cross.param (h.fits.choose_spec.target hx)))).contDiffAt

theorem ordinary (hF : ∀ y, DiscForm.SmoothAt B F y)
    (hw : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ) ∞ w) (a j : Bool) :
    Holder.Value (fun s => ∫ x in R.zone z.cross r j s,
      mode a (w (R.up s x) * R.den s F x) ∂vol (D := D) (t := t) s)
      (A.portion F a (weighted w (fun _ => 1)) (z.segment r)) := by
  obtain ⟨_, hf⟩ := h.fits
  obtain ⟨J⟩ := h.jet
  rw [portion_eq hF a (weighted_continuous hw.continuous continuous_const) h.axis]
  have e : (fun y => mode a (weighted w (fun _ => 1) (z.param y) * F z.cross.left y)) =ᵐ[
      volume.restrict (ball (0 : ℂ) r)]
      fun y => mode a (w (z.cross.left y) * F z.cross.left y) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [weighted, mul_one, z.param_val (h.axis.domain hy)]
  rw [integral_congr_ae e]
  exact hf.ordinary hF J hw.continuous (h.weight hw) a j

theorem logarithmic (hF : ∀ y, DiscForm.SmoothAt B F y)
    (hw : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ) ∞ w) (hv : Continuous v)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Continuous (R.lifted H s)) (j : Bool) :
    Holder.Expansion (fun s => ∫ x in R.zone z.cross r j s,
      w (R.up s x) * R.lifted H s x * R.den s F x ∂vol (D := D) (t := t) s)
      (A.portion F false (weighted w v) (z.segment r)) := by
  obtain ⟨_, hf⟩ := h.fits
  obtain ⟨J⟩ := h.jet
  obtain ⟨p, q, k, hH, he⟩ := h.rep.exists_formula
  rw [portion_eq hF false (weighted_continuous hw.continuous hv) h.axis]
  refine (hf.logarithmic hF J (h.weight hw) hH hw.continuous hc j).congr
    EventuallyEq.rfl ?_
  apply congrArg (fun t : ℝ => z.cross.m * t)
  apply setIntegral_congr_fun measurableSet_ball
  intro y hy
  dsimp only
  rw [he y hy, weighted, z.param_val (h.axis.domain hy)]
  rfl

end SectorData

namespace Cutoff

variable (hw : A.Cutoff i r w)
include hw

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [BorelSpace X] [T2Space Y] in
theorem one_zone (hn : (A.atCentre i).n = 0) {f : level D.π (s+t) → ℝ}
    (hf : ∀ x, f x ≠ 0 → w (R.up s x) ≠ 0) :
    (∫ x in R.zone (A.primary i).cross r false s, f x ∂vol (D := D) (t := t) s) =
      ∫ x, f x ∂vol (D := D) (t := t) s := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  by_contra h
  have hu := hw.mem (hf x h)
  exact hx ⟨hu.1, hu.2.1, Or.inl hn⟩

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [T2Space Y] in
theorem zones (hn : (A.atCentre i).n ≠ 0) {x : level D.π (s+t)}
    (hx : w (R.up s x) ≠ 0) : x ∈ R.zone (A.primary i).cross r false s ∪
      R.zone (A.alternate i).cross r true s := by
  have hu := hw.mem hx
  rw [primary_cross, alternate_cross _ _ hn]
  rcases le_or_gt ‖((A.atCentre i).e (R.up s x)).1‖ ‖((A.atCentre i).e (R.up s x)).2‖ with h|h
  · exact Or.inl ⟨hu.1, hu.2.1, Or.inr h⟩
  · exact Or.inr ⟨hu.1, Cross.plane_ball.mpr (Cross.plane_ball.mp hu.2.1).symm, Or.inr h⟩

omit [T2Space Y] in
theorem two_zones (hn : (A.atCentre i).n ≠ 0) {V : Frame X}
    (h : R.Fits (A.alternate i).cross r V) (hs : Admissible t s)
    (he : (A.alternate i).cross.scale s < r) {f : level D.π (s+t) → ℝ}
    (hc : Continuous f) (hf : ∀ x, f x ≠ 0 → w (R.up s x) ≠ 0) :
    (∫ x in R.zone (A.primary i).cross r false s, f x ∂vol (D := D) (t := t) s) +
    (∫ x in R.zone (A.alternate i).cross r true s, f x ∂vol (D := D) (t := t) s) =
      ∫ x, f x ∂vol (D := D) (t := t) s := by
  have hd : Disjoint (R.zone (A.primary i).cross r false s)
      (R.zone (A.alternate i).cross r true s) := by
    rw [primary_cross, alternate_cross _ _ hn]
    apply disjoint_left.mpr
    intro x h₁ h₂
    exact not_lt_of_ge (show ‖((A.atCentre i).e (R.up s x)).1‖ ≤
      ‖((A.atCentre i).e (R.up s x)).2‖ from h₁.2.2.resolve_left hn)
        (h₂.2.2.resolve_left (A.atCentre i).pos.ne')
  have hI := Resolution.integrable hs hc
  rw [← setIntegral_union hd (h.measurable hs he true) hI.integrableOn hI.integrableOn]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  exact not_ne_iff.mp fun h' => hx (hw.zones hn (hf x h'))

end Cutoff

namespace LocalData

variable (h : LocalData F v H i r) (hw : A.Cutoff i r w)
include h hw

theorem ordinary (hF : ∀ y, DiscForm.SmoothAt B F y) (a : Bool) :
    Holder.Value (fun s => ∫ x, mode a (w (R.up s x) * R.den s F x) ∂vol (D := D) (t := t) s)
      (A.value F a (weighted w (fun _ => 1))) := by
  have hp := h.primary.ordinary hF hw.smooth a false
  have hnz (s : ℂ) (x : level D.π (s+t)) (hx : mode a (w (R.up s x) * R.den s F x) ≠ 0) :
      w (R.up s x) ≠ 0 := by
    intro he
    cases a <;> simp [he, mode] at hx
  by_cases hn : (A.atCentre i).n = 0
  · rw [hw.single hn]
    exact hp.congr (Eventually.of_forall fun s => hw.one_zone hn (hnz s))
  rw [hw.pair hn h.primary.axis h.alternate.axis hF a continuous_const]
  refine (hp.add (h.alternate.ordinary hF hw.smooth a true)).congr ?_
  obtain ⟨V, hV⟩ := h.alternate.fits
  filter_upwards [admissible_near R.inside,
    (A.alternate i).cross.scale_rapid.tendsto.eventually (gt_mem_nhds hV.pos)] with s hs he
  exact hw.two_zones hn hV hs he ((mode_continuous a).comp
    ((hw.smooth.continuous.comp (R.up_continuous hs.1)).mul (R.den_continuous hs hF))) (hnz s)

theorem logarithmic (hF : ∀ y, DiscForm.SmoothAt B F y) (hv : Continuous v)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Continuous (R.lifted H s)) :
    Holder.Expansion (fun s => ∫ x, w (R.up s x) * R.lifted H s x * R.den s F x
      ∂vol (D := D) (t := t) s)
      (A.value F false (weighted w v)) := by
  have hp := h.primary.logarithmic hF hw.smooth hv hc false
  have hnz (s : ℂ) (x : level D.π (s+t))
      (hx : w (R.up s x) * R.lifted H s x * R.den s F x ≠ 0) : w (R.up s x) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  by_cases hn : (A.atCentre i).n = 0
  · rw [hw.single hn]
    exact hp.congr (Eventually.of_forall fun s => hw.one_zone hn (hnz s))
  rw [hw.pair hn h.primary.axis h.alternate.axis hF false hv]
  refine (hp.add (h.alternate.logarithmic hF hw.smooth hv hc true)).congr ?_
  obtain ⟨V, hV⟩ := h.alternate.fits
  filter_upwards [admissible_near R.inside, hc,
    (A.alternate i).cross.scale_rapid.tendsto.eventually (gt_mem_nhds hV.pos)] with s hs hc' he
  exact hw.two_zones hn hV hs he (((hw.smooth.continuous.comp (R.up_continuous hs.1)).mul
    hc').mul (R.den_continuous hs hF)) (hnz s)

end LocalData
end Branches
end ArchimedeanHeightPairing
