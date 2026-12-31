module

public import ArchimedeanHeightPairing.Asymptotic.Patch
public import ArchimedeanHeightPairing.Holder.Sector
import Mathlib.Tactic

/-!
# Integrals in one sector

The area factor of the original metric cancels the denominator in
the trace of a form. This holds also for its absolute value, because
the area factor is strictly positive on every sheet.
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

namespace Resolution

open ArchimedeanHeightPairing.Cross ArchimedeanHeightPairing.LocalGeometry.Snc

variable {R : Resolution B Y D t} {c : Cross B R.π} {r : ℝ} {j d : Bool}
    {b y : ℂ} {i : Bool × ℂ} {V : Frame X}

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem integrable (hs : Admissible t s) {f : level D.π (s+t) → ℝ}
    (hf : Continuous f) : Integrable f (vol (D := D) (t := t) s) := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.compact
  let := G.atlas
  let := G.manifold
  rw [vol_eq hs G]
  change Integrable f G.g.volume
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

namespace Fits

variable (h : R.Fits c r V) (hs : Admissible t s) (he : c.scale s < r)
include h hs he

theorem area {f : level D.π (s+t) → ℝ} (hf : Continuous f) (j : Bool)
    (T : Bool × ℂ → ℂ → ℝ)
    (hT : ∀ i ∈ c.labels, ∀ y ∈ c.domain r j s i.1,
      areaFactor V (R.sheetDisc c hs i) y * f (R.sheetDisc c hs i y) = T i y) :
    MeasurableSet (R.zone c r j s) ∧
      (∫ x in R.zone c r j s, f x ∂vol (D := D) (t := t) s) =
      ∑ i ∈ c.labels, ∫ y in c.domain r j s i.1, T i y := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  have hi (i : Bool × ℂ) (hi : i ∈ c.labels) :=
    disc_integral G (c.domain_measurable r j s i.1) (fun _ hy => h.disc hs he hi hy)
      (fun _ hy _ hz e => (h.separate hs he hi hi hy hz e).2) h.frame
      (fun _ hy => h.frame_mem hs he hi hy) hf (hT i hi)
  rw [h.union hs he j, vol_eq hs G]
  refine ⟨MeasurableSet.biUnion (Finset.countable_toSet _) (fun i h' => (hi i h').1), ?_⟩
  have hf' := integrable hs hf
  rw [vol_eq hs G] at hf'
  rw [integral_biUnion_finset c.labels (fun i h' => (hi i h').1) _ (fun _ _ => hf'.integrableOn)]
  · exact Finset.sum_congr rfl fun i h' => (hi i h').2.2
  · intro i hi k hk hne
    apply disjoint_left.mpr
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, e⟩
    exact hne (h.separate hs he hi hk hy hz e.symm).1

theorem measurable (j : Bool) : MeasurableSet (R.zone c r j s) :=
  (h.area hs he (continuous_const (y := (0 : ℝ))) j (fun _ _ => 0)
    fun _ _ _ _ => mul_zero _).1

variable {F : DiscForm Y}

omit [MeasurableSpace X] [BorelSpace X] in
theorem trace (hF : ∀ y, DiscForm.SmoothAt B F y) (J : c.Jet F r) (hi : i ∈ c.labels)
    (hy : y ∈ c.domain r j s i.1) :
    areaFactor V (R.sheetDisc c hs i) y * R.den s F (R.sheetDisc c hs i y) =
      J.coeff (c.sample s i.1 i.2 y) := by
  rw [R.traces hs hF _ _ (h.disc hs he hi hy) V h.frame (h.frame_mem hs he hi hy),
    (hF _).congr rfl (h.germ hs he hi hy), J.sample hs.1 he (c.label_mem.mp hi) hy]

end Fits

end Resolution

/-- Use either the signed coefficient or its absolute value. -/
@[expose] def mode (a : Bool) (u : ℝ) := if a then |u| else u

theorem mode_continuous (a : Bool) : Continuous (mode a) := by
  cases a
  · exact continuous_id
  · exact continuous_id.abs

theorem mode_mul (a : Bool) {u : ℝ} (hu : 0 ≤ u) (w : ℝ) :
    mode a (u * w) = u * mode a w := by cases a <;> simp [mode, abs_mul, abs_of_nonneg hu]

namespace Resolution

open ArchimedeanHeightPairing.Cross ArchimedeanHeightPairing.LocalGeometry.Snc

variable {R : Resolution B Y D t} {c : Cross B R.π} {r : ℝ} {V : Frame X}
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem Fits.ordinary (h : R.Fits c r V) {F : DiscForm Y}
    (hF : ∀ y, DiscForm.SmoothAt B F y) (J : c.Jet F r)
    {w : Y → ℝ} (hw : Continuous w) (hw' : c.Weight r w) (a j : Bool) :
    Holder.Value (fun s => ∫ x in R.zone c r j s, mode a (w (R.up s x) * R.den s F x)
      ∂vol (D := D) (t := t) s) (c.m * ∫ y in ball (0 : ℂ) r, mode a (w (c.left y) * F c.left y)) := by
  let P := mode a ∘ c.jetWeight w J.coeff
  have H : c.Controlled r P := by
    unfold P
    cases a
    · exact J.controlled hw'
    · exact (J.controlled hw').abs
  have hh : c.limitSum r P (fun _ => 1) =
      c.m * ∫ y in ball (0 : ℂ) r, mode a (w (c.left y) * F c.left y) := by
    apply congrArg (fun z : ℝ => c.m * z)
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    simp only [J.axis hy, mul_one]
    rfl
  refine (H.holder h.pos h.small plain j).congr ?_ hh
  filter_upwards [admissible_near R.inside,
    c.scale_rapid.tendsto.eventually (gt_mem_nhds h.pos)] with s hs he
  symm
  refine (h.area hs he ((mode_continuous a).comp
    ((hw.comp (R.up_continuous hs.1)).mul (R.den_continuous hs hF))) j
    (fun i y => P (c.sample s i.1 i.2 y) * 1) ?_).2
  intro i hi y hy
  have hp := (area_positive (h.disc hs he hi hy) h.frame (h.frame_mem hs he hi hy)).le
  change _ * mode a (w (R.up s _) * _) = _
  rw [← mode_mul a hp, mul_left_comm, h.trace hs he hF J hi hy, h.up hs he hi hy, mul_one]
  rfl

end Resolution
end ArchimedeanHeightPairing
