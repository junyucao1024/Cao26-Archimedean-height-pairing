module

public import ArchimedeanHeightPairing.Asymptotic.LogArea
import Mathlib.Tactic

/-!
# The integral on one normalized branch

Even at a self-intersection the two discs are disjoint upstairs. A
disc is integrated on its own connected component with its full
multiplicity. We keep the sign and absolute-value cases together.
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

namespace Point

@[expose] def segment (z : A.Point) (r : ℝ) := z.param '' ball (0 : ℂ) r

structure Radius (z : A.Point) (r : ℝ) : Prop where
  pos : 0 < r
  domain : ball (0 : ℂ) r ⊆ z.domain
  target : ball (0 : ℂ) r ⊆ (Curve.chart (A.onPart z)).target
  param : ∀ w ∈ ball (0 : ℂ) r,
    ((Curve.chart (A.onPart z)).symm w).val = z.param w
  germ : ∀ w ∈ ball (0 : ℂ) r,
    A.loc _ ∘ (Curve.chart (A.onPart z)).symm =ᶠ[𝓝 w] z.cross.left

theorem radius_near (z : A.Point) : ∀ᶠ r in 𝓝[>] (0 : ℝ), z.Radius r := by
  have ht := Curve.target (A.onPart z)
  rw [centre_zero] at ht
  have hu := (z.domain_open.eventually_mem z.zero).and <|
    (((Curve.chart (A.onPart z)).open_target.eventually_mem ht).and <|
      ((part_chart (A.onPart z)).and (loc_chart (A.onPart z)).eventuallyEq_nhds))
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff.mp hu
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hR)] with r hr h'
  have hs := fun {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) => h ((mem_ball.mp hw).trans h')
  exact ⟨hr, fun _ hw => (hs hw).1, fun _ hw => (hs hw).2.1, fun _ hw => (hs hw).2.2.1,
    fun _ hw => (hs hw).2.2.2⟩

namespace Radius

variable (h : z.Radius r)
include h

theorem subset : z.segment r ⊆ z.patch := image_mono h.domain

theorem centre : z ∈ z.segment r := ⟨0, mem_ball_self h.pos, z.param_zero⟩

theorem isOpen : IsOpen (z.segment r) := by
  have he : z.segment r = z.localChart.symm '' ball (0 : ℂ) r := rfl
  rw [he]
  exact z.localChart.isOpen_image_symm_of_subset_target isOpen_ball h.domain

theorem label {p : A.Point} (hp : p ∈ z.segment r) : A.label p = A.label z := by
  obtain ⟨w, hw, rfl⟩ := hp
  rw [← h.param w hw]
  exact ((Curve.chart (A.onPart z)).symm w).property

theorem preimage : (Subtype.val : A.part (A.label z) → A.Point) ⁻¹' z.segment r =
    (Curve.chart (A.onPart z)).symm '' ball (0 : ℂ) r := by
  ext u
  constructor
  · rintro ⟨w, hw, he⟩
    exact ⟨w, hw, Subtype.ext ((h.param w hw).trans he)⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, (h.param w hw).symm⟩

end Radius
end Point

variable (A) [T2Space Y]

@[expose] def integrand (F : DiscForm Y) (a : Bool) (u : A.Point → ℝ) (i : A.Index)
    (p : A.part i) := mode a (u p.val * A.density F i p)

@[expose] def value (F : DiscForm Y) (a : Bool) (u : A.Point → ℝ) :=
  A.total fun i => ∫ p, A.integrand F a u i p ∂(A.metric i).volume

@[expose] def portion (F : DiscForm Y) (a : Bool) (u : A.Point → ℝ) (U : Set A.Point) :=
  A.total fun i => ∫ p in Subtype.val ⁻¹' U, A.integrand F a u i p ∂(A.metric i).volume

theorem value_const (F : DiscForm Y) (b : A.Index → ℝ) :
    A.value F false (b ∘ A.label) = A.total fun i => b i * A.deg F i := by
  apply congrArg A.total
  funext i
  have he : A.integrand F false (b ∘ A.label) i = fun p => b i * A.density F i p :=
    funext fun p => congrArg (fun j => b j * A.density F i p) (A.mem_part.mp p.property)
  rw [he, integral_const_mul]
  rfl

theorem value_one (F : DiscForm Y) :
    A.value F false (fun _ => 1) = A.total (A.deg F) := by
  simpa only [Function.comp_def, one_mul] using A.value_const F (fun _ => 1)

variable {A} {F : DiscForm Y} {a : Bool} {u : A.Point → ℝ}

theorem integrand_continuous (hF : ∀ y, DiscForm.SmoothAt B F y) (a : Bool)
    (hu : Continuous u) (i : A.Index) : Continuous (A.integrand F a u i) :=
  (mode_continuous a).comp ((hu.comp continuous_subtypeVal).mul
    (A.regular_density (fun y _ => (hF y).toRegularAt) i).continuous)

theorem integrand_integrable (hF : ∀ y, DiscForm.SmoothAt B F y) (a : Bool)
    (hu : Continuous u) (i : A.Index) :
    Integrable (A.integrand F a u i) (A.metric i).volume :=
  (integrand_continuous hF a hu i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem portion_eq (hF : ∀ y, DiscForm.SmoothAt B F y) (a : Bool) (hu : Continuous u)
    (h : z.Radius r) :
    A.portion F a u (z.segment r) = z.cross.m *
      ∫ w in ball (0 : ℂ) r, mode a (u (z.param w) * F z.cross.left w) := by
  classical
  rw [portion, total, Finset.sum_eq_single (A.label z)]
  · rw [A.mult_eq, h.preimage, Curve.chart_integral _ _ isOpen_ball h.target
      (integrand_continuous hF a hu _)]
    apply congrArg (fun t : ℝ => z.cross.m * t)
    apply setIntegral_congr_fun measurableSet_ball
    intro w hw
    have ht := h.target hw
    have hc := Curve.coefficient_change (A.metric _) (part_regular
      (fun y _ => (hF y).toRegularAt) _) ht
    dsimp only [DiscForm.pull] at hc
    dsimp only [integrand, density]
    rw [← mode_mul _ (Curve.area_pos _ ht).le, mul_left_comm, hc, h.param w hw,
      (hF _).congr rfl (h.germ w hw)]
  · intro i _ hi
    have he : (Subtype.val : A.part i → A.Point) ⁻¹' z.segment r = ∅ :=
      eq_empty_of_forall_notMem fun p hp => hi ((A.mem_part.mp p.property).symm.trans (h.label hp))
    rw [he, setIntegral_empty, mul_zero]
  · simp

end Branches
end ArchimedeanHeightPairing
