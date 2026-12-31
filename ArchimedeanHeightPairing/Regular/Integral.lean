module

public import ArchimedeanHeightPairing.Regular.Error
import Mathlib.Tactic

/-!
# Continuity of ordinary integrals over regular levels

Localize the integrand on the total space. Each local integral becomes
an integral over a fixed compact ball in the second coordinate of a
submersion chart. This identifies the limit with the actual integral
on the reference level.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Regular

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s t : ℂ} {V : Frame X} {α β : Form E X}
    {a b u : level D.π s → ℝ} {p : X → ℝ}

structure Patch (D : Degeneration E X 1) (s : ℂ) where
  C : Box E D.π 1
  V : Frame X
  frame : V ∈ D.frames
  z : Line
  r : ℝ
  pos : 0 < r
  valid : ∀ w ∈ closedBall (s, z) r, w ∈ C.chart.target ∧ C.chart.symm w ∈ V.domain

namespace Patch

variable (P : Patch D s)

@[expose] def window : Set X := P.C.chart.source ∩ P.C.coord ⁻¹' ball P.z P.r

@[expose] def K := closedBall P.z P.r

theorem exists_window (hs : s ≠ 0) (x : level D.π s) : ∃ P : Patch D s, P.window ∈ 𝓝 x.val := by
  obtain ⟨C, hc⟩ := D.regular x.val ((show D.π x.val = s from x.property).trans_ne hs)
  obtain ⟨V, hv, hx⟩ := D.kahler.cover x.val
  have hh := C.chart.map_source hc
  have hm : C.chart.symm (C.chart x.val) ∈ V.domain := by rwa [C.chart.left_inv hc]
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem
    (C.chart.open_target.mem_nhds hh) ((C.chart.continuousAt_symm hh) (V.isOpen.mem_nhds hm)))
  rw [← C.at_level hc x.property] at h
  refine ⟨⟨C, V, hv, C.coord x.val, r, hr, fun _ hw => h hw⟩, ?_⟩
  exact inter_mem (C.chart.open_source.mem_nhds hc)
    ((C.analytic_coord hc).continuousAt (ball_mem_nhds _ hr))

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem mem {y : Line} (ht : t ∈ closedBall s P.r) (hy : y ∈ P.K) :
    y ∈ P.C.domain t ∧ P.C.point t y ∈ P.V.domain :=
  P.valid (t, y) (by rw [← closedBall_prod_same]; exact ⟨ht, hy⟩)

@[expose] def sample (p : X → ℝ) (α : Form E X) (w : ProductSpace) :=
  p (P.C.chart.symm w) * formValue P.C α w

@[expose] def average (p : X → ℝ) (α : Form E X) (t : ℂ) :=
  ∫ y in P.K, P.sample p α (t, y)

theorem sample_continuous (hp : Continuous p) (α : Form E X) {w : ProductSpace}
    (hw : w ∈ closedBall (s, P.z) P.r) : ContinuousAt (P.sample p α) w :=
  (hp.continuousAt.comp (P.C.chart.continuousAt_symm (P.valid w hw).1)).mul
    (form_continuous P.C α (P.valid w hw).1)

theorem continuous (hp : Continuous p) (α : Form E X) : ContinuousAt (P.average p α) s := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (s, P.z) P.r).exists_bound_of_continuousOn
    (fun _ hw => (P.sample_continuous hp α hw).continuousWithinAt)
  have hm := closedBall_mem_nhds s P.pos
  have hx (t : ℂ) (ht : t ∈ closedBall s P.r) (y : Line) (hy : y ∈ P.K) :
      (t, y) ∈ closedBall (s, P.z) P.r := by
    rw [← closedBall_prod_same]; exact ⟨ht, hy⟩
  have hk : MeasurableSet P.K := measurableSet_closedBall
  apply continuousAt_of_dominated (bound := fun _ => C)
  · filter_upwards [hm] with t ht
    exact ContinuousOn.aestronglyMeasurable (fun y hy => ((P.sample_continuous hp α
      (hx t ht y hy)).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt) hk
  · filter_upwards [hm] with t ht
    exact (ae_restrict_mem hk).mono fun y hy => hC _ (hx t ht y hy)
  · exact integrableOn_const (measure_closedBall_lt_top.ne)
  · filter_upwards [ae_restrict_mem hk] with y hy
    exact (P.sample_continuous hp α (hx s (mem_closedBall_self P.pos.le) y hy)).comp (f := fun t => (t, y))
      (continuousAt_id.prodMk continuousAt_const)

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem compute (hp : Continuous p) (hsupp : ∀ x, p x ≠ 0 → x ∈ P.window)
    (ht : t ∈ closedBall s P.r) (G : MetricFibre D t)
    {a : level D.π t → ℝ} (ha : IsDensity α D t a) :
    P.average p α t = ∫ x, p x.val * a x ∂G.volume := by
  let := G.atlas
  let := G.manifold
  let := G.connected
  have hk : MeasurableSet P.K := measurableSet_closedBall
  have hsub : P.K ⊆ P.C.domain t := fun _ hy => (P.mem ht hy).1
  have hq (y : Line) (hy : y ∈ P.K) := P.C.param (hsub hy)
  have hv (y : Line) (hy : y ∈ P.K) : (P.C.lift t y).val ∈ P.V.domain := by
    rw [P.C.lift_val (hsub hy)]; exact (P.mem ht hy).2
  have he := (patch_integral G hk hq ((P.C.lift_injective t).mono hsub) P.frame hv
    ((hp.comp continuous_subtypeVal).mul (ha.smooth G).continuous)).2
  have hzero (x : level D.π t) (hx : x ∉ P.C.lift t '' P.K) :
      p x.val * a x = 0 := by
    by_contra hn
    have hh := hsupp x.val (left_ne_zero_of_mul hn)
    exact hx ⟨P.C.coord x.val, ball_subset_closedBall hh.2, (P.C.slice t).left_inv hh.1⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := (p ∘ (Subtype.val : level D.π t → X)) * a) hzero] at he
  refine Eq.trans ?_ he.symm
  apply setIntegral_congr_fun hk
  intro y hy
  simp only [sample, Pi.mul_apply, Function.comp_apply, weight]
  have hrep := ha _ _ (hq y hy) _ P.frame (hv y hy) axis
  rw [Nat.cast_ofNat] at hrep
  rw [mul_left_comm, mul_comm _ (a _), ← hrep,
    form_slice P.C (hsub hy), P.C.lift_val (hsub hy)]
  rfl

end Patch
variable [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem continuous_integral (hs : s ≠ 0) (ht : ‖s‖ < 1) (D : Degeneration E X 1)
    (α : Form E X) (hp : Continuous p) :
    ∃ I : ℂ → ℝ, ContinuousAt I s ∧ ∀ᶠ t in 𝓝 s, ∀ (G : MetricFibre D t) a, IsDensity α D t a →
      I t = ∫ x, p x.val * a x ∂G.volume := by
  let := finite D
  choose C hC using Patch.exists_window (D := D) hs
  obtain ⟨P⟩ := Partition.exists_near E (D.compact ht) hC
  let q (i : P.centres) (x : X) := P.χ i x * p x
  have hq (i : P.centres) : Continuous (q i) := (P.smooth i).continuous.mul hp
  have hU (i : P.centres) (x : X) (hx : q i x ≠ 0) : x ∈ (C i.val).window :=
    P.support i (subset_tsupport _ (left_ne_zero_of_mul hx))
  have h₁ : ∀ᶠ t in 𝓝 s, ∀ i : P.centres, t ∈ closedBall s (C i.val).r :=
    eventually_all.mpr fun i => closedBall_mem_nhds _ (C i.val).pos
  have h₂ := D.eventually_in (U := interior {x | ∑ i, P.χ i x = 1}) ht isOpen_interior
    (fun x hx => mem_interior_iff_mem_nhds.mpr (P.sum _ hx))
  refine ⟨fun t => ∑ i, (C i.val).average (q i) α t, ?_, ?_⟩
  · exact tendsto_finsetSum _ fun i _ => ((C i.val).continuous (hq i) α).tendsto
  filter_upwards [h₁, h₂] with t h h' G a ha
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hi (i : P.centres) (_ : i ∈ Finset.univ) :
      Integrable (fun x : level D.π t => q i x.val * a x) G.volume :=
    Poisson.integrable G.g (((hq i).comp continuous_subtypeVal).mul (ha.smooth G).continuous)
  simp_rw [fun i => (C i.val).compute (hq i) (hU i) (h i) G ha]
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have he : ∑ i, P.χ i x.val = 1 := interior_subset (h' x.property)
  simp only [q, ← Finset.sum_mul, he, one_mul]

end ArchimedeanHeightPairing.Regular
