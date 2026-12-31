module

public import ArchimedeanHeightPairing.Model.Branch
import Mathlib.Tactic

/-!
# The model tests recover the degree on an individual component

The proof also applies to positive integer powers of the cutoff.
This gives their L² normalization without a second choice of charts.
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

open ArchimedeanHeightPairing.FibreAnalysis.Spectral

variable {a b : A.Index → ℝ}

variable {z : A.Point} {d : ℕ}

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [T2Space Y]

theorem Flat.clipping (h : Flat a H z r) (h' : SectorData F (a ∘ A.label) H z r)
    (hF : ∀ y, DiscForm.SmoothAt B F y) (ha : ∀ j, a j = 0 ∨ a j = 1)
    (hw : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ) ∞ w)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Continuous (R.lifted (R.clipped H d) s))
    (hd : d ≠ 0) (m j : Bool) :
    Specializes (fun s => ∫ x in R.zone z.cross r j s,
      R.lifted (R.clipped H d) s x * mode m (w (R.up s x) * R.den s F x) ∂vol (D := D) (t := t) s)
      (A.portion F m (weighted w (a ∘ A.label)) (z.segment r)) := by
  obtain ⟨_, hf⟩ := h'.fits
  obtain ⟨J⟩ := h'.jet
  obtain ⟨q, k, hH⟩ := h.formula
  rw [portion_eq hF m (weighted_continuous hw.continuous
    (A.constants_smooth a).continuous) h'.axis]
  refine (hf.clipping hF J (h'.weight hw) hw.continuous hH (ha _) hc hd m j).congr
    EventuallyEq.rfl ?_
  rw [mul_left_comm, ← integral_const_mul]
  apply congrArg (fun t : ℝ => z.cross.m * t)
  apply setIntegral_congr_fun measurableSet_ball
  intro y hy
  dsimp only [weighted, Function.comp_apply]
  have hp : 0 ≤ a (A.label z) := by rcases ha (A.label z) with he|he <;> simp [he]
  rw [z.param_val (h'.axis.domain hy), h.label _ hy, ← mode_mul m hp]
  congr 1
  ring

theorem FlatData.clipping (h : FlatData F a H i r) (hw : A.Cutoff i r w)
    (hF : ∀ y, DiscForm.SmoothAt B F y) (ha : ∀ j, a j = 0 ∨ a j = 1)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Continuous (R.lifted (R.clipped H d) s))
    (hd : d ≠ 0) (m : Bool) :
    Specializes (fun s => ∫ x, R.lifted (R.clipped H d) s x * mode m (w (R.up s x) * R.den s F x)
      ∂vol (D := D) (t := t) s) (A.value F m (weighted w (a ∘ A.label))) := by
  have hp := h.left.clipping h.primary hF ha hw.smooth hc hd m false
  have hnz (s : ℂ) (x : level D.π (s+t))
      (hx : R.lifted (R.clipped H d) s x * mode m (w (R.up s x) * R.den s F x) ≠ 0) :
      w (R.up s x) ≠ 0 := by
    intro he
    cases m <;> simp [mode, he] at hx
  by_cases hn : (A.atCentre i).n = 0
  · rw [hw.single hn]
    exact hp.congr (Eventually.of_forall fun s => hw.one_zone hn (hnz s))
  rw [hw.pair hn h.primary.axis h.alternate.axis hF m (A.constants_smooth a).continuous]
  refine (hp.add (h.right.clipping h.alternate hF ha hw.smooth hc hd m true)).congr ?_
  obtain ⟨V, hV⟩ := h.alternate.fits
  filter_upwards [admissible_near R.inside, hc,
    (A.alternate i).cross.scale_rapid.tendsto.eventually (gt_mem_nhds hV.pos)] with s hs hc' he
  exact hw.two_zones hn hV hs he (hc'.mul ((mode_continuous m).comp
    ((hw.smooth.continuous.comp (R.up_continuous hs.1)).mul (R.den_continuous hs hF)))) (hnz s)

variable [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

theorem clipping_mode (L : A.Bridge (a ∘ A.label)) (hF : ∀ y, DiscForm.SmoothAt B F y)
    (ha : ∀ j, a j = 0 ∨ a j = 1) (hd : d ≠ 0) (m : Bool) :
    Specializes (fun s => ∫ x, R.lifted (R.clipped L.H d) s x * mode m (R.den s F x)
      ∂vol (D := D) (t := t) s) (A.value F m (a ∘ A.label)) := by
  have hv := A.constants_smooth a
  have hc := clip_continuous (lift_continuous L hv) d
  choose r hr using flat_data hF L
  let U (i : level R.π 0) := A.window i (r i)
  obtain ⟨S⟩ := Partition.exists_near B A.compact (U := U)
    (fun i => window_mem (hr i).primary.axis (hr i).alternate.axis)
  refine (Specializes.sum (Finset.univ : Finset S.centres)
    (fun i s => ∫ x, R.lifted (R.clipped L.H d) s x * mode m (S.χ i (R.up s x) * R.den s F x)
      ∂vol (D := D) (t := t) s)
    (fun i => A.value F m (weighted (S.χ i) (a ∘ A.label))) ?_).congr
      ?_ (sum_value S m hF hv.continuous)
  · intro i _
    exact (hr i.val).clipping ⟨S.smooth i, S.nonneg i, S.support i⟩ hF ha hc hd m
  filter_upwards [admissible_near R.inside, sum_up S, hc] with s hs h hc'
  have hi (i : S.centres) (_ : i ∈ Finset.univ) : Integrable
      (fun x => R.lifted (R.clipped L.H d) s x * mode m (S.χ i (R.up s x) * R.den s F x))
      (vol (D := D) (t := t) s) :=
    Resolution.integrable hs (hc'.mul ((mode_continuous m).comp
      (((S.smooth i).continuous.comp (R.up_continuous hs.1)).mul (R.den_continuous hs hF))))
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp_rw [mode_mul _ (S.nonneg _ _), ← Finset.mul_sum, ← Finset.sum_mul, h, one_mul]

theorem clipping (L : A.Bridge (a ∘ A.label)) (hF : ∀ y, DiscForm.SmoothAt B F y)
    (ha : ∀ j, a j = 0 ∨ a j = 1) (hd : d ≠ 0) :
    Specializes (R.integral F (R.clipped L.H d)) (A.total fun i => a i * A.deg F i) := by
  rw [← A.value_const]
  exact clipping_mode L hF ha hd false

end Branches
end ArchimedeanHeightPairing
