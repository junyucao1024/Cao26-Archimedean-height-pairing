module

public import ArchimedeanHeightPairing.Asymptotic.Sum
public import ArchimedeanHeightPairing.Surface.Family
import Mathlib.Tactic

/-!
# The sector as a subset of the original smooth fibre

Lift each sheet as a disc on the original surface. The inverse to a
sheet is the second coordinate of the chart on the modification. All
identities are proved as germs, also at the boundaries of the sectors.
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

variable (R : Resolution B Y D t) (c : Cross B R.π) {r : ℝ} {j d : Bool}
    {b y : ℂ} {i : Bool × ℂ} {V : Frame X}

@[expose] def zone (r : ℝ) (j : Bool) (s : ℂ) : Set (level D.π (s+t)) :=
  {x | R.up s x ∈ c.e.source ∧ c.e (R.up s x) ∈ c.sector r j}

structure Fits (r : ℝ) (V : Frame X) : Prop where
  pos : 0 < r
  small : r ≤ 1
  target : closedBall (0 : Plane) r ⊆ c.e.target
  frame : V ∈ D.frames
  inside : ∀ z ∈ closedBall (0 : Plane) r, R.f (c.e.symm z) ∈ V.domain

theorem fits_near (hv : V ∈ D.frames) (hx : R.f c.centre ∈ V.domain) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), R.Fits c r V := by
  have h := ((R.hol c.centre).comp (f := c.e.symm) 0 (c.param c.zero)).continuousAt.eventually
    (V.isOpen.eventually_mem hx)
  obtain ⟨u, hu, hh⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem c.target h)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hu),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with r hr h₁ h₂
  have he := (closedBall_subset_closedBall h₁.le).trans hh
  exact ⟨hr, h₂.le, fun _ hz => (he hz).1, hv, fun _ hz => (he hz).2⟩

@[expose] def point (hs : Admissible t s) (y : Y) : level D.π (s+t) := by
  classical
  let := D.connected_space hs.2.2
  exact if h : R.π y = s then ⟨R.f y, R.fibre.mp h⟩ else Classical.arbitrary _

theorem point_val (hs : Admissible t s) {u : Y} (hu : R.π u = s) :
    (R.point hs u).val = R.f u := by simp [point, hu]

theorem point_up (hs : Admissible t s) {u : Y} (hu : R.π u = s) :
    R.up s (R.point hs u) = u := by
  rw [up, R.point_val hs hu, R.inv_apply (hu.trans_ne hs.1)]

@[expose] def sheetDisc (hs : Admissible t s) (i : Bool × ℂ) :=
  R.point hs ∘ c.e.symm ∘ c.graph s i.1 i.2

theorem sheet_base (hi : i ∈ c.labels)
    (ht : c.graph s i.1 i.2 y ∈ c.e.target) (hy : c.n = 0 ∨ y ≠ 0) :
    R.π (c.e.symm (c.graph s i.1 i.2 y)) = s := by
  rw [c.formula _ ht, graph, mul_assoc, c.sheet_pow _ _ (c.label_mem.mp hi) hy,
    mul_div_cancel₀ _ c.unit]

variable {R c}

namespace Fits

variable (h : R.Fits c r V) (hs : Admissible t s) (he : c.scale s < r)
include h he hs

theorem mem (hi : i ∈ c.labels) (hy : y ∈ c.domain r j s i.1) :
    c.graph s i.1 i.2 y ∈ c.e.target :=
  h.target (ball_subset_closedBall (c.graph_mem hs.1 he (c.label_mem.mp hi) hy).1)

theorem germ (hi : i ∈ c.labels) (hy : y ∈ c.domain r j s i.1) :
    R.up s ∘ R.sheetDisc c hs i =ᶠ[𝓝 y] c.e.symm ∘ c.graph s i.1 i.2 := by
  have huv : ∀ᶠ z in 𝓝 y, c.n = 0 ∨ z ≠ 0 := by
    rcases c.valid hy with hn|hn
    · exact Eventually.of_forall fun _ => Or.inl hn
    · exact (isOpen_ne.eventually_mem hn).mono fun _ hz => Or.inr hz
  filter_upwards [huv, (c.graph_hol s i.2 hy).continuousAt.eventually
    (c.e.open_target.eventually_mem (h.mem hs he hi hy))] with w hw hw'
  exact R.point_up hs (R.sheet_base c hi hw' hw)

theorem up (hi : i ∈ c.labels) (hy : y ∈ c.domain r j s i.1) :
    R.up s (R.sheetDisc c hs i y) = c.e.symm (c.graph s i.1 i.2 y) :=
  (h.germ hs he hi hy).eq_of_nhds

theorem coordinates (hi : i ∈ c.labels) (hy : y ∈ c.domain r j s i.1) :
    c.e (R.up s (R.sheetDisc c hs i y)) = c.graph s i.1 i.2 y := by
  rw [h.up hs he hi hy, c.e.right_inv (h.mem hs he hi hy)]

theorem disc (hi : i ∈ c.labels) (hy : y ∈ c.domain r j s i.1) :
    Disc E (R.sheetDisc c hs i) y := by
  have ht := h.mem hs he hi hy
  apply R.down_disc hs.1 ((c.param ht).comp _ (c.graph_hol s i.2 hy).contMDiffAt)
  · refine ⟨Prod.snd ∘ c.e, contDiffAt_snd.contMDiffAt.comp _ (c.chart (c.e.map_target ht)), ?_⟩
    filter_upwards [(c.graph_hol s i.2 hy).continuousAt.eventually
      (c.e.open_target.eventually_mem ht)] with z hz
    exact congrArg Prod.snd (c.e.right_inv hz)
  · rw [← R.up_comp hs.1]
    exact (h.germ hs he hi hy).fun_comp _

theorem frame_mem (hi : i ∈ c.labels) (hy : y ∈ c.domain r j s i.1) :
    (R.sheetDisc c hs i y).val ∈ V.domain := by
  rw [← R.up_val hs.1, h.up hs he hi hy]
  exact h.inside _ (ball_subset_closedBall (c.graph_mem hs.1 he (c.label_mem.mp hi) hy).1)

theorem separate (hi : i ∈ c.labels) {k : Bool × ℂ} (hk : k ∈ c.labels)
    {z : ℂ} (hy : y ∈ c.domain r j s i.1) (hz : z ∈ c.domain r j s k.1)
    (e : R.sheetDisc c hs i y = R.sheetDisc c hs k z) : i = k ∧ y = z := by
  have hh := congrArg (c.e ∘ R.up s) e
  simp only [Function.comp_apply, h.coordinates hs he hi hy, h.coordinates hs he hk hz] at hh
  have heq : y = z := congrArg Prod.snd hh
  subst z
  have hdi := side_unique hy.1.2 hz.1.2
  refine ⟨Prod.ext hdi ?_, rfl⟩
  rw [hdi] at hh
  exact c.unique hs.1 k.1 (c.valid hy) (congrArg Prod.fst hh)

theorem union (j : Bool) :
    R.zone c r j s = ⋃ i ∈ c.labels, R.sheetDisc c hs i '' c.domain r j s i.1 := by
  ext x
  simp only [mem_iUnion, mem_image]
  constructor
  · intro hx
    obtain ⟨d, b, hb, hy, hg⟩ := c.graph_surj hs.1 hx.2
      ((c.eq hx.1).symm.trans (R.up_base hs.1 x))
    have hi : (d, b) ∈ c.labels := c.label_mem.mpr hb
    refine ⟨(d, b), hi, _, hy, R.up_injective hs.1 ?_⟩
    rw [h.up hs he hi hy]
    exact (congrArg c.e.symm hg).trans (c.e.left_inv hx.1)
  · rintro ⟨i, hi, y, hy, rfl⟩
    exact ⟨by rw [h.up hs he hi hy]; exact c.e.map_target (h.mem hs he hi hy),
      by rw [h.coordinates hs he hi hy]; exact c.graph_mem hs.1 he (c.label_mem.mp hi) hy⟩

end Fits
end Resolution
end ArchimedeanHeightPairing
