module

public import ArchimedeanHeightPairing.Horizontal.Panel
import Mathlib.Tactic

/-!
# The sheets away from the horizontal support

The domain of a sheet differs from the sector domain by at most
the origin. The modification is used only on the common open set.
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

@[expose] def point (hs : Admissible t s) (u : Y) : level D.π (s + t) := by
  let := D.connected_space hs.2.2
  exact if h : R.π u = s then ⟨R.f u, R.fibre.mp h⟩ else Classical.arbitrary _

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem point_val (hs : Admissible t s) {u : Y} (hu : R.π u = s) :
    (R.point hs u).val = R.f u := by simp [point, hu]

@[expose] def chartPoint (s : ℂ) (i : Bool × ℂ) : ℂ → Y :=
  c.e.symm ∘ c.graph s i.1 i.2

@[expose] def sheet (hs : Admissible t s) (i : Bool × ℂ) :=
  R.point hs ∘ R.chartPoint c s i

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem chart_base (hi : i ∈ c.labels) (ht : c.graph s i.1 i.2 y ∈ c.e.target)
    (hy : c.n = 0 ∨ y ≠ 0) : R.π (R.chartPoint c s i y) = s := by
  rw [chartPoint, Function.comp_apply, c.formula _ ht, graph, mul_assoc,
    c.sheet_pow _ _ (c.label_mem.mp hi) hy, mul_div_cancel₀ _ c.unit]

variable {R c}

namespace Panel

variable (P : R.Panel c r α)

@[expose] def domain (s : ℂ) (j d : Bool) :=
  c.domain r j s d ∩ {w | P.b = 0 ∨ w ≠ 0}

theorem measurable (s : ℂ) (j d : Bool) : MeasurableSet (P.domain s j d) := by
  apply (c.domain_measurable r j s d).inter
  by_cases h : P.b = 0
  · simp [h]
  simp only [h, false_or]
  exact (measurableSet_singleton (0 : ℂ)).compl

theorem ae_domain (s : ℂ) (j d : Bool) : P.domain s j d =ᵐ[volume] c.domain r j s d := by
  filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with z hz
  exact and_iff_left (Or.inr hz)

variable (hs : Admissible t s) (he : c.scale s < r)
include hs he

theorem mem (hi : i ∈ c.labels) (hy : y ∈ P.domain s j i.1) :
    c.graph s i.1 i.2 y ∈ c.e.target :=
  P.target (ball_subset_closedBall (c.graph_mem hs.1 he (c.label_mem.mp hi) hy.1).1)

theorem germ (hi : i ∈ c.labels) (hy : y ∈ P.domain s j i.1) :
    Subtype.val ∘ R.sheet c hs i =ᶠ[𝓝 y] R.f ∘ R.chartPoint c s i := by
  have huv : ∀ᶠ z in 𝓝 y, c.n = 0 ∨ z ≠ 0 := by
    rcases c.valid hy.1 with hn|hn
    · exact Eventually.of_forall fun _ => Or.inl hn
    · exact (isOpen_ne.eventually_mem hn).mono fun _ hz => Or.inr hz
  filter_upwards [huv, (c.graph_hol s i.2 hy.1).continuousAt.eventually
    (c.e.open_target.eventually_mem (P.mem hs he hi hy))] with w hw hw'
  exact R.point_val hs (R.chart_base c hi hw' hw)

theorem good (hi : i ∈ c.labels) (hy : y ∈ P.domain s j i.1) :
    R.f (R.chartPoint c s i y) ∈ Q.good t := by
  have hb := c.label_mem.mp hi
  have hz := (c.graph_mem hs.1 he hb hy.1).1
  refine ⟨(R.p _).property, sub_ne_zero.mp
    ((R.chart_base c hi (P.mem hs he hi hy) (c.valid hy.1)).trans_ne hs.1), ?_⟩
  rw [chartPoint, Function.comp_apply, P.eq _ (ball_subset_closedBall hz)]
  refine mul_ne_zero (mul_ne_zero (P.unit _ (ball_subset_closedBall hz)).2
    (pow_ne_zero _ (c.sheet_ne hs.1 i.1 hb (c.valid hy.1)))) ?_
  rcases hy.2 with h|h
  · simp [h]
  exact pow_ne_zero _ h

theorem disc (hi : i ∈ c.labels) (hy : y ∈ P.domain s j i.1) :
    Disc E (R.sheet c hs i) y := by
  have ht := P.mem hs he hi hy
  have hh := P.germ hs he hi hy
  have hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω (R.chartPoint c s i) y :=
    (c.param ht).comp _ (c.graph_hol s i.2 hy.1).contMDiffAt
  obtain ⟨g, hg, hgf⟩ := R.left (P.good hs he hi hy)
  have h0 : (R.sheet c hs i y).val = R.f (R.chartPoint c s i y) := hh.eq_of_nhds
  refine ⟨((R.analytic _).comp y hu).congr_of_eventuallyEq hh, Prod.snd ∘ c.e ∘ g, ?_, ?_⟩
  · rw [h0]
    exact contDiffAt_snd.contMDiffAt.comp _ ((c.chart (c.e.map_target ht)).comp_of_eq hg
      hgf.self_of_nhds)
  filter_upwards [hh, hu.continuousAt.eventually hgf,
    (c.graph_hol s i.2 hy.1).continuousAt.eventually (c.e.open_target.eventually_mem ht)]
      with z hz hz' hz''
  change (c.e (g ((Subtype.val ∘ R.sheet c hs i) z))).2 = z
  rw [hz, Function.comp_apply, hz', chartPoint, Function.comp_apply, c.e.right_inv hz'']
  rfl

theorem frame_mem (hi : i ∈ c.labels) (hy : y ∈ P.domain s j i.1) :
    (R.sheet c hs i y).val ∈ P.V.domain := by
  rw [show (R.sheet c hs i y).val = _ from (P.germ hs he hi hy).eq_of_nhds]
  exact P.inside _ (ball_subset_closedBall (c.graph_mem hs.1 he (c.label_mem.mp hi) hy.1).1)

theorem separate (hi : i ∈ c.labels) (hk : k ∈ c.labels)
    (hy : y ∈ P.domain s j i.1) (hz : z ∈ P.domain s j k.1)
    (h : R.sheet c hs i y = R.sheet c hs k z) : i = k ∧ y = z := by
  have hu : R.chartPoint c s i y = R.chartPoint c s k z := R.bij.injOn
    (P.good hs he hi hy) (P.good hs he hk hz)
    ((P.germ hs he hi hy).eq_of_nhds.symm.trans
      ((congrArg Subtype.val h).trans (P.germ hs he hk hz).eq_of_nhds))
  have hh := congrArg c.e hu
  simp only [chartPoint, Function.comp_apply, c.e.right_inv (P.mem hs he hi hy),
    c.e.right_inv (P.mem hs he hk hz)] at hh
  have heq : y = z := congrArg Prod.snd hh
  subst z
  have hdi := side_unique hy.1.1.2 hz.1.1.2
  refine ⟨Prod.ext hdi ?_, rfl⟩
  rw [hdi] at hh
  exact c.unique hs.1 k.1 (c.valid hy.1) (congrArg Prod.fst hh)

end Panel
end Model
end ArchimedeanHeightPairing.Horizontal
