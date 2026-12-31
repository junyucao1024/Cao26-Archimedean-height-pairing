module

public import ArchimedeanHeightPairing.Horizontal.Sheet
import Mathlib.Tactic

/-!
# Area on a sector of the local modification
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

variable [Nonempty Y]

@[expose] def zone (r : ℝ) (j : Bool) (s : ℂ) : Set (level D.π (s+t)) :=
  {x | x.val ∈ Q.good t ∧ R.inv x.val ∈ c.e.source ∧ c.e (R.inv x.val) ∈ c.sector r j}

variable {R c}
namespace Panel

variable (P : R.Panel c r α) (hs : Admissible t s) (he : c.scale s < r)
include hs he

theorem up (hi : i ∈ c.labels) (hy : y ∈ P.domain s j i.1) :
    R.inv (R.sheet c hs i y).val = R.chartPoint c s i y := by
  have h : (R.sheet c hs i y).val = R.f (R.chartPoint c s i y) :=
    (P.germ hs he hi hy).eq_of_nhds
  rw [h, R.inv_apply (P.good hs he hi hy)]

theorem union (j : Bool) :
    R.zone c r j s = ⋃ i ∈ c.labels, R.sheet c hs i '' P.domain s j i.1 := by
  ext x
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨hx, hu, hz⟩
    have hf := R.apply_inv hx
    have h0 : R.π (R.inv x.val) = s := R.fibre.mpr (by rw [hf]; exact x.property)
    obtain ⟨d, b, hb, hy, hg⟩ := c.graph_surj hs.1 hz ((c.eq hu).symm.trans h0)
    have hi : (d, b) ∈ c.labels := c.label_mem.mpr hb
    have hh : R.chartPoint c s (d,b) (c.e (R.inv x.val)).2 = R.inv x.val :=
      (congrArg c.e.symm hg).trans (c.e.left_inv hu)
    refine ⟨(d, b), hi, _, ⟨hy, ?_⟩, Subtype.ext ?_⟩
    · by_cases h : P.b = 0
      · exact Or.inl h
      refine Or.inr fun hz' => hx.2.2 ?_
      have e := P.eq _ (ball_subset_closedBall hz.1)
      rw [c.e.left_inv hu, hf, hz', zero_pow h, mul_zero] at e
      exact e
    · rw [sheet, Function.comp_apply, hh, R.point_val hs h0, hf]
  · rintro ⟨i, hi, y, hy, rfl⟩
    have h : (R.sheet c hs i y).val = R.f (R.chartPoint c s i y) :=
      (P.germ hs he hi hy).eq_of_nhds
    refine ⟨by rw [h]; exact P.good hs he hi hy, ?_⟩
    rw [P.up hs he hi hy, chartPoint, Function.comp_apply, c.e.right_inv (P.mem hs he hi hy)]
    exact ⟨c.e.map_target (P.mem hs he hi hy), c.graph_mem hs.1 he (c.label_mem.mp hi) hy.1⟩

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem area {f : level D.π (s+t) → ℝ} (hf : Measurable f) (j : Bool)
    (T : Bool × ℂ → ℂ → ℝ)
    (hint : ∀ i ∈ c.labels, IntegrableOn (T i) (c.domain r j s i.1))
    (hT : ∀ i ∈ c.labels, ∀ y ∈ P.domain s j i.1,
      areaFactor P.V (R.sheet c hs i) y * f (R.sheet c hs i y) = T i y) :
    MeasurableSet (R.zone c r j s) ∧
      IntegrableOn f (R.zone c r j s) (Resolution.vol (D := D) (t := t) s) ∧
      (∫ x in R.zone c r j s, f x ∂Resolution.vol (D := D) (t := t) s) =
      ∑ i ∈ c.labels, ∫ y in c.domain r j s i.1, T i y := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  have hi (i : Bool × ℂ) (hi : i ∈ c.labels) :=
    disc_measurable G (P.measurable s j i.1) (fun _ hy => P.disc hs he hi hy)
      (fun _ hy _ hz e => (P.separate hs he hi hi hy hz e).2) P.frame
      (fun _ hy => P.frame_mem hs he hi hy) hf ((hint i hi).mono_set inter_subset_left)
      (hT i hi)
  rw [P.union hs he j, Resolution.vol_eq hs G]
  refine ⟨MeasurableSet.biUnion (Finset.countable_toSet _) (fun i h' => (hi i h').1),
    integrableOn_finset_iUnion.mpr (fun i h' => (hi i h').2.1), ?_⟩
  rw [integral_biUnion_finset c.labels (fun i h' => (hi i h').1) _ (fun i h' => (hi i h').2.1)]
  · exact Finset.sum_congr rfl fun i h' => (hi i h').2.2.trans
      (setIntegral_congr_set (P.ae_domain s j i.1))
  · intro i hi k hk hne
    apply disjoint_left.mpr
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, e⟩
    exact hne (P.separate hs he hi hk hy hz e.symm).1

end Panel
end Model
end ArchimedeanHeightPairing.Horizontal
