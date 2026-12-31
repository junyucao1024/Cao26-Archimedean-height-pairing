module

public import ArchimedeanHeightPairing.Primitive.Overlap
public import ArchimedeanHeightPairing.Fibration.Pairing
import Mathlib.Tactic

/-!
# A global continuous self-pairing

The local height is unique over each regular value. At the missing
values, use the extension in the chart whose components are fixed.
Uniqueness on overlaps then follows by continuity.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {α β Ω : Form E X} {f : X → ℝ} {x : X}
    {S : Symplectic E X} {A B : FormField V X 2}


variable {F : Surface E X} {P : Over E F.π} [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {γ : Form ℂ Base} {c : ℝ} {hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f}
    {b : Base} {k : Base → ℝ}

namespace Overlap

@[expose] def Value (F : Surface E X) (β : Form E X) (b : Base) (r : ℝ) : Prop :=
  ∀ (a : Base) (d : F.Chart a) {t : ℂ}, t ≠ 0 → ‖t‖ < 1 → d.x t = b →
    ∀ h, Height d.family (d.restrict β) (d.restrict β) h → r = h t

omit [SecondCountableTopology X] in
theorem Value.unique {r u : ℝ} (h : Value F β b r) (h' : Value F β b u)
    (ht : F.Trivial β) (hb : b ∉ F.bad) : r = u := by
  obtain ⟨a,d,hm,hn⟩ := F.cover hb
  obtain ⟨l,hl⟩ := height_exists (α := d.restrict β) (ht a d)
  have hx := mt (d.eq_zero hm).mp hn
  exact (h _ d hx (d.bound _ hm) (d.left _ hm) l hl).trans
    (h' _ d hx (d.bound _ hm) (d.left _ hm) l hl).symm

omit [SecondCountableTopology X] in
theorem chart_value (ht : F.Trivial β) (d : F.Chart b) {h : ℂ → ℝ}
    (hh : Height d.family (d.restrict β) (d.restrict β) h)
    {y : Base} (hy : y ∈ d.U) (hn : y ≠ b) : Value F β y (h (d.z y)) := by
  intro a e t hx hr he k hk
  exact same ht d e hh hk (mt (d.eq_zero hy).mp hn) hx (d.bound _ hy) hr
    ((d.left _ hy).trans he.symm)

theorem near (ht : F.Trivial β) (hex : ∀ b ∈ F.bad, ∃ d : F.Chart b, ∀ h,
    Height d.family (d.restrict β) (d.restrict β) h → Extends h 0) (b : Base) :
    ∃ (W : Set Base) (k : Base → ℝ), IsOpen W ∧ b ∈ W ∧
      (∀ y ∈ W, ContinuousAt k y) ∧ ∀ y ∈ W, y ∉ F.bad → Value F β y (k y) := by
  by_cases hb : b ∈ F.bad
  · obtain ⟨d,h⟩ := hex b hb
    obtain ⟨v,hv⟩ := height_exists (α := d.restrict β) (ht b d)
    obtain ⟨g,hg,he⟩ := (h v hv).plain
    refine ⟨d.U,g ∘ d.z,d.U.isOpen,d.here,fun y hy => ?_,fun y hy hn => ?_⟩
    · exact (hg.continuousAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.mpr (d.bound y hy)))).comp (d.forward _ hy).continuousAt
    have hn' : y ≠ b := fun e => hn (e.symm ▸ hb)
    rw [Function.comp_apply,← he _ (mt (d.eq_zero hy).mp hn') (d.bound _ hy)]
    exact chart_value ht d hv hy hn'
  obtain ⟨a,d,hm,hn⟩ := F.cover hb
  obtain ⟨v,hv⟩ := height_exists (α := d.restrict β) (ht a d)
  refine ⟨(d.U : Set Base) \ {a},v ∘ d.z,d.U.isOpen.sdiff isClosed_singleton,⟨hm,hn⟩,
    fun y hy => ?_,fun y hy _ => chart_value ht d hv hy.1 hy.2⟩
  exact (hv.smooth (ht _ d) (mt (d.eq_zero hy.1).mp hy.2)
    (d.bound _ hy.1)).continuousAt.comp (d.forward _ hy.1).continuousAt

theorem global (ht : F.Trivial β) (hex : ∀ b ∈ F.bad, ∃ d : F.Chart b, ∀ h,
    Height d.family (d.restrict β) (d.restrict β) h → Extends h 0) :
    ∃ k : Base → ℝ, Continuous k ∧ ∀ b ∉ F.bad, Value F β b (k b) := by
  choose U g ho hm hc hv using near ht hex
  let k (y) := g y y
  refine ⟨k,continuous_iff_continuousAt.mpr (fun b => ?_),fun b hb => hv _ b (hm b) hb⟩
  apply (hc b b (hm b)).congr
  filter_upwards [(ho b).eventually_mem (hm b)] with y hy
  obtain ⟨d⟩ := F.chart y
  refine F.unique_at (l := g y) (hc b y hy) (hc y y (hm y)) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (d.U.isOpen.mem_nhds d.here),
    mem_nhdsWithin_of_mem_nhds ((ho b).mem_nhds hy),
    mem_nhdsWithin_of_mem_nhds ((ho y).mem_nhds (hm y))] with z hz hu hb hy
  have hn := d.good z hu hz
  exact Value.unique (hv b z hb hn) (hv y z hy hn) ht hn

end Overlap

theorem Defect.global (hP : ∀ b ∈ F.bad, ∃ d : F.Chart b, Components.action d P = 1) :
    ∃ k : Base → ℝ, Continuous k ∧ ∀ b ∉ F.bad, Overlap.Value F (Defect.form P α γ c hf) b (k b) := by
  apply Overlap.global Defect.trivial
  intro b hb
  obtain ⟨d,hd⟩ := hP b hb
  exact ⟨d,fun _ h => Defect.removable d hd h⟩

end ArchimedeanHeightPairing.Elliptic
