module

public import ArchimedeanHeightPairing.Dynamics.Sums
import Mathlib.Tactic

/-!
# The global potential of the current-valued pairing

Equality of the fibrewise constants on overlaps follows from the
Birkhoff-sum characterization. Equality at a critical value then
follows by continuity.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {π : X → B} {b : B} {s : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Fibration

variable [CompactSpace X] [T2Space B]
    {F : Fibration E X B} {P : Over E F.π} {γ : Form ℂ B}
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f}

@[expose] def BasePotential (F : Fibration E X B) (P : Over E F.π) (f : X → ℝ) (k : B → ℝ) :
    Prop := Continuous k ∧ ∀ b ∉ F.bad, F.Stable P f b (k b)

variable {k l : B → ℝ}

omit [CompactSpace X] [IsManifold 𝓘(ℂ, E) ω X] in
theorem unique_at (F : Fibration E X B) (hk : ContinuousAt k b) (hl : ContinuousAt l b)
    (h : ∀ᶠ y in 𝓝[≠] b, k y = l y) : k b = l b := by
  obtain ⟨c⟩ := F.chart b
  have hu := c.punctured
  exact tendsto_nhds_unique ((hk.tendsto.comp (hu.mono_right nhdsWithin_le_nhds)).congr'
    (hu.eventually h)) (hl.tendsto.comp (hu.mono_right nhdsWithin_le_nhds))

omit [CompactSpace X] [IsManifold 𝓘(ℂ, E) ω X] in
theorem BasePotential.unique (hk : F.BasePotential P f k) (hl : F.BasePotential P f l) :
    k = l := by
  funext b
  obtain ⟨c⟩ := F.chart b
  apply unique_at (F := F) hk.1.continuousAt hl.1.continuousAt
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (c.U.isOpen.mem_nhds c.here)] with y hy hu
  have h := c.good y hu hy
  exact (hk.2 _ h).unique (hl.2 _ h)

variable [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (he : F.Split P α γ hf) (ha : F.Trivial α)
include he ha

theorem regional (c : F.Chart b) :
    ∃ k : B → ℝ, (∀ y ∈ c.U, ContinuousAt k y) ∧
      ∀ y ∈ c.U, y ≠ b → F.Stable P f y (k y) := by
  obtain ⟨g,hg,h⟩ := (c.equation he).extend (c.smooth hf) (ha b c)
  refine ⟨g ∘ c.z, fun y hy => ?_,fun y hy hn => ?_⟩
  · exact (hg.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (c.bound y hy)))).comp
      (c.forward _ hy).continuousAt
  · have hh := c.stable (c.bound y hy) (h _ (mt (c.eq_zero hy).mp hn) (c.bound y hy))
    rwa [c.left y hy] at hh

theorem neighbourhood (b : B) :
    ∃ (U : Set B) (k : B → ℝ), IsOpen U ∧ b ∈ U ∧
      (∀ y ∈ U, ContinuousAt k y) ∧ ∀ y ∈ U, y ∉ F.bad → F.Stable P f y (k y) := by
  by_cases hb : b ∈ F.bad
  · obtain ⟨c⟩ := F.chart b
    obtain ⟨g,hg,h⟩ := regional he ha c
    exact ⟨c.U,g,c.U.isOpen,c.here,hg,fun y hy hn => h y hy (fun e => hn (e.symm ▸ hb))⟩
  obtain ⟨a,c,hc,hn⟩ := F.cover hb
  obtain ⟨g,hg,h⟩ := regional he ha c
  exact ⟨(c.U : Set B) \ {a},g,c.U.isOpen.sdiff isClosed_singleton,⟨hc,hn⟩,
    fun y hy => hg y hy.1, fun y hy _ => h y hy.1 hy.2⟩

theorem pairing : ∃! k, F.BasePotential P f k := by
  choose U g ho hm hc hs using neighbourhood he ha
  let k (y) := g y y
  have h : F.BasePotential P f k := by
    refine ⟨continuous_iff_continuousAt.mpr (fun b => ?_), fun b hb => hs b b (hm b) hb⟩
    apply (hc b b (hm b)).congr
    filter_upwards [(ho b).eventually_mem (hm b)] with y hy
    obtain ⟨d⟩ := F.chart y
    refine unique_at (F := F) (l := g y) (hc b y hy) (hc y y (hm y)) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (d.U.isOpen.mem_nhds d.here),
      mem_nhdsWithin_of_mem_nhds ((ho b).mem_nhds hy),
      mem_nhdsWithin_of_mem_nhds ((ho y).mem_nhds (hm y))] with z hz hu hb hy
    have hn := d.good z hu hz
    exact (hs b z hb hn).unique (hs y z hy hn)
  exact ⟨k,h,fun _ h' => h'.unique h⟩

end Fibration
end ArchimedeanHeightPairing
