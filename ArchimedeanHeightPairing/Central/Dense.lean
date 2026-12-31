module

public import ArchimedeanHeightPairing.Central.Moving
import Mathlib.Tactic

/-!
# One diagonal subsequence for all charts

First take a simultaneous limit along transverse sections based at a
countable dense subset. Any two compactness limits on the same closed
ball agree at the projected sample points and hence in the interior.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

@[expose] def Sampled (D : Degeneration E X 1) (b : ℕ → ℂ) (U : X → ℝ) (x : X) : Prop :=
  ∃ y : ℕ → X, Tendsto y atTop (𝓝 x) ∧ (∀ᶠ n in atTop, D.π (y n) = b n) ∧
    ∃ l, Tendsto (U ∘ y) atTop (𝓝 l)

@[expose] def DenseSamples (D : Degeneration E X 1) (b : ℕ → ℂ) (U : X → ℝ) : Prop :=
  reg D ⊆ closure {x | Sampled D b U x}

section

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (h : Hypotheses D U T) (hb : Tendsto b atTop (𝓝[≠] 0))
include h hb

theorem bounded_path (hx : x ∈ reg D) :
    ∃ y : ℕ → X, Tendsto y atTop (𝓝 x) ∧ (∀ᶠ n in atTop, D.π (y n) = b n) ∧
      ∃ S : Set ℝ, IsCompact S ∧ ∀ n, U (y n) ∈ S := by
  obtain ⟨he,C,hc⟩ := hx
  obtain ⟨V,hv,hm⟩ := D.kahler.cover x
  obtain ⟨W⟩ := window hv (Valid.coord hc he hm)
  obtain ⟨ht,hd⟩ := section_limit hb (mem_coord hc he)
  rw [recover hc he] at ht
  exact ⟨_,ht,hd.mono fun _ hn => level_p hn,W.point_compact h hb⟩

theorem diagonal [SecondCountableTopology X] :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ DenseSamples D (b ∘ σ) U := by
  obtain ⟨S,hc,hs,hd⟩ := TopologicalSpace.exists_countable_dense_subset (reg D)
  let := hc.to_subtype
  choose y ht he hk using fun x : S => bounded_path h hb (hs x.property)
  obtain ⟨σ,hσ,hl⟩ := Interior.simultaneous (a := fun i n => U (y i n)) hk
  refine ⟨σ,hσ,hd.trans (closure_mono ?_)⟩
  intro x hx
  let i : S := ⟨x,hx⟩
  exact ⟨y i ∘ σ,(ht i).comp hσ.tendsto_atTop,hσ.tendsto_atTop.eventually (he i),hl i⟩

end

omit [IsManifold 𝓘(ℂ, E) ω X]

theorem sample_identify {σ : ℕ → ℕ} {f : ℂ → ℝ} {K : Set ℂ}
    (hc : x ∈ C.chart.source) (hk : K ∈ 𝓝 (coord C x)) (hf : Continuous f)
    (hs : StrictMono σ) (ht : TendstoUniformlyOn (samples C U (b ∘ σ)) f atTop K) :
    ∀ l : ℝ, (∃ y : ℕ → X, Tendsto y atTop (𝓝 x) ∧
      (∀ᶠ n in atTop, D.π (y n) = b n) ∧ Tendsto (U ∘ y) atTop (𝓝 l)) → f (coord C x) = l := by
  rintro l ⟨y,hy,he,hl⟩
  exact tendsto_nhds_unique
    (along hc hk hf.continuousAt ht (hy.comp hs.tendsto_atTop) (hs.tendsto_atTop.eventually he))
    (hl.comp hs.tendsto_atTop)

theorem DenseSamples.unique {σ τ : ℕ → ℕ} {f g : ℂ → ℝ} {K : Set ℂ}
    (h : DenseSamples D b U) (hs : StrictMono σ) (ht : StrictMono τ)
    (hf : Continuous f) (hg : Continuous g)
    (hu : TendstoUniformlyOn (samples C U (b ∘ σ)) f atTop K)
    (hv : TendstoUniformlyOn (samples C U (b ∘ τ)) g atTop K)
    (hz : toLine z ∈ C.domain 0) (hk : K ∈ 𝓝 z) : f z = g z := by
  let S := {w | f w = g w}
  have hc : p C 0 z ∈ C.chart.source := C.chart.map_target hz
  have hd := (coord_hol hc).continuousAt
  have hk' : K ∈ 𝓝 (coord C (p C 0 z)) := by rwa [coord_p hz]
  have hm := (mem_closure_iff_frequently.mp (h (reg_p hz))).and_eventually
    ((C.chart.open_source.eventually_mem hc).and
      (hd.eventually (eventually_mem_nhds_iff.mpr hk')))
  have he : ∃ᶠ w in 𝓝 (coord C (p C 0 z)), w ∈ S := by
    apply hd.tendsto.frequently
    apply hm.mono
    rintro x ⟨h',hc',hk''⟩
    have hi : Sampled D b U x := h'
    obtain ⟨y,hy,he,l,hl⟩ := hi
    exact (sample_identify hc' hk'' hf hs hu l ⟨y,hy,he,hl⟩).trans
      (sample_identify hc' hk'' hg ht hv l ⟨y,hy,he,hl⟩).symm
  have hsc : IsClosed S := isClosed_eq hf hg
  rw [coord_p hz,← mem_closure_iff_frequently,hsc.closure_eq] at he
  exact he

end ArchimedeanHeightPairing.Central
