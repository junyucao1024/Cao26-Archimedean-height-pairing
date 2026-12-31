module

public import ArchimedeanHeightPairing.Central.Dense
import Mathlib.Tactic

/-!
# Extraction on the entire regular locus

A single subsequence is obtained before selecting either exponent.
Each regular product chart sees the same limit, with all exponents in
the open ranges of the compactness proposition.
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

/-- In any holomorphic submersion chart the limits have classical first
derivatives and weak second derivatives. The trace equation holds almost
everywhere in Lebesgue measure in this coordinate. -/
@[expose] def LocalLimit (D : Degeneration E X 1) (b : ℕ → ℂ) (U T u : X → ℝ) : Prop :=
  ∀ (C : Box E D.π 1) (V : Frame X), V ∈ D.frames → ∀ c, Valid C V 0 c →
    ∃ r : ℝ, 0 < r ∧ (∀ z ∈ closedBall c r, Valid C V 0 z) ∧
      (∀ z ∈ closedBall c r, ContDiffAt ℝ 1 (slice C u 0) z) ∧
      (∀ a : ℝ, 0 < a → a < 1 →
        Interior.Convergence a (closedBall c r) (samples C U b) (slice C u 0)) ∧
      ∀ q : ℝ, 1 < q → Interior.Solves (closedBall c r) (slice C u 0) (rhs C V T 0) q

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (h : Hypotheses D U T) (hb : Tendsto b atTop (𝓝[≠] 0))

include h hb

theorem Window.uniform_limit (W : Window C V c) (hd : DenseSamples D b U) :
    ∃ f : ℂ → ℝ, Continuous f ∧
      TendstoUniformlyOn (samples C U b) f atTop (closedBall c (W.r/8)) := by
  obtain ⟨σ,hσ,f,hf,hl⟩ := W.extract h hb (a := 1/2) (by norm_num) (by norm_num)
  have hr := W.pos
  have hs : closedBall c (W.r/8) ⊆ ball c (W.r/4) := closedBall_subset_ball (by linarith)
  refine ⟨f,hf.continuous,Interior.uniform_subseq fun τ hτ => ?_⟩
  obtain ⟨ρ,hρ,g,hg,hg'⟩ := W.extract h (hb.comp hτ.tendsto_atTop)
    (a := 1/2) (by norm_num) (by norm_num)
  refine ⟨ρ,(hg'.value.mono (hs.trans ball_subset_closedBall)).congr_right ?_⟩
  intro z hz
  exact hd.unique (hτ.comp hρ) hσ hg.continuous hf.continuous hg'.value hl.value
    (W.valid (closedBall_subset_closedBall (by linarith : W.r/8 ≤ W.r) hz)).1
    (mem_of_superset (isOpen_ball.mem_nhds (hs hz)) ball_subset_closedBall)

theorem DenseSamples.joint (hd : DenseSamples D b U) :
    ∃ u : X → ℝ, Joint D b U u ∧ ∀ x ∉ reg D, u x = 0 := by
  have H (x) (hx : x ∈ reg D) :
      ∃ l, Tendsto (U ∘ Prod.snd) (moving D b x) (𝓝 l) := by
    obtain ⟨he,C,hc⟩ := hx
    obtain ⟨V,hv,hm⟩ := D.kahler.cover x
    obtain ⟨W⟩ := window hv (Valid.coord hc he hm)
    obtain ⟨f,hf,ht⟩ := W.uniform_limit h hb hd
    exact ⟨_,moving_local hc (closedBall_mem_nhds _ (div_pos W.pos (by norm_num)))
      hf.continuousAt ht⟩
  choose! u hu using H
  refine ⟨(reg D).indicator u,fun x hx => ?_,fun _ hx => indicator_of_notMem hx _⟩
  rw [indicator_of_mem hx]
  exact hu x hx

theorem Joint.local_limit (hu : Joint D b U u) : LocalLimit D b U T u := by
  intro C V hv c hc
  obtain ⟨W⟩ := window hv hc
  obtain ⟨hf,hl⟩ := W.local_data h hb
  have hi (a : ℝ) (ha : 0 < a) (ha' : a < 1) := hf.identify W.pos ha ha'
    (u := slice C u 0) (fun z hz => hu.point hb (W.valid hz).1) hl
  obtain ⟨hd,_,hp⟩ := hi (1/2) (by norm_num) (by norm_num)
  refine ⟨W.r/8,div_pos W.pos (by norm_num),?_,hd,fun a ha ha' => (hi a ha ha').2.1,
    fun q _ => hp q⟩
  exact fun _ hz => W.valid (closedBall_subset_closedBall
    (by linarith [W.pos] : W.r/8 ≤ W.r) hz)

theorem extract [SecondCountableTopology X] :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : X → ℝ, Joint D (b ∘ σ) U u ∧
      LocalLimit D (b ∘ σ) U T u ∧ ∀ x ∉ reg D, u x = 0 := by
  obtain ⟨σ,hσ,hd⟩ := diagonal h hb
  have hs := hb.comp hσ.tendsto_atTop
  obtain ⟨u,hu,hz⟩ := hd.joint h hs
  exact ⟨σ,hσ,u,hu,hu.local_limit h hs,hz⟩

end ArchimedeanHeightPairing.Central
