module

public import ArchimedeanHeightPairing.Central.Chartwise
import Mathlib.Tactic

/-!
# Trace convergence and local boundedness

The hypothesis on the trace is precisely convergence to the same
central value along every sequence of levels, even if the trace on
the punctured family is only continuous separately on each level.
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

omit [IsManifold 𝓘(ℂ,E) ω X]

theorem trace_iff [FirstCountableTopology X] :
    (∀ x ∈ reg D, ContinuousAt T x) ↔
      ∀ b : ℕ → ℂ, Tendsto b atTop (𝓝[≠] 0) → Joint D b T T := by
  constructor
  · exact fun h _ _ _ hx => (h _ hx).tendsto.comp moving_snd
  intro h x hx
  obtain ⟨b,hb⟩ := exists_seq_tendsto (𝓝[≠] (0:ℂ))
  obtain ⟨he,C,hc⟩ := hx
  let S := {y | D.π y = 0}
  have h₀ : ContinuousWithinAt T S x := by
    apply ((h b hb).continuous hb x ⟨he,C,hc⟩).mono_of_mem_nhdsWithin
    exact mem_nhdsWithin_iff_eventually.mpr
      ((C.chart.open_source.eventually_mem hc).mono fun _ hy hh => ⟨hh,C,hy⟩)
  have h' : ContinuousWithinAt T Sᶜ x := by
    rw [ContinuousWithinAt,tendsto_iff_seq_tendsto]
    intro y hy
    obtain ⟨ht,hs⟩ := tendsto_nhdsWithin_iff.mp hy
    have hk : Tendsto (D.π ∘ y) atTop (𝓝[≠] 0) := by
      have hh := D.holomorphic.continuous.continuousAt.tendsto.comp ht
      rw [he] at hh
      exact tendsto_nhdsWithin_iff.mpr ⟨hh,hs⟩
    exact (h _ hk x ⟨he,C,hc⟩).comp (moving_path (D := D) (b := D.π ∘ y) ht
      (Eventually.of_forall fun _ => rfl))
  simpa only [union_compl_self,continuousWithinAt_univ] using h₀.union h'

variable [MeasurableSpace X]

theorem Hypotheses.of_limits [FirstCountableTopology X]
    (ht : ∀ b : ℕ → ℂ, Tendsto b atTop (𝓝[≠] 0) → Joint D b T T)
    (h : ∃ L : ℝ, ∀ᶠ s in 𝓝[≠] (0:ℂ), Good D U T s L) : Hypotheses D U T :=
  ⟨trace_iff.mpr ht,h⟩

theorem Hypotheses.trace_bound (h : Hypotheses D U T) (hx : x ∈ reg D) :
    ∃ S ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ S, |T y| < M :=
  ⟨_,(h.trace x hx).abs.eventually (gt_mem_nhds (lt_add_one _)),_,fun _ hy => hy⟩

end ArchimedeanHeightPairing.Central
