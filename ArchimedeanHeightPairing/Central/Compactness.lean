module

public import ArchimedeanHeightPairing.Central.Integral
import Mathlib.Tactic

/-!
# Central compactness for the surface case

This is the extraction and integration part of the proposition on
central convergence. The independence of the limit up to constants is
proved separately on the normalizations.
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

variable [MeasurableSpace X]

structure Limit (D : Degeneration E X 1) (ν : Measure X) (b : ℕ → ℂ) (U T u : X → ℝ) : Prop where
  base : Tendsto b atTop (𝓝[≠] 0)
  joint : Joint D b U u
  charts : LocalLimit D b U T u
  energy : FiniteEnergy D ν u
  integrals : Tests D ν b U u

variable [T2Space X] [SecondCountableTopology X] [BorelSpace X] {ν : Measure X}

theorem of_joint (hr : Reduced D) (H : Volume D ν) (h : Hypotheses D U T)
    (hb : Tendsto b atTop (𝓝[≠] 0)) (hu : Joint D b U u) :
    Limit D ν b U T u := by
  have hl := hu.local_limit h hb
  exact ⟨hb,hu,hl,energy H h hb hu hl,tests H h hb hu hr⟩

theorem subsequence (hr : Reduced D) (H : Volume D ν) (h : Hypotheses D U T)
    (hb : Tendsto b atTop (𝓝[≠] 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u, Limit D ν (b ∘ σ) U T u := by
  obtain ⟨σ,hσ,u,hu,hl,_⟩ := extract h hb
  have hs := hb.comp hσ.tendsto_atTop
  exact ⟨σ,hσ,u,hs,hu,hl,energy H h hs hu hl,tests H h hs hu hr⟩

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {R : Resolution B Y D 0}
    [T2Space Y] [IsManifold 𝓘(ℂ,B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

theorem compactness (A : Branches B R.π) (hr : Reduced D) (h : Hypotheses D U T)
    (hb : Tendsto b atTop (𝓝[≠] 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u, Limit D (measure A) (b ∘ σ) U T u :=
  subsequence hr (volume_limit A hr) h hb

end ArchimedeanHeightPairing.Central
