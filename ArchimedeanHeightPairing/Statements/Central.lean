module

public import ArchimedeanHeightPairing.Central.Continuity
import Mathlib.Tactic

/-!
# Central convergence and continuity of fibre integrals

The volume on the original central fibre is supplied by the proof.
All the local exponents, equations and smooth tests use one and the
same subsequence. The uniqueness assertion applies to any two central
limits of the given family.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {D : Degeneration E X 1} {α β : Form E X} {U T : X → ℝ}

open Central

theorem central_volume (hr : Reduced D) : ∃! ν, Volume D ν := by
  obtain ⟨Z,⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  exact ⟨_,volume_limit A hr,fun _ h => h.unique (volume_limit A hr)⟩

theorem central_convergence_compactness (hr : Reduced D) (h : Hypotheses D U T) :
    ∃ ν : Measure X, Volume D ν ∧
      (∀ b : ℕ → ℂ, Tendsto b atTop (𝓝[≠] 0) →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u, Limit D ν (b ∘ σ) U T u) ∧
      (∀ b u, Tendsto b atTop (𝓝[≠] 0) → Joint D b U u → Limit D ν b U T u) ∧
      ∀ b b' u v, Limit D ν b U T u → Limit D ν b' U T v →
        (∀ x ∈ reg D, ∀ᶠ y in 𝓝[reg D] x, u y - v y = u x - v x) ∧
        (∀ C : Irreducible D, ∃ k : ℝ, ∀ x ∈ reg D, x ∈ C.val → u x - v x = k) := by
  obtain ⟨Z,⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  have hV := volume_limit A hr
  exact ⟨_,hV,fun _ => compactness A hr h,fun _ _ => of_joint hr hV h,fun _ _ _ _ hu hv =>
    ⟨fun _ => locally_constant hr hu hv,component_constant hr hu hv⟩⟩

theorem fiber_integral_continuity_central_convergence (hr : Reduced D)
    (h : Hypotheses D U T) :
    ∃ ν : Measure X, Volume D ν ∧ (∃ b u, Limit D ν b U T u) ∧
      ∀ b u, Limit D ν b U T u → ∀ α : Form E X, (∀ C, IsDegree D α C 0) →
        Tendsto (Fibre.integral D α U) (𝓝[≠] (0:ℂ)) (𝓝 (∫ x, u x * trace D α x ∂ν)) := by
  obtain ⟨ν,hν,hex,_,hc⟩ := central_convergence_compactness hr h
  exact ⟨ν,hν,reference hex,fun _ _ hu _ =>
    continuity hex hr hν hu (fun t v hv => (hc _ t _ v hu hv).2)⟩

end ArchimedeanHeightPairing
