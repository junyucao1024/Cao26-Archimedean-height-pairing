module

public import ArchimedeanHeightPairing.Central.Independence
public import ArchimedeanHeightPairing.Central.Unique
import Mathlib.Tactic

/-!
# The full punctured limit of the fibre integral

Extract a limit along one sequence. From every other sequence extract
a further subsequence with the same test integral. Thus the integral
has a full limit, even if the functions have multiple cluster points.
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

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {ν : Measure X}
    (hex : ∀ t : ℕ → ℂ, Tendsto t atTop (𝓝[≠] 0) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ v, Limit D ν (t ∘ σ) U T v)
include hex

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem reference : ∃ b u, Limit D ν b U T u := by
  obtain ⟨b,hb⟩ := exists_seq_tendsto (𝓝[≠] (0:ℂ))
  obtain ⟨σ,_,u,hu⟩ := hex b hb
  exact ⟨_,u,hu⟩

theorem continuity (hr : Reduced D) (hV : Volume D ν) (hu : Limit D ν b U T u)
    (hc : ∀ t v, Limit D ν t U T v → ∀ S : Irreducible D,
      ∃ k : ℝ, ∀ x ∈ reg D, x ∈ S.val → u x - v x = k)
    (ha : ∀ C, IsDegree D α C 0) :
    Tendsto (Fibre.integral D α U) (𝓝[≠] (0:ℂ)) (𝓝 (∫ x, u x * trace D α x ∂ν)) := by
  obtain ⟨Z,⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  obtain rfl := hV.unique (volume_limit A hr)
  have ha' : A.degree α = 0 := funext fun C => ((A.degree_iff α C).mp (ha C)).symm
  apply tendsto_of_subseq_tendsto
  intro t ht
  obtain ⟨σ,_,v,hv⟩ := hex t ht
  rw [integral_eq hr hu hv (hc _ _ hv) ha']
  exact ⟨σ,(hv.integrals α).2⟩

end ArchimedeanHeightPairing.Central
