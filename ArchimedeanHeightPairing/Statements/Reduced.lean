module

public import ArchimedeanHeightPairing.Spectrum.HighLimit
public import ArchimedeanHeightPairing.Spectrum.Tail
public import ArchimedeanHeightPairing.Spectrum.ByParts
import Mathlib.Tactic

/-!
# Reduced fibres and the high-frequency limit

The high-frequency remainder of a single preferred potential supplies
all the limiting integrals. The low integral vanishes by moving the
Laplacian to the projected potential. This proof does not use a Poisson
test on the central components.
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

open ArchimedeanHeightPairing.Central

theorem Height.reduced_limit (hr : Reduced D) (hα : FibreTrivial D α)
    (ha : ∀ C, IsDegree D α C 0) :
    ∃ ν H T b u, Volume D ν ∧ Hypotheses D H T ∧ Limit D ν b H T u ∧
      (∀ᶠ s in 𝓝[≠] (0:ℂ), Tail D α H s) ∧ (∀ x ∈ reg D, T x = trace D α x) ∧
      ∀ β : Form E X, (∀ C, IsDegree D β C 0) →
        Tendsto (Fibre.integral D β H) (𝓝[≠] (0:ℂ)) (𝓝 (∫ x, u x * trace D β x ∂ν)) ∧
        ∀ h, Height D α β h → FibreTrivial D β →
          Tendsto h (𝓝[≠] (0:ℂ)) (𝓝 (∫ x, u x * trace D β x ∂ν)) := by
  obtain ⟨Z,⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  obtain ⟨U⟩ := R.family hα
  obtain ⟨P⟩ := U.modes
  have ha' := (A.degree_zero α).mp (funext fun C => ((A.degree_iff α C).mp (ha C)).symm)
  obtain ⟨ν,b,u,hν,hu,hh⟩ := P.high_central_integral hr ha'
  have hs := admissible_near R.inside
  refine ⟨ν,P.highTotal,P.highTrace,b,u,hν,P.high_hypotheses hr ha',hu,
    hs.mono fun _ h => P.spectral_tail hr h,?_,?_⟩
  · intro x hx
    rw [Resolution.Family.Modes.highTrace,Pi.sub_apply,Resolution.Family.Modes.correction,
      ite_eq_left hx.1,sub_zero]
  intro β hb
  have hi := hh β hb
  refine ⟨hi.congr' (hs.mono fun _ ht => (P.integral_restrict ht β).symm),?_⟩
  intro h hH hβ
  obtain ⟨V⟩ := R.family hβ
  obtain ⟨Q⟩ := V.modes
  have hb' := (A.degree_zero β).mp (funext fun C => ((A.degree_iff β C).mp (hb C)).symm)
  have hl := (P.low_by_parts Q hr ha' hb').add hi
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [hs] with s ht
  exact (P.integrals ht (R.ambient_smooth β)).symm.trans
    ((U.height hH ht).trans (congrArg h (add_zero s)))

end ArchimedeanHeightPairing
