module

public import ArchimedeanHeightPairing.Spectrum.HighTrace
public import ArchimedeanHeightPairing.Central.Criterion
public import ArchimedeanHeightPairing.Statements.Central
import Mathlib.Tactic

/-!
# High integrals by central convergence

Verify the hypotheses for the high projection itself. One sequence
and one limit function suffice for all component-neutral tests. In
particular no potential for the test form is used in this argument.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Resolution.Family.Modes

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {s : ℂ}
    {R : Resolution B Y D 0}
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {α β : Form E X} {A : Branches B R.π} {U : R.Family α} {V : R.Family β} (P : U.Modes)

variable [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B]
    [SecondCountableTopology Y] [SecondCountableTopology X]

open ArchimedeanHeightPairing.Central

variable (hr : Reduced D) (ha : A.deg (R.ambient α) = 0)
include hr ha

theorem high_hypotheses : Hypotheses D P.highTotal P.highTrace := by
  obtain ⟨K,_,hk⟩ := uniform_estimates D
  obtain ⟨M,hm,hM⟩ := P.high_bound
  obtain ⟨H,_,hH⟩ := density_uniform D α
  refine ⟨fun _ hx => P.trace_continuous hr ha hx,
    max (K.V*M*M) (4*Real.pi*(K.V*(H+1)*M)),?_⟩
  filter_upwards [admissible_near R.inside,hM,P.source_small hr ha one_pos,
    eventually_nhdsWithin_of_eventually_nhds
      (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/2))] with s hs hv ht hd
  obtain ⟨G,W,_,_⟩ := P.spectrum s hs
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hx : ‖s + (0:ℂ)‖ ≤ 1/2 := by rw [add_zero]; exact (mem_ball_zero_iff.mp hd).le
  have hv' : ∀ x : level D.π (s+0), |P.highTotal x.val| ≤ M := by
    intro x
    rw [highTotal,assemble_eq]
    exact hv x
  have ht' : ∀ x : level D.π (s+0), |P.highTrace x.val| ≤ H+1 := by
    intro x
    rw [← Function.comp_apply (f := P.highTrace) (g := Subtype.val),P.trace_restrict hs,Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (hH _ hx G _ (R.ambient_density hs α) x) (ht x).le)
  have h := good_of_bounds G hs.2.1 hs.2.2 (P.high_equation hs)
    (hk _ hs.2.1 hx G W).volume hm hv' ht'
  rwa [add_zero] at h

theorem high_central_integral :
    ∃ ν b u, Volume D ν ∧ Limit D ν b P.highTotal P.highTrace u ∧
      ∀ β : Form E X, (∀ C, IsDegree D β C 0) →
        Tendsto (P.highIntegral (R.ambient β)) (𝓝[≠] (0:ℂ))
          (𝓝 (∫ x, u x * trace D β x ∂ν)) := by
  obtain ⟨ν,hν,⟨b,u,hu⟩,hb⟩ := fiber_integral_continuity_central_convergence hr
    (P.high_hypotheses hr ha)
  refine ⟨ν,b,u,hν,hu,fun β hz => (hb b u hu β hz).congr' ?_⟩
  exact (admissible_near R.inside).mono fun _ hs => P.integral_restrict hs β

end ArchimedeanHeightPairing.Resolution.Family.Modes
