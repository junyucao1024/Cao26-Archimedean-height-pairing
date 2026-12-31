module

public import ArchimedeanHeightPairing.Statements.Central
import Mathlib.Tactic

/-!
# Vanishing of the limiting pairing for asymptotically harmonic families

We compare a cluster point with the limit of the zero family. Their
right hand sides agree on the regular locus. Componentwise neutrality
eliminates the constants on the normalizations.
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

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X}

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [BorelSpace X] in
theorem Good.zero (G : MetricFibre D s) (hs : s ≠ 0) (ht : ‖s‖ < 1)
    (ha : 0 ≤ a) (hu : ∀ x : level D.π s, U x.val = 0)
    (hf : ∀ x : level D.π s, T x.val = 0) : Good D U T s a := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  refine ⟨hs,ht,G.trace_iff.mpr ?_,?_,?_⟩
  · rw [show U ∘ (Subtype.val : level D.π s → X) = fun _ => 0 from funext hu]
    exact ⟨contMDiff_const,fun x => by simp only [KahlerForm.laplacian_const,Pi.zero_apply,
      hf,mul_zero]⟩
  · simpa only [hu,zero_pow two_ne_zero,integral_zero] using! ha
  simpa only [hu,zero_mul,integral_zero,mul_zero] using! ha

variable [SecondCountableTopology X]

theorem Limit.zero (hr : Reduced D) (hV : Volume D ν) (hb : Tendsto b atTop (𝓝[≠] 0))
    (ht : ∀ x ∈ reg D, T x = 0) : Limit D ν b 0 T 0 := by
  have h : Hypotheses D 0 0 := by
    refine ⟨fun _ _ => continuousAt_const, 0, ?_⟩
    filter_upwards [Resolution.punctured 0 (by simp)] with s hs
    have he : ‖s‖ < 1 := by simpa only [add_zero] using hs.2.2
    obtain ⟨G⟩ := D.metric hs.1 he
    exact Good.zero G hs.1 he le_rfl (fun _ => rfl) (fun _ => rfl)
  have h₀ := of_joint hr hV h hb (show Joint D b 0 0 from fun _ _ => tendsto_const_nhds)
  refine ⟨hb,h₀.joint,?_,h₀.energy,h₀.integrals⟩
  intro W F hF w hw
  obtain ⟨r,hr,hv,hd,hc,he⟩ := h₀.charts W F hF w hw
  refine ⟨r,hr,hv,hd,hc,fun q hq => ?_⟩
  obtain ⟨H,hH,hs⟩ := he q hq
  refine ⟨H,hH,?_⟩
  filter_upwards [hs,ae_restrict_mem measurableSet_closedBall] with z hz hm
  rw [hz,rhs,rhs,slice,slice,Function.comp_apply,Function.comp_apply,ht _ (reg_p (hv z hm).1)]
  rfl

theorem harmonic_limit (hr : Reduced D) (h : Hypotheses D U T)
    (ht : ∀ x ∈ reg D, T x = 0) (ha : ∀ C, IsDegree D α C 0) :
    Tendsto (Fibre.integral D α U) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
  obtain ⟨ν,hV,⟨b,u,hu⟩,he⟩ := fiber_integral_continuity_central_convergence hr h
  obtain ⟨Z,⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  obtain rfl := hV.unique (volume_limit A hr)
  have h₀ := Limit.zero hr hV hu.base ht
  have hz : A.degree α = 0 := funext fun C => ((A.degree_iff α C).mp (ha C)).symm
  have hm := he b u hu α ha
  rw [integral_eq hr hu h₀ (component_constant hr hu h₀) hz] at hm
  simpa only [Pi.zero_apply,zero_mul,integral_zero] using! hm

end ArchimedeanHeightPairing.Central
