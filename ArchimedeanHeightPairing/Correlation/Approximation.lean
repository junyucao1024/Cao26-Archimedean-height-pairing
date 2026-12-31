module

public import ArchimedeanHeightPairing.Correlation.Uniform
import Mathlib.Tactic

/-!
# Approximation of the small eigenfunctions (theorem of §2)

There is no choice of phases in the base. This is a uniform assertion
about every ordered eigenbasis on each sufficiently small smooth fibre.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {g : KahlerForm 1 M} {a b u v : M → ℝ} {N i : ℕ} {B : Eigenbasis g}

open Heat

namespace Correlation

variable {f : ι → M → ℝ} {ε γ : ℝ}

variable [Fintype ι] {K : Constants} {L P : ℝ}

structure Approximation (B : Eigenbasis g) (f : ι → M → ℝ) (L H : ℝ) : Prop where
  expansion : ∀ j x, B.vec j x = (∑ k, column B f j k * f k x) + residual B f j x
  bounded : ∀ j k, |column B f j k| < 2
  smooth : ∀ j, Smooth 1 (residual B f j)
  l2 : ∀ j, j < Fintype.card ι →
    pair g (residual B f j) (residual B f j) ≤ H / L
  energy : ∀ j, j < Fintype.card ι → dirichlet g (residual B f j) ≤ H / L

@[expose] def budget (K : Constants) (P γ : ℝ) :=
  |loss K.N γ * P| + (K.C + K.N * (K.N * (2 * P) : ℝ))

theorem budget_pos (K : Constants) (h : 0 < P) (γ : ℝ) : 0 < budget K P γ := by
  have := K.upper
  unfold budget
  positivity

theorem approximate [Nonempty M] (h : Tests g f (P / L)) (hP : 0 < P)
    (e : Estimates B L K) (hn : K.N = Fintype.card ι)
    (hγ : 0 < γ) (hg : γ ≤ B.value K.N) :
    Approximation B f L (budget K P γ) := by
  have hp := K.upper
  have hl := e.pos
  refine ⟨decomposition _ _, h.bounded B, h.remainder_smooth B, ?_, ?_⟩
  · intro j hj
    rw [← hn] at hj
    refine (h.l2 B hγ hg hn hj).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans <|
      le_add_of_nonneg_right (by positivity)) hl.le
  intro j hj
  rw [← hn] at hj
  have hv : B.value j ≤ K.C / L := by
    rcases j.eq_zero_or_pos with h₀|h₀
    · rw [h₀, B.value_zero]; positivity
    exact (e.bounds _ h₀).2 hj
  apply (h.remainder_energy B j).trans
  rw [← hn, budget, add_div, add_div K.C, mul_div_assoc, mul_div_assoc, mul_div_assoc]
  exact (add_le_add_left hv _).trans (le_add_of_nonneg_left (by positivity))

end Correlation
end ArchimedeanHeightPairing

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry.Snc Resolution
open scoped Classical

namespace Branches.Labels

variable {R : Resolution B Y D 0} {A : Branches B R.π}
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    (L : A.Labels)

open Correlation

variable [MeasurableSpace X] [BorelSpace X]

variable [SecondCountableTopology X]

theorem approximate_eigenfunctions (h : Reduced D) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      ∀ W : Eigenbasis G.g, Approximation W (fun C => L.upsilon C s) (logLength s) H := by
  obtain ⟨K, hn, hK⟩ := uniform_estimates D
  obtain ⟨γ, hg, hgap⟩ := uniform_spectral_gap D one_pos
  obtain ⟨P, hp, hP⟩ := L.uniform_tests
  refine ⟨_, budget_pos K hp γ, ?_⟩
  filter_upwards [hP, admissible_near R.inside, eventually_nhdsWithin_of_eventually_nhds
    (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/2))] with s hs ha hd G
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  dsimp only
  intro W
  have ht : ‖s + (0 : ℂ)‖ ≤ 1 / 2 := by rw [add_zero]; exact (mem_ball_zero_iff.mp hd).le
  have he := hK _ ha.2.1 ht G W
  rw [show logLength (s + 0) = logLength s by rw [add_zero]] at he
  have hw := hgap _ ha.2.1 ht
  rw [G.realizes.frequency_eq one_pos, ← W.value_eq, ← hn] at hw
  exact approximate (hs G) hp he (hn.trans (count_reduced h)) hg hw

end Branches.Labels
end ArchimedeanHeightPairing
