module

public import ArchimedeanHeightPairing.Residual.Selection
import Mathlib.Tactic

/-!
# The trace of each selection extends by zero

The local constancy neighbourhood can be taken independently of the
parameter, the mode and the choice of ordered basis.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Branches.Selection

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {R : Resolution B Y D 0}
    {A : Branches B R.π} {i : A.Index} [T2Space X] [T2Space Y]
    [IsManifold 𝓘(ℂ,B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

open Central Correlation Resolution

variable (P : ∀ s, A.Selection s) (hr : Reduced D)
include hr


theorem continuous (hx : x ∈ reg D) : ContinuousAt (densityTotal P) x := by
  obtain ⟨K,hn,hK⟩ := uniform_estimates D
  obtain ⟨_,_,he⟩ := A.extended.approximate_eigenfunctions hr
  have ht : Tendsto D.π (𝓝 x) (𝓝 0) := hx.1 ▸ D.holomorphic.continuous.continuousAt
  rw [ContinuousAt,zero P hx.1,Metric.tendsto_nhds]
  intro ε hε
  let C := K.C * K.U / (2 * Real.pi)
  have ha : ∀ᶠ s in 𝓝[≠] (0:ℂ), ∀ z : level D.π (s+0),
      (∀ J, ∀ᶠ w in 𝓝 z, A.extended.upsilon J s w = A.extended.upsilon J s z) →
      |(P s).source z| < ε := by
    filter_upwards [admissible_near R.inside,he,
      (Real.tendsto_sqrt_atTop.comp tendsto_logLength).eventually (eventually_gt_atTop (C/ε)),
      eventually_nhdsWithin_of_eventually_nhds
        (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/2))] with s hs ha hl hd z hz
    rcases (P s).spec with ⟨_,h0⟩ | ⟨_,G,hG⟩
    · rwa [h0,Pi.zero_apply,abs_zero]
    let := G.atlas
    let := G.manifold
    let := G.compact
    obtain ⟨W,j,hj,hj',hv,ht⟩ := hG
    have hu : ‖s + (0 : ℂ)‖ ≤ 1 / 2 := by rw [add_zero]; exact (mem_ball_zero_iff.mp hd).le
    have hk := hK _ hs.2.1 hu G W
    rw [show logLength (s+0) = logLength s by rw [add_zero]] at hk
    have hi : j < K.N := by rwa [hn,count_reduced hr]
    rw [ht,hv]
    exact (residual_trace (ha G W) hk hj hi z hz).trans_lt
      ((div_lt_iff₀ (Real.sqrt_pos.mpr hk.pos)).mpr ((div_lt_iff₀' hε).mp hl))
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp ha),A.extended_germs hx] with y hy hg
  rw [dist_zero_right,Real.norm_eq_abs]
  by_cases he : D.π y = 0
  · rwa [zero P he,abs_zero]
  exact hy he ⟨y,(add_zero _).symm⟩ (hg _ he _ rfl)

theorem hypotheses : Hypotheses D (potential P) (densityTotal P) :=
  ⟨fun _ => continuous P hr,bounds P hr⟩

theorem integral_limit (ha : ∀ J, IsDegree D α J 0) :
    Tendsto (Fibre.integral D α (potential P)) (𝓝[≠] (0:ℂ)) (𝓝 0) :=
  harmonic_limit hr (hypotheses P hr) (fun _ hx => zero P hx.1) ha

end ArchimedeanHeightPairing.Branches.Selection
