module

public import ArchimedeanHeightPairing.Hodge.Closed
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

/-!
# Uniqueness of global potentials up to a constant

The disc maximum principle is the ordinary maximum modulus principle
applied to the exponential of a holomorphic function whose real part
is the harmonic potential. Apply it to lines in a chart.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {s w z : ℂ} {α β Ω : Form E X} {f : X → ℝ}

open InnerProductSpace ArchimedeanHeightPairing.LocalGeometry.TestFunction

namespace Pluri

theorem harmonic {g : ℂ → ℝ} {U : Set ℂ} (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (h : ∀ z ∈ U, minusDDC g z 1 = 0) : HarmonicOnNhd g U := by
  intro z hz
  refine ⟨(hg.contDiffAt (ho.mem_nhds hz)).of_le (by simp),?_⟩
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  filter_upwards [ho.eventually_mem hz] with w hw
  have he := h w hw
  rw [minusDDC, div_eq_zero_iff] at he
  have ht := neg_eq_zero.mp (he.resolve_right (by positivity))
  simpa [levi,second,iteratedFDeriv_two_apply] using ht

theorem disc {g : ℂ → ℝ} (hg : HarmonicOnNhd g (ball 0 2)) (hm : ∀ z ∈ ball (0:ℂ) 2,
    g z ≤ g 0) : g 1 = g 0 := by
  obtain ⟨p,hp,he⟩ := hg.exists_analyticOnNhd_ball_re_eq
  have h₀ : (0:ℂ) ∈ ball (0:ℂ) 2 := mem_ball_self (by norm_num)
  have h₁ : (1:ℂ) ∈ ball (0:ℂ) 2 := by simp
  let q := Complex.exp ∘ p
  have hd : DifferentiableOn ℂ q (ball 0 2) := Complex.differentiable_exp.comp_differentiableOn
    hp.differentiableOn
  have hh (z) (hz : z ∈ ball 0 2) : ‖q z‖ = Real.exp (g z) := by
    rw [← he hz,← Complex.norm_exp];rfl
  have e := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm isPreconnected_ball isOpen_ball
    hd h₀ (fun z hz => (hh z hz).trans_le ((Real.exp_le_exp.mpr (hm z hz)).trans_eq
      (hh _ h₀).symm)) h₁
  exact Real.exp_injective ((hh _ h₁).symm.trans ((congrArg norm e).trans (hh _ h₀)))

@[expose] def Zero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    (f : X → ℝ) := ∀ (q : ℂ → X) z, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω q z →
      minusDDC (f ∘ q) z 1 = 0

theorem Zero.at_max (h : Zero E f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) {x : X}
    (hm : ∀ y, f y ≤ f x) : ∀ᶠ y in 𝓝 x, f y = f x := by
  let d := chartAt E x
  have hx : x ∈ d.source := mem_chart_source _ _
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (d.open_target.mem_nhds (d.map_source hx))
  filter_upwards [d.open_source.eventually_mem hx,(d.continuousAt hx).eventually
    (ball_mem_nhds (d x) (half_pos hr))] with y hy hy'
  let q := fun z : ℂ => d x + z • (d y - d x)
  let p := d.symm ∘ q
  have hp (z) (hz : z ∈ ball (0:ℂ) 2) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω p z := by
    have ht : q z ∈ d.target := by
      apply hb
      rw [mem_ball,dist_eq_norm]
      unfold q
      rw [add_sub_cancel_left,norm_smul,← dist_eq_norm]
      nlinarith [mem_ball_zero_iff.mp hz, mem_ball.mp hy', dist_nonneg (x := d y) (y := d x)]
    have hq : ContDiffAt ℂ ω q z :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact (contMDiffOn_chart_symm.contMDiffAt (d.open_target.mem_nhds ht)).comp z hq.contMDiffAt
  have h₀ : p 0 = x := by simp [p,q,d.left_inv hx]
  have h₁ : p 1 = y := by simp [p,q,d.left_inv hy]
  have hg : ContDiffOn ℝ ∞ (f ∘ p) (ball 0 2) := fun z hz =>
    ((hf _).comp z (hol_smooth (hp z hz))).contDiffAt.contDiffWithinAt
  have he := disc (harmonic isOpen_ball hg (fun _ hz => h _ _ (hp _ hz)))
    (by intro z _; simp only [Function.comp_apply,h₀];exact hm _)
  simpa only [Function.comp_apply,h₀,h₁] using he

theorem Zero.constant [CompactSpace X] [PreconnectedSpace X] [Nonempty X]
    (h : Zero E f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) : ∃ c, ∀ x, f x = c := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous.continuousOn
  have hc : IsClopen (f ⁻¹' {f x}) := by
    refine ⟨isClosed_singleton.preimage hf.continuous,isOpen_iff_mem_nhds.mpr ?_⟩
    intro y hy
    change f y = f x at hy
    have he := h.at_max hf (x := y) (fun z => (hx (mem_univ z)).trans_eq hy.symm)
    exact he.mono fun _ e => e.trans hy
  exact ⟨f x,fun y => (show y ∈ f ⁻¹' {f x} by rw [hc.eq_univ ⟨x,rfl⟩];trivial)⟩

end Pluri
end ArchimedeanHeightPairing
