module

public import ArchimedeanHeightPairing.Central.Gradient
public import ArchimedeanHeightPairing.Period.Vanish
public import TauCeti.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Tactic

/-!
# A removable puncture for finite Dirichlet energy

The complex gradient is a square-integrable holomorphic function.
Remove its singularity, integrate over the whole disc and recover
the original harmonic function up to a real constant.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

open InnerProductSpace

variable {c : ℂ} {r : ℝ} {p : ℂ → ℂ} {f : ℂ → ℝ}

theorem extend_gradient (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ p (ball c r \ {c}))
    (hi : IntegrableOn (fun z => ‖p z‖ ^ 2) (ball c r \ {c})) :
    ∃ g, DifferentiableOn ℂ g (ball c r) ∧ EqOn g p (ball c r \ {c}) := by
  let S := ball c r \ {c}
  let q := S.indicator p
  have ho : IsOpen S := isOpen_ball.sdiff isClosed_singleton
  have hS : ∀ᶠ z in 𝓝[≠] c, z ∈ S :=
    inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  have hi' : Integrable (fun z => ‖q z‖ ^ 2) := by
    apply ((integrable_indicator_iff ho.measurableSet).mpr hi).congr
    exact Eventually.of_forall fun z => by
      by_cases hz : z ∈ S
      · simp only [q,indicator_of_mem hz]
      · simp only [q,indicator_of_notMem hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  have ha' (z : ℂ) (hz : z ∈ S) : AnalyticAt ℂ q z :=
    (ha z hz).congr ((ho.eventually_mem hz).mono fun _ hw => (indicator_of_mem hw p).symm)
  have ht := Square.removable (hS.mono ha') hi'
  let g := Function.update q c (limUnder (𝓝[≠] c) q)
  have he (z : ℂ) (hz : z ∈ S) : g z = q z := Function.update_of_ne hz.2 _ _
  have hd (z : ℂ) (hz : z ∈ S) : DifferentiableAt ℂ g z :=
    ((ha' z hz).congr ((ho.eventually_mem hz).mono fun w hw => (he w hw).symm)).differentiableAt
  refine ⟨g,?_,fun z hz => (he z hz).trans (indicator_of_mem hz p)⟩
  intro z hz
  by_cases he' : z = c
  · subst z
    apply DifferentiableAt.differentiableWithinAt
    apply AnalyticAt.differentiableAt
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt (hS.mono hd)
    rw [← continuousWithinAt_compl_self,ContinuousWithinAt,show g c = _ from Function.update_self ..]
    exact ht.congr' (hS.mono fun w hw => (he w hw).symm)
  exact (hd z ⟨hz,he'⟩).differentiableWithinAt

theorem harmonic_extension (hr : 0 < r) (hh : HarmonicOnNhd f (ball c r \ {c}))
    (hi : IntegrableOn (grad f) (ball c r \ {c})) :
    ∃ g, HarmonicAt g c ∧ g =ᶠ[𝓝[≠] c] f := by
  obtain ⟨p,hp,he⟩ := extend_gradient (c := c) (p := complexGradient f) hr
    (fun z hz => _root_.HarmonicAt.analyticAt_complex_partial (hh z hz))
    (by simp_rw [gradient_norm]; exact hi)
  obtain ⟨F,hF⟩ := hp.isExactOn_ball.with_val_at c 0
  have hA : DifferentiableOn ℂ F (ball c r) := fun z hz =>
    (hF.2 z hz).differentiableAt.differentiableWithinAt
  let G := Complex.reCLM ∘ F
  let S := ball c r \ {c}
  have ho : IsOpen S := isOpen_ball.sdiff isClosed_singleton
  have hc : IsPreconnected S :=
    (TauCeti.isConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) c hr).isPreconnected
  have hd (z : ℂ) (hz : z ∈ S) : HasFDerivAt (f-G) (0 : ℂ →L[ℝ] ℝ) z := by
    have h₁ := ((hh z hz).1.differentiableAt two_ne_zero).hasFDerivAt
    have h₂ := Complex.reCLM.hasFDerivAt.comp z ((hF.2 z hz.1).hasFDerivAt.restrictScalars ℝ)
    convert h₁.sub h₂ using 1
    ext w
    simp [he hz,gradient_apply f,mul_comm]
  obtain ⟨k,hk⟩ := ho.exists_is_const_of_fderiv_eq_zero hc
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).fderiv)
  refine ⟨fun z => G z + k, ((hA.analyticOnNhd isOpen_ball) _ (mem_ball_self hr)).harmonicAt_re.add
    (harmonicAt_const _),?_⟩
  have hS : ∀ᶠ z in 𝓝[≠] c, z ∈ S :=
    inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  filter_upwards [hS] with z hz
  rw [← hk z hz,Pi.sub_apply,add_sub_cancel]

end ArchimedeanHeightPairing.Central
