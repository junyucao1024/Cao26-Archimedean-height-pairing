module

public import ArchimedeanHeightPairing.Primitive.Global
import Mathlib.Tactic

/-!
# A strict subharmonic test on a punctured plane

A holomorphic polynomial vanishes at the excluded points. Multiplying
a positive exponential by its squared norm forces its positive maxima
away from these points. The logarithm supplies a harmonic correction.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {α β Ω : Form E X} {f : X → ℝ} {x : X}
    {S : Symplectic E X} {A B : FormField V X 2}


namespace SphereMaximum

open Lelong

variable {g : ℂ → ℝ} {Q : ℂ → ℂ} {x : ℂ}

theorem local_max (hg : ContDiffAt ℝ ∞ g x) (hm : IsLocalMax g x) : 0 ≤ dd g x := by
  have hd : ContDiffAt ℝ 2 (g ∘ toLine.symm) (toLine x) := by
    have he : ContDiffAt ℝ ∞ g (toLine.symm (toLine x)) := by rwa [toLine.symm_apply_apply]
    exact (he.comp _ ((fromLine_analytic.of_le (m := ∞) (by simp)).restrict_scalars
      ℝ).contDiffAt).of_le (by simp)
  have hm' : IsLocalMax (g ∘ toLine.symm) (toLine x) := by
    have h : IsLocalMax g (toLine.symm (toLine x)) := by rwa [toLine.symm_apply_apply]
    exact h.comp_continuous toLine.symm.continuous.continuousAt
  have h := (isNonneg_neg_ddbar_of_isLocalMax hd hm').2 axis
  rw [neg_apply,ddbar_eval hd] at h
  have hn : 0 ≤ minusDDC (g ∘ toLine.symm) (toLine x) axis :=
    div_nonneg (by linarith) (by positivity)
  have he : ContDiffAt ℝ ∞ g (toLine.symm (toLine x)) := by rwa [toLine.symm_apply_apply]
  rwa [minusDDC_comp he fromLine_analytic.contDiffAt,fromLine_axis,
    toLine.symm_apply_apply] at hn

@[expose] def penalty (Q : ℂ → ℂ) (w : ℂ) := square 0 w + ell (Q w)

theorem penalty_dd (hQ : ContDiffAt ℂ ω Q x) (hx : Q x ≠ 0) :
    ContDiffAt ℝ ∞ (penalty Q) x ∧ dd (penalty Q) x < 0 := by
  have hu := (ell_smooth hx).comp x (hol_smooth hQ.contMDiffAt).contDiffAt
  refine ⟨(smooth_square _).contDiffAt.add hu,?_⟩
  change minusDDC (fun z => square 0 z + (ell ∘ Q) z) x 1 < 0
  rw [minusDDC_add (smooth_square _).contDiffAt hu,minusDDC_ell hQ hx,
    add_zero,minusDDC,levi_square]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

@[expose] def test (g : ℂ → ℝ) (Q : ℂ → ℂ) (n : ℝ) (w : ℂ) :=
  Real.exp (n * g w + square 0 w) * ‖Q w‖^2

theorem positive {n : ℝ} (g : ℂ → ℝ) (hx : Q x ≠ 0) : 0 < test g Q n x := by
  unfold test; positivity

theorem log_test {n : ℝ} (g : ℂ → ℝ) (hx : Q x ≠ 0) :
    Real.log (test g Q n x) = n * g x + penalty Q x := by
  rw [test,Real.log_mul (by positivity) (by positivity),Real.log_exp,add_assoc]
  rfl

theorem excludes {n : ℝ} (hn : 0 ≤ n) (hg : ContDiffAt ℝ ∞ g x) (hd : dd g x ≤ 0)
    (hQ : ContDiffAt ℂ ω Q x) (hx : Q x ≠ 0) (hm : IsLocalMax (test g Q n) x) : False := by
  have hh : IsLocalMax (fun w => n * g w + penalty Q w) x := by
    filter_upwards [hQ.continuousAt.eventually (isOpen_ne.eventually_mem hx),hm] with y hy ht
    change n * g y + penalty Q y ≤ n * g x + penalty Q x
    rw [← log_test g hy,← log_test g hx]
    exact Real.log_le_log (positive g hy) ht
  obtain ⟨hc,hc'⟩ := penalty_dd hQ hx
  have he := local_max ((contDiffAt_const.mul hg).add hc) hh
  rw [dd,minusDDC_add (contDiffAt_const.mul hg) hc,minusDDC_mul hg] at he
  exact not_lt.mpr he (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hn hd) hc')

end SphereMaximum

end ArchimedeanHeightPairing.Elliptic
