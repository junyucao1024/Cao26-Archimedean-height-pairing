module

public import ArchimedeanHeightPairing.Tate.Local
import Mathlib.Tactic

/-!
# The annulus chart through the central fibre
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Tate

open ArchimedeanHeightPairing.NonHolder.Core

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

variable {D : Degeneration E X 1} {r R : ℝ} {a : ℝ → ℝ} {z s : ℂ}

/-- The annular chart in Lemma B.1. Its inverse need only be continuous
for the support argument, including on the singular fibre. -/
structure Tube (D : Degeneration E X 1) (r R : ℝ) where
  inner : 1 < r
  outer : r < R
  U : Set X
  opened : IsOpen U
  Z : X → ℂ
  hol : ∀ x ∈ U, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω Z x
  ann : ∀ x ∈ U, Z x ∈ annulus r R
  P : ℂ → ℂ → X
  cont : ContinuousOn (Function.uncurry P) (ball 0 1 ×ˢ annulus r R)
  chart : ∀ s : ℂ, ‖s‖ < 1 → ∀ z ∈ annulus r R, P s z ∈ U ∧ D.π (P s z) = s ∧ Z (P s z) = z
  inverse : ∀ x ∈ U, P (D.π x) (Z x) = x

namespace Tube

variable (A : Tube D r R) {x : X}

theorem nz (hr : 1 < r) (hz : z ∈ annulus r R) : z ≠ 0 :=
  norm_pos_iff.mp ((zero_lt_one.trans hr).trans hz.1)

@[expose] def kernel (a : ℝ → ℝ) (z : ℂ) :=
  a (Real.log ‖z‖) / (4 * Real.pi * ‖z‖ ^ 2)

@[expose] def primitive (a : ℝ → ℝ) (z : ℂ) := (-1 : ℝ) * secondAntideriv a (Real.log ‖z‖)

open ArchimedeanHeightPairing.NonHolder.AppendixB

theorem smooth (ha : IsZeroMeanBumpOn r R a) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (primitive a) z :=
  contDiffAt_const.mul ((contDiff_secondAntideriv ha).contDiffAt.comp z
    (contDiffOn_log_norm_cStar.contDiffAt (isOpen_ne.mem_nhds hz)))

theorem radial (ha : IsZeroMeanBumpOn r R a) (hz : z ≠ 0) :
    minusDDC (primitive a) z 1 = kernel a z := by
  have hh : ContDiffAt ℝ ∞ (fun w : ℂ => secondAntideriv a (Real.log ‖w‖)) z :=
    (contDiff_secondAntideriv ha).contDiffAt.comp z
      (contDiffOn_log_norm_cStar.contDiffAt (isOpen_ne.mem_nhds hz))
  unfold primitive
  rw [minusDDC_mul hh, density_eq, ddcDensity1D_radial_log
    (contDiff_secondAntideriv ha) hz, deriv_deriv_secondAntideriv ha, kernel]
  ring

theorem support (hr : 1 < r) (hR : r < R) (ha : IsZeroMeanBumpOn r R a) (hz : kernel a z ≠ 0) :
    z ∈ annulus r R := by
  have he : a (Real.log ‖z‖) ≠ 0 := fun he => hz (by rw [kernel,he,zero_div])
  have h := ha.2.2.1 (subset_tsupport a (show Real.log ‖z‖ ∈ Function.support a from he))
  have h₁ := zero_lt_one.trans hr
  have h₂ : 0 < ‖z‖ := by
    rcases (norm_nonneg z).eq_or_lt with e|e
    · have h' := h.1
      rw [← e,Real.log_zero] at h'
      exact ((Real.log_pos hr).not_ge h'.le).elim
    · exact e
  have h₃ := h₁.trans hR
  exact ⟨(Real.log_lt_log_iff h₁ h₂).mp h.1,(Real.log_lt_log_iff h₂ h₃).mp h.2⟩

theorem compact_support (hr : 1 < r) (hR : r < R) (ha : IsZeroMeanBumpOn r R a) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ annulus r R ∧ ∀ z, kernel a z ≠ 0 → z ∈ K := by
  obtain ⟨d,hd,_,hs⟩ := zeroMeanBump_exists_margin hr hR ha
  let l := Real.exp (Real.log r + d)
  let u := Real.exp (Real.log R - d)
  refine ⟨{z | l ≤ ‖z‖} ∩ closedBall 0 u,
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm),?_,?_⟩
  · intro w hw
    have hr' : r < l := by
      change r < Real.exp _
      exact (Real.exp_log (zero_lt_one.trans hr)).symm.trans_lt
        (Real.exp_lt_exp.mpr (lt_add_of_pos_right _ hd))
    have hu : u < R := (Real.exp_lt_exp.mpr (sub_lt_self _ hd)).trans_eq
      (Real.exp_log (zero_lt_one.trans (hr.trans hR)))
    exact ⟨hr'.trans_le hw.1, (mem_closedBall_zero_iff.mp hw.2).trans_lt hu⟩
  intro w hw
  have hs' := support hr hR ha hw
  have he : a (Real.log ‖w‖) ≠ 0 := fun he => hw (by rw [kernel,he,zero_div])
  have h := hs (subset_tsupport a (show Real.log ‖w‖ ∈ Function.support a from he))
  have h' := Real.exp_log ((zero_lt_one.trans hr).trans hs'.1)
  exact ⟨((Real.exp_lt_exp.mpr h.1).trans_eq h').le,mem_closedBall_zero_iff.mpr
    (h'.symm.trans_lt (Real.exp_lt_exp.mpr h.2)).le⟩

variable [T2Space X]

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem away (ha : IsZeroMeanBumpOn r R a) (hx : x ∉ A.U) :
    ∀ᶠ y in 𝓝 x, y ∈ A.U → kernel a (A.Z y) = 0 := by
  obtain ⟨K,hK,hK',hs⟩ := compact_support A.inner A.outer ha
  obtain ⟨d,hd,hd'⟩ := exists_between (D.disc x)
  let S := closedBall (0:ℂ) d ×ˢ K
  have hsub : S ⊆ ball (0:ℂ) 1 ×ˢ annulus r R :=
    prod_mono (closedBall_subset_ball hd') hK'
  have h := ((isCompact_closedBall _ _).prod hK).image_of_continuousOn (A.cont.mono hsub)
  have ht : x ∉ Function.uncurry A.P '' S := by
    rintro ⟨⟨s,z⟩,hw,rfl⟩
    exact hx (A.chart s (mem_ball_zero_iff.mp (hsub hw).1) z (hsub hw).2).1
  have ht' := D.holomorphic.continuous.continuousAt.eventually
    (isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr hd))
  filter_upwards [h.isClosed.isOpen_compl.eventually_mem ht, ht'] with y hy hy'
  intro hu
  by_contra hn
  exact hy ⟨(D.π y,A.Z y),⟨ball_subset_closedBall hy',hs _ hn⟩,A.inverse _ hu⟩

end Tube
end ArchimedeanHeightPairing.Tate
