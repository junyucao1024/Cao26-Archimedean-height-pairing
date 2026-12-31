module

public import ArchimedeanHeightPairing.Shift.Automorphism
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Tactic

/-!
# Local integration of a holomorphic volume density in the second variable
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Residue

open MeasureTheory Elliptic Two


variable {f : Plane → ℂ} {p : Plane}

/-- A primitive with a holomorphically varying first parameter. -/
@[expose] def primitive (p : Plane) (f : Plane → ℂ) (q : Plane) : ℂ :=
  (q.2 - p.2) * ∫ t : ℝ in 0..1, f (q.1,p.2 + t • (q.2 - p.2))

theorem analytic_primitive (hf : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (primitive p f) p := by
  let F : Plane × ℂ → ℂ := fun x => f (x.1.1,p.2 + x.2 * (x.1.2-p.2))
  let φ : ℝ → ℂ := fun t => ↑(max 0 (min t 1))
  let K := Complex.ofReal '' Icc (0:ℝ) 1
  have ha : ∀ y ∈ K, AnalyticAt ℂ F (p,y) := by
    intro y _
    apply hf.comp_of_eq (f := fun x : Plane × ℂ => (x.1.1,p.2 + x.2 * (x.1.2-p.2)))
    · apply ContDiffAt.analyticAt; fun_prop
    · simp
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hφ : ∀ t, φ t ∈ K := fun t => ⟨_,⟨le_max_left _ _,
    max_le zero_le_one (min_le_right t 1)⟩,rfl⟩
  have hg : Integrable (fun _ : ℝ => (1:ℂ)) (volume.restrict (Ioc 0 1)) :=
    integrable_const _
  have h := TauCeti.analyticAt_integral_smul hK (by unfold φ; fun_prop) hφ ha hg
  have hb : AnalyticAt ℂ (fun q : Plane => q.2-p.2) p := by
    apply ContDiffAt.analyticAt; fun_prop
  apply (hb.mul h).congr
  filter_upwards with q
  simp only [primitive,intervalIntegral.integral_of_le zero_le_one, Pi.mul_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp [φ,F,min_eq_left ht.2,max_eq_right ht.1.le,Complex.real_smul]

theorem derivative_primitive (hf : AnalyticAt ℂ f p) :
    ∀ᶠ q in 𝓝 p, HasDerivAt (fun w => primitive p f (q.1,w)) (f q) q.2 := by
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [ball_mem_nhds p hr] with q hq
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hq
  let F := fun w : ℂ => f (q.1,w)
  have hF : DifferentiableOn ℂ F (ball p.2 r) := by
    intro w hw
    have hd : AnalyticAt ℂ f (q.1,w) :=
      ha (by rw [mem_ball,Prod.dist_eq]; exact max_lt hq.1 hw)
    exact (hd.differentiableAt.comp w (hasFDerivAt_prodMk_right _ _).differentiableAt).differentiableWithinAt
  obtain ⟨g,hg⟩ := hF.isExactOn_ball
  apply ((hg q.2 hq.2).sub_const (g p.2)).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.eventually_mem (show q.2 ∈ ball p.2 r from hq.2)] with w hw
  have hseg : MapsTo (fun t : ℝ => p.2 + t • (w - p.2)) (Icc 0 1) (ball p.2 r) := by
    rw [← mapsTo_iff_image_subset.symm,← segment_eq_image']
    exact (convex_ball _ _).segment_subset (mem_ball_self hr) hw
  have ht := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (z₀ := p.2) (z₁ := w-p.2) (hF.continuousOn.comp (by fun_prop) hseg)
    (fun t ht => hg _ (hseg ht))
  simpa only [primitive, smul_eq_mul, add_sub_cancel, F, Function.comp_def] using ht

theorem normalize (hf : AnalyticAt ℂ f p) :
    ∃ ρ : Plane → Plane, ContDiffAt ℂ ω ρ p ∧ ∀ᶠ q in 𝓝 p, jac ρ q = f q := by
  have h := analytic_primitive hf
  refine ⟨fun q => (q.1,primitive p f q),contDiffAt_fst.prodMk h.contDiffAt,?_⟩
  filter_upwards [h.eventually_analyticAt,derivative_primitive hf] with q hq hd
  have h₁ := hq.differentiableAt.hasFDerivAt
  have h₂ := h₁.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
  have hv : fderiv ℂ (primitive p f) q vert = f q := h₂.hasDerivAt.unique hd
  rw [jac, (hasFDerivAt_fst.prodMk h₁).fderiv, Two.det]
  simp [horiz, show (fderiv ℂ (primitive p f) q) (0,1) = f q from hv, vert]

end ArchimedeanHeightPairing.Residue
