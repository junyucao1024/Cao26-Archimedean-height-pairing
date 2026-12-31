module

public import ArchimedeanHeightPairing.Cubic.Periods
public import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Topology.Algebra.Module.Determinant
import Mathlib.Tactic

/-!
# A local analytic choice of parameters on every smooth cubic
-/

public section
noncomputable section

open Set Filter Metric TauCeti WeierstrassCurve
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Cubic

variable {n k : ℕ} {s q t z w u v d : ℂ}


open Elliptic.Two Tate

@[expose] def periods (x : Plane) : Plane := (x.2 ^ 4 * four x.1,x.2 ^ 6 * six x.1)

theorem periods_analytic (hz : 0 < z.im) : AnalyticAt ℂ periods (z,d) := by
  have h₄ := (four_analytic hz).comp (f := Prod.fst) (x := (z,d)) analyticAt_fst
  have h₆ := (six_analytic hz).comp (f := Prod.fst) (x := (z,d)) analyticAt_fst
  exact ((analyticAt_snd.pow 4).mul h₄).prod ((analyticAt_snd.pow 6).mul h₆)

theorem periods_horizontal (hz : 0 < z.im) :
    fderiv ℂ periods (z,d) horiz = (d^4 * deriv four z,d^6 * deriv six z) := by
  have h := (periods_analytic (d := d) hz).differentiableAt.hasFDerivAt
  exact (h.comp_hasDerivAt (f := fun w => (w,d)) z
    ((hasDerivAt_id' z).prodMk (hasDerivAt_const z d))).unique
    ((((four_analytic hz).differentiableAt.hasDerivAt).const_mul (d^4)).prodMk
      (((six_analytic hz).differentiableAt.hasDerivAt).const_mul (d^6)))

theorem periods_vertical (hz : 0 < z.im) :
    fderiv ℂ periods (z,d) vert = (4 * d ^ 3 * four z,6 * d ^ 5 * six z) := by
  have h := (periods_analytic (d := d) hz).differentiableAt.hasFDerivAt
  apply (h.comp_hasDerivAt (f := fun w => (z,w)) d
    ((hasDerivAt_const d z).prodMk (hasDerivAt_id' d))).unique
  simpa using! (((hasDerivAt_pow 4 d).mul_const (four z)).prodMk
    ((hasDerivAt_pow 6 d).mul_const (six z)))

theorem periods_invertible (hz : 0 < z.im) (hd : d ≠ 0) :
    (fderiv ℂ periods (z,d)).IsInvertible := by
  rw [ContinuousLinearMap.isInvertible_iff_isUnit_det,isUnit_iff_ne_zero,det,
    periods_horizontal hz,periods_vertical hz]
  convert mul_ne_zero (pow_ne_zero 9 hd) (determinant hz) using 1
  ring

theorem periods_inverse (hz : 0 < z.im) (hd : d ≠ 0) :
    ∃ g : Plane → Plane, AnalyticAt ℂ g (periods (z,d)) ∧ g (periods (z,d)) = (z,d) ∧
      ∀ᶠ y in 𝓝 (periods (z,d)), periods (g y) = y := by
  obtain ⟨e,he⟩ := periods_invertible hz hd
  have ha := periods_analytic (d := d) hz
  have h : HasStrictFDerivAt periods (e : Plane →L[ℂ] Plane) (z,d) := by
    rw [he]
    exact ha.hasStrictFDerivAt
  exact ⟨_,h.analyticAt_localInverse ha,h.localInverse_apply_image,h.eventually_right_inverse⟩

@[expose] def invariants (n : ℕ) (s : ℂ) : Plane := ((model n s).c₄,(model n s).c₆)

theorem invariants_analytic (n : ℕ) (s : ℂ) : AnalyticAt ℂ (invariants n) s := by
  unfold invariants
  simp_rw [model_c₄,model_c₆]
  apply AnalyticAt.prod <;> fun_prop

/-- There is no restriction on the j-invariant. The chosen scale and
the nome are simultaneously holomorphic through elliptic points. -/
theorem regular_model (h : (model n s).IsElliptic) :
    ∃ Q D : ℂ → ℂ, AnalyticAt ℂ Q s ∧ AnalyticAt ℂ D s ∧ Q s ≠ 0 ∧
      ∀ᶠ w in 𝓝 s, Suitable n w (Q w) (D w) := by
  obtain ⟨τ,d,hτ,hd⟩ := initial (model n s)
  have he : periods (τ,d) = invariants n s := Prod.ext hd.four hd.six
  obtain ⟨g,hg,hg₀,hi⟩ := periods_inverse hτ hd.nz
  rw [he] at hg hg₀ hi
  let f := g ∘ invariants n
  have hf : AnalyticAt ℂ f s := hg.comp (invariants_analytic n s)
  have h₀ : f s = (τ,d) := hg₀
  have hv := (hf.continuousAt.snd).eventually_ne (show (f s).2 ≠ 0 by rw [h₀]; exact hd.nz)
  have hu := (hf.continuousAt.fst.im).eventually (lt_mem_nhds
    (show 0 < (f s).1.im by rw [h₀]; exact hτ))
  refine ⟨fun w => nome (f w).1,fun w => (f w).2,(nome_analytic _).comp (analyticAt_fst.comp hf),
    analyticAt_snd.comp hf,nome_ne _,?_⟩
  filter_upwards [hu,hv,(invariants_analytic n s).continuousAt.eventually hi] with w hw hn hw'
  have ha : periods (f w) = invariants n w := hw'
  exact ⟨⟨hn,congrArg Prod.fst ha,congrArg Prod.snd ha⟩,(nome_upper _).mpr hw,
    fun hq => (nome_ne _ hq).elim⟩

end ArchimedeanHeightPairing.Cubic
