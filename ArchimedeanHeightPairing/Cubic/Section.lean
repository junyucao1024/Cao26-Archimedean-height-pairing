module

public import ArchimedeanHeightPairing.Cubic.Implicit
import Mathlib.Tactic

/-!
# Identification of the marked section in the relative Tate coordinates
-/

public section
noncomputable section

open Set Filter Metric TauCeti WeierstrassCurve
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Cubic

variable {n k : ℕ} {s q t z w u v d : ℂ}


open ArchimedeanHeightPairing.NonHolder.Core

theorem Band.not_period {q z : ℂˣ} (h : Band (q:ℂ) (z:ℂ)) (hz : (z:ℂ) ≠ 1) :
    z ∉ Subgroup.zpowers q := by
  rintro ⟨k,rfl⟩
  have ht := h.small
  have hp := norm_pos_iff.mpr q.ne_zero
  have hm := h.minus
  have hl := h.plus
  dsimp only at hl hm hz
  rw [Units.val_zpow_eq_zpow_val,norm_mul,norm_zpow,mul_comm,← zpow_add_one₀ hp.ne'] at hl
  rw [Units.val_zpow_eq_zpow_val,← zpow_neg,norm_mul,norm_zpow,mul_comm,← zpow_add_one₀ hp.ne'] at hm
  have hk : k = 0 := by
    have := (zpow_lt_one_iff_right_of_lt_one₀ hp ht).mp hl
    have := (zpow_lt_one_iff_right_of_lt_one₀ hp ht).mp hm
    omega
  simp [hk] at hz

theorem Band.rep (hq : q ≠ 0) (h : ‖q‖ < 1) (hz : z ≠ 0) :
    ∃ k : ℤ, Band q (q ^ k * z) := by
  obtain ⟨k,hk,_⟩ := Tate.representative one_pos hq h hz
  have hl : 1 ≤ ‖q ^ k * z‖ := hk.1
  have hu : ‖q ^ k * z‖ < ‖q‖⁻¹ := by simpa using hk.2
  refine ⟨k,h,mul_ne_zero (zpow_ne_zero _ hq) hz,?_,?_⟩
  · rw [norm_mul]
    simpa [hq] using mul_lt_mul_of_pos_left hu (norm_pos_iff.mpr hq)
  rw [norm_mul,norm_inv,← div_eq_mul_inv]
  exact (div_lt_one (one_pos.trans_le hl)).mpr (h.trans_le hl)

theorem Band.nonsingular (h : Band q z) (hq : q ≠ 0) (hz : z ≠ 1) :
    (complexTateCurve q).toAffine.Nonsingular (X q z) (Y q z) := by
  let a := Units.mk0 q hq
  let b := Units.mk0 z h.nz
  change (complexTateCurve a).toAffine.Nonsingular (X a b) (Y a b)
  rw [X_eq a b h.small,Y_eq a b h.small]
  exact nonsingular_complexTateCurve a b h.small (Band.not_period h hz)

theorem Match.coordinates {W : WeierstrassCurve ℂ} (h : Match W q d)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (hB : Band q z) (hq : q ≠ 0) (hz : z ≠ 1) :
    W.toAffine.Nonsingular (U W.a₁ d q z) (V W.a₁ d q z) := by
  apply (Affine.variableChange_nonsingular W (change W.a₁ h.nz) (X q z) (Y q z)).mpr
  rw [h.curve h₂ h₃]
  exact hB.nonsingular hq hz

theorem section_choice (h : (model n s).toAffine.Equation 2 v) :
    v = -4 + s ^ 6 ∨ v = 2 - s ^ 6 := by
  rw [Affine.equation_iff] at h
  simp only [model,normal] at h
  have he : (v - (-4 + s ^ 6)) * (v - (2 - s ^ 6)) = 0 := by linear_combination h
  simpa only [mul_eq_zero,sub_eq_zero] using he

theorem solve_both {Q D : ℂ → ℂ} (ha : AnalyticAt ℂ Q 0) (hb : AnalyticAt ℂ D 0)
    (hq : Q 0 = 0) (hd : D 0 = 1) (hm : ∀ᶠ s in 𝓝 0, Match (model n s) (Q s) (D s))
    (hn : ∀ᶠ s in 𝓝[≠] (0:ℂ), Q s ≠ 0) :
    ∃ μ : ℂ → ℂ, AnalyticAt ℂ μ 0 ∧ μ 0 = 2 ∧
      ∀ᶠ s in 𝓝 0, Band (Q s) (μ s) ∧ μ s ≠ 1 ∧
        U 1 (D s) (Q s) (μ s) = 2 ∧ V 1 (D s) (Q s) (μ s) = -4 + s ^ 6 := by
  obtain ⟨μ,hμ,h₀,he⟩ := solve_section ha hb hq hd
  have h : Band (Q 0) (μ 0) := by rw [hq,h₀]; exact Band.center (by norm_num)
  have h₁ : μ 0 ≠ 1 := by norm_num [h₀]
  have hy : ContinuousAt (fun s => V 1 (D s) (Q s) (μ s)) 0 := by
    have hx := ((h.analytic_X h₁).comp₂ ha hμ).continuousAt
    have hv := ((h.analytic_Y h₁).comp₂ ha hμ).continuousAt
    have hu := hb.continuousAt
    unfold V shift
    fun_prop
  have hj : ∀ᶠ s in 𝓝 0, V 1 (D s) (Q s) (μ s) ≠ 2 - s ^ 6 := by
    exact (hy.ne_iff_eventually_ne (g := fun s : ℂ => 2 - s ^ 6) (by fun_prop)).mp
      (by norm_num [hq,hd,h₀])
  have hq' := eventually_nhdsWithin_iff.mp hn
  refine ⟨μ,hμ,h₀,?_⟩
  filter_upwards [hm,he,hj,hq',hμ.continuousAt.eventually_ne h₁,
    (ha.prod hμ).continuousAt.eventually (Band.opened.eventually_mem h)] with s hs hu hn' hq'' hz hB
  refine ⟨hB,hz,hu,?_⟩
  by_cases hzero : s = 0
  · subst s; norm_num [hq,hd,h₀]
  have hw : (model n s).toAffine.Equation (U 1 (D s) (Q s) (μ s)) (V 1 (D s) (Q s) (μ s)) :=
    (hs.coordinates rfl rfl hB (hq'' hzero) hz).1
  rw [hu] at hw
  exact (section_choice hw).resolve_right hn'

end ArchimedeanHeightPairing.Cubic
