module

public import ArchimedeanHeightPairing.Cubic.Series
import Mathlib.Tactic

/-!
# Holomorphic changes of variables at a multiplicative fibre
-/

public section
noncomputable section

open Set Filter Metric TauCeti WeierstrassCurve
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Cubic

variable {n k : ℕ} {s q t z w u v d : ℂ}


/-- Only the two modular invariants and the scale are needed to
identify two equations in the prescribed coordinates. -/
structure Match (W : WeierstrassCurve ℂ) (q d : ℂ) : Prop where
  nz : d ≠ 0
  four : d ^ 4 * A q = W.c₄
  six : d ^ 6 * B q = W.c₆

@[expose] def shift (a d : ℂ) := (d ^ 2 - a ^ 2) / 12

@[expose] def change (a : ℂ) (hd : d ≠ 0) : VariableChange ℂ where
  u := Units.mk0 d hd
  r := shift a d
  s := (d - a) / 2
  t := -(a * shift a d) / 2

theorem ext_of_invariants {W V : WeierstrassCurve ℂ}
    (h₁ : W.a₁ = V.a₁) (h₂ : W.a₂ = V.a₂) (h₃ : W.a₃ = V.a₃)
    (h₄ : W.c₄ = V.c₄) (h₆ : W.c₆ = V.c₆) : W = V := by
  simp only [c₄,c₆,b₂,b₄,b₆,h₁,h₂,h₃] at h₄ h₆
  have h : W.a₄ = V.a₄ := by linear_combination -h₄ / 48
  rw [h] at h₆
  exact WeierstrassCurve.ext h₁ h₂ h₃ h (by linear_combination -h₆ / 864)

theorem Match.curve {W : WeierstrassCurve ℂ} (h : Match W q d)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    change W.a₁ h.nz • W = complexTateCurve q := by
  have hd := h.nz
  apply ext_of_invariants
  · rw [variableChange_a₁,complexTateCurve_a₁]
    simp only [change,Units.val_inv_eq_inv_val,Units.val_mk0]
    field_simp
    ring
  · rw [variableChange_a₂,complexTateCurve_a₂,h₂]
    simp only [change,shift]
    ring
  · rw [variableChange_a₃,complexTateCurve_a₃,h₃]
    simp only [change]
    ring
  · rw [variableChange_c₄,← h.four]
    simp only [change,Units.val_inv_eq_inv_val,Units.val_mk0,A]
    field_simp
  · rw [variableChange_c₆,← h.six]
    simp only [change,Units.val_inv_eq_inv_val,Units.val_mk0,B]
    field_simp

theorem solve {f : ℂ → ℂ} (ha : AnalyticAt ℂ f z) (hn : deriv f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f z) ∧ g (f z) = z ∧
      HasDerivAt g (deriv f z)⁻¹ (f z) ∧ ∀ᶠ w in 𝓝 (f z), f (g w) = w :=
  ⟨_,ha.analyticAt_localInverse hn,(ha.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds,
    (ha.hasStrictDerivAt.to_localInverse hn).hasDerivAt,ha.hasStrictDerivAt.eventually_right_inverse hn⟩

theorem fourth_root {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (h₀ : f 0 = 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 1 ∧ ∀ᶠ w in 𝓝 0, g w ^ 4 = f w := by
  have hd : deriv (fun z : ℂ => z ^ 4) 1 ≠ 0 := by
    rw [(hasDerivAt_pow 4 (1:ℂ)).deriv]; norm_num
  obtain ⟨g,hg,hg₀,_,he⟩ := solve (analyticAt_id.pow 4) hd
  simp only [Pi.pow_apply,id_eq,one_pow] at hg hg₀ he
  rw [← h₀] at hg he
  exact ⟨g ∘ f,hg.comp ha,by rw [Function.comp_apply,h₀,hg₀],ha.continuousAt.eventually he⟩

theorem choose_sign {a b : ℂ → ℂ} (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (ha₀ : a 0 = -1) (hb₀ : b 0 = -1) (he : ∀ᶠ t in 𝓝 0, a t ^ 2 = b t ^ 2) :
    a =ᶠ[𝓝 0] b := by
  filter_upwards [(ha.add hb).eventually_ne (show a 0 + b 0 ≠ 0 by norm_num [ha₀,hb₀]),he] with z hz h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact h
  exact (hz (show a z + b z = 0 by rw [h,neg_add_cancel])).elim

theorem match_scale {W : ℂ → WeierstrassCurve ℂ} {Q : ℂ → ℂ}
    (ha : AnalyticAt ℂ (fun s => (W s).c₄) 0) (hb : AnalyticAt ℂ (fun s => (W s).c₆) 0)
    (ha₀ : (W 0).c₄ = 1) (hb₀ : (W 0).c₆ = -1)
    (hq : AnalyticAt ℂ Q 0) (hq₀ : Q 0 = 0)
    (he : ∀ᶠ t in 𝓝 0, inverseJ (Q t) = ratio (fun s => (W s).c₄) (fun s => (W s).c₆) t) :
    ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0 = 1 ∧
      ∀ᶠ t in 𝓝 0, Match (W t) (Q t) (D t) := by
  have hA := (A_analytic (q := Q 0) (by simp [hq₀])).comp hq
  have hB := (B_analytic (q := Q 0) (by simp [hq₀])).comp hq
  obtain ⟨D,hD,hD₀,hd⟩ := fourth_root (ha.div hA (by simp [hq₀])) (by simp [ha₀,hq₀])
  have hn : ∀ᶠ t in 𝓝 0, A (Q t) ≠ 0 := hA.continuousAt.eventually_ne (by simp [hq₀])
  have hu := hD.continuousAt.eventually_ne (show D 0 ≠ 0 by simp [hD₀])
  have h₄ : ∀ᶠ t in 𝓝 0, D t ^ 4 * A (Q t) = (W t).c₄ := by
    filter_upwards [hd,hn] with t ht hn'
    exact (eq_div_iff hn').mp ht
  have h₆ : ∀ᶠ t in 𝓝 0, D t ^ 6 * B (Q t) = (W t).c₆ := by
    refine choose_sign ((hD.pow 6).mul hB).continuousAt hb.continuousAt
      (by simp [hD₀,hq₀]) hb₀ ?_
    filter_upwards [he,hu,hn,h₄] with t ht hu' hn' heq
    simp only [inverseJ,ratio,← heq] at ht
    field_simp at ht
    linear_combination -ht
  exact ⟨D,hD,hD₀,by
    filter_upwards [hu,h₄,h₆] with t hn' h₁ h₂
    exact ⟨hn',h₁,h₂⟩⟩

end ArchimedeanHeightPairing.Cubic
