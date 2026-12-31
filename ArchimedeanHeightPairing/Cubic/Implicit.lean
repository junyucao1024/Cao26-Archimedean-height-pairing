module

public import ArchimedeanHeightPairing.Cubic.Coordinates
public import TauCeti.Analysis.Complex.ImplicitFunction
import Mathlib.Tactic

/-!
# Solving a holomorphic equation with one dependent variable
-/

public section
noncomputable section

open Set Filter Metric TauCeti WeierstrassCurve
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Cubic

variable {n k : ℕ} {s q t z w u v d : ℂ}


section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {x : E}

omit [FiniteDimensional ℂ E] in
theorem partial_invertible (ha : AnalyticAt ℂ f (x,z))
    (hd : HasDerivAt (fun w => f (x,w)) d z) (hn : d ≠ 0) :
    (fderiv ℂ f (x,z) ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible := by
  have h : HasFDerivAt (fun w => f (x,w))
      (fderiv ℂ f (x,z) ∘L ContinuousLinearMap.inr ℂ E ℂ) z :=
    ha.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right x z)
  have he : fderiv ℂ f (x,z) ∘L ContinuousLinearMap.inr ℂ E ℂ =
      ((ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ) (Units.mk0 d hn) : ℂ ≃L[ℂ] ℂ) :
        ℂ →L[ℂ] ℂ) := by
    rw [h.unique hd.hasFDerivAt]
    ext
    simp
  exact he ▸ ContinuousLinearMap.isInvertible_equiv

theorem implicit_value (ha : AnalyticAt ℂ f (x,z))
    (hd : HasDerivAt (fun w => f (x,w)) d z) (hn : d ≠ 0) {c : ℂ} (hc : f (x,z) = c) :
    ∃ g : E → ℂ, AnalyticAt ℂ g x ∧ g x = z ∧ (∀ᶠ y in 𝓝 x, f (y,g y) = c) ∧
      ∀ᶠ y in 𝓝 (x,z), f y = c ↔ g y.1 = y.2 := by
  obtain ⟨φ,hφ,h₀,hl,hr⟩ := exists_jointImplicitFunction_of_eventually_differentiableAt
    (ha.eventually_analyticAt.mono fun _ h => h.differentiableAt) (partial_invertible ha hd hn)
  subst c
  have hh : AnalyticAt ℂ (fun y : E => (y,f (x,z))) x := analyticAt_id.prod analyticAt_const
  refine ⟨fun y => φ (y,f (x,z)),hφ.self_of_nhds.comp (f := fun y : E => (y,f (x,z)))
    (x := x) hh,h₀,hh.continuousAt.eventually hl,?_⟩
  exact (show ContinuousAt (fun y : E × ℂ => (y,f (x,z))) (x,z) from
    continuousAt_id.prodMk_nhds continuousAt_const).eventually hr

end

/-- Affine coordinates in the target equation under the change of scale. -/
@[expose] def U (a d q z : ℂ) := d^2 * X q z + shift a d
@[expose] def V (a d q z : ℂ) :=
  d^3 * Y q z + d^2 * ((d-a)/2) * X q z + -(a * shift a d) / 2

@[simp] theorem U_zero (z : ℂ) : U 1 1 0 z = z / (1-z)^2 := by simp [U,shift]
@[simp] theorem V_zero (z : ℂ) : V 1 1 0 z = z^2 / (1-z)^3 := by simp [V,shift]

theorem U_first : HasDerivAt (U 1 1 0) (-3) 2 := by
  have h : U 1 1 0 = fun z => z / (1-z)^2 := funext U_zero
  rw [h]
  have hd := hasDerivAt_id' (2 : ℂ)
  convert hd.div ((hd.const_sub 1).pow 2) (by norm_num) using 1
  norm_num

variable {Q D : ℂ → ℂ}

theorem analytic_U (ha : AnalyticAt ℂ Q s) (hb : AnalyticAt ℂ D s)
    (h : Band (Q s) z) (hz : z ≠ 1) :
    AnalyticAt ℂ (fun x : Plane => U 1 (D x.1) (Q x.1) x.2) (s,z) := by
  have hq := ha.comp (f := Prod.fst) (x := (s,z)) analyticAt_fst
  have hd := hb.comp (f := Prod.fst) (x := (s,z)) analyticAt_fst
  have hx := (h.analytic_X hz).comp₂ (f := Q ∘ Prod.fst) (g := Prod.snd) (x := (s,z))
    hq analyticAt_snd
  exact ((hd.pow 2).mul hx).add (((hd.pow 2).sub analyticAt_const).div analyticAt_const
    (by norm_num))

theorem solve_section (ha : AnalyticAt ℂ Q 0) (hb : AnalyticAt ℂ D 0)
    (hq : Q 0 = 0) (hd : D 0 = 1) :
    ∃ μ : ℂ → ℂ, AnalyticAt ℂ μ 0 ∧ μ 0 = 2 ∧
      ∀ᶠ s in 𝓝 0, U 1 (D s) (Q s) (μ s) = 2 := by
  have h : Band (Q 0) 2 := hq.symm ▸ Band.center (by norm_num)
  obtain ⟨μ,hμ,h₀,he,_⟩ := implicit_value (c := 2) (d := -3)
    (analytic_U ha hb h (by norm_num)) (by simpa only [hd,hq] using U_first)
    (by norm_num) (by norm_num [hd,hq])
  exact ⟨μ,hμ,h₀,he⟩

end ArchimedeanHeightPairing.Cubic
