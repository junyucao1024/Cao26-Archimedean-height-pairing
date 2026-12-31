module

public import ArchimedeanHeightPairing.Kodaira.Parameter
import Mathlib.Tactic

/-!
# The projective lines over the central point
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Kodaira

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core
open Elliptic (Base)
open ArchimedeanHeightPairing.Weierstrass

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}

variable {hn : n = 1 ∨ n = 2} {a c' : Base}


@[expose] def reverse (w : ℂ) : P2 := line ![w*(w+1),w+1,w^3]
@[expose] def reverseRay (w : ℂ) : P2 := pole w 0

theorem reverse_ne (w : ℂ) : ![w*(w+1),w+1,w^3] ≠ (0 : Triple) := by
  intro he
  have h : w^3 = 0 := congrFun he 2
  simp at h
  simpa [h] using congrFun he 1

@[simp] theorem reverse_zero : reverse 0 = origin := by simp [reverse]
@[simp] theorem reverseRay_zero : reverseRay 0 = origin := line_origin

theorem nodal_swap (hw : w ≠ 0) : nodal w⁻¹ = reverse w := by
  rw [nodal,←line_pair,←line_smul (pow_ne_zero 3 hw)]
  apply congrArg line
  ext i
  fin_cases i <;> simp [abscissa] <;> field_simp <;> ring

theorem ray_swap (hw : w ≠ 0) : ray w⁻¹ = reverseRay w := by
  rw [ray,←line_smul hw]
  apply congrArg line
  ext i
  fin_cases i <;> simp [hw]

theorem front_swap (hw : w ≠ 0) : front w⁻¹ = back w := by
  rw [front,pole,←line_smul (pow_ne_zero 2 hw)]
  apply congrArg line
  ext i
  fin_cases i <;> simp <;> field_simp

theorem nodal_hol : ContMDiff 𝓘(ℂ) P ω nodal := by
  intro t
  have h : ContDiffAt ℂ ω abscissa t := by unfold abscissa; fun_prop
  exact pair_hol h.contMDiffAt (h.mul contDiffAt_id).contMDiffAt

theorem ray_hol : ContMDiff 𝓘(ℂ) P ω ray :=
  fun t => line_hol (triple_hol contMDiffAt_const contMDiffAt_id contMDiffAt_const) (ray_ne t)

theorem reverse_hol : ContMDiff 𝓘(ℂ) P ω reverse := by
  intro w
  exact line_hol (triple_hol (show ContDiffAt ℂ ω (fun w : ℂ => w*(w+1)) w by
    fun_prop).contMDiffAt (contDiffAt_id.add contDiffAt_const).contMDiffAt
    (contDiffAt_id.pow 3).contMDiffAt) (reverse_ne w)

@[expose] def main (n : ℕ) := complete (strict n) tip
@[expose] def exc (a : Base) : Raw := (0,pair 0 0,complete front (back 0) a)

theorem main_hol (n : ℕ) : ContMDiff 𝓘(ℂ) R ω (main n) := by
  let g := fun w => ((0 : ℂ),reverse w,if n = 2 then reverseRay w else reverse w)
  have h₀ : tip = g 0 := by simp [tip,g]
  rw [main,h₀]
  apply hol_complete (g := g)
  · intro s
    unfold strict
    split
    · exact contMDiffAt_const.prodMk ((nodal_hol s).prodMk (ray_hol s))
    exact contMDiffAt_const.prodMk ((nodal_hol s).prodMk (nodal_hol s))
  · unfold g
    split
    · exact contMDiffAt_const.prodMk ((reverse_hol 0).prodMk
        (pole_hol contMDiffAt_id contMDiffAt_const))
    exact contMDiffAt_const.prodMk ((reverse_hol 0).prodMk (reverse_hol 0))
  exact fun _ h => by simp only [strict,g,nodal_swap h,ray_swap h]

theorem exc_hol : ContMDiff 𝓘(ℂ) R ω exc :=
  fun a => contMDiffAt_const.prodMk (contMDiffAt_const.prodMk
    (hol_complete front_hol (back_hol 0) (fun _ => front_swap) a))

theorem main_mem (hn : n = 1 ∨ n = 2) (a : Base) : main n a ∈ resolved n 0 := by
  cases a using OnePoint.rec with
  | coe t => exact strict_mem hn t
  | infty => exact tip_mem hn

theorem main_base (n : ℕ) (a : Base) : (main n a).1 = 0 := by
  cases a using OnePoint.rec <;> rfl

theorem exc_mem (a : Base) : exc a ∈ resolved 2 0 := by
  apply exceptional_iff.mpr
  cases a using OnePoint.rec with
  | coe t => exact front_mem t
  | infty => exact back_mem 0

theorem main_equiv : main 1 a = main 1 c' ↔ a = c' ∨
    (a = (↑(0:ℂ):Base) ∨ a = (↑(-1:ℂ):Base)) ∧
    (c' = (↑(0:ℂ):Base) ∨ c' = (↑(-1:ℂ):Base)) := by
  cases a using OnePoint.rec <;> cases c' using OnePoint.rec <;>
    simp [main,tip,strict,nodal_equiv,show ∀ t, nodal t ≠ origin from fun _ =>
      pair_ne_origin _ _,show ∀ t, origin ≠ nodal t from fun _ => (pair_ne_origin _ _).symm]

theorem main_injective : Function.Injective (main 2) := by
  intro a c ha
  have hh (t : ℂ) : strict 2 t ≠ tip :=
    fun he => pair_ne_origin _ _ (congrArg (fun r : Raw => r.2.1) he)
  cases a using OnePoint.rec <;> cases c using OnePoint.rec
  · rfl
  · exact (hh _ ha.symm).elim
  · exact (hh _ ha).elim
  exact congrArg OnePoint.some (ray_inj (congrArg (fun r : Raw => r.2.2) ha))

theorem conic_inj : Function.Injective (complete front (back 0)) := by
  have h (s : ℂ) : front s ≠ back 0 := by
    intro he
    have h₁ := pole_middle (2*s^2-1) s
    change (front s).rep 1 ≠ 0 at h₁
    rw [he,back,line_coord (back_ne _)] at h₁
    simp at h₁
  intro a c ha
  cases a using OnePoint.rec <;> cases c using OnePoint.rec
  · rfl
  · exact (h _ ha.symm).elim
  · exact (h _ ha).elim
  have hv := congrArg (fun p : P2 => vec p 1 2) ha
  simp [front,pole_vec] at hv
  exact congrArg OnePoint.some hv

theorem exc_injective : Function.Injective exc := by
  intro a c h
  exact conic_inj (congrArg (fun r : Raw => r.2.2) h)

end ArchimedeanHeightPairing.Kodaira
