module

public import ArchimedeanHeightPairing.K3.Structure
import Mathlib.Tactic

/-!
# Rational parametrizations of the nodal cubic and its strict transform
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


@[expose] def complete {Y : Type*} (f : ℂ → Y) (y : Y) : Base → Y :=
  OnePoint.rec (C := fun _ => Y) y f

@[simp] theorem complete_coe {Y : Type*} (f : ℂ → Y) (y : Y) (t : ℂ) :
    complete f y t = f t := rfl

@[simp] theorem complete_infty {Y : Type*} (f : ℂ → Y) (y : Y) :
    complete f y OnePoint.infty = y := rfl

theorem hol_complete {Y D Z : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [TopologicalSpace Z] {I : ModelWithCorners ℂ D Z}
    [TopologicalSpace Y] [ChartedSpace Z Y] {f g : ℂ → Y}
    (hf : ContMDiff 𝓘(ℂ) I ω f) (hg : ContMDiffAt 𝓘(ℂ) I ω g 0)
    (he : ∀ s : ℂ, s ≠ 0 → f s⁻¹ = g s) :
    ContMDiff 𝓘(ℂ) I ω (complete f (g 0)) := by
  intro a
  apply contMDiffAt_iff_source.mpr
  cases a using OnePoint.rec with
  | coe s => exact (hf s).contMDiffWithinAt
  | infty =>
    have hh : complete f (g 0) ∘ base 1 = g := by
      funext s
      by_cases h : s = 0
      · simp [h]
      rw [Function.comp_apply,← base_swap zero_ne_one h]
      exact he s h
    change ContMDiffWithinAt 𝓘(ℂ) I ω (complete f (g 0) ∘ base 1) _ 0
    rw [hh]
    exact hg.contMDiffWithinAt

@[expose] def abscissa (t : ℂ) := t*(t+1)
@[expose] def nodal (t : ℂ) : P2 := pair (abscissa t) (abscissa t*t)
@[expose] def ray (t : ℂ) : P2 := line ![1,t,0]

@[expose] def strict (n : ℕ) (t : ℂ) : Raw :=
  (0,nodal t,if n = 2 then ray t else nodal t)

@[expose] def tip : Raw := (0,origin,origin)

theorem ray_ne (t : ℂ) : ![1,t,0] ≠ (0 : Triple) := by
  intro he; simpa using congrFun he 0

theorem ray_first (t : ℂ) : (ray t).rep 0 ≠ 0 := by
  rw [ray,line_coord (ray_ne _)]
  simp

@[simp] theorem ray_vec (t : ℂ) : vec (ray t) 0 = ![1,t,0] := by
  rw [ray,vec_triple (ray_ne _)]
  simp

theorem ray_inj : Function.Injective ray := by
  intro s t he
  have h := congrArg (fun p : P2 => vec p 0 1) he
  simpa using h

theorem graph_one :
    ((0:ℂ),p,e) ∈ resolved 1 0 ↔ On (model 1 0) p ∧ e = p := by
  have hz : arrow 1 0 0 p.rep ≠ 0 := by simp [arrow,exceptional,p.rep_ne_zero]
  rw [graph hz]
  simp [direction,arrow,exceptional,W_finite]

theorem nodal_on (hn : n = 1 ∨ n = 2) (t : ℂ) : On (W n 0 0) (nodal t) := by
  rw [nodal,on_affine]
  simp [affine,W_finite,model,ArchimedeanHeightPairing.Cubic.normal,zero_pow (show n ≠ 0 by omega),abscissa]
  ring

theorem strict_mem (hn : n = 1 ∨ n = 2) (t : ℂ) : strict n t ∈ resolved n 0 := by
  rcases hn with rfl|rfl
  · exact graph_one.mpr ⟨nodal_on (Or.inl rfl) t,rfl⟩
  have h : Kind.lift 2 0 .alongX (0,abscissa t,t) ∈ resolved 2 0 :=
    Kind.blow_x.mpr (by simp [Kind.eqn,blowupStrictU,abscissa])
  simpa [Kind.lift,strict,nodal,ray] using h

theorem tip_mem (hn : n = 1 ∨ n = 2) : tip ∈ resolved n 0 := by
  refine (graph (arrow_origin n 0 0)).mpr ⟨on_origin _,?_⟩
  rcases hn with rfl|rfl
  · simp [direction,arrow,exceptional]
  obtain ⟨c,hc,he⟩ := rep_multiple (pole_ne 0 0) (show origin = _ from
    line_origin.symm.trans (line_mk (pole_ne 0 0)))
  rw [direction,he,arrow_smul,line_smul hc]
  simp [arrow,exceptional]

theorem cubic_equation (hn : n = 1 ∨ n = 2) :
    On (W n 0 0) (pair u v) ↔ v^2 + u*v = u^3 := by
  rw [on_affine]
  simp [affine,W_finite,model,ArchimedeanHeightPairing.Cubic.normal,zero_pow (show n ≠ 0 by omega),sub_eq_zero]

theorem cubic_parameter (hn : n = 1 ∨ n = 2) (hp : On (W n 0 0) (pair u v)) :
    ∃ t, nodal t = pair u v := by
  rw [cubic_equation hn] at hp
  by_cases h : u = 0
  · subst u
    simp at hp
    exact ⟨0,by simp [nodal,abscissa,hp]⟩
  have he : abscissa (v/u) = u := by
    unfold abscissa
    field_simp
    linear_combination hp
  exact ⟨v/u,by rw [nodal,he,mul_div_cancel₀ _ h]⟩

theorem nodal_equiv : nodal s = nodal t ↔
    s = t ∨ (s = 0 ∨ s = -1) ∧ (t = 0 ∨ t = -1) := by
  rw [nodal,nodal,pair_inj]
  constructor
  · rintro ⟨he,hh⟩
    by_cases h : abscissa s = 0
    · have ht := he.symm.trans h
      simp only [abscissa,mul_eq_zero,← eq_neg_iff_add_eq_zero] at h ht
      exact .inr ⟨h,ht⟩
    exact .inl (mul_left_cancel₀ h (hh.trans (by rw [he])))
  rintro (rfl|⟨h,h'⟩)
  · exact ⟨rfl,rfl⟩
  rcases h with rfl|rfl <;> rcases h' with rfl|rfl <;> simp [abscissa]

end ArchimedeanHeightPairing.Kodaira
