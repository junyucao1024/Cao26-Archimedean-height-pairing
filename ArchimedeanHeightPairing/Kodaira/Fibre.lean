module

public import ArchimedeanHeightPairing.Kodaira.Curves
import Mathlib.Tactic

/-!
# The two distinct intersections and the whole special fibre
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


theorem at_zero : main 2 (↑(0:ℂ)) = exc OnePoint.infty := by
  have he : back 0 = ray 0 := by
    rw [back,ray,←line_smul (show (2:ℂ) ≠ 0 by norm_num) ![1,0,0]]
    apply congrArg line
    ext i
    fin_cases i <;> norm_num
  simp [main,exc,strict,nodal,abscissa,he]

theorem at_minus : main 2 (↑(-1:ℂ)) = exc (↑(0:ℂ)) := by
  have he : front 0 = ray (-1) := by
    rw [front,pole,ray,←line_smul (show (-1:ℂ) ≠ 0 by norm_num) ![1,-1,0]]
    apply congrArg line
    ext i
    fin_cases i <;> norm_num
  simp [main,exc,strict,nodal,abscissa,he]

theorem meet : main 2 a = exc c' ↔
    a = (↑(0:ℂ):Base) ∧ c' = OnePoint.infty ∨ a = (↑(-1:ℂ):Base) ∧ c' = (↑(0:ℂ):Base) := by
  constructor
  · intro he
    have hp : (main 2 a).2.1 = pair 0 0 := congrArg (fun x : Raw => x.2.1) he
    cases a using OnePoint.rec with
    | infty => exact (pair_ne_origin _ _ hp.symm).elim
    | coe t =>
      change pair (abscissa t) (abscissa t*t) = pair 0 0 at hp
      have ha := (pair_inj.mp hp).1
      rw [abscissa,mul_eq_zero,←eq_neg_iff_add_eq_zero] at ha
      rcases ha with rfl|rfl
      · exact .inl ⟨rfl,exc_injective (he.symm.trans at_zero)⟩
      exact .inr ⟨rfl,exc_injective (he.symm.trans at_minus)⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact at_zero
  exact at_minus

theorem over_zero (hn : n = 1 ∨ n = 2) (h : ((0:ℂ),p,e) ∈ resolved n 0) :
    (∃ a, main n a = (0,p,e)) ∨ n = 2 ∧ ∃ a, exc a = (0,p,e) := by
  by_cases he : arrow n 0 0 p.rep = 0
  · obtain ⟨⟨rfl,_⟩,_,rfl⟩ := arrow_zero.mp he
    refine .inr ⟨rfl,?_⟩
    rcases conic_param (exceptional_iff.mp h) with ⟨t,rfl⟩|rfl
    · exact ⟨↑t,rfl⟩
    exact ⟨OnePoint.infty,rfl⟩
  left
  have hp := Weierstrass.on h
  have hh : ∀ a, (main n a).2.1 = p → main n a = (0,p,e) := by
    intro a ha
    have hx := main_mem hn a
    have hy : ((0:ℂ),p,(main n a).2.2) ∈ resolved n 0 := by
      simpa only [main_base,ha] using
        (show ((main n a).1,(main n a).2.1,(main n a).2.2) ∈ resolved n 0 from hx)
    exact Prod.ext (main_base _ _) (Prod.ext ha
      (((Weierstrass.graph he).mp hy).2.trans ((Weierstrass.graph he).mp h).2.symm))
  rcases options hp with rfl|⟨u,v,rfl⟩
  · exact ⟨OnePoint.infty,hh _ rfl⟩
  obtain ⟨t,ht⟩ := cubic_parameter hn hp
  exact ⟨↑t,hh _ ht⟩

/-- Uniform indexing, with the exceptional curve present precisely when n = 2. -/
@[expose] def branch (i : Fin n) (a : Base) : Raw :=
  if i.val = 0 then main n a else exc a

theorem branch_mem (hn : n = 1 ∨ n = 2) (i : Fin n) (a : Base) :
    branch i a ∈ resolved n 0 := by
  unfold branch
  split
  · exact main_mem hn a
  obtain rfl : n = 2 := by omega
  exact exc_mem a

theorem branch_base (i : Fin n) (a : Base) : (branch i a).1 = 0 := by
  unfold branch
  split
  · exact main_base _ _
  rfl

theorem branch_hol (i : Fin n) : ContMDiff 𝓘(ℂ) R ω (branch i) := by
  by_cases h : i.val = 0
  · rw [show branch i = main n by ext1 a; simp [branch,h]]
    exact main_hol n
  rw [show branch i = exc by ext1 a; simp [branch,h]]
  exact exc_hol

theorem branch_onto (hn : n = 1 ∨ n = 2) (h : ((0:ℂ),p,e) ∈ resolved n 0) :
    ∃ i : Fin n, ∃ a, branch i a = (0,p,e) := by
  rcases over_zero hn h with ⟨a,ha⟩|⟨rfl,a,ha⟩
  · exact ⟨⟨0,by omega⟩,a,ha⟩
  exact ⟨1,a,ha⟩

end ArchimedeanHeightPairing.Kodaira
