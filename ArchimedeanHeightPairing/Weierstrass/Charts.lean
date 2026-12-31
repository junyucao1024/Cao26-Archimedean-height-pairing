module

public import ArchimedeanHeightPairing.Weierstrass.Scroll
public import ArchimedeanHeightPairing.Embedded.Hypersurface
public import ArchimedeanHeightPairing.NonHolder.AppendixC.BlowupI2
import Mathlib.Tactic

/-!
# The four local equations on the resolved surface
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Weierstrass

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}

open Hypersurface ArchimedeanHeightPairing.NonHolder.AppendixC.BlowupI2
variable {q : Three}


/-- Standard affine equation in either base chart. -/
@[expose] def affine (n : ℕ) (b : Fin 2) (q : Three) :=
  let C := W n b q.1
  q.2.2 ^ 2 + C.a₁ * q.2.1 * q.2.2 -
    (q.2.1 ^ 3 + C.a₄ * q.2.1 + C.a₆)

/-- Homogeneous equation with the second coordinate set to one. -/
@[expose] def sectionEq (n : ℕ) (b : Fin 2) (q : Three) :=
  let C := W n b q.1
  q.2.2 + C.a₁ * q.2.1 * q.2.2 -
    (q.2.1 ^ 3 + C.a₄ * q.2.1 * q.2.2 ^ 2 + C.a₆ * q.2.2 ^ 3)

@[expose] def pole (u v : ℂ) : P2 := line ![u,1,v]

theorem pole_ne (u v : ℂ) : ![u,1,v] ≠ (0 : Triple) := by
  intro he; simpa using congrFun he 1

theorem pole_vec (u v : ℂ) : vec (pole u v) 1 = ![u,1,v] := by
  rw [pole,vec_triple (pole_ne _ _)]
  simp

theorem pole_of_middle (hp : p.rep 1 ≠ 0) :
    pole (vec p 1 0) (vec p 1 2) = p := by
  rw [pole,show ![vec p 1 0,1,vec p 1 2] = vec p 1 by
    ext i
    fin_cases i
    · rfl
    · exact (vec_self hp).symm
    · rfl,vec_line hp]

theorem pole_middle (u v : ℂ) : (pole u v).rep 1 ≠ 0 := by
  rw [pole,line_coord (pole_ne _ _)]
  simp

theorem on_affine :
    On (W n b s) (pair u v) ↔ affine n b (s,u,v) = 0 := by
  rw [on_pair,Affine.equation_iff']
  have h₂ : (W n b s).a₂ = 0 := by unfold W; split <;> rfl
  have h₃ : (W n b s).a₃ = 0 := by unfold W; split <;> rfl
  simp [affine,h₂,h₃,sub_eq_zero]

theorem on_section :
    On (W n b s) (pole u v) ↔ sectionEq n b (s,u,v) = 0 := by
  rw [pole,on_line (pole_ne _ _),Projective.equation_iff]
  have h₂ : (W n b s).a₂ = 0 := by unfold W; split <;> rfl
  have h₃ : (W n b s).a₃ = 0 := by unfold W; split <;> rfl
  simp [sectionEq,h₂,h₃]

inductive Kind where
  | ordinary
  | infinity
  | alongBase
  | alongX
deriving DecidableEq

namespace Kind

variable {k : Kind}

@[expose] def eqn (n : ℕ) (b : Fin 2) (k : Kind) : Eqn :=
  match k with
  | ordinary => affine n b
  | infinity => sectionEq n b
  | alongBase => fun q => blowupStrictS q.1 q.2.1 q.2.2
  | alongX => fun q => blowupStrictU q.1 q.2.1 q.2.2

@[expose] def project (k : Kind) (x : Raw) : Three :=
  match k with
  | ordinary => (x.1,vec x.2.1 2 0,vec x.2.1 2 1)
  | infinity => (x.1,vec x.2.1 1 0,vec x.2.1 1 2)
  | alongBase => (x.1,vec x.2.2 2 0,vec x.2.2 2 1)
  | alongX => (vec x.2.2 0 2,vec x.2.1 2 0,vec x.2.2 0 1)

@[expose] def lift (n : ℕ) (b : Fin 2) (k : Kind) (q : Three) : Raw :=
  match k with
  | ordinary => (q.1,pair q.2.1 q.2.2,direction n b q.1 (pair q.2.1 q.2.2))
  | infinity => (q.1,pole q.2.1 q.2.2,direction n b q.1 (pole q.2.1 q.2.2))
  | alongBase => (q.1,pair (q.1*q.2.1) (q.1*q.2.2),pair q.2.1 q.2.2)
  | alongX => (q.1*q.2.1,pair q.2.1 (q.2.1*q.2.2),line ![1,q.2.2,q.1])

/-- Open chart conditions, in the ambient coordinates of the scroll. -/
@[expose] def valid (n : ℕ) (b : Fin 2) (k : Kind) (x : Raw) : Prop :=
  match k with
  | ordinary => x.2.1.rep 2 ≠ 0 ∧ arrow n b x.1 x.2.1.rep ≠ 0
  | infinity => x.2.1.rep 1 ≠ 0 ∧ arrow n b x.1 x.2.1.rep ≠ 0
  | alongBase => exceptional n b ∧ x.2.1.rep 2 ≠ 0 ∧ x.2.2.rep 2 ≠ 0
  | alongX => exceptional n b ∧ x.2.1.rep 2 ≠ 0 ∧ x.2.2.rep 0 ≠ 0

theorem analytic (n : ℕ) (b : Fin 2) (k : Kind) (q : Three) :
    AnalyticAt ℂ (eqn n b k) q := by
  apply ContDiffAt.analyticAt
  cases k <;> simp only [eqn]
  · unfold affine W
    split <;> simp only [model,opposite,ArchimedeanHeightPairing.Cubic.normal] <;> fun_prop
  · unfold sectionEq W
    split <;> simp only [model,opposite,ArchimedeanHeightPairing.Cubic.normal] <;> fun_prop
  · unfold blowupStrictS
    fun_prop
  · unfold blowupStrictU
    fun_prop

@[simp] theorem project_lift (n : ℕ) (b : Fin 2) (k : Kind) (q : Three) :
    project k (lift n b k q) = q := by
  have hn : ![1,q.2.2,q.1] ≠ (0 : Triple) := by intro he; simpa using congrFun he 0
  cases k <;> simp [project,lift,pair_vec,pole_vec,vec_triple hn]

end Kind

end ArchimedeanHeightPairing.Weierstrass
