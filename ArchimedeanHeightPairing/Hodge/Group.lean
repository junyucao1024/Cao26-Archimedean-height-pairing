module

public import ArchimedeanHeightPairing.Fibration.Degeneration
import Mathlib.Tactic

/-!
# Fibrewise automorphisms and their action on forms

An element stores the inverse P of the automorphism T. Multiplication
therefore uses the inverse order on the underlying homeomorphisms.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {π : X → B} {f g : X → ℝ}

namespace Over

variable (P : Over E π)

theorem ext {P Q : Over E π} (h : ∀ x, P.e x = Q.e x) : P = Q := by
  cases P
  cases Q
  congr
  exact Homeomorph.ext h

@[expose] def prod (Q : Over E π) : Over E π where
  e := P.e.trans Q.e
  hol := Q.hol.comp P.hol
  inv := P.inv.comp Q.inv
  base x := (Q.base _).trans (P.base x)

@[expose] def unit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    (π : X → B) : Over E π where
  e := Homeomorph.refl _
  hol := contMDiff_id
  inv := contMDiff_id
  base _ := rfl

instance : Group (Over E π) where
  mul := prod
  one := unit E π
  inv := flip
  mul_assoc _ _ _ := ext (fun _ => rfl)
  one_mul _ := ext (fun _ => rfl)
  mul_one _ := ext (fun _ => rfl)
  inv_mul_cancel g := ext (fun x => g.e.apply_symm_apply x)

theorem mul_apply (Q : Over E π) (x : X) : (P * Q).e x = Q.e (P.e x) := rfl

theorem pow_iter (n : ℕ) : ⇑(P ^ n).e = P.e^[n] := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    funext x
    rw [pow_succ, mul_apply, ih, Function.iterate_succ_apply']

theorem infinite (h : ¬ IsOfFinOrder P) (n : ℕ) (hn : 0 < n) :
    ∃ x, P.e^[n] x ≠ x := by
  by_contra! he
  exact h (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,hn,ext (fun x => by rw [pow_iter, he]; rfl)⟩)

variable [IsManifold 𝓘(ℂ, E) ω X]

theorem push_mul (Q : Over E π) (α : Form E X) :
    (P * Q).push α = P.push (Q.push α) := by
  apply Form.ext_eval
  change α.eval ∘ tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) (Q.e ∘ P.e) =
    (α.eval ∘ tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) Q.e) ∘ tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) P.e
  rw [tangentMap_comp (Q.hol.mdifferentiable (by simp)) (P.hol.mdifferentiable (by simp))]
  rfl

theorem push_pow (n : ℕ) (α : Form E X) :
    (P ^ n).push α = P.transport n α := by
  apply Form.ext_eval
  change α.eval ∘ tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) _ =
    α.eval ∘ tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) _
  rw [P.pow_iter]

end Over
end ArchimedeanHeightPairing
