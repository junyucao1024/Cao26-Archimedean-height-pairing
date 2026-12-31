module

public import ArchimedeanHeightPairing.Symplectic.Action
public import ArchimedeanHeightPairing.Elliptic.Translation
import Mathlib.Tactic

/-!
# Absolute value of the K3 character

For an element of infinite order a translation chart gives a triangular
Jacobian with diagonal entries one. The finite order case follows by
taking a power. In particular the square of the absolute value of the
volume form is preserved by every iterate.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {s w z : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

namespace Symplectic

variable (S : Symplectic E X) (P : Over E F.π) {x : X} {v : Plane} {q : Plane → X}

variable [CompactSpace X] [PreconnectedSpace X]

theorem iteration (hq : ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω q v) (n : ℕ) :
    S.jac (P.e^[n] ∘ q) v = S.multiplier P (q v) ^ n * S.jac q v := by
  induction n with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_assoc, S.action P
      (((P.iter_hol n) _).comp _ hq), S.same P _ (q v),ih,pow_succ',mul_assoc]

theorem torsion (hp : IsOfFinOrder P) (x : X) : ‖S.multiplier P x‖ = 1 := by
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hp
  have h : P.e^[n] = id := by rw [← P.pow_iter,he]; rfl
  have hu := (S.c x).e.map_source (S.cover x)
  have ht := S.iteration P ((S.c x).inv _ hu) n
  rw [h, Function.id_comp,S.coord hu,(S.c x).e.left_inv (S.cover x),mul_one] at ht
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne',← norm_pow,← ht,norm_one]

@[expose] def shift (t : ℂ → ℂ) (v : Plane) := (v.1,v.2+t v.1)

theorem triangular (ht : AnalyticAt ℂ t v.1) :
    DifferentiableAt ℂ (shift t) v ∧ Two.jac (shift t) v = 1 := by
  have h := (hasFDerivAt_fst (𝕜 := ℂ) (p := v)).prodMk
    (hasFDerivAt_snd.add (ht.differentiableAt.hasFDerivAt.comp v hasFDerivAt_fst))
  refine ⟨h.differentiableAt,?_⟩
  rw [Two.jac,show fderiv ℂ (shift t) v = _ from h.fderiv,Two.det]
  simp [Two.vert,Two.horiz]

theorem translation {C : Patch F} (h : C.Translation P t) (hs : s ∈ C.U) (x : X) :
    S.multiplier P x = 1 := by
  have e : P.e ∘ C.p =ᶠ[𝓝 (s,(0:ℂ))] C.p ∘ shift t := by
    filter_upwards [continuousAt_fst.eventually (C.isOpen.eventually_mem hs)] with w hw
    exact h.2 _ hw _
  obtain ⟨hd,hj⟩ := triangular (v := (s,0)) (h.1 _ hs)
  have he := S.congr e
  rw [S.action P (C.hol _ hs _),S.compose hd (C.hol _ hs _),hj,mul_one] at he
  change _ * S.first C s = S.jac C.p (s,0 + t s) at he
  rw [S.constant hs] at he
  exact (S.same P x _).trans (mul_right_cancel₀ (S.first_ne hs)
    (he.trans (one_mul _).symm))

theorem unit [T2Space X] {C : Patch F} (hs : s ∈ C.U) (x : X) :
    ‖S.multiplier P x‖ = 1 := by
  by_cases hp : IsOfFinOrder P
  · exact S.torsion P hp x
  obtain ⟨D,_,_,hd,_,_,t,ht⟩ := C.small_patch hp hs
  rw [S.translation P ht hd,norm_one]

end Symplectic
end Elliptic
end ArchimedeanHeightPairing
