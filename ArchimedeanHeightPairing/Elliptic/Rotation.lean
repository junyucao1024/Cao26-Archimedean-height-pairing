module

public import ArchimedeanHeightPairing.Elliptic.Affine
import Mathlib.Tactic

/-!
# Elimination of the linear part

A nontranslation on a single fibre is conjugate to a rotation with
finite order. Hence an aperiodic point forces a translation on its
entire fibre.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {s w z : ℂ} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

namespace Patch

open Betti

variable (C : Patch F)

theorem period_iff (hs : s ∈ C.U) (z : ℂ) :
    Period (C.τ s) z ↔ C.fibre s z = C.fibre s 0 := by
  rw [fibre,fibre,C.periods s hs,sub_zero]
  rfl

variable {C} {D : Patch F} {a b : ℂ}

theorem period_map (hs : s ∈ C.U) (hd : s ∈ D.U)
    (h : ∀ z, P.e (C.fibre s z) = D.fibre s (b + a*z)) (u : ℂ) :
    Period (D.τ s) (a*u) ↔ Period (C.τ s) u := by
  rw [C.period_iff hs, ← P.e.injective.eq_iff, h, h, fibre, fibre,
    D.periods s hd, mul_zero, add_zero, add_sub_cancel_left]
  rfl

theorem linear_ne (hs : s ∈ C.U) (hd : s ∈ D.U)
    (h : ∀ z, P.e (C.fibre s z) = D.fibre s (b + a*z)) : a ≠ 0 := by
  intro he
  let r : ℝ := min 1 (C.τ s).im
  have hr : 0 < r := lt_min one_pos (C.upper _ hs)
  let u : ℂ := ↑(r / 2)
  have hu : ‖u‖ = r / 2 := by simp [u,Real.norm_eq_abs,abs_of_pos hr]
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; positivity)
  have hp : Period (C.τ s) u := (period_map hs hd h _).mp (by
    rw [he,zero_mul]; exact ⟨0,0,by simp⟩)
  have hr' : r ≤ ‖u‖ := hp.separate (C.upper _ hs) hn
  linarith

theorem orbit (h : ∀ z, P.e (C.fibre s z) = C.fibre s (b + a*z)) {c : ℂ}
    (hc : b + a*c = c) (z : ℂ) (n : ℕ) :
    P.e^[n] (C.fibre s z) = C.fibre s (c + a^n * (z-c)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h]
    apply congrArg
    rw [mul_add, ← add_assoc, hc, pow_succ', mul_assoc]

variable [T2Space X] [IsManifold 𝓘(ℂ, E) ω X]

theorem translate_on_fibre (hs : s ∈ C.U) {x : X} (hx : F.π x = (s:Base)) (hp : Aperiodic P x)
    {w : ℂ} (hw : P.e (C.fibre s 0) = C.fibre s w) (z : ℂ) :
    P.e (C.fibre s z) = C.fibre s (z+w) := by
  obtain ⟨a,b,h⟩ := change_affine hs hs P
  have ha : a = 1 := by
    by_contra hn
    obtain ⟨n,hm,he⟩ := Period.automorphism (C.upper _ hs) (linear_ne hs hs h)
      (period_map hs hs h)
    let c := b/(1-a)
    have hc : b + a*c = c := by
      have := sub_ne_zero.mpr (Ne.symm hn)
      unfold c
      field_simp
      ring
    obtain ⟨y,hy⟩ := C.onto s hs x hx
    apply hp n hm
    rw [← hy, show C.p (s,y) = C.fibre s y from rfl, orbit h hc, he, one_mul, add_sub_cancel]
  have hb : C.fibre s b = C.fibre s w := by simpa [h] using hw
  rw [h,ha,one_mul,add_comm z]
  exact C.change hs hb _

end Patch
end Elliptic
end ArchimedeanHeightPairing
