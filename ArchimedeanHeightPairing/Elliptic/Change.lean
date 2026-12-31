module

public import ArchimedeanHeightPairing.Symplectic.Singular
import Mathlib.Tactic

/-!
# Changes of Betti coordinates

On an overlap there is an integral change of period basis and a period
ambiguity of the translation. The choice of origin disappears.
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

open Betti

variable {C D : Patch F} {a b a' b' : ℝ}

@[expose] def point (τ : ℂ) (a b : ℝ) : ℂ := (a:ℂ) + b*τ

theorem point_injective {τ : ℂ} (ht : 0 < τ.im)
    (h : point τ a b = point τ a' b') : a = a' ∧ b = b' := by
  have he := congrArg Complex.im h
  simp [point] at he
  have hb := he.resolve_right ht.ne'
  rw [hb] at h
  exact ⟨Complex.ofReal_injective (add_right_cancel h),hb⟩

theorem point_ne {τ : ℂ} (ht : 0 < τ.im) (h : ¬(a = 0 ∧ b = 0)) :
    point τ a b ≠ 0 :=
  fun he => h (point_injective ht (he.trans (show (0:ℂ) = point τ 0 0 by simp [point])))

namespace Patch

@[expose] def Shifted (C : Patch F) (P : Over E F.π) (s : ℂ) (a b : ℝ) : Prop :=
  ∀ z, P.e (C.fibre s z) = C.fibre s (z + point (C.τ s) a b)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem change_shift {c d : ℂ} (hd : s ∈ D.U)
    (he : ∀ z, C.fibre s z = D.fibre s (d+c*z)) (h : C.Shifted P s a b)
    {u : ℂ} (hu : ∀ z, P.e (D.fibre s z) = D.fibre s (z+u)) :
    Period (D.τ s) (u - c * point (C.τ s) a b) := by
  have hh := h 0
  rw [he, he, hu, mul_zero, add_zero, zero_add] at hh
  have hr := (D.periods s hd _ _).mp hh
  rw [add_sub_add_left_eq_sub] at hr
  exact hr

variable [T2Space X]

theorem transition (hs : s ∈ C.U) (hd : s ∈ D.U) :
    ∃ c d : ℂ, (∀ z, C.fibre s z = D.fibre s (d+c*z)) ∧ c ≠ 0 ∧
      ∀ w, Period (D.τ s) (c*w) ↔ Period (C.τ s) w := by
  obtain ⟨c,d,he⟩ := change_affine hs hd 1
  exact ⟨c,d,he,linear_ne hs hd he,period_map hs hd he⟩

abbrev Triple := ℤ × ℤ × ℤ
@[expose] def combine (v : Triple) (a b : ℝ) := v.1 + v.2.1*a + v.2.2*b

omit [T2Space X] [IsManifold 𝓘(ℂ, E) ω X] in
theorem coordinates {c τ σ u : ℂ} (hl : ∀ w, Period σ (c*w) ↔ Period τ w)
    (he : Period σ (u - c * point τ a b)) :
    ∃ i j : Triple, u = point σ (combine i a b) (combine j a b) ∧
      c = i.2.1 + j.2.1 * σ ∧ c * τ = i.2.2 + j.2.2 * σ := by
  obtain ⟨m,n,h⟩ := he
  obtain ⟨p,q,hp⟩ := (hl 1).mpr (Period.one τ)
  rw [mul_one] at hp
  obtain ⟨r,t,hr⟩ := (hl τ).mpr ⟨0,1,by simp⟩
  refine ⟨(m,p,r),(n,q,t),?_,hp,hr⟩
  rw [sub_eq_iff_eq_add.mp h, point, mul_add c, ← mul_assoc c,
    mul_right_comm c, hr,hp]
  simp only [point,combine]
  push_cast
  ring

theorem possibilities (hs : s ∈ C.U) (hd : s ∈ D.U)
    (h : C.Shifted P s a b) {u : ℂ}
    (hu : ∀ z, P.e (D.fibre s z) = D.fibre s (z+u)) :
    ∃ v : Triple × Triple, u = point (D.τ s) (combine v.1 a b) (combine v.2 a b) := by
  obtain ⟨_,_,he,_,hl⟩ := transition hs hd
  obtain ⟨i,j,hi,_⟩ := coordinates hl (change_shift hd he h hu)
  exact ⟨(i,j),hi⟩

end Patch
end Elliptic
end ArchimedeanHeightPairing
