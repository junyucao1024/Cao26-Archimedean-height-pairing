module

public import ArchimedeanHeightPairing.Weierstrass.Charts
import Mathlib.Tactic

/-!
# Exact equations in the blowup charts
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

namespace Kind

variable {k : Kind}


theorem blow_base :
    lift 2 0 alongBase q ∈ resolved 2 0 ↔ eqn 2 0 alongBase q = 0 := by
  rw [lift,resolved_vec (pair_last _ _) (pair_last _ _),pair_vec,pair_vec,equations]
  have hr : q.1 • ![q.2.1,q.2.2,(1:ℂ)] =
      arrow 2 0 q.1 ![q.1*q.2.1,q.1*q.2.2,1] := by
    ext i
    fin_cases i <;> simp [arrow,exceptional]
  refine Iff.trans (and_iff_right ⟨q.1,hr⟩) ?_
  apply iff_of_eq
  congr 1
  simp [strict,coeff,exceptional,W,model,ArchimedeanHeightPairing.Cubic.normal,eqn,blowupStrictS]
  ring

theorem blow_x :
    lift 2 0 alongX q ∈ resolved 2 0 ↔ eqn 2 0 alongX q = 0 := by
  have hn : ![1,q.2.2,q.1] ≠ (0 : Triple) := by intro he; simpa using congrFun he 0
  rw [lift,←line_pair,resolved_line (by intro he; simpa using congrFun he 2) hn,equations]
  have hr : q.2.1 • ![1,q.2.2,q.1] =
      arrow 2 0 (q.1*q.2.1) ![q.2.1,q.2.1*q.2.2,1] := by
    ext i
    fin_cases i <;> simp [arrow,exceptional,mul_comm]
  refine Iff.trans (and_iff_right ⟨q.2.1,hr⟩) ?_
  apply iff_of_eq
  congr 1
  simp [strict,coeff,exceptional,W,model,ArchimedeanHeightPairing.Cubic.normal,eqn,blowupStrictU]
  ring

theorem lift_mem (h : valid n b k (lift n b k q)) :
    lift n b k q ∈ resolved n b ↔ eqn n b k q = 0 := by
  cases k
  · simp only [valid,lift] at h
    rw [lift,graph h.2,on_affine,and_iff_left rfl]
    rfl
  · simp only [valid,lift] at h
    rw [lift,graph h.2,on_section,and_iff_left rfl]
    rfl
  · obtain ⟨⟨rfl,rfl⟩,_⟩ := h
    exact blow_base
  · obtain ⟨⟨rfl,rfl⟩,_⟩ := h
    exact blow_x

theorem lift_project (hx : x ∈ resolved n b) (h : valid n b k x) :
    lift n b k (project k x) = x := by
  obtain ⟨s,p,e⟩ := x
  cases k
  · have he := ((graph h.2).mp hx).2
    simp only [lift,project,pair_of_last h.1,←he]
  · have he := ((graph h.2).mp hx).2
    simp only [lift,project,pole_of_middle h.1,←he]
  · obtain ⟨⟨rfl,rfl⟩,hp,he⟩ := h
    obtain ⟨⟨r,hr⟩,_⟩ := (resolved_vec hp he).mp hx
    have hrs : r = s := by
      simpa [arrow,exceptional,vec_self he,vec_self hp] using congrFun hr 2
    subst r
    have h₀ : s * vec e 2 0 = vec p 2 0 := by simpa [arrow,exceptional] using congrFun hr 0
    have h₁ : s * vec e 2 1 = vec p 2 1 := by simpa [arrow,exceptional] using congrFun hr 1
    simp only [project,lift,h₀,h₁,pair_of_last hp,pair_of_last he]
  · obtain ⟨⟨rfl,rfl⟩,hp,he⟩ := h
    obtain ⟨⟨r,hr⟩,_⟩ := (resolved_vec hp he).mp hx
    have hrx : r = vec p 2 0 := by
      simpa [arrow,exceptional,vec_self he] using congrFun hr 0
    subst r
    have h₁ : vec p 2 0 * vec e 0 1 = vec p 2 1 := by simpa [arrow,exceptional] using congrFun hr 1
    have h₂ : vec e 0 2 * vec p 2 0 = s := by
      rw [mul_comm]
      simpa [arrow,exceptional,vec_self hp] using congrFun hr 2
    have hev : ![1,vec e 0 1,vec e 0 2] = vec e 0 := by
      ext i
      fin_cases i
      · exact (vec_self he).symm
      · rfl
      · rfl
    simp only [project,lift,h₁,h₂,pair_of_last hp,hev,vec_line he]

theorem eqn_zero (hx : x ∈ resolved n b) (h : valid n b k x) :
    eqn n b k (project k x) = 0 := by
  have he := lift_project hx h
  exact (lift_mem (he.symm ▸ h : valid n b k (lift n b k (project k x)))).mp (by rwa [he])

end Kind

end ArchimedeanHeightPairing.Weierstrass
