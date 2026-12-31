module

public import ArchimedeanHeightPairing.Weierstrass.Connected
import Mathlib.Tactic

/-!
# Compact rational parametrization of the exceptional curve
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


theorem conic_line (h : A ≠ 0) : line A ∈ conic ↔ A 1 ^ 2 + A 0 * A 1 = 2 * A 2 ^ 2 := by
  obtain ⟨c,hc,he⟩ := rep_multiple h (line_mk h)
  simp only [conic,mem_ofPred_eq,he,Pi.smul_apply,smul_eq_mul]
  constructor
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    linear_combination h
  intro h
  linear_combination c^2 * h

@[expose] def front (s : ℂ) : P2 := pole (2*s^2-1) s
@[expose] def back (s : ℂ) : P2 := line ![2-s^2,s^2,s]

theorem back_ne (s : ℂ) : ![2-s^2,s^2,s] ≠ (0 : Triple) := by
  intro h
  have he : s = 0 := congrFun h 2
  simpa [he] using congrFun h 0

theorem front_hol : ContMDiff 𝓘(ℂ) P ω front := fun z =>
  pole_hol (show ContDiffAt ℂ ω (fun s : ℂ => 2*s^2-1) z by fun_prop).contMDiffAt contMDiffAt_id

theorem back_hol : ContMDiff 𝓘(ℂ) P ω back := by
  intro z
  exact line_hol (triple_hol
    (show ContDiffAt ℂ ω (fun s : ℂ => 2-s^2) z by fun_prop).contMDiffAt
    (show ContDiffAt ℂ ω (fun s : ℂ => s^2) z by fun_prop).contMDiffAt
    contMDiffAt_id) (back_ne z)

theorem front_mem (s : ℂ) : front s ∈ conic := by
  rw [front,pole,conic_line (pole_ne _ _)]
  simp

theorem back_mem (s : ℂ) : back s ∈ conic := by
  rw [back,conic_line (back_ne s)]
  simp
  ring

theorem conic_param (h : e ∈ conic) :
    (∃ t, e = front t) ∨ e = back 0 := by
  by_cases h₁ : e.rep 1 ≠ 0
  · have h' := (conic_line (vec_ne h₁)).mp (by rwa [vec_line h₁])
    rw [vec_self h₁,one_pow,mul_one] at h'
    exact Or.inl ⟨vec e 1 2,(pole_of_middle h₁).symm.trans (by
      rw [front,show vec e 1 0 = 2 * vec e 1 2 ^ 2 - 1 from by linear_combination h'])⟩
  have h₁' := not_not.mp h₁
  have h₂ : e.rep 2 = 0 := by
    simpa [conic,h₁'] using h
  have h₀ := (conic_cover h).resolve_left (not_not.mpr h₂)
  have he : (2:ℂ) • vec e 0 = ![2-(0:ℂ)^2,0^2,0] := by
    ext i
    fin_cases i <;> simp [vec_apply,h₀,h₁',h₂]
  right
  rw [back,←he,line_smul (by norm_num : (2:ℂ) ≠ 0),vec_line h₀]

theorem conic_eq : conic = range front ∪ range back := by
  ext e
  constructor
  · intro h
    rcases conic_param h with ⟨t,rfl⟩|rfl
    · exact Or.inl (mem_range_self _)
    · exact Or.inr (mem_range_self _)
  rintro (⟨t,rfl⟩|⟨t,rfl⟩)
  · exact front_mem t
  · exact back_mem t

theorem connected_conic : IsConnected conic := by
  rw [conic_eq]
  refine (isConnected_range front_hol.continuous).union ?_ (isConnected_range back_hol.continuous)
  exact ⟨front 1,mem_range_self _,1,by norm_num [front,back,pole]⟩

end ArchimedeanHeightPairing.Weierstrass
