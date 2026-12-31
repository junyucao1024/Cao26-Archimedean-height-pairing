module

public import ArchimedeanHeightPairing.Scroll.Projection
public import ArchimedeanHeightPairing.Cubic.Lifting
import Mathlib.Tactic

/-!
# The incidence equations and strict transform in the scroll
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


@[expose] def W (n : ℕ) (b : Fin 2) (s : ℂ) : WeierstrassCurve ℂ :=
  if b = 0 then model n s else opposite n s

theorem W_finite (n : ℕ) (s : ℂ) : W n 0 s = model n s := rfl

theorem W_infty (n : ℕ) (s : ℂ) : W n 1 s = opposite n s := rfl

@[expose] def exceptional (n : ℕ) (b : Fin 2) : Prop := n = 2 ∧ b = 0

/-- Away from the centre the exceptional direction is determined uniquely. -/
@[expose] def arrow (n : ℕ) (b : Fin 2) (s : ℂ) (A : Triple) : Triple :=
  if exceptional n b then ![A 0,A 1,s * A 2] else A

@[expose] def direction (n : ℕ) (b : Fin 2) (s : ℂ) (p : P2) :=
  line (arrow n b s p.rep)

/-- The coefficient of the square of the third direction coordinate.
At the double point we have divided the corresponding coefficient by `s²`. -/
@[expose] def coeff (n : ℕ) (b : Fin 2) (s : ℂ) (A : Triple) :=
  if exceptional n b then A 0 - (2 - 6*s^4 + s^10) * A 2
  else -((W n b s).a₄ * A 0 + (W n b s).a₆ * A 2)

@[expose] def strict (n : ℕ) (b : Fin 2) (s : ℂ) (A B : Triple) :=
  A 2 * (B 1 ^ 2 + (W n b s).a₁ * B 0 * B 1) - A 0 * B 0 ^ 2 +
    coeff n b s A * B 2 ^ 2

@[expose] def equations (n : ℕ) (b : Fin 2) (s : ℂ) (A B : Triple) :=
  (∃ r : ℂ, r • B = arrow n b s A) ∧ strict n b s A B = 0

@[expose] def resolved (n : ℕ) (b : Fin 2) : Set Raw :=
  {x | equations n b x.1 x.2.1.rep x.2.2.rep}

theorem arrow_smul (n : ℕ) (b : Fin 2) (s c : ℂ) (A : Triple) :
    arrow n b s (c • A) = c • arrow n b s A := by
  by_cases h : exceptional n b
  · ext i
    fin_cases i <;> simp [arrow,h]
    ring
  simp [arrow,h]

theorem strict_smul (n : ℕ) (b : Fin 2) (s c d : ℂ) (A B : Triple) :
    strict n b s (c • A) (d • B) = c * d ^ 2 * strict n b s A B := by
  simp only [strict,coeff,Pi.smul_apply,smul_eq_mul]
  split <;> ring

theorem equations_smul {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    equations n b s (c • A) (d • B) ↔ equations n b s A B := by
  rw [equations,equations,arrow_smul,strict_smul,
    mul_eq_zero_iff_left (mul_ne_zero hc (pow_ne_zero 2 hd))]
  apply and_congr_left'
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨c⁻¹ * (r*d),?_⟩
    rw [← smul_smul,← smul_smul,hr,inv_smul_smul₀ hc]
  rintro ⟨r,hr⟩
  refine ⟨c * r * d⁻¹,?_⟩
  rw [←smul_smul,inv_smul_smul₀ hd,← smul_smul,hr]

theorem resolved_line (hA : A ≠ 0) (hB : B ≠ 0) :
    (s,line A,line B) ∈ resolved n b ↔ equations n b s A B := by
  obtain ⟨c,hc,h⟩ := rep_multiple hA (line_mk hA)
  obtain ⟨d,hd,k⟩ := rep_multiple hB (line_mk hB)
  change equations n b s (line A).rep (line B).rep ↔ _
  rw [h,k,equations_smul hc hd]

theorem resolved_vec {i j : Fin 3} (hi : p.rep i ≠ 0) (hj : e.rep j ≠ 0) :
    (s,p,e) ∈ resolved n b ↔ equations n b s (vec p i) (vec e j) :=
  (equations_smul (inv_ne_zero hi) (inv_ne_zero hj)).symm

theorem strict_arrow (n : ℕ) (b : Fin 2) (s : ℂ) (A : Triple) :
    strict n b s A (arrow n b s A) = 0 ↔ (W n b s).toProjective.Equation A := by
  rw [Projective.equation_iff]
  change _ ↔ A 1 ^ 2 * A 2 + (W n b s).a₁ * A 0 * A 1 * A 2 +
    (W n b s).a₃ * A 1 * A 2 ^ 2 - (A 0 ^ 3 + (W n b s).a₂ * A 0 ^ 2 * A 2 +
    (W n b s).a₄ * A 0 * A 2 ^ 2 + (W n b s).a₆ * A 2 ^ 3) = 0
  apply iff_of_eq
  congr 1
  by_cases h : exceptional n b
  · obtain ⟨rfl,rfl⟩ := h
    simp [strict,arrow,coeff,exceptional,W,model,ArchimedeanHeightPairing.Cubic.normal]
    ring
  have h₂ : (W n b s).a₂ = 0 := by unfold W; split <;> rfl
  have h₃ : (W n b s).a₃ = 0 := by unfold W; split <;> rfl
  simp only [strict,arrow,coeff,ite_eq_right h,h₂,h₃]
  ring

theorem on (h : (s,p,e) ∈ resolved n b) : On (W n b s) p := by
  obtain ⟨⟨r,hr⟩,hs⟩ := h
  rw [On,←strict_arrow,←hr]
  simpa only [one_smul,hs,mul_zero] using strict_smul n b s 1 r p.rep e.rep

theorem graph (h : arrow n b s p.rep ≠ 0) :
    (s,p,e) ∈ resolved n b ↔ On (W n b s) p ∧ e = direction n b s p := by
  constructor
  · intro he
    refine ⟨on he,?_⟩
    obtain ⟨⟨r,hr⟩,_⟩ := he
    have hr' : r ≠ 0 := by rintro rfl; exact h (hr.symm.trans (zero_smul ℂ _))
    rw [direction,←hr,line_smul hr',line_rep]
  rintro ⟨hp,rfl⟩
  have he : (s,line p.rep,line (arrow n b s p.rep)) ∈ resolved n b :=
    (resolved_line p.rep_ne_zero h).mpr
      ⟨⟨1,one_smul _ _⟩,(strict_arrow n b s _).mpr hp⟩
  rwa [line_rep] at he

theorem ordinary (h : ¬ exceptional n b) :
    (s,p,e) ∈ resolved n b ↔ On (W n b s) p ∧ e = p := by
  have ha : arrow n b s p.rep = p.rep := ite_eq_right h
  rw [graph (ha.symm ▸ p.rep_ne_zero : arrow n b s p.rep ≠ 0),direction,ha,line_rep]

end ArchimedeanHeightPairing.Weierstrass
