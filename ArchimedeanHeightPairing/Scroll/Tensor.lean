module

public import ArchimedeanHeightPairing.Scroll.Coordinates
import Mathlib.Tactic

/-!
# Segre coordinates for two projective bundles on the sphere
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Scroll

open ArchimedeanHeightPairing.Cubic Polarization Projectivization


variable {n : ℕ} {b d : Fin 2} {i j : Fin 3} {s w : ℂ} {p e : P2}


abbrev Block := Fin 2 × Fin 2 × Fin 3 × Fin 3
abbrev Long := Fin 36 → ℂ
abbrev Space := CP 35
abbrev J := 𝓘(ℂ, Fin 35 → ℂ)

@[expose] def index : Block ≃ Fin 36 :=
  ((Equiv.refl _).prodCongr (((Equiv.refl _).prodCongr finProdFinEquiv).trans
    finProdFinEquiv)).trans finProdFinEquiv

@[expose] def weight (i : Fin 3) : ℕ := ![4,6,0] i

/-- The third coordinate in the second factor is `s Z` for the blowup and
`Z` for the smooth surface. -/
@[expose] def secondWeight (n : ℕ) (j : Fin 3) : ℕ :=
  ![4,6,if n = 2 then 1 else 0] j

theorem weight_le (i : Fin 3) : weight i ≤ 6 := by fin_cases i <;> decide

theorem second_le (n : ℕ) (j : Fin 3) : secondWeight n j ≤ 6 := by
  fin_cases j <;> simp [secondWeight]
  split <;> decide

/-- We only need the first two and last two monomials in each block. -/
@[expose] def degree (n : ℕ) (b : Fin 2) (t : Block) : ℕ :=
  if t.1 = b then t.2.1.val else
    14 - weight t.2.2.1 - secondWeight n t.2.2.2 - t.2.1.val

theorem complement (n : ℕ) (t : Block) :
    degree n 1 t + degree n 0 t + weight t.2.2.1 + secondWeight n t.2.2.2 = 14 := by
  obtain ⟨b,k,i,j⟩ := t
  have := weight_le i
  have := second_le n j
  fin_cases b <;> simp [degree] <;> omega

@[expose] def tensor (n : ℕ) (b : Fin 2) (s : ℂ) (u v : Triple) : Long :=
  fun a => let t := index.symm a
           s ^ degree n b t * u t.2.2.1 * v t.2.2.2

theorem tensor_index (n : ℕ) (b : Fin 2) (s : ℂ) (u v : Triple) (t : Block) :
    tensor n b s u v (index t) = s ^ degree n b t * u t.2.2.1 * v t.2.2.2 := by
  simp [tensor]

@[simp] theorem first (n : ℕ) (b : Fin 2) (s : ℂ) (u v : Triple) (i j : Fin 3) :
    tensor n b s u v (index (b,0,i,j)) = u i * v j := by
  simp [tensor_index,degree]

@[simp] theorem next (n : ℕ) (b : Fin 2) (s : ℂ) (u v : Triple) (i j : Fin 3) :
    tensor n b s u v (index (b,1,i,j)) = s * u i * v j := by
  simp [tensor_index,degree]

theorem other (h : b ≠ d) (n : ℕ) (u v : Triple) (i j : Fin 3) :
    tensor n d 0 u v (index (b,0,i,j)) = 0 := by
  have := weight_le i
  have := second_le n j
  have hn : degree n d (b,0,i,j) ≠ 0 := by simp [degree,h]; omega
  rw [tensor_index,zero_pow hn,zero_mul,zero_mul]

theorem tensor_ne (n : ℕ) (b : Fin 2) (s : ℂ) {u v : Triple} (hu : u ≠ 0) (hv : v ≠ 0) :
    tensor n b s u v ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  intro he
  exact mul_ne_zero hi hj ((first n b s u v i j).symm.trans (congrFun he _))

theorem tensor_smul (n : ℕ) (b : Fin 2) (s : ℂ) (u v : Triple) (a c : ℂ) :
    tensor n b s (a • u) (c • v) = (a*c) • tensor n b s u v := by
  ext l
  simp only [tensor,Pi.smul_apply,smul_eq_mul]
  ring

/-- Both charts have values in the same projective space. -/
@[expose] def embed (n : ℕ) (b : Fin 2) (s : ℂ) (p e : P2) : Space :=
  mk ℂ (tensor n b s p.rep e.rep) (tensor_ne _ _ _ p.rep_ne_zero e.rep_ne_zero)

theorem embed_line (n : ℕ) (b : Fin 2) (s : ℂ) {u v : Triple} (hu : u ≠ 0) (hv : v ≠ 0) :
    embed n b s (line u) (line v) = mk ℂ _ (tensor_ne n b s hu hv) := by
  obtain ⟨a,_,ha⟩ := rep_multiple hu (line_mk hu)
  obtain ⟨c,_,hc⟩ := rep_multiple hv (line_mk hv)
  exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨a*c,by rw [ha,hc,tensor_smul]⟩

theorem embed_coord :
    (embed n b s p e).rep (index (b,0,i,j)) ≠ 0 ↔ p.rep i ≠ 0 ∧ e.rep j ≠ 0 := by
  rw [embed,coord_ne (tensor_ne n b s p.rep_ne_zero e.rep_ne_zero) rfl,first,mul_ne_zero_iff]

theorem embed_zero (h : b ≠ d) :
    (embed n d 0 p e).rep (index (b,0,i,j)) = 0 := by
  by_contra hn
  exact ((coord_ne (tensor_ne n d 0 p.rep_ne_zero e.rep_ne_zero) rfl _).mp hn)
    (other h n _ _ i j)

end ArchimedeanHeightPairing.Scroll
