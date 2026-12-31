module

public import ArchimedeanHeightPairing.SemiFlat.Tile
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic

/-!
# Changing from Betti coordinates to the period parallelogram
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical Pointwise

namespace ArchimedeanHeightPairing.SemiFlat


variable {τ z w : ℂ}

@[expose] def lin (τ : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp Complex.reCLM + τ • Complex.ofRealCLM.comp Complex.imCLM

theorem lin_apply (τ z : ℂ) : lin τ z = z.re + τ * z.im := rfl

@[expose] def betti (τ z : ℂ) : ℂ :=
  ⟨z.re - τ.re * (z.im / τ.im),z.im / τ.im⟩

theorem lin_betti (h : 0 < τ.im) (w : ℂ) : lin τ (betti τ w) = w := by
  apply Complex.ext <;> simp [lin_apply,betti,mul_div_cancel₀ _ h.ne']

theorem betti_lin (h : 0 < τ.im) (w : ℂ) : betti τ (lin τ w) = w := by
  apply Complex.ext <;> simp [lin_apply,betti,mul_div_cancel_left₀ _ h.ne']

theorem lin_injective (h : 0 < τ.im) : Function.Injective (lin τ) :=
  Function.LeftInverse.injective (betti_lin h)

theorem betti_add (τ z w : ℂ) : betti τ (z+w) = betti τ z + betti τ w := by
  apply Complex.ext <;> simp [betti] <;> ring

theorem lin_int (τ : ℂ) (m n : ℤ) :
    lin τ (m + n * Complex.I) = m + n * τ := by
  simp [lin_apply,mul_comm]

theorem lin_det (τ : ℂ) : (lin τ).det = τ.im := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,lin_apply]

theorem change (h : 0 < τ.im) (g : ℂ → ℝ) {K : Set ℂ} (hm : MeasurableSet K) :
    (∫ z in lin τ '' K, g z) = τ.im * ∫ w in K, g (lin τ w) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (fun _ _ => (lin τ).hasFDerivAt.hasFDerivWithinAt) (lin_injective h).injOn]
  simp only [lin_det,abs_of_pos h,smul_eq_mul,integral_const_mul]

theorem fundamental (h : 0 < τ.im) (w : ℂ) :
    ∃ z ∈ tile, ∃ m n : ℤ, w - lin τ z = m + n * τ := by
  let u := betti τ w
  let z : ℂ := ⟨Int.fract u.re, Int.fract u.im⟩
  refine ⟨z,tile_mem.mpr ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
    ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩⟩,⌊u.re⌋,⌊u.im⌋,?_⟩
  have he : u - z = (⌊u.re⌋ : ℂ) + ⌊u.im⌋ * Complex.I := by
    apply Complex.ext <;> simp [z,Int.fract,-Int.self_sub_floor]
  calc
    w - lin τ z = lin τ (u - z) := by rw [map_sub,lin_betti h]
    _ = _ := by rw [he,lin_int]

theorem int_eq {x y : ℝ} {m : ℤ} (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1)
    (he : x-y = m) : x = y := by
  have hb : -1 < (m : ℝ) ∧ (m : ℝ) < 1 := by
    rw [← he]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hb' : -1 < m ∧ m < 1 := by exact_mod_cast hb
  have hm : m = 0 := by omega
  simpa [hm,sub_eq_zero] using he

theorem unique (h : 0 < τ.im) (hz : z ∈ tile) (hw : w ∈ tile) {m n : ℤ}
    (he : lin τ z - lin τ w = m + n * τ) : z = w := by
  rw [← lin_int,← map_sub] at he
  have e := lin_injective h he
  apply Complex.ext
  · exact int_eq (m := m) (tile_mem.mp hz).1 (tile_mem.mp hw).1
      (by simpa using congrArg Complex.re e)
  · exact int_eq (m := n) (tile_mem.mp hz).2 (tile_mem.mp hw).2
      (by simpa using congrArg Complex.im e)

end ArchimedeanHeightPairing.SemiFlat
