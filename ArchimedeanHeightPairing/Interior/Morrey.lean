module

public import ArchimedeanHeightPairing.Interior.Bootstrap
public import CalabiYau.Analysis.Sobolev.Euclidean.Embedding.Morrey.SmoothHolderBound
import Mathlib.Tactic

/-!
# Morrey bounds for functions and their two partials

Use an orthonormal identification in the embedding inequality.
Since the cutoffs vanish outside a fixed compact set, their
Hölder seminorms also bound their suprema.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

open Sobolev.EuclideanMorrey

variable {f g : ℕ → ℂ → ℝ} {p q : ℝ} {K L : Set ℂ} {χ : ℂ → ℝ} {z : ℂ}

variable {u : ℂ → ℝ}

abbrev Eucl := EuclideanSpace ℝ (Fin 2)

@[expose] def iso : Eucl ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem euclidean (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (u ∘ iso) := hu.comp iso.toContinuousLinearEquiv.contDiff

theorem gradient_map (hu : ContDiff ℝ ∞ u) (p : ENNReal) (L : Set Eucl) :
    eLpNorm (fun y => ‖fderiv ℝ (u ∘ iso) y‖) p (volume.restrict L) ≤
      eLpNorm (fderiv ℝ u) p := by
  have hm := (hu.continuous_fderiv (by simp)).aestronglyMeasurable (μ := volume)
  apply (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
  rw [← eLpNorm_comp_measurePreserving hm iso.measurePreserving]
  apply eLpNorm_mono (((euclidean hu).continuous_fderiv (by simp)).norm.aestronglyMeasurable)
  intro y
  have hh := (hu.differentiable (by simp) (iso y)).hasFDerivAt.comp y
    iso.toContinuousLinearEquiv.hasFDerivAt
  rw [Real.norm_eq_abs,abs_norm,hh.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖fderiv ℝ u (iso y) (iso v)‖ ≤ _
  exact ((fderiv ℝ u (iso y)).le_opNorm (iso v)).trans_eq (by simp)

theorem holder (hp : 2 < p) (hu : ContDiff ℝ ∞ u) {C : ENNReal} (hC : C < ⊤)
    (h : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) ≤ C) (x y : ℂ) :
    ‖u x - u y‖ ≤ (2 * smoothHolderConst 2 p * 2 ^ (1 - 2 / p) * C.toReal) *
      dist x y ^ (1 - 2/p) := by
  have hp' : ((2 : ℕ):ℝ) < p := by exact_mod_cast hp
  have hc := smoothHolderConst_nonneg hp'
  by_cases he : x = y
  · subst x
    rw [sub_self,norm_zero]
    positivity
  let r := 2 * dist x y
  have hd := dist_pos.mpr he
  have hr : 0 < r := by unfold r; positivity
  let m := ⨍ z in ball (iso.symm x) r, (u ∘ iso) z ∂volume
  have hb (w : ℂ) (hw : iso.symm w ∈ ball (iso.symm x) r) :
      ‖u w - m‖ ≤ smoothHolderConst 2 p * r ^ (1 - 2 / p) * C.toReal := by
    have hh := smooth_pointwise_holder_bound_explicit hp' hr (euclidean hu) hw
    rw [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply,Nat.cast_ofNat] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hC.ne ((gradient_map hu _ _).trans h)) (by positivity))
  have hy : iso.symm y ∈ ball (iso.symm x) r := by
    rw [mem_ball,LinearIsometryEquiv.dist_map,dist_comm]
    exact lt_two_mul_self hd
  refine (norm_sub_le_norm_sub_add_norm_sub (u x) m (u y)).trans ?_
  rw [norm_sub_rev m]
  apply (add_le_add (hb x (mem_ball_self hr)) (hb y hy)).trans_eq
  rw [show r = 2 * dist x y from rfl,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le]
  ring

@[expose] def Modulus (a : ℝ) (f : ℕ → ℂ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x y : ℂ, ‖f n x - f n y‖ ≤ C * dist x y ^ a

theorem morrey (hp : 2 < p) (hc : Cut K f)
    (hd : ∀ i, Bound p K (fun n => D i (f n))) : Modulus (1 - 2 / p) f := by
  obtain ⟨C,hC,h⟩ := gradient (by linarith) hc hd
  have hn := smoothHolderConst_nonneg (d := 2) (p := p) (by exact_mod_cast hp)
  exact ⟨2 * smoothHolderConst 2 p * 2 ^ (1 - 2/p) * C.toReal,by positivity,
    (hc.and h).mono fun _ hh => holder hp hh.1.1 hC hh.2⟩

end ArchimedeanHeightPairing.Interior
