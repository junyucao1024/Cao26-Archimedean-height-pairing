module

public import ArchimedeanHeightPairing.Interior.Bounds
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Tactic

/-!
# The Sobolev step in two real dimensions

For a prescribed finite exponent p choose a first-derivative exponent
r with 1/r = 1/2 + 1/p. On a fixed compact support the L² control
provides the needed Lʳ bound.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

variable {f g : ℕ → ℂ → ℝ} {p q : ℝ} {K L : Set ℂ} {χ : ℂ → ℝ} {z : ℂ}


theorem norm_axes (T : ℂ →L[ℝ] ℝ) :
    ‖T‖ ≤ ‖T 1‖ + ‖T Complex.I‖ := by
  apply T.opNorm_le_bound (by positivity)
  intro z
  have he : z = z.re • (1 : ℂ) + z.im • Complex.I := by simp [Complex.real_smul]
  conv_lhs => rw [he,map_add,map_smul,map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs z.re,Real.norm_eq_abs z.im,add_mul,
    mul_comm ‖T 1‖,mul_comm ‖T Complex.I‖]
  gcongr
  · exact Complex.abs_re_le_norm _
  exact Complex.abs_im_le_norm _

theorem lp_der (hp : 1 ≤ p) {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) :
    eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) ≤ eLpNorm (D 0 u) (ENNReal.ofReal p) +
      eLpNorm (D 1 u) (ENNReal.ofReal p) := by
  let a (i : Fin 2) (z : ℂ) := ‖D i u z‖
  have h : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) ≤ eLpNorm (a 0 + a 1) (ENNReal.ofReal p) :=
    eLpNorm_mono_ae_real (hu.continuous_fderiv (by simp)).aestronglyMeasurable
      (Eventually.of_forall fun z => norm_axes (fderiv ℝ u z))
  apply h.trans
  have he (i) : eLpNorm (a i) (ENNReal.ofReal p) = eLpNorm (D i u) (ENNReal.ofReal p) :=
    eLpNorm_norm _ (smooth hu i).continuous.aestronglyMeasurable
  simpa only [he] using eLpNorm_add_le (μ := volume) (f := a 0) (g := a 1)
    (ENNReal.one_le_ofReal.mpr hp)

@[expose] def Cut (K : Set ℂ) (f : ℕ → ℂ → ℝ) :=
  ∀ᶠ n in atTop, ContDiff ℝ ∞ (f n) ∧ tsupport (f n) ⊆ K

theorem Cut.reg (hf : Cut K f) : Regular K f :=
  hf.mono fun _ h _ _ => h.1.contDiffAt

theorem Cut.der (hf : Cut K f) (i : Fin 2) : Cut K (fun n => D i (f n)) :=
  hf.mono fun _ h => ⟨smooth h.1 _,(support _ _).trans h.2⟩

theorem Cut.lap (hf : Cut K f) : Cut K (fun n => Interior.lap (f n)) := by
  filter_upwards [hf] with n hn
  refine ⟨lap_smooth hn.1,?_⟩
  apply Subset.trans _ hn.2
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hh
  have hz (i) : D i (D i (f n)) x = 0 :=
    by_contra fun h => hh (support _ i (support _ i (subset_tsupport _ h)))
  exact hx (by simp [Interior.lap,hz])

theorem Cut.global (hf : Cut K f) (h : Bound p K f) : Bound p univ f :=
  h.extend (hf.mono fun _ hn => ⟨hn.1.continuous,hn.2⟩)

theorem gradient (hp : 1 ≤ p) (hc : Cut K f)
    (hd : ∀ i, Bound p K (fun n => D i (f n))) :
    ∃ C : ENNReal, C < ⊤ ∧ ∀ᶠ n in atTop, eLpNorm (fderiv ℝ (f n)) (ENNReal.ofReal p) ≤ C := by
  obtain ⟨C,hC,h⟩ := Bound.global.mp ((hc.der 0).global (hd 0))
  obtain ⟨C',hC',h'⟩ := Bound.global.mp ((hc.der 1).global (hd 1))
  refine ⟨C+C',ENNReal.add_lt_top.mpr ⟨hC,hC'⟩,?_⟩
  filter_upwards [hc,h,h'] with n hn hn' hn''
  exact (lp_der hp hn.1).trans (add_le_add hn' hn'')

theorem exponents (hp : 2 ≤ p) :
    ∃ r : ℝ, 1 ≤ r ∧ r < 2 ∧ r⁻¹ - (2:ℝ)⁻¹ ≤ p⁻¹ := by
  have hp' : 0 < p := by linarith
  refine ⟨((2:ℝ)⁻¹ + p⁻¹)⁻¹,?_,?_,by rw [inv_inv]; linarith⟩
  · rw [one_le_inv₀ (by positivity)]
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hp,one_div p]
  rw [inv_lt_comm₀ (by positivity) (by norm_num)]
  exact lt_add_of_pos_right _ (by positivity)

theorem sobolev (hk : IsCompact K) (hp : 2 ≤ p) (hc : Cut K f)
    (hd : ∀ i, Bound 2 K (fun n => D i (f n))) : Bound p univ f := by
  obtain ⟨r,hr,hr',he⟩ := exponents hp
  let a : NNReal := ⟨r,by linarith⟩
  let b : NNReal := ⟨p,by linarith⟩
  have h₁ : 1 ≤ a := hr
  have h₂ : a < (Module.finrank ℝ ℂ : NNReal) := by
    rw [Complex.finrank_real_complex]
    exact_mod_cast (show a < (2:NNReal) from by exact_mod_cast (show (a:ℝ) < 2 from hr'))
  have h₃ : (a⁻¹ : NNReal) - (Module.finrank ℝ ℂ : ℝ)⁻¹ ≤ (b:ℝ)⁻¹ := by
    rw [Complex.finrank_real_complex,NNReal.coe_inv,Nat.cast_ofNat]
    exact he
  obtain ⟨C,hC,h⟩ := gradient hr hc fun i =>
    (hd i).lower hk (hc.der i).reg (by linarith) hr'.le
  let M := eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure ℂ) K a b
  refine Bound.global.mpr ⟨M*C,ENNReal.mul_lt_top ENNReal.coe_lt_top hC,?_⟩
  filter_upwards [hc,h] with n hn hn'
  have he := eLpNorm_le_eLpNorm_fderiv_of_le volume (hn.1.of_le (by simp))
    ((subset_tsupport _).trans hn.2) h₁ h₂ h₃ hk.isBounded
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_coe_nnreal (p := a)] at he
  exact he.trans (mul_le_mul_right hn' _)

theorem hessian (hk : IsCompact K) (hp : 2 ≤ p) (hc : Cut K f)
    (hl : Bound p K (fun n => lap (f n))) (i j : Fin 2) :
    Bound p K (fun n => D j (D i (f n))) := by
  obtain ⟨C,hC,h⟩ := Bound.global.mp (hc.lap.global hl)
  obtain ⟨M,hM,he⟩ := estimate hp
  refine ⟨_,ENNReal.mul_lt_top hM hC,?_⟩
  filter_upwards [hc,h] with n hn hn'
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((he (f n) hn.1 ?_ i j).trans (mul_le_mul_right hn' _))
  exact hk.of_isClosed_subset (isClosed_tsupport _) hn.2

end ArchimedeanHeightPairing.Interior
