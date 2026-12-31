module

public import ArchimedeanHeightPairing.Interior.Sobolev
import Mathlib.Tactic

/-!
# Localizing the equation

On the support of a cutoff its Laplacian has two first-order error
terms. The cutoff and all its derivatives vanish locally off the
support, including points where the original coordinate need not exist.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

variable {f g : ℕ → ℂ → ℝ} {p q : ℝ} {K L : Set ℂ} {χ : ℂ → ℝ} {z : ℂ}

variable {u v : ℂ → ℝ}

theorem d_eq (h : u =ᶠ[𝓝 z] v) (i : Fin 2) : D i u z = D i v z :=
  congrArg (fun T : ℂ →L[ℝ] ℝ => T (axis i)) h.fderiv_eq

theorem d_germ (h : u =ᶠ[𝓝 z] v) (i : Fin 2) : D i u =ᶠ[𝓝 z] D i v :=
  (eventually_eventually_nhds.mpr h).mono fun _ he => d_eq he i

theorem lap_eq (h : u =ᶠ[𝓝 z] v) : lap u z = lap v z :=
  congrArg₂ (· + ·) (d_eq (d_germ h 0) 0) (d_eq (d_germ h 1) 1)

theorem d_product (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z)
    (i : Fin 2) : D i (u * v) z = u z * D i v z + v z * D i u z := by
  rw [D,Lelong.dir,fderiv_mul hu hv]
  rfl

theorem second_product (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) (i : Fin 2) :
    D i (D i (u * v)) z = u z * D i (D i v) z + D i (D i u) z * v z +
      (2 * D i u z) * D i v z := by
  have he : D i (u * v) =ᶠ[𝓝 z] u * D i v + v * D i u := by
    filter_upwards [(hu.of_le (m := 1) (by simp)).eventually (by simp),
      (hv.of_le (m := 1) (by simp)).eventually (by simp)] with w hw hw'
    exact d_product (hw.differentiableAt one_ne_zero) (hw'.differentiableAt one_ne_zero) i
  have ha := hu.differentiableAt (by simp)
  have hb := hv.differentiableAt (by simp)
  have hc := (smooth_at hu i).differentiableAt (by simp)
  have hd := (smooth_at hv i).differentiableAt (by simp)
  have hadd : D i (u * D i v + v * D i u) z = D i (u * D i v) z + D i (v * D i u) z := by
    rw [D,Lelong.dir,((ha.mul hd).hasFDerivAt.add (hb.mul hc).hasFDerivAt).fderiv]
    rfl
  rw [d_eq he,hadd,d_product ha hd,d_product hb hc]
  ring

theorem lap_product (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    lap (u * v) z = u z * lap v z + lap u z * v z +
      2 * D 0 u z * D 0 v z + 2 * D 1 u z * D 1 v z := by
  unfold lap
  rw [second_product hu hv,second_product hu hv]
  ring

@[expose] def cut (χ : ℂ → ℝ) (f : ℕ → ℂ → ℝ) (n : ℕ) := χ * f n

theorem cut_smooth (hf : Regular K f) (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ K) : Cut K (cut χ f) := by
  filter_upwards [hf] with n hn
  refine ⟨contDiff_iff_contDiffAt.mpr fun y => ?_,tsupport_mul_subset_left.trans hs⟩
  by_cases hy : y ∈ tsupport χ
  · exact hχ.contDiffAt.mul (hn y (hs hy))
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with x hx
  change χ x * f n x = 0
  rw [show χ x = 0 from hx,zero_mul]

theorem cut_agree (h : χ =ᶠ[𝓝 z] 1) (f : ℕ → ℂ → ℝ) (n : ℕ) :
    cut χ f n =ᶠ[𝓝 z] f n := by
  filter_upwards [h] with x hx
  rw [cut,Pi.mul_apply,show χ x = 1 from hx,one_mul]

theorem cut_bounds (hk : IsCompact K) (hp : 1 ≤ p) (hf : Regular K f)
    (hχ : ContDiff ℝ ∞ χ) (hb : Bound p K f) (hd : ∀ i, Bound p K (fun n => D i (f n)))
    (hl : Bound p K (fun n => lap (f n))) :
    Bound p K (cut χ f) ∧ (∀ i, Bound p K (fun n => D i (cut χ f n))) ∧
      Bound p K (fun n => lap (cut χ f n)) := by
  refine ⟨hb.multiply hk hf hχ.continuous,fun i => ?_,?_⟩
  · have h₁ := (hd i).multiply hk (hf.der i) hχ.continuous
    have h₂ := hb.multiply hk hf (smooth hχ i).continuous
    apply (h₁.add h₂ hp).congr hk.measurableSet
    filter_upwards [hf] with n hn x hx
    rw [cut,d_product (hχ.differentiable (by simp) x) ((hn x hx).differentiableAt (by simp)),mul_comm (f n x)]
  have h₁ := hl.multiply hk hf.laplacian hχ.continuous
  have h₂ := hb.multiply hk hf (lap_smooth hχ).continuous
  have h₃ (i) := (hd i).multiply hk (hf.der i)
    ((continuous_const (y := (2:ℝ))).mul (smooth hχ i).continuous)
  apply (((h₁.add h₂ hp).add (h₃ 0) hp).add (h₃ 1) hp).congr hk.measurableSet
  filter_upwards [hf] with n hn x hx
  exact (lap_product hχ.contDiffAt (hn x hx)).symm

end ArchimedeanHeightPairing.Interior
