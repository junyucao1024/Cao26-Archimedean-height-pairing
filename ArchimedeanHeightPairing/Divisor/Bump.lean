module

public import ArchimedeanHeightPairing.Divisor.Chern
import Mathlib.Tactic

/-!
# Detecting a constant off a finite singular set

Approximate point evaluation by nonnegative smooth tests of mass one.
A difference of such tests is the curvature of a smooth potential.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [SecondCountableTopology M]
    {g : KahlerForm 1 M} {f h u v : M → ℝ} {Z W : Cycle M} {x y : M}

namespace Green

theorem bump (g : KahlerForm 1 M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ a : M → ℝ, Smooth 1 a ∧ tsupport a ⊆ U ∧ (∀ z, 0 ≤ a z) ∧
      (∫ z, a z ∂g.volume) = 1 := by
  have hx := mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨χ,hχ,h₀,h₁⟩ := smooth_separation Line isOpen_interior.isClosed_compl
    (isClosed_singleton (x := x)) (S := (interior U)ᶜ) (by simp [hx])
  let a (z) := χ z * χ z
  have ha : Smooth 1 a := hχ.mul hχ
  have hn (z) : 0 ≤ a z := mul_self_nonneg _
  let d := ∫ z, a z ∂g.volume
  have hd : 0 < d := integral_pos_of_integrable_nonneg_ne_zero ha.continuous
    (Poisson.integrable g ha.continuous) hn (x := x) (by
      simp [a, (h₁ x rfl).self_of_nhds])
  refine ⟨d⁻¹ • a, ha.smul _, ?_, fun z => mul_nonneg (inv_nonneg.mpr hd.le) (hn z), ?_⟩
  · intro z hz
    by_contra hm
    refine absurd hz (notMem_tsupport_iff_eventuallyEq.mpr ?_)
    filter_upwards [h₀ z (fun h => hm (interior_subset h))] with y hy
    simp [a, hy]
  · simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    exact inv_mul_cancel₀ hd.ne'

theorem localize (g : KahlerForm 1 M)
    (hx : ∀ᶠ z in 𝓝 x, ContinuousAt f z) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : M → ℝ, Smooth 1 a ∧ (∫ z, a z ∂g.volume) = 1 ∧
      Integrable (fun z => f z * a z) g.volume ∧
      (f x - ε ≤ ∫ z, f z * a z ∂g.volume) ∧ (∫ z, f z * a z ∂g.volume) ≤ f x + ε := by
  have h : ∀ᶠ z in 𝓝 x, ContinuousAt f z ∧ f z ∈ Ioo (f x - ε) (f x + ε) :=
    hx.and (hx.self_of_nhds.eventually (isOpen_Ioo.eventually_mem ⟨by linarith, by linarith⟩))
  obtain ⟨a,ha,hs,hn,he⟩ := bump g (x := x) (U := {z | ContinuousAt f z ∧
    f z ∈ Ioo (f x - ε) (f x + ε)}) h
  have hc : Continuous (fun z => f z * a z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ tsupport a
    · exact (hs hz).1.mul ha.continuous.continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
      change a w = 0 at hw
      simp [hw]
  have hi := Poisson.integrable g hc
  have hi' (c : ℝ) := (Poisson.integrable g ha.continuous).const_mul c
  have ht (z : M) : (f x - ε) * a z ≤ f z * a z ∧ f z * a z ≤ (f x + ε) * a z := by
    by_cases hz : a z = 0
    · simp [hz]
    have hm := (hs (subset_tsupport _ hz)).2
    exact ⟨mul_le_mul_of_nonneg_right hm.1.le (hn z), mul_le_mul_of_nonneg_right hm.2.le (hn z)⟩
  refine ⟨a, ha, he, hi, ?_, ?_⟩
  · simpa only [integral_const_mul, he, mul_one] using
      integral_mono (hi' (f x - ε)) hi (fun z => (ht z).1)
  · simpa only [integral_const_mul, he, mul_one] using
      integral_mono hi (hi' (f x + ε)) (fun z => (ht z).2)

theorem same
    (ht : ∀ a, Smooth 1 a → (∫ z, a z ∂g.volume) = 0 → (∫ z, f z * a z ∂g.volume) = 0)
    (hx : ∀ᶠ z in 𝓝 x, ContinuousAt f z) (hy : ∀ᶠ z in 𝓝 y, ContinuousAt f z) :
    f x = f y := by
  by_contra hn
  let ε := |f x - f y| / 3
  have hp : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (by norm_num)
  obtain ⟨a, ha, h₁, hi, h₂, h₃⟩ := localize g hx hp
  obtain ⟨b, hb, h₄, hj, h₅, h₆⟩ := localize g hy hp
  have he := ht (a - b) (ha.sub hb) (by
    rw [integral_sub' (Poisson.integrable g ha.continuous) (Poisson.integrable g hb.continuous),
      h₁, h₄, sub_self])
  simp only [Pi.sub_apply, mul_sub, integral_sub hi hj] at he
  have h : |f x - f y| ≤ 2 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
  dsimp [ε] at h hp
  linarith

end Green
end ArchimedeanHeightPairing
