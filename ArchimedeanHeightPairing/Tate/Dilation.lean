module

public import ArchimedeanHeightPairing.Tate.Cusp
import Mathlib.Tactic

/-!
# Selecting the base disc and rescaling the Tate parameter
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Tate

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open ArchimedeanHeightPairing.NonHolder.Core Elliptic

variable {F : Surface E X} {P : Over E F.π} {n : ℕ} {ε δ r R : ℝ} {μ ψ : ℂ → ℂ}
    {s w z : ℂ} {d : F.Chart ↑(0 : ℂ)}


/-- The radius is real and positive. This fixes the base change exactly
when reading the formula for the height. -/
theorem dilate_mem (hd : 0 < δ) (hs : ‖s‖ < 1) : (δ : ℂ) * s ∈ openDisk δ := by
  rw [openDisk,mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le]
  simpa using mul_lt_mul_of_pos_left hs hd

theorem dilate_ne (hd : 0 < δ) (hs : s ≠ 0) : (δ : ℂ) * s ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne') hs

theorem dilate_inv (hd : 0 < δ) (hs : s ∈ openDisk δ) : ‖s / (δ : ℂ)‖ < 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le,div_lt_one hd]
  exact mem_ball_zero_iff.mp hs

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem good_near (F : Surface E X) :
    ∀ᶠ s : ℂ in 𝓝 (0 : ℂ), s ≠ 0 → (s : Base) ∉ F.bad := by
  obtain ⟨c⟩ := F.chart ↑(0:ℂ)
  filter_upwards [OnePoint.continuous_coe.continuousAt.eventually
    (c.U.isOpen.eventually_mem c.here)] with s hs hn
  exact c.good _ hs (fun e => hn (OnePoint.coe_injective e))

@[expose] def dilate (F : Surface E X) (hd : 0 < δ)
    (hg : ∀ s ∈ puncturedDisk δ, (s : Base) ∉ F.bad) : F.Chart ↑(0:ℂ) where
  U := ⟨((↑) : ℂ → Base) '' openDisk δ, OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball⟩
  here := mem_image_of_mem _ (zero_mem_openDisk hd)
  z y := Sphere.affineChart y / (δ : ℂ)
  x w := ↑((δ : ℂ) * w)
  center := by rw [Sphere.affineChart_coe,zero_div]
  bound := by rintro _ ⟨s,hs,rfl⟩; rw [Sphere.affineChart_coe]; exact dilate_inv hd hs
  mem := fun _ hw => mem_image_of_mem _ (dilate_mem hd hw)
  left := by
    rintro _ ⟨s,_,rfl⟩
    rw [Sphere.affineChart_coe,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')]
  right := by
    intro w _
    rw [Sphere.affineChart_coe,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')]
  forward := by
    rintro _ ⟨s,_,rfl⟩
    have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω Sphere.affineChart (s : Base) := by
      rw [← Sphere.chartAt_coe]
      exact contMDiffOn_chart.contMDiffAt ((chartAt ℂ (s : Base)).open_source.mem_nhds
        (mem_chart_source ℂ _))
    exact (h.mul contMDiffAt_const).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  backward := fun w _ => (Sphere.contMDiff_coe _).comp w (contMDiffAt_const.mul contMDiffAt_id)
  good := by
    rintro _ ⟨s,hs,rfl⟩ hn
    exact hg _ ⟨hs,fun e => hn (congrArg ((↑) : ℂ → Base) (show s = 0 from e))⟩

namespace Cusp

variable (A : Cusp F n ε ψ)

omit [IsManifold 𝓘(ℂ,E) ω X]

include A

theorem select (hr : 0 < r) (hR : r < R) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ s ∈ puncturedDisk δ, (s : Base) ∉ F.bad) ∧
      ∀ s ∈ openDisk δ, s ∈ openDisk ε ∧ ‖s ^ n * ψ s‖ < r / R := by
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp ((good_near F).and (A.thin hr hR))
  exact ⟨d,hd,fun _ hs => (h hs.1).1 hs.2,fun _ hs => (h hs).2⟩

theorem rescale (hd : 0 < δ) (hi : openDisk δ ⊆ openDisk ε) :
    HasOrder (fun s : ℂ => ((δ : ℂ) * s) ^ n * ψ ((δ : ℂ) * s)) n := by
  have h : MapsTo (fun s : ℂ => (δ : ℂ) * s) (openDisk 1) (openDisk ε) :=
    fun _ hs => hi (dilate_mem hd (mem_ball_zero_iff.mp hs))
  refine ⟨A.order,1,fun s => (δ : ℂ)^n * ψ ((δ : ℂ) * s),one_pos,⟨?_,?_⟩,?_⟩
  · exact (differentiable_const _).differentiableOn.mul (A.unit.1.comp
      ((differentiable_const _).differentiableOn.mul differentiableOn_id) h)
  · exact fun s hs => mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hd.ne'))
      (A.unit.2 _ (h hs))
  intro s _
  dsimp only
  rw [mul_pow,mul_comm ((δ:ℂ)^n),mul_assoc]

end Cusp
end ArchimedeanHeightPairing.Tate
