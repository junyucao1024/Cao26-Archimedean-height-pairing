module

public import ArchimedeanHeightPairing.K3.Primitive
import Mathlib.Tactic

/-!
# The global one-form associated to smooth local splittings of a holomorphic cocycle
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.K3

open Complex ContinuousAlternatingMap Elliptic.Two
open ArchimedeanHeightPairing.FibreAnalysis.Fibre

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℂ,V) ω M]
    {x y : M} {z : V} {G : M → M → ℂ}


/-- Representatives indexed by points, with no global extension assumption. -/
@[expose] def Compatible (G : M → M → ℂ) : Prop :=
  ∀ x, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℂ) ∞ (G x) y ∧
    ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ) ω (G y - G x) y

@[expose] def field (G : M → M → ℂ) : FormField V M 1 :=
  fun y => primitive (G y ∘ (chartAt V y).symm) (chartAt V y y)

theorem inv_hol (hx : z ∈ (chartAt V x).target) :
    ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) ω (chartAt V x).symm z :=
  contMDiffOn_chart_symm.contMDiffAt ((chartAt V x).open_target.mem_nhds hx)

theorem direct (x : M) : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) ω (chartAt V x) x :=
  contMDiffOn_chart.contMDiffAt ((chartAt V x).open_source.mem_nhds (mem_chart_source V x))

namespace Compatible

variable (h : Compatible G)
include h

omit [IsManifold 𝓘(ℂ,V) ω M] in
theorem smooth (x : M) : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℂ) ∞ (G x) x := (h x).self_of_nhds.1

theorem at_point (hx : z ∈ (chartAt V x).target) :
    (field G).chartRep x z = primitive
      (G ((chartAt V x).symm z) ∘ (chartAt V x).symm) z := by
  let e := chartAt V x
  let y := e.symm z
  let d := chartAt V y
  let t := d ∘ e.symm
  have hy : y ∈ d.source := mem_chart_source V _
  have hd : ContDiffAt ℂ ω t z := ((direct y).comp z (inv_hol hx)).contDiffAt
  have hg : ContDiffAt ℝ ∞ (G y ∘ d.symm) (t z) :=
    ((h.smooth y).comp_of_eq (hol_smooth (inv_hol (d.map_source hy))) (d.left_inv hy)).contDiffAt
  have he : G y ∘ e.symm =ᶠ[𝓝 z] (G y ∘ d.symm) ∘ t := by
    filter_upwards [(inv_hol hx).continuousAt.eventually (d.open_source.eventually_mem hy)]
      with w hw
    exact congrArg (G y) (d.left_inv hw).symm
  have htc : tangentCoordChange 𝓘(ℝ,V) x y y = fderiv ℝ t z := by
    have hz : extChartAt 𝓘(ℝ,V) x y = z := e.right_inv hx
    rw [tangentCoordChange_def,hz]
    simp [t,d,e]
  change (primitive (G y ∘ d.symm) (t z)).compContinuousLinearMap
    (tangentCoordChange 𝓘(ℝ,V) x y y) = primitive (G y ∘ e.symm) z
  rw [htc,((hd.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv]
  ext u
  change -(1/2:ℝ) • defect (G y ∘ d.symm) (t z) (fderiv ℂ t z (u 0)) =
    -(1/2:ℝ) • defect (G y ∘ e.symm) z (u 0)
  rw [defect_congr he,defect_chain (hd.differentiableAt (by simp)) (hg.differentiableAt (by simp))]

theorem local_rep (hx : z ∈ (chartAt V x).target)
    (hy : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,ℂ) ∞ (G y) ((chartAt V x).symm z))
    (he : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ) ω
      (G ((chartAt V x).symm z) - G y) ((chartAt V x).symm z)) :
    (field G).chartRep x z = primitive (G y ∘ (chartAt V x).symm) z := by
  have hi := hol_smooth (inv_hol hx)
  have h₁ := ((h.smooth _).comp z hi).contDiffAt.differentiableAt (by simp)
  have h₂ := (hy.comp z hi).contDiffAt.differentiableAt (by simp)
  have hd := (he.comp z (inv_hol hx)).contDiffAt.differentiableAt (by simp)
  rw [h.at_point hx,primitive,primitive,defect_eq h₁ h₂ hd]

theorem global_smooth : (field G).IsSmooth := by
  intro x z hz
  have ht : z ∈ (chartAt V x).target := hz.2
  have hi := hol_smooth (inv_hol ht)
  let y := (chartAt V x).symm z
  have hc := primitive_smooth (z := z) (f := G y ∘ (chartAt V x).symm) (((h.smooth y).comp z hi).contDiffAt)
  apply ContDiffAt.contDiffWithinAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [(chartAt V x).open_target.eventually_mem ht,
    hi.continuousAt.eventually (h y)] with w hw hy
  exact h.local_rep hw hy.1 hy.2

theorem derivative (a : M) :
    (field G).extDeriv =ᶠ[𝓝 a] mddbar 2 (re ∘ G a) := by
  filter_upwards [eventually_eventually_nhds.mpr (h a)] with x hxa
  let e := chartAt V x
  have hx : x ∈ e.source := mem_chart_source V _
  have hz := e.map_source hx
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.continuousAt_symm hz).tendsto
  have he : (field G).chartRep x =ᶠ[𝓝 (e x)] primitive (G a ∘ e.symm) := by
    filter_upwards [e.open_target.eventually_mem hz,ht.eventually hxa] with w hw hy
    exact h.local_rep hw hy.1 hy.2
  change extDeriv ((field G).chartRep x) (e x) = ddbar (re ∘ (G a ∘ e.symm)) (e x)
  rw [he.extDeriv_eq]
  apply exterior
  filter_upwards [e.open_target.eventually_mem hz,ht.eventually hxa] with w hw hy
  exact (hy.1.comp w (hol_smooth (inv_hol hw))).contDiffAt

end Compatible
end ArchimedeanHeightPairing.K3
