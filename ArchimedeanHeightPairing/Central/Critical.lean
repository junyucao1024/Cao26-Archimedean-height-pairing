module

public import ArchimedeanHeightPairing.Central.Chart
public import ArchimedeanHeightPairing.Strict.Degree
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib.Tactic

/-!
# Finiteness of the excluded set on a reduced branch

The two partial derivatives of the parameter cut out the critical
locus. Their pullbacks to a compact connected normalization cannot
vanish identically because multiplicity one gives a transverse local
parameter at some point of each component.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

open TauCeti ArchimedeanHeightPairing.FibreAnalysis.Analytic

@[expose] def critical (D : Degeneration E X 1) : Set X :=
  (⋃ C : Box E D.π 1, C.chart.source)ᶜ

theorem critical_iff (D : Degeneration E X 1) (x : X) :
    x ∈ critical D ↔ ¬ IsRegularPoint 𝓘(ℂ,E) 𝓘(ℂ) D.π x := by
  rw [critical,mem_compl_iff,mem_iUnion]
  apply not_congr
  refine ⟨?_,fun h => Box.of_surjective D.coordinates (D.holomorphic _) (isRegularPoint_iff.mp h)⟩
  rintro ⟨C,hc⟩
  let f := fun t => C.point t (C.coord x)
  have hx : f (D.π x) = x := C.recover hc rfl
  have ht := C.coord_mem hc (rfl : D.π x = D.π x)
  have hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ω f (D.π x) :=
    (Regular.backward C ht).comp (f := fun s => (s,C.coord x)) _
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have hh : D.π ∘ f =ᶠ[𝓝 (D.π x)] id := by
    have he : ContinuousAt (fun s => (s,C.coord x)) (D.π x) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [he.eventually (C.chart.open_target.eventually_mem ht)] with s hs
    exact C.point_level hs
  have h := isRegularPoint_of_comp_eventuallyEq_id
    ((D.holomorphic _).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)) hh
  rwa [hx] at h

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem zero_linear (L : E ≃L[ℂ] (Fin (1+1) → ℂ)) (T : E →L[ℂ] ℂ) :
    T = 0 ↔ ∀ i, T (L.symm (Pi.single i 1)) = 0 := by
  refine ⟨fun h => by simp [h],fun h => ?_⟩
  have he : T.toLinearMap.comp L.symm.toLinearEquiv.toLinearMap = 0 := by
    apply (Pi.basisFun ℂ (Fin (1+1))).ext
    intro i
    rw [Pi.basisFun_apply]
    exact h i
  ext v
  have hz : T (L.symm (L v)) = 0 :=
    congrArg (fun F : (Fin (1+1) → ℂ) →ₗ[ℂ] ℂ => F (L v)) he
  rwa [L.symm_apply_apply] at hz

theorem critical_equations {f : ℂ → X} (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ω f z)
    (D : Degeneration E X 1) : Equations (f ⁻¹' critical D) z := by
  let e := chartAt E (f z)
  have hs : f z ∈ e.source := mem_chart_source _ _
  have ht := e.map_source hs
  have hm : e ∈ IsManifold.maximalAtlas 𝓘(ℂ,E) ω X := IsManifold.chart_mem_maximalAtlas _
  let F := D.π ∘ e.symm
  have hF : AnalyticAt ℂ F ((e ∘ f) z) :=
    ((D.holomorphic _).comp _ (contMDiffOn_chart_symm.contMDiffAt
      (e.open_target.mem_nhds ht))).contDiffAt.analyticAt
  have he : AnalyticAt ℂ (e ∘ f) z :=
    ((contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hs)).comp _ hf).contDiffAt.analyticAt
  refine ⟨1+1,fun i w => fderiv ℂ F (e (f w)) (D.coordinates.symm (Pi.single i 1)),
    fun i => (((hF.fderiv.comp he).contDiffAt).clm_apply contDiffAt_const).analyticAt,?_⟩
  filter_upwards [hf.continuousAt.eventually (e.open_source.eventually_mem hs)] with w hw
  have hh := (e.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hm (e.map_source hw)
    ).isRegularPoint_comp_iff (f := D.π) (J := 𝓘(ℂ)) (by simp)
  rw [e.left_inv hw,isRegularPoint_iff_surjective_fderiv,ContinuousLinearMap.surjective_iff_ne_zero]
    at hh
  rw [mem_preimage,critical_iff,← hh,not_not]
  exact zero_linear D.coordinates _

theorem some_submersion (hr : Reduced D) (S : Irreducible D) : ∃ x ∈ S.val, x ∉ critical D := by
  have hs := D.multiplicity_spec S.property
  rw [hr S] at hs
  obtain ⟨_,x,hx,U,ho,hu,g,_,hg,he⟩ := hs
  refine ⟨x,hx,?_⟩
  rw [critical_iff,not_not]
  apply (isRegularPoint_iff.mpr hg).congr_of_eventuallyEq
  filter_upwards [ho.eventually_mem hu] with y hy
  exact (he y hy).1.trans (pow_one _)

end ArchimedeanHeightPairing.Central
