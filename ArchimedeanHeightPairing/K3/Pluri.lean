module

public import ArchimedeanHeightPairing.K3.Gradient
import Mathlib.Tactic
import TauCeti.Analysis.Analytic.Constructions

/-!
# A differential from locally pluriharmonic representatives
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

variable {B D : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    {p : B → M} {q : D → B} {b : B} {a : D}


@[expose] def Pluriharmonic (G : M → M → ℂ) : Prop :=
  ∀ x, Pluri (re ∘ G x) x ∧ Pluri (im ∘ G x) x

@[expose] def form (G : M → M → ℂ) (p : B → M) (b : B) : B →L[ℂ] ℂ :=
  linear (defect (G (p b) ∘ p) b)

namespace Compatible

variable (h : Compatible G)
include h

theorem regular_chart (x : M) :
    ∀ᶠ w in 𝓝 (chartAt V x x), ContDiffAt ℝ ∞ (G x ∘ (chartAt V x).symm) w := by
  let e := chartAt V x
  have hx : x ∈ e.source := mem_chart_source V x
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto
  filter_upwards [e.open_target.eventually_mem (e.map_source hx),
      ht.eventually (h x)] with w hw hy
  exact (hy.1.comp w (hol_smooth (inv_hol hw))).contDiffAt

omit [FiniteDimensional ℂ B] in
theorem agrees (hp : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,V) ω p b) :
    form G p =ᶠ[𝓝 b] fun w => linear (defect (G (p b) ∘ p) w) := by
  filter_upwards [hp.continuousAt.eventually (h (p b)), holomorphic_near hp] with a hy ha
  have hi := hol_smooth ha
  have h₁ := ((h.smooth _).comp a hi).contDiffAt.differentiableAt (by simp)
  have h₂ := (hy.1.comp a hi).contDiffAt.differentiableAt (by simp)
  have hd := (hy.2.comp a ha).contDiffAt.differentiableAt (by simp)
  exact congrArg linear (defect_eq h₁ h₂ hd)

omit [FiniteDimensional ℂ B] in
theorem analytic (hg : Pluriharmonic G)
    (hp : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,V) ω p b) (v : B) :
    AnalyticAt ℂ (fun w => form G p w v) b := by
  let x := p b
  let e := chartAt V x
  let u := e ∘ p
  let f := G x ∘ e.symm
  have hu : AnalyticAt ℂ u b := ((direct x).comp b hp).contDiffAt.analyticAt
  have hv : AnalyticAt ℂ (fun w => fderiv ℂ u w v) b :=
    hu.fderiv.clm_apply analyticAt_const
  have h₀ : ∀ r, AnalyticAt ℂ (fun w => linear (defect f w) r) (u b) :=
    gradient_local (h.regular_chart x) (hg x).1 (hg x).2
  have hh := moving (L := fun w => linear (defect f (u w))) hv fun r => (h₀ r).comp hu
  have he : G x ∘ p =ᶠ[𝓝 b] f ∘ u := by
    filter_upwards [hp.continuousAt.eventually (e.open_source.eventually_mem
      (mem_chart_source V x))] with y hy
    exact congrArg (G x) (e.left_inv hy).symm
  apply hh.congr
  filter_upwards [h.agrees hp,he.eventuallyEq_nhds,hu.eventually_analyticAt,
    hu.continuousAt.eventually (h.regular_chart x)] with y hy ha hb hd
  rw [hy,defect_congr ha,linear_chain hb.differentiableAt (hd.differentiableAt (by simp))]

omit [IsManifold 𝓘(ℂ,V) ω M] [FiniteDimensional ℂ B] [FiniteDimensional ℂ D] in
theorem chain (hq : ContDiffAt ℂ ω q a) (hp : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,V) ω p (q a))
    (v : D) : form G (p ∘ q) a v = form G p (q a) (fderiv ℂ q a v) :=
  linear_chain (hq.differentiableAt (by simp))
    (((h.smooth _).comp _ (hol_smooth hp)).contDiffAt.differentiableAt (by simp)) v

@[expose] def differential (h : Compatible G) (hg : Pluriharmonic G) : Differential V M where
  pull := form G
  analytic := h.analytic hg
  congr := by
    intro B _ _ _ p r a he
    unfold form
    rw [he.eq_of_nhds,defect_congr (he.fun_comp (G (r a)))]
  chain := h.chain

end Compatible
end ArchimedeanHeightPairing.K3
