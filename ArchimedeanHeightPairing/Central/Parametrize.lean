module

public import ArchimedeanHeightPairing.Central.Gradient
import Mathlib.Tactic

/-!
# Factorization of a central parametrization through a slice

The map to the fibre coordinate need not be invertible. This lets
us use the same identities at ramification points and on exceptional
curves.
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

open InnerProductSpace

variable {q : ℂ → X}

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem p_hol (hz : toLine z ∈ C.domain s) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ω (p C s) z :=
  (Regular.backward C hz).comp (f := fun w => (s,toLine w)) _
    (contDiffAt_const.prodMk toLine_analytic.contDiffAt).contMDiffAt

theorem Valid.area_p (hz : Valid C V s z) (hv : V ∈ D.frames) :
    MetricForm.form D.kahler.toLocalPotentials (p C s) z = area C V s z := by
  let := (show Nonempty (level D.π s) from ⟨⟨p C s z,level_p hz.1⟩⟩)
  rw [MetricForm.on_frame _ (p_hol hz.1) hv hz.2,← hz.factor hv]
  exact congrArg (· / 2) (levi_congr (hz.agree V.pot) 1)

theorem Valid.form_p (hz : Valid C V s z) (α : Form E X) :
    DiscForm.ofForm α (p C s) z = Regular.formValue C α (s,toLine z) := by
  let := (show Nonempty (level D.π s) from ⟨⟨p C s z,level_p hz.1⟩⟩)
  have he : p C s =ᶠ[𝓝 z] Subtype.val ∘ disc C s := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id :
      ContinuousAt (fun y => (s,y)) z).eventually hz.near] with y hy
    exact hy.disc_val.symm
  rw [DiscForm.ofForm,α.pull_congr he,disc,← Function.comp_assoc,
    α.pull_comp toLine_analytic.contDiffAt (C.param hz.1).1,
    show fderiv ℂ toLine z 1 = axis from
      congrArg (· (1:ℂ)) toLine.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv,
    Regular.form_slice C hz.1]

structure Along (D : Degeneration E X 1) (q : ℂ → X) (z : ℂ) : Prop where
  hol : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ω q z
  base : ∀ᶠ w in 𝓝 z, D.π (q w) = 0
  regular : q z ∈ reg D

namespace Along

variable (h : Along D q z)
include h

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem factor (hc : q z ∈ C.chart.source) :
    AnalyticAt ℂ (coord C ∘ q) z ∧ q =ᶠ[𝓝 z] (p C 0 ∘ (coord C ∘ q)) :=
  ⟨((coord_hol hc).comp _ h.hol).contDiffAt.analyticAt,
   (h.base.and (h.hol.continuousAt.eventually (C.chart.open_source.eventually_mem hc))).mono
    fun _ hw => (recover hw.2 hw.1).symm⟩

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem pull (hc : q z ∈ C.chart.source) {F : DiscForm X}
    (hf : ∀ y, DiscForm.RegularAt E F y) :
    F q z = ‖fderiv ℂ (coord C ∘ q) z 1‖ ^ 2 * F (p C 0) (coord C (q z)) := by
  obtain ⟨ha,he⟩ := h.factor hc
  rw [(hf _).congr rfl he]
  exact (hf _).comp rfl (p_hol (mem_coord hc h.regular.1)) ha.contDiffAt

theorem area_eq (hc : q z ∈ C.chart.source) (hv : V ∈ D.frames) (hm : q z ∈ V.domain) :
    MetricForm.form D.kahler.toLocalPotentials q z =
      ‖fderiv ℂ (coord C ∘ q) z 1‖ ^ 2 * area C V 0 (coord C (q z)) := by
  rw [h.pull hc (fun y => (MetricForm.smooth _ y).toRegularAt),
    (Valid.coord hc h.regular.1 hm).area_p hv]

theorem trace_eq [T2Space X] (α : Form E X) :
    DiscForm.ofForm α q z = trace D α (q z) * MetricForm.form D.kahler.toLocalPotentials q z := by
  obtain ⟨he,C,hc⟩ := h.regular
  obtain ⟨V,hv,hm⟩ := D.kahler.cover (q z)
  have hh := Valid.coord hc he hm
  rw [h.pull hc (fun y => (DiscForm.ofForm_smooth α y).toRegularAt),hh.form_p,
    ← trace_slice hh hv,recover hc he,h.area_eq hc hv hm]
  ring

end Along

end ArchimedeanHeightPairing.Central
