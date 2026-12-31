module

public import ArchimedeanHeightPairing.Central.Window
import Mathlib.Tactic

/-!
# The signed equation and the Dirichlet density in one coordinate

The factors of two come from the complex Laplacian and the area
form. The Dirichlet integrand after pulling back the volume is just
the sum of squares of the two real directional derivatives.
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

theorem twice {f : ℂ → ℝ} (h : ContDiffAt ℝ ∞ f z) (v : ℂ) :
    Lelong.dir v (Lelong.dir v f) z = second f z v := by
  have hd := (h.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  rw [Lelong.dir, show fderiv ℝ (Lelong.dir v f) z = _ from he.fderiv]
  simp [second]

theorem lap_dd {f : ℂ → ℝ} (h : ContDiffAt ℝ ∞ f z) :
    Interior.lap f z = -(4 * Real.pi) * minusDDC f z 1 := by
  simp only [Interior.lap,Interior.D,Interior.axis,Fin.isValue,Matrix.cons_val_zero,
    Matrix.cons_val_one,twice h,minusDDC,levi,smul_eq_mul,mul_one]
  field_simp

@[expose] def grad (f : ℂ → ℝ) (z : ℂ) :=
  (Interior.D ⟨0,Nat.zero_lt_succ 1⟩ f z) ^ 2 + (Interior.D ⟨1,Nat.one_lt_two⟩ f z) ^ 2

theorem grad_eq (f : ℂ → ℝ) (z : ℂ) : grad f z = energy f z 1 := by
  simp only [grad,Interior.D,Lelong.dir,energy,smul_eq_mul,mul_one]
  rfl

theorem grad_congr {f g : ℂ → ℝ} (h : f =ᶠ[𝓝 z] g) : grad f z = grad g z := by
  rw [grad,grad,Interior.d_eq h,Interior.d_eq h]

@[expose] def OnFibre (D : Degeneration E X 1) (U T : X → ℝ) (s : ℂ) : Prop :=
  TraceEq E 1 D.π D.frames s (U ∘ Subtype.val) (fun x => -((↑(2 : ℕ) : ℝ) * Real.pi) * T x.val)

variable [Nonempty (level D.π s)]

@[expose] def disc (C : Box E D.π 1) (s : ℂ) [Nonempty (level D.π s)] :=
  C.lift s ∘ toLine

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Valid.disc_val (h : Valid C V s z) : (disc C s z).val = p C s z :=
  C.lift_val h.1

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Valid.agree (h : Valid C V s z) (U : X → ℝ) :
    slice C U s =ᶠ[𝓝 z] (U ∘ Subtype.val) ∘ disc C s := by
  filter_upwards [(continuousAt_const.prodMk continuousAt_id :
    ContinuousAt (fun y => (s,y)) z).eventually h.near] with y hy
  exact congrArg U hy.disc_val.symm

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Valid.isDisc (h : Valid C V s z) : Disc E (disc C s) z := by
  obtain ⟨hf,r,hr,he⟩ := C.param h.1
  refine ⟨hf.comp z toLine_analytic.contDiffAt.contMDiffAt,
    toLine.symm ∘ r,fromLine_analytic.contDiffAt.contMDiffAt.comp _ hr,?_⟩
  filter_upwards [toLine.continuous.continuousAt.eventually he] with w hw
  exact (congrArg toLine.symm hw).trans (toLine.symm_apply_apply _)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Valid.mem (h : Valid C V s z) : (disc C s z).val ∈ V.domain := by
  rw [h.disc_val]
  exact h.2

theorem Valid.factor (h : Valid C V s z) (hv : V ∈ D.frames) :
    areaFactor V (disc C s) z = area C V s z := by
  have hd := D.kahler.smooth_pull (C.param h.1).1 hv h.mem
  change levi ((V.pot ∘ Subtype.val ∘ C.lift s) ∘ toLine) z 1 / 2 = _
  rw [levi_comp (hd.of_le (by simp)) (toLine_analytic.contDiffAt.of_le (by simp)),
    show fderiv ℂ toLine z 1 = axis from
      congrArg (· (1:ℂ)) toLine.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv,
    Regular.area_slice C h.1 hv h.mem]
  rfl

omit [IsManifold 𝓘(ℂ, E) ω X] [Nonempty (level D.π s)] in
theorem Valid.smooth (h : Valid C V s z) (hu : OnFibre D U T s) :
    ContDiffAt ℝ ∞ (slice C U s) z := by
  let := (show Nonempty (level D.π s) from ⟨⟨p C s z,level_p h.1⟩⟩)
  exact ((hu _ _ (C.param h.1)).1.comp z ((toLine_analytic.of_le
    (m := ∞) (by simp)).restrict_scalars ℝ).contDiffAt).congr_of_eventuallyEq (h.agree U)

omit [Nonempty (level D.π s)] in
theorem Valid.equation (h : Valid C V s z) (hv : V ∈ D.frames) (hu : OnFibre D U T s) :
    Interior.lap (slice C U s) z = rhs C V T s z := by
  let := (show Nonempty (level D.π s) from ⟨⟨p C s z,level_p h.1⟩⟩)
  have he := disc_curvature (a := T ∘ Subtype.val) hu h.isDisc hv h.mem
  rw [Interior.lap_eq (h.agree U),lap_dd ((h.smooth hu).congr_of_eventuallyEq
    (h.agree U).symm),← he,h.factor hv,Function.comp_apply,h.disc_val]
  rfl

theorem Valid.energy (h : Valid C V s z) (hv : V ∈ D.frames)
    (hu : OnFibre D U T s) (G : MetricFibre D s) :
    let := G.atlas
    let := G.manifold
    areaFactor V (disc C s) z *
      densityEnergy G.g (T ∘ Subtype.val) (U ∘ Subtype.val) (disc C s z) =
        grad (slice C U s) z := by
  rw [grad_congr (h.agree U),grad_eq]
  exact energy_disc G (G.trace_iff.mp hu) h.isDisc hv h.mem

end ArchimedeanHeightPairing.Central
