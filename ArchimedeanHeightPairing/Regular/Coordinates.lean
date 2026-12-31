module

public import ArchimedeanHeightPairing.Regular.Extension
import Mathlib.Tactic

/-!
# Densities in a submersion chart

A fixed vector in the second coordinate represents the fibre tangent.
All three coefficients below are continuous on the same chart, while
the coefficient of the Kähler form is positive.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Regular

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s t : ℂ} {V : Frame X} {α β : Form E X}
    {a b u : level D.π s → ℝ} {p : X → ℝ}

abbrev ProductSpace := ℂ × Line

@[expose] def insert (s : ℂ) (z : Line) : ProductSpace := (s, z)

@[expose] def vertical : ProductSpace := (0, axis)

theorem insert_hol (s : ℂ) (z : Line) : ContDiffAt ℂ ω (insert s) z :=
  contDiffAt_const.prodMk contDiffAt_id

theorem insert_vector (s : ℂ) (z : Line) : fderiv ℂ (insert s) z axis = vertical := by
  rw [show fderiv ℂ (insert s) z = _ from
    ((hasFDerivAt_const (𝕜 := ℂ) s z).prodMk (hasFDerivAt_id (𝕜 := ℂ) z)).fderiv]
  rfl

variable (C : Box E D.π 1) {z : Line} {w : ProductSpace}

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem backward (hw : w ∈ C.chart.target) :
    ContMDiffAt 𝓘(ℂ, ProductSpace) 𝓘(ℂ, E) ω C.chart.symm w :=
  C.backward.contMDiffAt (C.chart.open_target.mem_nhds hw)

@[expose] def formValue (α : Form E X) (w : ProductSpace) := α.pull C.chart.symm w vertical

@[expose] def areaValue (V : Frame X) (w : ProductSpace) :=
  levi (V.pot ∘ C.chart.symm) w vertical / (↑(2 : ℕ) : ℝ)

@[expose] def localError (α : Form E X) (p : X → ℝ) (V : Frame X) (w : ProductSpace) :=
  (formValue C α w - minusDDC (p ∘ C.chart.symm) w vertical) / areaValue C V w

theorem form_continuous (α : Form E X) (hw : w ∈ C.chart.target) :
    ContinuousAt (formValue C α) w :=
  (α.pull_fixed (backward C hw) vertical).continuousAt

theorem form_slice [Nonempty (level D.π s)] (hz : z ∈ C.domain s) (α : Form E X) :
    α.pull (Subtype.val ∘ C.lift s) z axis = formValue C α (s, z) := by
  rw [α.pull_congr (C.lift_eq hz)]
  change α.pull (C.chart.symm ∘ insert s) z axis = _
  rw [α.pull_comp (insert_hol s z) (backward C hz), insert_vector]
  rfl

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem levi_slice [Nonempty (level D.π s)] (hz : z ∈ C.domain s) (p : X → ℝ)
    (hp : ContDiffAt ℝ ∞ (p ∘ C.chart.symm) (s, z)) :
    levi (p ∘ Subtype.val ∘ C.lift s) z axis = levi (p ∘ C.chart.symm) (s, z) vertical := by
  rw [levi_congr ((C.lift_eq hz).fun_comp p)]
  change levi ((p ∘ C.chart.symm) ∘ insert s) z axis = _
  rw [levi_comp (f := insert s) (hp.of_le (by simp)) ((insert_hol s z).of_le (by simp)), insert_vector]
  rfl

theorem area_slice [Nonempty (level D.π s)] (hz : z ∈ C.domain s)
    (hv : V ∈ D.frames) (hx : (C.lift s z).val ∈ V.domain) :
    levi (V.pot ∘ Subtype.val ∘ C.lift s) z axis / 2 = areaValue C V (s, z) := by
  rw [C.lift_val hz] at hx
  exact congrArg (· / 2) (levi_slice C hz V.pot (D.kahler.smooth_pull
    (backward C hz) hv hx))

theorem area_pos (hz : z ∈ C.domain s) (hv : V ∈ D.frames)
    (hx : C.point s z ∈ V.domain) : 0 < areaValue C V (s, z) := by
  let := (show Nonempty (level D.π s) from ⟨⟨_, C.point_level hz⟩⟩)
  have hh : (C.lift s z).val ∈ V.domain := by rwa [C.lift_val hz]
  rw [← area_slice C hz hv hh]
  exact half_pos (param_positive D (C.param hz) hv hh)

theorem error_continuous (hz : z ∈ C.domain s) (hv : V ∈ D.frames)
    (hx : C.point s z ∈ V.domain) (α : Form E X) (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ p) :
    ContinuousAt (localError C α p V) (s, z) := by
  have ha := levi_smooth (D.kahler.smooth_pull (backward C hz) hv hx) vertical
  have hh := levi_smooth ((hp _).comp _ (hol_smooth (backward C hz))).contDiffAt vertical
  exact ((form_continuous C α hz).sub (hh.neg.div_const _).continuousAt).div
    (ha.div_const _).continuousAt (area_pos C hz hv hx).ne'

theorem error_eq [Nonempty (level D.π s)] (hz : z ∈ C.domain s) (hv : V ∈ D.frames)
    (hx : (C.lift s z).val ∈ V.domain) (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ p)
    (ha : IsDensity α D s a)
    (hb : TraceEq E 1 D.π D.frames s (p ∘ Subtype.val) (fun x => -(2 * Real.pi) * b x)) :
    localError C α p V (s, z) = a (C.lift s z) - b (C.lift s z) := by
  have he := curvature_axis hb (C.param hz) hv hx
  rw [Function.comp_assoc, minusDDC, levi_slice C hz p
    ((hp _).comp _ (hol_smooth (backward C hz))).contDiffAt, area_slice C hz hv hx] at he
  have h' := ha _ _ (C.param hz) V hv hx axis
  rw [form_slice C hz, Nat.cast_ofNat, area_slice C hz hv hx] at h'
  rw [localError, minusDDC, he, h', ← sub_mul, mul_div_cancel_right₀ _
    (area_pos C hz hv (by rwa [← C.lift_val hz])).ne']

end ArchimedeanHeightPairing.Regular
