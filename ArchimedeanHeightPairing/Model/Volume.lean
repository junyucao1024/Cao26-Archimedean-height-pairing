module

public import ArchimedeanHeightPairing.Strict.Characterization
import Mathlib.Tactic

/-!
# The Kähler form as a test for specialization

Use the given local potentials on the original surface. In every
fibre chart this form has density one. It remains smooth on the
modification but can vanish along the contracted curves.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
variable [IsManifold 𝓘(ℂ, E) ω X] {F : Set (Frame X)} {V : Frame X} {x : X}


namespace MetricForm

variable (b : LocalPotentials E F) {u : ℂ → X} {z : ℂ}

@[expose] def frame (x : X) := (b.cover x).choose

@[expose] def form : DiscForm X := fun u z => levi ((frame b (u z)).pot ∘ u) z 1 / 2

theorem on_frame (hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω u z) (hv : V ∈ F)
    (hx : u z ∈ V.domain) : form b u z = levi (V.pot ∘ u) z 1 / 2 := by
  obtain ⟨hw, hh⟩ := (b.cover (u z)).choose_spec
  exact congrArg (· / 2) (b.agree_pull hu hw hh hv hx 1)

include b in
theorem potential (hv : V ∈ F) (hx : x ∈ V.domain) : SmoothNear E V.pot x := by
  unfold SmoothNear
  filter_upwards [V.isOpen.eventually_mem hx] with y hy
  let c := chartAt E y
  have h : y ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c y :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds h)
  apply ((b.smooth _ hv y hy).contMDiffAt.comp y hc).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem h] with w hw
  exact congrArg V.pot (c.left_inv hw).symm

theorem curvature (hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω u z) (hv : V ∈ F)
    (hx : u z ∈ V.domain) : form b u z = -(2 * Real.pi) * DiscForm.dd V.pot u z := by
  rw [on_frame b hu hv hx, DiscForm.dd, minusDDC]
  have := Real.pi_pos
  field_simp
  ring

theorem smooth (x : X) : DiscForm.SmoothAt E (form b) x := by
  obtain ⟨V, hv, hx⟩ := b.cover x
  let G := DiscForm.scale (fun _ => -(2 * Real.pi)) (DiscForm.dd V.pot)
  have hg : DiscForm.SmoothAt E G x :=
    (DiscForm.dd_smooth (potential b hv hx)).scale contMDiffAt_const
  have he {u : ℂ → X} {z : ℂ} (hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω u z)
      (hz : u z ∈ V.domain) : form b u z = G u z := curvature b hu hv hz
  constructor
  · constructor
    · intro p z e hp
      refine (hg.smooth e hp).congr_of_eventuallyEq ?_
      filter_upwards [holomorphic_near hp, hp.continuousAt.eventually
        (V.isOpen.eventually_mem (e.symm ▸ hx))] with w hw hw'
      exact he hw hw'
    · intro p q z _ he'
      rw [form, form, he'.eq_of_nhds]
      exact congrArg (· / 2) (levi_congr (he'.fun_comp _) _)
    · intro p u z e hp hu
      have hh : p (u z) ∈ V.domain := e.symm ▸ hx
      rw [he (hp.comp z hu.contMDiffAt) hh, he hp hh, hg.comp e hp hu]
  · intro p z e hp
    obtain ⟨H, hH, hh⟩ := hg.plane e hp
    refine ⟨H, hH, ?_⟩
    filter_upwards [hh, holomorphic_near hp, hp.continuousAt.eventually
      (V.isOpen.eventually_mem (e.symm ▸ hx))] with w hw ha hm u a hu hd
    subst w
    exact (he (ha.comp a hd.contMDiffAt) hm).trans (hw u a rfl hd)

theorem nonnegative (b : Background E F) (hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω u z) :
    0 ≤ form b.toLocalPotentials u z := by
  obtain ⟨V, hv, hx⟩ := b.cover (u z)
  rw [on_frame _ hu hv hx]
  exact div_nonneg (b.nonneg_pull hu hv hx 1) zero_le_two

end MetricForm

namespace Resolution

variable (R : Resolution B Y D t)

@[expose] def area : DiscForm Y :=
  DiscForm.pull R.f (MetricForm.form D.kahler.toLocalPotentials)

theorem area_smooth (y : Y) : DiscForm.SmoothAt B R.area y :=
  (MetricForm.smooth _ _).pull (R.hol y)

theorem area_nonneg {u : ℂ → Y} {z : ℂ} (hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω u z) :
    0 ≤ R.area u z := MetricForm.nonnegative D.kahler ((R.hol _).comp z hu)

theorem traces_area (hs : s ≠ 0) : R.Traces s R.area 1 := by
  intro p z hp V hv hx
  have he : R.f ∘ R.up s ∘ p = Subtype.val ∘ p := funext fun _ => R.up_val hs _
  rw [area, DiscForm.pull, he, MetricForm.on_frame _ hp.1 hv hx, Pi.one_apply, mul_one]
  rfl

theorem density_area [T2Space X] (hs : Admissible t s) : R.den s R.area = 1 := by
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  exact (R.traces_area hs.1).den_eq G

end Resolution
end ArchimedeanHeightPairing
