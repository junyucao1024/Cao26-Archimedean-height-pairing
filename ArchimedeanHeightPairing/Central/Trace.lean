module

public import ArchimedeanHeightPairing.Central.Weak
public import ArchimedeanHeightPairing.Central.Energy
import Mathlib.Tactic

/-!
# The vertical trace of a smooth ambient form

On the smooth levels this is the usual density. The formula in a
product chart extends it continuously through each regular central
point, independently of the chart. Values at critical points are unused.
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

@[expose] def datum (D : Degeneration E X 1) (α : Form E X) :=
  onTotal D (Fibre.density D α)

@[expose] def trace (D : Degeneration E X 1) (α : Form E X) (x : X) :=
  limUnder (𝓝[{y | D.π y ≠ 0}] x) (datum D α)

@[expose] def ratio (C : Box E D.π 1) (V : Frame X) (α : Form E X) (x : X) :=
  Regular.formValue C α (C.chart x) / Regular.areaValue C V (C.chart x)

theorem ratio_continuous (hc : x ∈ C.chart.source) (hv : V ∈ D.frames) (hm : x ∈ V.domain)
    (α : Form E X) : ContinuousAt (ratio C V α) x := by
  have hh := C.chart.map_source hc
  have hs := C.chart.continuousAt hc
  have he : C.chart.symm (C.chart x) ∈ V.domain := by rwa [C.chart.left_inv hc]
  have hp : 0 < Regular.areaValue C V (C.chart x) := by
    rw [← C.at_level hc (rfl : D.π x = D.π x)]
    exact Regular.area_pos C (C.coord_mem hc rfl) hv (by rwa [C.recover hc rfl])
  exact ((Regular.form_continuous C α hh).div
    ((levi_smooth (D.kahler.smooth_pull (Regular.backward C hh) hv he)
      Regular.vertical).div_const 2).continuousAt hp.ne').comp hs

variable [T2Space X]

theorem datum_ratio (hc : x ∈ C.chart.source) (hv : V ∈ D.frames)
    (hm : x ∈ V.domain) (hx : D.π x ≠ 0) (α : Form E X) :
    datum D α x = ratio C V α x := by
  obtain ⟨G⟩ := D.metric hx (D.disc x)
  let := G.connected
  have hz := C.coord_mem hc (rfl : D.π x = D.π x)
  have he : C.lift (D.π x) (C.coord x) = ⟨x,rfl⟩ :=
    Subtype.ext ((C.lift_val hz).trans (C.recover hc rfl))
  have hh : (C.lift (D.π x) (C.coord x)).val ∈ V.domain := by rwa [he]
  have h := (Fibre.represents D α G).ratio (C.param hz) hv hh
  rw [Regular.form_slice C hz,Regular.area_slice C hz hv hh,he,C.at_level hc rfl] at h
  exact h

theorem trace_ratio (hc : x ∈ C.chart.source) (hv : V ∈ D.frames)
    (hm : x ∈ V.domain) (α : Form E X) : trace D α x = ratio C V α x := by
  let : (𝓝[{y | D.π y ≠ 0}] x).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot,mem_closure_iff_frequently]
    by_cases hx : D.π x = 0
    · exact not_eventually.mp (D.not_zero_germ hx)
    exact (D.holomorphic.continuous.continuousAt.eventually_ne hx).frequently
  apply Tendsto.limUnder_eq
  apply (ratio_continuous hc hv hm α).continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (C.chart.open_source.mem_nhds hc),
    mem_nhdsWithin_of_mem_nhds (V.isOpen.mem_nhds hm)] with y hy hc' hm'
  exact (datum_ratio hc' hv hm' hy α).symm

theorem trace_continuous (α : Form E X) (hx : x ∈ reg D) : ContinuousAt (trace D α) x := by
  obtain ⟨_,C,hc⟩ := hx
  obtain ⟨V,hv,hm⟩ := D.kahler.cover x
  apply (ratio_continuous hc hv hm α).congr
  filter_upwards [C.chart.open_source.eventually_mem hc,V.isOpen.eventually_mem hm] with y h₁ h₂
  exact (trace_ratio h₁ hv h₂ α).symm

theorem trace_fibre (D : Degeneration E X 1) (α : Form E X) (hs : s ≠ 0)
    (x : level D.π s) : trace D α x.val = Fibre.density D α s x := by
  have hs' := (show D.π x.val = s from x.property).trans_ne hs
  obtain ⟨C,hc⟩ := D.regular _ hs'
  obtain ⟨V,hv,hm⟩ := D.kahler.cover x.val
  rw [trace_ratio hc hv hm,← datum_ratio hc hv hm hs',datum,onTotal_eq]

theorem trace_slice (hz : Valid C V s z) (hv : V ∈ D.frames) (α : Form E X) :
    area C V s z * trace D α (p C s z) = Regular.formValue C α (s,toLine z) := by
  have hx : p C s z ∈ C.chart.source := C.chart.map_target hz.1
  rw [trace_ratio hx hv hz.2,ratio,show C.chart (p C s z) = _ from C.coordinate hz.1]
  exact mul_div_cancel₀ _ (hz.pos hv).ne'

end ArchimedeanHeightPairing.Central
