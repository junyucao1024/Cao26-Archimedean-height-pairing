module

public import ArchimedeanHeightPairing.Interior.Diagonal
public import ArchimedeanHeightPairing.Smooth.Disc
public import ArchimedeanHeightPairing.Vertical.Energy
import Mathlib.Tactic

/-!
# Coordinates on the regular locus of the central fibre

No continuity of the potentials in the transverse direction is
required. The coordinate on a fibre is a single complex number.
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

@[expose] def reg (D : Degeneration E X 1) : Set X :=
  {x | D.π x = 0 ∧ ∃ C : Box E D.π 1, x ∈ C.chart.source}

@[expose] def p (C : Box E D.π 1) (s z : ℂ) := C.point s (toLine z)

@[expose] def coord (C : Box E D.π 1) (x : X) := toLine.symm (C.coord x)

@[expose] def area (C : Box E D.π 1) (V : Frame X) (s z : ℂ) :=
  Regular.areaValue C V (s,toLine z)

@[expose] def slice (C : Box E D.π 1) (U : X → ℝ) (s : ℂ) := U ∘ p C s

@[expose] def Valid (C : Box E D.π 1) (V : Frame X) (s z : ℂ) : Prop :=
  toLine z ∈ C.domain s ∧ p C s z ∈ V.domain

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem level_p (hz : toLine z ∈ C.domain s) : D.π (p C s z) = s :=
  C.point_level hz

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem reg_p (hz : toLine z ∈ C.domain 0) : p C 0 z ∈ reg D :=
  ⟨level_p hz,C,C.chart.map_target hz⟩

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem coord_p (hz : toLine z ∈ C.domain s) : coord C (p C s z) = z := by
  rw [coord,Box.coord,p,C.coordinate hz]
  exact toLine.symm_apply_apply _

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem mem_coord (hc : x ∈ C.chart.source) (hx : D.π x = s) :
    toLine (coord C x) ∈ C.domain s := by
  rw [coord,toLine.apply_symm_apply]
  exact C.coord_mem hc hx

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem recover (hc : x ∈ C.chart.source) (hx : D.π x = s) : p C s (coord C x) = x := by
  rw [p,coord,toLine.apply_symm_apply,C.recover hc hx]

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Valid.coord (hc : x ∈ C.chart.source) (hx : D.π x = s) (hv : x ∈ V.domain) :
    Valid C V s (Central.coord C x) :=
  ⟨mem_coord hc hx,by rwa [recover hc hx]⟩

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem coord_hol (hc : x ∈ C.chart.source) : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω (coord C) x :=
  fromLine_analytic.contDiffAt.contMDiffAt.comp x (C.analytic_coord hc)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem p_continuous (hz : toLine z ∈ C.domain s) :
    ContinuousAt (Function.uncurry (p C)) (s,z) :=
  (C.chart.continuousAt_symm hz).comp (f := fun w : ℂ × ℂ => (w.1,toLine w.2))
    (continuousAt_fst.prodMk (toLine.continuous.continuousAt.comp continuousAt_snd))

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Valid.near (h : Valid C V s z) : ∀ᶠ w : ℂ × ℂ in 𝓝 (s,z), Valid C V w.1 w.2 := by
  have hm : ContinuousAt (fun w : ℂ × ℂ => (w.1,toLine w.2)) (s,z) :=
    continuousAt_fst.prodMk (toLine.continuous.continuousAt.comp continuousAt_snd)
  exact (hm.eventually (C.chart.open_target.eventually_mem h.1)).and
    ((p_continuous h.1).eventually (V.isOpen.eventually_mem h.2))

theorem Valid.pos (h : Valid C V s z) (hv : V ∈ D.frames) : 0 < area C V s z :=
  Regular.area_pos C h.1 hv h.2

theorem Valid.continuous (h : Valid C V s z) (hv : V ∈ D.frames) :
    ContinuousAt (Function.uncurry (area C V)) (s,z) :=
  ((levi_smooth (D.kahler.smooth_pull (Regular.backward C h.1) hv h.2)
    Regular.vertical).div_const 2).continuousAt.comp
      (f := fun w : ℂ × ℂ => (w.1,toLine w.2))
      (continuousAt_fst.prodMk (toLine.continuous.continuousAt.comp continuousAt_snd))

end ArchimedeanHeightPairing.Central
