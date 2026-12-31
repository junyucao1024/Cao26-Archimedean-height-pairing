module

public import ArchimedeanHeightPairing.Smooth.Weights
import Mathlib.Tactic

/-!
# The normalized kernel

Subtracting the integral of the unknown kills the constant
eigenfunction. For a preferred potential this term is zero.
A free point in the first coordinate will recover the potential
between the sample points.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Regular

open MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s t : ℂ} {V : Frame X} {α β : Form E X}
    {a b u : level D.π t → ℝ} {p : X → ℝ}

namespace Cover

open Sections

variable (H : Cover D s)

@[expose] def row (x : X) (t : ℂ) (c : H.B) :=
  H.W t c * (H.M x (H.point t c) - 1)

@[expose] def k (t : ℂ) (q : H.B × H.B) := H.row (H.point t q.1) t q.2

@[expose] def entry (i j : H.centres) (q : ℂ × Line × Line) :=
  H.pos j (q.1,q.2.2) * (H.M ((H.tile i).C.point q.1 q.2.1)
    ((H.tile j).C.point q.1 q.2.2) - 1)

namespace Good

variable {H} [T2Space X] (ht : H.Good t)
include ht

theorem entry_smooth (b c : H.B) : ContDiffAt ℝ ∞ (H.entry b.1 c.1) (t,H.z b,H.z c) := by
  let x := (t,H.z b,H.z c)
  let l (q : ℂ × Line × Line) := (q.1,q.2.1)
  let r (q : ℂ × Line × Line) := (q.1,q.2.2)
  have hl : ContDiffAt ℂ ω l x := contDiffAt_fst.prodMk contDiffAt_snd.fst
  have hr : ContDiffAt ℂ ω r x := contDiffAt_fst.prodMk contDiffAt_snd.snd
  have hp := (ht.hol b).comp x hl.contMDiffAt
  have hq := (ht.hol c).comp x hr.contMDiffAt
  exact ((ht.smooth_pos c).comp (f := r) x (hol_smooth hr.contMDiffAt).contDiffAt).mul
    ((ht.smooth_M hp hq (ht.level_eq c)).sub contDiffAt_const)

theorem matrix : Local (fun q : H.B × H.B => (H.z q.1,H.z q.2)) H.k t := by
  refine ⟨(H.continuous_z.comp continuous_fst).prodMk (H.continuous_z.comp continuous_snd),
    fun q => ⟨_,ht.entry_smooth q.1 q.2,?_⟩⟩
  filter_upwards [continuousAt_snd.fst.eventually (H.nearby_index q.1),
    continuousAt_snd.snd.eventually (H.nearby_index q.2)] with a ha hb
  change H.entry a.2.1.1 a.2.2.1 (a.1,H.z a.2.1,H.z a.2.2) = _
  rw [show a.2.1.1 = q.1.1 from ha,show a.2.2.1 = q.2.1 from hb]

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {p : Z → X} {x : Z} {τ : Z → ℂ}

theorem local_row (hp : ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,E) ω p x)
    (hτ : ContDiffAt ℂ ω τ x) (he : τ x = t) :
    Local H.z (fun u => H.row (p u) (τ u)) x := by
  let r (a : Z × Line) := (τ a.1,a.2)
  let g (j : H.centres) (a : Z × Line) :=
    H.pos j (r a) * (H.M (p a.1) ((H.tile j).C.chart.symm (r a)) - 1)
  refine ⟨H.continuous_z,fun b => ⟨g b.1,?_,?_⟩⟩
  · subst t
    have hr : ContDiffAt ℂ ω r (x,H.z b) :=
      (hτ.comp (f := Prod.fst) _ contDiffAt_fst).prodMk contDiffAt_snd
    have hq := (ht.hol b).comp (f := r) (x,H.z b) hr.contMDiffAt
    have hp' := hp.comp (x,H.z b) (contDiffAt_fst (𝕜 := ℂ) (n := ω)).contMDiffAt
    exact ((ht.smooth_pos b).comp (f := r) (x,H.z b) (hol_smooth hr.contMDiffAt).contDiffAt).mul
      ((ht.smooth_M hp' hq (ht.level_eq b)).sub contDiffAt_const)
  · filter_upwards [continuousAt_snd.eventually (H.nearby_index b)] with a ha
    exact congrArg (fun i => g i (a.1,H.z a.2)) ha

end Good

end Cover

end ArchimedeanHeightPairing.Regular
