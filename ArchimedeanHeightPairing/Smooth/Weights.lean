module

public import ArchimedeanHeightPairing.Smooth.Measure
import Mathlib.Tactic

/-!
# Smooth parameter dependence of the partition weights and the source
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

@[expose] def pos (i : H.centres) (w : ProductSpace) :=
  (H.tile i).χ ((H.tile i).C.chart.symm w) * areaValue (H.tile i).C (H.tile i).V w

@[expose] def coeff (α : Form E X) (i : H.centres) (w : ProductSpace) :=
  (H.tile i).χ ((H.tile i).C.chart.symm w) * formValue (H.tile i).C α w

@[expose] def F (α : Form E X) (t : ℂ) (b : H.B) := H.g α (H.point t b)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem local_one (g : H.centres → ProductSpace → ℝ)
    (h : ∀ b, ContDiffAt ℝ ∞ (g b.1) (t,H.z b)) :
    Local H.z (fun s b => g b.1 (s,H.z b)) t := by
  refine ⟨H.continuous_z, fun b => ⟨g b.1, h b, ?_⟩⟩
  filter_upwards [continuousAt_snd.eventually (H.nearby_index b)] with a ha
  exact congrArg (fun i => g i (a.1,H.z a.2)) ha

namespace Good

variable {H} (ht : H.Good t)
include ht

theorem smooth_pos (b : H.B) : ContDiffAt ℝ ∞ (H.pos b.1) (t,H.z b) := by
  have hw : (t,H.z b) ∈ closedBall (s,(H.tile b.1).z) (H.tile b.1).r := by
    rw [← closedBall_prod_same]
    exact ⟨ball_subset_closedBall (ht.mem _), b.2.property⟩
  exact (((H.tile b.1).smooth _).comp _ (hol_smooth (ht.hol b))).contDiffAt.mul
    ((H.tile b.1).area_smooth hw)

theorem weight : Local H.z H.W t :=
  H.local_one H.pos ht.smooth_pos

theorem form (α : Form E X) : Local H.z (H.A α) t :=
  H.local_one (H.coeff α) (fun b =>
    (((H.tile b.1).smooth _).comp _ (hol_smooth (ht.hol b))).contDiffAt.mul
      (α.pull_fixed (ht.hol b) vertical))

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {x : Z} {p q : Z → X}

theorem smooth_g (α : Form E X) (hp : ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,E) ω p x)
    (he : D.π (p x) = t) : ContDiffAt ℝ ∞ (H.g α ∘ p) x :=
  ContDiffAt.sum (f := fun i => (H.tile i).g α ∘ p)
    (fun i _ => (((H.tile i).smooth_g α (by rw [he]; exact ht.mem i)).comp x
      (hol_smooth hp)).contDiffAt)

theorem source (α : Form E X) : Local H.z (H.F α) t :=
  H.local_one (fun i => H.g α ∘ (H.tile i).C.chart.symm)
    (fun b => ht.smooth_g α (ht.hol b) (ht.level_eq b))

theorem smooth_M [T2Space X] (hp : ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,E) ω p x)
    (hq : ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,E) ω q x)
    (he : D.π (q x) = t) : ContDiffAt ℝ ∞ (fun a => H.M (p a) (q a)) x :=
  ContDiffAt.sum (f := fun i a => (H.tile i).M (p a) (q a))
    (fun i _ => ((H.tile i).smooth_M hp hq (by rw [he]; exact ht.mem i)).contDiffAt)

end Good

end Cover

end ArchimedeanHeightPairing.Regular
