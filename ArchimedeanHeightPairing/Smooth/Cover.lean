module

public import ArchimedeanHeightPairing.Regular.Integral
public import ArchimedeanHeightPairing.Fibre.Disc
public import ArchimedeanHeightPairing.Smooth.Mean
public import ArchimedeanHeightPairing.Smooth.Integral
import Mathlib.Tactic

/-!
# A partition on a tubular neighbourhood with room for averaging

One quarter of the chart radius is reserved for the partition.
The centre can then be moved by twice the averaging radius.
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

namespace Patch

@[expose] def inner (P : Patch D s) : Set X :=
  P.C.chart.source ∩ P.C.coord ⁻¹' ball P.z (P.r / 4)

theorem exists_inner (hs : s ≠ 0) (x : level D.π s) : ∃ P : Patch D s, P.inner ∈ 𝓝 x.val := by
  obtain ⟨C, hc⟩ := D.regular x.val ((show D.π x.val = s from x.property).trans_ne hs)
  obtain ⟨V, hv, hx⟩ := D.kahler.cover x.val
  have hh := C.chart.map_source hc
  have hm : C.chart.symm (C.chart x.val) ∈ V.domain := by rwa [C.chart.left_inv hc]
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem
    (C.chart.open_target.mem_nhds hh) ((C.chart.continuousAt_symm hh) (V.isOpen.mem_nhds hm)))
  rw [← C.at_level hc x.property] at h
  refine ⟨⟨C, V, hv, C.coord x.val, r, hr, fun _ hw => h hw⟩, ?_⟩
  exact inter_mem (C.chart.open_source.mem_nhds hc)
    ((C.analytic_coord hc).continuousAt (ball_mem_nhds _ (by change 0 < r/4; positivity)))

end Patch

structure Tile (D : Degeneration E X 1) (s : ℂ) extends Patch D s where
  χ : X → ℝ
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ
  nonneg : ∀ x, 0 ≤ χ x
  support : tsupport χ ⊆ toPatch.inner

structure Cover (D : Degeneration E X 1) (s : ℂ) where
  centres : Finset (level D.π s)
  tile : centres → Tile D s
  sum : ∀ x ∈ level D.π s, ∀ᶠ y in 𝓝 x, ∑ i, (tile i).χ y = 1

namespace Cover

theorem exists_cover [T2Space X] [SecondCountableTopology X] (D : Degeneration E X 1)
    (hs : s ≠ 0) (ht : ‖s‖ < 1) : Nonempty (Cover D s) := by
  let := finite D
  choose C hC using Patch.exists_inner (D := D) hs
  obtain ⟨P⟩ := Partition.exists_near E (D.compact ht) hC
  exact ⟨P.centres, fun i => ⟨C i.val, P.χ i, P.smooth i, P.nonneg i, P.support i⟩, P.sum⟩

structure Good (H : Cover D s) (t : ℂ) : Prop where
  ne : t ≠ 0
  norm : ‖t‖ < 1
  mem : ∀ i, t ∈ ball s (H.tile i).r
  one : ∀ x ∈ level D.π t, ∑ i, (H.tile i).χ x = 1

variable (H : Cover D s)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem nearby [T2Space X] (hs : s ≠ 0) (ht : ‖s‖ < 1) :
    ∀ᶠ t in 𝓝 s, H.Good t := by
  have h₁ : ∀ᶠ t in 𝓝 s, ∀ i, t ∈ ball s (H.tile i).r :=
    eventually_all.mpr fun i => ball_mem_nhds _ (H.tile i).pos
  have h₂ := D.eventually_in (U := interior {x | ∑ i, (H.tile i).χ x = 1}) ht isOpen_interior
    (fun x hx => mem_interior_iff_mem_nhds.mpr (H.sum _ hx))
  filter_upwards [open_level hs ht, h₁, h₂] with t h h' h''
  exact ⟨h.1, h.2, h', fun _ hx => interior_subset (h'' hx)⟩

end Cover

namespace Tile

variable (P : Tile D s)

@[expose] def δ := min (P.r / 4) (1/4)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem positive : 0 < P.δ := lt_min (div_pos P.pos (by norm_num)) (by norm_num)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem bound : 2*P.δ ≤ 1/2 := by
  linarith [show P.δ ≤ 1/4 from min_le_right _ _]

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem inner_mem {x : X} (hx : P.χ x ≠ 0) : x ∈ P.toPatch.inner :=
  P.support (subset_tsupport _ hx)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem shifted {x : X} (hx : x ∈ tsupport P.χ)
    {w : ℂ} (hw : w ∈ closedBall (0:ℂ) (2*P.δ)) :
    P.C.coord x + toLine w ∈ P.K := by
  have h₁ : dist (P.C.coord x) P.z < P.r/4 := mem_ball.mp (P.support hx).2
  have h₂ : ‖w‖ ≤ 2*P.δ := by simpa using mem_closedBall.mp hw
  apply mem_closedBall.mpr
  apply (dist_triangle _ (P.C.coord x) _).trans
  rw [dist_eq_norm, add_sub_cancel_left, toLine.norm_map]
  linarith [show P.δ ≤ P.r/4 from min_le_left _ _, P.pos]

end Tile

end ArchimedeanHeightPairing.Regular
