module

public import ArchimedeanHeightPairing.Smooth.Maximum
import Mathlib.Tactic

/-!
# A fixed compact space for all the nearby levels

Keep one closed coordinate ball per partition element. Duplicate
representatives of the same point will be harmless because the
integral equation has the same right hand side for each of them.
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

instance Patch.compactSpace (P : Patch D s) : CompactSpace P.K :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

namespace Cover

variable (H : Cover D s)

abbrev B := Σ i : H.centres, ↥(H.tile i).K

@[expose] def z (b : H.B) : Line := b.2.val

@[expose] def point (t : ℂ) (b : H.B) := (H.tile b.1).C.point t (H.z b)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem continuous_z : Continuous H.z :=
  continuous_sigma fun _ => continuous_subtypeVal

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem nearby_index (b : H.B) : ∀ᶠ c in 𝓝 b, c.1 = b.1 := by
  have ho : IsOpen (range (@Sigma.mk H.centres (fun i => ↥(H.tile i).K) b.1)) := isOpen_range_sigmaMk
  filter_upwards [ho.eventually_mem (show b ∈ range (@Sigma.mk H.centres (fun i => ↥(H.tile i).K) b.1)
    from ⟨b.2,rfl⟩)] with _ hc
  obtain ⟨_,rfl⟩ := hc
  rfl

variable {H}

namespace Good

variable (h : H.Good t)
include h

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem coords (b : H.B) : (t,H.z b) ∈ (H.tile b.1).C.chart.target ∧
    H.point t b ∈ (H.tile b.1).V.domain :=
  (H.tile b.1).mem (ball_subset_closedBall (h.mem _)) b.2.property

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem hol (b : H.B) : ContMDiffAt 𝓘(ℂ, ProductSpace) 𝓘(ℂ, E) ω
    (H.tile b.1).C.chart.symm (t,H.z b) :=
  backward _ (h.coords b).1

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem level_eq (b : H.B) : D.π (H.point t b) = t :=
  (H.tile b.1).C.point_level (h.coords b).1

@[expose] def fibre (b : H.B) : level D.π t := ⟨H.point t b,h.level_eq b⟩

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem continuous : Continuous h.fibre := by
  refine Continuous.subtype_mk ?_ _
  apply continuous_sigma
  intro i
  apply continuous_iff_continuousAt.mpr
  intro w
  exact (h.hol ⟨i,w⟩).continuousAt.comp (f := fun w : ↥(H.tile i).K => (t,w.val))
    (continuousAt_const.prodMk continuous_subtypeVal.continuousAt)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem surj : Function.Surjective h.fibre := by
  intro x
  obtain ⟨i, _, hχ⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((h.one x.val x.property).trans_ne one_ne_zero)
  let P := H.tile i
  have hx := P.inner_mem hχ
  have hk : P.C.coord x.val ∈ P.K :=
    ball_subset_closedBall (ball_subset_ball (show P.r/4 ≤ P.r by linarith [P.pos]) hx.2)
  exact ⟨⟨i,⟨_,hk⟩⟩,Subtype.ext (P.C.recover hx.1 x.property)⟩

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem descend [T2Space X] {w : H.B → ℝ} (hw : Continuous w)
    (he : ∀ b c, h.fibre b = h.fibre c → w b = w c) :
    ∃ v : level D.π t → ℝ, Continuous v ∧ ∀ b, v (h.fibre b) = w b := by
  choose f hf using h.surj
  have hh (b) : (w ∘ f) (h.fibre b) = w b := he _ _ (hf _)
  refine ⟨w ∘ f, ?_, hh⟩
  exact (h.continuous.isClosedMap.isQuotientMap h.continuous h.surj).continuous_iff.mpr
    ((show (w ∘ f) ∘ h.fibre = w from funext hh).symm ▸ hw)

end Good

end Cover

end ArchimedeanHeightPairing.Regular
