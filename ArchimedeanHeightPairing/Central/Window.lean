module

public import ArchimedeanHeightPairing.Central.Chart
import Mathlib.Tactic

/-!
# Uniform coordinate windows and the trace on shrinking fibres

The trace is taken for −ddᶜ, as in the potential equation. Continuity
at the regular central points gives local uniform convergence of the
right hand sides by the tube lemma.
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

structure Window (C : Box E D.π 1) (V : Frame X) (c : ℂ) where
  frame : V ∈ D.frames
  r : ℝ
  pos : 0 < r
  δ : ℝ
  lower : 0 < δ
  mem : ∀ s ∈ closedBall (0 : ℂ) r, ∀ z ∈ closedBall c r,
    Valid C V s z ∧ δ ≤ area C V s z

theorem window (hv : V ∈ D.frames) (h : Valid C V 0 c) : Nonempty (Window C V c) := by
  have hb := (h.continuous hv).eventually (lt_mem_nhds (half_lt_self (h.pos hv)))
  obtain ⟨r,hr,hh⟩ := nhds_basis_closedBall.mem_iff.mp (h.near.and hb)
  refine ⟨⟨hv,r,hr,_,half_pos (h.pos hv),fun s hs z hz => ?_⟩⟩
  have hp := hh (a := (s,z)) (by rw [← closedBall_prod_same]; exact ⟨hs,hz⟩)
  exact ⟨hp.1,hp.2.le⟩

theorem tube {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y}
    {K : Set Z} (hk : IsCompact K) {P : Y × Z → Prop}
    (h : ∀ z ∈ K, ∀ᶠ w in 𝓝 (y,z), P w) :
    ∀ᶠ t in 𝓝 y, ∀ z ∈ K, P (t,z) := by
  have H : ({y} : Set Y) ×ˢ K ⊆ interior {w | P w} := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    obtain rfl : t = y := ht
    exact mem_interior_iff_mem_nhds.mpr (h z hz)
  obtain ⟨U,_,ho,_,hy,hs,he⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior H
  exact (ho.eventually_mem (hy (mem_singleton _))).mono fun _ h' _ hz =>
    interior_subset (he ⟨h',hs hz⟩)

theorem uniform_tube {F : ℂ → ℂ → ℝ} {K : Set ℂ} (hk : IsCompact K)
    (h : ∀ z ∈ K, ContinuousAt (Function.uncurry F) (0,z)) :
    TendstoUniformlyOn F (F 0) (𝓝 0) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  apply tube hk (P := fun w => dist (F 0 w.2) (F w.1 w.2) < ε)
  intro z hz
  have hf := h z hz
  have hh : ContinuousAt (fun w : ℂ × ℂ => F 0 w.2) (0,z) :=
    hf.tendsto.comp (f := fun w : ℂ × ℂ => ((0:ℂ),w.2))
      (continuousAt_const.prodMk continuousAt_snd)
  exact (hh.dist hf).eventually (gt_mem_nhds (by simp [hε]))

@[expose] def rhs (C : Box E D.π 1) (V : Frame X) (T : X → ℝ) (s z : ℂ) :=
  -((↑(4 : ℕ) : ℝ) * Real.pi) * (area C V s z * slice C T s z)

theorem Valid.rhs_continuous (hz : Valid C V 0 z) (hv : V ∈ D.frames)
    (h : ∀ x ∈ reg D, ContinuousAt T x) :
    ContinuousAt (Function.uncurry (rhs C V T)) (0,z) :=
  continuousAt_const.mul ((hz.continuous hv).mul
    ((h _ (reg_p hz.1)).tendsto.comp (p_continuous hz.1).tendsto))

namespace Window

variable (W : Window C V c)

@[expose] def K := closedBall c W.r

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem valid (hz : z ∈ W.K) : Valid C V 0 z :=
  (W.mem _ (mem_closedBall_self W.pos.le) _ hz).1

theorem uniform (h : ∀ x ∈ reg D, ContinuousAt T x) :
    TendstoUniformlyOn (rhs C V T) (rhs C V T 0) (𝓝 0) W.K :=
  uniform_tube (isCompact_closedBall ..) fun _ hz => (W.valid hz).rhs_continuous W.frame h

end Window

end ArchimedeanHeightPairing.Central
