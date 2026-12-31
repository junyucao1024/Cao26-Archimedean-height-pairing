module

public import ArchimedeanHeightPairing.Central.Parametrize
import Mathlib.Tactic

/-!
# Pullback of the limiting functions and of their difference

The difference solves the homogeneous equation on a small disc before
composition. Thus the pullback is harmonic even if the parametrization
has zero derivative.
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
    {C : Box E D.π 1} {x : X} {U U' T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

open InnerProductSpace

variable {v e : X → ℝ} {b' : ℕ → ℂ} {q : ℂ → X}

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem LocalLimit.diff (h : LocalLimit D b U T u) (hv : V ∈ D.frames)
    (hz : Valid C V 0 z) : ContDiffAt ℝ 1 (slice C u 0) z := by
  obtain ⟨_,hr,_,hd,_⟩ := h C V hv _ hz
  exact hd _ (mem_closedBall_self hr.le)

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem LocalLimit.harmonic (h : LocalLimit D b U T u) (h' : LocalLimit D b' U' T v)
    (hv : V ∈ D.frames) (hz : Valid C V 0 z) : HarmonicAt (slice C (u-v) 0) z := by
  obtain ⟨_,hr,_,hf,_,hs⟩ := h C V hv _ hz
  obtain ⟨_,hr',_,hg,_,hs'⟩ := h' C V hv _ hz
  exact harmonic_difference hr hr' hf hg (hs 2 (by norm_num)) (hs' 2 (by norm_num))

namespace Along

variable (h : Along D q z)
include h

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem differentiable (hl : LocalLimit D b U T u) : DifferentiableAt ℝ (u ∘ q) z := by
  obtain ⟨he,C,hc⟩ := h.regular
  obtain ⟨V,hv,hm⟩ := D.kahler.cover (q z)
  obtain ⟨ha,ht⟩ := h.factor hc
  have hf := (hl.diff hv (Valid.coord hc he hm)).differentiableAt one_ne_zero
  exact (hf.comp (f := coord C ∘ q) z
    (ha.differentiableAt.restrictScalars ℝ)).congr_of_eventuallyEq (ht.fun_comp u)

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem harmonic (hl : LocalLimit D b U T u) (hl' : LocalLimit D b' U' T v) :
    HarmonicAt ((u-v) ∘ q) z := by
  obtain ⟨he,C,hc⟩ := h.regular
  obtain ⟨V,hv,hm⟩ := D.kahler.cover (q z)
  obtain ⟨ha,ht⟩ := h.factor hc
  have hf := hl.harmonic hl' hv (Valid.coord hc he hm)
  exact (harmonicAt_congr_nhds (ht.fun_comp (u-v))).mpr (harmonic_comp hf ha)

theorem energy_eq (hl : LocalLimit D b U T u) (hd : Differential D u e) :
    grad (u ∘ q) z = e (q z) * MetricForm.form D.kahler.toLocalPotentials q z := by
  obtain ⟨he,C,hc⟩ := h.regular
  obtain ⟨V,hv,hm⟩ := D.kahler.cover (q z)
  obtain ⟨ha,ht⟩ := h.factor hc
  have hh := Valid.coord hc he hm
  have hf := (hl.diff hv hh).differentiableAt one_ne_zero
  rw [grad_congr (ht.fun_comp u)]
  change grad (slice C u 0 ∘ (coord C ∘ q)) z = _
  rw [grad_comp hf ha.differentiableAt,Function.comp_apply,← hd _ _ hv _ hh,recover hc he,
    h.area_eq hc hv hm]
  ring

end Along

end ArchimedeanHeightPairing.Central
