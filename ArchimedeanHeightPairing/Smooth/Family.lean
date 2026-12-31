module

public import ArchimedeanHeightPairing.Smooth.Potential
import Mathlib.Tactic

/-!
# Recovering the potential on the total space

The normalized integral equation holds at an arbitrary free point.
Evaluate there using the smooth sampled solution and a separately
parametrized row.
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

open Sections

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {U : X → ℝ}

namespace Cover.Good

variable {H : Cover D s} (hs : H.Good s)
include hs

theorem recover {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {p : Z → X} {x : Z} (hu : Family D α U)
    (hp : ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,E) ω p x) (he : D.π (p x) = s) :
    ContDiffAt ℝ ∞ (U ∘ p) x := by
  let τ := D.π ∘ p
  have hτ : ContDiffAt ℂ ω τ x := ((D.holomorphic _).comp x hp).contDiffAt
  have hd := hs.local_row hp hτ he
  have hh : ContDiffAt ℝ ∞ (pack (H.samples U) ∘ τ) x := by
    have h : ContDiffAt ℝ ∞ (pack (H.samples U)) (τ x) := by
      rw [show τ x = s from he]; exact hs.smooth_samples hu
    exact h.comp x (hol_smooth hτ.contMDiffAt).contDiffAt
  have hl := ContinuousLinearMap.contDiff (E := C(H.B,ℝ)) (𝕜 := ℝ) (F := ℝ) (n := ∞) H.L
  refine ((hs.smooth_g α hp he).add (hl.contDiffAt.comp x
    (hd.smooth.mul hh))).congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ y in 𝓝 x, H.Good (τ y) :=
    hτ.continuousAt.eventually (by rw [show τ x = s from he]; exact H.nearby hs.ne hs.norm)
  filter_upwards [hnear,hd.packed] with y ht hr
  exact (sub_eq_iff_eq_add.mp (ht.identity hu ⟨p y,rfl⟩ _ hr))

omit hs in
theorem value (hs : H.Good t) {h : ℂ → ℝ} (hu : Family D α U) (hh : Height D α β h) :
    h t = H.L (pack (H.A β) t * pack (H.samples U) t) := by
  obtain ⟨G⟩ := D.metric hs.ne hs.norm
  let := G.atlas
  let := G.manifold
  have hα := Fibre.represents D α G
  have hβ := Fibre.represents D β G
  have he := hh t hs.ne hs.norm _ (volume_top G) _ _ hα hβ _ (hu t hs.ne hs.norm).1
  refine he.trans (Eq.symm (hs.integrate G _ ((hu.continuous hs.ne hs.norm).mul
    (hβ.smooth G).continuous) ?_))
  intro b
  rw [mul_apply,(hs.form β).packed.self_of_nhds,pack_eq (hs.continuous_samples hu),
    hs.represents hβ, mul_assoc, mul_comm _ (H.samples U t b)]
  rfl

end Cover.Good

variable [SecondCountableTopology X]

theorem Family.smooth (hu : Family D α U) {x : X} (hx : D.π x ≠ 0) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ U x := by
  obtain ⟨H⟩ := Cover.exists_cover D hx (D.disc x)
  have hs := (H.nearby hx (D.disc x)).self_of_nhds
  obtain ⟨C,hc⟩ := D.regular x hx
  have hf := hs.recover hu (backward C (C.chart.map_source hc)) (by rw [C.chart.left_inv hc])
  have hg := C.forward.contMDiffAt (C.chart.open_source.mem_nhds hc)
  refine (hf.contMDiffAt.comp x (hol_smooth hg)).congr_of_eventuallyEq ?_
  filter_upwards [C.chart.open_source.eventually_mem hc] with y hy
  rw [Function.comp_apply,Function.comp_apply,C.chart.left_inv hy]

theorem Family.height {h : ℂ → ℝ} (hu : Family D α U) (hh : Height D α β h)
    (hs : s ≠ 0) (ht : ‖s‖ < 1) : ContDiffAt ℝ ∞ h s := by
  obtain ⟨H⟩ := Cover.exists_cover D hs ht
  have hne := H.nearby hs ht
  have h₀ := hne.self_of_nhds
  have hl := ContinuousLinearMap.contDiff (E := C(H.B,ℝ)) (𝕜 := ℝ) (F := ℝ) (n := ∞) H.L
  refine (hl.contDiffAt.comp s ((h₀.form β).smooth.mul
    (h₀.smooth_samples hu))).congr_of_eventuallyEq ?_
  filter_upwards [hne] with t ht
  exact ht.value hu hh

end ArchimedeanHeightPairing.Regular
