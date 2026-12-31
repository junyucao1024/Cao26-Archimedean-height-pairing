module

public import ArchimedeanHeightPairing.Regular.Coordinates
import Mathlib.Tactic

/-!
# Uniform error of the extended potential

The residual is continuous in the submersion coordinates and zero on
the reference fibre. Properness turns this local fact into a uniform
estimate on all nearby levels.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Regular

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s t : ℂ} {V : Frame X} {α β : Form E X}
    {a b u : level D.π s → ℝ} {p : X → ℝ}

theorem error_at (C : Box E D.π 1) (x : level D.π s)
    (hc : x.val ∈ C.chart.source) (hv : V ∈ D.frames) (hx : x.val ∈ V.domain)
    (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ p) (ha : IsDensity α D s a)
    (hb : TraceEq E 1 D.π D.frames s (p ∘ Subtype.val) (fun y => -(2 * Real.pi) * b y)) :
    localError C α p V (C.chart x.val) = a x - b x := by
  let := (show Nonempty (level D.π s) from ⟨x⟩)
  have he : C.lift s (C.coord x.val) = x := (C.slice s).left_inv hc
  rw [← C.at_level hc x.property, error_eq C (C.coord_mem hc x.property)
    hv (by rwa [he]) hp ha hb, he]

@[expose] def ErrorAt (D : Degeneration E X 1) (α : Form E X) (p : X → ℝ) (ε : ℝ)
    (x : X) : Prop :=
  ∀ t, ∀ y : level D.π t, y.val = x → ∀ a b : level D.π t → ℝ, IsDensity α D t a →
    TraceEq E 1 D.π D.frames t (p ∘ Subtype.val) (fun z => -(2 * Real.pi) * b z) →
      |a y - b y| < ε

theorem error_near (hs : s ≠ 0) (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ p) (ha : IsDensity α D s a)
    (he : TraceEq E 1 D.π D.frames s (p ∘ Subtype.val) (fun x => -(2 * Real.pi) * a x))
    {ε : ℝ} (hε : 0 < ε) (x : level D.π s) :
    ∀ᶠ y in 𝓝 x.val, ErrorAt D α p ε y := by
  obtain ⟨C, hc⟩ := D.regular x.val ((show D.π x.val = s from x.property).trans_ne hs)
  obtain ⟨V, hv, hx⟩ := D.kahler.cover x.val
  have hh : ContinuousAt (localError C α p V) (C.chart x.val) := by
    rw [← C.at_level hc x.property]
    exact error_continuous C (C.coord_mem hc x.property) hv
      (by rwa [C.recover hc x.property]) α hp
  have h' := (hh.abs.comp (C.chart.continuousAt hc)).eventually
    (gt_mem_nhds (show |localError C α p V (C.chart x.val)| < ε by
      rwa [error_at C x hc hv hx hp ha he, sub_self, abs_zero]))
  filter_upwards [h', C.chart.open_source.eventually_mem hc, V.isOpen.eventually_mem hx]
    with y hy hy₁ hy₂ t z hz f g hf hg
  subst y
  rw [← error_at C z hy₁ hv hy₂ hp hf hg]
  exact hy

theorem uniform_error (hs : s ≠ 0) (ht : ‖s‖ < 1)
    (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ p) (ha : IsDensity α D s a)
    (he : TraceEq E 1 D.π D.frames s (p ∘ Subtype.val) (fun x => -(2 * Real.pi) * a x))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 s, ∀ a b : level D.π t → ℝ, IsDensity α D t a →
      TraceEq E 1 D.π D.frames t (p ∘ Subtype.val) (fun z => -(2 * Real.pi) * b z) →
        ∀ y, |a y - b y| ≤ ε := by
  have h := D.eventually_in (U := interior {x | ErrorAt D α p ε x}) ht isOpen_interior
    (fun x hx => mem_interior_iff_mem_nhds.mpr (error_near hs hp ha he hε ⟨x, hx⟩))
  filter_upwards [h] with t h' f g hf hg y
  have hz : ErrorAt D α p ε y.val := interior_subset (h' y.property)
  exact (hz t y rfl f g hf hg).le

theorem density_near (D : Degeneration E X 1) (α : Form E X) (ht : ‖s‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 s, ∀ _G : MetricFibre D t, ∀ a,
      IsDensity α D t a → ∀ x, |a x| ≤ C := by
  let r := (1 + ‖s‖) / 2
  have hr : 0 < r := by unfold r; positivity
  let p := fun U : Set X => ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, α.bound.Dominates D x C
  have hh : p (D.π ⁻¹' closedBall 0 r) := by
    refine (D.proper r hr (by unfold r; linarith)).induction_on (p := p)
      ⟨1, one_pos, fun _ hx => (notMem_empty _ hx).elim⟩ ?_ ?_ ?_
    · rintro U V hu ⟨C, hc, h⟩
      exact ⟨C, hc, fun y hy => h y (hu hy)⟩
    · rintro U V ⟨A, hA, hu⟩ ⟨B, _, hv⟩
      exact ⟨max A B, hA.trans_le (le_max_left _ _), fun y hy =>
        hy.elim (fun h => (hu y h).mono (le_max_left _ _))
          (fun h => (hv y h).mono (le_max_right _ _))⟩
    · intro y _
      obtain ⟨C, hc, h⟩ := α.bound.near D y
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, C, hc, fun _ hy => hy⟩
  obtain ⟨C, hc, h⟩ := hh
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖s‖ < r by unfold r; linarith))] with t ht G a ha
  exact ha.bounded G fun x => h _ (by
    rw [mem_preimage, mem_closedBall_zero_iff, show D.π x.val = t from x.property]
    exact ht.le)

end ArchimedeanHeightPairing.Regular
