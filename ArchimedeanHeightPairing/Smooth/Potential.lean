module

public import ArchimedeanHeightPairing.Smooth.Resolvent
public import ArchimedeanHeightPairing.Statements.Height
import Mathlib.Tactic

/-!
# A normalized family and its smooth dependence in the sup norm

No regularity of the choices in the definition of the family
is assumed. The integral equation supplies it.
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

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {U : X → ℝ}

@[expose] def Family (D : Degeneration E X 1) (α : Form E X) (U : X → ℝ) : Prop :=
  ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 →
    TraceEq E 1 D.π D.frames t (U ∘ Subtype.val) (fun x =>
      -(2 * Real.pi) * Fibre.density D α t x) ∧
    (∫ x : level D.π t, U x.val ∂Fibre.μ D t) = 0

theorem family_exists (hα : FibreTrivial D α) : ∃ U, Family D α U := by
  have hu (t : ℂ) : ∃ u : level D.π t → ℝ, t ≠ 0 → ‖t‖ < 1 →
      TraceEq E 1 D.π D.frames t u (fun x => -(2 * Real.pi) * Fibre.density D α t x) ∧
      (∫ x, u x ∂Fibre.μ D t) = 0 := by
    by_cases h : t ≠ 0 ∧ ‖t‖ < 1
    · obtain ⟨u,hu,_⟩ := normalized_potential hα t h.1 h.2
      exact ⟨u,fun _ _ => hu⟩
    exact ⟨0,fun hn ht => (h ⟨hn,ht⟩).elim⟩
  choose u h using hu
  let U (x : X) := u (D.π x) ⟨x,rfl⟩
  refine ⟨U,fun t hn ht => ?_⟩
  have he : U ∘ Subtype.val = u t := by
    funext x
    obtain ⟨x,hx⟩ := x
    change D.π x = t at hx
    subst t
    rfl
  have H := h t hn ht
  rw [← he] at H
  exact H

omit [BorelSpace X] in
theorem Family.continuous (h : Family D α U) (hn : t ≠ 0) (ht : ‖t‖ < 1) :
    Continuous (fun x : level D.π t => U x.val) := by
  obtain ⟨G⟩ := D.metric hn ht
  let := G.atlas
  let := G.manifold
  exact (G.trace_iff.mp (h t hn ht).1).1.continuous

namespace Cover

open Sections

variable (H : Cover D s)

@[expose] def samples (U : X → ℝ) (t : ℂ) (b : H.B) := U (H.point t b)

variable {H}

omit [BorelSpace X] in
theorem Good.continuous_samples (ht : H.Good t) (hu : Family D α U) :
    Continuous (H.samples U t) :=
  (hu.continuous ht.ne ht.norm).comp ht.continuous

theorem Good.identity (ht : H.Good t) (hu : Family D α U) (x : level D.π t)
    (r : C(H.B,ℝ)) (hr : ∀ b, r b = H.row x.val t b) :
    U x.val - H.L (r * pack (H.samples U) t) = H.g α x.val := by
  obtain ⟨G⟩ := D.metric ht.ne ht.norm
  have hc := hu.continuous ht.ne ht.norm
  have hh := hu t ht.ne ht.norm
  rw [Fibre.μ_eq _ G ht.ne] at hh
  rw [ht.integral_row G x.val hr hc (pack_eq (ht.continuous_samples hu))]
  exact ht.integral_eq G (Fibre.represents _ α G) hc hh.1 hh.2 x

theorem Good.smooth_samples (hs : H.Good s) (hu : Family D α U) :
    ContDiffAt ℝ ∞ (pack (H.samples U)) s := by
  have ht := H.nearby hs.ne hs.norm
  apply parametric H.L (hs.source α) hs.matrix
    (ht.mono fun _ h => h.continuous_samples hu) _ hs.kernel
  filter_upwards [ht] with t h b
  exact h.identity hu (h.fibre b) ((pack H.k t).curry b)
    (fun c => h.matrix.packed.self_of_nhds (b,c))

end Cover

end ArchimedeanHeightPairing.Regular
