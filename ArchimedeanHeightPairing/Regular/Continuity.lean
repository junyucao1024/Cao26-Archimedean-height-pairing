module

public import ArchimedeanHeightPairing.Regular.Mass
import Mathlib.Tactic

/-!
# Continuity of the height on the punctured disc

Use the extension of a single potential for the second form as a
test. Green's identity transfers the remaining error to the first
potential, whose mass is bounded on a neighbourhood.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s t : ℂ} {V : Frame X} {α β : Form E X}
    {a b u : level D.π s → ℝ} {p : X → ℝ}

open ArchimedeanHeightPairing.Regular

variable [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {h : ℂ → ℝ}

namespace Height

open ArchimedeanHeightPairing.FibreAnalysis.Heat

variable (hh : Height D α β h) (hα : FibreTrivial D α) (hβ : FibreTrivial D β)
include hh

omit [SecondCountableTopology X] in
theorem test_error (hs : s ≠ 0) (ht : ‖s‖ < 1) (G : MetricFibre D s)
    (ha : IsDensity α D s a) (hb : IsDensity β D s b)
    (hu : let := G.atlas
          let := G.manifold
          let := G.compact
          Preferred G.g a u) (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ p)
    {δ : ℝ} (he : ∀ d : level D.π s → ℝ, TraceEq E 1 D.π D.frames s (p ∘ Subtype.val)
      (fun z => -(2 * Real.pi) * d z) → ∀ y, |b y - d y| ≤ δ) :
    let := G.atlas
    let := G.manifold
    let := G.compact
    |h s - ∫ x, p x.val * a x ∂G.volume| ≤ mass G.g u * δ := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let d := curvature G.g (fun x : level D.π s => p x.val)
  have hd : Potential G.g d (fun x => p x.val) := potential_curvature G.g (smooth_restriction G hp)
  have hle := pair_bound G.g hu.1.1.continuous
    ((hb.smooth G).continuous.sub hd.datum.continuous) (he d (G.trace_iff.mpr hd))
  rw [pair_neg_second _ hu.1.1.continuous (hb.smooth G).continuous hd.datum.continuous,
    hu.1.symmetry hd, ← hh.value hs ht G ha hb hu.1] at hle
  exact hle

include hα hβ

theorem regular (hs : s ≠ 0) (ht : ‖s‖ < 1) : ContinuousAt h s := by
  obtain ⟨G⟩ := D.metric hs ht
  obtain ⟨a, ha⟩ := density_exists G α
  obtain ⟨b, hb⟩ := density_exists G β
  obtain ⟨v, hv, _⟩ := hβ.preferred hs ht G hb
  obtain ⟨p, hp, he⟩ := Regular.extend hs ht (G.trace_iff.mpr hv.1)
  have hv' : TraceEq E 1 D.π D.frames s (p ∘ Subtype.val) (fun x => -(2 * Real.pi) * b x) := by
    rw [show p ∘ Subtype.val = v from funext he]
    exact G.trace_iff.mpr hv.1
  obtain ⟨I, hi, hI⟩ := Regular.continuous_integral hs ht D α hp.continuous
  have heq : I s = h s := by
    rw [hI.self_of_nhds G a ha, (hh.symmetric hα hβ).value hs ht G hb ha hv.1]
    exact integral_congr_ae <| Eventually.of_forall fun x => congrArg (· * a x) (he x)
  obtain ⟨M, hM, hm⟩ := Regular.mass_near D α hs ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 2 / M
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hI, hm, open_level hs ht, uniform_error hs ht hp hb hv' hd,
    hi.eventually (ball_mem_nhds (I s) (half_pos hε))] with t h₁ h₂ h₃ h₄ h₅
  obtain ⟨W⟩ := D.metric h₃.1 h₃.2
  obtain ⟨a', ha'⟩ := density_exists W α
  obtain ⟨b', hb'⟩ := density_exists W β
  obtain ⟨u, hu, _⟩ := hα.preferred h₃.1 h₃.2 W ha'
  have herr := hh.test_error h₃.1 h₃.2 W ha' hb' hu hp (fun d => h₄ b' d hb')
  have ht' : dist (h t) (I t) ≤ ε / 2 := by
    rw [Real.dist_eq, h₁ W _ ha']
    exact herr.trans ((mul_le_mul_of_nonneg_right (h₂ W _ ha' _ hu) hd.le).trans_eq
      (mul_div_cancel₀ _ hM.ne'))
  have h₆ : dist (I t) (h s) < ε / 2 := heq ▸ mem_ball.mp h₅
  exact (dist_triangle _ (I t) _).trans_lt ((add_lt_add_of_le_of_lt ht' h₆).trans_eq
    (add_halves _))

end Height
end ArchimedeanHeightPairing
