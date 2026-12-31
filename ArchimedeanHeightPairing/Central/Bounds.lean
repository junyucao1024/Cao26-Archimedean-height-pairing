module

public import ArchimedeanHeightPairing.Central.Disc
public import ArchimedeanHeightPairing.Fibre.Integral
import Mathlib.Tactic

/-!
# The hypotheses of central compactness

On a smooth compact fibre Green's identity expresses the squared
differential norm as 4π times the integral of the potential against
its negative curvature. We prove this identity for the density used in
the local charts, so the bounds can be stated without an auxiliary atlas.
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

@[expose] def onTotal (D : Degeneration E X 1) (f : ∀ s, level D.π s → ℝ) (x : X) :=
  f (D.π x) ⟨x,rfl⟩

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem onTotal_eq (f : ∀ s, level D.π s → ℝ) (x : level D.π s) :
    onTotal D f x.val = f s x := by
  obtain ⟨x,hx⟩ := x
  obtain rfl : D.π x = s := hx
  rfl

@[expose] def action (D : Degeneration E X 1) (U T : X → ℝ) := onTotal D fun s =>
  if h : Nonempty (MetricFibre D s) then
    let G := Classical.choice h
    let := G.atlas
    let := G.manifold
    densityEnergy G.g (T ∘ Subtype.val) (U ∘ Subtype.val)
  else 0

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- The trace variable is the density of −ddᶜ U on each moving fibre. -/
structure Good (D : Degeneration E X 1) (U T : X → ℝ) (s : ℂ) (L : ℝ) : Prop where
  ne : s ≠ 0
  lt : ‖s‖ < 1
  eqn : OnFibre D U T s
  value : (∫ x : level D.π s, (U x.val) ^ 2 ∂Fibre.μ D s) ≤ L
  deriv : 4 * Real.pi * (∫ x : level D.π s, U x.val * T x.val ∂Fibre.μ D s) ≤ L

structure Hypotheses (D : Degeneration E X 1) (U T : X → ℝ) : Prop where
  trace : ∀ x ∈ reg D, ContinuousAt T x
  bounds : ∃ L : ℝ, ∀ᶠ s in 𝓝[≠] (0:ℂ), Good D U T s L

variable {L : ℝ}

namespace Good

variable (h : Good D U T s L)

include h

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [BorelSpace X] in
theorem potential (G : MetricFibre D s) :
    let := G.atlas
    let := G.manifold
    Potential G.g (T ∘ Subtype.val) (U ∘ Subtype.val) := G.trace_iff.mp h.eqn

omit [BorelSpace X] in
theorem continuous : Continuous (U ∘ (Subtype.val : level D.π s → X)) := by
  obtain ⟨G⟩ := D.metric h.ne h.lt
  let := G.atlas
  let := G.manifold
  exact (h.potential G).1.continuous

omit [BorelSpace X] in
theorem represents :
    ∃ G : MetricFibre D s, let := G.atlas
                           let := G.manifold
                           action D U T ∘ Subtype.val =
                            densityEnergy G.g (T ∘ Subtype.val) (U ∘ Subtype.val) := by
  have hh := D.metric h.ne h.lt
  refine ⟨Classical.choice hh,?_⟩
  funext x
  rw [Function.comp_apply,action,onTotal_eq,dite_eq_left hh]

theorem differential :
    Continuous (action D U T ∘ (Subtype.val : level D.π s → X)) ∧
    (∀ x : level D.π s, 0 ≤ action D U T x.val) ∧
    (∫ x : level D.π s, action D U T x.val ∂Fibre.μ D s) ≤ L := by
  obtain ⟨G,he⟩ := h.represents
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hu := h.potential G
  have hl := h.deriv
  rw [Fibre.μ_eq D G h.ne] at hl ⊢
  change Continuous (action D U T ∘ _) ∧ (∀ x, 0 ≤ (action D U T ∘ _) x) ∧
    (∫ x, (action D U T ∘ Subtype.val) x ∂G.volume) ≤ L
  rw [he]
  exact ⟨hu.energy_continuous,energy_nonneg G hu,hu.energy_integral.trans_le hl⟩

omit [BorelSpace X] in
theorem grad_formula (hz : Valid C V s z) (hv : V ∈ D.frames) :
    area C V s z * action D U T (p C s z) = grad (slice C U s) z := by
  obtain ⟨G,he⟩ := h.represents
  let := G.connected
  rw [← hz.disc_val,← hz.factor hv,← Function.comp_apply (f := action D U T) (g := Subtype.val),
    he,hz.energy hv h.eqn G]

end Good

end ArchimedeanHeightPairing.Central
