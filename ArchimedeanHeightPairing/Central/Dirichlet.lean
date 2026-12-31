module

public import ArchimedeanHeightPairing.Central.Sequential
public import ArchimedeanHeightPairing.Central.Energy
public import ArchimedeanHeightPairing.Central.Mean
import Mathlib.Tactic

/-!
# The hypotheses in terms of the chartwise Dirichlet integrals

The integrated quantity in Good.deriv is the energy of the gradient.
Here the equivalence is given in both directions using only the
equation and the elementary Dirichlet identity on smooth fibres.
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

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X}
    {L q : ℝ} {e : X → ℝ}

@[expose] def SquaredDifferential (D : Degeneration E X 1) (U : X → ℝ) (s : ℂ)
    (e : X → ℝ) : Prop :=
  ∀ (C : Box E D.π 1) (V : Frame X), V ∈ D.frames → ∀ z, Valid C V s z →
    area C V s z * e (p C s z) = grad (slice C U s) z

omit [BorelSpace X] in
theorem Good.squared (h : Good D U T s L) : SquaredDifferential D U s (action D U T) :=
  fun _ _ hv _ hz => h.grad_formula hz hv

omit [BorelSpace X] [MeasurableSpace X] [T2Space X] in
theorem SquaredDifferential.eq (he : SquaredDifferential D U s e)
    {e' : X → ℝ} (he' : SquaredDifferential D U s e') (hs : s ≠ 0)
    (y : level D.π s) : e y.val = e' y.val := by
  have hy : D.π y.val = s := y.property
  obtain ⟨C,hc⟩ := D.regular y.val (hy.trans_ne hs)
  obtain ⟨V,hv,hm⟩ := D.kahler.cover y.val
  have h := Valid.coord hc hy hm
  have h' := mul_left_cancel₀ (h.pos hv).ne' ((he C V hv _ h).trans (he' C V hv _ h).symm)
  rwa [recover hc hy] at h'

theorem energy_identity (hs : s ≠ 0) (ht : ‖s‖ < 1)
    (hu : OnFibre D U T s) (he : SquaredDifferential D U s e) :
    mean D e s = 4 * Real.pi * (∫ y : level D.π s, U y.val * T y.val ∂Fibre.μ D s) := by
  have h : Good D U T s (max (mean D (fun x => U x^2) s)
      (4 * Real.pi * mean D (U * T) s)) :=
    ⟨hs,ht,hu,le_max_left _ _,le_max_right _ _⟩
  obtain ⟨G,hg⟩ := h.represents
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hy : e ∘ (Subtype.val : level D.π s → X) = action D U T ∘ Subtype.val :=
    funext (he.eq h.squared hs)
  change (∫ y, (e ∘ Subtype.val) y ∂Fibre.μ D s) = _
  rw [hy,hg,Fibre.μ_eq D G hs]
  exact (h.potential G).energy_integral

theorem good_iff (hs : s ≠ 0) (ht : ‖s‖ < 1) :
    Good D U T s L ↔ OnFibre D U T s ∧ mean D (fun y => U y ^ 2) s ≤ L ∧
      ∃ e, SquaredDifferential D U s e ∧ mean D e s ≤ L := by
  refine ⟨fun h => ⟨h.eqn,h.value,_,h.squared,h.differential.2.2⟩,?_⟩
  rintro ⟨h,h',e,he,hh⟩
  exact ⟨hs,ht,h,h',(energy_identity hs ht h he).symm.trans_le hh⟩

theorem hypotheses_iff [FirstCountableTopology X] :
    Hypotheses D U T ↔
      (∀ b : ℕ → ℂ, Tendsto b atTop (𝓝[≠] 0) → Joint D b T T) ∧
      ∃ L : ℝ, ∀ᶠ s in 𝓝[≠] (0:ℂ), OnFibre D U T s ∧ mean D (fun y => U y ^ 2) s ≤ L ∧
        ∃ e, SquaredDifferential D U s e ∧ mean D e s ≤ L := by
  constructor
  · rintro ⟨h,L,hL⟩
    exact ⟨trace_iff.mp h,L,hL.mono fun _ hs => (good_iff hs.ne hs.lt).mp hs⟩
  rintro ⟨h,L,hL⟩
  refine Hypotheses.of_limits h ⟨L,?_⟩
  filter_upwards [hL,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ zero_lt_one)]
    with s hh hs ht
  exact (good_iff hs (mem_ball_zero_iff.mp ht)).mpr hh

end ArchimedeanHeightPairing.Central
