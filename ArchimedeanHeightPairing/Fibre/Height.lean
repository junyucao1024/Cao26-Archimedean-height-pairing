module

public import ArchimedeanHeightPairing.Fibre.Curvature
import Mathlib.Tactic

/-!
# The Archimedean height pairing of two smooth forms

The statement is independent of the auxiliary metric realization, of
the representation of each form in a chart, and of the additive constant
in the potential. Only the values on the punctured open disc are specified.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [T2Space X] [MeasurableSpace X] [BorelSpace X]

open ArchimedeanHeightPairing.FibreAnalysis.Spectral

@[expose] def FibreTrivial (D : Degeneration E X 1) (α : Form E X) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ μ, TopPower E 1 D.π D.frames s μ →
    ∀ a, IsDensity α D s a → (∫ x, a x ∂μ) = 0

/-- Any potential of the first form can be used. -/
@[expose] def Height (D : Degeneration E X 1) (α β : Form E X) (h : ℂ → ℝ) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ μ, TopPower E 1 D.π D.frames s μ →
    ∀ a b, IsDensity α D s a → IsDensity β D s b →
      ∀ u, TraceEq E 1 D.π D.frames s u (fun x => -((↑(2 : ℕ) : ℝ) * Real.pi) * a x) →
        h s = ∫ x, u x * b x ∂μ

variable {D : Degeneration E X 1} {s : ℂ} {α β : Form E X} {h k : ℂ → ℝ}
    {a b u : level D.π s → ℝ}

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem volume_top (G : MetricFibre D s) : TopPower E 1 D.π D.frames s G.volume := by
  simpa using G.topPower

theorem FibreTrivial.preferred (hα : FibreTrivial D α) (hs : s ≠ 0) (ht : ‖s‖ < 1)
    (G : MetricFibre D s) (ha : IsDensity α D s a) :
    let := G.atlas
    let := G.manifold
    let := G.compact
    ∃! u, Preferred G.g a u := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  exact preferred_existsUnique (ha.smooth G) (hα s hs ht _ (volume_top G) a ha)

theorem Height.value (hh : Height D α β h) (hs : s ≠ 0) (ht : ‖s‖ < 1)
    (G : MetricFibre D s) (ha : IsDensity α D s a) (hb : IsDensity β D s b)
    (hu : let := G.atlas
          let := G.manifold
          Potential G.g a u) :
    let := G.atlas
    let := G.manifold
    let := G.compact
    h s = pair G.g u b := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  exact hh s hs ht _ (volume_top G) a b ha hb u (G.trace_iff.mpr hu)

theorem height_iff (hα : FibreTrivial D α) (hβ : FibreTrivial D β) :
    Height D α β h ↔ ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ G : MetricFibre D s,
      let := G.atlas
      let := G.manifold
      let := G.compact
      ∀ a b, IsDensity α D s a → IsDensity β D s b →
        ∀ v, Preferred G.g b v → h s = pair G.g v a := by
  constructor
  · intro hh s hs ht G
    let := G.atlas
    let := G.manifold
    let := G.compact
    let := G.connected
    dsimp only
    intro a b ha hb v hv
    obtain ⟨u, hu, _⟩ := hα.preferred hs ht G ha
    exact (hh.value hs ht G ha hb hu.1).trans (hu.1.symmetry hv.1)
  · intro hf s hs ht μ hμ a b ha hb u hu
    obtain ⟨G⟩ := D.metric hs ht
    let := G.atlas
    let := G.manifold
    let := G.compact
    obtain ⟨v, hv, _⟩ := hβ.preferred hs ht G hb
    rw [G.topPower_unique hs hμ (volume_top G)]
    have hp : Potential G.g a u := G.trace_iff.mp hu
    exact (hf s hs ht G a b ha hb v hv).trans (hv.1.symmetry hp)

theorem height_exists (hβ : FibreTrivial D β) :
    ∃ h, Height D α β h := by
  have h : ∀ s : ℂ, ∃ c : ℝ, s ≠ 0 → ‖s‖ < 1 → ∀ μ, TopPower E 1 D.π D.frames s μ →
      ∀ a b, IsDensity α D s a → IsDensity β D s b →
        ∀ u, TraceEq E 1 D.π D.frames s u (fun x => -(2 * Real.pi) * a x) →
          c = ∫ x, u x * b x ∂μ := by
    intro s
    by_cases hh : s ≠ 0 ∧ ‖s‖ < 1
    · obtain ⟨G⟩ := D.metric hh.1 hh.2
      let := G.atlas
      let := G.manifold
      let := G.compact
      obtain ⟨a, ha⟩ := density_exists G α
      obtain ⟨b, hb⟩ := density_exists G β
      obtain ⟨v, hv, _⟩ := hβ.preferred hh.1 hh.2 G hb
      refine ⟨pair G.g v a, fun hs _ μ hμ a' b' ha' hb' u hu => ?_⟩
      obtain rfl := ha'.unique G ha
      obtain rfl := hb'.unique G hb
      rw [G.topPower_unique hs hμ (volume_top G)]
      exact hv.1.symmetry (show Potential G.g a' u from G.trace_iff.mp hu)
    · exact ⟨0, fun hs ht => (hh ⟨hs, ht⟩).elim⟩
  choose f hf using h
  exact ⟨f, hf⟩

theorem Height.unique (hh : Height D α β h) (hk : Height D α β k)
    (hα : FibreTrivial D α) (hs : s ≠ 0) (ht : ‖s‖ < 1) : h s = k s := by
  obtain ⟨G⟩ := D.metric hs ht
  obtain ⟨a, ha⟩ := density_exists G α
  obtain ⟨b, hb⟩ := density_exists G β
  obtain ⟨u, hu, _⟩ := hα.preferred hs ht G ha
  exact (hh.value hs ht G ha hb hu.1).trans (hk.value hs ht G ha hb hu.1).symm

theorem Height.symmetric (hh : Height D α β h) (hα : FibreTrivial D α)
    (hβ : FibreTrivial D β) : Height D β α h := by
  refine (height_iff hβ hα).mpr ?_
  intro s hs ht G
  dsimp only
  exact fun _ _ hb ha _ hu => hh.value hs ht G ha hb hu.1

end ArchimedeanHeightPairing
