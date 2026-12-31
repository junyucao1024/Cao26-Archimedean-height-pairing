module

public import ArchimedeanHeightPairing.Central.Neighborhoods
public import ArchimedeanHeightPairing.Central.Uniform
import Mathlib.Tactic

/-!
# Removing a neighbourhood of the singular locus

On the complement of any fixed open neighbourhood, central
convergence gives a uniform bound along the sequence. Properness
prevents points on the moving fibres escaping the finite cover.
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

variable {S : Set X} {r ε M L q : ℝ}

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem Joint.bounded_away (hu : Joint D b U u) (hb : Tendsto b atTop (𝓝[≠] 0))
    (ho : IsOpen S) (hs : critical D ⊆ S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ y, D.π y = b n → y ∉ S → |U y| ≤ M := by
  let K := level D.π 0 \ S
  have hk : IsCompact K := (D.compact (s := 0) (by simp)).diff ho
  have hm : K ⊆ reg D := fun x hx => ⟨hx.1,mem_iUnion.mp
    (not_not.mp fun h => hx.2 (hs h))⟩
  choose V hv hmem h using fun x : K =>
    moving_open (P := fun y => |U y| < |u x.val|+1)
      ((hu _ (hm x.property)).abs.eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨I,hI⟩ := hk.elim_finite_subcover V hv
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hmem _⟩)
  let W := ⋃ i ∈ I, V i
  have hw : IsOpen W := isOpen_biUnion fun i _ => hv i
  have hh := D.eventually_in (s := 0) (by simp) (ho.union hw)
    (sdiff_subset_iff.mp hI)
  obtain ⟨M,hM⟩ := (finite_range fun i : I => |u i.val.val| + 1).bddAbove
  refine ⟨max M 0,le_max_right _ _,?_⟩
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).1.eventually hh,
    eventually_all.mpr (fun i : I => h i.val)] with n hn hn' y hy hy'
  obtain ⟨i,hi,hv'⟩ := mem_iUnion₂.mp ((hn (show y ∈ level D.π (b n) from hy)).resolve_left hy')
  exact (hn' ⟨i,hi⟩ _ hv' hy).le.trans ((hM (mem_range_self ⟨i,hi⟩)).trans (le_max_left _ _))

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

@[expose] def contribution (D : Degeneration E X 1) (U : X → ℝ) (s : ℂ) (S : Set X) :=
  ∫ y in Subtype.val ⁻¹' S, |U y.val| ∂Fibre.μ D s

@[expose] def SmallContribution (D : Degeneration E X 1) (b : ℕ → ℂ) (U : X → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Set X, IsOpen S ∧ critical D ⊆ S ∧
    ∀ᶠ n in atTop, contribution D U (b n) S ≤ ε

theorem SmallContribution.tails (hh : SmallContribution D b U)
    (hb : Tendsto b atTop (𝓝[≠] 0)) (hu : Joint D b U u)
    (hc : ∀ᶠ n in atTop, Continuous (U ∘ (Subtype.val : level D.π (b n) → X))) :
    Tails D b U := by
  intro ε he
  obtain ⟨S,ho,hs,h⟩ := hh ε he
  obtain ⟨M,hM,hb'⟩ := hu.bounded_away hb ho hs
  refine ⟨M,hM,?_⟩
  filter_upwards [h,hb',eventually_regular hb,hc] with n hn hm ht hu'
  have hS := ho.measurableSet.preimage (measurable_subtypeVal (p := fun x => x ∈ level D.π (b n)))
  apply le_trans _ hn
  rw [contribution,← integral_indicator hS]
  apply integral_mono (moving_integrable (D := D) (U := fun x => |U x - truncate M (U x)|)
    ht.1 ht.2 (hu'.sub ((truncate_continuous M).comp hu')).abs)
    ((moving_integrable ht.1 ht.2 hu').abs.indicator hS)
  intro y
  change |U y.val - truncate M (U y.val)| ≤ _
  rw [truncate_error hM]
  by_cases hy : y.val ∈ S
  · rw [indicator_of_mem (show y ∈ Subtype.val ⁻¹' S from hy)]
    exact max_le (sub_le_self _ hM) (abs_nonneg _)
  rw [indicator_of_notMem (show y ∉ Subtype.val ⁻¹' S from hy)]
  exact max_le (sub_nonpos.mpr (hm y.val y.property hy)) le_rfl

end ArchimedeanHeightPairing.Central
