module

public import ArchimedeanHeightPairing.Horizontal.Sum
import Mathlib.Tactic

/-!
# The horizontal case of Appendix A

Resolve the local equation together with the base function on each
of finitely many open sets. No global trivialization of the line
bundle is needed.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Horizontal

universe u v

variable {E : Type v} {X : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {D : Degeneration E X 1} {H : X → ℝ} {s t : ℂ}

@[expose] def Section (D : Degeneration E X 1) (H : X → ℝ) : Prop :=
  ∀ x : X, ∃ Q : Equation D H, x ∈ Q.U

@[expose] def AtFibre (D : Degeneration E X 1) (t : ℂ) (H : X → ℝ) : Prop :=
  ∀ x ∈ level D.π t, ∃ Q : Equation D H, x ∈ Q.U

theorem Section.atFibre (h : Section D H) (t : ℂ) : AtFibre D t H := fun x _ => h x

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]

theorem AtFibre.estimate (h : AtFibre D t H) (ht : ‖t‖ < 1) (α : Form E X) :
    Estimate D t (fun s => Fibre.test D α H (s+t)) := by
  have : FiniteDimensional ℂ E := D.coordinates.symm.toLinearEquiv.finiteDimensional
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  choose Q hQ using fun i : level D.π t => h i.val i.property
  choose K hk hm hu using fun i => exists_compact_subset (Q i).U.isOpen (hQ i)
  obtain ⟨P⟩ := Partition.exists_near E (D.compact ht)
    (U := K) (fun i => mem_interior_iff_mem_nhds.mp (hm i))
  refine Estimate.sum (fun i : P.centres => fun s =>
    Fibre.test D α (fun x => P.χ i x * H x) (s+t)) ?_ ?_
  · intro i
    obtain ⟨Y, ⟨R⟩⟩ := (Q i.val).modify t
    obtain ⟨y, _⟩ := R.onto ⟨_, hQ i.val⟩
    let : Nonempty Y := ⟨y⟩
    exact R.sum ht α (P.smooth i) ((hk i.val).of_isClosed_subset
      (isClosed_tsupport _) (P.support i)) ((P.support i).trans (hu i.val))
  · have hs : Tendsto (fun s => s + t) (𝓝[≠] (0 : ℂ)) (𝓝 t) := by
      simpa using! (continuous_id.add (continuous_const (y := t))).continuousWithinAt
        (s := {0}ᶜ) (x := (0 : ℂ)) |>.tendsto
    have he := D.eventually_in ht (U := interior {x | ∑ i, P.χ i x = 1}) isOpen_interior
      (fun x hx => mem_interior_iff_mem_nhds.mpr (P.sum x hx))
    filter_upwards [hs.eventually he] with s h'
    refine Eventually.of_forall fun x => ?_
    have H' : ∑ i, P.χ i x.val = 1 := interior_subset (h' x.property)
    simp only [Fibre.test, ← Finset.sum_mul, H', one_mul]

theorem AtFibre.holder (h : AtFibre D t H) (ht : ‖t‖ < 1) (α : Form E X) :
    ∃ b, Holder.Value (fun s => Fibre.integral D α H (s+t)) b :=
  (h.estimate ht α).2.zero

theorem Section.extend (h : Section D H) (α : Form E X) :
    ∃ b, Holder.Value (Fibre.integral D α H) b := by
  simpa only [add_zero] using (h.atFibre 0).holder (by simp) α

end ArchimedeanHeightPairing.Horizontal
