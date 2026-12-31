module

public import ArchimedeanHeightPairing.Pairing.Asymptotic
import Mathlib.Tactic

/-!
# Extending a single regular potential

A partition of unity glues the constant-in-the-base extensions in
submersion charts. We only need an extension of the solution on a
single fibre, without differentiating a family of inverses.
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

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem finite (D : Degeneration E X 1) : FiniteDimensional ℂ E :=
  FiniteDimensional.of_injective D.coordinates.toLinearEquiv.toLinearMap D.coordinates.injective

theorem open_level (hs : s ≠ 0) (ht : ‖s‖ < 1) :
    ∀ᶠ t in 𝓝 s, t ≠ 0 ∧ ‖t‖ < 1 :=
  (isOpen_ne.eventually_mem hs).and (continuous_norm.continuousAt.eventually (gt_mem_nhds ht))

theorem local_extension (hs : s ≠ 0)
    (hu : TraceEq E 1 D.π D.frames s u (fun x => -(2 * Real.pi) * a x))
    (x : level D.π s) :
    ∃ U ∈ 𝓝 x.val, ∃ p : X → ℝ,
      (∀ y ∈ U, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ p y) ∧
        ∀ y : level D.π s, y.val ∈ U → p y.val = u y := by
  let := (show Nonempty (level D.π s) from ⟨x⟩)
  obtain ⟨C, hc⟩ := D.regular x.val ((show D.π x.val = s from x.property).trans_ne hs)
  let U := C.chart.source ∩ C.coord ⁻¹' C.domain s
  have h : U ∈ 𝓝 x.val := inter_mem (C.chart.open_source.mem_nhds hc)
    ((C.analytic_coord hc).continuousAt ((C.isOpen_domain s).mem_nhds (C.coord_mem hc x.property)))
  refine ⟨U, h, u ∘ C.lift s ∘ C.coord, ?_, ?_⟩
  · intro y hy
    exact (hu _ _ (C.param hy.2)).1.contMDiffAt.comp y (hol_smooth (C.analytic_coord hy.1))
  · intro y hy
    exact congrArg u ((C.slice s).left_inv (show y ∈ (C.slice s).source from hy.1))

variable [T2Space X] [SecondCountableTopology X]

theorem extend (hs : s ≠ 0) (ht : ‖s‖ < 1)
    (hu : TraceEq E 1 D.π D.frames s u (fun x => -(2 * Real.pi) * a x)) :
    ∃ p : X → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ p ∧ ∀ y : level D.π s, p y.val = u y := by
  let := finite D
  choose U hU h using local_extension hs hu
  choose q hq he using h
  obtain ⟨P⟩ := Partition.exists_near E (D.compact ht) hU
  refine ⟨fun x => ∑ i, P.χ i x * q i.val x, ?_, ?_⟩
  · refine ContMDiff.sum fun i _ => ?_
    intro y
    by_cases h : y ∈ tsupport (P.χ i)
    · exact (P.smooth i y).mul (hq i.val y (P.support _ h))
    refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    exact (P.off i h).mono fun _ hw => by simp only [hw, zero_mul]
  · intro y
    calc
      _ = ∑ i, P.χ i y.val * u y := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : P.χ i y.val = 0
        · rw [h, zero_mul, zero_mul]
        rw [he _ y (P.support i (subset_tsupport _ h))]
      _ = u y := by rw [← Finset.sum_mul, (P.sum _ y.property).self_of_nhds, one_mul]

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [SecondCountableTopology X] in
theorem smooth_restriction (G : MetricFibre D s) (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ p) :
    let := G.atlas
    let := G.manifold
    Smooth 1 (fun x : level D.π s => p x.val) := by
  apply smooth_on_fibre G
  intro q z hq
  exact ((hp _).comp z (hol_smooth hq.1)).contDiffAt

end ArchimedeanHeightPairing.Regular
