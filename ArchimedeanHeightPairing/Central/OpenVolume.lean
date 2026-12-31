module

public import ArchimedeanHeightPairing.Central.Neighborhoods
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

/-!
# Open sets and the limiting volume

Approximate an open set from below by smooth functions between
zero and one. In particular the same quadratic area bound holds on
the regular part of the central curve.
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

open ArchimedeanHeightPairing.FibreAnalysis.Sobolev

variable [T2Space X] [SecondCountableTopology X]
    {P : Ambient D} {r ε : ℝ}

variable [MeasurableSpace X] [BorelSpace X] {ν : Measure X} {L : ℝ}

omit [SecondCountableTopology X] in
theorem moving_finite (hs : s ≠ 0) (ht : ‖s‖ < 1) : IsFiniteMeasure (Fibre.μ D s) := by
  obtain ⟨G⟩ := D.metric hs ht
  let := G.atlas
  let := G.manifold
  let := G.compact
  rw [Fibre.μ_eq D G hs]
  unfold MetricFibre.volume
  infer_instance

theorem Volume.open_bound (H : Volume D ν) {S : Set X} (ho : IsOpen S)
    (hl : ∀ s, s ≠ 0 → ‖s‖ < 1 → (Fibre.μ D s).real (Subtype.val ⁻¹' S) ≤ L) :
    ν.real S ≤ L := by
  let := H.finite
  let : FiniteDimensional ℂ E := D.coordinates.symm.finiteDimensional
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨f,hf,hb,_,he⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed
    𝓘(ℝ,E) (n := ⊤) isClosed_empty ho.isClosed_compl (by simp)
  have hm (x : X) : f x ∈ Icc 0 1 := hb (mem_range_self x)
  let g (n : ℕ) (x : X) := 1 - f x ^ n
  have hg (n : ℕ) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (g n) :=
    contMDiff_const.sub (hf.pow n)
  have h₀ (n : ℕ) (x : X) : g n x ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ (hm x).1 (hm x).2),sub_le_self _ (pow_nonneg (hm x).1 n)⟩
  have ht : Tendsto (fun n => ∫ x, g n x ∂ν) atTop (𝓝 (ν.real S)) := by
    rw [← integral_indicator_one ho.measurableSet]
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (hg n).continuous.aestronglyMeasurable) (integrable_const 1)
    · exact fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (h₀ n x).1]
        exact (h₀ n x).2
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have hn : f x ≠ 1 := fun h => (he x).mpr h hx
      simpa only [sub_zero,Pi.one_apply,g] using tendsto_const_nhds (x := (1:ℝ)) |>.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (hm x).1 (lt_of_le_of_ne (hm x).2 hn))
    simp [g,(he x).mp hx,hx]
  apply le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  apply le_of_tendsto (H.smooth _ (hg n))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ zero_lt_one)]
    with s hs he'
  have he'' := mem_ball_zero_iff.mp he'
  let := moving_finite (D := D) hs he''
  have hm' := ho.measurableSet.preimage
    (measurable_subtypeVal (p := fun x => x ∈ level D.π s))
  apply le_trans _ (hl _ hs he'')
  rw [← integral_indicator_one hm']
  apply integral_mono (moving_integrable (D := D) (U := g n) hs he''
    ((hg n).continuous.comp continuous_subtypeVal)) ((integrable_const _).indicator hm')
  intro y
  by_cases hy : y.val ∈ S
  · rw [indicator_of_mem (show y ∈ Subtype.val ⁻¹' S from hy)]
    exact (h₀ n _).2
  rw [indicator_of_notMem (show y ∉ Subtype.val ⁻¹' S from hy)]
  simp [g,(he y.val).mp hy]

theorem Volume.tube (H : Volume D ν) (hd : Reduced D) :
    ∃ B : ℝ, 0 < B ∧ ∀ r, 0 < r → r ≤ 1 →
      ν.real (neighborhood D r) ≤ B * r ^ 2 ∧
      ∀ s, s ≠ 0 → ‖s‖ < 1 →
        (Fibre.μ D s).real (Subtype.val ⁻¹' neighborhood D r) ≤ B * r ^ 2 := by
  obtain ⟨B,hB,h⟩ := tube_volume hd
  exact ⟨B,hB,fun r hr hr' => ⟨H.open_bound (neighborhood_open _ _)
    (fun _ hs ht => h _ hs ht r hr hr'),fun _ hs ht => h _ hs ht r hr hr'⟩⟩

end ArchimedeanHeightPairing.Central
