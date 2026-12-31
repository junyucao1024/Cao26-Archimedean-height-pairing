module

public import ArchimedeanHeightPairing.Horizontal.Window
import Mathlib.Tactic

/-!
# Summation and localization over compact subsets

The two partitions live on different spaces. Both sums use the
same fact about the nearby integrals on the original fibres.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Horizontal

universe u v

variable {E : Type v} {X : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {D : Degeneration E X 1} {H : X → ℝ} {s t : ℂ}

variable [MeasurableSpace X]

@[expose] def Estimate (D : Degeneration E X 1) (t : ℂ)
    (f : ∀ s : ℂ, level D.π (s+t) → ℝ) : Prop :=
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), Integrable (f s) (Fibre.μ D (s+t))) ∧
    Holder.Expansion (fun s => ∫ x, f s x ∂Fibre.μ D (s+t)) 0

theorem Estimate.sum {ι : Type*} [Fintype ι] {f : ∀ s : ℂ, level D.π (s+t) → ℝ}
    (g : ι → ∀ s : ℂ, level D.π (s+t) → ℝ) (h : ∀ i, Estimate D t (g i))
    (he : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ᵐ x ∂Fibre.μ D (s+t), ∑ i, g i s x = f s x) :
    Estimate D t f := by
  have hi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i, Integrable (g i s) (Fibre.μ D (s+t)) :=
    eventually_all.mpr fun i => (h i).1
  constructor
  · filter_upwards [he, hi] with s hs hh
    exact (integrable_finsetSum Finset.univ (fun i _ => hh i)).congr hs
  refine (Holder.Expansion.sum Finset.univ (fun i s => ∫ x, g i s x ∂Fibre.μ D (s+t))
    (fun _ => 0) (fun i _ => (h i).2)).congr ?_ (by simp)
  filter_upwards [he, hi] with s hs hh
  rw [← integral_finsetSum _ (fun i _ => hh i)]
  exact integral_congr_ae hs

omit [MeasurableSpace X] in
theorem near_compact {Z : Type*} [TopologicalSpace Z] {p : Z → ℂ} (hp : Continuous p)
    {K : Set Z} (hk : IsCompact K) {u : Z → Prop}
    (h : ∀ x ∈ K ∩ level p t, ∀ᶠ y in 𝓝 x, u y) :
    ∀ᶠ s in 𝓝 t, ∀ y ∈ K, p y = s → u y := by
  let U := interior {y | u y}
  have hh : t ∉ p '' (K \ U) := by
    rintro ⟨x, ⟨hx, hn⟩, he⟩
    exact hn (mem_interior_iff_mem_nhds.mpr (h x ⟨hx, he⟩))
  filter_upwards [((hk.diff (show IsOpen U from isOpen_interior)).image
    hp).isClosed.isOpen_compl.eventually_mem hh] with s hs y hy he
  exact interior_subset (s := {y | u y}) (by_contra fun hn => hs ⟨y, ⟨hy, hn⟩, he⟩)

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [BorelSpace X]
    {Q : Equation D H} {Y : AnalyticManifold.{u} ℂ E}
    {α : Form E X} {w : X → ℝ}

namespace Model

variable (R : Model Q t Y) [Nonempty Y]

include R in
theorem sum [FiniteDimensional ℂ E] (ht : ‖t‖ < 1) (α : Form E X)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w) (hk : IsCompact (tsupport w))
    (hu : tsupport w ⊆ Q.U) :
    Estimate D t (fun s => Fibre.test D α (fun x => w x * H x) (s+t)) := by
  let K := R.f ⁻¹' tsupport w
  have hc : Continuous R.π := (D.continuous.comp R.analytic.continuous).sub continuous_const
  have hK := R.compact hk hu
  let L := K ∩ level R.π 0
  have hL : IsCompact L := hK.inter_right (isClosed_eq hc continuous_const)
  choose U hU h using fun i : L => R.around ht α (show R.π i.val = 0 from i.property.2)
  obtain ⟨P⟩ := Partition.exists_near E hL hU
  let W (i : P.centres) (y : Y) := P.χ i y * w (R.f y)
  have hW (i : P.centres) : R.LocalIntegral α (W i) := by
    apply h i.val
    · exact (P.smooth i).mul (hw.comp (fun y => hol_smooth (R.analytic y)))
    · exact (closure_mono (show Function.support (W i) ⊆ Function.support (P.χ i)
        from fun _ hx => left_ne_zero_of_mul hx)).trans (P.support i)
  refine Estimate.sum (fun i => R.part α (W i)) hW ?_
  have hsum := near_compact hc hK P.sum
  filter_upwards [admissible_near ht, hsum.filter_mono nhdsWithin_le_nhds] with s hs he
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := Fibre.null D G hs.2.1
  have hn := ((Q.finite (s+t)).preimage (Subtype.val_injective
    (p := fun x => x ∈ level D.π (s+t))).injOn).countable.ae_notMem (Fibre.μ D (s+t))
  filter_upwards [hn] with x hx
  have hx' : D.π x.val = s + t := x.property
  by_cases ha : x.val ∈ Q.good t
  · have hf := R.apply_inv ha
    simp only [R.part_good ha, W, hf, Fibre.test, ← Finset.sum_mul]
    by_cases hz : w x.val = 0
    · simp [hz]
    have h1 : R.inv x.val ∈ K := by
      change R.f (R.inv x.val) ∈ tsupport w
      rw [hf]
      exact subset_tsupport w hz
    rw [he _ h1 (R.fibre.mpr (by rw [hf]; exact hx')), one_mul]
  have hz : w x.val = 0 := by
    by_contra h'
    have hm := hu (subset_tsupport w h')
    exact ha ⟨hm, Resolution.val_ne hs.1 x, fun hg => hx ⟨hm, hx', hg⟩⟩
  simp [R.part_bad ha, Fibre.test, hz]

end Model
end ArchimedeanHeightPairing.Horizontal
