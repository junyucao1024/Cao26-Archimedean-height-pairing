module

public import ArchimedeanHeightPairing.Current.Null
import Mathlib.Tactic

/-!
# Compactly supported local tests of a (1,1)-current

Use a scalar test times an arbitrary constant complex direction in
a holomorphic coordinate patch. Testing the Hermitian quadratic form
in all directions reads all coefficients by polarization.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {π : X → B} {b : B} {s : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Current

variable {F : Fibration E X B} {P : Over E F.π} {γ : Form ℂ B}
    {u : B → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f}

structure Test (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] where
  p : Plane → X
  χ : Plane → ℝ
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  hol : ∀ z ∈ tsupport χ, ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω p z
  neighbourhood : ∀ z ∈ tsupport χ, Filter.map p (𝓝 z) = 𝓝 (p z)
  v : Plane

namespace Test

variable (Q : Test E X)

@[expose] def K := tsupport Q.χ

theorem hol_near {z} (hz : z ∈ Q.K) :
    ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω Q.p w :=
  holomorphic_near (Q.hol z hz)

variable [CompactSpace X] [T2Space B]

theorem local_ae (F : Fibration E X B) (z) (hz : z ∈ Q.K) :
    ∃ U : Set Plane, IsOpen U ∧ z ∈ U ∧ ∀ᵐ w ∂(volume : Measure Plane),
      w ∈ U → F.π (Q.p w) ∉ F.bad := by
  let b := F.π (Q.p z)
  obtain ⟨c⟩ := F.chart b
  let g := c.z ∘ F.π ∘ Q.p
  have hh : ∀ᶠ w in 𝓝 z, F.π (Q.p w) ∈ c.U ∧ AnalyticAt ℂ g w := by
    filter_upwards [((F.hol _).comp z (Q.hol z hz)).continuousAt
      (c.U.isOpen.mem_nhds c.here), Q.hol_near hz] with w hw hp
    exact ⟨hw, ((c.forward _ hw).comp w ((F.hol _).comp w hp)).contDiffAt.analyticAt⟩
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hh
  have hn : ∃ w ∈ ball z r, g w ≠ 0 := by
    by_contra! h'
    apply F.not_constant (Q.p z) b
    rw [Filter.eventually_iff, ← Q.neighbourhood z hz, Filter.mem_map]
    filter_upwards [ball_mem_nhds z hr] with w hw
    exact (c.eq_zero (h hw).1).mp (h' w hw)
  have ha : ∀ᵐ w ∂volume.restrict (ball z r), g w ≠ 0 := by
    rw [← ball_prod_same] at h hn ⊢
    exact plane_ae isOpen_ball isOpen_ball isPreconnected_ball isPreconnected_ball
      (fun _ hw => (h hw).2) hn
  refine ⟨_, isOpen_ball, mem_ball_self hr, ?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mp ha] with w hw hm
  exact c.good _ (h hm).1 (mt (c.eq_zero (h hm).1).mpr (hw hm))

theorem regular_ae (F : Fibration E X B) :
    ∀ᵐ w ∂(volume : Measure Plane), w ∈ Q.K → F.π (Q.p w) ∉ F.bad := by
  choose U ho hu ha using fun z : Q.K => Q.local_ae F z z.property
  obtain ⟨S,hS⟩ := (show IsCompact Q.K from Q.compact).elim_finite_subcover U ho
    (fun w hw => mem_iUnion.mpr ⟨⟨w,hw⟩,hu ⟨w,hw⟩⟩)
  have he : ∀ᵐ w ∂(volume : Measure Plane), ∀ i : S,
      w ∈ U i.val → F.π (Q.p w) ∉ F.bad := ae_all_iff.mpr fun i => ha _
  filter_upwards [he] with w hw hm
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hS hm)
  exact hw ⟨i,hi⟩ h

end Test
end Current
end ArchimedeanHeightPairing
