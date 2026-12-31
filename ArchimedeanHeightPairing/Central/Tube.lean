module

public import ArchimedeanHeightPairing.Central.Weak
public import ArchimedeanHeightPairing.FibreAnalysis.Sobolev.Estimate
import Mathlib.Tactic

/-!
# Quadratic area growth at the singular points

For reduced curves the singular locus is finite. Use the ambient
volume growth theorem from ArchimedeanHeightPairing.FibreAnalysis on each coordinate ball.
Its centre need not lie on the moving fibre. A ball that meets that
fibre is contained in one of twice the radius centred on the fibre.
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

omit [T2Space X] [SecondCountableTopology X] in
theorem critical_base (hx : x ∈ critical D) : D.π x = 0 := by
  by_contra hn
  exact hx (mem_iUnion.mpr (D.regular _ hn))

theorem critical_finite (hr : Reduced D) : (critical D).Finite := by
  obtain ⟨Z,⟨R⟩⟩ := Resolution.exists_zero D
  obtain ⟨A⟩ := R.branches
  have H (i : A.Index) : (A.support i ∩ critical D).Finite := by
    by_cases hi : A.Strict i
    · apply ((missing_finite hr hi).image (A.curve i)).subset
      rintro _ ⟨⟨z,rfl⟩,hz⟩
      exact ⟨z,fun h => hz (mem_iUnion.mpr h.2),rfl⟩
    exact (not_nontrivial_iff.mp hi).finite.inter_of_left _
  apply (Set.finite_iUnion H).subset
  intro x hx
  have h : x ∈ level D.π 0 := critical_base hx
  rw [← A.cover_support,sUnion_range] at h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨i,hi,hx⟩

omit [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℂ, E) ω X] in
theorem zone_in_window [FiniteDimensional ℝ E] (hr : r ≤ 1)
    {y : level D.π s} (hy : y ∈ P.zone s r) :
    P.zone s r ⊆ Sobolev.window (P.zone s 3) (P.coordinate s) y (2 * P.R * r) := by
  intro w hw
  have h := P.zone_mono (s := s) (hr.trans (by norm_num : (1:ℝ) ≤ 6))
  refine ⟨P.zone_mono (hr.trans (by norm_num)) hw,?_⟩
  change dist (P.coordinate s w) (P.coordinate s y) < _
  rw [P.coordinate_eq (h hw),P.coordinate_eq (h hy)]
  have hw' : dist (P.chart w.val) P.origin < r * P.R := hw.2
  have hy' : dist (P.chart y.val) P.origin < r * P.R := hy.2
  linarith only [hw',hy',dist_triangle_right (P.chart w.val) (P.chart y.val) P.origin]

variable [MeasurableSpace X] [BorelSpace X]

theorem region_volume (P : Ambient D) :
    ∃ B : ℝ, 0 < B ∧ ∀ s, s ≠ 0 → ‖s‖ < 1 → ∀ r, 0 < r → r ≤ 1 →
      (Fibre.μ D s).real (P.zone s r) ≤ B * r ^ 2 := by
  let : FiniteDimensional ℂ E := D.coordinates.symm.finiteDimensional
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨T,ht,hv⟩ := FibreVolume.constant (D.kahler.relative 1 D.π)
  obtain ⟨B,hB,hG⟩ := P.volume_growth one_pos ht
  have hp := P.pos
  refine ⟨B * (2 * P.R)^2,by positivity,fun s hs he r hr hr' => ?_⟩
  rcases (P.zone s r).eq_empty_or_nonempty with h|⟨y,hy⟩
  · rw [h,measureReal_empty]
    positivity
  obtain ⟨G⟩ := D.metric hs he
  let := G.atlas
  let := G.manifold
  let := G.compact
  let : IsFiniteMeasure G.volume := by unfold MetricFibre.volume; infer_instance
  have hm : G.volume.real univ ≤ T := by
    rw [Measure.real,hv _ hs he G,ENNReal.toReal_ofReal ht.le]
  rw [Fibre.μ_eq D G hs]
  apply (measureReal_mono (zone_in_window hr' hy)).trans
  have hy' := P.zone_mono (hr'.trans (by norm_num : (1:ℝ) ≤ 3)) hy
  refine (hG s G hm y hy' _ (by positivity)).trans_eq ?_
  ring

end ArchimedeanHeightPairing.Central
