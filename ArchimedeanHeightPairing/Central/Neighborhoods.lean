module

public import ArchimedeanHeightPairing.Central.Tube
import Mathlib.Tactic

/-!
# Tubular neighbourhoods in ambient coordinates

The radii are measured in a fixed chart at each singular point.
These sets are a neighbourhood basis of the singular locus. A
single bound works on all smooth fibres of the family.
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

@[expose] def around (D : Degeneration E X 1) (x : X) :=
  (Ambient.exists_at D one_pos x).choose

@[expose] def neighborhood (D : Degeneration E X 1) (r : ℝ) :=
  ⋃ x : critical D, (around D x.val).region r

omit [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℂ,E) ω X] in
theorem neighborhood_open (D : Degeneration E X 1) (r) : IsOpen (neighborhood D r) :=
  isOpen_iUnion fun _ => Ambient.region_open _ _

omit [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℂ,E) ω X] in
theorem neighborhood_contains (D : Degeneration E X 1) (hr : 0 < r) :
    critical D ⊆ neighborhood D r := by
  intro x hx
  refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
  have he : (around D x).centre = x := (Ambient.exists_at D one_pos x).choose_spec
  change x ∈ (around D x).region r
  generalize around D x = Q at *
  rw [← he]
  exact ⟨mem_chart_source _ _,mem_ball_self (mul_pos hr Q.pos)⟩

theorem neighborhood_basis (hd : Reduced D) {S : Set X} (ho : IsOpen S) (hs : critical D ⊆ S) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), neighborhood D r ⊆ S := by
  let := (critical_finite hd).fintype
  suffices h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x : critical D, (around D x.val).region r ⊆ S from
    h.mono fun _ hr => iUnion_subset hr
  rw [eventually_all]
  intro x
  let P := around D x.val
  have hx : P.centre = x.val := (Ambient.exists_at D one_pos x.val).choose_spec
  have hm : P.chart.symm P.origin ∈ S := by
    rw [Ambient.origin,P.chart.left_inv (mem_chart_source _ _),hx]
    exact hs x.property
  have ht := (P.chart.continuousAt_symm (mem_chart_target _ _)).preimage_mem_nhds (ho.mem_nhds hm)
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp ht
  have he : Tendsto (fun r : ℝ => r * P.R) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const P.R
  filter_upwards [he.eventually (gt_mem_nhds hδ)] with r hr y hy
  have hy' : P.chart.symm (P.chart y) ∈ S := hh ((ball_subset_ball hr.le) hy.2)
  rwa [P.chart.left_inv hy.1] at hy'

variable [MeasurableSpace X] [BorelSpace X]

theorem tube_volume (hd : Reduced D) :
    ∃ B : ℝ, 0 < B ∧ ∀ s, s ≠ 0 → ‖s‖ < 1 → ∀ r, 0 < r → r ≤ 1 →
      (Fibre.μ D s).real (Subtype.val ⁻¹' neighborhood D r) ≤ B * r ^ 2 := by
  let := (critical_finite hd).fintype
  choose B hb he using fun x : critical D => region_volume (around D x.val)
  refine ⟨1 + ∑ x, B x,add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun x _ => (hb x).le),fun s hs ht r hr hr' => ?_⟩
  rw [neighborhood,preimage_iUnion]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  rw [add_mul,Finset.sum_mul]
  exact le_add_of_nonneg_of_le (by positivity)
    (Finset.sum_le_sum fun x _ => he x s hs ht r hr hr')

end ArchimedeanHeightPairing.Central
