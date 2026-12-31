module

public import ArchimedeanHeightPairing.Central.Normalization
import Mathlib.Tactic

/-!
# Independence modulo constants

The difference is constant on the regular part of each irreducible
component. Nearby points can only lie on components through the
original point. For degree-zero tests the constants all disappear.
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
    {C : Box E D.π 1} {x : X} {U U' T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {R : Resolution B Y D 0}
    {A : Branches B R.π} {i : A.Index} [T2Space X] [T2Space Y]
    [MeasurableSpace X] [BorelSpace X]

variable {v : X → ℝ} {b' : ℕ → ℂ}
    (hr : Reduced D) (h : Limit D (measure A) b U T u)
    (h' : Limit D (measure A) b' U' T v)
include hr h h'

theorem component_constant (S : Irreducible D) :
    ∃ k : ℝ, ∀ x ∈ reg D, x ∈ S.val → u x - v x = k := by
  obtain ⟨k,hk⟩ := constant h h' hr (A.strictTransform_strict S)
  refine ⟨k,fun x hx hs => ?_⟩
  rw [← A.strictTransform_image S] at hs
  obtain ⟨z,rfl⟩ := hs
  exact hk z hx

theorem locally_constant (hx : x ∈ reg D) :
    ∀ᶠ y in 𝓝[reg D] x, u y - v y = u x - v x := by
  let : Finite (Irreducible D) := D.finite_components
  have he : ∀ᶠ y in 𝓝 x, ∀ S : Irreducible D, y ∈ S.val → x ∈ S.val := by
    apply eventually_all.mpr
    intro S
    by_cases hs : x ∈ S.val
    · exact Eventually.of_forall fun _ _ => hs
    have hc : IsClosed S.val := by
      rw [← A.strictTransform_image S]
      exact (isCompact_range (A.curve_hol _).continuous).isClosed
    exact (hc.isOpen_compl.eventually_mem hs).mono fun _ hy hm => (hy hm).elim
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with y hy hm
  have hy' : y ∈ level D.π 0 := hy.1
  rw [← D.cover_components] at hy'
  obtain ⟨S,hs,hys⟩ := mem_sUnion.mp hy'
  obtain ⟨_,hk⟩ := component_constant hr h h' ⟨S,hs⟩
  exact (hk y hy hys).trans (hk x hx (hm ⟨S,hs⟩ hys)).symm

variable (hk : ∀ S : Irreducible D, ∃ k : ℝ, ∀ x ∈ reg D, x ∈ S.val → u x - v x = k)
include hk

omit h h' [MeasurableSpace X] [BorelSpace X] in
theorem cancel (ha : A.degree α = 0) (i : A.Index) :
    (∫ z, weight A i ((u - v) * trace D α) z ∂(A.metric i).volume) = 0 := by
  by_cases hi : A.Strict i
  · obtain ⟨k,heq⟩ := hk ⟨A.support i,hi.component⟩
    have he : weight A i ((u-v) * trace D α) =ᵐ[(A.metric i).volume]
        fun z => k * A.density (R.ambient α) i z := by
      filter_upwards [trace_ae A i hr hi α (u-v),regular_ae hr hi] with z hz hm
      rw [hz,Pi.sub_apply,heq _ hm (mem_range_self z)]
    rw [integral_congr_ae he,integral_const_mul]
    change k * A.deg (R.ambient α) i = 0
    rw [(A.degree_zero α).mp ha,Pi.zero_apply,mul_zero]
  simp [weight,contracted A i hi]

theorem integral_eq (ha : A.degree α = 0) :
    (∫ x, u x * trace D α x ∂measure A) = ∫ x, v x * trace D α x ∂measure A := by
  apply sub_eq_zero.mp
  have hi := (h.integrals α).1
  have hj := (h'.integrals α).1
  refine (integral_sub hi hj).symm.trans ((sum_integral A (hi.sub hj)).trans ?_)
  rw [← sub_mul]
  exact Finset.sum_eq_zero fun j _ => cancel hr hk ha j

end ArchimedeanHeightPairing.Central
