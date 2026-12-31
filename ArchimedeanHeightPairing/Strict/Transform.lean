module

public import ArchimedeanHeightPairing.Curve.Image
public import ArchimedeanHeightPairing.Normalization.Poisson
public import ArchimedeanHeightPairing.Surface.Inverse
public import ArchimedeanHeightPairing.FibreAnalysis.Central.Multiplicity
import Mathlib.Tactic

/-!
# Images of the components of a modification

A strict transform is a component on which the map to the original
surface is nonconstant. Every irreducible component downstairs is
the image of one such component. The converse uses the identity
theorem on the normalization of a dominating component.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic

variable {R : Resolution B Y D 0} {A : Branches B R.π} {i j : A.Index} {x : X}

theorem Resolution.surjective [IsManifold 𝓘(ℂ, E) ω X] (R : Resolution B Y D 0) :
    Function.Surjective R.f := by
  intro x
  by_contra hx
  have hc := (R.proper.isClosedMap.isClosed_range).isOpen_compl.eventually_mem hx
  have he : ∀ᶠ y in 𝓝 x, D.π y = 0 := hc.mono fun y hy =>
    Classical.byContradiction fun hn => hy ⟨_, R.apply_inv hn⟩
  exact D.not_zero_germ he.self_of_nhds he

theorem Cross.of_root {g : X → ℂ} {m : ℕ} (h : RootAt E D.π 1 x m g) :
    ∃ c : Cross E D.π, c.centre = x ∧ c.m = m ∧ c.n = 0 := by
  obtain ⟨hm, hx, P, hp, he⟩ := h
  let L := (ContinuousLinearEquiv.refl ℂ ℂ).prodCongr toLine.symm.toContinuousLinearEquiv
  refine translate P.chart hp P.forward P.backward L one_ne_zero hm ?_
  intro z hz
  have ht := P.base _ (P.chart.map_target hz)
  rw [P.chart.right_inv hz] at ht
  change D.π (P.chart.symm z) = 1 * (z.1 - (P.chart x).1) ^ m * _ ^ (0 : ℕ)
  rw [he _ (P.chart.map_target hz), ← ht, P.base x hp, hx, sub_zero, pow_zero, mul_one, one_mul]

variable {S : Set X}

@[expose] def regularPatch (D : Degeneration E X 1) (S : Set X) : Set X :=
  {x | x ∈ ordinary E D.π 1 ∧ ∀ᶠ y in 𝓝 x, D.π y = 0 → y ∈ S}

theorem component_ordinary [IsManifold 𝓘(ℂ, E) ω X] (h : S ∈ components (analytic E D.π)) :
    (S ∩ regularPatch D S).Infinite := by
  obtain ⟨U, ho, x, hx, ⟨m, g, hg⟩, hs⟩ := D.component_patch h
  obtain ⟨c, rfl, _, _⟩ := Cross.of_root hg
  have ht : ∀ᶠ w in 𝓝 (0 : ℂ), (0, w) ∈ c.e.target ∧ c.left w ∈ S ∩ regularPatch D S := by
    have hf : Tendsto c.left (𝓝 0) (𝓝 c.centre) := (c.left_hol c.zero).continuousAt.tendsto
    filter_upwards [c.left_near, hf.eventually (ho.eventually_mem hx), hf.eventually hg.nearby]
      with w hw hu hv
    exact ⟨hw, hs ⟨c.left_base hw, hu⟩, ⟨m, g, hv (c.left_base hw)⟩,
      (ho.eventually_mem hu).mono fun _ h h' => hs ⟨h', h⟩⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp ht
  have hi : InjOn c.left (ball 0 r) := by
    intro u hu v hv he
    exact congrArg Prod.snd ((c.left_chart (hsub hu).1).symm.trans
      ((congrArg c.e he).trans (c.left_chart (hsub hv).1)))
  have hset : c.left '' ball 0 r ⊆ S ∩ regularPatch D S := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hsub hw).2
  exact Set.Infinite.mono hset ((infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds _ hr)).image hi)

namespace Branches

variable (A) (i : A.Index)

@[expose] def curve := R.f ∘ A.loc i
@[expose] def support : Set X := range (A.curve i)
@[expose] def Strict := (A.support i).Nontrivial

theorem curve_base (z : A.part i) : D.π (A.curve i z) = 0 := R.central.mp (loc_central z)

theorem curve_hol : ContMDiff 𝓘(ℂ, Line) 𝓘(ℂ, E) ω (A.curve i) :=
  R.hol.comp (loc_hol i)

variable [IsManifold 𝓘(ℂ, E) ω X]

theorem cover_support :
    ⋃₀ range A.support = level D.π 0 := by
  refine Subset.antisymm (sUnion_subset fun _ ⟨i, he⟩ => he ▸
    range_subset_iff.mpr (A.curve_base i)) ?_
  intro x hx
  obtain ⟨y, rfl⟩ := R.surjective x
  let z := A.first y (R.central.mpr hx)
  exact mem_sUnion.mpr ⟨_, mem_range_self (f := A.support) (A.label z), A.onPart z, rfl⟩

variable [T2Space X]

theorem analytic_support : analytic E D.π (A.support i) :=
  Curve.analytic_range (D.coordinates.trans (ContinuousLinearEquiv.finTwoArrow ℂ ℂ))
    (A.curve_hol i) (A.curve_base i)

theorem strict_above (h : S ∈ components (analytic E D.π)) :
    ∃ i : A.Index, A.Strict i ∧ A.support i = S := by
  have hi := (mem_components_iff.mp h).1
  obtain ⟨T, ⟨j, rfl⟩, ht⟩ := D.noetherian.subset_sUnion hi (finite_range A.support)
    (fun _ ⟨k, he⟩ => he ▸ A.analytic_support k) (by rw [A.cover_support]; exact hi.1.1)
  have hj : A.Strict j := ((component_ordinary h).mono (inter_subset_left.trans ht)).nontrivial
  exact ⟨j, hj, (mem_components_iff.mp h).2 _ (Curve.irred_range
    (D.coordinates.trans (ContinuousLinearEquiv.finTwoArrow ℂ ℂ)) (A.curve_hol j) hj
      (A.curve_base j)) ht⟩

variable {A i}

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Strict.infinite (hi : A.Strict i) : (A.support i).Infinite :=
  (isPreconnected_range (A.curve_hol i).continuous).infinite_of_nontrivial hi

theorem Strict.component (hi : A.Strict i) : A.support i ∈ components (analytic E D.π) := by
  have hr := Curve.irred_range (D.coordinates.trans (ContinuousLinearEquiv.finTwoArrow ℂ ℂ))
    (A.curve_hol i) hi (A.curve_base i)
  obtain ⟨S, hs, ht⟩ := D.noetherian.subset_sUnion hr D.finite_components
    (fun _ h => (mem_components_iff.mp h).1.1) (by rw [D.cover_components]; exact hr.1.1)
  obtain ⟨j, _, rfl⟩ := A.strict_above hs
  change A.support i ⊆ A.support j at ht
  have he : A.support j ⊆ A.support i := Curve.subset_of_infinite (A.curve_hol j)
    (A.analytic_support i) (by rw [show range (A.curve j) = A.support j from rfl,
      inter_eq_self_of_subset_right ht]; exact hi.infinite)
  rwa [Subset.antisymm ht he]

end Branches
end ArchimedeanHeightPairing
