module

public import ArchimedeanHeightPairing.AppendixA.Pullback
import Mathlib.Tactic

/-!
# The strict transform of the chosen component has order one
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.AppendixA

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic ArchimedeanHeightPairing.LocalGeometry.Reduction Resolution

variable {D : Degeneration E X 1} {C : Irreducible D} {H : X → ℝ}

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y]
    [ChartedSpace B Y] [IsManifold 𝓘(ℂ,B) ω Y] {R : Resolution B Y D 0}
    {A : Branches B R.π}


variable [T2Space X] [SecondCountableTopology X] [T2Space Y] [SecondCountableTopology Y]
    [FiniteDimensional ℂ B]

omit [SecondCountableTopology Y] [IsManifold 𝓘(ℂ,B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology X] in
theorem avoid (A : Branches B R.π) (T : Irreducible D) :
    ∃ z : A.Point, A.label z = A.strictTransform T ∧ ¬Node B R.π z.val ∧
      R.f z.val ∈ T.val ∧ R.f z.val ∉ Irreducible.others T := by
  let i := A.strictTransform T
  have h := (A.nodes.image R.f).union ((A.other_preimage T).image (A.curve i))
  obtain ⟨x,⟨hx,_⟩,hn⟩ := (component_ordinary T.property).exists_notMem_finite h
  obtain ⟨z,hz⟩ := (show x ∈ A.support i by rw [show i = _ from rfl,A.strictTransform_image]; exact hx)
  exact ⟨z.val,z.property,fun hv => hn (Or.inl ⟨_,hv,hz⟩),
    show A.curve i z ∈ T.val from hz.symm ▸ hx,fun he => hn (Or.inr ⟨z,he,hz⟩)⟩

omit [T2Space X] [SecondCountableTopology X] [T2Space Y] [SecondCountableTopology Y]
    [IsManifold 𝓘(ℂ,B) ω Y] [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,E) ω X] in
theorem Section.off {m : ℕ} (h : Section D C m H) {y : Y}
    (hy : R.π y = 0) (ho : R.f y ∉ C.val) : Slope R.π (H ∘ R.f) y 0 := by
  obtain ⟨g,_,w,hg,_,hw,he⟩ := h _ (R.central.mp hy)
  have hn := mt he.self_of_nhds.2.1.mp ho
  refine ⟨fun z => ell (g (R.f z)) + w (R.f z),
    (((ell_smooth hn).continuousAt.comp hg.continuousAt).add
      hw.self_of_nhds.continuousAt).comp (R.hol _).continuousAt,?_⟩
  filter_upwards [(R.hol _).continuousAt.eventually he] with z hz hn'
  rw [zero_mul,add_zero]
  exact hz.2.2.2 (mt R.central.mpr hn')

omit [T2Space X] [SecondCountableTopology X] [T2Space Y] [SecondCountableTopology Y]
    [IsManifold 𝓘(ℂ,B) ω Y] [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,E) ω X] in
theorem Section.on {m : ℕ} (h : Section D C m H) (hm : 0 < m) {y : Y}
    (hy : R.π y = 0) (ho : R.f y ∉ Irreducible.others C) :
    Slope R.π (H ∘ R.f) y (1 / (m:ℝ)) := by
  obtain ⟨g,d,w,_,hd,hw,he⟩ := h _ (R.central.mp hy)
  have hn := mt he.self_of_nhds.2.2.1.mp ho
  refine ⟨fun z => w (R.f z) - ell (d (R.f z)) / m,
    (hw.self_of_nhds.continuousAt.sub (((ell_smooth hn).continuousAt.comp
      hd.continuousAt).div_const _)).comp (R.hol _).continuousAt,?_⟩
  filter_upwards [(R.hol _).continuousAt.eventually he] with z hz hn'
  have he' := mt R.central.mpr hn'
  have h₁ := (hz.1.symm.trans_ne he')
  rw [Function.comp_apply,hz.2.2.2 he',Resolution.π,sub_zero,hz.1,
    ell_mul (left_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₁),ell_pow]
  have hp : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

omit [SecondCountableTopology Y] [IsManifold 𝓘(ℂ,B) ω Y] [FiniteDimensional ℂ B] in
theorem Section.strict (h : Section D C (multiplicity E D.π C.val) H)
    (M : ∀ c : Cross B R.π, Model c (H ∘ R.f)) :
    A.restrict (ordersOn M A) = Pi.single C 1 := by
  funext T
  obtain ⟨z,hz,hn,hzT,ho⟩ := avoid A T
  have hs := (M z.cross).simple (not_not.mp (mt z.is_node.mpr hn))
  rw [z.centre] at hs
  rw [Branches.restrict,← hz,value _ R.continuous]
  have hp : (z.cross.m:ℝ) ≠ 0 := by exact_mod_cast z.cross.pos.ne'
  by_cases he : T = C
  · subst T
    have hu := h.on (D.multiplicity_spec C.property).1 z.central ho
    have he' := hs.unique hu A z.central R.continuous
    have hm : z.cross.m = multiplicity E D.π C.val := by
      rw [← A.mult_eq z,hz,(A.strictTransform_strict C).multiplicity,A.strictTransform_image]
    rw [← hm] at he'
    rw [Pi.single_eq_same]
    exact (div_left_inj₀ hp).mp he'
  · have hu := h.off (R := R) z.central (fun h => ho (mem_iUnion.mpr ⟨⟨C,Ne.symm he⟩,h⟩))
    have he' := hs.unique hu A z.central R.continuous
    rw [Pi.single_eq_of_ne he]
    exact (div_eq_zero_iff.mp he').resolve_right hp

end ArchimedeanHeightPairing.AppendixA
