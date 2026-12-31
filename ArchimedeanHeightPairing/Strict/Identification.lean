module

public import ArchimedeanHeightPairing.Strict.Count
import Mathlib.Tactic

/-!
# Identification with the original irreducible components

The assignment sends a noncontracted normalized component to its
actual image. It is bijective and preserves the analytic multiplicity
of the parameter. In particular this construction uses the same
closed analytic subsets and local powers as the small eigenvalue theorem.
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


variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [SecondCountableTopology X]
    {S : Set X}

theorem regular_cross (hs : S ∈ components (analytic E D.π)) (hx : x ∈ regularPatch D S) :
    ∃ c : Cross E D.π, c.centre = x ∧ c.m = multiplicity E D.π S ∧ c.n = 0 := by
  obtain ⟨⟨m, g, hg⟩, ht⟩ := hx
  obtain ⟨c, hc, hm, hn⟩ := Cross.of_root hg
  refine ⟨c, hc, hm.trans (D.localPower_eq hs ?_ (D.multiplicity_spec hs)), hn⟩
  have hr := hg.regular
  have hx := ht.self_of_nhds hg.central
  obtain ⟨U, hu, ho, hux⟩ := eventually_nhds_iff.mp ht
  obtain ⟨hp, _, P, he, h⟩ := hg
  refine ⟨hp, x, hx, U ∩ P.chart.source, ho.inter P.chart.open_source,
    ⟨hux, he⟩, g, ?_, TauCeti.isRegularPoint_iff.mp hr, ?_⟩
  · intro y hy
    have hh := P.chart.open_source.mem_nhds hy.2
    have hf := (contDiff_fst (𝕜 := ℂ) (E := ℂ) (F := ArchimedeanHeightPairing.FibreAnalysis.Fibre.Space 1)).contDiffAt.contMDiffAt.comp y
      (P.forward.contMDiffAt hh)
    exact (hf.congr_of_eventuallyEq (eventually_of_mem hh
      fun z hz => (P.base z hz).symm)).contMDiffWithinAt
  intro y hy
  refine ⟨h y hy.2, fun h' => ?_, fun h' => hu y hy.1 ?_⟩
  · exact (pow_eq_zero_iff hp.ne').mp ((h y hy.2).symm.trans
      ((mem_components_iff.mp hs).1.1.1 h'))
  rw [h y hy.2, h', zero_pow hp.ne']

namespace Branches

omit [SecondCountableTopology X] in
theorem Strict.above (hi : A.Strict i) {z : A.part i} {d : Cross E D.π}
    (hd : d.n = 0) (hz : A.curve i z = d.centre) (hn : ¬Node B R.π z.val.val) :
    R.Above z.val.cross d := by
  have he : R.f z.val.cross.centre = d.centre := by rw [z.val.centre]; exact hz
  refine ⟨not_not.mp (mt z.val.is_node.mpr hn), hd, he, ?_⟩
  intro h
  obtain ⟨c⟩ := Curve.Target.exists_of_equiv
    (D.coordinates.trans (ContinuousLinearEquiv.finTwoArrow ℂ ℂ)) (A.curve i z)
  obtain ⟨Q, hq⟩ := Curve.nonconstant_coordinate (A.curve_hol i) hi z c
  apply hq
  rw [centre_zero]
  filter_upwards [loc_chart z, h] with w hw hw'
  have h' : A.curve i ((Curve.chart z).symm w) = A.curve i z :=
    (congrArg R.f hw).trans (hw'.trans hz.symm)
  rw [h', Q.zero]
  rfl

theorem Strict.multiplicity (hi : A.Strict i) :
    A.mult i = Central.multiplicity E D.π (A.support i) := by
  obtain ⟨x, ⟨⟨z, hz⟩, hx⟩, hn⟩ := (component_ordinary hi.component).exists_notMem_finite (A.nodes.image R.f)
  obtain ⟨d, hd, hm, he⟩ := regular_cross hi.component hx
  have ha := hi.above he (hz.trans hd.symm) fun h => hn ⟨_, h, hz⟩
  have hu : A.label z.val = i := z.property
  exact (congrArg A.mult hu.symm).trans
    ((A.mult_eq z.val).trans (ha.multiplicity.trans hm))

variable [T2Space Y]

omit [SecondCountableTopology X] in
theorem Strict.over_ordinary (hi : A.Strict i) (hj : A.Strict j)
    {z : A.part i} {w : A.part j} (hz : A.curve i z = x) (hw : A.curve j w = x)
    (hx : x ∈ ordinary E D.π 1) (hn : x ∉ R.f '' {y | Node B R.π y}) :
    z.val = w.val := by
  obtain ⟨m, g, hg⟩ := hx
  obtain ⟨d, hd, _, h'⟩ := Cross.of_root hg
  have hnz : ¬Node B R.π z.val.val := fun h => hn ⟨_, h, hz⟩
  have hnw : ¬Node B R.π w.val.val := fun h => hn ⟨_, h, hw⟩
  have he := (hi.above h' (hz.trans hd.symm) hnz).unique
    (hj.above h' (hw.trans hd.symm) hnw)
  rw [z.val.centre, w.val.centre] at he
  exact Point.unique he hnz

omit [SecondCountableTopology X] in
theorem Strict.unique (hi : A.Strict i) (hj : A.Strict j)
    (he : A.support i = A.support j) : i = j := by
  obtain ⟨x, ⟨hx, hx'⟩, hn⟩ := (component_ordinary hi.component).exists_notMem_finite (A.nodes.image R.f)
  obtain ⟨z, hz⟩ := hx
  obtain ⟨w, hw⟩ := (he ▸ (show x ∈ A.support i from ⟨z, hz⟩) : x ∈ A.support j)
  exact (show A.label z.val = i from z.property).symm.trans
    ((congrArg A.label (hi.over_ordinary hj hz hw hx'.1 hn)).trans w.property)

variable (A)
open scoped Classical

abbrev Component := {i : A.Index // A.Strict i}

@[expose] def identify : A.Component ≃ ↥(components (analytic E D.π)) :=
  Equiv.ofBijective (fun i => ⟨_, i.property.component⟩) <| by
    refine ⟨fun i j he => Subtype.ext (i.property.unique j.property
      (congrArg Subtype.val he)), fun S => ?_⟩
    obtain ⟨j, hj, he⟩ := A.strict_above S.property
    exact ⟨⟨j, hj⟩, Subtype.ext he⟩

omit [SecondCountableTopology X] [T2Space Y] in
theorem exists_strict : ∃ i, A.Strict i := by
  obtain ⟨S, hs⟩ := D.noetherian.nonempty (D.connected 0 (by simp)).nonempty
  obtain ⟨i, hi, _⟩ := A.strict_above hs
  exact ⟨i, hi⟩

end Branches
end ArchimedeanHeightPairing
