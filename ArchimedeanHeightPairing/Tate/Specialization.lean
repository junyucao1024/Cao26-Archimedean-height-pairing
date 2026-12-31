module

public import ArchimedeanHeightPairing.Tate.Dilation
import Mathlib.Tactic

/-!
# Restriction of a relative Tate uniformization to an actual degeneration
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Tate

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open ArchimedeanHeightPairing.NonHolder.Core Elliptic

variable {F : Surface E X} {P : Over E F.π} {n : ℕ} {ε δ r R : ℝ} {μ ψ : ℂ → ℂ}
    {s w z : ℂ} {d : F.Chart ↑(0 : ℂ)}


namespace Cusp

variable [CompactSpace X] (A : Cusp F n ε ψ) {u : ℂ}

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem fibre (hs : s ∈ puncturedDisk ε) (hu : ‖u‖ < 1) (he : d.x u = (s : Base)) :
    ∃ C : Cover d.family u (s ^ n * ψ s), ∀ z : ℂ, z ≠ 0 → (C.p z).val.val = A.p (s,z) := by
  have hb (z : ℂ) (hz : z ≠ 0) : F.π (A.p (s,z)) = d.x u := (A.base _ hs.1 z hz).trans he.symm
  have h (z : ℂ) : ∃ y : level d.family.π u, z ≠ 0 → y.val.val = A.p (s,z) := by
    let w := if z = 0 then 1 else z
    have hw : w ≠ 0 := by unfold w; split <;> simp_all only [ne_eq,one_ne_zero,not_false_eq_true]
    refine ⟨⟨⟨A.p (s,w),show F.π (A.p (s,w)) ∈ d.U by rw [hb _ hw]; exact d.mem u hu⟩,
      show d.z (F.π (A.p (s,w))) = u by rw [hb _ hw,d.right _ hu]⟩,?_⟩
    intro hn
    simp [w,hn]
  choose p hp using h
  refine ⟨⟨p,A.nz hs,A.small _ hs,?_,?_,?_⟩,hp⟩
  · intro z hz
    have hi := A.localIso _ hs.1 z hz
    have ha : ContDiffAt ℂ ω (fun w : ℂ => (s,w)) z := contDiffAt_const.prodMk contDiffAt_id
    refine ⟨Overlap.hol_subtype.mpr ?_,Prod.snd ∘ hi.localInverse ∘ Subtype.val,?_,?_⟩
    · exact (hi.contMDiffAt.comp (f := fun w => (s,w)) z ha.contMDiffAt).congr_of_eventuallyEq
        ((eventually_ne_nhds hz).mono hp)
    · have hi' := hi.contMDiffAt_localInverse
      rw [← hp _ hz] at hi'
      exact contDiffAt_snd.contMDiffAt.comp _ (hi'.comp (f := (Subtype.val : d.region → X))
        (p z).val (contMDiff_subtypeVal _))
    · filter_upwards [eventually_ne_nhds hz,ha.continuousAt.eventually
        (hi.localInverse.open_target.eventually_mem hi.localInverse_mem_target)] with w hw hw'
      simp only [Function.comp_apply,hp w hw,hi.localInverse_left_inv hw',id_eq]
  · intro x
    obtain ⟨z,hz,e⟩ := A.onto _ hs x.val.val ((d.map_base x).trans he)
    exact ⟨z,hz,Subtype.ext (Subtype.ext ((hp z hz).trans e))⟩
  intro z w hz hw
  rw [← A.deck _ hs _ _ hz hw,← hp z hz,← hp w hw]
  exact ⟨fun h => h ▸ rfl,fun h => Subtype.ext (Subtype.ext h)⟩

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem tube (hr : 1 < r) (hR : r < R) (hd : 0 < δ)
    (ht : ∀ s ∈ openDisk δ, s ∈ openDisk ε ∧ ‖s ^ n * ψ s‖ < r / R)
    (he : ∀ u : ℂ, d.x u = ↑((δ : ℂ) * u)) :
    ∃ T : Tube d.family r R, ∀ u : ℂ, ‖u‖ < 1 → ∀ z ∈ annulus r R,
      (T.P u z).val = A.p ((δ : ℂ) * u,z) := by
  have h₀ := zero_lt_one.trans hr
  obtain ⟨e,hs,heq⟩ := A.annular h₀ hR ht
  have h (u z : ℂ) : ∃ y : d.region, ‖u‖ < 1 → z ≠ 0 → y.val = A.p ((δ : ℂ) * u,z) := by
    by_cases hn : ‖u‖ < 1 ∧ z ≠ 0
    · refine ⟨⟨_,show F.π (A.p ((δ : ℂ) * u,z)) ∈ d.U by
        rw [A.base _ (ht _ (dilate_mem hd hn.1)).1 _ hn.2,← he]; exact d.mem u hn.1⟩,
        fun _ _ => rfl⟩
    obtain ⟨x,hx⟩ := (F.connected ↑(0:ℂ)).1
    have hx' : F.π x = ↑(0:ℂ) := hx
    exact ⟨⟨x,show F.π x ∈ d.U by rw [hx']; exact d.here⟩,fun hu hz => (hn ⟨hu,hz⟩).elim⟩
  choose p hp using h
  have hf (u z : ℂ) (hu : ‖u‖ < 1) (hz : z ∈ annulus r R) :
      (p u z).val = e ((δ : ℂ) * u,z) :=
    (hp _ _ hu (Tube.nz hr hz)).trans (congrFun heq _).symm
  have hm (u z : ℂ) (hu : ‖u‖ < 1) (hz : z ∈ annulus r R) :
      ((δ : ℂ) * u,z) ∈ e.source := by rw [hs]; exact ⟨dilate_mem hd hu,hz⟩
  refine ⟨⟨hr,hR,Subtype.val ⁻¹' e.target,e.open_target.preimage continuous_subtypeVal,
    Prod.snd ∘ e.symm ∘ Subtype.val,?_,?_,p,?_,?_,?_⟩,fun _ hu _ hz => hp _ _ hu (Tube.nz hr hz)⟩
  · intro x hx
    have hi := e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds hx)
    exact contDiffAt_snd.contMDiffAt.comp _ (hi.comp (f := (Subtype.val : d.region → X)) x
      (contMDiff_subtypeVal _))
  · intro x hx
    have hi := e.toPartialEquiv.map_target hx
    rw [hs] at hi
    exact hi.2
  · rintro ⟨u,z⟩ ⟨hu,hz⟩
    have hu' := mem_ball_zero_iff.mp hu
    have hc : Continuous (fun y : Plane => ((δ : ℂ) * y.1,y.2)) := by fun_prop
    refine Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr ?_
    exact ((e.contMDiffOn_toFun.contMDiffAt
      (e.open_source.mem_nhds (hm u z hu' hz))).continuousAt.comp
      (f := fun y : Plane => ((δ : ℂ) * y.1,y.2)) hc.continuousAt).continuousWithinAt.congr
      (fun y hy => hf _ _ (mem_ball_zero_iff.mp hy.1) hy.2) (hf _ _ hu' hz)
  · intro u hu z hz
    refine ⟨?_,?_,?_⟩
    · change (p u z).val ∈ e.target
      rw [hf _ _ hu hz]
      exact e.toPartialEquiv.map_source (hm _ _ hu hz)
    · change d.z (F.π (p u z).val) = u
      rw [hp _ _ hu (Tube.nz hr hz),A.base _ (ht _ (dilate_mem hd hu)).1 _ (Tube.nz hr hz),
        ← he,d.right _ hu]
    · simp only [Function.comp_apply,hf _ _ hu hz]
      exact congrArg Prod.snd (e.toPartialEquiv.left_inv (hm _ _ hu hz))
  intro x hx
  let y := e.symm x.val
  have hy : y ∈ openDisk δ ×ˢ annulus r R := hs ▸ e.toPartialEquiv.map_target hx
  have hxy : A.p (y.1,y.2) = x.val :=
    (congrFun heq y).symm.trans (e.toPartialEquiv.right_inv hx)
  have hb : F.π x.val = (y.1 : Base) := (congrArg F.π hxy.symm).trans
    (A.base _ (ht _ hy.1).1 _ (Tube.nz hr hy.2))
  have hδ : (δ : ℂ) * d.family.π x = y.1 := OnePoint.coe_injective
    (((he (d.family.π x)).symm.trans (d.fibre x)).trans hb)
  change p (d.family.π x) y.2 = x
  apply Subtype.ext
  rw [hp (d.family.π x) _ (d.bound _ x.property) (Tube.nz hr hy.2),hδ]
  exact hxy

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem family (hr : 1 < r) (hR : r < R) :
    ∃ (δ : ℝ) (d : F.Chart ↑(0:ℂ)) (T : Family d.family n r R),
      0 < δ ∧ (∀ u, d.x u = ↑((δ : ℂ) * u)) ∧
      T.Q = (fun u => ((δ : ℂ) * u) ^ n * ψ ((δ : ℂ) * u)) ∧
      ∀ u : ℂ, ‖u‖ < 1 → ∀ z ∈ annulus r R, (T.P u z).val = A.p ((δ : ℂ) * u,z) := by
  obtain ⟨δ,hd,hg,ht⟩ := A.select (zero_lt_one.trans hr) hR
  let d := dilate F hd hg
  have he (u : ℂ) : d.x u = ↑((δ : ℂ) * u) := rfl
  obtain ⟨T,hT⟩ := A.tube hr hR hd ht he
  refine ⟨δ,d,⟨T,_,A.rescale hd (fun _ hs => (ht _ hs).1),?_⟩,hd,he,rfl,hT⟩
  intro u hn hu
  have h := ht _ (dilate_mem hd hu)
  obtain ⟨C,hC⟩ := A.fibre ⟨h.1,dilate_ne hd hn⟩ hu (he u)
  exact ⟨C,h.2,fun _ hz => Subtype.ext ((hC _ (Tube.nz hr hz)).trans (hT _ hu _ hz).symm)⟩

end Cusp
end ArchimedeanHeightPairing.Tate
