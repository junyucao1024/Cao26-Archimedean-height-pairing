module

public import ArchimedeanHeightPairing.Curve.Finite
public import ArchimedeanHeightPairing.Curve.Orbit
import Mathlib.Tactic

/-!
# Choosing a nonconstant coordinate on a curve in a surface
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Curve

variable {E X M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace M] [ChartedSpace Line M] [IsManifold 𝓘(ℂ, Line) ω M]
    {f : M → X} {π : X → ℂ} {S : Set X}


variable {x : X}

structure Target (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (x : X) where
  q : X → Plane
  r : Plane → X
  zero : q x = 0
  hol : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Plane) ω q y
  back : ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω r 0
  left : ∀ᶠ y in 𝓝 x, r (q y) = y
  right : ∀ᶠ p in 𝓝 (0 : Plane), q (r p) = p

namespace Target

variable (c : Target E x)

theorem exists_of_equiv (e : E ≃L[ℂ] Plane) (x : X) : Nonempty (Target E x) := by
  let d := chartAt E x
  let a := d x
  have hx : x ∈ d.source := mem_chart_source _ _
  have ha : a ∈ d.target := d.map_source hx
  let q := fun y => e (d y - a)
  let r := fun p => d.symm (e.symm p + a)
  have hv : ContDiffAt ℂ ω (fun p => e.symm p + a) 0 :=
    e.symm.contDiff.contDiffAt.add contDiffAt_const
  have h0 : e.symm 0 + a = a := by simp
  refine ⟨⟨q, r, by simp [q, a], ?_, ?_, ?_, ?_⟩⟩
  · filter_upwards [d.open_source.eventually_mem hx] with y hy
    have hu : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω d y :=
      contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hy)
    exact e.contDiff.contDiffAt.contMDiffAt.comp y (hu.sub contMDiffAt_const)
  · exact (contMDiffOn_chart_symm.contMDiffAt
      (d.open_target.mem_nhds ha)).comp_of_eq hv.contMDiffAt h0
  · filter_upwards [d.open_source.eventually_mem hx] with y hy
    simp [r, q, d.left_inv hy]
  · have ht : Tendsto (fun p => e.symm p + a) (𝓝 0) (𝓝 a) :=
      by simpa only [h0] using! hv.continuousAt.tendsto
    filter_upwards [ht.eventually (d.open_target.eventually_mem ha)] with p hp
    simp [q, r, d.right_inv hp]

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem tends : Tendsto c.q (𝓝 x) (𝓝 0) := by
  rw [← c.zero]
  exact c.hol.self_of_nhds.continuousAt.tendsto

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem at_zero : c.r 0 = x := by rw [← c.zero, c.left.self_of_nhds]

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem eq_zero : ∀ᶠ y in 𝓝 x, c.q y = 0 ↔ y = x := by
  filter_upwards [c.left] with y hy
  exact ⟨fun he => hy.symm.trans ((congrArg c.r he).trans c.at_zero), fun he => he ▸ c.zero⟩

@[expose] def swap : Target E x where
  q y := (c.q y).swap
  r p := c.r p.swap
  zero := by simp [c.zero]
  hol := c.hol.mono fun y hy =>
    (ContinuousLinearEquiv.prodComm ℂ ℂ ℂ).contDiff.contDiffAt.contMDiffAt.comp y hy
  back := c.back.comp (f := Prod.swap) 0
    (ContinuousLinearEquiv.prodComm ℂ ℂ ℂ).contDiff.contDiffAt.contMDiffAt
  left := c.left
  right := (continuous_swap.tendsto (0 : Plane) |>.eventually c.right).mono
    fun _ h => congrArg Prod.swap h

include c in
omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem singleton [T2Space X] (hp : π x = 0) : analytic E π {x} := by
  refine analytic_iff.mpr ⟨singleton_subset_iff.mpr hp, isClosed_singleton, fun y => ?_⟩
  by_cases hy : y = x
  · subst y
    refine (ambient E X).of_finite
      (fun i : Bool => fun y => if i then (c.q y).1 else (c.q y).2) ?_
    filter_upwards [c.hol, c.eq_zero] with z hz he
    constructor
    · intro i
      cases i
      · exact (contDiffAt_snd (𝕜 := ℂ)).contMDiffAt.comp z hz
      · exact (contDiffAt_fst (𝕜 := ℂ)).contMDiffAt.comp z hz
    · change z = x ↔ ∀ i : Bool, (if i then (c.q z).1 else (c.q z).2) = 0
      rw [← he, Prod.ext_iff]
      simp [and_comm]
  exact (ambient E X).outside (isClosed_singleton.isOpen_compl.mem_nhds hy)

end Target

variable [T2Space X] [CompactSpace M] [ConnectedSpace M]

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem finite_fibre (hf : ContMDiff 𝓘(ℂ, Line) 𝓘(ℂ, E) ω f)
    (hn : (range f).Nontrivial) (x : X) (c : Target E x) : (f ⁻¹' {x}).Finite := by
  refine (preimage_or_all hf (c.singleton (π := fun _ => 0) rfl)).resolve_right fun hs => ?_
  exact hn.not_subsingleton (fun _ ha _ hb => (mem_singleton_iff.mp (hs ha)).trans (mem_singleton_iff.mp (hs hb)).symm)

omit [IsManifold 𝓘(ℂ, E) ω X] [CompactSpace M] in
theorem nonconstant_coordinate (hf : ContMDiff 𝓘(ℂ, Line) 𝓘(ℂ, E) ω f)
    (hn : (range f).Nontrivial) (z : M) (c : Target E (f z)) :
    ∃ Q : Target E (f z), ¬∀ᶠ w in 𝓝 (chart z z), (Q.q (f ((chart z).symm w))).1 = 0 := by
  by_contra! he
  have hh : f ⁻¹' {f z} ∈ 𝓝 z := by
    apply chart_transfer (P := (· ∈ f ⁻¹' {f z}))
    filter_upwards [he c, he c.swap, chart_transfer_symm ((hf z).continuousAt.eventually c.eq_zero)]
      with w hw hw' hy
    exact hy.mp (Prod.ext hw hw')
  have hall := clopen_interior (T := f ⁻¹' {f z}) fun p =>
    (c.singleton (π := fun _ => 0) rfl).equations ((hf _).comp _ (backward (target p)))
  have hu := hall.eq_univ ⟨z, mem_interior_iff_mem_nhds.mpr hh⟩
  have hs : range f ⊆ {f z} := by
    rintro _ ⟨p, rfl⟩
    exact interior_subset (s := f ⁻¹' {f z}) (show p ∈ interior (f ⁻¹' {f z}) by rw [hu]; trivial)
  exact hn.not_subsingleton (fun _ ha _ hb => (mem_singleton_iff.mp (hs ha)).trans (mem_singleton_iff.mp (hs hb)).symm)

end ArchimedeanHeightPairing.Curve
