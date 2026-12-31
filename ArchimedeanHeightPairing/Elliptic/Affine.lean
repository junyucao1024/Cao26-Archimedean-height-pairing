module

public import ArchimedeanHeightPairing.Elliptic.Germ
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

/-!
# Holomorphic maps of fibres are affine

The derivative of a lifted map is periodic on the source cover and
hence constant by Liouville. Local integration and analytic continuation
give a global affine lift without selecting a global branch of an inverse.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {s w z : ℂ} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

namespace Patch

open Betti

variable (C : Patch F)

theorem bounded (hs : s ∈ C.U) {d : ℂ → ℂ} (hd : Continuous d)
    (h : ∀ z w, C.fibre s z = C.fibre s w → d z = d w) :
    Bornology.IsBounded (range d) := by
  let a := C.τ s
  let T (b : ℝ × ℝ) := (b.1:ℂ) + b.2 * a
  have ht : Continuous T := by unfold T; fun_prop
  refine (((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).image (hd.comp ht)).isBounded.subset ?_
  rintro _ ⟨z,rfl⟩
  let u := x (fun _ => a) id z
  let v := y (fun _ => a) id z
  have he : z = (u:ℂ) + v * a := expand (τ := fun _ => a) (s := z) (C.upper s hs) id
  refine ⟨(Int.fract u,Int.fract v),⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩⟩,?_⟩
  apply h
  apply (C.periods s hs _ _).mpr
  refine ⟨-⌊u⌋,-⌊v⌋,?_⟩
  change T _ - z = _ + _ * a
  rw [he]
  simp only [T, Int.fract]
  push_cast
  ring

variable {C} {D : Patch F} {q : ℂ → X}

theorem constant (hs : s ∈ C.U) (hd : s ∈ D.U)
    (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ω q) (hb : ∀ w, F.π (q w) = (s:Base))
    (hp : ∀ z w, C.fibre s z = C.fibre s w → q z = q w) :
    ∃ a : ℂ, ∀ z t, D.Lifts s q z t → deriv t z = a := by
  obtain ⟨d,hd',he⟩ := D.differential hd hq hb
  have hw (z w) (hz : C.fibre s z = C.fibre s w) : d z = d w := by
    obtain ⟨u,hu⟩ := D.lift_at hd hq hb w
    let r (b : ℂ) := w + (b-z)
    have hr : r z = w := by simp [r]
    have ha : AnalyticAt ℂ r z := analyticAt_const.add (analyticAt_id.sub analyticAt_const)
    have h₁ : D.Lifts s q z (u ∘ r) := by
      refine ⟨hu.1.comp_of_eq ha hr,?_⟩
      have ht : Tendsto r (𝓝 z) (𝓝 w) := by simpa only [hr] using ha.continuousAt.tendsto
      filter_upwards [ht.eventually hu.2] with b heq
      have h₀ := C.change hs hz (b-z)
      rw [add_sub_cancel] at h₀
      exact (hp _ _ h₀).trans heq
    rw [he _ _ h₁, he _ _ hu]
    have hu' : DifferentiableAt ℂ u (r z) := hr ▸ hu.1.differentiableAt
    have hr' : HasDerivAt r 1 z := ((hasDerivAt_id' z).sub_const z).const_add w
    rw [deriv_comp _ hu' ha.differentiableAt, hr'.deriv, hr, mul_one]
  obtain ⟨a,ha⟩ := hd'.exists_const_forall_eq_of_bounded (C.bounded hs hd'.continuous hw)
  exact ⟨a,fun z t h => (he _ _ h).symm.trans (ha z)⟩

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X]

theorem affine (hs : s ∈ C.U) (hd : s ∈ D.U)
    (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ω q) (hb : ∀ w, F.π (q w) = (s:Base))
    (hp : ∀ z w, C.fibre s z = C.fibre s w → q z = q w) :
    ∃ a b : ℂ, ∀ z, q z = D.fibre s (b + a*z) := by
  obtain ⟨a,ha⟩ := constant hs hd hq hb hp
  obtain ⟨u,hu⟩ := D.lift_at hd hq hb 0
  let r (z : ℂ) := u 0 + a*z
  have hr : ContDiff ℂ ω r := contDiff_const.add (contDiff_const.mul contDiff_id)
  have he : q =ᶠ[𝓝 0] D.fibre s ∘ r := by
    obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp hu.nearby
    let d (z : ℂ) := u z - a*z
    have h₁ (z) (hz : z ∈ ball 0 ε) : HasDerivAt d 0 z := by
      have h₂ := (h hz).1.differentiableAt.hasDerivAt.sub ((hasDerivAt_id' z).const_mul a)
      rw [ha z u (h hz), mul_one, sub_self] at h₂
      exact h₂
    filter_upwards [hu.2, ball_mem_nhds (0:ℂ) hε] with v hv hv'
    have h₂ : d v = d 0 := isOpen_ball.is_const_of_deriv_eq_zero isPreconnected_ball
      (fun z hz => (h₁ z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (h₁ z hz).deriv) hv' (mem_ball_self hε)
    simp only [d, mul_zero, sub_zero] at h₂
    exact hv.trans (congrArg (D.fibre s) (sub_eq_iff_eq_add.mp h₂))
  have ht := identity hq ((D.fibre_hol hd).comp hr.contMDiff) he
  exact ⟨a, u 0, fun z => congrFun ht z⟩

theorem change_affine (hs : s ∈ C.U) (hd : s ∈ D.U) (P : Over E F.π) :
    ∃ a b : ℂ, ∀ z, P.e (C.fibre s z) = D.fibre s (b + a*z) :=
  affine hs hd (P.hol.comp (C.fibre_hol hs))
    (fun z => (P.base _).trans (C.base _ hs z)) (fun _ _ he => congrArg P.e he)

end Patch
end Elliptic
end ArchimedeanHeightPairing
