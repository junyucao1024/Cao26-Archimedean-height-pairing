module

public import ArchimedeanHeightPairing.Plumbing.Action
public import ArchimedeanHeightPairing.Symplectic.Action
import Mathlib.Tactic

/-!
# Integrating a constant relative differential on a connected chart
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis
open scoped Topology ContDiff Manifold Classical

namespace ArchimedeanHeightPairing.Plumbing
open Elliptic

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold 𝓘(ℂ,Plane) ω X] [T2Space X]
    {F : Surface Plane X} {C : Patch F} {x y : X} {s z w a b : ℂ}
    {S : Symplectic Plane X}

open Two

omit [T2Space X] [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem lift (hc : s ∈ C.U) {p : Plane → X}
    (hp : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p (s,z))
    (hb : ∀ᶠ v in 𝓝 (s,z), F.π (p v) = ↑v.1) :
    ∃ u : Plane → ℂ, AnalyticAt ℂ u (s,z) ∧
      ∀ᶠ v in 𝓝 (s,z), p v = C.p (v.1,u v) := by
  obtain ⟨w,hw⟩ := C.onto _ hc _ hb.self_of_nhds
  obtain ⟨q,hq,hl,hi⟩ := C.localInverse s hc w
  rw [hw] at hq hi
  have h := (hq.comp (s,z) hp).contDiffAt
  refine ⟨Prod.snd ∘ q ∘ p,(contDiffAt_snd.comp _ h).analyticAt,?_⟩
  have hx : (q (p (s,z))).1 ∈ C.U := by
    rw [←hw,show q (C.p (s,w)) = (s,w) from hl.eq_of_nhds]
    exact hc
  filter_upwards [hb,hp.continuousAt.eventually hi,h.continuousAt.fst.eventually
    (C.isOpen.eventually_mem hx)] with v hv he hu
  change C.p (q (p v)) = p v at he
  change (q (p v)).1 ∈ C.U at hu
  have hd : (q (p v)).1 = v.1 := by
    apply OnePoint.coe_injective
    rw [←hv,← C.base _ hu (q (p v)).2]
    exact congrArg F.π he
  simp only [Function.comp_apply,←hd,Prod.mk.eta,he]

omit [T2Space X] [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem vertical {u : Plane → ℂ} (hu : AnalyticAt ℂ u (s,z)) :
    jac (fun p : Plane => (p.1,u p)) (s,z) = deriv (u ∘ Prod.mk s) z := by
  have h := hu.differentiableAt.hasFDerivAt
  rw [jac,(hasFDerivAt_fst.prodMk h).fderiv,Two.det,
    (h.comp z (hasFDerivAt_prodMk_right s z)).hasDerivAt.deriv]
  simp [horiz,vert]

omit [T2Space X] in
theorem jac_lift (S : Symplectic Plane X) (hc : s ∈ C.U)
    {p : Plane → X} {u : Plane → ℂ} (hu : AnalyticAt ℂ u (s,z))
    (he : ∀ᶠ v in 𝓝 (s,z), p v = C.p (v.1,u v)) :
    S.jac p (s,z) = S.first C s * deriv (fun t => u (s,t)) z := by
  let g : Plane → Plane := fun v => (v.1,u v)
  have h : p =ᶠ[𝓝 (s,z)] C.p ∘ g := he
  rw [S.congr h,S.compose (differentiableAt_fst.prodMk hu.differentiableAt)
    (C.hol s hc _),vertical hu]
  exact congrArg (· * _) (S.constant hc _)

theorem locally_constant {Y Z : Type*} [TopologicalSpace Y] {U : Set Y}
    (hU : IsPreconnected U) {f : Y → Z}
    (hf : ∀ z ∈ U, ∀ᶠ w in 𝓝 z, f w = f z) {v w : Y} (hv : v ∈ U) (hw : w ∈ U) :
    f w = f v :=
  hU.induction₂' (fun a b => f b = f a)
    (fun t ht => ((hf t ht).filter_mono nhdsWithin_le_nhds).mono fun _ h => ⟨h,h.symm⟩)
    (fun _ _ _ _ _ _ h h' => h'.trans h) hv hw

/-- Integrating a constant multiple of the fibre coordinate. -/
theorem translate {U : Set ℂ} (hU : IsOpen U) (hU' : IsPreconnected U) (g : Good F s)
    {p : Plane → X} (hp : ∀ v ∈ U, ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p (s,v))
    (hb : ∀ v ∈ U, ∀ᶠ t in 𝓝 (s,v), F.π (p t) = ↑t.1)
    (hk : ∀ v ∈ U, S.jac p (s,v) = a) (hz : z ∈ U) (hw : w ∈ U) :
    move S F s (a * (w-z)) (p (s,z)) = p (s,w) := by
  obtain ⟨C,hc⟩ := g
  have hg : Good F s := ⟨C,hc⟩
  let f := fun v => move S F s (-(a*v)) (p (s,v))
  have h : ∀ v ∈ U, ∀ᶠ t in 𝓝 v, f t = f v := by
    intro v hv
    obtain ⟨u,hu,he⟩ := lift hc (hp v hv) (hb v hv)
    have he' : ∀ᶠ t in 𝓝 v, t ∈ U ∧ AnalyticAt ℂ u (s,t) ∧
        ∀ᶠ y in 𝓝 (s,t), p y = C.p (y.1,u y) :=
      (hU.eventually_mem hv).and ((continuousAt_const.prodMk_nhds continuousAt_id).eventually
        (hu.eventually_analyticAt.and (eventually_eventually_nhds.mpr he)))
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp he'
    let l := fun t => u (s,t) + -(a*t) / S.first C s
    have hl (t : ℂ) (ht : t ∈ ball v r) : HasDerivAt l 0 t := by
      obtain ⟨ht',ha,hq⟩ := hr' ht
      have h₁ : DifferentiableAt ℂ (fun t => u (s,t)) t :=
        ha.differentiableAt.comp _ (hasFDerivAt_prodMk_right s t).differentiableAt
      have h₂ := (jac_lift S hc ha hq).symm.trans (hk _ ht')
      have h₃ := h₁.hasDerivAt.add (((hasDerivAt_id' t).const_mul a).neg.div_const (S.first C s))
      have hd : a / S.first C s = deriv (fun t => u (s,t)) t := by
        rw [←h₂,mul_div_cancel_left₀ _ (S.first_ne hc)]
      rw [mul_one,neg_div,hd,add_neg_cancel] at h₃
      exact h₃
    have h₁ (t : ℂ) (ht : t ∈ ball v r) : f t = C.fibre s (l t) := by
      dsimp only [f]
      rw [(hr' ht).2.2.self_of_nhds]
      exact move_fibre S hc _ _
    filter_upwards [ball_mem_nhds v hr] with t ht
    have h₀ := mem_ball_self (x := v) hr
    rw [h₁ t ht,h₁ v h₀,isOpen_ball.is_const_of_deriv_eq_zero (convex_ball v r).isPreconnected
      (fun x hx => (hl x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hl x hx).deriv) ht h₀]
  have he := congrArg (move S F s (a*w)) (locally_constant hU' h hz hw)
  dsimp [f] at he
  rwa [hg.add S (hb _ hw).self_of_nhds,hg.add S (hb _ hz).self_of_nhds,neg_add_cancel,
    hg.zero S (hb _ hw).self_of_nhds,neg_add_eq_sub,←mul_sub,eq_comm] at he

end ArchimedeanHeightPairing.Plumbing
