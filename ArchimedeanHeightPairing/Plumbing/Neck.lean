module

public import ArchimedeanHeightPairing.Plumbing.Coordinate
import Mathlib.Tactic

/-!
# The annular action in an ordinary double point chart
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

open Complex Two

variable {r : ℝ}

/-- The open annulus in the local model xy = s. -/
@[expose] def Band (s : ℂ) (r : ℝ) (z : ℂ) := z ≠ 0 ∧ ‖z‖ < r ∧ ‖s/z‖ < r

theorem Band.mem {z : ℂ} (h : Band s r z) : (z,s/z) ∈ ball (0:Plane) r := by
  rw [mem_ball_zero_iff,Prod.norm_def]
  exact max_lt h.2.1 h.2.2

theorem Band.log (h : Band s r z) : Complex.log z ∈ strip s r := by
  change ‖unwind _‖ < _
  rw [unwind_log _ h.1]
  exact mem_ball_zero_iff.mp h.mem

/-- The sign gives the relative differential A(s) dx/x on xy = s. -/
structure Neck (S : Symplectic Plane X) (F : Surface Plane X) (x : X) where
  p : Plane → X
  A : ℂ → ℂ
  r : ℝ
  pos : 0 < r
  center : p 0 = x
  analytic : AnalyticAt ℂ A 0
  nz : A 0 ≠ 0
  inj : InjOn p (ball 0 r)
  iso : ∀ v ∈ ball (0:Plane) r, IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p v
  base : ∀ v ∈ ball (0:Plane) r, F.π (p v) = ↑(v.1 * v.2)
  volume : ∀ v ∈ ball (0:Plane) r, S.jac p v = - A (v.1 * v.2)

namespace Neck

omit [T2Space X] in
theorem exists_of_chart (S : Symplectic Plane X) {p : Plane → X}
    (hp : IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p 0)
    (hb : ∀ᶠ v in 𝓝 (0:Plane), F.π (p v) = ↑(v.1 * v.2)) :
    Nonempty (Neck S F (p 0)) := by
  obtain ⟨A,ρ,hA,h₀,hρ,hρ',hn,hm,h⟩ := normal (S.analytic hp.contMDiffAt) (jac_ne S hp)
  obtain ⟨q,hq,hq',he⟩ := reparam (A := A) (B := fun v => v.1*v.2) hp hb hρ hρ' hn hm h
  obtain ⟨U,hU,hi⟩ := hq'.exists_mem_nhds_injOn
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    ((eventually_mem_set.mpr hU).and (hq'.eventually.and he))
  exact ⟨q,-A,r,hr,hq,hA.neg,neg_ne_zero.mpr (h₀.trans_ne (jac_ne S hp)),
    hi.mono (fun _ hv => (hr' hv).1),fun _ hv => (hr' hv).2.1,
    fun _ hv => (hr' hv).2.2.1,fun _ hv => by rw [(hr' hv).2.2.2,Pi.neg_apply,neg_neg]⟩

variable (N : Neck S F x)

omit [T2Space X] [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem smooth (hz : Band s N.r z) : F.π (N.p (z,s/z)) = ↑s := by
  rw [N.base _ hz.mem,mul_div_cancel₀ _ hz.1]

theorem transport (hs : s ≠ 0) (g : Good F s) (hz : Band s N.r z) {u : ℂ}
    (hu : exp u * z = w) (hw : Band s N.r w) :
    move S F s (N.A s * u) (N.p (z,s/z)) = N.p (w,s/w) := by
  have H (t : ℂ) (ht : t ∈ strip s N.r) : unwind (s,t) ∈ ball (0:Plane) N.r :=
    mem_ball_zero_iff.mpr ht
  have hh (t : ℂ) (ht : t ∈ strip s N.r) :=
    (N.iso _ (H t ht)).contMDiffAt.comp (s,t) (unwind_hol _).contMDiffAt
  have hb (t : ℂ) (ht : t ∈ strip s N.r) :
      ∀ᶠ v in 𝓝 (s,t), F.π ((N.p ∘ unwind) v) = ↑v.1 := by
    filter_upwards [(unwind_hol _).continuousAt.eventually (isOpen_ball.eventually_mem (H t ht))]
      with v hv
    rw [Function.comp_apply,N.base _ hv,unwind_mul]
  have hj (t : ℂ) (ht : t ∈ strip s N.r) : S.jac (N.p ∘ unwind) (s,t) = N.A s := by
    rw [S.compose ((unwind_hol _).differentiableAt (by simp)) (N.iso _ (H t ht)).contMDiffAt,
      N.volume _ (H t ht),unwind_mul,unwind_jac]
    ring
  have he : unwind (s,u + log z) = (w,s/w) := by
    simp only [unwind,exp_neg,exp_add,exp_log hz.1,hu,div_eq_mul_inv]
  have ht' : u + log z ∈ strip s N.r := by
    change ‖unwind _‖ < _
    rw [he]
    exact mem_ball_zero_iff.mp hw.mem
  simpa only [add_sub_cancel_right,Function.comp_apply,he,unwind_log _ hz.1] using
    (translate (strip_open _ _) (strip_convex hs N.pos).isPreconnected g hh hb hj hz.log ht')

end Neck

end ArchimedeanHeightPairing.Plumbing
