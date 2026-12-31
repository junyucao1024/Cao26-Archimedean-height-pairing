module

public import ArchimedeanHeightPairing.Kodaira.Charts
import Mathlib.Tactic

/-!
# The nodal cubic and the two crossings on the exceptional conic
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Kodaira

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core
open Elliptic (Base)
open ArchimedeanHeightPairing.Weierstrass

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}

variable {hn : n = 1 ∨ n = 2} {a c' : Base}

variable [ChartedSpace Plane (Surface hn)]
    [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)]
    (H : Induced (Fin 35 → ℂ) Plane (Surface hn))
    (c : (fibration H).Chart (↑(0:ℂ)))

open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic
variable [CompactSpace (Surface hn)]


open Elliptic.Two Hypersurface ArchimedeanHeightPairing.NonHolder.AppendixC.RemarkC2

theorem root :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ r 0 = 0 ∧ ∀ᶠ t in 𝓝 (0:ℂ), r t * (r t + 1) = t := by
  let F := fun q : Plane => q.2 * (q.2+1) - q.1
  have ha : AnalyticAt ℂ F ((0:ℂ),0) := by apply ContDiffAt.analyticAt; unfold F; fun_prop
  have h := hasDerivAt_id' (0:ℂ)
  have hd := ((h.mul (h.add_const 1)).sub_const 0)
  obtain ⟨r,hr,h₀,hp,_⟩ := implicit_value ha hd (by norm_num) (c := 0) (by simp [F])
  exact ⟨r,hr,h₀,hp.mono fun t ht => sub_eq_zero.mp ht⟩

/-- Simultaneous coordinates for the two branches of v²+uv=u³. -/
@[expose] def separate (r : ℂ → ℂ) (q : Plane) :=
  (q.2 - q.1 * r q.1, q.2 + q.1 + q.1 * r q.1)

theorem separate_hol {r : ℂ → ℂ} (h : AnalyticAt ℂ r 0) (hz : r 0 = 0) :
    ContDiffAt ℂ ω (separate r) 0 ∧ jac (separate r) 0 ≠ 0 := by
  have ht : ContDiffAt ℂ ω (fun q : Plane => q.1 * r q.1) 0 :=
    contDiffAt_fst.mul (h.contDiffAt.comp (f := (Prod.fst : Plane → ℂ)) (0:Plane) contDiffAt_fst)
  refine ⟨(contDiffAt_snd.sub ht).prodMk ((contDiffAt_snd.add contDiffAt_fst).add ht),?_⟩
  have hd := h.differentiableAt.hasDerivAt.comp_hasFDerivAt (0:Plane) (hasFDerivAt_fst (𝕜 := ℂ))
  have hm := hasFDerivAt_fst.mul hd
  have hf := (hasFDerivAt_snd.sub hm).prodMk ((hasFDerivAt_snd.add hasFDerivAt_fst).add hm)
  rw [jac,show fderiv ℂ (separate r) 0 = _ from hf.fderiv,Elliptic.Two.det]
  simp [horiz,vert,hz]

@[expose] def factor (q : Three) := 2 - q.2.1 - 6*q.1^5 + q.1^11

theorem first : RawNode 1 (strict 1 0) := by
  obtain ⟨r,hr,h₀,he⟩ := root
  obtain ⟨ha,hj⟩ := separate_hol hr h₀
  have hv : Kind.valid 1 0 .ordinary (strict 1 0) :=
    ⟨pair_last _ _,by simp [arrow,exceptional,Projectivization.rep_ne_zero]⟩
  have hp : Kind.project .ordinary (strict 1 0) = (0,0,0) := by
    simp [Kind.project,strict,nodal,abscissa,pair_vec]
  have hd : partialAt (Kind.eqn 1 0 .ordinary) 0 (Kind.project .ordinary (strict 1 0)) ≠ 0 := by
    rw [hp,Kind.eqn,affine_one]
    change deriv (fun z => remarkC2AffineEquation z 0 0) 0 ≠ 0
    rw [remarkC2_deriv_s_origin]
    norm_num
  refine raw_of_chart (strict_mem (Or.inl rfl) 0) hv hd (by rw [hp]; rfl) ha
    (by simp [separate]) hj (U := fun q => (factor q)⁻¹) ?_ ?_ ?_
  · rw [hp]
    exact ContDiffAt.inv (by unfold factor; fun_prop) (by norm_num [factor])
  · rw [hp]; norm_num [factor]
  rw [hp]
  have hne : ∀ᶠ q in 𝓝 ((0:ℂ), (0:ℂ), (0:ℂ)), factor q ≠ 0 :=
    (show Continuous factor by unfold factor; fun_prop).continuousAt.eventually_ne
      (by norm_num [factor])
  have hc : ContinuousAt (fun q : Three => q.2.1) (0,0,0) := by fun_prop
  filter_upwards [hne,hc.eventually he] with q hq hq' h
  obtain ⟨s,u,v⟩ := q
  rw [Kind.eqn,affine_one] at h
  change remarkC2AffineEquation s u v = 0 at h
  change r u * (r u + 1) = u at hq'
  change s = (v - u*r u) * (v+u+u*r u) * (factor (s,u,v))⁻¹
  rw [←div_eq_mul_inv,eq_div_iff hq]
  unfold remarkC2AffineEquation at h
  simp only [factor]
  linear_combination -h + u^2 * hq'

theorem second (ht : t = 0 ∨ t = -1) : RawNode 2 (strict 2 t) := by
  have hv : Kind.valid 2 0 .alongX (strict 2 t) :=
    ⟨⟨rfl,rfl⟩,pair_last _ _,ray_first t⟩
  have hp : Kind.project .alongX (strict 2 t) = (0,0,t) := by
    rcases ht with rfl|rfl <;> simp [Kind.project,strict,nodal,abscissa,pair_vec]
  have hd : partialAt (Kind.eqn 2 0 .alongX) 2 (Kind.project .alongX (strict 2 t)) ≠ 0 := by
    rw [hp,Kind.exceptional_x]
    rcases ht with rfl|rfl <;> norm_num
  have hj : jac id 0 ≠ 0 := by rw [jac,fderiv_id,Elliptic.Two.det]; simp [horiz,vert]
  refine raw_of_chart (strict_mem (Or.inr rfl) t) hv hd (by rw [hp]; rfl)
    contDiffAt_id rfl hj (U := fun _ => 1) contDiffAt_const one_ne_zero ?_
  exact Eventually.of_forall fun q _ => (mul_one (q.1*q.2.1)).symm

theorem node_of_end (hn : n = 1 ∨ n = 2) {i : Fin n} (h : ends i a) :
    RawNode n (branch i a) := by
  rcases hn with rfl|rfl
  · fin_cases i
    change a = (↑(0:ℂ)) ∨ a = (↑(-1:ℂ)) at h
    change RawNode 1 (main 1 a)
    rw [show main 1 a = main 1 (↑(0:ℂ)) from main_equiv.mpr (.inr ⟨h,.inl rfl⟩)]
    exact first
  fin_cases i
  · change a = (↑(0:ℂ)) ∨ a = (↑(-1:ℂ)) at h
    rcases h with rfl|rfl
    · exact second (t := 0) (Or.inl rfl)
    exact second (t := -1) (Or.inr rfl)
  change a = (↑(0:ℂ)) ∨ a = OnePoint.infty at h
  change RawNode 2 (exc a)
  rcases h with rfl|rfl
  · rw [←at_minus]; exact second (t := -1) (Or.inr rfl)
  rw [←at_zero]
  exact second (t := 0) (Or.inl rfl)

theorem crossing {i : Fin n} (h : ends i a) : Crossing c.family.π (curve H c i a) :=
  Double.crossing ((node_of_end hn h).descend H (included hn i a))

end ArchimedeanHeightPairing.Kodaira
