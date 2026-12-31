module

public import ArchimedeanHeightPairing.K3.Section
import Mathlib.Tactic

/-!
# A multiplicative fibre and a section rule out holomorphic one-forms
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.K3

open Elliptic Two

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]


open ArchimedeanHeightPairing.NonHolder.Core

variable {F : Surface E X} {P : Over E F.π} {n m : ℕ} {ε : ℝ} {μ ψ : ℂ → ℂ}

theorem varying_patch (M : SemiFlat.Motion P n m ε μ ψ) :
    ∃ C : Patch F, ∃ z ∈ C.U, deriv C.τ z ≠ 0 := by
  let s : ℂ := (ε/2:ℝ)
  have hs : s ∈ puncturedDisk ε := by
    rw [mem_puncturedDisk,Complex.norm_real,Real.norm_of_nonneg (half_pos M.pos).le]
    exact ⟨half_lt_self M.pos,Complex.ofReal_ne_zero.mpr (half_pos M.pos).ne'⟩
  obtain ⟨C,t,hc,_,he⟩ := M.localModel _ hs
  refine ⟨C,?_⟩
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (C.isOpen.mem_nhds hc)
  have ht : C.τ =ᶠ[𝓝 s] fun _ => C.τ s := by
    filter_upwards [ball_mem_nhds s hr] with y hy
    exact isOpen_ball.is_const_of_deriv_eq_zero isPreconnected_ball
      (fun w hw => (C.analytic _ (hr' hw)).differentiableAt.differentiableWithinAt)
      (fun w hw => h _ (hr' hw)) hy (mem_ball_self hr)
  let Q := fun z => z^n * ψ z
  have hq : AnalyticOnNhd ℂ Q (openDisk ε) :=
    ((differentiableOn_id.pow n).mul M.unit.1).analyticOnNhd isOpen_ball
  have hq' : Q =ᶠ[𝓝 s] fun _ => Complex.exp (2 * Real.pi * Complex.I * C.τ s) := by
    filter_upwards [ht,he] with y hy hy'
    exact hy'.1.trans (by rw [hy])
  have hz := hq.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_ball hs.1 hq' (zero_mem_openDisk M.pos)
  exact Complex.exp_ne_zero _ (hz.symm.trans (by simp [Q,zero_pow (Nat.ne_of_gt M.order)]))

theorem vanishing [PreconnectedSpace X] (S : Symplectic E X) (L : Section F)
    (M : SemiFlat.Motion P n m ε μ ψ) (A : Differential E X) (a : X) : A.Vanishes a := by
  obtain ⟨C,z,hz,hd⟩ := varying_patch M
  exact A.zero L S hz hd a

end ArchimedeanHeightPairing.K3

namespace ArchimedeanHeightPairing.Weierstrass

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve

variable {n : ℕ} {hn : n = 1 ∨ n = 2}

theorem zero_overlap (hn : n = 1 ∨ n = 2) (s : ℂ) (hs : s ≠ 0) :
    up hn 1 s⁻¹ origin = up hn 0 s origin := by
  let x : Raw := (s,origin,direction n 0 s origin)
  have hx : x ∈ (data hn).patch 0 :=
    (graph (smooth_away (smooth_origin (W n 0 s)))).mpr ⟨on_origin _,rfl⟩
  have h := (data hn).point_change one_ne_zero hs hx
  let e := act (secondWeight n) s⁻¹ (direction n 0 s origin)
  have he : Scroll.change n x = (s⁻¹,origin,e) := by
    simp only [Scroll.change,x,e,Shift.act_origin (inv_ne_zero hs)]
  have hy : (s⁻¹,origin,e) ∈ resolved n 1 := he ▸ (data hn).overlap one_ne_zero hs hx
  rw [up_point hn hy (smooth_origin _),up_eq hn (smooth_origin (W n 0 s))]
  exact Subtype.ext ((congrArg (Scroll.chart n 1) he.symm).trans (congrArg Subtype.val h))

variable [ChartedSpace Plane (Surface hn)] [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)]
    (H : Induced (Fin 35 → ℂ) Plane (Surface hn))

@[expose] def zeroSection : K3.Section (fibration H) where
  σ := fun s => up hn 0 s origin
  σ' := fun w => up hn 1 w origin
  finite := fun _ => up_hol H contMDiffAt_id contMDiffAt_const
    (Eventually.of_forall fun _ => smooth_origin _)
  infinity := fun _ => up_hol H contMDiffAt_id contMDiffAt_const
    (Eventually.of_forall fun _ => smooth_origin _)
  change := zero_overlap hn
  base := fun s => base_up hn (smooth_origin (W n 0 s))

include H in
theorem no_differential (A : K3.Differential Plane (Surface hn)) (a : Surface hn) :
    A.Vanishes a := by
  let : ConnectedSpace (Surface hn) := total_connected H
  obtain ⟨S⟩ := volume H
  obtain ⟨T⟩ := Marked.exists_marked hn
  obtain ⟨P,hP⟩ := Shift.automorphism H
  obtain ⟨_,_,M⟩ := (lifting H).motion T hP
  exact K3.vanishing S (zeroSection H) M A a

end ArchimedeanHeightPairing.Weierstrass
