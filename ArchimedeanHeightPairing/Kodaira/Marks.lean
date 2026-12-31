module

public import ArchimedeanHeightPairing.Kodaira.Sections
import Mathlib.Tactic

/-!
# Compatibility of the marked sections with the rational and Tate coordinates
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

open Shift Sign
variable {T : Over Plane (fibration H).π}


variable (M : Marked n) {z : ℂ}

@[expose] def mainIndex (hn : n = 1 ∨ n = 2) : Fin n := ⟨0,by omega⟩

theorem identity (hs : s ∈ openDisk M.ε) :
    ((lifting H).cusp M).p (s,1) = σ H (zeroSection H) ↑s := by
  have hh := M.suitable hs
  have hb : Band (M.Q s) 1 := ⟨hh.small,one_ne_zero,by simpa using hh.small,
    by simpa using hh.small⟩
  rw [Lifting.cusp_apply]
  change up hn 0 s (uniform n s (M.Q s) (M.D s) 1) = up hn 0 s origin
  rw [hh.band hb,triple_origin _ _ hh.matching.nz]

theorem marked (hs : s ∈ openDisk M.ε) :
    ((lifting H).cusp M).p (s,M.μ s) = σ H (markedSection H) ↑s := by
  obtain ⟨hb,hb',hx,hy⟩ := M.sectionData _ hs
  rw [affine_section]
  rw [Lifting.cusp_apply]
  change up hn 0 s (uniform n s (M.Q s) (M.D s) (M.μ s)) = _
  rw [(M.suitable hs).band hb,triple_pair _ _ _ hb',Marked.Q,hx,hy]

theorem main_central (hn : n = 1 ∨ n = 2) (z : ℂ) :
    (branch (mainIndex hn) (relabel (mainIndex hn) (↑z))).2.1 = central z := by
  change (main n (move (-1) ↑z)).2.1 = central z
  by_cases h : z = 1
  · rw [h,central_one,move,ite_eq_right (by simp),Sphere.invChart_coe,inv_one,
      add_neg_cancel,base_infty]
    rfl
  have hm : 1 + (-1:ℂ)*z ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr (Ne.symm h)
  rw [move_finite hm,central_pair h]
  change nodal (z/(1 + -1*z)) = _
  rw [nodal,pair_inj]
  have ht := sub_ne_zero.mpr (Ne.symm h)
  simp only [neg_one_mul,←sub_eq_add_neg,abscissa]
  constructor <;> field_simp <;> ring

theorem center (hz : z ≠ 0) :
    ((lifting H).cusp M).p (0,z) = (lineMap H c (mainIndex hn) ↑z).val := by
  let i := mainIndex hn
  let a := relabel i ↑z
  let y := branch i a
  have hy : y = (0,central z,y.2.2) :=
    Prod.ext (branch_base i a) (Prod.ext (main_central hn z) rfl)
  have hp : ((0:ℂ),central z,y.2.2) ∈ resolved n 0 := hy ▸ branch_mem hn i a
  have hs : Smooth (W n 0 0) (central z) := central_smooth (by omega) hz
  rw [Lifting.cusp_apply]
  change up hn 0 0 (uniform n 0 (M.Q 0) (M.D 0) z) = mark hn i a
  rw [(M.suitable (zero_mem_openDisk M.pos)).center M.zero,up_point hn hp hs]
  exact (data hn).point_inj.mpr hy.symm

theorem central_action (hT : (lifting H).Translation T) (hz : z ≠ 0) :
    T.e (lineMap H c (mainIndex hn) ↑z).val = (lineMap H c (mainIndex hn) ↑(2*z)).val := by
  obtain ⟨M⟩ := Marked.exists_marked hn
  let A := (lifting H).cusp M
  have h₀ := zero_mem_openDisk M.pos
  have hu := M.multiplier.2 _ h₀
  have hμ : ContinuousAt M.μ 0 := M.multiplier.1.continuousOn.continuousAt (isOpen_ball.mem_nhds h₀)
  have hp : ContinuousAt (fun s => T.e (A.p (s,z))) 0 :=
    T.e.continuous.continuousAt.comp ((A.localIso _ h₀ _ hz).contMDiffAt.continuousAt.comp
      (f := fun s => (s,z)) (continuousAt_id.prodMk continuousAt_const))
  have hq : ContinuousAt (fun s => A.p (s,M.μ s*z)) 0 :=
    (A.localIso _ h₀ _ (mul_ne_zero hu hz)).contMDiffAt.continuousAt.comp
      (f := fun s => (s,M.μ s*z)) (continuousAt_id.prodMk (hμ.mul continuousAt_const))
  have he : T.e (A.p (0,z)) = A.p (0,M.μ 0*z) := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (hp.continuousWithinAt (s := {0}ᶜ)) (hq.continuousWithinAt (s := {0}ᶜ))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds h₀)] with s hs hs'
    exact (lifting H).action M hT ⟨hs',hs⟩ hz
  rw [M.origin] at he
  rw [←center H c M hz,←center H c M (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hz)]
  exact he

end ArchimedeanHeightPairing.Kodaira
