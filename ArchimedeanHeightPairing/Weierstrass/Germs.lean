module

public import ArchimedeanHeightPairing.Weierstrass.Blowup
import Mathlib.Tactic

/-!
# Holomorphic equivalence with the four local hypersurfaces
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Weierstrass

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}

open Hypersurface ArchimedeanHeightPairing.NonHolder.AppendixC.BlowupI2
variable {q : Three}

namespace Kind

variable {k : Kind}


theorem arrow_open (h : arrow n b x.1 x.2.1.rep ≠ 0) :
    ∀ᶠ y in 𝓝 x, arrow n b y.1 y.2.1.rep ≠ 0 := by
  obtain ⟨i,hi⟩ := exists_coord x.2.1
  have hd : ContMDiffAt R (P.prod P) ω Prod.snd x := contMDiffAt_snd
  have hf : ContMDiffAt R 𝓘(ℂ) ω Prod.fst x := contMDiffAt_fst
  have hu := arrow_hol n b hf ((vec_hol hi).comp (f := fun y : Raw => y.2.1) x hd.fst)
  have he : arrow n b x.1 (vec x.2.1 i) ≠ 0 := by
    rw [vec,arrow_smul]
    exact smul_ne_zero (inv_ne_zero hi) h
  filter_upwards [hu.continuousAt.eventually_ne he] with y hy
  intro hn
  apply hy
  change arrow n b y.1 ((y.2.1.rep i)⁻¹ • y.2.1.rep) = 0
  rw [arrow_smul,hn,smul_zero]

theorem open_valid (h : valid n b k x) : ∀ᶠ y in 𝓝 x, valid n b k y := by
  have hd : ContMDiffAt R (P.prod P) ω Prod.snd x := contMDiffAt_snd
  cases k
  · exact (hd.fst.continuousAt.eventually (coord_open h.1)).and (arrow_open h.2)
  · exact (hd.fst.continuousAt.eventually (coord_open h.1)).and (arrow_open h.2)
  · exact (Eventually.of_forall (fun _ => h.1)).and
      ((hd.fst.continuousAt.eventually (coord_open h.2.1)).and
        (hd.snd.continuousAt.eventually (coord_open h.2.2)))
  · exact (Eventually.of_forall (fun _ => h.1)).and
      ((hd.fst.continuousAt.eventually (coord_open h.2.1)).and
        (hd.snd.continuousAt.eventually (coord_open h.2.2)))

theorem project_hol (h : valid n b k x) : ContMDiffAt R 𝓘(ℂ,Three) ω (project k) x := by
  have hd : ContMDiffAt R (P.prod P) ω Prod.snd x := contMDiffAt_snd
  have hs : ContMDiffAt R 𝓘(ℂ) ω Prod.fst x := contMDiffAt_fst
  have hp {i : Fin 3} (hi : x.2.1.rep i ≠ 0) := contMDiffAt_pi_module_iff.mp
    ((vec_hol hi).comp (f := fun y : Raw => y.2.1) x hd.fst)
  have he {i : Fin 3} (hi : x.2.2.rep i ≠ 0) := contMDiffAt_pi_module_iff.mp
    ((vec_hol hi).comp (f := fun y : Raw => y.2.2) x hd.snd)
  cases k
  · exact hs.prodMk_space ((hp h.1 0).prodMk_space (hp h.1 1))
  · exact hs.prodMk_space ((hp h.1 0).prodMk_space (hp h.1 2))
  · exact hs.prodMk_space ((he h.2.2 0).prodMk_space (he h.2.2 1))
  · exact (he h.2.2 2).prodMk_space ((hp h.2.1 0).prodMk_space (he h.2.2 1))

theorem lift_hol (h : valid n b k (lift n b k q)) :
    ContMDiffAt 𝓘(ℂ,Three) R ω (lift n b k) q := by
  have hs : ContMDiffAt 𝓘(ℂ,Three) 𝓘(ℂ) ω Prod.fst q := contDiffAt_fst.contMDiffAt
  have hu : ContMDiffAt 𝓘(ℂ,Three) 𝓘(ℂ) ω (fun y => y.2.1) q :=
    (show ContDiffAt ℂ ω (fun y : Three => y.2.1) q by fun_prop).contMDiffAt
  have hv : ContMDiffAt 𝓘(ℂ,Three) 𝓘(ℂ) ω (fun y => y.2.2) q :=
    (show ContDiffAt ℂ ω (fun y : Three => y.2.2) q by fun_prop).contMDiffAt
  cases k
  · have hp := pair_hol hu hv
    exact hs.prodMk (hp.prodMk (direction_hol hs hp h.2))
  · have hp := line_hol (triple_hol hu (contMDiffAt_const (c := (1:ℂ))) hv) (pole_ne _ _)
    exact hs.prodMk (hp.prodMk (direction_hol hs hp h.2))
  · exact hs.prodMk ((pair_hol (hs.mul hu) (hs.mul hv)).prodMk (pair_hol hu hv))
  · have hn : ![1,q.2.2,q.1] ≠ (0 : Triple) := by intro he; simpa using congrFun he 0
    exact (hs.mul hu).prodMk ((pair_hol hu (hu.mul hv)).prodMk
      (line_hol (triple_hol (contMDiffAt_const (c := (1:ℂ))) hv hs) hn))

theorem germ (hx : x ∈ resolved n b) (h : valid n b k x) :
    Germ R 𝓘(ℂ,Three) (resolved n b) (zeroes (eqn n b k)) x (project k) (lift n b k) := by
  have hv : valid n b k (lift n b k (project k x)) := by rwa [lift_project hx h]
  refine ⟨hx,project_hol h,lift_hol hv,?_,?_⟩
  · filter_upwards [open_valid h] with y hy hy'
    exact ⟨eqn_zero hy' hy,lift_project hy' hy⟩
  filter_upwards [(lift_hol hv).continuousAt.eventually (open_valid hv)] with z hz hz'
  exact ⟨(lift_mem hz).mpr hz',project_lift _ _ _ _⟩

end Kind

end ArchimedeanHeightPairing.Weierstrass
