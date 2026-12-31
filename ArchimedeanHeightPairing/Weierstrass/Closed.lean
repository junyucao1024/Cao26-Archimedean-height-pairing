module

public import ArchimedeanHeightPairing.Weierstrass.Equations
import Mathlib.Tactic

/-!
# Closedness of the strict transform in each trivialization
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


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [TopologicalSpace M]
    [ChartedSpace H M] {z : M}

theorem arrow_hol {a : M → ℂ} {U : M → Triple} (n : ℕ) (b : Fin 2)
    (ha : ContMDiffAt I 𝓘(ℂ) ω a z) (hU : ContMDiffAt I 𝓘(ℂ,Triple) ω U z) :
    ContMDiffAt I 𝓘(ℂ,Triple) ω (fun y => arrow n b (a y) (U y)) z := by
  by_cases h : exceptional n b
  · simp only [arrow,ite_eq_left h]
    exact triple_hol (contMDiffAt_pi_module_iff.mp hU _) (contMDiffAt_pi_module_iff.mp hU _)
      (ha.mul (contMDiffAt_pi_module_iff.mp hU _))
  simpa only [arrow,ite_eq_right h] using hU

theorem direction_hol {a : M → ℂ} {f : M → P2}
    (ha : ContMDiffAt I 𝓘(ℂ) ω a z) (hf : ContMDiffAt I P ω f z)
    (hn : arrow n b (a z) (f z).rep ≠ 0) :
    ContMDiffAt I P ω (fun y => direction n b (a y) (f y)) z := by
  obtain ⟨i,hi⟩ := exists_coord (f z)
  have hu := arrow_hol n b ha ((vec_hol hi).comp z hf)
  have hm : arrow n b (a z) (vec (f z) i) ≠ 0 := by
    rw [vec,arrow_smul]
    exact smul_ne_zero (inv_ne_zero hi) hn
  refine (line_hol hu hm).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually (coord_open hi)] with y h
  change direction n b (a y) (f y) = line (arrow n b (a y)
    (((f y).rep i)⁻¹ • (f y).rep))
  rw [direction,arrow_smul,line_smul (inv_ne_zero h)]

theorem strict_continuous (n : ℕ) (b : Fin 2) :
    Continuous (fun t : ℂ × Triple × Triple => strict n b t.1 t.2.1 t.2.2) := by
  by_cases h : exceptional n b <;> simp only [strict,coeff,h,↓reduceIte] <;>
    by_cases h' : b = 0 <;> simp [W,h',model,opposite,ArchimedeanHeightPairing.Cubic.normal] <;> fun_prop

theorem equations_iff {j : Fin 3} (h : B j = 1) :
    equations n b s A B ↔
      (arrow n b s A j) • B - arrow n b s A = 0 ∧ strict n b s A B = 0 := by
  rw [equations,sub_eq_zero]
  refine and_congr_left' ⟨?_,fun he => ⟨_,he⟩⟩
  rintro ⟨r,hr⟩
  rw [← hr,Pi.smul_apply,smul_eq_mul,h,mul_one]

theorem zero_of_frequent {Y : Type*} [TopologicalSpace Y] [Zero Y] [T1Space Y]
    {f : Raw → Y} (hc : ContinuousAt f x) (hf : ∃ᶠ y in 𝓝 x, f y = 0) : f x = 0 := by
  by_contra h
  exact hf (hc.eventually_ne h)

theorem closed (n : ℕ) (b : Fin 2) : IsClosed (resolved n b) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨i,hi⟩ := exists_coord x.2.1
  obtain ⟨j,hj⟩ := exists_coord x.2.2
  let U := fun y : Raw => vec y.2.1 i
  let V := fun y : Raw => vec y.2.2 j
  let F := fun y : Raw => arrow n b y.1 (U y)
  have hd : ContMDiffAt R (P.prod P) ω Prod.snd x := contMDiffAt_snd
  have hu : ContMDiffAt R 𝓘(ℂ,Triple) ω U x := (vec_hol hi).comp (f := fun y : Raw => y.2.1) x hd.fst
  have hv : ContMDiffAt R 𝓘(ℂ,Triple) ω V x := (vec_hol hj).comp (f := fun y : Raw => y.2.2) x hd.snd
  have hf : ContMDiffAt R 𝓘(ℂ,Triple) ω F x := arrow_hol n b contMDiffAt_fst hu
  have hh : ∃ᶠ y in 𝓝 x, F y j • V y - F y = 0 ∧ strict n b y.1 (U y) (V y) = 0 := by
    have h' := (mem_closure_iff_frequently.mp hx).and_eventually
      ((hd.fst.continuousAt.eventually (coord_open hi)).and
        (hd.snd.continuousAt.eventually (coord_open hj)))
    exact h'.mono fun y hy => (equations_iff (vec_self hy.2.2)).mp
      ((resolved_vec hy.2.1 hy.2.2).mp hy.1)
  refine (resolved_vec hi hj).mpr ((equations_iff (vec_self hj)).mpr ⟨?_,?_⟩)
  · exact zero_of_frequent (((contMDiffAt_pi_module_iff.mp hf j).continuousAt.smul
      hv.continuousAt).sub hf.continuousAt) (hh.mono fun _ h => h.1)
  · have hcomp : ContinuousAt (fun y : Raw => (y.1,U y,V y)) x :=
      continuous_fst.continuousAt.prodMk_nhds (hu.continuousAt.prodMk_nhds hv.continuousAt)
    exact zero_of_frequent ((strict_continuous n b).continuousAt.comp
      (f := fun y : Raw => (y.1,U y,V y)) hcomp) (hh.mono fun _ h => h.2)

end ArchimedeanHeightPairing.Weierstrass
