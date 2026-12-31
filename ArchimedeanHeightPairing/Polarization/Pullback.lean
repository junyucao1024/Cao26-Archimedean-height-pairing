module

public import ArchimedeanHeightPairing.Polarization.Metric
import Mathlib.Tactic

/-!
# Pullbacks by holomorphic projective immersions
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Polarization

open Projectivization

abbrev V (n : ℕ) := Fin (n+1) → ℂ
abbrev CP (n : ℕ) := ℙ ℂ (V n)

variable {n : ℕ}

@[expose] def hilb (n : ℕ) : V n ≃L[ℂ] EuclideanSpace ℂ (Fin (n+1)) :=
  (EuclideanSpace.equiv _ _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {p : E → CP n} {u w : E → V n}


/-- A germ of nonzero homogeneous coordinates of a map. -/
@[expose] def Represents {M : Type*} [TopologicalSpace M]
    (f : M → CP n) (F : M → V n) (a : M) : Prop :=
  ∀ᶠ y in 𝓝 a, ∃ hy : F y ≠ 0, f y = mk ℂ (F y) hy

theorem hilb_ne {u : V n} (hu : u ≠ 0) : hilb n u ≠ 0 :=
  (hilb n).map_ne_zero_iff.mpr hu

theorem smooth (hu : ContDiffAt ℂ ω u x) (hn : u x ≠ 0) :
    ContDiffAt ℝ ∞ (fs ∘ (hilb n ∘ u)) x :=
  (fs_smooth (hilb_ne hn)).comp x
    (((hilb n).contDiff.contDiffAt.comp x hu).of_le (by simp) |>.restrict_scalars ℝ)

theorem change_lift (hu : ContDiffAt ℂ ω u x) (hw : ContDiffAt ℂ ω w x)
    (eu : Represents p u x) (ew : Represents p w x) :
    ∃ c : E → ℂ, AnalyticAt ℂ c x ∧ c x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, c y • u y = w y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp eu.self_of_nhds.1
  change u x i ≠ 0 at hi
  let c := fun y => w y i / u y i
  have ha : AnalyticAt ℂ c x :=
    ((contDiffAt_pi.mp hw i).analyticAt.div (contDiffAt_pi.mp hu i).analyticAt hi)
  have he : ∀ᶠ y in 𝓝 x, c y • u y = w y := by
    filter_upwards [eu,ew,(contDiffAt_pi.mp hu i).continuousAt.eventually_ne hi]
      with y ⟨un,f⟩ ⟨wn,g⟩ hn
    obtain ⟨a,ha'⟩ := (mk_eq_mk_iff' ℂ _ _ wn un).mp (g.symm.trans f)
    have hc : c y = a := by
      rw [show c y = w y i / u y i from rfl,←ha',Pi.smul_apply,smul_eq_mul,
        mul_div_cancel_right₀ _ hn]
    rw [hc,ha']
  refine ⟨c,ha,fun h => ew.self_of_nhds.1 ?_,he⟩
  rw [←he.self_of_nhds,h,zero_smul]

theorem agree (hu : ContDiffAt ℂ ω u x) (hw : ContDiffAt ℂ ω w x)
    (eu : Represents p u x) (ew : Represents p w x) (v : E) :
    levi (fs ∘ (hilb n ∘ u)) x v = levi (fs ∘ (hilb n ∘ w)) x v := by
  obtain ⟨c,ha,hn,he⟩ := change_lift hu hw eu ew
  let L := fun y => Real.log ‖c y‖
  have hd : ContDiffAt ℝ 2 L x :=
    (((show ContDiffAt ℂ 2 c x from ha.contDiffAt).restrict_scalars ℝ).norm ℝ hn).log
      (norm_ne_zero_iff.mpr hn)
  have eq : fs ∘ (hilb n ∘ w) =ᶠ[𝓝 x] (fs ∘ (hilb n ∘ u)) + (L + L) := by
    filter_upwards [eu,he,ha.continuousAt.eventually_ne hn] with y hy ey cy
    simp only [Pi.add_apply,Function.comp_apply,←ey,map_smul,fs_scale (hilb_ne hy.1) cy,L]
  rw [levi_congr eq,levi_add ((smooth hu eu.self_of_nhds.1).of_le (by simp)) (show ContDiffAt ℝ 2 (L + L) x from hd.add hd),
    levi_add hd hd,show levi L x v = 0 from levi_log_norm ha hn v,zero_add,add_zero]

theorem positive (hu : ContDiffAt ℂ ω u x) (eu : Represents p u x)
    (hp : Function.Injective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,Fin n → ℂ) p x))
    {v : E} (hv : v ≠ 0) : 0 < levi (fs ∘ (hilb n ∘ u)) x v := by
  have hc : ContDiffAt ℂ 2 (hilb n ∘ u) x :=
    (hilb n).contDiff.contDiffAt.comp x (hu.of_le (by simp))
  have hn := hilb_ne eu.self_of_nhds.1
  rw [levi_comp (f := hilb n ∘ u) ((fs_smooth hn).of_le (by simp)) hc]
  refine fs_positive hn fun h => hv ?_
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
  rw [fderiv_comp _ (hilb n).differentiable.differentiableAt
      (hu.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
      (hilb n).hasFDerivAt.fderiv] at ha
  have hm : fderiv ℂ u x v ∈ Submodule.span ℂ {u x} := by
    refine Submodule.mem_span_singleton.mpr ⟨a,(hilb n).injective ?_⟩
    rw [map_smul]
    exact ha
  have hk := ker_mfderiv_of_eventually_eq_mk
    (hu.contMDiffAt.mdifferentiableAt (by simp)) eu
  rw [LinearMap.ker_eq_bot.mpr hp] at hk
  have ht : v ∈ (⊥ : Submodule ℂ (TangentSpace 𝓘(ℂ,E) x)) := by
    rw [hk,mfderiv_eq_fderiv]
    exact hm
  exact ht

end ArchimedeanHeightPairing.Polarization
