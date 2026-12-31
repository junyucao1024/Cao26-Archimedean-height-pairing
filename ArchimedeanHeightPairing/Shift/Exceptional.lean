module

public import ArchimedeanHeightPairing.Shift.Secant
import Mathlib.Tactic

/-!
# Holomorphic lifting through the exceptional conic
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Shift

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.Weierstrass

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}


variable {hn : n = 1 ∨ n = 2} {δ : Sign}

namespace Sign


/-- Image in the scroll in the homogeneous direction coordinates `A` and radial
coordinate `r`. There is no division by `r` in this expression. -/
@[expose] def image (δ : Sign) (q : ℂ × Triple) :=
  let B := δ.output q.1 q.2
  embed 2 0 (q.1*q.2 2) (pair (q.1*B 0) (q.1*B 1)) (line B)

theorem output_hol (δ : Sign) (A : Triple) :
    ContDiffAt ℂ ω (fun q : ℂ × Triple => δ.output q.1 q.2) (0,A) := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [output,chord,tilt] <;> fun_prop (disch := norm_num)

theorem image_hol (δ : Sign) (hA : A ≠ 0) :
    ContMDiffAt 𝓘(ℂ,ℂ × Triple) J ω δ.image (0,A) := by
  have hg := contMDiffAt_pi_module_iff.mp (δ.output_hol A).contMDiffAt
  have hr : ContMDiffAt 𝓘(ℂ,ℂ × Triple) 𝓘(ℂ) ω Prod.fst ((0:ℂ),A) := contDiffAt_fst.contMDiffAt
  have hh : ContDiffAt ℂ ω (fun q : ℂ × Triple => q.1*q.2 2) (0,A) := by fun_prop
  exact embed_hol 2 0 hh.contMDiffAt (pair_hol (hr.mul (hg 0)) (hr.mul (hg 1)))
    (line_hol (δ.output_hol A).contMDiffAt (δ.output_ne hA))

theorem image_eq {r : ℂ} (h : 2-r*A 0 ≠ 0) (hr : r*A 2 ≠ 0)
    {a c : (model 2 (r*A 2)).toAffine.Point}
    (ha : point a = δ.sectionPoint 0 (r*A 2)) (hc : point c = pair (r*A 0) (r*A 1)) :
    δ.image (r,A) = embed 2 0 (r*A 2) (point (a+c))
      (direction 2 0 (r*A 2) (point (a+c))) := by
  have he := δ.secant h ha hc
  rw [he,direction_output _ (left_ne_zero_of_mul hr)]
  rfl

variable {i : Fin 3}

@[expose] def radial (i : Fin 3) (x : Raw) : ℂ :=
  arrow 2 0 x.1 (vec x.2.1 2) i

theorem radial_eq (hx : x ∈ resolved 2 0) (hp : x.2.1.rep 2 ≠ 0)
    (hi : x.2.2.rep i ≠ 0) :
    x.1 = radial i x * vec x.2.2 i 2 ∧
    x.2.1 = pair (radial i x * vec x.2.2 i 0) (radial i x * vec x.2.2 i 1) := by
  have h := (equations_iff (vec_self hi)).mp ((resolved_vec hp hi).mp hx)
  have hr : radial i x • vec x.2.2 i = arrow 2 0 x.1 (vec x.2.1 2) := sub_eq_zero.mp h.1
  have h₀ : radial i x * vec x.2.2 i 0 = vec x.2.1 2 0 := by
    simpa [arrow,exceptional] using congrFun hr 0
  have h₁ : radial i x * vec x.2.2 i 1 = vec x.2.1 2 1 := by
    simpa [arrow,exceptional] using congrFun hr 1
  exact ⟨by simpa [arrow,exceptional,vec_self hp] using (congrFun hr 2).symm,
    by rw [h₀,h₁,pair_of_last hp]⟩

theorem image_agrees {z : Scroll.Space} (hx : x ∈ resolved 2 0) (hp : x.2.1.rep 2 ≠ 0)
    (hi : x.2.2.rep i ≠ 0) (hd : 2-radial i x * vec x.2.2 i 0 ≠ 0)
    (hz : δ.Restriction 2 0 x z) :
    δ.image (radial i x,vec x.2.2 i) = z := by
  obtain ⟨hs,he⟩ := radial_eq hx hp hi
  unfold Restriction at hz
  rw [hs,W_finite] at hz
  obtain ⟨hr,a,c,ha,hc,rfl⟩ := hz
  exact image_eq hd hr ha (hc.trans he)

theorem exceptional (δ : Sign) (e : P2) :
    ∃ F : Raw → Scroll.Space, ContMDiffAt R J ω F (0,pair 0 0,e) ∧
      ∀ᶠ y in 𝓝 ((0:ℂ),pair 0 0,e), y ∈ resolved 2 0 →
        ∀ z, δ.Restriction 2 0 y z → F y = z := by
  let x : Raw := (0,pair 0 0,e)
  obtain ⟨i,hi⟩ := exists_coord e
  have h₀ : radial i x = 0 := by
    simp only [radial,x,pair_vec,arrow,ArchimedeanHeightPairing.Weierstrass.exceptional]
    fin_cases i <;> simp
  have hd : ContMDiffAt R (P.prod P) ω Prod.snd x := contMDiffAt_snd
  have hp : x.2.1.rep 2 ≠ 0 := pair_last _ _
  have hv := (vec_hol hp).comp (f := fun y : Raw => y.2.1) x hd.fst
  have hu := (vec_hol hi).comp (f := fun y : Raw => y.2.2) x hd.snd
  have hr : ContMDiffAt R 𝓘(ℂ) ω (radial i) x :=
    contMDiffAt_pi_module_iff.mp (arrow_hol 2 0 contMDiffAt_fst hv) i
  have hm : ContMDiffAt R 𝓘(ℂ,ℂ × Triple) ω (fun y => (radial i y,vec y.2.2 i)) x :=
    hr.prodMk_space hu
  refine ⟨_,(δ.image_hol (vec_ne hi)).comp_of_eq hm (Prod.ext h₀ rfl),?_⟩
  have hn : ContinuousAt (fun y : Raw => 2-radial i y * vec y.2.2 i 0) x :=
    continuousAt_const.sub (hr.continuousAt.mul (contMDiffAt_pi_module_iff.mp hu 0).continuousAt)
  filter_upwards [hd.fst.continuousAt.eventually (coord_open hp),
    hd.snd.continuousAt.eventually (coord_open hi),hn.eventually_ne (show 2-radial i x * vec x.2.2 i 0 ≠ 0 by simp [h₀])]
    with y hy hy' hn' hx z hz
  exact image_agrees (i := i) hx hy hy' hn' hz

end Sign

end ArchimedeanHeightPairing.Shift
