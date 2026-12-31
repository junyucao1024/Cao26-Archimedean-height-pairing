module

public import ArchimedeanHeightPairing.SemiFlat.Integrate
import Mathlib.Tactic

/-!
# Polarization under a triangular change of torus coordinates
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

namespace Curvature

open Lelong

variable {p : Plane} {f g : Plane → ℝ} {C : Plane → Plane → ℝ} {z s : ℂ}


variable {Q T : Plane → ℝ} {D : Plane → Plane → ℝ}

theorem dd_add (hf : Reg f p) (hg : Reg g p) :
    minusDDC (f+g) p = minusDDC f p + minusDDC g p := by
  funext w
  rw [Pi.add_apply,minusDDC,levi_add (hf.here.of_le (by simp)) (hg.here.of_le (by simp)),
    minusDDC,minusDDC]
  ring

theorem dd_sub (hf : Reg f p) (hg : Reg g p) :
    minusDDC (f-g) p = minusDDC f p - minusDDC g p := by
  have he := dd_add (f := f-g) (hf.sub hg) hg
  rw [sub_add_cancel] at he
  exact eq_sub_of_add_eq he.symm

theorem Local.add (hc : Local C p) (hd : Local D p) : Local (C+D) p := by
  obtain ⟨f,hf,he⟩ := hc
  obtain ⟨g,hg,he'⟩ := hd
  refine ⟨f+g,hf.add hg,?_⟩
  filter_upwards [he,he',hf.near,hg.near] with q h h' ha hb
  exact (congrArg₂ (· + ·) h h').trans (dd_add ha hb).symm

theorem Local.sub (hc : Local C p) (hd : Local D p) : Local (C-D) p := by
  obtain ⟨f,hf,he⟩ := hc
  obtain ⟨g,hg,he'⟩ := hd
  refine ⟨f-g,hf.sub hg,?_⟩
  filter_upwards [he,he',hf.near,hg.near] with q h h' ha hb
  exact (congrArg₂ (· - ·) h h').trans (dd_sub ha hb).symm

theorem Local.derived (hf : Reg f p) : Local (minusDDC f) p :=
  ⟨f,hf,EventuallyEq.rfl⟩

@[expose] def Quadratic (Q : Plane → ℝ) :=
  ∀ z : ℂ, Q (1,z) = Q horiz + 2 * (z.re * R Q + z.im * J Q) +
    (z.re ^ 2 + z.im ^ 2) * Q vert

theorem Quadratic.dd (f : Plane → ℝ) (p : Plane) : Quadratic (minusDDC f p) := by
  intro z
  have hz : ((1,z) : Plane) = horiz + z.re • vert + z.im • iv := by
    ext <;> simp [horiz,vert,iv,Complex.real_smul]
  have h₁ : ((1,1) : Plane) = horiz + vert := by simp [horiz,vert]
  have h₂ : ((1,Complex.I) : Plane) = horiz + iv := by simp [horiz,vert,iv]
  have hi : Complex.I • iv = -vert := by simp [iv,smul_smul]
  have comm (r : ℝ) (v : Plane) : Complex.I • (r • v) = r • (Complex.I • v) :=
    smul_comm _ _ _
  simp only [hz,R,J,h₁,h₂,minusDDC,levi,second,smul_add,comm,hi,
    show Complex.I • vert = iv from rfl,map_add,map_neg,map_smul,add_apply,neg_apply,
    smul_apply,smul_eq_mul]
  ring

theorem Local.quadratic (hc : Local C p) : Quadratic (C p) := by
  obtain ⟨f,_,he⟩ := hc
  rw [he.eq_of_nhds]
  exact Quadratic.dd _ _

@[expose] def tilt (a : ℂ) (w : Plane) : Plane := (w.1,w.2 + w.1 * a)

theorem tilt_vert (a : ℂ) : tilt a vert = vert := by simp [tilt,vert]

theorem Quadratic.change (h : Quadratic Q) (a : ℂ) :
    (Q ∘ tilt a) horiz = Q horiz + 2 * (a.re * R Q + a.im * J Q) +
      (a.re^2 + a.im^2) * Q vert ∧
    R (Q ∘ tilt a) = R Q + a.re * Q vert ∧
    J (Q ∘ tilt a) = J Q + a.im * Q vert := by
  have h₀ : tilt a horiz = (1,a) := by simp [tilt,horiz]
  have h₁ : tilt a (1,1) = (1,1+a) := by simp [tilt]
  have h₂ : tilt a (1,Complex.I) = (1,Complex.I+a) := by simp [tilt]
  refine ⟨by rw [Function.comp_apply,h₀,h],?_,?_⟩
  · rw [R,Function.comp_apply,Function.comp_apply,Function.comp_apply,h₀,h₁,tilt_vert,h,h,
      Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    ring
  · rw [J,Function.comp_apply,Function.comp_apply,Function.comp_apply,h₀,h₂,tilt_vert,h,h,
      Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im]
    ring

theorem mixed_tilt (hQ : Quadratic Q) (hT : Quadratic T) (a : ℂ) :
    mixed (Q ∘ tilt a) (T ∘ tilt a) = mixed Q T := by
  obtain ⟨q,r,j⟩ := hQ.change a
  obtain ⟨t,u,v⟩ := hT.change a
  rw [mixed,q,t,r,j,u,v,Function.comp_apply,Function.comp_apply,tilt_vert,mixed]
  ring

theorem sum_mixed {ι : Type*} (S : Finset ι) (Q : ι → Plane → ℝ) (T : Plane → ℝ) :
    ∑ i ∈ S, mixed (Q i) T = mixed (∑ i ∈ S, Q i) T := by
  simp only [mixed,R,J,Finset.sum_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_div]

theorem sum_dd {ι : Type*} (S : Finset ι) (φ : ι → Plane → ℝ)
    (h : ∀ i, Reg (φ i) p) : ∑ i ∈ S, minusDDC (φ i) p = minusDDC (∑ i ∈ S, φ i) p := by
  have hr (S : Finset ι) : Reg (∑ i ∈ S, φ i) p := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Reg.const _
    | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih
  induction S using Finset.induction_on with
  | empty =>
    funext v
    simp [minusDDC,levi,second]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,ih,dd_add (h i) (hr s)]

end Curvature
end ArchimedeanHeightPairing.Elliptic
