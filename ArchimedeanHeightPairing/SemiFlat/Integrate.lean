module

public import ArchimedeanHeightPairing.SemiFlat.Parameter
import Mathlib.Tactic

/-!
# Integration of the horizontal Hessian with compact vertical support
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


/-- A single compact set in the vertical variable suffices on a germ of the base. -/
@[expose] def BoundedSupport (f : Plane → ℝ) (s : ℂ) : Prop :=
  ∃ K : Set ℂ, IsCompact K ∧ ∀ᶠ t in 𝓝 s, ∀ z ∉ K, f (t,z) = 0

theorem vanish (h : f =ᶠ[𝓝 p] fun _ => 0) (v : Plane) :
    f p = 0 ∧ dir v f p = 0 ∧ minusDDC f p v = 0 := by
  rw [d_eq h,minusDDC_congr h]
  exact ⟨h.eq_of_nhds,by simp [dir],by simp [minusDDC,levi,second]⟩

theorem BoundedSupport.localize (h : BoundedSupport f s) :
    ∃ K : Set ℂ, IsCompact K ∧ ∀ z ∉ K, f =ᶠ[𝓝 (s,z)] fun _ => 0 := by
  obtain ⟨K,hK,hf⟩ := h
  refine ⟨K,hK,fun z hz => ?_⟩
  filter_upwards [continuousAt_fst.tendsto.eventually hf,continuousAt_snd.tendsto.eventually
    (hK.isClosed.isOpen_compl.eventually_mem hz)] with q hq hu
  exact hq _ hu

theorem slice_reg (hf : ∀ z, Reg f (s,z)) :
    ContDiff ℝ ∞ (fun z => f (s,z)) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    (hf z).here.comp z (contDiffAt_const.prodMk contDiffAt_id)

theorem slice_compact (h : BoundedSupport f s)
    (he : ∀ p, (f =ᶠ[𝓝 p] fun _ => 0) → g p = 0) :
    HasCompactSupport (fun z => g (s,z)) := by
  obtain ⟨K,hK,hf⟩ := h.localize
  exact HasCompactSupport.intro hK (fun z hz => he _ (hf z hz))

theorem slice_zero (hg : ∀ z, Reg g (s,z)) (hc : HasCompactSupport (fun z => g (s,z))) (v : ℂ) :
    Integrable (fun z => dir (0,v) g (s,z)) ∧ (∫ z, dir (0,v) g (s,z)) = 0 := by
  have he : (fun z => dir (0,v) g (s,z)) = dir v (fun z => g (s,z)) :=
    funext fun z => (slice_v (hg z) v).symm
  rw [he]
  refine ⟨(dir_smooth (slice_reg hg) v).continuous.integrable_of_hasCompactSupport
    (dir_support hc v),?_⟩
  have hi := Lelong.parts (slice_reg hg) (contDiff_const (c := (1:ℝ))) hc v
  have hz : dir v (fun _ : ℂ => (1:ℝ)) = fun _ => 0 := by ext; simp [dir]
  rw [hz] at hi
  simpa using hi.symm

@[expose] def push (f : Plane → ℝ) (s : ℂ) := ∫ z, f (s,z)

theorem push_dd (h : BoundedSupport f s) (hf : ∀ z, Reg f (s,z)) :
    ContDiffAt ℝ ∞ (push f) s ∧
      Integrable (fun z => minusDDC f (s,z) horiz) ∧
      dd (push f) s = ∫ z, minusDDC f (s,z) horiz := by
  obtain ⟨K,hK,hf'⟩ := h
  have he : push f =ᶠ[𝓝 s] avg K f := by
    filter_upwards [hf'] with t ht
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero ht).symm
  have hi (z : ℂ) := (hf z).dd horiz
  have hb (z : ℂ) (hz : z ∉ K) : minusDDC f (s,z) horiz = 0 := by
    apply (vanish _ horiz).2.2
    filter_upwards [continuousAt_fst.tendsto.eventually hf',continuousAt_snd.tendsto.eventually
      (hK.isClosed.isOpen_compl.eventually_mem hz)] with q hq hu
    exact hq _ hu
  refine ⟨(avg_smooth hK (fun z _ => hf z)).congr_of_eventuallyEq he,
    (slice_reg (f := fun p => minusDDC f p horiz) hi).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK hb),?_⟩
  rw [dd,minusDDC_congr he,← dd,avg_dd hK (fun z _ => hf z)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hb

theorem integrate (h : BoundedSupport f s) (hf : ∀ z, Reg f (s,z))
    (hc : ∀ z, Local C (s,z)) :
    ContDiffAt ℝ ∞ (push (fun p => f p * Vt C p)) s ∧
      dd (push (fun p => f p * Vt C p)) s = ∫ z, mixed (minusDDC f (s,z)) (C (s,z)) := by
  have hk : BoundedSupport (fun p => f p * Vt C p) s := by
    obtain ⟨K,hK,he⟩ := h
    exact ⟨K,hK,he.mono fun _ ht z hz => by simp only [ht _ hz,zero_mul]⟩
  obtain ⟨hs,hi,hd⟩ := push_dd hk fun z => (hf z).mul (hc z).vreg
  have h₁ : HasCompactSupport (fun z => fluxU f C (s,z)) := by
    apply slice_compact (g := fluxU f C) h
    intro p hp
    simp only [fluxU,green,hp.eq_of_nhds,(vanish hp _).2.1]
    ring
  have h₂ : HasCompactSupport (fun z => fluxV f C (s,z)) := by
    apply slice_compact (g := fluxV f C) h
    intro p hp
    simp only [fluxV,green,hp.eq_of_nhds,(vanish hp _).2.1]
    ring
  obtain ⟨hu,hu'⟩ := slice_zero (fun z => reg_u (hf z) (hc z)) h₁ 1
  obtain ⟨hv,hv'⟩ := slice_zero (fun z => reg_v (hf z) (hc z)) h₂ Complex.I
  have hiv : iv = (0,Complex.I) := by simp [iv,vert]
  have he (z : ℂ) : mixed (minusDDC f (s,z)) (C (s,z)) =
      minusDDC (fun p => f p * Vt C p) (s,z) horiz -
      κ * (dir (0,1) (fluxU f C) (s,z) + dir (0,Complex.I) (fluxV f C) (s,z)) := by
    rw [divergence (hf z) (hc z),hiv,vert,add_sub_cancel_right]
  refine ⟨hs,?_⟩
  simp_rw [he]
  have added : Integrable (fun z => dir (0,1) (fluxU f C) (s,z) +
      dir (0,Complex.I) (fluxV f C) (s,z)) := hu.add hv
  rw [integral_sub hi (added.const_mul κ),integral_const_mul,integral_add hu hv,hu',hv',
    add_zero,mul_zero,sub_zero,hd]

end Curvature
end ArchimedeanHeightPairing.Elliptic
