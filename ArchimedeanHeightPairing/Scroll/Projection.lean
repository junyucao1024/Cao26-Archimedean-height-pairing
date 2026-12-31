module

public import ArchimedeanHeightPairing.Scroll.Gluing
public import ArchimedeanHeightPairing.Betti.Patch
import Mathlib.Tactic

/-!
# The global projection and an analytic descent criterion
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Scroll

open ArchimedeanHeightPairing.Cubic Polarization Projectivization


variable {n : ℕ} {b d : Fin 2} {i j : Fin 3} {s w : ℂ} {p e : P2}

open Embedded

variable {x y : Raw} {z : Space}


open Sphere Elliptic

@[expose] def base (b : Fin 2) (t : ℂ) : Base :=
  if b = 0 then ↑t else invChart.symm t

@[simp] theorem base_finite (s : ℂ) : base 0 s = ↑s := rfl

@[simp] theorem base_infty : base 1 0 = (OnePoint.infty : Base) :=
  invChart_symm_zero

theorem base_swap (h : b ≠ d) (hs : s ≠ 0) : base b s⁻¹ = base d s := by
  fin_cases b <;> fin_cases d
  · exact (h rfl).elim
  · exact (invChart_symm_of_ne_zero hs).symm
  · change invChart.symm s⁻¹ = (s : Base)
    simpa only [inv_inv] using invChart_symm_of_ne_zero (inv_ne_zero hs)
  · exact (h rfl).elim

theorem base_hol (b : Fin 2) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (base b) := by
  fin_cases b
  · exact contMDiff_coe
  have h := contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := (OnePoint.infty : Base))
  rw [chartAt_infty,invChart_target,contMDiffOn_univ] at h
  exact h

namespace Data

variable (D : Data n)

@[expose] def point (b : Fin 2) (x : Raw) (h : x ∈ D.patch b) : D.points :=
  ⟨chart n b x,D.mem h⟩

theorem every (a : D.points) : ∃ b, ∃ x, ∃ h : x ∈ D.patch b, D.point b x h = a := by
  obtain ⟨b,x,h,he⟩ := a.property
  exact ⟨b,x,h,Subtype.ext he⟩

theorem point_inj {h : x ∈ D.patch b} {h' : y ∈ D.patch b} :
    D.point b x h = D.point b y h' ↔ x = y :=
  ⟨fun he => injective n b (congrArg Subtype.val he),by rintro rfl; rfl⟩

theorem point_change (h : b ≠ d) (hx : x.1 ≠ 0) (hy : x ∈ D.patch d) :
    D.point b (change n x) (D.overlap h hx hy) = D.point d x hy :=
  Subtype.ext (chart_overlap n h hx)

theorem base_exists (a : D.points) :
    ∃ t, ∀ b x (h : x ∈ D.patch b), D.point b x h = a → t = base b x.1 := by
  obtain ⟨d,y,h,rfl⟩ := D.every a
  refine ⟨base d y.1,?_⟩
  intro b x hx he
  by_cases e : b = d
  · subst b
    rw [D.point_inj.mp he]
  obtain ⟨hn,rfl⟩ := (same e).mp (congrArg Subtype.val he)
  exact (base_swap e hn).symm

@[expose] def π (a : D.points) : Base := (D.base_exists a).choose

@[simp] theorem π_point (h : x ∈ D.patch b) :
    D.π (D.point b x h) = base b x.1 :=
  (D.base_exists _).choose_spec b x h rfl

theorem finite {a : D.points} (ha : D.π a = ↑s) :
    ∃ p e, ∃ h : (s,p,e) ∈ D.patch 0, D.point 0 (s,p,e) h = a := by
  obtain ⟨b,⟨t,p,e⟩,h,rfl⟩ := D.every a
  rw [π_point] at ha
  change base b t = ↑s at ha
  fin_cases b
  · have hts : t = s := OnePoint.coe_injective ha
    subst s
    exact ⟨_,_,h,rfl⟩
  have ht : t ≠ 0 := by
    intro he
    subst t
    exact OnePoint.coe_ne_infty s (ha.symm.trans base_infty)
  have hts : t⁻¹ = s := OnePoint.coe_injective ((base_swap zero_ne_one ht).trans ha)
  subst s
  exact ⟨_,_,_,D.point_change zero_ne_one ht h⟩

theorem infinite {a : D.points} (ha : D.π a = OnePoint.infty) :
    ∃ p e, ∃ h : ((0 : ℂ),p,e) ∈ D.patch 1, D.point 1 (0,p,e) h = a := by
  obtain ⟨b,⟨t,p,e⟩,h,rfl⟩ := D.every a
  rw [π_point] at ha
  change base b t = OnePoint.infty at ha
  fin_cases b
  · exact (OnePoint.coe_ne_infty t ha).elim
  by_cases ht : t = 0
  · subst t
    exact ⟨_,_,h,rfl⟩
  exact (OnePoint.coe_ne_infty t⁻¹ ((base_swap zero_ne_one ht).trans ha)).elim

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [ChartedSpace B D.points] (H : Induced (Fin 35 → ℂ) B D.points)

include H

variable {A L M : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace L] {I : ModelWithCorners ℂ A L} [TopologicalSpace M]
    [ChartedSpace L M]


theorem descend {f : D.points → M} {g : Raw → M} (hx : x ∈ D.patch b)
    (hg : ContMDiffAt R I ω g x)
    (he : ∀ᶠ y in 𝓝 x, ∀ h : y ∈ D.patch b, f (D.point b y h) = g y) :
    ContMDiffAt 𝓘(ℂ,B) I ω f (D.point b x hx) := by
  obtain ⟨i,hi⟩ := exists_coord x.2.1
  obtain ⟨j,hj⟩ := exists_coord x.2.2
  have h := D.germ hx hi hj
  have hc := h.inv.comp (f := (Subtype.val : D.points → Space)) (D.point b x hx) (H.hol _)
  apply (hg.comp_of_eq hc h.at_center).congr_of_eventuallyEq
  have ht : Tendsto (extract b i j ∘ Subtype.val) (𝓝 (D.point b x hx)) (𝓝 x) := by
    have ht := hc.continuousAt.tendsto
    rwa [Function.comp_apply,show (D.point b x hx).val = chart n b x from rfl,h.at_center] at ht
  filter_upwards [ht.eventually he,(H.hol (D.point b x hx)).continuousAt.eventually h.right]
    with a ha hr
  have hv := hr a.property
  exact (congrArg f (show a = D.point b _ hv.1 from Subtype.ext hv.2.symm)).trans (ha hv.1)

theorem hol : ContMDiff 𝓘(ℂ,B) 𝓘(ℂ) ω D.π := by
  intro a
  obtain ⟨b,x,h,rfl⟩ := D.every a
  have hf : ContMDiffAt R 𝓘(ℂ) ω Prod.fst x := contMDiffAt_fst
  exact D.descend H h ((base_hol b _).comp _ hf) (Eventually.of_forall fun _ hy => D.π_point hy)

end Data

end ArchimedeanHeightPairing.Scroll
