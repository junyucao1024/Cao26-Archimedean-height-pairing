module

public import ArchimedeanHeightPairing.Polarization.Background
import Mathlib.Tactic

/-!
# Analytic coordinate changes on subsets
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Embedded

variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    {D E F : Type*} [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace F]
    {I : ModelWithCorners ℂ A D} {J : ModelWithCorners ℂ B E} {L : ModelWithCorners ℂ C F}
    {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace D X]
    [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace F Z]
    {S : Set X} {T : Set Y} {U : Set Z} {x : X} {f : X → Y} {g : Y → X}



/-- A local isomorphism of analytic loci, extended holomorphically to ambient coordinates
on both sides. No complex structure on either locus is assumed. -/
structure Germ (I : ModelWithCorners ℂ A D) (J : ModelWithCorners ℂ B E)
    (S : Set X) (T : Set Y) (x : X) (f : X → Y) (g : Y → X) : Prop where
  mem : x ∈ S
  hol : ContMDiffAt I J ω f x
  inv : ContMDiffAt J I ω g (f x)
  left : ∀ᶠ a in 𝓝 x, a ∈ S → f a ∈ T ∧ g (f a) = a
  right : ∀ᶠ b in 𝓝 (f x), b ∈ T → g b ∈ S ∧ f (g b) = b

namespace Germ

variable (H : Germ I J S T x f g)

include H

theorem image : f x ∈ T := (H.left.self_of_nhds H.mem).1
theorem at_center : g (f x) = x := (H.left.self_of_nhds H.mem).2

theorem symm : Germ J I T S (f x) g f :=
  ⟨H.image,H.inv,H.at_center.symm ▸ H.hol,H.right,by rw [H.at_center]; exact H.left⟩

theorem trans {u : Y → Z} {v : Z → Y} (K : Germ J L T U (f x) u v) :
    Germ I L S U x (u ∘ f) (g ∘ v) := by
  refine ⟨H.mem,K.hol.comp x H.hol,H.inv.comp_of_eq K.inv K.at_center,?_,?_⟩
  · filter_upwards [H.left,H.hol.continuousAt.eventually K.left] with a ha hb h
    obtain ⟨h₁,h₂⟩ := ha h
    obtain ⟨h₃,h₄⟩ := hb h₁
    exact ⟨h₃,(congrArg g h₄).trans h₂⟩
  · filter_upwards [K.right,K.inv.continuousAt.eventually
      (show ∀ᶠ b in 𝓝 (v (u (f x))), b ∈ T → g b ∈ S ∧ f (g b) = b by
        rw [K.at_center]; exact H.right)] with a ha hb h
    obtain ⟨h₁,h₂⟩ := ha h
    obtain ⟨h₃,h₄⟩ := hb h₁
    exact ⟨h₃,(congrArg u h₄).trans h₂⟩

theorem congr {S' : Set X} {T' : Set Y}
    (hs : ∀ᶠ a in 𝓝 x, a ∈ S' ↔ a ∈ S)
    (ht : ∀ᶠ b in 𝓝 (f x), b ∈ T' ↔ b ∈ T) : Germ I J S' T' x f g := by
  refine ⟨hs.self_of_nhds.mpr H.mem,H.hol,H.inv,?_,?_⟩
  · filter_upwards [H.left,hs,H.hol.continuousAt.eventually ht] with a ha h₁ h₂ h
    exact (ha (h₁.mp h)).imp_left h₂.mpr
  · filter_upwards [H.right,ht,H.inv.continuousAt.eventually
      (show ∀ᶠ a in 𝓝 (g (f x)), a ∈ S' ↔ a ∈ S by rw [H.at_center]; exact hs)]
      with b hb h₁ h₂ h
    exact (hb (h₁.mp h)).imp_left h₂.mpr

end Germ

/-- A two-sided parametrization of the locus near one point. -/
@[expose] def Regular (I : ModelWithCorners ℂ A D) (B : Type*) [NormedAddCommGroup B]
    [NormedSpace ℂ B] (S : Set X) (x : X) : Prop :=
  ∃ (f : X → B) (g : B → X), Germ I 𝓘(ℂ,B) S univ x f g

theorem Germ.regular (H : Germ I J S T x f g) (K : Regular J C T (f x)) :
    Regular I C S x := by
  obtain ⟨u,v,h⟩ := K
  exact ⟨_,_,H.trans h⟩

theorem Regular.of_open [ChartedSpace A X] [IsManifold 𝓘(ℂ,A) ω X] (h : S ∈ 𝓝 x) : Regular 𝓘(ℂ,A) A S x := by
  refine ⟨chartAt A x,(chartAt A x).symm,mem_of_mem_nhds h,?_,?_,?_,?_⟩
  · exact contMDiffOn_chart.contMDiffAt ((chartAt A x).open_source.mem_nhds
      (mem_chart_source _ _))
  · exact contMDiffOn_chart_symm.contMDiffAt ((chartAt A x).open_target.mem_nhds
      ((chartAt A x).map_source (mem_chart_source _ _)))
  · filter_upwards [(chartAt A x).open_source.eventually_mem (mem_chart_source _ _)]
      with a ha _
    exact ⟨trivial,(chartAt A x).left_inv ha⟩
  · let e := chartAt A x
    have he := e.map_source (mem_chart_source _ _)
    filter_upwards [e.open_target.eventually_mem he,(e.continuousAt_symm he).eventually
      (show ∀ᶠ a in 𝓝 (e.symm (e x)), a ∈ S by rw [e.left_inv (mem_chart_source _ _)]; exact h)]
      with b hb hm _
    exact ⟨hm,e.right_inv hb⟩

end ArchimedeanHeightPairing.Embedded
