module

public import ArchimedeanHeightPairing.Shift.Exceptional
import Mathlib.Tactic

/-!
# Extension of the section translations to automorphisms of the two surfaces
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

variable [ChartedSpace Plane (Surface hn)]
    [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)]
    (H : Induced (Fin 35 → ℂ) Plane (Surface hn))


namespace Sign

theorem raw_extension (δ : Sign) (hn : n = 1 ∨ n = 2) (hx : x ∈ resolved n b)
    (hb : b = 0 ∨ x.1 = 0) :
    ∃ F : Raw → Scroll.Space, ContMDiffAt R J ω F x ∧
      ∀ᶠ y in 𝓝 x, y ∈ resolved n b → ∀ z, δ.Restriction n b y z → F y = z := by
  by_cases h : arrow n b x.1 x.2.1.rep = 0
  · obtain ⟨s,p,e⟩ := x
    change arrow n b s p.rep = 0 at h
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := arrow_zero.mp h
    exact δ.exceptional e
  obtain ⟨F,hF,he⟩ := δ.away hn hx hb h
  exact ⟨F,hF,he.mono fun _ hy _ => hy⟩

include H

theorem avoid (S : Set Elliptic.Base) (h : S.Finite) :
    Dense {a | (data hn).π a ∉ S} := by
  let : CompactSpace (Surface hn) := isCompact_iff_compactSpace.mp (compact hn)
  induction S, h using Set.Finite.induction_on with
  | empty => simp
  | @insert c S _ _ ih =>
    have hd : Dense {a | (data hn).π a ≠ c} := by
      intro a
      rw [mem_closure_iff_frequently]
      exact fun ht => (fibration H).not_constant a c (ht.mono fun _ hy => not_not.mp hy)
    have ho : IsOpen {a | (data hn).π a ≠ c} :=
      isOpen_ne.preimage ((data hn).hol H).continuous
    have he : {a | (data hn).π a ∉ insert c S} = {a | (data hn).π a ≠ c} ∩
        {a | (data hn).π a ∉ S} := by ext; simp
    rw [he]
    exact hd.inter_of_isOpen_left ih ho

theorem dense (δ : Sign) : Dense {a | ∃ z, δ.Graph hn a z} := by
  refine (avoid H _ ((bad_finite hn).insert OnePoint.infty)).mono ?_
  intro a ha
  have hm : (data hn).π a ≠ OnePoint.infty ∧ (data hn).π a ∉ bad n :=
    not_or.mp ha
  obtain ⟨s,hs⟩ := OnePoint.ne_infty_iff_exists.mp hm.1
  have h : (model n s).IsElliptic := by
    by_contra h
    exact hm.2 (hs ▸ mem_bad.mpr h)
  obtain ⟨p,hp,he⟩ := up_onto hn (s := s) h a hs.symm
  rw [W_finite] at hp
  obtain ⟨c,hc⟩ := smooth_iff.mp hp.smooth
  exact ⟨_,s,h,c,(congrArg (up hn 0 s) hc).trans he,rfl⟩

theorem extend (δ : Sign) :
    ∃ T : Surface hn → Surface hn, ContMDiff 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω T ∧
      ∀ a c, δ.Graph hn a c → T a = c := by
  apply (data hn).extension H (compact hn).isClosed (δ.dense H)
  intro b x hx hb
  obtain ⟨F,hF,he⟩ := δ.raw_extension hn hx hb
  refine ⟨F,hF,?_⟩
  filter_upwards [he] with y hy h z hz
  exact hy h _ (Graph.restrict (hx := h) hz)

theorem inverse {T U : Surface hn → Surface hn} (ht : Continuous T) (hu : Continuous U)
    (he : ∀ a c, δ.Graph hn a c → T a = c)
    (hf : ∀ a c, δ.flip.Graph hn a c → U a = c) :
    Function.LeftInverse U T := by
  have h : U ∘ T = id := Continuous.ext_on (δ.dense H) (hu.comp ht) continuous_id (by
    rintro a ⟨c,hc⟩
    exact (congrArg U (he a c hc)).trans (hf c a hc.flip))
  exact Function.leftInverse_iff_comp.mpr h

theorem preserves {T : Surface hn → Surface hn} (ht : Continuous T)
    (he : ∀ a c, δ.Graph hn a c → T a = c) : ∀ a, (data hn).π (T a) = (data hn).π a := by
  have hc := ((data hn).hol H).continuous
  have h : (data hn).π ∘ T = (data hn).π := Continuous.ext_on (δ.dense H) (hc.comp ht) hc (by
    rintro a ⟨c,hc⟩
    exact (congrArg (data hn).π (he a c hc)).trans hc.base)
  exact congrFun h

end Sign

include H

/-- The lift is the specified translation on every good cubic, not merely on a
neighborhood of the multiplicative fibre. -/
theorem automorphism : ∃ T : Over Plane (fibration H).π, (lifting H).Translation T := by
  obtain ⟨T,hT,ht⟩ := Sign.forward.extend H
  obtain ⟨U,hU,hu⟩ := Sign.backward.extend H
  let e : Surface hn ≃ₜ Surface hn := {
    toFun := T
    invFun := U
    left_inv := Sign.inverse (δ := .forward) H hT.continuous hU.continuous ht hu
    right_inv := Sign.inverse (δ := .backward) H hU.continuous hT.continuous hu ht
    continuous_toFun := hT.continuous
    continuous_invFun := hU.continuous }
  refine ⟨⟨e,hT,hU,Sign.preserves H hT.continuous ht⟩,?_⟩
  intro s hs a c hc
  have he := point_injective (hc.trans (Sign.marked_forward hn s).symm)
  subst c
  exact ht _ _ ⟨s,hs,a,rfl,rfl⟩

end ArchimedeanHeightPairing.Shift
