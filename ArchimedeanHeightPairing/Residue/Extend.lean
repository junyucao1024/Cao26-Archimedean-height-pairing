module

public import ArchimedeanHeightPairing.Residue.Rational
import Mathlib.Tactic

/-!
# Extension of the relative two-form through the exceptional curves and both infinities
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

variable {hn : n = 1 ∨ n = 2} [ChartedSpace Plane (Surface hn)]
    [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)]
    (H : Induced (Fin 35 → ℂ) Plane (Surface hn))

open Hypersurface Elliptic.Two
open Elliptic (Symplectic)
open Kind

variable {k : Kind} {a : Surface hn} {i : Fin 3}


@[expose] def locus (hn : n = 1 ∨ n = 2) : Set (Surface hn) := {a | good n a.val}

@[expose] def coordinates (hn : n = 1 ∨ n = 2) (a : Surface hn) :=
  drop 2 (readFinite n a.val)

@[expose] def denominator (hn : n = 1 ∨ n = 2) (a : Surface hn) :=
  den n 0 (readFinite n a.val)

omit [ChartedSpace Plane (Surface hn)] [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)] in
theorem den_ne (a : Surface hn) (ha : a ∈ locus hn) : denominator hn a ≠ 0 := by
  obtain ⟨_,_,_,_,h⟩ := ha
  exact h

omit [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)] in
theorem pullback {T : Surface hn → Three} {G : Plane → Three}
    (ht : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Three) ω T a)
    (he : ∀ᶠ y in 𝓝 a, eqn n b k (T y) = 0 ∧
      Scroll.chart n b (lift n b k (T y)) = y.val)
    (hg : G (drop i (T a)) = T a) (hi : partialAt (eqn n b k) i (T a) ≠ 0)
    (hb : k = alongBase ∨ k = alongX → b = 0) (ha : a ∈ locus hn) :
    Residue.Formula (coordinates hn) (denominator hn) (drop i ∘ T)
      (fun z => orientation b * sign k / partialAt (eqn n b k) i (G z)) a := by
  have h' : good n (Scroll.chart n b (lift n b k (T a))) := by
    rw [he.self_of_nhds.2]
    exact ha
  obtain ⟨hs,hv⟩ := avail_lift h'
  have hc := ht.continuousAt
  have hs' := ((xyz_hol hv).continuousAt.comp hc).fst.eventually_ne hs
  have hv' : ∀ᶠ y in 𝓝 a, k = infinity → (T y).2.2 ≠ 0 := by
    by_cases hh : k = infinity
    · exact (hc.snd.snd.eventually_ne (hv hh)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hh h).elim
  have hr : ∀ᶠ y in 𝓝 a, readFinite n y.val = down b (xyz k (T y)) := by
    filter_upwards [he,hs',hv'] with y hy hy' hy''
    rw [← hy.2]
    exact read_lift hy' hy''
  intro p z hp hd
  subst a
  have hm := (ht.comp z hd).contDiffAt.differentiableAt (by simp)
  have hv₁ := (hd.continuousAt.eventually he).mono fun _ h => h.1
  have hq : coordinates hn ∘ p =ᶠ[𝓝 z] (drop 2 ∘ down b ∘ xyz k) ∘ (T ∘ p) := by
    filter_upwards [hd.continuousAt.eventually hr] with w hw
    exact congrArg (drop 2) hw
  rw [Elliptic.Two.congr hq,finite_jac hm hv₁ hi hb hv hs]
  simp only [Function.comp_apply,denominator,hg,hr.self_of_nhds]
  rfl

include H in
theorem extend {T : Space → Three}
    (hT : Germ J 𝓘(ℂ,Three) (Surface hn) (zeroes (eqn n b k)) a.val T
      (Scroll.chart n b ∘ lift n b k))
    (hi : partialAt (eqn n b k) i (T a.val) ≠ 0)
    (hb : k = alongBase ∨ k = alongX → b = 0) :
    Residue.Regular (locus hn) (coordinates hn) (denominator hn) a := by
  have hf := Kind.analytic n b k (T a.val)
  obtain ⟨G,hG⟩ := Hypersurface.graph hf hT.image hi
  have h := hT.trans hG
  let t := T ∘ (Subtype.val : Surface hn → Space)
  have ht : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Three) ω t a := hT.hol.comp a (H.hol a)
  let g := Scroll.chart n b ∘ lift n b k ∘ G
  let f := fun z => orientation b * sign k / partialAt (eqn n b k) i (G z)
  have hd := Residue.analytic_partialAt hf i
  have hn' : partialAt (eqn n b k) i (G (drop i (T a.val))) ≠ 0 := by
    rw [hG.at_center]; exact hi
  refine ⟨drop i ∘ t,into (Surface hn) a ∘ g,f,h.hol.comp a (H.hol a),?_,?_,?_,?_,?_⟩
  · exact H.into_hol a h.inv (h.right.mono fun _ hy => (hy trivial).1)
  · filter_upwards [(H.hol a).continuousAt.eventually h.left] with y hy
    have hv : g (drop i (t y)) = y.val := (hy y.property).2
    apply Subtype.ext
    change (into _ _ (g (drop i (t y)))).val = y.val
    rw [hv,into_val y.property]
  · exact analyticAt_const.div (hd.comp_of_eq hG.inv.contDiffAt.analyticAt hG.at_center) hn'
  · exact div_ne_zero (by simp [orientation,sign]; split_ifs <;> simp) hn'
  have he : ∀ᶠ y in 𝓝 a, eqn n b k (t y) = 0 ∧
      Scroll.chart n b (lift n b k (t y)) = y.val := by
    filter_upwards [(H.hol a).continuousAt.eventually hT.left] with y hy
    exact hy y.property
  filter_upwards [holomorphic_near ht, eventually_eventually_nhds.mpr he,
      ht.continuousAt.eventually hG.left,
      ht.continuousAt.eventually (hd.continuousAt.eventually_ne hi)]
    with y hy hy' hy'' hi' ha
  exact pullback hy hy' (hy'' hy'.self_of_nhds.1).2 hi' hb ha

include H in
theorem extend_patch (hb : b = 0 ∨ x.1 = 0) (hx : x ∈ resolved n b) :
    Residue.Regular (locus hn) (coordinates hn) (denominator hn) ((data hn).point b x hx) := by
  obtain ⟨k,hk,i,hi⟩ := Kind.cover hn hb hx
  obtain ⟨l,hl⟩ := exists_coord x.2.1
  obtain ⟨j,hj⟩ := exists_coord x.2.2
  have h := (data hn).germ (b := b) hx hl hj
  have hg : Germ R 𝓘(ℂ,Three) ((data hn).patch b) (zeroes (eqn n b k))
      (extract b l j (Scroll.chart n b x)) (project k) (lift n b k) := by
    rw [h.at_center]
    exact Kind.germ hx hk
  refine extend H (i := i) (h.symm.trans hg) ?_ ?_
  · change partialAt (eqn n b k) i (project k (extract b l j (Scroll.chart n b x))) ≠ 0
    rw [h.at_center]; exact hi
  rintro (rfl | rfl) <;> exact hk.1.2

include H in
theorem everywhere (a : Surface hn) :
    Residue.Regular (locus hn) (coordinates hn) (denominator hn) a := by
  obtain ⟨b,x,hx,rfl⟩ := (data hn).every a
  by_cases h : b = 0 ∨ x.1 = 0
  · exact extend_patch H h hx
  obtain ⟨hb,hs⟩ := not_or.mp h
  rw [← (data hn).point_change (Ne.symm hb) hs hx]
  exact extend_patch H (.inl rfl) _

end ArchimedeanHeightPairing.Weierstrass
