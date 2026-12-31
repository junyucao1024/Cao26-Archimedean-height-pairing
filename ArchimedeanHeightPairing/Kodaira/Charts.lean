module

public import ArchimedeanHeightPairing.Kodaira.Product
import Mathlib.Tactic

/-!
# Descent of ordinary double points through the projective charts
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Kodaira

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core
open Elliptic (Base)
open ArchimedeanHeightPairing.Weierstrass

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}

variable {hn : n = 1 ∨ n = 2} {a c' : Base}

variable [ChartedSpace Plane (Surface hn)]
    [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)]
    (H : Induced (Fin 35 → ℂ) Plane (Surface hn))
    (c : (fibration H).Chart (↑(0:ℂ)))


open Elliptic.Two Hypersurface
variable {k : Kind} {i : Fin 3}

@[expose] def RawNode (n : ℕ) (x : Raw) : Prop :=
  ∃ (f : Raw → Plane) (g : Plane → Raw) (u : Raw → ℂ),
    Germ R 𝓘(ℂ,Plane) (resolved n 0) univ x f g ∧ f x = 0 ∧
    ContMDiffAt R 𝓘(ℂ) ω u x ∧ u x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, y ∈ resolved n 0 → y.1 = (f y).1 * (f y).2 * u y

theorem inverse {ρ : Plane → Plane} (hρ : ContDiffAt ℂ ω ρ 0)
    (hj : jac ρ 0 ≠ 0) :
    ∃ ι, Germ 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) univ univ 0 ρ ι := by
  have hi : IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω ρ 0 :=
    Residue.chart (h := id) (g := id) (x := (0:Plane))
      contMDiffAt_id contMDiffAt_id EventuallyEq.rfl hρ hj
  refine ⟨hi.localInverse,trivial,hρ.contMDiffAt,hi.contMDiffAt_localInverse,?_,?_⟩
  · filter_upwards [hi.localInverse.open_target.eventually_mem hi.localInverse_mem_target]
      with z hz _
    exact ⟨trivial,hi.localInverse_left_inv hz⟩
  filter_upwards [hi.localInverse_open_source.eventually_mem hi.localInverse_mem_source]
    with z hz _
  exact ⟨trivial,hi.localInverse_right_inv hz⟩

theorem raw_of_chart (hx : x ∈ resolved n 0) (hk : Kind.valid n 0 k x)
    (hi : partialAt (Kind.eqn n 0 k) i (Kind.project k x) ≠ 0)
    (hz : drop i (Kind.project k x) = 0)
    {ρ : Plane → Plane} {U : Three → ℂ} (hρ : ContDiffAt ℂ ω ρ 0)
    (h₀ : ρ 0 = 0) (hj : jac ρ 0 ≠ 0)
    (hu : ContDiffAt ℂ ω U (Kind.project k x)) (hn : U (Kind.project k x) ≠ 0)
    (hp : ∀ᶠ q in 𝓝 (Kind.project k x), Kind.eqn n 0 k q = 0 →
      (Kind.lift n 0 k q).1 = (ρ (drop i q)).1 * (ρ (drop i q)).2 * U q) :
    RawNode n x := by
  obtain ⟨g,hg⟩ := Hypersurface.graph (Kind.analytic _ _ _ _) (Kind.eqn_zero hx hk) hi
  obtain ⟨ι,hι⟩ := inverse hρ hj
  rw [← hz] at hι
  have ha := Kind.germ hx hk
  refine ⟨_,_,U ∘ Kind.project k,(ha.trans hg).trans hι,?_,hu.contMDiffAt.comp _ ha.hol,hn,?_⟩
  · simp only [Function.comp_apply,hz,h₀]
  filter_upwards [ha.left,ha.hol.continuousAt.eventually hp] with y hy hy' hm
  exact (congrArg Prod.fst (hy hm).2.symm).trans (hy' (hy hm).1)

omit [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)] in
include H in
theorem RawNode.descend (h : RawNode n x) (hx : x ∈ (data hn).patch 0) :
    Double (data hn).π ((data hn).point 0 x hx) := by
  obtain ⟨f,g,u,hg,hf,hu,hn',hp⟩ := h
  let a := (data hn).point 0 x hx
  obtain ⟨l,hl⟩ := exists_coord x.2.1
  obtain ⟨j,hj⟩ := exists_coord x.2.2
  have he := (data hn).germ hx hl hj
  let t := extract 0 l j ∘ (Subtype.val : Surface hn → Space)
  have ht : ContMDiffAt 𝓘(ℂ,Plane) R ω t a := he.inv.comp (f := (Subtype.val : Surface hn → Space)) a (H.hol a)
  have ht₀ : t a = x := he.at_center
  have hc : Tendsto t (𝓝 a) (𝓝 x) := by rw [←ht₀]; exact ht.continuousAt
  have hb : ∀ᶠ y in 𝓝 a, t y ∈ resolved n 0 ∧ Scroll.chart n 0 (t y) = y.val :=
    ((H.hol a).continuousAt.eventually he.right).mono fun y h => h y.property
  let G := Scroll.chart n 0 ∘ g
  have hG : ∀ᶠ z in 𝓝 (f x), G z ∈ Surface hn :=
    hg.right.mono fun _ h => (data hn).mem ((h trivial).1)
  refine ⟨f ∘ t,into (Surface hn) a ∘ G,u ∘ t,(congrArg f ht₀).trans hf,
    hg.hol.comp_of_eq ht ht₀,?_,?_,hu.comp_of_eq ht ht₀,by rw [Function.comp_apply,ht₀]; exact hn',?_⟩
  · change ContMDiffAt _ _ _ _ (f (t a))
    rw [ht₀]
    exact H.into_hol a ((chart_hol n 0 _).comp _ hg.inv) hG
  · filter_upwards [hb,hc.eventually hg.left] with y hy hy'
    have hv : G (f (t y)) = y.val := (congrArg (Scroll.chart n 0) (hy' hy.1).2).trans hy.2
    apply Subtype.ext
    change (into _ _ (G (f (t y)))).val = y.val
    rw [hv,into_val y.property]
  filter_upwards [hb,hc.eventually hp] with y hy hy'
  have hq : (data hn).π y = base 0 (t y).1 :=
    (congrArg (data hn).π (show y = (data hn).point 0 (t y) hy.1 from
      Subtype.ext hy.2.symm)).trans ((data hn).π_point hy.1)
  exact hq.trans (congrArg (base 0) (hy' hy.1))

end ArchimedeanHeightPairing.Kodaira
