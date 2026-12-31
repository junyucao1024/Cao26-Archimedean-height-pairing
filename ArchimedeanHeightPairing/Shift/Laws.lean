module

public import ArchimedeanHeightPairing.Shift.Trivialization
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Point
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.Basic
import Mathlib.Tactic

/-!
# Relative holomorphic addition laws via evaluation in the ring of analytic functions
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


open WeierstrassCurve.Projective

inductive Law where
  | chord
  | tangent

namespace Law

/-- A single formula over an arbitrary coefficient ring, in particular a ring of
functions holomorphic at a point. -/
@[expose] def run {K : Type*} [CommRing K] (l : Law) (C : WeierstrassCurve K)
    (U V : Fin 3 → K) : Fin 3 → K :=
  match l with
  | chord => C.toProjective.addXYZ U V
  | tangent => C.toProjective.dblAddXYZ U V

theorem map {K L : Type*} [CommRing K] [CommRing L] (l : Law) (C : WeierstrassCurve K)
    (U V : Fin 3 → K) (φ : K →+* L) :
    l.run (C.map φ) (φ ∘ U) (φ ∘ V) = φ ∘ (l.run C U V) := by
  cases l
  · exact map_addXYZ φ U V
  · exact map_dblAddXYZ φ U V

@[expose] def analyticRing (x : Raw) : Subring (Raw → ℂ) where
  carrier := {f | ContMDiffAt R 𝓘(ℂ) ω f x}
  add_mem' := fun hf hg => ContMDiffAt.add hf hg
  mul_mem' := fun hf hg => ContMDiffAt.mul hf hg
  neg_mem' := fun hf => ContMDiffAt.neg hf
  zero_mem' := contMDiffAt_const
  one_mem' := contMDiffAt_const

@[expose] def eval (x y : Raw) : analyticRing x →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) y).comp (analyticRing x).subtype

theorem lift_curve (n : ℕ) (b : Fin 2) (x : Raw) :
    ∃ C : WeierstrassCurve (analyticRing x), ∀ y, C.map (eval x y) = W n b y.1 := by
  have hf : ContMDiffAt R 𝓘(ℂ) ω Prod.fst x := contMDiffAt_fst
  have ha : ContMDiffAt R 𝓘(ℂ) ω (fun y : Raw => (W n b y.1).a₁) x := by
    fin_cases b
    · exact contMDiffAt_const
    · exact hf.pow _
  have hb : ContMDiffAt R 𝓘(ℂ) ω (fun y : Raw => (W n b y.1).a₄) x := by
    fin_cases b
    · exact (hf.pow n).neg
    · exact (hf.pow (8-n)).neg
  have hc : ContMDiffAt R 𝓘(ℂ) ω (fun y : Raw => (W n b y.1).a₆) x := by
    fin_cases b
    · exact ((contMDiffAt_const.mul (hf.pow n)).sub
        (contMDiffAt_const.mul (hf.pow 6))).add (hf.pow 12)
    · exact ((contMDiffAt_const.mul (hf.pow (12-n))).sub
        (contMDiffAt_const.mul (hf.pow 6))).add contMDiffAt_const
  refine ⟨⟨⟨_,ha⟩,0,0,⟨_,hb⟩,⟨_,hc⟩⟩,?_⟩
  intro y
  fin_cases b <;> rfl

theorem hol (l : Law) (n : ℕ) (b : Fin 2) {U V : Raw → Triple}
    (hu : ContMDiffAt R 𝓘(ℂ,Triple) ω U x) (hv : ContMDiffAt R 𝓘(ℂ,Triple) ω V x) :
    ContMDiffAt R 𝓘(ℂ,Triple) ω (fun y => l.run (W n b y.1) (U y) (V y)) x := by
  obtain ⟨C,hC⟩ := lift_curve n b x
  let u : Fin 3 → analyticRing x := fun i => ⟨_,contMDiffAt_pi_module_iff.mp hu i⟩
  let v : Fin 3 → analyticRing x := fun i => ⟨_,contMDiffAt_pi_module_iff.mp hv i⟩
  have he : (fun y : Raw => l.run (W n b y.1) (U y) (V y)) =
      (fun y i => (l.run C u v i).val y) := by
    ext1 y
    rw [←hC]
    exact l.map C u v (eval x y)
  rw [he]
  exact contMDiffAt_pi_module_iff.mpr fun i => (l.run C u v i).property

variable {C : WeierstrassCurve ℂ}

theorem mk_eq {a : C.toAffine.Point} (h : C.toProjective.Nonsingular A) (he : point a = line A) :
    Projective.Point.mk ((nonsingularLift_iff _).mpr h) =
      (Projective.Point.toAffineAddEquiv C).symm a := by
  apply Projective.Point.toProjectivization_injective
  rw [Projective.Point.toProjectivization_mk]
  exact (line_mk (ne_zero_of_nonsingular h)).symm.trans he.symm

theorem sum {a c : C.toAffine.Point} (l : Law)
    (hA : A ≠ 0) (hB : B ≠ 0) (ha : point a = line A) (hc : point c = line B)
    (hn : l.run C A B ≠ 0) : line (l.run C A B) = point (a+c) := by
  have hp := (smooth_line hA).mp (ha ▸ point_smooth a : Smooth C (line A))
  have hq := (smooth_line hB).mp (hc ▸ point_smooth c : Smooth C (line B))
  have he : l.run C A B ≈ C.toProjective.add A B := by
    cases l
    · rw [add_of_addXYZ_ne_zero (show C.toProjective.addXYZ A B ≠ 0 from hn)]
      exact Setoid.refl _
    · exact dblAddXYZ_equiv_add hp hq hn
  obtain ⟨hr,hr'⟩ := Projective.Point.exists_mk_eq_mk_add_mk hp hq he
  rw [mk_eq hp ha,mk_eq hq hc,← map_add] at hr'
  have hg := congrArg Projective.Point.toProjectivization hr'
  rw [Projective.Point.toProjectivization_mk] at hg
  exact (line_mk hn).trans hg

end Law

end ArchimedeanHeightPairing.Shift
