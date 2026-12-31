module

public import ArchimedeanHeightPairing.Period.Discriminant
import Mathlib.Tactic

/-!
# Generic multiplicity and the Hamiltonian vector

A branch is specified at a smooth point of the support, in a coordinate
where the projection equals s + x^m. No model at a crossing or other
singularity of the reduced curve is needed. A fibre is multiple when
the generic multiplicities have a nontrivial common divisor.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {s w z : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

open Two

variable {m n : ℕ} {v : Plane}

structure Branch (F : Surface E X) (s : ℂ) (m : ℕ) where
  d : Coordinate E X
  pos : 0 < m
  mem : (0:Plane) ∈ d.e.target
  power : ∀ᶠ v in 𝓝 (0:Plane), F.π (d.e.symm v) = (s + v.1^m : ℂ)

@[expose] def NoMultiple (F : Surface E X) : Prop :=
  ∀ s ∈ punctures F, ∀ k : ℕ, 1 < k → ∃ m, Nonempty (Branch F s m) ∧ ¬ k ∣ m

@[expose] def Discriminant (F : Surface E X) : Prop :=
  ∀ s ∈ punctures F, ∃ x, F.π x = (s:Base) ∧ mfderiv 𝓘(ℂ, E) 𝓘(ℂ) F.π x = 0

theorem Two.ramified (D : Plane →L[ℂ] Plane) (L : Plane →L[ℂ] ℂ) (a : ℂ)
    (h : ∀ v, L (D v) = a * v.1) : a • D vert = D.det • rot L := by
  have h₁ : (D horiz).1 * L horiz + (D horiz).2 * L vert = a :=
    (eval L _).symm.trans ((h horiz).trans (mul_one _))
  have h₂ : (D vert).1 * L horiz + (D vert).2 * L vert = 0 :=
    (eval L _).symm.trans ((h vert).trans (mul_zero _))
  rw [det]
  ext1 <;> simp only [rot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination -(D vert).1 * h₁ + (D horiz).1 * h₂
  · linear_combination -(D vert).2 * h₁ + (D horiz).2 * h₂

namespace Branch

variable (S : Symplectic E X) (R : Branch F s m)

@[expose] def p := R.d.e.symm
@[expose] def c := S.c (R.p 0)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem hol (h : v ∈ R.d.e.target) : ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω R.p v :=
  R.d.inv v h

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem jac_ne (hv : v ∈ R.d.e.target) : S.jac R.p v ≠ 0 :=
  S.nonzero (R.hol hv) (R.d.hol _ (R.d.e.map_target hv))
    ((R.d.e.open_target.eventually_mem hv).mono fun _ h => R.d.e.right_inv h)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem nearby : ∀ᶠ v in 𝓝 (0:Plane), v ∈ R.d.e.target ∧ R.p v ∈ (R.c S).e.source ∧
    ∀ᶠ u in 𝓝 v, F.π (R.p u) = (s + u.1^m : ℂ) :=
  (R.d.e.open_target.eventually_mem R.mem).and
    (((R.hol R.mem).continuousAt.eventually ((R.c S).e.open_source.eventually_mem (S.cover _))).and
      (eventually_eventually_nhds.mpr R.power))

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem derivative (hv : v ∈ R.d.e.target) (hc : R.p v ∈ (R.c S).e.source)
    (he : ∀ᶠ u in 𝓝 v, F.π (R.p u) = (s + u.1^m : ℂ)) :
    ((m:ℂ) * v.1^(m-1)) • fderiv ℂ ((R.c S).e ∘ R.p) v vert =
      S.jac R.p v • (R.c S).Z F ((R.c S).e (R.p v)) := by
  let d := R.c S
  have hp := R.hol hv
  have h : d.base F ∘ (d.e ∘ R.p) =ᶠ[𝓝 v] fun u => s + u.1^m := by
    filter_upwards [d.undo hc hp.continuousAt,he] with w hw hw'
    change ArchimedeanHeightPairing.Sphere.affineChart (F.π ((d.e.symm ∘ d.e ∘ R.p) w)) = _
    rw [hw,hw',ArchimedeanHeightPairing.Sphere.affineChart_coe]
  have e := h.fderiv_eq (𝕜 := ℂ)
  have hf := d.hol_base hc he.self_of_nhds
  rw [fderiv_comp v (f := d.e ∘ R.p) (hf.differentiableAt (by simp))
    ((d.rep hc hp).differentiableAt (by simp)),
    ((hasFDerivAt_fst.pow m).const_add s).fderiv, nsmul_eq_mul] at e
  rw [S.jac_chart hp hc]
  exact ramified _ _ _ fun u => congrArg (fun L => L u) e

end Branch
end Elliptic
end ArchimedeanHeightPairing
