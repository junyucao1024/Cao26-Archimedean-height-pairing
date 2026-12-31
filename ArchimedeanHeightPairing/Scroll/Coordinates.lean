module

public import ArchimedeanHeightPairing.Cubic.Plane
public import ArchimedeanHeightPairing.Embedded.Inclusion
import Mathlib.Tactic

/-!
# Normalized homogeneous coordinates and affine patches
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Scroll

open ArchimedeanHeightPairing.Cubic Polarization Projectivization

abbrev Vec2 := Fin 2 → ℂ
abbrev P := 𝓘(ℂ,Vec2)


variable {n : ℕ} {v : V n} {p : CP n} {i : Fin (n+1)}
variable {A H M : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace H] {I : ModelWithCorners ℂ A H} [TopologicalSpace M]
    [ChartedSpace H M] {x : M}


/-- A holomorphic vector representative on the standard open `pᵢ ≠ 0`. -/
@[expose] def vec (p : CP n) (i : Fin (n+1)) : V n := (p.rep i)⁻¹ • p.rep

theorem vec_apply (p : CP n) (i j : Fin (n+1)) : vec p i j = (p.rep i)⁻¹ * p.rep j := rfl

theorem rep_multiple (hv : v ≠ 0) (he : p = mk ℂ v hv) :
    ∃ c : ℂ, c ≠ 0 ∧ p.rep = c • v := by
  obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ℂ _ _ p.rep_ne_zero hv).mp ((mk_rep p).trans he)
  refine ⟨c,?_,hc.symm⟩
  rintro rfl
  exact p.rep_ne_zero (hc.symm.trans (zero_smul ℂ v))

theorem coord_ne (hv : v ≠ 0) (he : p = mk ℂ v hv) (i : Fin (n+1)) :
    p.rep i ≠ 0 ↔ v i ≠ 0 := by
  obtain ⟨c,hc,hr⟩ := rep_multiple hv he
  simp [hr,hc]

theorem vec_mk (hv : v ≠ 0) (he : p = mk ℂ v hv) (i : Fin (n+1)) :
    vec p i = (v i)⁻¹ • v := by
  obtain ⟨c,hc,hr⟩ := rep_multiple hv he
  rw [vec,hr,Pi.smul_apply,smul_eq_mul,smul_smul,mul_inv_rev,inv_mul_cancel_right₀ hc]

theorem exists_coord (p : CP n) : ∃ i, p.rep i ≠ 0 :=
  Function.ne_iff.mp p.rep_ne_zero

theorem coord_open (hi : p.rep i ≠ 0) : ∀ᶠ y in 𝓝 p, y.rep i ≠ 0 :=
  ((isOpen_affineOpen i).eventually_mem ((mem_affineOpen_iff i p).mpr hi)).mono
    fun _ hy => (mem_affineOpen_iff _ _).mp hy

theorem vec_self (hi : p.rep i ≠ 0) : vec p i i = 1 := inv_mul_cancel₀ hi

theorem vec_ne (hi : p.rep i ≠ 0) : vec p i ≠ 0 :=
  smul_ne_zero (inv_ne_zero hi) p.rep_ne_zero

theorem vec_hol (hi : p.rep i ≠ 0) :
    ContMDiffAt 𝓘(ℂ,Fin n → ℂ) 𝓘(ℂ,V n) ω (fun y => vec y i) p := by
  have hp : ContMDiffAt 𝓘(ℂ,Fin n → ℂ) 𝓘(ℂ,Fin n → ℂ) ω id p := contMDiffAt_id
  obtain ⟨v,hv,he⟩ := exists_contMDiffAt_eventually_eq_mk hp
  obtain ⟨hn,he'⟩ := he.self_of_nhds
  have hu : v p i ≠ 0 := (coord_ne hn he' i).mp hi
  apply (((contMDiffAt_pi_module_iff.mp hv i).inv₀ hu).smul hv).congr_of_eventuallyEq
  filter_upwards [he] with q hq
  exact vec_mk hq.1 hq.2 i

theorem line_hol {f : M → Triple} (hf : ContMDiffAt I 𝓘(ℂ,Triple) ω f x)
    (hn : f x ≠ 0) : ContMDiffAt I P ω (fun y => line (f y)) x :=
  contMDiffAt_of_eventually_eq_mk hf ((hf.continuousAt.eventually_ne hn).mono
    fun _ hy => ⟨hy,line_mk hy⟩)

theorem vec_line {p : P2} {i : Fin 3} (hi : p.rep i ≠ 0) :
    line (vec p i) = p := by
  rw [vec,line_smul (inv_ne_zero hi),line_rep]

theorem vec_triple {v : Triple} (hv : v ≠ 0) (i : Fin 3) :
    vec (line v) i = (v i)⁻¹ • v := vec_mk hv (line_mk hv) i

theorem line_coord {v : Triple} (hv : v ≠ 0) (i : Fin 3) :
    (line v).rep i ≠ 0 ↔ v i ≠ 0 := coord_ne hv (line_mk hv) i

theorem pair_vec (u v : ℂ) : vec (pair u v) 2 = ![u,v,1] := by
  rw [← line_pair,vec_triple (by intro he; simpa using congrFun he 2)]
  simp

theorem pair_last (u v : ℂ) : (pair u v).rep 2 ≠ 0 := by
  rw [← line_pair,line_coord (by intro he; simpa using congrFun he 2)]
  simp

theorem pair_of_last {p : P2} (hp : p.rep 2 ≠ 0) :
    pair (vec p 2 0) (vec p 2 1) = p := by
  rw [← line_pair,show ![vec p 2 0,vec p 2 1,1] = vec p 2 by
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact (vec_self hp).symm,vec_line hp]

theorem triple_hol {u v w : M → ℂ} (hu : ContMDiffAt I 𝓘(ℂ) ω u x)
    (hv : ContMDiffAt I 𝓘(ℂ) ω v x) (hw : ContMDiffAt I 𝓘(ℂ) ω w x) :
    ContMDiffAt I 𝓘(ℂ,Triple) ω (fun y => ![u y,v y,w y]) x := by
  apply contMDiffAt_pi_module_iff.mpr
  intro i
  fin_cases i
  · exact hu
  · exact hv
  · exact hw

theorem pair_hol {u v : M → ℂ} (hu : ContMDiffAt I 𝓘(ℂ) ω u x)
    (hv : ContMDiffAt I 𝓘(ℂ) ω v x) :
    ContMDiffAt I P ω (fun y => pair (u y) (v y)) x :=
  contMDiffAt_of_eventually_eq_mk (triple_hol hu hv
    (contMDiffAt_const (c := (1:ℂ)))) (Eventually.of_forall fun _ =>
      ⟨by intro he; simpa using congrFun he 2,rfl⟩)

end ArchimedeanHeightPairing.Scroll
