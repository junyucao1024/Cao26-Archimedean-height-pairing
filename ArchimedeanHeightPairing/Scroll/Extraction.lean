module

public import ArchimedeanHeightPairing.Scroll.Tensor
import Mathlib.Tactic

/-!
# Recovery of the base, the plane cubic, and the exceptional direction
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Scroll

open ArchimedeanHeightPairing.Cubic Polarization Projectivization


variable {n : ℕ} {b d : Fin 2} {i j : Fin 3} {s w : ℂ} {p e : P2}


abbrev Raw := ℂ × P2 × P2
abbrev R := 𝓘(ℂ).prod (P.prod P)

@[expose] def chart (n : ℕ) (b : Fin 2) (x : Raw) : Space :=
  embed n b x.1 x.2.1 x.2.2

@[expose] def extract (b : Fin 2) (i j : Fin 3) (z : Space) : Raw :=
  let u := vec z (index (b,0,i,j))
  (u (index (b,1,i,j)), line (fun k => u (index (b,0,k,j))), line (fun k => u (index (b,0,i,k))))

theorem extract_embed (hi : p.rep i ≠ 0) (hj : e.rep j ≠ 0) :
    extract b i j (embed n b s p e) = (s,p,e) := by
  have h := mul_ne_zero hi hj
  simp only [extract,embed,vec_mk _ (Eq.refl _),first,next,Pi.smul_apply,smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · field_simp
  · rw [show (fun k => (p.rep i * e.rep j)⁻¹ * (p.rep k * e.rep j)) =
        (p.rep i)⁻¹ • p.rep by ext k; simp only [Pi.smul_apply,smul_eq_mul]; field_simp,
        line_smul (inv_ne_zero hi),line_rep]
  · rw [show (fun k => (p.rep i * e.rep j)⁻¹ * (p.rep i * e.rep k)) =
        (e.rep j)⁻¹ • e.rep by ext k; simp only [Pi.smul_apply,smul_eq_mul]; field_simp,
        line_smul (inv_ne_zero hj),line_rep]

theorem left {x : Raw} (h : (chart n b x).rep (index (b,0,i,j)) ≠ 0) :
    extract b i j (chart n b x) = x :=
  extract_embed (embed_coord.mp h).1 (embed_coord.mp h).2

theorem injective (n : ℕ) (b : Fin 2) : Function.Injective (chart n b) := by
  intro x y he
  obtain ⟨i,hi⟩ := exists_coord x.2.1
  obtain ⟨j,hj⟩ := exists_coord x.2.2
  have h : (chart n b x).rep (index (b,0,i,j)) ≠ 0 := embed_coord.mpr ⟨hi,hj⟩
  exact (left h).symm.trans ((congrArg (extract b i j) he).trans (left (he ▸ h)))

theorem extract_hol {z : Space} (h : z.rep (index (b,0,i,j)) ≠ 0) :
    ContMDiffAt J R ω (extract b i j) z := by
  have hc := contMDiffAt_pi_module_iff.mp (vec_hol h)
  refine (hc _).prodMk ((line_hol (contMDiffAt_pi_module_iff.mpr
    (fun k => hc (index (b,0,k,j)))) ?_).prodMk
    (line_hol (contMDiffAt_pi_module_iff.mpr (fun k => hc (index (b,0,i,k)))) ?_))
  · intro he
    exact one_ne_zero ((vec_self h).symm.trans (congrFun he i))
  · intro he
    exact one_ne_zero ((vec_self h).symm.trans (congrFun he j))

variable {A H M : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace H] {I : ModelWithCorners ℂ A H} [TopologicalSpace M]
    [ChartedSpace H M] {x : M}

theorem embed_hol {a : M → ℂ} {u v : M → P2} (n : ℕ) (b : Fin 2)
    (ha : ContMDiffAt I 𝓘(ℂ) ω a x) (hu : ContMDiffAt I P ω u x)
    (hv : ContMDiffAt I P ω v x) :
    ContMDiffAt I J ω (fun y => embed n b (a y) (u y) (v y)) x := by
  obtain ⟨U,hU,eU⟩ := exists_contMDiffAt_eventually_eq_mk hu
  obtain ⟨V,hV,eV⟩ := exists_contMDiffAt_eventually_eq_mk hv
  have h : ContMDiffAt I 𝓘(ℂ,Long) ω (fun y => tensor n b (a y) (U y) (V y)) x := by
    apply contMDiffAt_pi_module_iff.mpr
    intro k
    exact ((ha.pow _).mul (contMDiffAt_pi_module_iff.mp hU _)).mul
      (contMDiffAt_pi_module_iff.mp hV _)
  apply contMDiffAt_of_eventually_eq_mk h
  filter_upwards [eU,eV] with y ⟨un,ue⟩ ⟨vn,ve⟩
  refine ⟨tensor_ne n b (a y) un vn,?_⟩
  rw [ue,ve,←line_mk un,←line_mk vn]
  exact embed_line n b (a y) un vn

theorem chart_hol (n : ℕ) (b : Fin 2) : ContMDiff R J ω (chart n b) := by
  intro y
  have h : ContMDiffAt R (P.prod P) ω Prod.snd y := contMDiffAt_snd
  exact embed_hol n b contMDiffAt_fst h.fst h.snd

end ArchimedeanHeightPairing.Scroll
