module

public import ArchimedeanHeightPairing.Weierstrass.Manifold
import Mathlib.Tactic

/-!
# Connectedness of a branched double cover of the affine line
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


namespace DoubleCover

variable {F : ℂ → ℂ} {U V : Set Plane}

@[expose] def curve (F : ℂ → ℂ) : Set Plane := {x | x.2 ^ 2 = F x.1}
@[expose] def rows (F : ℂ → ℂ) (U : Set Plane) := {u | ∃ z : ℂ, z^2 = F u ∧ (u,z) ∈ U}

theorem open_rows (hc : Continuous F) (ho : IsOpen U) : IsOpen (rows F U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro u ⟨z,hz,hu⟩
  obtain ⟨S,hS,T,hT,h⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hu)
  have hm : (fun w : ℂ => w^2) '' T ∈ 𝓝 (F u) := by
    rw [←hz]
    exact (Complex.isOpenQuotientMap_pow 2).isOpenMap.image_mem_nhds hT
  filter_upwards [hS,hc.continuousAt.preimage_mem_nhds hm] with y hy hy'
  obtain ⟨w,hw,he⟩ := hy'
  exact ⟨w,he,h ⟨hy,hw⟩⟩

theorem clopen_rows (hc : Continuous F) (ho : IsOpen U) (hp : IsOpen V)
    (h : curve F ⊆ U ∪ V) (hd : curve F ∩ (U ∩ V) = ∅) : IsClopen (rows F U) := by
  let τ : Plane → Plane := fun x => (x.1,-x.2)
  have ht : Continuous τ := by unfold τ; fun_prop
  have he : (rows F U)ᶜ = rows F (V ∩ τ ⁻¹' V) := by
    ext x
    constructor
    · intro hn
      have hm (z : ℂ) (hz : z ^ 2 = F x) : (x,z) ∈ V :=
        (h (show (x,z) ∈ curve F from hz)).resolve_left fun hu => hn ⟨z,hz,hu⟩
      obtain ⟨z,hz⟩ := (Complex.isOpenQuotientMap_pow 2).surjective (F x)
      exact ⟨z,hz,hm _ hz,hm (-z) (by rw [neg_sq]; exact hz)⟩
    rintro ⟨z,hz,hv,hv'⟩ ⟨w,hw,hu⟩
    have hm : (x,w) ∈ V := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans hz.symm) with rfl|rfl
      · exact hv
      · exact hv'
    exact (show (curve F ∩ (U ∩ V)).Nonempty from ⟨(x,w),hw,hu,hm⟩).ne_empty hd
  exact ⟨isOpen_compl_iff.mp (by rw [he]; exact open_rows hc (hp.inter (hp.preimage ht))),open_rows hc ho⟩

theorem connected (hc : Continuous F) (hz : ∃ x, F x = 0) : IsConnected (curve F) := by
  obtain ⟨x,hx⟩ := hz
  have ha : (x,0) ∈ curve F := by simp [curve,hx]
  refine ⟨⟨_,ha⟩,isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro U V hU hV h hd
  have hc' : ∀ (A B : Set Plane), IsOpen A → IsOpen B → curve F ⊆ A ∪ B →
      curve F ∩ (A ∩ B) = ∅ → (x,0) ∈ B → curve F ⊆ B := by
    intro A B ho hp hh he hb a ha'
    refine (hh ha').resolve_left fun hu => ?_
    have hr := (clopen_rows hc ho hp hh he).eq_univ ⟨a.1,a.2,ha',hu⟩
    obtain ⟨z,hz,hu'⟩ := (show x ∈ rows F A by rw [hr]; trivial)
    rw [hx] at hz
    have : z = 0 := (sq_eq_zero_iff).mp hz
    subst z
    exact (show (curve F ∩ (A ∩ B)).Nonempty from ⟨(x,0),ha,hu',hb⟩).ne_empty he
  rcases h ha with h'|h'
  · exact Or.inl (hc' V U hV hU (by rwa [union_comm]) (by rwa [inter_comm V]) h')
  · exact Or.inr (hc' U V hU hV h hd h')

open Polynomial in
theorem branch (a b c : ℂ) : ∃ x : ℂ, x ^ 3 + b * x + c + (a * x / 2)^2 = 0 := by
  let P : Polynomial ℂ := Polynomial.X^3 + C b * Polynomial.X + C c +
    (C a * Polynomial.X * C ((2:ℂ)⁻¹)) ^ 2
  have hp : P.natDegree = 3 := by
    unfold P
    compute_degree!
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P (by
    have hn : P ≠ 0 := fun e => by simp [e] at hp
    rw [degree_eq_natDegree hn,hp]
    norm_num)
  refine ⟨x,?_⟩
  simpa [IsRoot.def,P,div_eq_mul_inv] using hx

end DoubleCover

end ArchimedeanHeightPairing.Weierstrass
