module

public import ArchimedeanHeightPairing.Elliptic.Locus
import Mathlib.Tactic

/-!
# Detection of nonflat fibres near a singular value

At a critical point the Hamiltonian vector vanishes. At a smooth point
of a multiplicity-one component it does not. Openness of π puts points
near both on the very same smooth fibre, so a positive metric cannot
be flat on every nearby fibre. No hypothesis on the other components
of that singular fibre is used.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {s w z : ℂ} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

variable {x : X} {u v : Plane} {p : Plane → X}

/-- A critical value whose fibre also has a submersion point.
The affine coordinate can be chosen to contain this value. -/
@[expose] def Mixed (F : Surface E X) : Prop :=
  ∃ (s : ℂ) (x y : X), F.π x = (s:Base) ∧ F.π y = (s:Base) ∧
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ) F.π x = 0 ∧ mfderiv 𝓘(ℂ, E) 𝓘(ℂ) F.π y ≠ 0

namespace Coordinate

variable (d : Coordinate E X)

theorem critical (hx : x ∈ d.e.source) (hs : F.π x = (s:Base)) :
    d.Z F (d.e x) = 0 ↔ mfderiv 𝓘(ℂ, E) 𝓘(ℂ) F.π x = 0 := by
  have hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω ArchimedeanHeightPairing.Sphere.affineChart (F.π x) := by
    rw [hs, ← ArchimedeanHeightPairing.Sphere.chartAt_coe s]
    exact contMDiffOn_chart.contMDiffAt ((chartAt ℂ (s:Base)).open_source.mem_nhds
      (mem_chart_source ℂ _))
  have he : mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ) (d.base F) (d.e x) =
      (fderiv ℂ (d.base F) (d.e x) : Plane →L[ℂ] ℂ) := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [d.zero_iff]
  constructor
  · intro hz
    have ht : F.π =ᶠ[𝓝 x] OnePoint.some ∘ d.base F ∘ d.e := by
      filter_upwards [d.e.open_source.eventually_mem hx,
        (d.e.continuousAt hx).eventually (d.finite_near hx hs)] with y hy hv
      simpa only [d.e.left_inv hy,Function.comp_apply] using hv.2
    have hb := (d.hol_base hx hs).contMDiffAt
    have h₁ : mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ) (d.base F) (d.e x) = 0 := he.trans hz
    rw [ht.mfderiv_eq, mfderiv_comp x
      ((ArchimedeanHeightPairing.Sphere.contMDiff_coe _).mdifferentiableAt (by simp))
      ((hb.comp x (d.hol _ hx)).mdifferentiableAt (by simp)),
      mfderiv_comp x (hb.mdifferentiableAt (by simp))
      ((d.hol _ hx).mdifferentiableAt (by simp)), h₁]
    exact ContinuousLinearMap.ext fun _ => by simp
  · intro hm
    have ha : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) (ArchimedeanHeightPairing.Sphere.affineChart ∘ F.π)
        (d.e.symm (d.e x)) := by
      rw [d.e.left_inv hx]
      exact (hf.comp x (F.hol _)).mdifferentiableAt (by simp)
    have h := mfderiv_comp (d.e x) ha ((d.inv _ (d.e.map_source hx)).mdifferentiableAt (by simp))
    have hz : mfderiv 𝓘(ℂ, E) 𝓘(ℂ) (ArchimedeanHeightPairing.Sphere.affineChart ∘ F.π) (d.e.symm (d.e x)) = 0 := by
      rw [d.e.left_inv hx, mfderiv_comp x (hf.mdifferentiableAt (by simp))
        ((F.hol _).mdifferentiableAt (by simp)), hm]
      exact ContinuousLinearMap.ext fun _ => by simp
    rw [hz] at h
    exact he.symm.trans (h.trans (ContinuousLinearMap.ext fun _ => rfl))

end Coordinate

variable [IsManifold 𝓘(ℂ, E) ω X] [CompactSpace X] {Ω : Form E X}

theorem nonflat (S : Symplectic E X) (hu : Uniformized F) (h : Mixed F)
    (hΩ : Ω.Positive) : ∃ (C : Patch F) (r : ℂ), r ∈ C.U ∧ ¬ C.Flat Ω r := by
  obtain ⟨s,x,y,hx,hy,h₀,h₁⟩ := h
  have z₀ := ((S.c x).critical (S.cover x) hx).mpr h₀
  have z₁ := mt ((S.c y).critical (S.cover y) hy).mp h₁
  have hx' := (S.c x).length_zero Ω z₀
  have hy' := (S.c y).length_pos hΩ (S.cover y) z₁
  obtain ⟨a,ha,hb⟩ := exists_between hy'
  have h₂ := (S.c x).near_image (S.cover x) hx
    (((S.c x).length_cont Ω (S.cover x) hx).eventually (gt_mem_nhds (hx'.trans_lt ha)))
  have h₃ := (S.c y).near_image (S.cover y) hy
    (((S.c y).length_cont Ω (S.cover y) hy).eventually (lt_mem_nhds hb))
  obtain ⟨r,⟨⟨v,hv,hv',hv''⟩,⟨w,hw,hw',hw''⟩⟩,hr⟩ :=
    mem_closure_iff_nhds.mp (dense_locus F s) _ (h₂.and h₃)
  obtain ⟨C,hc⟩ := hu _ hr
  exact ⟨C,r,hc,fun hf => (lt_trans hv'' hw'').ne (S.same_length hc hf hv hw hv' hw')⟩

end Elliptic
end ArchimedeanHeightPairing
