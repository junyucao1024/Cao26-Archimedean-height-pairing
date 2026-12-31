module

public import ArchimedeanHeightPairing.Polarization.Pullback
public import ArchimedeanHeightPairing.Fibre.Param
import Mathlib.Tactic

/-!
# Kähler frames induced by a projective immersion
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Polarization

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ω X]


variable {n : ℕ} {p : X → CP n} {u : X → V n} {x : X}

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem injective_of_inverse {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {f : X → Y} {g : Y → X}
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,B) ω f x) (hg : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,E) ω g (f x))
    (he : g ∘ f =ᶠ[𝓝 x] id) : Function.Injective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x) := by
  have h := he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ,E))
  rw [mfderiv_comp _ (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),
    mfderiv_id] at h
  intro v w e
  have h' (a : TangentSpace 𝓘(ℂ,E) x) :
      mfderiv 𝓘(ℂ,B) 𝓘(ℂ,E) g (f x) (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x a) = (a : E) :=
    congrArg (fun L => L a) h
  exact (h' v).symm.trans ((congrArg _ e).trans (h' w))

theorem in_coordinates (hu : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,V n) ω u x)
    (he : Represents p u x) :
    ContDiffAt ℂ ω (u ∘ (chartAt E x).symm) (chartAt E x x) ∧
    Represents (p ∘ (chartAt E x).symm) (u ∘ (chartAt E x).symm) (chartAt E x x) := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hi : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω e.symm (e x) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  exact ⟨(hu.comp_of_eq hi (e.left_inv hx)).contDiffAt,
    (show Tendsto e.symm (𝓝 (e x)) (𝓝 x) by simpa only [e.left_inv hx] using
      hi.continuousAt.tendsto).eventually he⟩

/-- The frame domains allow any local holomorphic choice of homogeneous coordinates. -/
@[expose] def frames (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (p : X → CP n) : Set (Frame X) :=
  {A | ∃ u : X → V n, A.pot = fs ∘ (hilb n ∘ u) ∧
    ∀ y ∈ A.domain, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,V n) ω u y ∧ Represents p u y}

theorem cover (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,Fin n → ℂ) ω p) (x : X) :
    ∃ A ∈ frames E p, x ∈ A.domain := by
  obtain ⟨u,hu,he⟩ := Projectivization.exists_contMDiffAt_eventually_eq_mk (hp x)
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp
    ((holomorphic_near hu).and (eventually_eventually_nhds.mpr he))
  have hc : ContinuousOn (fs ∘ (hilb n ∘ u)) U := by
    intro y hy
    have h := hU hy
    exact ((fs_smooth (hilb_ne h.2.self_of_nhds.1)).continuousAt.comp (f := hilb n ∘ u)
      ((hilb n).continuous.continuousAt.comp (f := u) h.1.continuousAt)).continuousWithinAt
  exact ⟨⟨U,ho,_,hc⟩,⟨u,rfl,fun _ hy => hU hy⟩,hx⟩

theorem background (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,Fin n → ℂ) ω p)
    (hm : ∀ x, Function.Injective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,Fin n → ℂ) p x)) :
    Background E (frames E p) := by
  refine ⟨⟨cover hp,?_,?_⟩,?_⟩
  · rintro A ⟨u,hu,he⟩ x hx
    obtain ⟨hc,hr⟩ := in_coordinates (he x hx).1 (he x hx).2
    rw [hu]
    exact smooth hc hr.self_of_nhds.1
  · rintro A ⟨u,hu,he⟩ B ⟨w,hw,hi⟩ x ⟨hx,hy⟩ v
    obtain ⟨hc,hr⟩ := in_coordinates (he x hx).1 (he x hx).2
    obtain ⟨hd,hs⟩ := in_coordinates (hi x hy).1 (hi x hy).2
    rw [hu,hw]
    exact agree hc hd hr hs v
  · rintro A ⟨u,hu,he⟩ x hx v hv
    obtain ⟨hc,hr⟩ := in_coordinates (he x hx).1 (he x hx).2
    rw [hu]
    refine positive hc hr ?_ hv
    let e := chartAt E x
    have h : x ∈ e.source := mem_chart_source _ _
    have hi : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω e.symm (e x) :=
      contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source h))
    have hj : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω e (e.symm (e x)) :=
      contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (e.map_target (e.map_source h)))
    have hk := injective_of_inverse hi hj
      (show e ∘ e.symm =ᶠ[𝓝 (e x)] id from
        (e.open_target.eventually_mem (e.map_source h)).mono fun _ hy => e.right_inv hy)
    rw [mfderiv_comp _ ((hp _).mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))]
    exact (hm _).comp hk

end ArchimedeanHeightPairing.Polarization
