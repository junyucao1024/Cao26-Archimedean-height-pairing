module

public import ArchimedeanHeightPairing.Weierstrass.DoubleCover
import Mathlib.Tactic

/-!
# Connectedness of every projective cubic and of the exceptional conic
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

open Hypersurface ArchimedeanHeightPairing.NonHolder.AppendixC.BlowupI2
variable {q : Three}


@[expose] def finitePart (n : ℕ) (b : Fin 2) (s : ℂ) : Set P2 :=
  {p | On (W n b s) p ∧ p ≠ origin}

theorem connected_affine (n : ℕ) (b : Fin 2) (s : ℂ) : IsConnected (finitePart n b s) := by
  let C := W n b s
  let F := fun x : ℂ => x^3 + C.a₄ * x + C.a₆ + (C.a₁ * x / 2)^2
  let f : Plane → P2 := fun q => pair q.1 (q.2 - C.a₁ * q.1 / 2)
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact (pair_hol (I := 𝓘(ℂ,Plane)) (x := q) contDiffAt_fst.contMDiffAt
      (show ContDiffAt ℂ ω (fun a : Plane => a.2 - C.a₁*a.1/2) q by fun_prop).contMDiffAt).continuousAt
  have he : finitePart n b s = f '' (DoubleCover.curve F) := by
    ext p
    constructor
    · rintro ⟨hp,hn⟩
      obtain ⟨u,v,rfl⟩ := (options hp).resolve_left hn
      refine ⟨(u,v + C.a₁*u/2),?_,by simp [f]⟩
      have h := on_affine.mp hp
      change v^2 + C.a₁ * u * v - (u^3 + C.a₄*u + C.a₆) = 0 at h
      change (v + C.a₁*u/2)^2 = F u
      unfold F
      linear_combination h
    rintro ⟨⟨u,z⟩,hz,rfl⟩
    refine ⟨on_affine.mpr ?_,pair_ne_origin _ _⟩
    change z ^ 2 = u^3 + C.a₄*u + C.a₆ + (C.a₁*u/2)^2 at hz
    change (z-C.a₁*u/2)^2 + C.a₁*u*(z-C.a₁*u/2) - (u^3+C.a₄*u+C.a₆) = 0
    linear_combination hz
  rw [he]
  exact (DoubleCover.connected (F := F) (by unfold F; fun_prop)
    (DoubleCover.branch _ _ _)).image _ hc.continuousOn

theorem pole_hol {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {x : M} {U V : M → ℂ}
    (hu : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω U x) (hv : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω V x) :
    ContMDiffAt 𝓘(ℂ,E) P ω (fun a => pole (U a) (V a)) x :=
  line_hol (triple_hol hu (contMDiffAt_const (c := (1 : ℂ))) hv) (pole_ne _ _)

theorem near_origin (n : ℕ) (b : Fin 2) (s : ℂ) :
    origin ∈ closure (finitePart n b s) := by
  let F : Plane → ℂ := fun q => sectionEq n b (s,q)
  have ha : AnalyticAt ℂ F (0,0) :=
    (Kind.analytic n b .infinity (s,0,0)).comp (f := fun q : Plane => (s,q))
      (analyticAt_const.prod analyticAt_id)
  have hd : HasDerivAt (fun v : ℂ => F (0,v)) 1 0 := by
    have hh : AnalyticAt ℂ (fun v : ℂ => F (0,v)) 0 :=
      ha.comp (f := fun v : ℂ => (0,v)) (analyticAt_const.prod analyticAt_id)
    have he : deriv (fun v : ℂ => F (0,v)) 0 = 1 := by
      change partialAt (sectionEq n b) 2 (s,0,0) = 1
      simp [section_v]
    exact he ▸ hh.differentiableAt.hasDerivAt
  obtain ⟨g,hg,hg₀,hg',_⟩ := Cubic.implicit_value ha hd one_ne_zero
    (show F (0,0) = 0 by simp [F,sectionEq])
  have ht : Tendsto (fun u => pole u (g u)) (𝓝[≠] (0:ℂ)) (𝓝 origin) := by
    have hc := (pole_hol (E := ℂ) contMDiffAt_id hg.contDiffAt.contMDiffAt).continuousAt.tendsto
    simp only [id_eq,hg₀,pole,line_origin] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  filter_upwards [eventually_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hg']
    with u hu he
  refine ⟨on_section.mpr he,fun h => hu ?_⟩
  have h' := congrArg (fun p : P2 => vec p 1 0) h
  simpa [pole_vec,origin_vec] using h'

theorem connected_cubic (n : ℕ) (b : Fin 2) (s : ℂ) :
    IsConnected {p | On (W n b s) p} := by
  refine (connected_affine n b s).subset_closure (fun _ h => h.1) ?_
  intro p h
  by_cases he : p = origin
  · rw [he]
    exact near_origin _ _ _
  exact subset_closure ⟨h,he⟩

end ArchimedeanHeightPairing.Weierstrass
