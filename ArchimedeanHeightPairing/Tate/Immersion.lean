module

public import ArchimedeanHeightPairing.Tate.Additive
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
import Mathlib.Tactic

/-!
# A fibrewise injective parametrization is a local chart
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Tate

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open ArchimedeanHeightPairing.NonHolder.Core Elliptic

variable {F : Surface E X} {P : Over E F.π} {n : ℕ} {ε δ r R : ℝ} {μ ψ : ℂ → ℂ}
    {s w z : ℂ} {d : F.Chart ↑(0 : ℂ)}


variable {π : X → ℂ} {p : Plane → X}

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem base_derivative (hp : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω p (s,z))
    (ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω π (p (s,z)))
    (he : π ∘ p =ᶠ[𝓝 (s,z)] Prod.fst) (v : Plane) :
    mfderiv 𝓘(ℂ,E) 𝓘(ℂ) π (p (s,z)) (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ,E) p (s,z) v) = v.1 := by
  have h := he.mfderiv_eq (I := 𝓘(ℂ,Plane)) (I' := 𝓘(ℂ))
  rw [mfderiv_comp _ (ha.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,fderiv_fst] at h
  exact congrArg (fun L => L v) h

theorem vertical_coordinate (L : E ≃L[ℂ] (Fin 2 → ℂ))
    (hp : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω p (s,z))
    (ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω π (p (s,z)))
    (he : π ∘ p =ᶠ[𝓝 (s,z)] Prod.fst)
    (hi : ∃ U ∈ 𝓝 z, InjOn (fun w => p (s,w)) U) :
    ∃ f : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω f (p (s,z)) ∧
      deriv (fun w => f (p (s,w))) z ≠ 0 := by
  obtain ⟨B,hB⟩ := Box.of_surjective (n := 1) L ha
    (fun a => ⟨_,base_derivative hp ha he (a,0)⟩)
  let f := toLine.symm ∘ Prod.snd ∘ B.chart
  have hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω f (p (s,z)) :=
    toLine.symm.contDiff.contDiffAt.contMDiffAt.comp _ (contDiffAt_snd.contMDiffAt.comp _
      (B.forward.contMDiffAt (B.chart.open_source.mem_nhds hB)))
  have hc : ContDiffAt ℂ ω (fun w : ℂ => (s,w)) z := contDiffAt_const.prodMk contDiffAt_id
  have hu := (hf.comp _ hp).comp (f := fun w => (s,w)) z hc.contMDiffAt
  refine ⟨f,hf,(TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hu.contDiffAt.analyticAt).mp ?_⟩
  obtain ⟨U,hU,h⟩ := hi
  have hh : ∀ᶠ w in 𝓝 z, w ∈ U ∧ p (s,w) ∈ B.chart.source ∧ π (p (s,w)) = s :=
    (eventually_mem_set.mpr hU).and (hc.continuousAt.eventually
      ((hp.continuousAt.eventually (B.chart.open_source.eventually_mem hB)).and he))
  refine ⟨_,hh,?_⟩
  intro a ha' b hb' hab
  apply h ha'.1 hb'.1
  apply B.chart.injOn ha'.2.1 hb'.2.1
  exact Prod.ext (by rw [B.base _ ha'.2.1,B.base _ hb'.2.1,ha'.2.2,hb'.2.2])
    (toLine.symm.injective hab)

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem vertical_derivative {f : X → ℂ}
    (hp : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω p (s,z))
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω f (p (s,z))) (v : ℂ) :
    mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f (p (s,z)) (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ,E) p (s,z) (0,v)) =
      v * deriv (fun w => f (p (s,w))) z := by
  have hh := (hf.comp _ hp).contDiffAt.differentiableAt (by simp)
  have hd := hh.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)
  have h := mfderiv_comp (s,z) (hf.mdifferentiableAt (by simp))
    (hp.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  refine (congrArg (fun L => L (0,v)) h.symm).trans ?_
  change fderiv ℂ (f ∘ p) (s,z) (0,v) = v * deriv ((f ∘ p) ∘ Prod.mk s) z
  rw [← fderiv_apply_one_eq_deriv,hd.fderiv,ContinuousLinearMap.comp_apply]
  exact (congrArg (fderiv ℂ (f ∘ p) (s,z))
    (show ((0,v):Plane) = v • ContinuousLinearMap.inr ℂ ℂ ℂ 1 by ext <;> simp)).trans
    (map_smul _ v _)

theorem chart_of_injective (L : E ≃L[ℂ] (Fin 2 → ℂ))
    (hp : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω p (s,z))
    (ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω π (p (s,z)))
    (he : π ∘ p =ᶠ[𝓝 (s,z)] Prod.fst)
    (hi : ∃ U ∈ 𝓝 z, InjOn (fun w => p (s,w)) U) :
    IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω p (s,z) := by
  let := L.symm.toLinearEquiv.finiteDimensional
  obtain ⟨U,hU,ho,hm⟩ := _root_.mem_nhds_iff.mp (holomorphic_near hp)
  have hc : ContMDiffOn 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω p U :=
    fun _ hy => (hU hy).contMDiffWithinAt
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hc ho hm
    BoundarylessManifold.isInteriorPoint (by simp) ?_ ?_
  · obtain ⟨f,hf,hd⟩ := vertical_coordinate L hp ha he hi
    apply (LinearMap.ker_eq_bot (f := (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ,E) p (s,z)).toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    suffices ∀ v : Plane, mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ,E) p (s,z) v = 0 → v = 0 from this
    rintro ⟨a,b⟩ hv
    have h₁ := base_derivative hp ha he (a,b)
    rw [hv,map_zero] at h₁
    change (0:ℂ) = a at h₁
    subst a
    have h₂ := vertical_derivative hp hf b
    rw [hv,map_zero] at h₂
    exact Prod.ext rfl ((mul_eq_zero.mp h₂.symm).resolve_right hd)
  rw [L.toLinearEquiv.finrank_eq]
  simp [Plane,Module.finrank_prod]

end ArchimedeanHeightPairing.Tate
