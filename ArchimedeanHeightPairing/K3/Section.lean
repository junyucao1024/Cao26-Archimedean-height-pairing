module

public import ArchimedeanHeightPairing.K3.Period
import Mathlib.Tactic

/-!
# Restriction to a rational section and vanishing of holomorphic one-forms
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.K3

open Elliptic Two

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]

variable {F : Surface E X} {C : Patch F} {s z w : ℂ}



/-- The two affine charts of a holomorphic section over the projective line. -/
structure Section (F : Surface E X) where
  σ : ℂ → X
  σ' : ℂ → X
  finite : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ω σ
  infinity : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ω σ'
  change : ∀ s : ℂ, s ≠ 0 → σ' s⁻¹ = σ s
  base : ∀ s : ℂ, F.π (σ s) = ↑s

namespace Differential

variable (A : Differential E X) (L : Section F)

theorem on_section (s : ℂ) : A.pull L.σ s 1 = 0 := by
  let f := fun z => A.pull L.σ z 1
  let g := fun z => A.pull L.σ' z 1
  have hf : Differentiable ℂ f := fun z => (A.analytic (L.finite z) 1).differentiableAt
  apply hf.apply_eq_of_tendsto_cocompact s
  rw [← Metric.cobounded_eq_cocompact]
  have ht : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hg : ContinuousAt g 0 := (A.analytic (L.infinity 0) 1).continuousAt
  have h := (ht.pow 2).neg.mul (hg.tendsto.comp ht)
  rw [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_mul] at h
  apply h.congr'
  filter_upwards [tendsto_inv₀_cobounded'.eventually self_mem_nhdsWithin] with z hz
  have hn : z ≠ 0 := fun he => hz (by simp [he])
  have he : L.σ' ∘ Inv.inv =ᶠ[𝓝 z] L.σ := (eventually_ne_nhds hn).mono L.change
  have hi : ContDiffAt ℂ ω Inv.inv z := by fun_prop
  change -(z⁻¹ ^ 2) * A.pull L.σ' z⁻¹ 1 = A.pull L.σ z 1
  rw [← A.congr he,A.chain hi (L.infinity _),fderiv_apply_one_eq_deriv,
    (hasDerivAt_inv hn).deriv,inv_pow]
  simpa only [smul_eq_mul,mul_one] using (map_smul (A.pull L.σ' z⁻¹) (-((z^2)⁻¹)) 1).symm

include L in
theorem coefficient (hs : s ∈ C.U) (hd : deriv C.τ s ≠ 0) (z : ℂ) :
    A.pull C.p (s,z) = 0 := by
  obtain ⟨w,hw⟩ := C.onto s hs _ (L.base s)
  obtain ⟨q,hq,hi,hj⟩ := C.localInverse _ hs w
  have hq' := hq.comp_of_eq (L.finite s) hw.symm
  have h0 : (q ∘ L.σ) s = (s,w) := by rw [Function.comp_apply,← hw]; exact hi.self_of_nhds
  have h₁ : C.p ∘ (q ∘ L.σ) =ᶠ[𝓝 s] L.σ :=
    hj.comp_tendsto (by rw [hw]; exact (L.finite s).continuousAt.tendsto)
  have hb : Prod.fst ∘ (q ∘ L.σ) =ᶠ[𝓝 s] id := by
    have hx : ((q ∘ L.σ) s).1 ∈ C.U := by rw [h0]; exact hs
    filter_upwards [h₁, hq'.continuousAt.fst.eventually (C.isOpen.eventually_mem hx)]
      with u hu hu'
    have h := C.base _ hu' ((q ∘ L.σ) u).2
    change F.π (C.p ((q ∘ L.σ) u)) = _ at h
    rw [show C.p ((q ∘ L.σ) u) = L.σ u from hu,L.base] at h
    exact OnePoint.coe_injective h.symm
  have h₂ : (fderiv ℂ (q ∘ L.σ) s 1).1 = 1 := by
    have h := hb.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ differentiableAt_fst (hq'.contDiffAt.differentiableAt (by simp)),
      fderiv_fst,fderiv_id] at h
    exact congrArg (fun a => a 1) h
  have hv := A.on_section L s
  have hp : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω C.p ((q ∘ L.σ) s) := by
    rw [h0]; exact C.hol s hs w
  rw [← A.congr h₁,A.chain hq'.contDiffAt hp,h0,Two.eval,h₂,A.variation hs hd,
    mul_zero,add_zero,one_mul,A.horizontal hs] at hv
  apply ContinuousLinearMap.ext
  intro v
  rw [Two.eval,A.variation hs hd,A.horizontal hs,hv]
  simp

include L in
theorem zero_at (hs : s ∈ C.U) (hd : deriv C.τ s ≠ 0) {x : X}
    (hx : F.π x = (s:Base)) : A.Vanishes x := by
  obtain ⟨z,rfl⟩ := C.onto s hs _ hx
  obtain ⟨q,hq,hi,hj⟩ := C.localInverse _ hs z
  exact A.vanish (C.hol s hs z) hq hi.self_of_nhds hj (A.coefficient L hs hd z)

include L in
theorem zero [PreconnectedSpace X] (S : Symplectic E X)
    (hs : s ∈ C.U) (hd : deriv C.τ s ≠ 0) (x : X) : A.Vanishes x := by
  have hh := ((C.analytic _ hs).deriv.continuousAt.eventually_ne hd)
  have hu : ∀ᶠ t in 𝓝 s, t ∈ C.U ∧ deriv C.τ t ≠ 0 :=
    (C.isOpen.eventually_mem hs).and hh
  have he : ∀ᶠ b in 𝓝 (s:Base), ∃ t : ℂ, b = (t:Base) ∧ t ∈ C.U ∧ deriv C.τ t ≠ 0 := by
    rw [← OnePoint.isOpenEmbedding_coe.map_nhds_eq]
    exact hu.mono fun t ht => ⟨t,rfl,ht⟩
  apply A.continuation (x := L.σ s) S
  have ht := (F.hol (L.σ s)).continuousAt.tendsto
  rw [L.base] at ht
  filter_upwards [ht.eventually he] with y hy
  obtain ⟨t,he',ht',hd'⟩ := hy
  exact A.zero_at L ht' hd' he'

end Differential
end ArchimedeanHeightPairing.K3
