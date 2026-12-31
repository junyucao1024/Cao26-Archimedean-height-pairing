module

public import ArchimedeanHeightPairing.Horizontal.Principal
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic

/-!
# Centring two simultaneous normal crossing equations
-/

public section
noncomputable section

open Manifold Set Filter TopologicalSpace IsManifold ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Horizontal

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E}

@[expose] def Monomial (f : Plane → ℂ) (m n : ℕ) : Prop :=
  ∃ u : Plane → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
    ∀ᶠ z in 𝓝 (0 : Plane), f z = u z * z.1 ^ m * z.2 ^ n

theorem translate_power {p : Plane → ℂ} (hp : AnalyticAt ℂ p 0) (hz : p 0 = 0)
    (a : ℂ) (m : ℕ) :
    ∃ (n : ℕ) (u : Plane → ℂ), AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ z, (p z + a) ^ m = u z * p z ^ n := by
  by_cases h : a = 0
  · exact ⟨m, fun _ => 1, analyticAt_const, one_ne_zero, by simp [h]⟩
  exact ⟨0, fun z => (p z + a) ^ m, (hp.fun_add analyticAt_const).pow m,
    by simp [hz, pow_ne_zero m h], by simp⟩

theorem Monomial.swap {f : Plane → ℂ} {m n : ℕ} (h : Monomial f m n) :
    Monomial (f ∘ Prod.swap) n m := by
  obtain ⟨u, hu, hu', he⟩ := h
  have ha : AnalyticAt ℂ (Prod.swap : Plane → Plane) 0 := analyticAt_snd.prod analyticAt_fst
  refine ⟨u ∘ Prod.swap, hu.comp_of_eq ha rfl, hu', ?_⟩
  filter_upwards [ha.continuousAt.eventually he] with z hz
  exact hz.trans (mul_right_comm _ _ _)

structure Parametrization (x : M) (e : OpenPartialHomeomorph Plane M) : Prop where
  source : (0 : Plane) ∈ e.source
  centre : e 0 = x
  hol : ∀ z ∈ e.source, ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω e z
  inv : ∀ y ∈ e.target, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Plane) ω e.symm y

theorem Parametrization.swap {x : M} {e : OpenPartialHomeomorph Plane M} (h : Parametrization x e) :
    Parametrization x ((Homeomorph.prodComm ℂ ℂ).toOpenPartialHomeomorph.trans e) where
  source := ⟨trivial, h.source⟩
  centre := h.centre
  hol z hz := (h.hol _ hz.2).comp (f := Prod.swap) z
    (contDiffAt_snd.prodMk contDiffAt_fst).contMDiffAt
  inv y hy := (contDiffAt_snd.prodMk contDiffAt_fst).contMDiffAt.comp y (h.inv y hy.1)

theorem center {ψ : E ≃L[ℂ] (Fin 2 → ℂ)} {e : OpenPartialHomeomorph M E} {x : M}
    (he : e ∈ maximalAtlas 𝓘(ℂ, E) ω M) (hx : x ∈ e.source) :
    ∃ q : OpenPartialHomeomorph Plane M, Parametrization x q ∧
      ∀ f, Factors ψ e x f → ∃ m n, Monomial (f ∘ q) m n := by
  let L := ψ.trans (ContinuousLinearEquiv.finTwoArrow ℂ ℂ)
  let H := L.symm.toHomeomorph.trans (Homeomorph.addRight (e x))
  let q := H.toOpenPartialHomeomorph.trans e.symm
  have hH : H 0 = e x := by
    change L.symm 0 + e x = e x
    rw [map_zero, zero_add]
  have hA : ContDiff ℂ ω H := L.symm.contDiff.add contDiff_const
  have hB : ContDiff ℂ ω H.symm := L.contDiff.comp (contDiff_id.add contDiff_const)
  have hq : Parametrization x q := by
    refine ⟨⟨trivial, show H 0 ∈ e.target by rw [hH]; exact e.map_source hx⟩, ?_, ?_, ?_⟩
    · change e.symm (H 0) = x
      rw [hH, e.left_inv hx]
    · intro z hz
      exact (contMDiffAt_symm_of_mem_maximalAtlas he hz.2).comp z hA.contDiffAt.contMDiffAt
    · intro y hy
      exact hB.contDiffAt.contMDiffAt.comp y (contMDiffAt_of_mem_maximalAtlas he hy.1)
  refine ⟨q, hq, ?_⟩
  rintro f ⟨β, u, hu, hu0, hf⟩
  obtain ⟨m, a, ha, ha', h₁⟩ := translate_power analyticAt_fst rfl (ψ (e x) 0) (β 0)
  obtain ⟨n, b, hb, hb', h₂⟩ := translate_power analyticAt_snd rfl (ψ (e x) 1) (β 1)
  have h0 := hq.hol _ hq.source
  have hu' := (hu.comp_of_eq h0 hq.centre).contDiffAt.analyticAt
  refine ⟨m, n, fun z => u (q z) * a z * b z, (hu'.fun_mul ha).fun_mul hb,
    mul_ne_zero (mul_ne_zero (by rwa [hq.centre]) ha') hb', ?_⟩
  have ht : Tendsto q (𝓝 0) (𝓝 x) := hq.centre ▸ h0.continuousAt.tendsto
  filter_upwards [ht.eventually hf, q.open_source.eventually_mem hq.source] with z hz hs
  have hez : L (e (q z)) = z + L (e x) := by
    change L (e (e.symm (H z))) = _
    rw [e.right_inv (show H z ∈ e.target from hs.2)]
    change L (L.symm z + e x) = _
    rw [map_add, L.apply_symm_apply]
  have h1 : ψ (e (q z)) 0 = z.1 + ψ (e x) 0 := congrArg Prod.fst hez
  have h2 : ψ (e (q z)) 1 = z.2 + ψ (e x) 1 := congrArg Prod.snd hez
  rw [Function.comp_apply, hz, Fin.prod_univ_two, h1, h2, h₁, h₂]
  ring

theorem arrange {ψ : E ≃L[ℂ] (Fin 2 → ℂ)} {e : OpenPartialHomeomorph M E} {x : M}
    (he : e ∈ maximalAtlas 𝓘(ℂ, E) ω M) (hx : x ∈ e.source)
    {t g : M → ℂ} (ht : Factors ψ e x t) (hg : Factors ψ e x g) (htx : t x = 0) :
    ∃ (q : OpenPartialHomeomorph Plane M) (m n a b : ℕ), Parametrization x q ∧ 0 < m ∧
      Monomial (t ∘ q) m n ∧ Monomial (g ∘ q) a b := by
  obtain ⟨q, hq, H⟩ := center (ψ := ψ) he hx
  obtain ⟨m, n, h⟩ := H t ht
  obtain ⟨a, b, h'⟩ := H g hg
  by_cases hm : 0 < m
  · exact ⟨q, m, n, a, b, hq, hm, h, h'⟩
  refine ⟨_, n, m, b, a, hq.swap, ?_, h.swap, h'.swap⟩
  by_contra! hn
  obtain ⟨u, _, hu, heq⟩ := h
  have heq' := heq.self_of_nhds
  simp [hq.centre, htx, Nat.eq_zero_of_le_zero hn, show m = 0 by omega, hu.symm] at heq'

end ArchimedeanHeightPairing.Horizontal
