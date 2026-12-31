module

public import ArchimedeanHeightPairing.Surface.Chart
public import ArchimedeanHeightPairing.LocalGeometry.Reduction.Principal
import Hironaka.Manifold.Germ.StalkMap
import Hironaka.Manifold.IdealSheaf.Pullback
import Hironaka.Manifold.Sheaf.LocalRing
import Hironaka.Manifold.Snc.Monomial
import Hironaka.Resolution.Analytic.Wlo09.FunctorialPrincipalization
import Mathlib.Tactic

/-!
# Simultaneous local modification

Apply the principalization of Włodarczyk to the product of the
translated base parameter and a local equation of the horizontal
divisor. Both factors are monomials times units in the SAME chart.
Adapted from `ArchimedeanHeightPairing.LocalGeometry.Reduction.exists_proper_monomialization`.
-/

public section
noncomputable section

open Manifold Set Filter TopologicalSpace IsManifold ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Horizontal

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E}

@[expose] def Factors (ψ : E ≃L[ℂ] (Fin 2 → ℂ))
    (e : OpenPartialHomeomorph M E) (x : M) (f : M → ℂ) :=
  ∃ (β : Fin 2 → ℕ) (u : M → ℂ),
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω u x ∧ u x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, f y = u y * ∏ j, ψ (e y) j ^ β j

theorem principal (ψ : E ≃L[ℂ] (Fin 2 → ℂ)) {t g : M → ℂ}
    (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t) (hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω g)
    (hd : Dense {x | t x * g x ≠ 0}) :
    ∃ (N : AnalyticManifold.{u} ℂ E) (p : AnalyticMap N M),
      IsProperMap p ∧ p.IsIsoOver {x | t x * g x ≠ 0} ∧
      ∀ x : N, ∃ e : OpenPartialHomeomorph N E, e ∈ maximalAtlas 𝓘(ℂ, E) ω N ∧
        x ∈ e.source ∧ Factors ψ e x (t ∘ p) ∧ Factors ψ e x (g ∘ p) := by
  have : FiniteDimensional ℂ E := ψ.symm.toLinearEquiv.finiteDimensional
  obtain ⟨I, hI, hgen⟩ := exists_function_ideal (ht.mul hg)
  obtain ⟨_, _, ht'⟩ := exists_function_ideal ht
  obtain ⟨_, _, hg'⟩ := exists_function_ideal hg
  have hne : I.IsNonzeroEverywhere := by
    intro x
    obtain ⟨s, hs, hst⟩ := hgen x
    rw [hs, Ne, Ideal.span_singleton_eq_bot]
    exact nonzero_of_dense_compl hd x hst
  let T : AnalyticManifold.IdealSheafPair.{u, v} ℂ := ⟨E, M, I, hne⟩
  obtain ⟨P, hP, _⟩ := AnalyticManifold.exists_functorial_principalization.{u, v} ℂ
  let F : AnalyticManifold.ExtensionCompatibleFamily M := P T
  have h := hP T
  refine ⟨F.space, F.map, h.isProperMap, ?_, ?_⟩
  · have h' : F.map.IsIsoOver I.supportᶜ := h.isIsoOver_compl_support
    rw [hI] at h'
    exact h'
  intro x
  obtain ⟨e, he, hx, hfac⟩ := h.isNormalCrossingsDivisor_pullback.exists_chart_forall_le_span ψ x
  obtain ⟨s, hs, hst⟩ := hgen (F.map x)
  obtain ⟨a, _, ha⟩ := ht' (F.map x)
  obtain ⟨b, _, hb⟩ := hg' (F.map x)
  have hprod : s = a*b := by
    apply stalkToGerm_injective 𝓘(ℂ, E) ω M (F.map x)
    rw [hst, map_mul, ha, hb]
    rfl
  have H (v : AnalyticManifold.IdealSheaf.stalkRing M (F.map x)) (u : M → ℂ)
      (hdv : v ∣ s) (hu : stalkToGerm 𝓘(ℂ, E) ω M (F.map x) v = (u : (𝓝 (F.map x)).Germ ℂ)) :
      Factors ψ e x (u ∘ F.map) := by
    refine hfac (germMap F.map F.map.contMDiff x v) (u ∘ F.map) ?_ ?_
    · change (I.pullback F.map F.map.contMDiff).stalkIdeal x ≤ _
      rw [IdealSheaf.stalkIdeal_pullback, hs, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_le_span_singleton]
      exact map_dvd _ hdv
    · rw [stalkToGerm_germMap, hu, Germ.coe_compTendsto]
  exact ⟨e, he, hx, H a t (hprod.symm ▸ dvd_mul_right _ _) ha,
    H b g (hprod.symm ▸ dvd_mul_left _ _) hb⟩

end ArchimedeanHeightPairing.Horizontal
