module

public import ArchimedeanHeightPairing.Fibration.Disc
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Tactic

/-!
# Restriction of a Kähler background to an open submanifold
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {π : X → B} {b : B} {s : ℂ} {α β Ω : Form E X} {f : X → ℝ}

open ArchimedeanHeightPairing.LocalGeometry.TestFunction

namespace Restrict

variable (U : Opens X) {F : Set (Frame X)}

@[expose] def frame (V : Frame X) : Frame U where
  domain := Subtype.val ⁻¹' V.domain
  isOpen := V.isOpen.preimage continuous_subtypeVal
  pot := V.pot ∘ Subtype.val
  continuous := V.continuous.comp continuous_subtypeVal.continuousOn (fun _ h => h)

omit [IsManifold 𝓘(ℂ, E) ω X] [NormedSpace ℂ E] in
theorem coord (V : Frame X) (y : U) :
    (frame U V).pot ∘ (chartAt E y).symm =ᶠ[𝓝 (chartAt E y y)]
    V.pot ∘ (chartAt E y.val).symm :=
  (U.chartAt_subtypeVal_symm_eventuallyEq (H := E) (x := y)).symm.fun_comp _

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem background (h : Background E F) : Background E (frame U '' F) where
  cover y := by
    obtain ⟨V,hv,hy⟩ := h.cover y.val
    exact ⟨_,mem_image_of_mem _ hv,hy⟩
  smooth := by
    rintro _ ⟨V,hv,rfl⟩ y hy
    exact (h.smooth V hv y.val hy).congr_of_eventuallyEq (coord U V y)
  agree := by
    rintro _ ⟨V,hv,rfl⟩ _ ⟨W,hw,rfl⟩ y hy v
    rw [levi_congr (coord U V y), levi_congr (coord U W y)]
    exact h.agree V hv W hw y.val hy v
  positive := by
    rintro _ ⟨V,hv,rfl⟩ y hy v ht
    rw [levi_congr (coord U V y)]
    exact h.positive V hv y.val hy v ht

end Restrict

end ArchimedeanHeightPairing
