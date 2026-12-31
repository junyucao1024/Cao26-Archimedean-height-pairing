module

public import ArchimedeanHeightPairing.Betti.Differential
import Mathlib.Tactic

/-!
# Rigidity forced by local uniform convergence

At the same limiting tangent vector the leading terms must agree for
all displacements δ/n. When the shear is nonzero their phases sweep the
whole torus. Thus the fibre metric has constant density in the cover.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {s w z : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

namespace Patch

open Betti

variable (C : Patch F)

variable {C}

theorem Translation.flat (h : C.Translation P t) (h₀ : F.C0Loc P Ω)
    (hs : s ∈ C.U) (ha : shear C.τ t s ≠ 0) : C.Flat Ω s := by
  obtain ⟨l,hl⟩ := h₀
  obtain ⟨σ,k,hk,he⟩ := cluster (C.upper _ hs) t
  have hq : F.π (C.line 0 s) ∉ F.bad := by
    rw [line, C.base s hs]
    exact C.regular s hs
  let L := l ⟨C.line 0 s, mfderiv 𝓘(ℂ) 𝓘(ℂ, E) (C.line 0) s (1:ℂ)⟩
  have hc (w : ℂ) : ‖shear C.τ t s‖^2 * C.vertical Ω s w = L := by
    let δ := (w-σ) / shear C.τ t s
    have heq : 0 + (σ + δ * shear C.τ t s) = w := by
      unfold δ
      rw [zero_add, div_mul_cancel₀ _ ha, add_sub_cancel]
    have hh := h.leading Ω hs hk he 0 δ
    rw [heq] at hh
    exact tendsto_nhds_unique hh (hl.along_disc hk (C.line_hol hs 0) hq
      ((drift_lim s δ).comp hk))
  exact fun z w => mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
    ((hc z).trans (hc w).symm)

theorem Translation.zero (h : C.Translation P t) (h₀ : F.C0Loc P Ω)
    (hs : s ∈ C.U) (hn : ¬ C.Flat Ω s) :
    ∀ᶠ r in 𝓝 s, r ∈ C.U ∧ shear C.τ t r = 0 := by
  filter_upwards [(C.nonflat_open Ω).eventually_mem (show s ∈ _ from ⟨hs,hn⟩)] with r hr
  exact ⟨hr.1, Classical.byContradiction fun e => hr.2 (h.flat h₀ hr.1 e)⟩

end Patch
end Elliptic
end ArchimedeanHeightPairing
