module

public import ArchimedeanHeightPairing.Dynamics.Mass
public import ArchimedeanHeightPairing.Symplectic.Nonflat
import Mathlib.Tactic

/-!
# Local obstruction for any subsequence

Fix an arbitrary initial vertical coordinate. The displacements of
order 1/n in the base still sample the entire limiting torus, even
if convergence is supposed only near this point and along a subsequence.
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

variable {k : ℕ → ℕ} {V : Set X} {l : TangentBundle 𝓘(ℂ,E) X → ℝ}

@[expose] def LocalOn (P : Over E F.π) (Ω : Form E X) (k : ℕ → ℕ) (V : Set X)
    (l : TangentBundle 𝓘(ℂ,E) X → ℝ) : Prop :=
  let U := {w : TangentBundle 𝓘(ℂ,E) X | w.proj ∈ V}
  ContinuousOn l U ∧ TendstoLocallyUniformlyOn
    (fun i w => (P.transport (k i) Ω).eval w / (k i:ℝ)^2) l atTop U

theorem LocalOn.disc (h : LocalOn P Ω k V l) (ho : IsOpen V)
    {q : ℂ → X} (hq : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω q s) (hs : q s ∈ V)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun i => (P.transport (k (j i)) Ω).pull q (u i) 1 / (k (j i):ℝ)^2)
      atTop (𝓝 (l ⟨q s, mfderiv 𝓘(ℂ) 𝓘(ℂ, E) q s (1:ℂ)⟩)) := by
  let e := tangentBundleModelSpaceHomeomorph 𝓘(ℂ)
  have ht : ContinuousAt (tangentMap 𝓘(ℂ) 𝓘(ℂ, E) q) (e.symm (s,1)) :=
    hq.continuousAt_tangentMap (by simp)
  have hq' := ht.tendsto.comp ((e.symm.continuous.tendsto _).comp
    (hu.prodMk_nhds (tendsto_const_nhds (x := (1:ℂ)))))
  have hU : IsOpen {w : TangentBundle 𝓘(ℂ,E) X | w.proj ∈ V} :=
    ho.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℂ, E) : X → Type _))
  have h₁ := (h.1.continuousAt (hU.mem_nhds (x := tangentMap 𝓘(ℂ) 𝓘(ℂ, E) q
    (e.symm (s,1))) hs)).tendsto.comp hq'
  have h₂ := hU.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp h.2
    (tangentMap 𝓘(ℂ) 𝓘(ℂ, E) q (e.symm (s,1))) hs
  exact h₁.congr_uniformity (h₂.comp (hj.prodMk hq'))

open Betti

namespace Patch

variable {C : Patch F}

theorem Translation.local_flat (h : C.Translation P t) (hk : Tendsto k atTop atTop)
    (h₀ : LocalOn P Ω k V l) (ho : IsOpen V)
    (hs : s ∈ C.U) (ha : shear C.τ t s ≠ 0) (hx : C.p (s,z) ∈ V) : C.Flat Ω s := by
  obtain ⟨σ,j,hj,he⟩ := cluster_along (C.upper _ hs) t k
  let L := l ⟨C.line z s, mfderiv 𝓘(ℂ) 𝓘(ℂ, E) (C.line z) s (1:ℂ)⟩
  have hc (w : ℂ) : ‖shear C.τ t s‖^2 * C.vertical Ω s w = L := by
    let δ := (w-z-σ) / shear C.τ t s
    have heq : z + (σ + δ * shear C.τ t s) = w := by
      unfold δ
      rw [div_mul_cancel₀ _ ha]
      ring
    have hh := h.leading Ω hs (hk.comp hj) he z δ
    rw [heq] at hh
    exact tendsto_nhds_unique hh (h₀.disc ho (C.line_hol hs z) hx hj
      ((drift_lim s δ).comp (hk.comp hj)))
  exact fun z w => mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
    ((hc z).trans (hc w).symm)

end Patch
end Elliptic
end ArchimedeanHeightPairing
