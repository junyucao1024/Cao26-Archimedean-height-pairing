module

public import ArchimedeanHeightPairing.Hodge.Group
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic

/-!
# Local uniform convergence of Hermitian forms

This is local uniform convergence on the tangent bundle above the
smooth locus. It requires no extension of the putative limit to
any singular fibre.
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

variable {F : Fibration E X B} {P : Over E F.π}

namespace Fibration

@[expose] def regularTangents (F : Fibration E X B) : Set (TangentBundle 𝓘(ℂ, E) X) :=
  {w | F.π w.proj ∉ F.bad}

@[expose] def LocalLimit (F : Fibration E X B) (P : Over E F.π) (Ω : Form E X)
    (l : TangentBundle 𝓘(ℂ, E) X → ℝ) : Prop :=
  ContinuousOn l F.regularTangents ∧
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) w => (P.transport n Ω).eval w / (n:ℝ)^2) l atTop F.regularTangents

@[expose] def C0Loc (F : Fibration E X B) (P : Over E F.π) (Ω : Form E X) : Prop :=
  ∃ l, F.LocalLimit P Ω l

omit [IsManifold 𝓘(ℂ) ω B] in
theorem open_tangents [T2Space B] (F : Fibration E X B) : IsOpen F.regularTangents :=
  F.finite.isClosed.isOpen_compl.preimage (F.hol.continuous.comp
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℂ, E) : X → Type _)))

variable [T2Space B] {l : TangentBundle 𝓘(ℂ, E) X → ℝ} {k : ℕ → ℕ}

omit [IsManifold 𝓘(ℂ) ω B] in
theorem LocalLimit.along (h : F.LocalLimit P Ω l) (hk : Tendsto k atTop atTop)
    {q : ℕ → TangentBundle 𝓘(ℂ, E) X} {w : TangentBundle 𝓘(ℂ, E) X}
    (hq : Tendsto q atTop (𝓝 w)) (hw : w ∈ F.regularTangents) :
    Tendsto (fun i => (P.transport (k i) Ω).eval (q i) / (k i:ℝ)^2) atTop (𝓝 (l w)) := by
  have h₁ := (h.1.continuousAt (F.open_tangents.mem_nhds hw)).tendsto.comp hq
  have h₂ := F.open_tangents.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp h.2 _ hw
  exact h₁.congr_uniformity (h₂.comp (hk.prodMk hq))

omit [IsManifold 𝓘(ℂ) ω B] in
theorem LocalLimit.along_disc (h : F.LocalLimit P Ω l) (hk : Tendsto k atTop atTop)
    {q : ℂ → X} (hq : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω q s)
    (hw : F.π (q s) ∉ F.bad) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun i => (P.transport (k i) Ω).pull q (u i) 1 / (k i:ℝ)^2)
      atTop (𝓝 (l ⟨q s, mfderiv 𝓘(ℂ) 𝓘(ℂ, E) q s (1:ℂ)⟩)) := by
  let e := tangentBundleModelSpaceHomeomorph 𝓘(ℂ)
  have ht : ContinuousAt (tangentMap 𝓘(ℂ) 𝓘(ℂ, E) q) (e.symm (s,1)) :=
    hq.continuousAt_tangentMap (by simp)
  exact h.along hk (ht.tendsto.comp ((e.symm.continuous.tendsto _).comp
    (hu.prodMk_nhds tendsto_const_nhds))) hw

end Fibration
end ArchimedeanHeightPairing
