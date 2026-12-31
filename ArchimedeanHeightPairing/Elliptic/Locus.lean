module

public import ArchimedeanHeightPairing.Symplectic.Metric
public import ArchimedeanHeightPairing.Current.Null
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

/-!
# The regular affine base and openness across singular fibres

Nonconstancy as a germ is enough to apply the open mapping theorem
also at critical points, without requiring the fibre to be reduced.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {s w z : ℂ} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

variable {x : X} {u v : Plane} {p : Plane → X}

@[expose] def punctures (F : Surface E X) : Set ℂ := {s : ℂ | (s : Base) ∈ F.bad}
@[expose] def locus (F : Surface E X) := (punctures F)ᶜ
@[expose] def Uniformized (F : Surface E X) : Prop :=
  ∀ s ∈ locus F, ∃ C : Patch F, s ∈ C.U

theorem finite_punctures (F : Surface E X) : (punctures F).Finite :=
  F.finite.preimage (OnePoint.coe_injective.injOn)

theorem open_locus (F : Surface E X) : IsOpen (locus F) :=
  (finite_punctures F).isClosed.isOpen_compl

theorem dense_locus (F : Surface E X) : Dense (locus F) :=
  (finite_punctures F).countable.dense_compl ℂ

theorem connected_locus (F : Surface E X) : IsConnected (locus F) :=
  (finite_punctures F).countable.isConnected_compl_of_one_lt_rank (by simp)

namespace Coordinate

variable (d : Coordinate E X)

theorem finite_near (hx : x ∈ d.e.source) (hs : F.π x = (s:Base)) :
    ∀ᶠ u in 𝓝 (d.e x), u ∈ d.e.target ∧ F.π (d.e.symm u) = (d.base F u : Base) := by
  have h : F.π (d.e.symm (d.e x)) ≠ (OnePoint.infty : Base) := by
    rw [d.e.left_inv hx,hs]
    exact OnePoint.coe_ne_infty _
  filter_upwards [d.e.open_target.eventually_mem (d.e.map_source hx),
    (F.hol.continuous.continuousAt.comp (d.e.continuousAt_symm (d.e.map_source hx))).eventually_ne
      h] with u hu he
  exact ⟨hu,(ArchimedeanHeightPairing.Sphere.coe_affineChart_of_ne_infty he).symm⟩

variable [IsManifold 𝓘(ℂ, E) ω X] [CompactSpace X]

theorem open_base (hx : x ∈ d.e.source) (hs : F.π x = (s:Base)) :
    𝓝 s ≤ Filter.map (d.base F) (𝓝 (d.e x)) := by
  have e : d.base F (d.e x) = s := by
    simp [base,d.e.left_inv hx,hs]
  have h := (d.hol_base hx hs).analyticAt.eventually_constant_or_nhds_le_map_nhds
  rw [e] at h
  refine h.resolve_left (fun he => F.not_constant x (s:Base) ?_)
  filter_upwards [d.e.open_source.eventually_mem hx, (d.e.continuousAt hx).eventually
    ((d.finite_near hx hs).and he)] with y hy h'
  have hu := h'.1.2
  rw [d.e.left_inv hy,h'.2] at hu
  exact hu

theorem near_image (hx : x ∈ d.e.source) (hs : F.π x = (s:Base))
    {Q : X → Prop} (hq : ∀ᶠ y in 𝓝 x, Q y) :
    ∀ᶠ r : ℂ in 𝓝 s, ∃ y ∈ d.e.source, F.π y = (r:Base) ∧ Q y := by
  have ht : Tendsto d.e.symm (𝓝 (d.e x)) (𝓝 x) := by
    simpa [d.e.left_inv hx] using (d.e.continuousAt_symm (d.e.map_source hx)).tendsto
  apply Filter.Eventually.filter_mono (d.open_base hx hs)
  rw [Filter.eventually_map]
  filter_upwards [d.finite_near hx hs,ht.eventually hq] with u hu h
  exact ⟨_,d.e.map_target hu.1,hu.2,h⟩

end Coordinate
end Elliptic
end ArchimedeanHeightPairing
