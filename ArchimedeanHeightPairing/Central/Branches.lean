module

public import ArchimedeanHeightPairing.Central.Critical
public import ArchimedeanHeightPairing.Central.Mean
public import ArchimedeanHeightPairing.Intrinsic.Integrals
public import ArchimedeanHeightPairing.Model.Labels
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# The regular part on each normalization

The complement of the regular locus has finite preimage on each
strict transform. A resolution may have contracted branches. The
pullback of the ambient area is identically zero on those branches.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {R : Resolution B Y D 0}
    {A : Branches B R.π} {i : A.Index} [T2Space X] [T2Space Y]

omit [T2Space Y] in
theorem missing_finite (hr : Reduced D) (hi : A.Strict i) :
    {z : A.part i | A.curve i z ∉ reg D}.Finite := by
  have hc : IsClosed (critical D) :=
    (isOpen_iUnion fun C : Box E D.π 1 => C.chart.open_source).isClosed_compl
  have hm := A.curve_hol i
  have ht : (A.curve i ⁻¹' critical D).Finite := by
    apply (Curve.finite_or_all (hc.preimage hm.continuous) (fun z =>
      critical_equations ((hm _).comp _ (Curve.backward (Curve.target z))) D)).resolve_right
    intro he
    obtain ⟨_,⟨z,rfl⟩,hx⟩ := some_submersion hr ⟨A.support i,hi.component⟩
    exact hx (show z ∈ A.curve i ⁻¹' critical D by rw [he];trivial)
  apply ht.subset
  intro z hz
  change A.curve i z ∉ ⋃ C : Box E D.π 1, C.chart.source
  exact fun he => hz ⟨A.curve_base i z,mem_iUnion.mp he⟩

theorem regular_ae (hr : Reduced D) (hi : A.Strict i) :
    ∀ᵐ z ∂(A.metric i).volume, A.curve i z ∈ reg D := by
  let : NullSingletonClass (A.metric i).volume := ⟨Green.volume_singleton _ one_pos⟩
  exact ae_iff.mpr ((missing_finite hr hi).measure_zero _)

variable (A) (i)

omit [T2Space X] in
theorem area_positive_weak (z : A.part i) : 0 ≤ A.density R.area i z :=
  div_nonneg (R.area_nonneg ((A.loc_hol i _).comp _ (Curve.backward (Curve.target z))))
    (Curve.area_pos _ (Curve.target z)).le

omit [T2Space X] in
theorem area_continuous : Continuous (A.density R.area i) :=
  (A.regular_density (fun y _ => (R.area_smooth y).toRegularAt) i).continuous

omit [T2Space X] [IsManifold 𝓘(ℂ,E) ω X] in
theorem contracted (hi : ¬A.Strict i) (z : A.part i) : A.density R.area i z = 0 := A.contracted_area i hi z

end ArchimedeanHeightPairing.Central
