module

public import ArchimedeanHeightPairing.Fibre.Area
import Mathlib.Tactic

/-!
# Disc parametrizations and standard planar area

Switch from the library's one-coordinate Euclidean space to ℂ.
The change is a complex linear isometry, preserving Lebesgue measure.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

@[expose] def Disc (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] {π : X → ℂ} {s : ℂ} (q : ℂ → level π s) (z : ℂ) : Prop :=
  ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω (Subtype.val ∘ q) z ∧
    ∃ r : X → ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω r (q z).val ∧
      r ∘ Subtype.val ∘ q =ᶠ[𝓝 z] id

variable {π : X → ℂ} {s : ℂ} {z : ℂ}

@[expose] def liftLine (q : ℂ → level π s) := q ∘ toLine.symm

omit [TopologicalSpace X] in
@[simp] theorem liftLine_apply (q : ℂ → level π s) (z : ℂ) :
    liftLine q (toLine z) = q z := by simp [liftLine]

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Disc.param {q : ℂ → level π s} (h : Disc E q z) :
    Param E (liftLine q) (toLine z) := by
  obtain ⟨hf, r, hr, he⟩ := h
  refine ⟨hf.comp_of_eq fromLine_analytic.contDiffAt.contMDiffAt
    (toLine.symm_apply_apply z), toLine ∘ r, ?_, ?_⟩
  · rw [liftLine_apply]
    exact toLine_analytic.contDiffAt.contMDiffAt.comp _ hr
  · have ht : Tendsto toLine.symm (𝓝 (toLine z)) (𝓝 z) := by
      simpa using toLine.symm.continuous.tendsto (toLine z)
    filter_upwards [ht.eventually he] with w hw
    exact (congrArg toLine hw).trans (toLine.apply_symm_apply w)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Disc.continuousAt {q : ℂ → level π s} (h : Disc E q z) : ContinuousAt q z :=
  tendsto_subtype_rng.mpr h.1.continuousAt

theorem toLine_embedding : MeasurableEmbedding toLine :=
  toLine.toHomeomorph.measurableEmbedding

theorem fromLine_axis (z : ℂ) : fderiv ℂ toLine.symm (toLine z) axis = 1 := by
  rw [show fderiv ℂ toLine.symm (toLine z) =
    toLine.symm.toContinuousLinearEquiv.toContinuousLinearMap from
    toLine.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv]
  exact toLine.symm_apply_apply _

variable {D : Degeneration E X 1} {V : Frame X} {q : ℂ → level D.π s}
    {α : Form E X} {a u : level D.π s → ℝ}

@[expose] def areaFactor (V : Frame X) {π : X → ℂ} (q : ℂ → level π s) (z : ℂ) :=
  levi (V.pot ∘ Subtype.val ∘ q) z 1 / 2

theorem Disc.factor (hq : Disc E q z) (hv : V ∈ D.frames) (hx : (q z).val ∈ V.domain) :
    weight (D := D) V (liftLine q) (toLine z) = areaFactor V q z := by
  have hd := D.kahler.smooth_pull hq.1 hv hx
  have he := hd
  rw [← toLine.symm_apply_apply z] at he
  change levi ((V.pot ∘ Subtype.val ∘ q) ∘ toLine.symm) (toLine z) axis / 2 = _
  rw [levi_comp (he.of_le (by simp)) (fromLine_analytic.contDiffAt.of_le (by simp)),
    fromLine_axis, toLine.symm_apply_apply]
  rfl

theorem IsDensity.disc (ha : IsDensity α D s a) (hq : Disc E q z)
    (hv : V ∈ D.frames) (hx : (q z).val ∈ V.domain) :
    areaFactor V q z * a (q z) = α.pull (Subtype.val ∘ q) z 1 := by
  have he := ha _ _ hq.param V hv (by rwa [liftLine_apply]) axis
  change α.pull ((Subtype.val ∘ q) ∘ toLine.symm) (toLine z) axis =
    a (liftLine q (toLine z)) * weight (D := D) V (liftLine q) (toLine z) at he
  have hf := hq.1
  rw [← toLine.symm_apply_apply z] at hf
  rw [α.pull_comp fromLine_analytic.contDiffAt hf, fromLine_axis, toLine.symm_apply_apply,
    liftLine_apply, hq.factor hv hx] at he
  rw [mul_comm, he]

theorem disc_curvature (hu : TraceEq E 1 D.π D.frames s u (fun x => -(2 * Real.pi) * a x))
    (hq : Disc E q z) (hv : V ∈ D.frames) (hx : (q z).val ∈ V.domain) :
    areaFactor V q z * a (q z) = minusDDC (u ∘ q) z 1 := by
  have he := curvature_axis hu hq.param hv (by rwa [liftLine_apply] : _ ∈ V.domain)
  change minusDDC ((u ∘ q) ∘ toLine.symm) (toLine z) axis =
    a (liftLine q (toLine z)) * weight (D := D) V (liftLine q) (toLine z) at he
  have hd : ContDiffAt ℝ ∞ (u ∘ q) z := by
    have h := (hu _ _ hq.param).1
    have t := h.comp (f := toLine) z ((toLine_analytic.of_le (m := ∞) (by simp)).restrict_scalars
      ℝ).contDiffAt
    simpa only [Function.comp_assoc, liftLine, LinearIsometryEquiv.symm_comp_self,
      Function.comp_id] using t
  rw [← toLine.symm_apply_apply z] at hd
  rw [minusDDC_comp hd fromLine_analytic.contDiffAt, fromLine_axis,
    toLine.symm_apply_apply, liftLine_apply, hq.factor hv hx] at he
  rw [mul_comm, he]

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {K : Set ℂ}

theorem disc_integral (G : MetricFibre D s) (hk : MeasurableSet K)
    (hq : ∀ z ∈ K, Disc E q z) (hi : InjOn q K) (hv : V ∈ D.frames)
    (hx : ∀ z ∈ K, (q z).val ∈ V.domain) {f : level D.π s → ℝ} (hf : Continuous f)
    {F : ℂ → ℝ} (he : ∀ z ∈ K, areaFactor V q z * f (q z) = F z) :
    MeasurableSet (q '' K) ∧ IntegrableOn F K ∧
      (∫ x in q '' K, f x ∂G.volume) = ∫ z in K, F z := by
  have hk' := toLine_embedding.measurableSet_image' hk
  have hq' : ∀ w ∈ toLine '' K, Param E (liftLine q) w := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hq z hz).param
  have hi' : InjOn (liftLine q) (toLine '' K) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [liftLine_apply, liftLine_apply] at h
    exact congrArg _ (hi hz hw h)
  have hx' : ∀ w ∈ toLine '' K, (liftLine q w).val ∈ V.domain := by
    rintro _ ⟨z, hz, rfl⟩
    rw [liftLine_apply]
    exact hx z hz
  have him : liftLine q '' (toLine '' K) = q '' K := by
    rw [image_image]
    simp only [liftLine_apply]
  have hm := (patch_area G hk' hq' hi' hv hx').1
  obtain ⟨h₁, h₂⟩ := patch_integral G hk' hq' hi' hv hx' hf
  rw [him] at hm h₂
  rw [toLine_volume.setIntegral_image_emb toLine_embedding] at h₂
  have hh : EqOn (fun z => weight (D := D) V (liftLine q) (toLine z) *
      f (liftLine q (toLine z))) F K := by
    intro z hz
    dsimp only
    rw [(hq z hz).factor hv (hx z hz), liftLine_apply, he z hz]
  exact ⟨hm, ((toLine_volume.integrableOn_image toLine_embedding).mp h₁).congr_fun hh hk,
    h₂.trans (setIntegral_congr_fun hk hh)⟩

end ArchimedeanHeightPairing
