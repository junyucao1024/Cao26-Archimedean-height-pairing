module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-!
# Derivatives with values in a space of continuous functions

A single neighbourhood in parameter space works for the whole
compact set. The vector-valued mean value inequality then controls
the first order remainder in the sup norm.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Regular

namespace Sections

variable {K E F Z : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {s : E} {z : K → Z} {f : E → K → F}

theorem tube {T : Type*} [TopologicalSpace T] {s : T} {P : T → K → Prop}
    (h : ∀ k, ∀ᶠ q : T × K in 𝓝 (s,k), P q.1 q.2) :
    ∀ᶠ t in 𝓝 s, ∀ k, P t k := by
  have hi : {s} ×ˢ (univ : Set K) ⊆ interior {q : T × K | P q.1 q.2} := by
    rintro ⟨t,k⟩ ⟨he,_⟩
    change t = s at he
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h k)
  obtain ⟨U,V,ho,_,hs,hv,hu⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior hi
  filter_upwards [ho.eventually_mem (hs (mem_singleton _))] with t ht k
  exact interior_subset (hu (show (t,k) ∈ U ×ˢ V from ⟨ht,hv (mem_univ _)⟩))

@[expose] def pack (f : E → K → F) (s : E) : C(K,F) :=
  if h : Continuous (f s) then ⟨f s,h⟩ else 0

omit [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem pack_eq (h : Continuous (f s)) (k : K) : pack f s k = f s k := by
  rw [pack,dite_eq_left h]
  rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_pack
    (hc : ∀ᶠ t in 𝓝 s, Continuous (f t))
    (h : ∀ k, ContinuousAt (Function.uncurry f) (s,k)) :
    ContinuousAt (pack f) s := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh (k : K) : ∀ᶠ q : E × K in 𝓝 (s,k), ‖f q.1 q.2 - f s q.2‖ < ε/2 :=
    (((h k).sub ((hc.self_of_nhds.continuousAt).comp continuousAt_snd)).norm.eventually
      (gt_mem_nhds (by simp [half_pos hε])))
  filter_upwards [hc,tube (P := fun t k => ‖f t k - f s k‖ < ε/2) hh] with t ht ha
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr ?_) (half_lt_self hε)
  intro k
  rw [sub_apply,pack_eq ht,pack_eq hc.self_of_nhds]
  exact (ha k).le

@[expose] def assemble : C(K,E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K,F) := by
  let T : C(K,E →L[ℝ] F) →ₗ[ℝ] E →ₗ[ℝ] C(K,F) :=
     { toFun := fun g =>
        { toFun := fun v => ⟨fun k => g k v, g.continuous.clm_apply continuous_const⟩
          map_add' := by intro v w; ext k; simp
          map_smul' := by intro r v; ext k; simp }
       map_add' := by intro g h; ext v k; rfl
       map_smul' := by intro r g; ext v k; rfl }
  exact LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := C(K,E →L[ℝ] F)) (F := E) (G := C(K,F)) T 1 (by
      intro g v
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun k => ?_
      exact ((g k).le_opNorm v).trans (mul_le_mul_of_nonneg_right
        (g.norm_coe_le_norm k) (norm_nonneg _)))

@[simp] theorem assemble_apply (g : C(K,E →L[ℝ] F)) (v : E) (k : K) :
    assemble g v k = g k v := rfl

theorem has_derivative {g : E → K → E →L[ℝ] F}
    (hc : ∀ᶠ t in 𝓝 s, Continuous (f t) ∧ Continuous (g t) ∧
        ∀ k, HasFDerivAt (fun y => f y k) (g t k) t)
    (hg : ∀ k, ContinuousAt (Function.uncurry g) (s,k)) :
    HasFDerivAt (pack f) (assemble (pack g s)) s := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hd := continuous_pack (hc.mono fun _ h => h.2.1) hg
  have hu := hc.and (hd.eventually (ball_mem_nhds _ hε))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hu
  have h₀ := hc.self_of_nhds
  filter_upwards [ball_mem_nhds s hr] with t ht
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun k => ?_
  simp only [sub_apply,assemble_apply,pack_eq (hb ht).1.1,
    pack_eq h₀.1,pack_eq h₀.2.1]
  apply (convex_ball s r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun y => f y k) (f' := fun y => g y k)
    (fun y hy => ((hb hy).1.2.2 k).hasFDerivWithinAt) _ (mem_ball_self hr) ht
  intro y hy
  have h := (mem_ball.mp (hb hy).2).le
  rw [dist_eq_norm] at h
  simpa only [sub_apply,pack_eq (hb hy).1.2.1,pack_eq h₀.2.1] using
    ((ContinuousMap.norm_le _ hε.le).mp h k)

end Sections

end ArchimedeanHeightPairing.Regular
