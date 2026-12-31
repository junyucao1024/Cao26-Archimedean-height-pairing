module

public import ArchimedeanHeightPairing.Smooth.Sections
import Mathlib.Tactic

/-!
# Smooth dependence on parameters in local coordinates

The compact index space need not be a manifold. It suffices
to have a continuous coordinate map and a smooth extension in
those coordinates separately near each point.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Regular

namespace Sections

variable {E : Type} {K F Z : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {s : E} {z : K → Z} {f : E → K → F}

@[expose] def Local (z : K → Z) (f : E → K → F) (s : E) : Prop :=
  Continuous z ∧ ∀ k, ∃ g : E × Z → F, ContDiffAt ℝ ∞ g (s,z k) ∧
    ∀ᶠ q : E × K in 𝓝 (s,k), f q.1 q.2 = g (q.1,z q.2)

@[expose] def diff (f : E → K → F) (t : E) (k : K) :=
  fderiv ℝ (fun u => f u k) t

namespace Local

omit [CompactSpace K] in
theorem derivative (h : Local z f s) : Local z (diff f) s := by
  refine ⟨h.1,fun k => ?_⟩
  obtain ⟨g,hg,he⟩ := h.2 k
  let D := fun q : E × Z => fderiv ℝ (fun u => g (u,q.2)) q.1
  have hd : ContDiffAt ℝ ∞ D (s,z k) := by
    have hu : ContDiffAt ℝ (∞+1) (fun p : (E × Z) × E => g (p.2,p.1.2)) ((s,z k),s) :=
      (hg.of_le (m := ∞+1) (by simp)).comp (f := fun p : (E × Z) × E => (p.2,p.1.2))
        ((s,z k),s) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
    exact hu.fderiv_succ contDiffAt_fst
  refine ⟨D,hd,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr he] with q hq
  have hx : (fun u => f u q.2) =ᶠ[𝓝 q.1] fun u => g (u,z q.2) :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually hq
  exact hx.fderiv_eq

omit [CompactSpace K] in
theorem germ (h : Local z f s) (k : K) :
    ∀ᶠ q : E × K in 𝓝 (s,k),
      ContinuousAt (Function.uncurry f) q ∧
      DifferentiableAt ℝ (fun t => f t q.2) q.1 := by
  obtain ⟨g,hg,he⟩ := h.2 k
  have hv : Continuous (fun p : E × K => (p.1,z p.2)) :=
    continuous_fst.prodMk (h.1.comp continuous_snd)
  have h' : ∀ᶠ q : E × K in 𝓝 (s,k), ContDiffAt ℝ 1 g (q.1,z q.2) :=
    hv.continuousAt.eventually ((hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp))
  filter_upwards [eventually_eventually_nhds.mpr he,h'] with q hq hg'
  refine ⟨(hg'.continuousAt.comp (f := fun p : E × K => (p.1,z p.2)) hv.continuousAt).congr (hq.mono fun _ ht => ht.symm),?_⟩
  have hx : (fun u => f u q.2) =ᶠ[𝓝 q.1] fun u => g (u,z q.2) :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually hq
  exact ((hg'.differentiableAt one_ne_zero).comp (f := fun u => (u,z q.2)) q.1
    (differentiableAt_id.prodMk (differentiableAt_const _))).congr_of_eventuallyEq hx

theorem near (h : Local z f s) :
    ∀ᶠ t in 𝓝 s, (∀ k, ContinuousAt (Function.uncurry f) (t,k)) ∧
      Continuous (f t) ∧ ∀ k, HasFDerivAt (fun y => f y k) (diff f t k) t := by
  have hh := tube (P := fun t k => ContinuousAt (Function.uncurry f) (t,k) ∧
    DifferentiableAt ℝ (fun y => f y k) t) h.germ
  filter_upwards [hh] with t ht
  refine ⟨fun k => (ht k).1, continuous_iff_continuousAt.mpr fun k => ?_,
    fun k => (ht k).2.hasFDerivAt⟩
  exact (ht k).1.comp (continuousAt_const.prodMk_nhds continuousAt_id)

theorem packed (h : Local z f s) : ∀ᶠ t in 𝓝 s, ∀ k, pack f t k = f t k :=
  h.near.mono fun _ ht => pack_eq ht.2.1

theorem eventually_derivative (h : Local z f s) :
    ∀ᶠ t in 𝓝 s, HasFDerivAt (pack f) (assemble (pack (diff f) t)) t := by
  have hu := h.near.and h.derivative.near
  filter_upwards [eventually_eventually_nhds.mpr hu] with t ht
  exact has_derivative (ht.mono fun _ hy => ⟨hy.1.2.1,hy.2.2.1,hy.1.2.2⟩) ht.self_of_nhds.2.1

theorem smooth (h : Local z f s) : ContDiffAt ℝ ∞ (pack f) s := by
  rw [contDiffAt_infty]
  intro n
  induction n generalizing F with
  | zero =>
    have he := h.eventually_derivative
    exact contDiffAt_zero.mpr ⟨_, he, fun _ hh => hh.continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    have he := h.eventually_derivative
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨assemble ∘ pack (diff f),⟨_,he,fun _ hy => hy⟩,?_⟩
    exact assemble.contDiff.contDiffAt.comp s (ih h.derivative)

end Local
end Sections

end ArchimedeanHeightPairing.Regular
