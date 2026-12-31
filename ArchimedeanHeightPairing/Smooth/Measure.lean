module

public import ArchimedeanHeightPairing.Smooth.Sampling
import Mathlib.Tactic

/-!
# Fixed Lebesgue integrals and the two weights

The positive area measure and an arbitrary form use the same
partition. The only change is their vertical coefficient.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Regular

open MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s t : ℂ} {V : Frame X} {α β : Form E X}
    {a b u : level D.π t → ℝ} {p : X → ℝ}

namespace Cover

variable (H : Cover D s)

@[expose] def W (t : ℂ) (b : H.B) :=
  (H.tile b.1).χ (H.point t b) *
    areaValue (H.tile b.1).C (H.tile b.1).V (t,H.z b)

@[expose] def A (α : Form E X) (t : ℂ) (b : H.B) :=
  (H.tile b.1).χ (H.point t b) * formValue (H.tile b.1).C α (t,H.z b)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem integrable (i : H.centres) :
    Integrable (fun _ => (1:ℝ)) (volume.comap (Subtype.val : ↥(H.tile i).K → Line)) :=
  (integrableOn_iff_comap_subtypeVal (s := (H.tile i).K) measurableSet_closedBall).mp
    (integrableOn_const measure_closedBall_lt_top.ne)

@[expose] def block (i : H.centres) : C(H.B,ℝ) →L[ℝ] ℝ :=
  (Sections.integrate (H.integrable i)).comp (ContinuousMap.compCLM ℝ ℝ
    (ContinuousMap.sigmaMk (X := fun i => ↥(H.tile i).K) i))

@[expose] def L : C(H.B,ℝ) →L[ℝ] ℝ := ∑ i, H.block i

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem block_value (i : H.centres) (w : C(H.B,ℝ)) {f : Line → ℝ}
    (he : ∀ z (hz : z ∈ (H.tile i).K), w ⟨i,⟨z,hz⟩⟩ = f z) :
    H.block i w = ∫ z in (H.tile i).K, f z := by
  rw [block, ContinuousLinearMap.comp_apply, Sections.integrate_apply,
    ← integral_subtype_comap (show MeasurableSet (H.tile i).K from measurableSet_closedBall)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [mul_one]
  exact he z z.property

namespace Good

variable {H} (ht : H.Good t)
include ht

theorem represents (ha : IsDensity α D t a) (b : H.B) :
    H.A α t b = H.W t b * a (ht.fibre b) := by
  let P := H.tile b.1
  let := (show Nonempty (level D.π t) from ⟨ht.fibre b⟩)
  have hz : H.z b ∈ P.C.domain t := (ht.coords b).1
  have he : P.C.lift t (H.z b) = ht.fibre b := Subtype.ext (P.C.lift_val hz)
  have hx : (P.C.lift t (H.z b)).val ∈ P.V.domain := by rw [he]; exact (ht.coords b).2
  have h := ha _ _ (P.C.param hz) _ P.frame hx axis
  rw [Nat.cast_ofNat, form_slice P.C hz, area_slice P.C hz P.frame hx, he, mul_comm] at h
  unfold A W
  rw [mul_assoc]
  exact congrArg ((P.χ (H.point t b)) * ·) h

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem block_eq (G : MetricFibre D t) (i : H.centres) (w : C(H.B,ℝ)) (hu : Continuous u)
    (he : ∀ b, w b = H.W t b * u (ht.fibre b)) :
    H.block i w = ∫ x, (H.tile i).χ x.val * u x ∂G.volume := by
  let := G.connected
  let P := H.tile i
  have ht' := ball_subset_closedBall (ht.mem i)
  have hsub : P.K ⊆ P.C.domain t := fun _ hy => (P.mem ht' hy).1
  have hv (z : Line) (hz : z ∈ P.K) : (P.C.lift t z).val ∈ P.V.domain := by
    rw [P.C.lift_val (hsub hz)]
    exact (P.mem ht' hz).2
  have hh := (patch_integral G (show MeasurableSet P.K from measurableSet_closedBall)
    (fun _ hz => P.C.param (hsub hz)) ((P.C.lift_injective t).mono hsub) P.frame hv
    ((P.smooth.continuous.comp continuous_subtypeVal).mul hu)).2
  have hzero (x : level D.π t) (hx : x ∉ P.C.lift t '' P.K) :
      P.χ x.val * u x = 0 := by
    by_contra hn
    have hm := P.inner_mem (left_ne_zero_of_mul hn)
    have hk : P.C.coord x.val ∈ P.K := ball_subset_closedBall
      (ball_subset_ball (show P.r/4 ≤ P.r by linarith [P.pos]) hm.2)
    exact hx ⟨_, hk, (P.C.slice t).left_inv hm.1⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := (P.χ ∘ (Subtype.val : level D.π t → X)) * u) hzero] at hh
  refine Eq.trans ?_ hh.symm
  apply H.block_value
  intro z hz
  have hl : P.C.lift t z = ht.fibre ⟨i,⟨z,hz⟩⟩ := Subtype.ext (P.C.lift_val (hsub hz))
  dsimp only [Pi.mul_apply, Function.comp_apply, weight]
  rw [he, area_slice P.C (hsub hz) P.frame (hv z hz), hl, ← mul_assoc, mul_comm (areaValue _ _ _)]
  rfl

theorem integrate (G : MetricFibre D t) (w : C(H.B,ℝ)) (hu : Continuous u)
    (he : ∀ b, w b = H.W t b * u (ht.fibre b)) :
    H.L w = ∫ x, u x ∂G.volume := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hi (i : H.centres) (_ : i ∈ Finset.univ) :
      Integrable (fun x : level D.π t => (H.tile i).χ x.val * u x) G.volume :=
    Poisson.integrable G.g (((H.tile i).smooth.continuous.comp continuous_subtypeVal).mul hu)
  simp only [L, sum_apply]
  simp_rw [fun i => ht.block_eq G i w hu he]
  rw [← integral_finsetSum _ hi]
  exact integral_congr_ae <| Eventually.of_forall fun x => by
    simp only [← Finset.sum_mul, ht.one x.val x.property, one_mul]

end Good

end Cover

end ArchimedeanHeightPairing.Regular
