module

public import ArchimedeanHeightPairing.Interior.Cube
public import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.ScalarPoissonHessianTwo
import Mathlib.Tactic

/-!
# The whole-plane Hessian estimate

Enlarge a centered square until it contains the support and cancel its
volume normalization from the two sides of the cube estimate. The
resulting constant is independent of both the square and the function.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

namespace Cube

open Homogenization

theorem encloses {K : Set P} (h : IsCompact K) :
    ∃ m : ℤ, K ⊆ openCubeSet (originCube 2 m) := by
  obtain ⟨R,hR⟩ := h.isBounded.subset_ball 0
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2*R) (by norm_num : (1:ℝ) < 3)
  refine ⟨m,fun x hx => mem_openCubeSet_originCube_iff.mpr fun i => ?_⟩
  have hi := (norm_le_pi_norm x i).trans_lt (mem_ball_zero_iff.mp (hR hx))
  rw [Real.norm_eq_abs,abs_lt] at hi
  rw [zpow_natCast]
  constructor <;> linarith

theorem source_mem {f : P → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (Q : TriadicCube 2) (a : ENNReal) : MemLp (source f) a (normalizedCubeMeasure Q) := by
  have hm (i : Fin 2) : MemLp (part i (part i f)) a volume :=
    (smooth (smooth hf i) i).continuous.memLp_of_hasCompactSupport (compact (compact hc i) i)
  have hs : source f = -(part 0 (part 0 f) + part 1 (part 1 f)) := by
    ext x
    simp [source,Fin.sum_univ_two]
  rw [hs]
  exact (((hm 0).add (hm 1)).neg.restrict _).smul_measure ENNReal.ofReal_ne_top

theorem cancel {Q : TriadicCube 2} {a C : ENNReal} {f g : P → ℝ}
    (hf : Continuous f) (hs : tsupport f ⊆ openCubeSet Q)
    (he : eLpNorm f a (normalizedCubeMeasure Q) ≤ C * eLpNorm g a (normalizedCubeMeasure Q)) :
    eLpNorm f a ≤ C * eLpNorm g a := by
  let d := ENNReal.ofReal (cubeVolume Q)⁻¹
  have hd : 0 < d := ENNReal.ofReal_pos.mpr (inv_pos.mpr (cubeVolume_pos Q))
  have ht : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp : 0 < d ^ (1 / a).toReal := ENNReal.rpow_pos_of_nonneg hd ENNReal.toReal_nonneg
  change eLpNorm f a (d • cubeMeasure Q) ≤ C * eLpNorm g a (d • cubeMeasure Q) at he
  rw [eLpNorm_smul_measure_of_ne_zero hd.ne',eLpNorm_smul_measure_of_ne_zero hd.ne',
    smul_eq_mul,smul_eq_mul,mul_left_comm C,cubeMeasure,
    volume_restrict_cubeSet_eq_volume_restrict_openCubeSet,
    eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable
      ((subset_tsupport _).trans hs)] at he
  have hb := (ENNReal.mul_le_mul_iff_right hp.ne'
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ht)).mp he
  exact hb.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

theorem endpoint {q : FiniteLpExponent} (hq : 2 ≤ q.exponent.toReal) :
    ∃ C : ENNReal, C < ⊤ ∧ ∀ (m : ℤ) (F : P → ℝ),
      MemLp F 2 (normalizedCubeMeasure (originCube 2 m)) →
      MemLp F q.exponent (normalizedCubeMeasure (originCube 2 m)) →
      ∀ u : H10Function (openCubeSet (originCube 2 m)),
        CubeDirichletWeakPoissonProblem (originCube 2 m) u F →
        ∃ H : HasWeakHessianOn _ u.toH1Function,
          eLpNorm (fun x => HilbertMat.ofMat (fun i j => H.hess i j x)) q.exponent
            (normalizedCubeMeasure (originCube 2 m)) ≤
            C * eLpNorm F q.exponent (normalizedCubeMeasure (originCube 2 m)) := by
  rcases eq_or_lt_of_le hq with he | ht
  · have h : q.exponent = 2 := by
      apply (ENNReal.toReal_eq_toReal_iff' q.lt_top.ne (by norm_num)).mp
      simpa using he.symm
    simp only [h]
    obtain ⟨C,hC,hb⟩ := CubeCalderonZygmund.exists_scalarPoisson_hessianHilbertMat_normalizedCubeMeasure_le_two 2
    refine ⟨C,hC,fun m F hm _ u hu => ?_⟩
    obtain ⟨H,_,hh⟩ := hb m F hm u hu
    exact ⟨H,hh⟩
  obtain ⟨C,hC,hb⟩ := CubeCalderonZygmund.exists_scalarPoisson_hessianHilbertMat_normalizedCubeMeasure_le_of_two_lt 2 q ht
  refine ⟨C,hC,fun m F hm hn u hu => ?_⟩
  obtain ⟨H,_,hh⟩ := hb m F hm hn u hu
  exact ⟨H,hh⟩

theorem estimate {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ENNReal, C < ⊤ ∧ ∀ f : P → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ i j, eLpNorm (part j (part i f)) (ENNReal.ofReal p) ≤
        C * eLpNorm (source f) (ENNReal.ofReal p) := by
  let q : FiniteLpExponent :=
    ⟨ENNReal.ofReal p,ENNReal.one_lt_ofReal.mpr (by linarith),ENNReal.ofReal_lt_top⟩
  have hq : 2 ≤ q.exponent.toReal := by
    change 2 ≤ (ENNReal.ofReal p).toReal
    rwa [ENNReal.toReal_ofReal (by linarith)]
  obtain ⟨C,hC,h⟩ := endpoint (q := q) hq
  refine ⟨C,hC,fun f hf hc i j => ?_⟩
  obtain ⟨m,hs⟩ := encloses hc.isCompact
  let Q := originCube 2 m
  obtain ⟨H,hb⟩ := h m (source f) (source_mem hf hc Q _) (source_mem hf hc Q _) _
    (weak hf hc hs)
  have hh := (smooth (smooth hf i) j).continuous
  apply cancel hh ((support _ _).trans ((support _ _).trans hs))
  refine le_trans (eLpNorm_mono_ae hh.aestronglyMeasurable ?_) hb
  have he := coord hf hc hs H i j
  have hh' : part j (part i f) =ᵐ[normalizedCubeMeasure Q] H.hess i j := by
    rw [normalizedCubeMeasure,cubeMeasure,volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact he.filter_mono (Measure.ae_smul_measure_le _)
  filter_upwards [hh'] with x hx
  rw [hx,Real.norm_eq_abs]
  simpa using HilbertMat.abs_apply_sub_apply_le_norm
    (HilbertMat.ofMat fun k l => H.hess k l x) 0 i j

end Cube

end ArchimedeanHeightPairing.Interior
