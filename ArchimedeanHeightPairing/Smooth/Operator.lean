module

public import ArchimedeanHeightPairing.Smooth.Fredholm
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic

/-!
# Continuous kernels and a fixed integration functional

The functional can integrate over a finite disjoint union of
compact coordinate discs. Positivity is needed only for the
averaging argument on a single fibre.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Regular

namespace Sections

open ContinuousLinearMap

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

@[expose] def rows : C(K × K,ℝ) →L[ℝ] C(K,C(K,ℝ)) where
  toFun k := k.curry
  map_add' := by intro k l; ext x y; rfl
  map_smul' := by intro a k; ext x y; rfl
  cont := ContinuousMap.continuous_curry

omit [T2Space K] in
@[expose] def contract (L : C(K,ℝ) →L[ℝ] ℝ) : C(K,ℝ) →L[ℝ] C(K,ℝ) →L[ℝ] ℝ :=
  (compL ℝ C(K,ℝ) C(K,ℝ) ℝ L).comp (ContinuousLinearMap.mul ℝ C(K,ℝ))

omit [T2Space K] in
theorem contract_apply (L : C(K,ℝ) →L[ℝ] ℝ) (u w : C(K,ℝ)) :
    contract L w u = L (w * u) := rfl

@[expose] def operator (L : C(K,ℝ) →L[ℝ] ℝ) :
    C(K × K,ℝ) →L[ℝ] C(K,ℝ) →L[ℝ] C(K,ℝ) :=
  assemble.comp (((contract L).compLeftContinuous ℝ K).comp rows)

theorem apply (L : C(K,ℝ) →L[ℝ] ℝ) (k : C(K × K,ℝ)) (u : C(K,ℝ)) (x : K) :
    operator L k u x = L (k.curry x * u) := rfl

theorem compact_operator (L : C(K,ℝ) →L[ℝ] ℝ) (k : C(K × K,ℝ)) :
    IsCompactOperator (operator L k) :=
  compact ((contract L).compLeftContinuous ℝ K (rows k))

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {s : E} {z : K → Z}
    {f u : E → K → ℝ} {k : E → K × K → ℝ}

theorem parametric (L : C(K,ℝ) →L[ℝ] ℝ) (hf : Local z f s)
    (hk : Local (fun q => (z q.1,z q.2)) k s) (hc : ∀ᶠ t in 𝓝 s, Continuous (u t))
    (he : ∀ᶠ t in 𝓝 s, ∀ x, u t x - operator L (pack k t) (pack u t) x = f t x)
    (hh : ∀ w : C(K,ℝ), (∀ x, operator L (pack k s) w x = w x) → w = 0) :
    ContDiffAt ℝ ∞ (pack u) s := by
  have hd := ContinuousLinearMap.contDiff (E := C(K × K,ℝ)) (𝕜 := ℝ)
    (F := C(K,ℝ) →L[ℝ] C(K,ℝ)) (n := ∞) (operator L)
  refine smooth_solution (T := fun t => operator L (pack k t))
    (hd.contDiffAt.comp s hk.smooth) hf.smooth
    (invertible (compact_operator L _) (fun w hw => hh w fun x => DFunLike.congr_fun hw x)) ?_
  filter_upwards [he,hc,hf.packed] with t ht hu h
  ext x
  rw [sub_apply,pack_eq hu,h]
  exact ht x

end Sections

end ArchimedeanHeightPairing.Regular
