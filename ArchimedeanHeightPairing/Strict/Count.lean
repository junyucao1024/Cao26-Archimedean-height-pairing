module

public import ArchimedeanHeightPairing.Strict.Transverse
import Mathlib.Tactic

/-!
# Counting the sheets on a transverse disc

Distinct source sheets give distinct target sheets by injectivity off
the divisor. The lower bound on the order shows that all target sheets
occur. The inverse of any one of them therefore converges to the
given centre, ruling out a second strict transform over that point.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic

variable {R : Resolution B Y D 0} {A : Branches B R.π} {i j : A.Index} {x : X}

namespace Resolution

variable {c : Cross B R.π} {d : Cross E D.π}


namespace Above

variable (h : Above R c d)
include h

theorem count {U : Set Y} (hu : U ∈ 𝓝 c.centre) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), c.m = d.m ∧
      ∀ k ∈ d.roots, R.inv (d.right (d.sheet s true k 0)) ∈ U := by
  filter_upwards [self_mem_nhdsWithin, h.sheets hu] with s hs hh
  have hm (b : c.roots) : ∃ k : d.roots, ∃ y ∈ U, y ∈ c.e.source ∧
      (c.e y).1 = c.sheet s true b 0 ∧ R.inv (d.right (d.sheet s true k 0)) = y := by
    obtain ⟨y, hy, hy', hw, hp, hv⟩ := hh _ b.property
    have he : R.π y = s := by
      have he := c.sheet_pow s true b.property (y := 0) (Or.inl h.source)
      rw [h.source, pow_zero, mul_one] at he
      rw [c.eq hy', hw, h.source, pow_zero, mul_one, he, mul_div_cancel₀ _ c.unit]
    have hz : (d.e (R.f y)).1 ^ d.m * (0 : ℂ) ^ d.n = s / d.a := by
      have hπ := d.eq hp
      rw [R.zero_base, he, hv] at hπ
      rw [eq_div_iff d.unit, mul_comm _ d.a, ← mul_assoc, ← hπ]
    obtain ⟨k, hk, hke⟩ := d.cover hs true hz
    exact ⟨⟨k, hk⟩, y, hy, hy', hw, by rw [hke, d.right_rep hp hv,
      R.inv_apply (he.trans_ne hs)]⟩
  choose u y hy hy' hw he using hm
  have hi : Function.Injective u := by
    intro b b' hb
    have hyy := (he b).symm.trans ((congrArg
      (fun k : d.roots => R.inv (d.right (d.sheet s true k 0))) hb).trans (he b'))
    exact Subtype.ext (c.unique hs true (Or.inl h.source)
      ((hw b).symm.trans ((congrArg (fun a => (c.e a).1) hyy).trans (hw b'))))
  have hc := Fintype.card_le_of_injective u hi
  rw [Fintype.card_coe, Fintype.card_coe, c.card_roots, d.card_roots] at hc
  have hm' := le_antisymm hc h.order
  have hu' : Function.Bijective u := (Fintype.bijective_iff_injective_and_card u).mpr ⟨hi, by
    rw [Fintype.card_coe, Fintype.card_coe, c.card_roots, d.card_roots, hm']⟩
  refine ⟨hm', fun k hk => ?_⟩
  obtain ⟨b, hb⟩ := hu'.2 ⟨k, hk⟩
  have hbe := he b
  rw [hb] at hbe
  exact hbe.symm ▸ hy b

theorem multiplicity : c.m = d.m :=
  (h.count univ_mem).exists.choose_spec.1

theorem inverse_tends :
    Tendsto (fun s => R.inv (d.right (d.sheet s true 1 0))) (𝓝[≠] 0) (𝓝 c.centre) := by
  refine tendsto_nhds.mpr fun U ho hu => ?_
  exact (h.count (ho.mem_nhds hu)).mono fun _ hh => hh.2 1 (d.root_mem.mpr (one_pow _))

theorem unique [T2Space Y] {c' : Cross B R.π} (h' : Above R c' d) :
    c.centre = c'.centre := tendsto_nhds_unique h.inverse_tends h'.inverse_tends

end Above
end Resolution
end ArchimedeanHeightPairing
