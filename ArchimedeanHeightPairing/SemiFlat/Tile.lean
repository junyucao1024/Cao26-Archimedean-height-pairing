module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# A normalized Haar integral in Betti coordinates
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical Pointwise

namespace ArchimedeanHeightPairing.SemiFlat


@[expose] def tile := ZSpan.fundamentalDomain Complex.basisOneI

@[expose] def box : Set ℂ := Complex.basisOneI.parallelepiped

theorem compact_box : IsCompact box := Complex.basisOneI.parallelepiped.isCompact

theorem tile_box : tile =ᵐ[volume] box :=
  ZSpan.fundamentalDomain_ae_parallelepiped Complex.basisOneI volume

theorem tile_measurable : MeasurableSet tile :=
  ZSpan.fundamentalDomain_measurableSet _

theorem tile_mem {z : ℂ} : z ∈ tile ↔ z.re ∈ Ico 0 1 ∧ z.im ∈ Ico 0 1 := by
  simp [tile,ZSpan.mem_fundamentalDomain,Fin.forall_fin_two,Complex.coe_basisOneI_repr]

theorem volume_tile : volume tile = 1 := by
  have he : tile = Complex.measurableEquivRealProd ⁻¹' (Ico 0 1 ×ˢ Ico 0 1) :=
    Set.ext fun _ => tile_mem
  rw [he,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) _ = _
  simp [Real.volume_Ico]

@[expose] def mean (g : ℂ → ℝ) := ∫ w in tile, g w

theorem mean_box (g : ℂ → ℝ) : mean g = ∫ w in box, g w :=
  setIntegral_congr_set tile_box

theorem mean_const (r : ℝ) : mean (fun _ => r) = r := by
  simp [mean,measureReal_def,volume_tile]

theorem integrable {g : ℂ → ℝ} (hg : Continuous g) : IntegrableOn g tile := by
  have h := hg.continuousOn.integrableOn_compact compact_box (μ := volume)
  rwa [IntegrableOn,Measure.restrict_congr_set tile_box]

theorem mean_add {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun w => f w + g w) = mean f + mean g :=
  integral_add (integrable hf) (integrable hg)

theorem mean_sub {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun w => f w - g w) = mean f - mean g :=
  integral_sub (integrable hf) (integrable hg)

theorem mean_mul (r : ℝ) (f : ℂ → ℝ) :
    mean (fun w => r * f w) = r * mean f := integral_const_mul _ _

theorem mean_shift (f : ℂ → ℝ)
    (hf : ∀ (w : ℂ) (m n : ℤ), f (m + n * Complex.I + w) = f w) (a : ℂ) :
    mean (fun w => f (a + w)) = mean f := by
  let L := Submodule.span ℤ (range (⇑Complex.basisOneI))
  have hi (g : L) (w : ℂ) : f (g +ᵥ w) = f w := by
    obtain ⟨m,hm⟩ := (Complex.basisOneI.mem_span_iff_repr_mem ℤ _).mp g.property 0
    obtain ⟨n,hn⟩ := (Complex.basisOneI.mem_span_iff_repr_mem ℤ _).mp g.property 1
    have he : g.val = (m : ℂ) + n * Complex.I := by
      have hr : (m : ℝ) = g.val.re := hm
      have hi : (n : ℝ) = g.val.im := hn
      apply Complex.ext <;> simp [hr,hi]
    change f (g.val + w) = _
    rw [he,hf]
  have hd : IsAddFundamentalDomain L tile volume :=
    ZSpan.isAddFundamentalDomain Complex.basisOneI volume
  have ht : MeasurableEmbedding (fun w => a + w) :=
    (Homeomorph.addLeft a).toMeasurableEquiv.measurableEmbedding
  rw [mean,← (measurePreserving_add_left volume a).setIntegral_image_emb ht]
  let : VAddInvariantMeasure L ℂ volume :=
    inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup ℂ volume)
  exact (hd.vadd_of_comm a).setIntegral_eq hd hi

end ArchimedeanHeightPairing.SemiFlat
