module

public import ArchimedeanHeightPairing.Period.Sheets
import Mathlib.Tactic

/-!
# Finiteness of symplectic volume and square integrability of the period

The total mass of disjoint sheets is finite on compact sets. This is
proved by local change of variables and compact induction. In particular
the integral of the lattice covolume over the *whole* affine regular
base is finite, including the end at infinity.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {s w z : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

open Betti

variable {C D : Patch F} {a b a' b' : ℝ}

variable (S : Symplectic E X)

open scoped ENNReal

namespace Sheets

variable (A : Sheets F)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem mono {K L : Set X} (h : K ⊆ L) : A.mass S K ≤ A.mass S L :=
  tsum_le_tsum fun _ => lintegral_mono_set fun _ hu => ⟨hu.1,h hu.2⟩

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem union (K L : Set X) : A.mass S (K ∪ L) ≤ A.mass S K + A.mass S L := by
  unfold mass
  rw [← tsum_add]
  refine tsum_le_tsum fun i => ?_
  have he : A.part (K ∪ L) i = A.part K i ∪ A.part L i := by
    rw [part, preimage_union,inter_union_distrib_left]
    rfl
  rw [he]
  exact lintegral_union_le _ _ _

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem finite {K : Set X} (hk : IsCompact K) : A.mass S K < ⊤ := by
  refine hk.induction_on (p := fun K => A.mass S K < ⊤) ?_
    (fun _ _ h ht => (A.mono S h).trans_lt ht) (fun K L hK hL =>
      (A.union S K L).trans_lt (ENNReal.add_lt_top.mpr ⟨hK,hL⟩)) ?_
  · simp [mass,part]
  intro x _
  let d := S.c x
  let V := d.e.source ∩ d.e ⁻¹' ball (d.e x) 1
  have ho : IsOpen V := d.e.continuousOn.isOpen_inter_preimage d.e.open_source isOpen_ball
  have hv : V ⊆ (S.c x).e.source := inter_subset_left
  refine ⟨V,mem_nhdsWithin_of_mem_nhds
    (ho.mem_nhds ⟨S.cover _, mem_ball_self one_pos⟩), (A.chart_bound S ho hv).trans_lt ?_⟩
  exact (measure_mono (show (S.c x).e '' V ⊆ ball (d.e x) 1 from image_subset_iff.mpr
    inter_subset_right)).trans_lt measure_ball_lt_top

end Sheets

namespace Atlas

variable (A : Atlas P) [T2Space X] [CompactSpace X]

theorem area_finite : (∫⁻ s in locus F, ENNReal.ofReal (A.area S s)) < ⊤ := by
  obtain ⟨B⟩ := Sheets.exists_sheets A
  refine lt_of_eq_of_lt ?_ (B.finite S isCompact_univ)
  rw [← B.cover, lintegral_iUnion B.measurable B.disjoint]
  apply tsum_congr
  intro i
  have h : B.part univ i = (B.c i).sheet (B.V i) := by simp [Sheets.part]
  rw [h, ← Patch.volume_formula S (B.measurable i) (B.sub i)]
  exact setLIntegral_congr_fun (B.measurable i) fun _ hs =>
    congrArg ENNReal.ofReal (A.local_area S (B.sub i hs))

variable (χ : Detector)

theorem square (h : ∀ s ∈ locus F, A.p S χ s ≠ 0) :
    IntegrableOn (fun s => ‖A.p S χ s‖^2) (locus F) := by
  obtain ⟨c,hc,he⟩ := A.lower S χ h
  have ha : ContinuousOn (fun s => ‖A.p S χ s‖^2) (locus F) :=
    (A.hol S χ).continuousOn.norm.pow 2
  have hm := (open_locus F).measurableSet
  refine ⟨(ha.aestronglyMeasurable hm),?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_ : ℝ))]
  refine lt_of_le_of_lt (b := ENNReal.ofReal c⁻¹ *
    ∫⁻ s in locus F, ENNReal.ofReal (A.area S s)) ?_
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (A.area_finite S))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hm] with s hs
  have hn := pow_pos (norm_pos_iff.mpr (h s hs)) 2
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hc).mpr ((le_div_iff₀ hn).mp (he _ hs)))

end Atlas
end Elliptic
end ArchimedeanHeightPairing
