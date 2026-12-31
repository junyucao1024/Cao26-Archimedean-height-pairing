module

public import ArchimedeanHeightPairing.Tate.Domain
import Mathlib.Tactic

/-!
# Vertical density and its periods in a Tate chart
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Tate

open ArchimedeanHeightPairing.NonHolder.Core

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

variable {D : Degeneration E X 1} {r R : ℝ} {a b : ℝ → ℝ} {z s q : ℂ}
    {α β : Form E X}

/-- Compatibility of the chart across the central fibre with the regular quotients.
No metric or integral hypotheses enter here. -/
structure Compatible (A : Tube D r R) (C : Cover D s q) : Prop where
  small : ‖q‖ < r / R
  agrees : ∀ z ∈ annulus r R, (C.p z).val = A.P s z

namespace Compatible
variable {A : Tube D r R} {C : Cover D s q} (h : Compatible A C)
    (ht : ‖s‖ < 1)

theorem open_annulus : IsOpen (annulus r R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

include h ht
omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem inside (hz : z ∈ annulus r R) :
    (C.p z).val ∈ A.U ∧ A.Z (C.p z).val = z := by
  rw [h.agrees z hz]
  have hw := A.chart s ht z hz
  exact ⟨hw.1,hw.2.2⟩

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem region (hz : z ∈ domain r q) : (C.p z).val ∈ A.U ↔ z ∈ annulus r R := by
  refine ⟨fun hx => ?_,fun hn => (h.inside ht hn).1⟩
  have ha := A.ann _ hx
  have he : C.p (A.Z (C.p z).val) = C.p z := by
    apply Subtype.ext
    have hi := A.inverse _ hx
    rwa [show D.π (C.p z).val = s from (C.p z).property,← h.agrees _ ha] at hi
  have hr := zero_lt_one.trans A.inner
  have hab := (C.bijective hr).injOn (mem_shell hr A.outer C.nz h.small ha) hz he
  exact hab ▸ ha

variable [T2Space X]

theorem pull (ha : IsZeroMeanBumpOn r R a) (hz : z ∈ domain r q) :
    (A.form ha).pull (Subtype.val ∘ C.p) z 1 = Tube.kernel a z := by
  by_cases hn : z ∈ annulus r R
  · apply A.pull ha (C.chart _ (Tube.nz A.inner hn)).1 (h.inside ht hn).1
    filter_upwards [open_annulus.eventually_mem hn] with w hw
    exact (h.inside ht hw).2
  have he := mt (h.region ht hz).mp hn
  have hz' : Tube.kernel a z = 0 :=
    not_ne_iff.mp (mt (Tube.support A.inner A.outer ha) hn)
  rw [hz',Form.pull,A.eval ha]
  exact ite_eq_right he

open ArchimedeanHeightPairing.NonHolder.AppendixB

theorem pull_all (ha : IsZeroMeanBumpOn r R a) (hz : z ≠ 0) :
    (A.form ha).pull (Subtype.val ∘ C.p) z 1 =
      periodicLift (Real.log r) (width q) a (Real.log ‖z‖) / (4 * Real.pi * ‖z‖ ^ 2) := by
  have hr := zero_lt_one.trans A.inner
  obtain ⟨k,hk⟩ := (representative hr C.nz C.small hz).exists
  let m : ℂ → ℂ := fun w => q^k * w
  have hne := mul_ne_zero (zpow_ne_zero k C.nz) hz
  have hc : ContDiffAt ℂ ω m z := contDiffAt_const.mul contDiffAt_id
  have he : Subtype.val ∘ C.p =ᶠ[𝓝 z] (Subtype.val ∘ C.p) ∘ m := by
    filter_upwards [isOpen_ne.eventually_mem hz] with w hw
    exact congrArg Subtype.val (C.action hw k).symm
  have hd : fderiv ℂ m z 1 = q^k := by
    have hh : HasDerivAt m (q^k) z := by
      simpa using (hasDerivAt_id' z).const_mul (q^k)
    exact (fderiv_apply_one_eq_deriv).trans hh.deriv
  have hh := (mem_domain hr C.nz hne).mp hk
  rw [log_deck C.nz hz] at hh
  have hp := periodicLift_eq_shift (width_pos C.nz C.small) a (Real.log ‖z‖) k
    (x₁ := Real.log r) (by linarith [hh.1]) (by linarith [hh.2])
  rw [(A.form ha).pull_congr he,(A.form ha).pull_comp hc (C.chart _ hne).1,hd,
    show q ^ k = q ^ k • (1 : ℂ) by simp,Form.pull_smul]
  change ‖q ^ k‖ ^ 2 * (A.form ha).pull _ (q ^ k * z) 1 = _
  rw [h.pull ht ha hk,Tube.kernel,log_deck C.nz hz,hp,norm_mul]
  have hn := norm_ne_zero_iff.mpr (zpow_ne_zero k C.nz)
  field_simp

end Compatible
end ArchimedeanHeightPairing.Tate
