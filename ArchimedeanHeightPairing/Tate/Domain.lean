module

public import ArchimedeanHeightPairing.Tate.Forms
public import ArchimedeanHeightPairing.Tate.Area
import Mathlib.Tactic

/-!
# Disintegration in one Tate annulus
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

abbrev domain (r : ℝ) (q : ℂ) := tateFundamentalAnnulus r 1 q

@[expose] def width (q : ℂ) := Real.log ‖q‖⁻¹

theorem width_pos (hq : q ≠ 0) (ht : ‖q‖ < 1) : 0 < width q :=
  Real.log_pos ((one_lt_inv₀ (norm_pos_iff.mpr hq)).mpr ht)

theorem log_deck (hq : q ≠ 0) (hz : z ≠ 0) (k : ℤ) :
    Real.log ‖q^k * z‖ = Real.log ‖z‖ - (k:ℝ) * width q := by
  rw [norm_mul,norm_zpow,Real.log_mul (zpow_ne_zero _ (norm_ne_zero_iff.mpr hq))
    (norm_ne_zero_iff.mpr hz),Real.log_zpow,width,Real.log_inv]
  ring

theorem mem_domain (hr : 0 < r) (hq : q ≠ 0) (hz : z ≠ 0) :
    z ∈ domain r q ↔ Real.log r ≤ Real.log ‖z‖ ∧ Real.log ‖z‖ < Real.log r + width q := by
  have hp := norm_pos_iff.mpr hq
  have h := norm_pos_iff.mpr hz
  unfold domain tateFundamentalAnnulus
  simp only [mem_ofPred_eq,pow_one]
  rw [← Real.log_le_log_iff hr h, ← Real.log_lt_log_iff h (mul_pos hr (inv_pos.mpr hp)),
    Real.log_mul hr.ne' (inv_pos.mpr hp).ne']
  rfl

theorem representative (hr : 0 < r) (hq : q ≠ 0) (ht : ‖q‖ < 1) (hz : z ≠ 0) :
    ∃! k : ℤ, q^k * z ∈ domain r q := by
  let L := width q
  have hl := width_pos hq ht
  let k := ⌊(Real.log ‖z‖ - Real.log r) / L⌋
  have he (j : ℤ) : k = j ↔ q^j * z ∈ domain r q := by
    rw [mem_domain hr hq (mul_ne_zero (zpow_ne_zero _ hq) hz),log_deck hq hz]
    unfold k L
    rw [Int.floor_eq_iff,le_div_iff₀ hl,div_lt_iff₀ hl]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  exact ⟨k,(he k).mp rfl,fun j hj => ((he j).mpr hj).symm⟩

theorem domain_ne (hr : 0 < r) (hz : z ∈ domain r q) : z ≠ 0 :=
  norm_pos_iff.mp (hr.trans_le hz.1)

theorem mem_shell (hr : 0 < r) (hR : r < R)
    (hq : q ≠ 0) (ht : ‖q‖ < r / R) : annulus r R ⊆ domain r q := by
  intro w hw
  have hu := (lt_div_iff₀ (hr.trans hR)).mp ht
  have he : R < r * ‖q‖⁻¹ :=
    (lt_mul_inv_iff₀ (norm_pos_iff.mpr hq)).mpr ((mul_comm _ _).trans_lt hu)
  exact ⟨hw.1.le,by simpa only [pow_one] using hw.2.trans he⟩

/-- A holomorphic cover of a regular fibre by ℂ*, with its precise deck relation. -/
structure Cover (D : Degeneration E X 1) (s q : ℂ) where
  p : ℂ → level D.π s
  nz : q ≠ 0
  small : ‖q‖ < 1
  chart : ∀ z : ℂ, z ≠ 0 → Disc E p z
  onto : ∀ x, ∃ z : ℂ, z ≠ 0 ∧ p z = x
  deck : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → (p z = p w ↔ ∃ k : ℤ, q^k * z = w)

namespace Cover

variable (C : Cover D s q)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem action (hz : z ≠ 0) (k : ℤ) : C.p (q^k * z) = C.p z :=
  ((C.deck _ _ hz (mul_ne_zero (zpow_ne_zero _ C.nz) hz)).mpr ⟨k,rfl⟩).symm

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem bijective (hr : 0 < r) : BijOn C.p (domain r q) univ := by
  refine ⟨mapsTo_univ _ _,?_,?_⟩
  · intro z hz w hw he
    have hn := domain_ne hr hz
    obtain ⟨k,rfl⟩ := (C.deck z w hn (domain_ne hr hw)).mp he
    have hk := (representative hr C.nz C.small hn).unique (y₁ := 0)
      (by simpa using hz) hw
    simp [← hk]
  intro x _
  obtain ⟨z,hz,rfl⟩ := C.onto x
  obtain ⟨k,hk⟩ := (representative hr C.nz C.small hz).exists
  exact ⟨_,hk,C.action hz k⟩

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem integral (G : MetricFibre D s) (hr : 0 < r)
    {f : level D.π s → ℝ} (hf : Continuous f) {g : ℂ → ℝ}
    (he : ∀ z ∈ domain r q, ∀ V ∈ D.frames, (C.p z).val ∈ V.domain →
      areaFactor V C.p z * f (C.p z) = g z) :
    (∫ x, f x ∂G.volume) = ∫ z in domain r q, g z := by
  let K := {z : ℂ | r ≤ ‖z‖} ∩ closedBall (0:ℂ) (r * (‖q‖ ^ 1)⁻¹)
  have hk : IsCompact K :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have hs : domain r q ⊆ K := fun _ h => ⟨h.1,mem_closedBall_zero_iff.mpr h.2.le⟩
  have hm : MeasurableSet (domain r q) := (isClosed_le continuous_const
    continuous_norm).measurableSet.inter (isOpen_lt continuous_norm continuous_const).measurableSet
  have hb := C.bijective hr
  have h := (integrate G hk hm hs (fun _ h => C.chart _ (norm_pos_iff.mp (hr.trans_le h.1)))
    hb.injOn hf he).2.2
  rwa [hb.image_eq,setIntegral_univ] at h

end Cover
end ArchimedeanHeightPairing.Tate
