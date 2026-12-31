module

public import ArchimedeanHeightPairing.NonHolder.AppendixB.NodalPeriod
public import ArchimedeanHeightPairing.NonHolder.AppendixB.PicardLefschetz
public import ArchimedeanHeightPairing.NonHolder.AppendixB.TubularInverse
public import ArchimedeanHeightPairing.NonHolder.AppendixB.Pairing2D

@[expose] public section
noncomputable section

/-!
# Local uniformization for prescribed period and chart data
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixB

open ArchimedeanHeightPairing.NonHolder.Core
open Metric Set

/-- Inversion equivalence on `ℂ*` used when the nodal Poincaré residue has sign `-1`. -/
private noncomputable def invEquivCStar : cStar ≃ cStar where
  toFun z := ⟨(z : ℂ)⁻¹, inv_ne_zero z.2⟩
  invFun z := ⟨(z : ℂ)⁻¹, inv_ne_zero z.2⟩
  left_inv z := Subtype.ext (inv_inv (z : ℂ))
  right_inv z := Subtype.ext (inv_inv (z : ℂ))

/-- **Lemma B.1 (`lem:k3_In_uniformization`)** together with non-vacuity for all `n ≥ 1`. -/
theorem lemK3InUniformization_proof : LemK3InUniformizationProp := by
  refine ⟨nonempty_coreGermData, ?_⟩
  intro n hn G
  -- Step (a): nodal period normalization
  obtain ⟨_, hp0, _, ε_p, hεp_pos, hεp_le, hp_unit_ep, _, _⟩ :=
    nodalPeriodNormalizationStep_proof G.r₀ G.rNode G.hVolume G.hrNode_pos G.hrNode_lt
      G.hVolume_holo G.hVolume_zero_ne
  let pPeriod : ℂ → ℂ := fun s =>
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      circleIntegral (fun z₁ : ℂ => -G.hVolume (z₁, s / z₁) / z₁) 0 G.rNode
  -- Step (b): Picard–Lefschetz monodromy and Tate parameter q(s) = s^n ψ(s)
  obtain ⟨_, q, ψ, hq_diff_e0, hψ_unit_e0, _, hq_eq_e0, hq_bound_e0, hq_fac_e0, hAJ_e0⟩ :=
    picardLefschetzTateParamStep_proof n G.ε₀ G.monodromyM G.tauLift hn G.hε₀ G.hMonodromyAbs
      G.hTauHolo G.hTauImPos G.hTauMonodromy
  -- Shrink disk to ε₁ = min G.ε₀ ε_p
  set ε₁ : ℝ := min G.ε₀ ε_p
  have hε₁_pos : 0 < ε₁ := lt_min G.hε₀ hεp_pos
  have hε₁_le_e0 : ε₁ ≤ G.ε₀ := min_le_left _ _
  have hε₁_le_ep : ε₁ ≤ ε_p := min_le_right _ _
  have hε₁_le_min : ε₁ ≤ min G.ε₀ (G.r₀ * G.rNode) :=
    le_min hε₁_le_e0 (le_trans hε₁_le_ep hεp_le)
  have hp_unit : IsHolomorphicUnitOn (openDisk ε₁) pPeriod :=
    ⟨hp_unit_ep.1.mono (openDisk_mono hε₁_le_ep),
      fun s hs => hp_unit_ep.2 s (openDisk_mono hε₁_le_ep hs)⟩
  have hq_diff : DifferentiableOn ℂ q (openDisk ε₁) :=
    hq_diff_e0.mono (openDisk_mono hε₁_le_e0)
  have hψ_unit : IsHolomorphicUnitOn (openDisk ε₁) ψ :=
    ⟨hψ_unit_e0.1.mono (openDisk_mono hε₁_le_e0),
      fun s hs => hψ_unit_e0.2 s (openDisk_mono hε₁_le_e0 hs)⟩
  have hq_fac : ∀ s ∈ openDisk ε₁, q s = s ^ n * ψ s :=
    fun s hs => hq_fac_e0 s (openDisk_mono hε₁_le_e0 hs)
  have hq_bound : ∀ s ∈ puncturedDisk ε₁, 0 < ‖q s‖ ∧ ‖q s‖ < 1 :=
    fun s hs => hq_bound_e0 s (puncturedDisk_mono hε₁_le_e0 hs)
  -- Coordinate ζ₀ = w₀^{residueSign} on C₀Open
  let ζ₀ : G.C₀Open ≃ cStar :=
    if G.residueSign = 1 then G.w₀ else G.w₀.trans invEquivCStar
  have hζ₀_sigma : (ζ₀ G.σ₀Zero : ℂ) = 1 := by
    rcases G.hResidueSign with hpos | hneg
    · simp only [ζ₀, hpos, ↓reduceIte]
      exact G.hw₀_sigma
    · have hne : G.residueSign ≠ 1 := by omega
      simp only [ζ₀, hne, ↓reduceIte, Equiv.trans_apply]
      change ((G.w₀ G.σ₀Zero : ℂ))⁻¹ = 1
      rw [G.hw₀_sigma, inv_one]
  have hζ₀_form : ∀ x : G.C₀Open, (ζ₀ x : ℂ) = (G.w₀ x : ℂ) ^ G.residueSign := by
    intro x
    rcases G.hResidueSign with hpos | hneg
    · simp only [ζ₀, hpos, ↓reduceIte, zpow_one]
    · simp only [ζ₀, hneg, zpow_neg_one]
      rfl
  -- Step (c): construct CoreUniformizationConclusion G
  refine ⟨{
    ε₁ := ε₁
    hε₁_pos := hε₁_pos
    hε₁_le := hε₁_le_min
    pPeriod := pPeriod
    hpUnit := hp_unit
    hpZero := hp0
    q := q
    ψ := ψ
    hqHolo := hq_diff
    hψUnit := hψ_unit
    hqFactor := hq_fac
    hqBound := hq_bound
    ζ₀ := ζ₀
    hζ₀_sigma := hζ₀_sigma
    hζ₀_form := hζ₀_form
    hAbelJacobi := by
      intro w hw
      have hw' : w ∈ upperHalfPlaneAbove (-Real.log G.ε₀ / (2 * Real.pi)) := by
        rw [mem_upperHalfPlaneAbove] at hw ⊢
        have hlog : Real.log ε₁ ≤ Real.log G.ε₀ := Real.log_le_log hε₁_pos hε₁_le_e0
        have hpi : 0 < 2 * Real.pi := by positivity
        have hdiv : -Real.log G.ε₀ / (2 * Real.pi) ≤ -Real.log ε₁ / (2 * Real.pi) :=
          div_le_div_of_nonneg_right (neg_le_neg hlog) hpi.le
        exact lt_of_le_of_lt hdiv hw
      exact ⟨hq_eq_e0 w hw', (hAJ_e0 w hw').2.2⟩
    hTubularInverse := by
      intro rTilde₁ r₁ r₂ rTilde₂ hrT1_pos hrT1_lt hr1_lt hr2_lt hrT1_lt1 hrT2_gt1
      have hclosed_sub : closedAnnulus rTilde₁ rTilde₂ ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ G.V_ann := by
        rintro ⟨w, s⟩ ⟨hw, hs⟩
        exact G.hV_contains_C0 ⟨norm_pos_iff.mp (lt_of_lt_of_le hrT1_pos hw.1), hs⟩
      have hzeta0 : ∀ w ∈ closedAnnulus rTilde₁ rTilde₂, G.zetaMap (w, 0) = w := fun w hw =>
        G.hZetaOnC0 w (norm_pos_iff.mp (lt_of_lt_of_le hrT1_pos hw.1))
      obtain ⟨ε, Φ₁, hε_pos, hε_lt, hΦ₁_diff, hq_small, hright_inv, hzero_id, hinj, horbit⟩ :=
        tubularInverseAndBaseCoordStep_proof.2 n ε₁ rTilde₁ r₁ r₂ rTilde₂ ψ G.V_ann G.zetaMap
          hn hε₁_pos hrT1_pos hrT1_lt hr1_lt hr2_lt hrT1_lt1 hrT2_gt1 hψ_unit G.hV_open
          hclosed_sub G.hZetaHolo hzeta0
      refine ⟨ε, Φ₁, hε_pos, hε_lt, hΦ₁_diff, ?_, hright_inv, hzero_id, hinj, ?_⟩
      · intro s hs
        rw [hq_fac s (openDisk_mono hε_lt.le hs)]
        exact hq_small s hs
      · intro s hs ζ₁ hζ₁ ζ₂ hζ₂
        have hqs : q s = s ^ n * ψ s := hq_fac s (openDisk_mono hε_lt.le hs.1)
        have hbd := hq_bound s (puncturedDisk_mono hε_lt.le hs)
        rw [hqs] at hbd ⊢
        exact horbit s hs hbd.1 hbd.2 ζ₁ hζ₁ ζ₂ hζ₂
  }⟩

def LocalEstimates : Prop :=
  NodalPeriodNormalizationStepProp ∧
  PicardLefschetzTateParamStepProp ∧
  TubularInverseAndBaseCoordStepProp ∧
  LemK3InUniformizationProp ∧
  PropB2PotentialAndIntegrabilityStepProp ∧
  PropNonHolderExampleProp

theorem local_estimates : LocalEstimates :=
  ⟨nodalPeriodNormalizationStep_proof,
   picardLefschetzTateParamStep_proof,
   tubularInverseAndBaseCoordStep_proof,
   lemK3InUniformization_proof,
   propB2PotentialAndIntegrabilityStep_proof,
   propNonHolderExample_proof⟩

end ArchimedeanHeightPairing.NonHolder.AppendixB
