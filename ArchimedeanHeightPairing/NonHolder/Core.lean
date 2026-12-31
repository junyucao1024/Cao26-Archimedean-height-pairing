module

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section
noncomputable section

/-!
# Analytic domains, potentials and model hypotheses
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.Core

open MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff Real Topology

/-! ## 1. Analytic Domains, `dd^c`, and Log-Hölder / Hölder Predicates -/

def openDisk (r : ℝ) : Set ℂ := Metric.ball (0 : ℂ) r
def puncturedDisk (r : ℝ) : Set ℂ := Metric.ball (0 : ℂ) r \ {0}
def cStar : Set ℂ := { ζ : ℂ | ζ ≠ 0 }
def annulus (r₁ r₂ : ℝ) : Set ℂ := { ζ : ℂ | r₁ < ‖ζ‖ ∧ ‖ζ‖ < r₂ }
def closedAnnulus (r₁ r₂ : ℝ) : Set ℂ := { ζ : ℂ | r₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r₂ }
def upperHalfPlaneAbove (c : ℝ) : Set ℂ := { w : ℂ | c < w.im }
def IsHolomorphicUnitOn (U : Set ℂ) (ψ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ ψ U ∧ ∀ s ∈ U, ψ s ≠ 0

noncomputable def planarLaplacian (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) z 1 1 + fderiv ℝ (fderiv ℝ φ) z Complex.I Complex.I

noncomputable def ddcDensity1D (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1 / (4 * Real.pi)) * planarLaplacian φ z

noncomputable def logHolderModulus (r : ℝ) : ℝ :=
  if 0 < r ∧ r < 1 then 1 / Real.log (r⁻¹) else 0

def IsLogHolderNearZero (f : ℂ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ s s' : ℂ, s ∈ openDisk δ → s' ∈ openDisk δ → |f s - f s'| ≤ C * logHolderModulus ‖s - s'‖

def IsHolderNearZero (f : ℂ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧
    ∀ s s' : ℂ, s ∈ openDisk δ → s' ∈ openDisk δ → |f s - f s'| ≤ C * ‖s - s'‖ ^ γ

def IsHolderAtZero (f : ℂ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧
    ∀ s : ℂ, s ∈ openDisk δ → |f s - f 0| ≤ C * ‖s‖ ^ γ

def LogModulusConcaveAndCoordStepProp : Prop :=
  (StrictMonoOn logHolderModulus (Set.Ico (0 : ℝ) (Real.exp (-2))) ∧
    ConcaveOn ℝ (Set.Ico (0 : ℝ) (Real.exp (-2))) logHolderModulus ∧
    ∀ s s' : ℂ, ‖s‖ < Real.exp (-2) / 2 → ‖s'‖ < Real.exp (-2) / 2 →
      |logHolderModulus ‖s‖ - logHolderModulus ‖s'‖| ≤ logHolderModulus ‖s - s'‖) ∧
  (∀ c : ℝ, c ≠ 0 →
    let F : ℂ → ℝ := fun s => c * logHolderModulus ‖s‖
    IsLogHolderNearZero F ∧ ¬ IsHolderAtZero F ∧ ¬ IsHolderNearZero F) ∧
  (∀ (f : ℂ → ℝ) (sTilde : ℂ → ℂ) (r₀ : ℝ),
    0 < r₀ → DifferentiableOn ℂ sTilde (openDisk r₀) → sTilde 0 = 0 → deriv sTilde 0 ≠ 0 →
      (IsLogHolderNearZero f ↔ IsLogHolderNearZero (f ∘ sTilde)) ∧
      (IsHolderAtZero f ↔ IsHolderAtZero (f ∘ sTilde)) ∧
      (IsHolderNearZero f ↔ IsHolderNearZero (f ∘ sTilde)))

/-! ## 2. Appendix B: Kodaira `I_n` Tate Uniformization & Local Non-Hölder Pairing -/

def TateOrbitRel (q : ℂ) (ζ₁ ζ₂ : ℂ) : Prop :=
  ζ₁ ∈ cStar ∧ ζ₂ ∈ cStar ∧ ∃ k : ℤ, ζ₁ = q ^ k * ζ₂

def LatticeOrbitRel (τ : ℂ) (z₁ z₂ : ℂ) : Prop :=
  ∃ k₁ k₂ : ℤ, z₁ - z₂ = (k₁ : ℂ) + (k₂ : ℂ) * τ

/-- Lemma B.1 Proof Step (b): Picard–Lefschetz monodromy & Tate parameter `q(s) = s^n ψ(s)`. -/
def PicardLefschetzTateParamStepProp : Prop :=
  ∀ (n : ℕ) (ε₀ : ℝ) (m : ℤ) (tauTilde : ℂ → ℂ),
    1 ≤ n → 0 < ε₀ → |m| = (n : ℤ) →
    let H_cov : Set ℂ := upperHalfPlaneAbove (-Real.log ε₀ / (2 * Real.pi))
    DifferentiableOn ℂ tauTilde H_cov →
    (∀ w ∈ H_cov, 0 < (tauTilde w).im) →
    (∀ w ∈ H_cov, tauTilde (w + 1) = tauTilde w + (m : ℂ)) →
      m = (n : ℤ) ∧
      ∃ q ψ : ℂ → ℂ,
        DifferentiableOn ℂ q (openDisk ε₀) ∧ IsHolomorphicUnitOn (openDisk ε₀) ψ ∧ q 0 = 0 ∧
        (∀ w ∈ H_cov,
          q (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)) =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * tauTilde w)) ∧
        (∀ s ∈ puncturedDisk ε₀, 0 < ‖q s‖ ∧ ‖q s‖ < 1) ∧
        (∀ s ∈ openDisk ε₀, q s = s ^ n * ψ s) ∧
        (∀ w ∈ H_cov,
          let s : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (0 : ℂ)) = 1 ∧
          (∀ ζ ∈ cStar, ∃ z : ℂ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) = ζ) ∧
          (∀ z₁ z₂ : ℂ, LatticeOrbitRel (tauTilde w) z₁ z₂ ↔
            TateOrbitRel (q s)
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z₁))
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z₂))))

/-- Lemma B.1 Proof Step (c): base coordinate `s̃ = s ψ(s)^{1/n}` & annular inverse `Φ`. -/
def TubularInverseAndBaseCoordStepProp : Prop :=
  (∀ (n : ℕ) (ε₀ : ℝ) (ψ : ℂ → ℂ),
    1 ≤ n → 0 < ε₀ → IsHolomorphicUnitOn (openDisk ε₀) ψ →
      ∃ (ε₁ : ℝ) (W : Set ℂ) (sTilde sTildeInv : ℂ → ℂ),
        0 < ε₁ ∧ ε₁ ≤ ε₀ ∧ IsOpen W ∧ (0 : ℂ) ∈ W ∧
        DifferentiableOn ℂ sTilde (openDisk ε₁) ∧ DifferentiableOn ℂ sTildeInv W ∧
        sTilde 0 = 0 ∧ deriv sTilde 0 ≠ 0 ∧ Set.BijOn sTilde (openDisk ε₁) W ∧
        (∀ s ∈ openDisk ε₁, sTildeInv (sTilde s) = s) ∧
        (∀ w ∈ W, sTilde (sTildeInv w) = w) ∧
        (∀ s ∈ openDisk ε₁, (sTilde s) ^ n = s ^ n * ψ s)) ∧
  (∀ (n : ℕ) (ε₀ rTilde₁ r₁ r₂ rTilde₂ : ℝ) (ψ : ℂ → ℂ)
      (V : Set (ℂ × ℂ)) (zetaFam : ℂ × ℂ → ℂ),
    1 ≤ n → 0 < ε₀ → 0 < rTilde₁ → rTilde₁ < r₁ → r₁ < r₂ → r₂ < rTilde₂ →
    rTilde₁ < 1 → 1 < rTilde₂ → IsHolomorphicUnitOn (openDisk ε₀) ψ → IsOpen V →
    closedAnnulus rTilde₁ rTilde₂ ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ V →
    DifferentiableOn ℂ zetaFam V →
    (∀ w ∈ closedAnnulus rTilde₁ rTilde₂, zetaFam (w, 0) = w) →
      ∃ (ε : ℝ) (Φ₁ : ℂ × ℂ → ℂ),
        0 < ε ∧ ε < ε₀ ∧ DifferentiableOn ℂ Φ₁ (annulus r₁ r₂ ×ˢ openDisk ε) ∧
        (∀ s ∈ openDisk ε, ‖s ^ n * ψ s‖ < r₁ / r₂) ∧
        (∀ ζ ∈ annulus r₁ r₂, ∀ s ∈ openDisk ε,
          (Φ₁ (ζ, s), s) ∈ V ∧ zetaFam (Φ₁ (ζ, s), s) = ζ) ∧
        (∀ ζ ∈ annulus r₁ r₂, Φ₁ (ζ, 0) = ζ) ∧
        Set.InjOn (fun p : ℂ × ℂ => (Φ₁ p, p.2)) (annulus r₁ r₂ ×ˢ openDisk ε) ∧
        (∀ s ∈ puncturedDisk ε, 0 < ‖s ^ n * ψ s‖ → ‖s ^ n * ψ s‖ < 1 →
          ∀ ζ₁ ∈ annulus r₁ r₂, ∀ ζ₂ ∈ annulus r₁ r₂,
            TateOrbitRel (s ^ n * ψ s) ζ₁ ζ₂ ↔ ζ₁ = ζ₂))

structure CoreGermData (n : ℕ) where
  ε₀ : ℝ
  hε₀ : 0 < ε₀
  r₀ : ℝ
  rNode : ℝ
  hrNode_pos : 0 < rNode
  hrNode_lt : rNode < r₀
  hVolume : ℂ × ℂ → ℂ
  hVolume_holo : DifferentiableOn ℂ hVolume (openDisk r₀ ×ˢ openDisk r₀)
  hVolume_zero_ne : hVolume (0, 0) ≠ 0
  C₀Open : Type
  w₀ : C₀Open ≃ cStar
  σ₀Zero : C₀Open
  hw₀_sigma : (w₀ σ₀Zero : ℂ) = 1
  residueSign : ℤ
  hResidueSign : residueSign = 1 ∨ residueSign = -1
  monodromyM : ℤ
  hMonodromyAbs : |monodromyM| = (n : ℤ)
  tauLift : ℂ → ℂ
  hTauHolo : DifferentiableOn ℂ tauLift (upperHalfPlaneAbove (-Real.log ε₀ / (2 * Real.pi)))
  hTauImPos : ∀ w ∈ upperHalfPlaneAbove (-Real.log ε₀ / (2 * Real.pi)), 0 < (tauLift w).im
  hTauMonodromy : ∀ w ∈ upperHalfPlaneAbove (-Real.log ε₀ / (2 * Real.pi)),
    tauLift (w + 1) = tauLift w + (monodromyM : ℂ)
  V_ann : Set (ℂ × ℂ)
  hV_open : IsOpen V_ann
  hV_contains_C0 : cStar ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ V_ann
  zetaMap : ℂ × ℂ → ℂ
  hZetaHolo : DifferentiableOn ℂ zetaMap V_ann
  hZetaOnC0 : ∀ w ∈ cStar, zetaMap (w, 0) = w

structure CoreUniformizationConclusion {n : ℕ} (G : CoreGermData n) where
  ε₁ : ℝ
  hε₁_pos : 0 < ε₁
  hε₁_le : ε₁ ≤ min G.ε₀ (G.r₀ * G.rNode)
  pPeriod : ℂ → ℂ
  hpUnit : IsHolomorphicUnitOn (openDisk ε₁) pPeriod
  hpZero : pPeriod 0 = -G.hVolume (0, 0)
  q : ℂ → ℂ
  ψ : ℂ → ℂ
  hqHolo : DifferentiableOn ℂ q (openDisk ε₁)
  hψUnit : IsHolomorphicUnitOn (openDisk ε₁) ψ
  hqFactor : ∀ s ∈ openDisk ε₁, q s = s ^ n * ψ s
  hqBound : ∀ s ∈ puncturedDisk ε₁, 0 < ‖q s‖ ∧ ‖q s‖ < 1
  ζ₀ : G.C₀Open ≃ cStar
  hζ₀_sigma : (ζ₀ G.σ₀Zero : ℂ) = 1
  hζ₀_form : ∀ x : G.C₀Open, (ζ₀ x : ℂ) = (G.w₀ x : ℂ) ^ G.residueSign
  hAbelJacobi :
    ∀ w ∈ upperHalfPlaneAbove (-Real.log ε₁ / (2 * Real.pi)),
      let s : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)
      q s = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * G.tauLift w) ∧
      ∀ z₁ z₂ : ℂ, LatticeOrbitRel (G.tauLift w) z₁ z₂ ↔
        TateOrbitRel (q s)
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z₁))
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z₂))
  hTubularInverse :
    ∀ rTilde₁ r₁ r₂ rTilde₂ : ℝ,
      0 < rTilde₁ → rTilde₁ < r₁ → r₁ < r₂ → r₂ < rTilde₂ → rTilde₁ < 1 → 1 < rTilde₂ →
        ∃ (ε : ℝ) (Φ₁ : ℂ × ℂ → ℂ),
          0 < ε ∧ ε < ε₁ ∧ DifferentiableOn ℂ Φ₁ (annulus r₁ r₂ ×ˢ openDisk ε) ∧
          (∀ s ∈ openDisk ε, ‖q s‖ < r₁ / r₂) ∧
          (∀ ζ ∈ annulus r₁ r₂, ∀ s ∈ openDisk ε,
            (Φ₁ (ζ, s), s) ∈ G.V_ann ∧ G.zetaMap (Φ₁ (ζ, s), s) = ζ) ∧
          (∀ ζ ∈ annulus r₁ r₂, Φ₁ (ζ, 0) = ζ) ∧
          Set.InjOn (fun p : ℂ × ℂ => (Φ₁ p, p.2)) (annulus r₁ r₂ ×ˢ openDisk ε) ∧
          (∀ s ∈ puncturedDisk ε, ∀ ζ₁ ∈ annulus r₁ r₂, ∀ ζ₂ ∈ annulus r₁ r₂,
            TateOrbitRel (q s) ζ₁ ζ₂ ↔ ζ₁ = ζ₂)

/-- Lemma B.1 (`lem:k3_In_uniformization`) and non-vacuity for all `n ≥ 1`. -/
def LemK3InUniformizationProp : Prop :=
  (∀ (n : ℕ), 1 ≤ n → Nonempty (CoreGermData n)) ∧
  (∀ (n : ℕ), 1 ≤ n → ∀ G : CoreGermData n, Nonempty (CoreUniformizationConclusion G))

def IsZeroMeanBumpOn (r₁ r₂ : ℝ) (a : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
    tsupport a ⊆ Set.Ioo (Real.log r₁) (Real.log r₂) ∧ (∫ x : ℝ, a x) = 0

noncomputable def firstMoment (a : ℝ → ℝ) : ℝ := ∫ x : ℝ, x * a x
noncomputable def secondAntideriv (a : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Set.Iic x, (x - t) * a t
noncomputable def pairingConst (a b : ℝ → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ x : ℝ, secondAntideriv a x * b x
noncomputable def periodicLift (x₁ L : ℝ) (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  a (x₁ + Int.fract ((x - x₁) / L) * L)
def tateFundamentalAnnulus (r₁ : ℝ) (n : ℕ) (s : ℂ) : Set ℂ :=
  { ζ : ℂ | r₁ ≤ ‖ζ‖ ∧ ‖ζ‖ < r₁ * (‖s‖ ^ n)⁻¹ }

def IsTateFiberPotential (r₁ : ℝ) (n : ℕ) (a : ℝ → ℝ) (s : ℂ) (φ : ℂ → ℝ) : Prop :=
  let L : ℝ := (n : ℝ) * Real.log (‖s‖⁻¹)
  ContDiffOn ℝ ∞ φ cStar ∧ (∀ ζ ∈ cStar, φ (s ^ n * ζ) = φ ζ) ∧
    (∀ ζ ∈ cStar,
      ddcDensity1D φ ζ =
        -(periodicLift (Real.log r₁) L a (Real.log ‖ζ‖)) / (4 * Real.pi * ‖ζ‖ ^ 2))

noncomputable def tateFiberPairingIntegral (r₁ : ℝ) (n : ℕ) (b : ℝ → ℝ) (s : ℂ)
    (φ : ℂ → ℝ) : ℝ :=
  ∫ ζ in tateFundamentalAnnulus r₁ n s, φ ζ * (b (Real.log ‖ζ‖) / (4 * Real.pi * ‖ζ‖ ^ 2))

/-- Proposition B.2 proof steps: antiderivative, zero integrals, smooth fiber potential. -/
def PropB2PotentialAndIntegrabilityStepProp : Prop :=
  ∀ (n : ℕ) (r₁ r₂ ε : ℝ) (a : ℝ → ℝ),
    1 ≤ n → 1 < r₁ → r₁ < r₂ → 0 < ε → ε < 1 → ε ^ n ≤ r₁ / r₂ → IsZeroMeanBumpOn r₁ r₂ a →
      (ContDiff ℝ ∞ (secondAntideriv a) ∧
        (∀ x : ℝ, deriv (deriv (secondAntideriv a)) x = a x) ∧
        (∀ x ≤ Real.log r₁, secondAntideriv a x = 0) ∧
        (∀ x ≥ Real.log r₂, secondAntideriv a x = -firstMoment a)) ∧
      (∀ s ∈ puncturedDisk ε,
        (∫ ζ in tateFundamentalAnnulus r₁ n s, a (Real.log ‖ζ‖) / (4 * Real.pi * ‖ζ‖ ^ 2)) = 0) ∧
      ((∫ ζ in cStar, a (Real.log ‖ζ‖) / (4 * Real.pi * ‖ζ‖ ^ 2)) = 0) ∧
      (∀ s ∈ puncturedDisk ε,
        let L : ℝ := (n : ℝ) * Real.log (‖s‖⁻¹)
        let x₁ : ℝ := Real.log r₁
        let phi : ℝ → ℝ := fun x => -secondAntideriv a x - (firstMoment a / L) * (x - x₁)
        let φ_s : ℂ → ℝ := fun ζ => periodicLift x₁ L phi (Real.log ‖ζ‖)
        annulus r₁ r₂ ⊆ tateFundamentalAnnulus r₁ n s ∧ IsTateFiberPotential r₁ n a s φ_s)

/-- Proposition B.2 (`prop:non_holder_example`) & Remark B.3 (`rmk:local_vs_global_forms`). -/
def PropNonHolderExampleProp : Prop :=
  (∀ (n : ℕ) (r₁ r₂ ε : ℝ) (a b : ℝ → ℝ),
    1 ≤ n → 1 < r₁ → r₁ < r₂ → 0 < ε → ε < 1 → ε ^ n ≤ r₁ / r₂ →
    IsZeroMeanBumpOn r₁ r₂ a → IsZeroMeanBumpOn r₁ r₂ b →
      (∀ s ∈ puncturedDisk ε, ∃ φ : ℂ → ℝ, IsTateFiberPotential r₁ n a s φ) ∧
      (∀ s ∈ puncturedDisk ε, ∀ φ : ℂ → ℝ, IsTateFiberPotential r₁ n a s φ →
        tateFiberPairingIntegral r₁ n b s φ =
          pairingConst a b -
            (firstMoment a * firstMoment b) / (2 * (n : ℝ)) * (1 / Real.log (‖s‖⁻¹))) ∧
      (let P : ℂ → ℝ := fun s =>
        if s = 0 then pairingConst a b
        else pairingConst a b -
          (firstMoment a * firstMoment b) / (2 * (n : ℝ)) * (1 / Real.log (‖s‖⁻¹))
       ContinuousOn P (openDisk ε) ∧ IsLogHolderNearZero P ∧
       (firstMoment a * firstMoment b ≠ 0 → ¬ IsHolderAtZero P ∧ ¬ IsHolderNearZero P)) ∧
      (∀ (ε' : ℝ) (ρ : ℂ → ℝ),
        0 < ε' → ε' < ε → ContDiff ℝ ∞ ρ → HasCompactSupport ρ → (∀ s ∈ openDisk ε', ρ s = 1) →
        ∀ s ∈ puncturedDisk ε', ∀ φ : ℂ → ℝ, IsTateFiberPotential r₁ n a s φ →
          tateFiberPairingIntegral r₁ n (fun x => ρ s * b x) s (fun ζ => ρ s * φ ζ) =
            tateFiberPairingIntegral r₁ n b s φ)) ∧
  (∀ r₁ r₂ : ℝ, 1 < r₁ → r₁ < r₂ →
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Set.Ioo (Real.log r₁) (Real.log r₂) ∧
      (∀ x : ℝ, 0 ≤ χ x) ∧ (∃ x : ℝ, 0 < χ x) ∧
      IsZeroMeanBumpOn r₁ r₂ (deriv χ) ∧ 0 < firstMoment (deriv χ) * firstMoment (deriv χ))

/-! ## 3. Appendix C: Explicit Elliptic K3 Surface & Algebraic Geometry -/

noncomputable def appCWeierstrassPolyCurve : WeierstrassCurve (Polynomial ℂ) where
  a₁ := 1; a₂ := 0; a₃ := 0; a₄ := -Polynomial.X ^ 2
  a₆ := 2 * Polynomial.X ^ 2 - 6 * Polynomial.X ^ 6 + Polynomial.X ^ 12

noncomputable def appCWeierstrassCurve (s : ℂ) : WeierstrassCurve ℂ where
  a₁ := 1; a₂ := 0; a₃ := 0; a₄ := -s ^ 2; a₆ := 2 * s ^ 2 - 6 * s ^ 6 + s ^ 12

def appCAffineEquation (s u v : ℂ) : ℂ :=
  v ^ 2 + u * v - (u ^ 3 - s ^ 2 * u + (2 * s ^ 2 - 6 * s ^ 6 + s ^ 12))

noncomputable def remarkC2WeierstrassPolyCurve : WeierstrassCurve (Polynomial ℂ) where
  a₁ := 1; a₂ := 0; a₃ := 0; a₄ := -Polynomial.X
  a₆ := 2 * Polynomial.X - 6 * Polynomial.X ^ 6 + Polynomial.X ^ 12

def remarkC2AffineEquation (s u v : ℂ) : ℂ :=
  v ^ 2 + u * v - (u ^ 3 - s * u + (2 * s - 6 * s ^ 6 + s ^ 12))

def infinityFiberCurve : WeierstrassCurve ℂ where
  a₁ := 0; a₂ := 0; a₃ := 0; a₄ := 0; a₆ := 1

def appCSection1 (s : ℂ) : ℂ × ℂ := (2, -4 + s ^ 6)

def blowupStrictU (s₂ u v₂ : ℂ) : ℂ :=
  v₂ * (v₂ + 1) - 2 * s₂ ^ 2 - u + u * s₂ ^ 2 + 6 * u ^ 4 * s₂ ^ 6 - u ^ 10 * s₂ ^ 12

def blowupStrictV (s₃ u₃ v : ℂ) : ℂ :=
  1 + u₃ - 2 * s₃ ^ 2 - v * u₃ ^ 3 + v * s₃ ^ 2 * u₃ + 6 * v ^ 4 * s₃ ^ 6 - v ^ 10 * s₃ ^ 12

/-- Appendix C Proof Step (a): Weierstrass K3 invariants, infinity chart, & singular locus. -/
def AppCWeierstrassK3StepProp : Prop :=
  (appCWeierstrassPolyCurve.a₁.natDegree ≤ 2 ∧ appCWeierstrassPolyCurve.a₂.natDegree ≤ 4 ∧
    appCWeierstrassPolyCurve.a₃.natDegree ≤ 6 ∧ appCWeierstrassPolyCurve.a₄.natDegree ≤ 8 ∧
    appCWeierstrassPolyCurve.a₆.natDegree ≤ 12) ∧
  (appCWeierstrassPolyCurve.c₄ = 1 + 48 * Polynomial.X ^ 2 ∧
    appCWeierstrassPolyCurve.c₄.Separable) ∧
  ((∀ s u v : ℂ, s ≠ 0 →
      let w : ℂ := s⁻¹; let uTilde : ℂ := w ^ 4 * u; let vTilde : ℂ := w ^ 6 * v
      w ^ 12 * appCAffineEquation s u v =
        vTilde ^ 2 + w ^ 2 * uTilde * vTilde -
          (uTilde ^ 3 - w ^ 6 * uTilde + (2 * w ^ 10 - 6 * w ^ 6 + 1))) ∧
    infinityFiberCurve.Δ ≠ 0) ∧
  (appCWeierstrassPolyCurve.Δ.natDegree = 24 ∧
    (∃ Δ₀ : Polynomial ℂ,
      appCWeierstrassPolyCurve.Δ = Polynomial.X ^ 2 * Δ₀ ∧ Δ₀.eval 0 = -2 ∧ Δ₀.Separable) ∧
    (∃ s₁ s₂ : ℂ, (appCWeierstrassCurve s₁).Δ ≠ 0 ∧ (appCWeierstrassCurve s₂).Δ ≠ 0 ∧
      (appCWeierstrassCurve s₁).c₄ ^ 3 / (appCWeierstrassCurve s₁).Δ ≠
        (appCWeierstrassCurve s₂).c₄ ^ 3 / (appCWeierstrassCurve s₂).Δ)) ∧
  (∀ s u v : ℂ,
    (appCAffineEquation s u v = 0 ∧ deriv (fun t => appCAffineEquation t u v) s = 0 ∧
      deriv (fun t => appCAffineEquation s t v) u = 0 ∧
      deriv (fun t => appCAffineEquation s u t) v = 0) ↔ (s = 0 ∧ u = 0 ∧ v = 0))

/-- Appendix C Proof Step (c): section `σ₁`, `w₀ : C_0^∘ ≃ ℂ*`, multiplier `μ(0) = 2^{±1}`. -/
def AppCSectionAndMultiplierStepProp : Prop :=
  (∀ s : ℂ, appCAffineEquation s (appCSection1 s).1 (appCSection1 s).2 = 0) ∧
  (appCSection1 0 = (2, -4) ∧ (2 : ℂ) ≠ 0 ∧ (-4 : ℂ) / ((2 : ℂ) + (-4 : ℂ)) = 2) ∧
  (let C0Affine : Set (ℂ × ℂ) := { p | p.2 ^ 2 + p.1 * p.2 = p.1 ^ 3 ∧ p ≠ (0, 0) }
   let w0Map : ℂ × ℂ → ℂ := fun p => p.2 / (p.1 + p.2)
   let w0Inv : ℂ → ℂ × ℂ := fun w => (w / (1 - w) ^ 2, w ^ 2 / (1 - w) ^ 3)
   Set.BijOn w0Map C0Affine (cStar \ {(1 : ℂ)}) ∧
   (∀ p ∈ C0Affine, p.1 + p.2 ≠ 0 ∧ w0Inv (w0Map p) = p) ∧
   (∀ w ∈ cStar \ {(1 : ℂ)}, w0Inv w ∈ C0Affine ∧ w0Map (w0Inv w) = w) ∧
   w0Map (2, -4) = 2 ∧ Tendsto (fun U : ℂ => (1 : ℂ) / (U + 1)) (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ))) ∧
  (∀ (ε : ℝ) (μ ψ : ℂ → ℂ),
    0 < ε → IsHolomorphicUnitOn (openDisk ε) μ → IsHolomorphicUnitOn (openDisk ε) ψ →
    (μ 0 = 2 ∨ μ 0 = (2 : ℂ)⁻¹) →
    (∀ s ∈ puncturedDisk ε, 0 < ‖s ^ 2 * ψ s‖ ∧ ‖s ^ 2 * ψ s‖ < 1) →
      (∀ k : ℕ, 1 ≤ k → ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
        ∀ s ∈ puncturedDisk δ, ∀ ℓ : ℤ, (μ s) ^ k ≠ (s ^ 2 * ψ s) ^ ℓ) ∧
      (∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ r : ℝ, 0 < r → r < δ →
        ∃ s ∈ puncturedDisk r, ∀ k : ℕ, 1 ≤ k → ∀ ℓ : ℤ, (μ s) ^ k ≠ (s ^ 2 * ψ s) ^ ℓ))

/-- Remark C.2 (`rmk:dynamical_irreducible_fiber`): smooth total space with 24 `I_1` fibers. -/
def RemarkC2IrreducibleI1Prop : Prop :=
  (∀ s : ℂ, remarkC2AffineEquation s (appCSection1 s).1 (appCSection1 s).2 = 0) ∧
  (remarkC2WeierstrassPolyCurve.c₄ = 1 + 48 * Polynomial.X ∧
    remarkC2WeierstrassPolyCurve.c₄.Separable) ∧
  (deriv (fun t : ℂ => remarkC2AffineEquation t 0 0) 0 = -2) ∧
  (∀ s u v : ℂ,
    ¬ (remarkC2AffineEquation s u v = 0 ∧ deriv (fun t => remarkC2AffineEquation t u v) s = 0 ∧
      deriv (fun t => remarkC2AffineEquation s t v) u = 0 ∧
      deriv (fun t => remarkC2AffineEquation s u t) v = 0)) ∧
  (remarkC2WeierstrassPolyCurve.Δ.natDegree = 24 ∧ remarkC2WeierstrassPolyCurve.Δ.Separable) ∧
  (∀ (ε : ℝ) (μ ψ : ℂ → ℂ),
    0 < ε → IsHolomorphicUnitOn (openDisk ε) μ → IsHolomorphicUnitOn (openDisk ε) ψ →
    (μ 0 = 2 ∨ μ 0 = (2 : ℂ)⁻¹) →
    (∀ s ∈ puncturedDisk ε, 0 < ‖s * ψ s‖ ∧ ‖s * ψ s‖ < 1) →
      ∀ k : ℕ, 1 ≤ k → ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
        ∀ s ∈ puncturedDisk δ, ∀ ℓ : ℤ, (μ s) ^ k ≠ (s * ψ s) ^ ℓ)

/-! ## 4. Appendix C: Parabolic Dynamics, Semi-Flat Currents, & Non-Hölder Potential -/

structure CoreForm11 where
  ss : ℂ × ℂ → ℂ
  sz : ℂ × ℂ → ℂ
  zs : ℂ × ℂ → ℂ
  zz : ℂ × ℂ → ℂ

noncomputable def wirtingerLevi2D (F : ℂ × ℂ → ℝ) (p u v : ℂ × ℂ) : ℂ :=
  let H := fderiv ℝ (fderiv ℝ F) p
  (1 / (4 * (Real.pi : ℂ))) *
    (((H u v + H (Complex.I • u) (Complex.I • v) : ℝ) : ℂ) +
      Complex.I * ((H u (Complex.I • v) - H (Complex.I • u) v : ℝ) : ℂ))

noncomputable def ddcForm11 (F : ℂ × ℂ → ℝ) : CoreForm11 where
  ss := fun p => wirtingerLevi2D F p (1, 0) (1, 0)
  sz := fun p => wirtingerLevi2D F p (1, 0) (0, 1)
  zs := fun p => wirtingerLevi2D F p (0, 1) (1, 0)
  zz := fun p => wirtingerLevi2D F p (0, 1) (0, 1)

noncomputable def pullbackShear11 (g : ℂ → ℂ) (Θ : CoreForm11) : CoreForm11 where
  ss := fun p =>
    let q := (p.1, p.2 + g p.1); let lam := deriv g p.1
    Θ.ss q + lam * Θ.zs q + starRingEnd ℂ lam * Θ.sz q + (‖lam‖ ^ 2 : ℂ) * Θ.zz q
  sz := fun p => let q := (p.1, p.2 + g p.1); Θ.sz q + deriv g p.1 * Θ.zz q
  zs := fun p => let q := (p.1, p.2 + g p.1); Θ.zs q + starRingEnd ℂ (deriv g p.1) * Θ.zz q
  zz := fun p => Θ.zz (p.1, p.2 + g p.1)

def wedgeDensity22 (γ Θ : CoreForm11) (p : ℂ × ℂ) : ℂ :=
  γ.ss p * Θ.zz p + γ.zz p * Θ.ss p - γ.sz p * Θ.zs p - γ.zs p * Θ.sz p

noncomputable def semiFlatPotential (τ : ℂ → ℂ) (p : ℂ × ℂ) : ℝ :=
  2 * Real.pi * p.2.im ^ 2 / (τ p.1).im

noncomputable def dynamicalPotentialV (m : ℕ) (μ q : ℂ → ℂ) (s : ℂ) : ℝ :=
  if s = 0 then 0 else ((m : ℝ) ^ 2 * (Real.log ‖μ s‖) ^ 2) / Real.log (‖q s‖⁻¹)

/-- Proposition C.1 Proof Step (a): semi-flat potential descent & `(1,1)`-current convergence. -/
def SemiFlatCurrentConvergenceStepProp : Prop :=
  ∀ (U : Set ℂ) (m : ℕ) (τ t μ q : ℂ → ℂ),
    IsOpen U → DifferentiableOn ℂ τ U → DifferentiableOn ℂ t U →
    (∀ s ∈ U, s ≠ 0 ∧ 0 < (τ s).im ∧
      q s = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ s) ∧
      μ s = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t s)) →
      (∀ s ∈ U, ∀ z : ℂ, (ddcForm11 (semiFlatPotential τ)).zz (s, z) = ((1 / (τ s).im : ℝ) : ℂ)) ∧
      (∀ k₁ k₂ : ℤ, ∀ s ∈ U, ∀ z : ℂ,
        semiFlatPotential τ (s, z + (k₁ : ℂ) + (k₂ : ℂ) * τ s) - semiFlatPotential τ (s, z) =
          4 * Real.pi * (k₂ : ℝ) * z.im + 2 * Real.pi * (k₂ : ℝ) ^ 2 * (τ s).im) ∧
      (∀ k₁ k₂ : ℤ, ∀ s ∈ U, ∀ z : ℂ,
        let diffFn : ℂ × ℂ → ℝ := fun p =>
          semiFlatPotential τ (p.1, p.2 + (k₁ : ℂ) + (k₂ : ℂ) * τ p.1) - semiFlatPotential τ p
        (ddcForm11 diffFn).ss (s, z) = 0 ∧ (ddcForm11 diffFn).sz (s, z) = 0 ∧
        (ddcForm11 diffFn).zs (s, z) = 0 ∧ (ddcForm11 diffFn).zz (s, z) = 0) ∧
      (∀ s ∈ U,
        2 * Real.pi * (m : ℝ) ^ 2 * (t s).im ^ 2 / (τ s).im = dynamicalPotentialV m μ q s) ∧
      (∀ K : Set (ℂ × ℂ), IsCompact K → K ⊆ U ×ˢ Set.univ →
        TendstoUniformlyOn
          (fun (n : ℕ) (p : ℂ × ℂ) =>
            (1 / ((n + 1 : ℝ) ^ 2)) *
              semiFlatPotential τ (p.1, p.2 - ((n + 1 : ℕ) : ℂ) * (m : ℂ) * t p.1))
          (fun p : ℂ × ℂ => dynamicalPotentialV m μ q p.1) atTop K) ∧
      (∀ (η Θ : CoreForm11) (K : Set ℂ) (D : Set ℂ) (k₁ k₂ : ℕ → ℤ) (C_lat : ℝ),
        IsCompact K → K ⊆ U → IsCompact D → 0 ≤ C_lat →
        (∀ p ∈ K ×ˢ Set.univ, η.zz p = 0) →
        ContinuousOn η.ss (U ×ˢ Set.univ) → ContinuousOn η.sz (U ×ˢ Set.univ) →
        ContinuousOn η.zs (U ×ˢ Set.univ) →
        Continuous Θ.ss → Continuous Θ.sz → Continuous Θ.zs → Continuous Θ.zz →
        (∃ R : ℝ, ∀ p : ℂ × ℂ, ‖p.2‖ > R →
          Θ.ss p = 0 ∧ Θ.sz p = 0 ∧ Θ.zs p = 0 ∧ Θ.zz p = 0) →
        (∀ n : ℕ, (|(k₁ n : ℝ)| ≤ C_lat * (n + 1 : ℝ)) ∧ (|(k₂ n : ℝ)| ≤ C_lat * (n + 1 : ℝ))) →
          (∀ p ∈ K ×ˢ Set.univ,
            wedgeDensity22 η { ss := fun _ => 1, sz := fun _ => 0, zs := fun _ => 0, zz := fun _ => 0 } p = 0) ∧
          Tendsto (fun n : ℕ =>
            let g_n : ℂ → ℂ := fun s =>
              ((n + 1 : ℕ) : ℂ) * (m : ℂ) * t s - (k₁ n : ℂ) - (k₂ n : ℂ) * τ s
            ((1 / ((n + 1 : ℝ) ^ 2) : ℝ) : ℂ) *
              ∫ p in K ×ˢ D, wedgeDensity22 η (pullbackShear11 g_n Θ) p) atTop (𝓝 (0 : ℂ)))

noncomputable def sncNodalFiberIntegral (η : CoreForm11) (s : ℂ) : ℝ :=
  if s = 0 then
    (∫ z₁ in openDisk 1, (η.ss (z₁, 0)).re) + (∫ z₂ in openDisk 1, (η.zz (0, z₂)).re)
  else
    ∫ z₁ in annulus ‖s‖ 1,
      (η.ss (z₁, s / z₁) - η.sz (z₁, s / z₁) * (starRingEnd ℂ s / (starRingEnd ℂ z₁) ^ 2) -
        η.zs (z₁, s / z₁) * (s / z₁ ^ 2) +
        η.zz (z₁, s / z₁) * ((‖s‖ ^ 2 / ‖z₁‖ ^ 4 : ℝ) : ℂ)).re

/-- Proposition C.1 Proof Step (c): SNC nodal & submersion fiber-integral Hölder continuity. -/
def SNCFiberIntegralHolderStepProp : Prop :=
  (∀ χ : ℂ × ℂ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    IsHolderNearZero (fun s : ℂ => ∫ z : ℂ, χ (s, z))) ∧
  (∀ (r_supp : ℝ) (η : CoreForm11),
    0 < r_supp → r_supp < 1 →
    ContDiff ℝ ∞ η.ss → ContDiff ℝ ∞ η.sz → ContDiff ℝ ∞ η.zs → ContDiff ℝ ∞ η.zz →
    (∀ p : ℂ × ℂ, p ∉ openDisk r_supp ×ˢ openDisk r_supp →
      η.ss p = 0 ∧ η.sz p = 0 ∧ η.zs p = 0 ∧ η.zz p = 0) →
      (∀ γ : ℝ, 0 < γ → γ < 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ s₁ ∈ openDisk δ, ∀ s₂ ∈ openDisk δ,
          |sncNodalFiberIntegral η s₁ - sncNodalFiberIntegral η s₂| ≤ C * ‖s₁ - s₂‖ ^ γ) ∧
      IsHolderNearZero (sncNodalFiberIntegral η))

/-- Proposition C.1 (`prop:non_holder_dynamical`): dynamical limit potential & height pairing. -/
def PropNonHolderDynamicalProp : Prop :=
  (∀ (ε₀ : ℝ) (m : ℕ) (μ ψ : ℂ → ℂ) (b u I_f : ℂ → ℝ) (M_u : ℝ),
    0 < ε₀ → 2 ≤ m → Even m →
    IsHolomorphicUnitOn (openDisk ε₀) μ → IsHolomorphicUnitOn (openDisk ε₀) ψ →
    (μ 0 = 2 ∨ μ 0 = (2 : ℂ)⁻¹) →
    (∀ s ∈ puncturedDisk ε₀, 0 < ‖s ^ 2 * ψ s‖ ∧ ‖s ^ 2 * ψ s‖ < 1) →
    ContDiffOn ℝ ∞ b (openDisk ε₀) → (∀ s ∈ puncturedDisk ε₀, |u s| ≤ M_u) →
    HarmonicOnNhd
      (fun s : ℂ => (1 / 2 : ℝ) * (b s + u s) - dynamicalPotentialV m μ (fun z => z ^ 2 * ψ z) s)
      (puncturedDisk ε₀) →
    IsHolderNearZero I_f →
      let q : ℂ → ℂ := fun z => z ^ 2 * ψ z; let v : ℂ → ℝ := dynamicalPotentialV m μ q
      ∃ (ε₁ : ℝ) (h₀ : ℂ → ℝ),
        0 < ε₁ ∧ ε₁ ≤ ε₀ ∧ HarmonicOnNhd h₀ (openDisk ε₁) ∧ ContDiffOn ℝ ∞ h₀ (openDisk ε₁) ∧
        (∀ s ∈ puncturedDisk ε₁, (1 / 2 : ℝ) * (b s + u s) = h₀ s + v s) ∧
        (∀ s ∈ puncturedDisk ε₁, u s = (2 * h₀ s - b s) + 2 * v s) ∧
        IsLogHolderNearZero (fun s => h₀ s + v s) ∧ ¬ IsHolderAtZero (fun s => h₀ s + v s) ∧
        ¬ IsHolderNearZero (fun s => h₀ s + v s) ∧
        (let uExt : ℂ → ℝ := fun s => (2 * h₀ s - b s) + 2 * v s
         ContinuousOn uExt (openDisk ε₁) ∧ (∀ s ∈ puncturedDisk ε₁, uExt s = u s) ∧
         IsLogHolderNearZero uExt ∧ ¬ IsHolderAtZero uExt ∧ ¬ IsHolderNearZero uExt) ∧
        (let pairingExt : ℂ → ℝ := fun s => ((2 * h₀ s - b s) + 2 * v s) - I_f s
         IsLogHolderNearZero pairingExt ∧ ¬ IsHolderAtZero pairingExt ∧
         ¬ IsHolderNearZero pairingExt)) ∧
  (∀ (int_C : Fin 2 → ℝ), (∀ i : Fin 2, int_C i - int_C i = 0)) ∧
  (∃ (ε₀ : ℝ) (m : ℕ) (μ ψ : ℂ → ℂ) (b u I_f : ℂ → ℝ) (M_u : ℝ),
    0 < ε₀ ∧ 2 ≤ m ∧ Even m ∧
    IsHolomorphicUnitOn (openDisk ε₀) μ ∧ IsHolomorphicUnitOn (openDisk ε₀) ψ ∧
    (μ 0 = 2 ∨ μ 0 = (2 : ℂ)⁻¹) ∧
    (∀ s ∈ puncturedDisk ε₀, 0 < ‖s ^ 2 * ψ s‖ ∧ ‖s ^ 2 * ψ s‖ < 1) ∧
    ContDiffOn ℝ ∞ b (openDisk ε₀) ∧ (∀ s ∈ puncturedDisk ε₀, |u s| ≤ M_u) ∧
    HarmonicOnNhd
      (fun s : ℂ => (1 / 2 : ℝ) * (b s + u s) - dynamicalPotentialV m μ (fun z => z ^ 2 * ψ z) s)
      (puncturedDisk ε₀) ∧
    IsHolderNearZero I_f)

@[simp] lemma mem_openDisk {r : ℝ} {s : ℂ} : s ∈ openDisk r ↔ ‖s‖ < r := by
  simp [openDisk, Metric.mem_ball, dist_zero_right]
@[simp] lemma mem_puncturedDisk {r : ℝ} {s : ℂ} : s ∈ puncturedDisk r ↔ ‖s‖ < r ∧ s ≠ 0 := by
  simp [puncturedDisk, Metric.mem_ball, dist_zero_right]
@[simp] lemma mem_cStar {ζ : ℂ} : ζ ∈ cStar ↔ ζ ≠ 0 := Iff.rfl
@[simp] lemma mem_annulus {r₁ r₂ : ℝ} {ζ : ℂ} : ζ ∈ annulus r₁ r₂ ↔ r₁ < ‖ζ‖ ∧ ‖ζ‖ < r₂ := Iff.rfl
@[simp] lemma mem_closedAnnulus {r₁ r₂ : ℝ} {ζ : ℂ} :
    ζ ∈ closedAnnulus r₁ r₂ ↔ r₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r₂ := Iff.rfl
@[simp] lemma mem_upperHalfPlaneAbove {c : ℝ} {w : ℂ} :
    w ∈ upperHalfPlaneAbove c ↔ c < w.im := Iff.rfl
lemma puncturedDisk_subset_openDisk (r : ℝ) : puncturedDisk r ⊆ openDisk r := Set.sdiff_subset
lemma puncturedDisk_subset_cStar (r : ℝ) : puncturedDisk r ⊆ cStar := fun _ hs => hs.2
lemma openDisk_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : openDisk r₁ ⊆ openDisk r₂ :=
  Metric.ball_subset_ball h
lemma puncturedDisk_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : puncturedDisk r₁ ⊆ puncturedDisk r₂ :=
  Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball h)
lemma zero_mem_openDisk {r : ℝ} (hr : 0 < r) : (0 : ℂ) ∈ openDisk r := Metric.mem_ball_self hr
lemma logHolderModulus_zero : logHolderModulus 0 = 0 := by simp [logHolderModulus]
lemma logHolderModulus_of_mem {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    logHolderModulus r = 1 / Real.log (r⁻¹) := by simp [logHolderModulus, h0, h1]
lemma isHolderAtZero_of_isHolderNearZero {f : ℂ → ℝ} (hf : IsHolderNearZero f) :
    IsHolderAtZero f := by
  rcases hf with ⟨δ, hδ, C, γ, hC, hγ, hbound⟩
  exact ⟨δ, hδ, C, γ, hC, hγ, fun s hs => by simpa using hbound s 0 hs (zero_mem_openDisk hδ)⟩
@[simp] lemma dynamicalPotentialV_zero (m : ℕ) (μ q : ℂ → ℂ) :
    dynamicalPotentialV m μ q 0 = 0 := by simp [dynamicalPotentialV]
lemma dynamicalPotentialV_ne_zero (m : ℕ) (μ q : ℂ → ℂ) {s : ℂ} (hs : s ≠ 0) :
    dynamicalPotentialV m μ q s =
      ((m : ℝ) ^ 2 * (Real.log ‖μ s‖) ^ 2) / Real.log (‖q s‖⁻¹) := by
  simp [dynamicalPotentialV, hs]
lemma wedgeDensity22_ss_basis (η : CoreForm11) (p : ℂ × ℂ) :
    wedgeDensity22 η
      { ss := fun _ => 1, sz := fun _ => 0, zs := fun _ => 0, zz := fun _ => 0 } p = η.zz p := by
  simp [wedgeDensity22]

end ArchimedeanHeightPairing.NonHolder.Core
