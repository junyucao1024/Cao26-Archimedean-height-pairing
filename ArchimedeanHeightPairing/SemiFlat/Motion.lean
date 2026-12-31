module

public import ArchimedeanHeightPairing.SemiFlat.Laplacian
public import ArchimedeanHeightPairing.NonHolder.AppendixC.PropDynamical
public import ArchimedeanHeightPairing.NonHolder.AppendixC.SemiFlatCurrent
import Mathlib.Tactic

/-!
# Local Tate multipliers and the harmonic difference
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.SemiFlat

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open Elliptic Elliptic.Components ArchimedeanHeightPairing.LocalGeometry.Reduction

variable {F : Surface E X} {P : Over E F.π} {Ω α β : Form E X} {b : Base} {c : F.Chart b}
    {s z : ℂ} {C : Patch F} {t : ℂ → ℂ} {f : X → ℝ}

open Two Elliptic.Curvature Lelong Betti

open ArchimedeanHeightPairing.NonHolder.Core ArchimedeanHeightPairing.NonHolder.Modulus ArchimedeanHeightPairing.NonHolder.AppendixC InnerProductSpace

variable {n m : ℕ} {ε δ : ℝ} {μ ψ : ℂ → ℂ}
    {γ : Form ℂ Base} {k g : Base → ℝ} {hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f}
    {d : F.Chart (↑(0 : ℂ))}


/-- Translations in local logarithms of a Tate uniformization. The integer
multiplying the section and the order of the cusp can be chosen independently. -/
structure Motion (P : Over E F.π) (n m : ℕ) (ε : ℝ) (μ ψ : ℂ → ℂ) : Prop where
  order : 1 ≤ n
  power : 1 ≤ m
  pos : 0 < ε
  multiplier : IsHolomorphicUnitOn (openDisk ε) μ
  unit : IsHolomorphicUnitOn (openDisk ε) ψ
  origin : μ 0 = 2 ∨ μ 0 = (2 : ℂ)⁻¹
  small : ∀ s ∈ puncturedDisk ε, 0 < ‖s ^ n * ψ s‖ ∧ ‖s ^ n * ψ s‖ < 1
  localModel : ∀ s ∈ puncturedDisk ε, ∃ (C : Patch F) (t : ℂ → ℂ), s ∈ C.U ∧
    C.Translation P (fun z => (m : ℂ) * t z) ∧
    ∀ᶠ w in 𝓝 s, w ^ n * ψ w = Complex.exp (2 * Real.pi * Complex.I * C.τ w) ∧
      μ w = Complex.exp (2 * Real.pi * Complex.I * t w)

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem Motion.shrink (M : Motion P n m ε μ ψ) (hδ : 0 < δ) (hle : δ ≤ ε) :
    Motion P n m δ μ ψ :=
  ⟨M.order,M.power,hδ,⟨M.multiplier.1.mono (openDisk_mono hle),
    fun z hz => M.multiplier.2 z (openDisk_mono hle hz)⟩,
    ⟨M.unit.1.mono (openDisk_mono hle),fun z hz => M.unit.2 z (openDisk_mono hle hz)⟩,
    M.origin,fun z hz => M.small z (puncturedDisk_mono hle hz),
    fun z hz => M.localModel z (puncturedDisk_mono hle hz)⟩

@[expose] def profile (n m : ℕ) (μ ψ : ℂ → ℂ) :=
  dynamicalPotentialV m μ (fun z => z ^ n * ψ z)

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem Motion.energy (M : Motion P n m ε μ ψ) (hs : s ∈ puncturedDisk ε) :
    ∃ (C : Patch F) (t : ℂ → ℂ), s ∈ C.U ∧ C.Translation P t ∧
      profile n m μ ψ =ᶠ[𝓝 s] SemiFlat.energy C.τ t := by
  obtain ⟨C,t,hsC,ht,he⟩ := M.localModel s hs
  refine ⟨C,_,hsC,ht,?_⟩
  filter_upwards [C.isOpen.eventually_mem hsC,he,
    eventually_ne_nhds (show s ≠ 0 from hs.2)] with w hw hew hn
  rw [profile,← semiFlat_limit_eq_dynamicalPotentialV (τ := C.τ) (t := t)
    hn (C.upper w hw) hew.1 hew.2,SemiFlat.energy]
  simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,add_zero]
  ring

/-- The sign accounts for the use of minus-ddc in the underlying form API. -/
@[expose] def localPotential (g : Base → ℝ) (z : ℂ) := (-1 : ℝ) * g z

structure Primitive (γ : Form ℂ Base) (g : Base → ℝ) (ε : ℝ) : Prop where
  smooth : ∀ z ∈ openDisk ε, ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ g (z : Base)
  exact' : ∀ z ∈ openDisk ε, ∀ (p : ℂ → Base) w, p w = (z : Base) →
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω p w → γ.pull p w 1 = minusDDC (g ∘ p) w 1

theorem Primitive.value (h : Primitive γ g ε) (hs : s ∈ openDisk ε) :
    ContDiffAt ℝ ∞ (localPotential g) s ∧ dd (localPotential g) s = -baseValue γ s := by
  have hp := Sphere.contMDiff_coe (𝕜 := ℂ) s
  have ha : ContDiffAt ℝ ∞ (fun z : ℂ => g z) s :=
    ((h.smooth s hs).comp s (hol_smooth hp)).contDiffAt
  refine ⟨contDiffAt_const.mul ha,?_⟩
  unfold dd localPotential
  rw [minusDDC_mul ha,baseValue,h.exact' s hs _ s rfl hp,neg_one_mul]
  rfl

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ,E) ω X] in
theorem choose_disc (d : F.Chart (↑(0 : ℂ))) (hγ : γ.Closed) (hε : 0 < ε) :
    ∃ (δ : ℝ) (g : Base → ℝ), 0 < δ ∧ δ ≤ ε ∧
      (∀ z ∈ openDisk δ, (z : Base) ∈ d.U) ∧ Primitive γ g δ := by
  obtain ⟨g,hg⟩ := hγ (↑(0:ℂ))
  have hm := OnePoint.continuous_coe.continuousAt (x := (0:ℂ))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hm.tendsto.eventually
    ((d.U.isOpen.eventually_mem d.here).and hg))
  refine ⟨min δ ε,g,lt_min hδ hε,min_le_right _ _,fun z hz =>
    (hd (openDisk_mono (min_le_left _ _) hz)).1,?_,?_⟩
  · exact fun z hz => (hd (openDisk_mono (min_le_left _ _) hz)).2.1
  · exact fun z hz => (hd (openDisk_mono (min_le_left _ _) hz)).2.2

theorem Motion.harmonic (M : Motion P n m ε μ ψ)
    (hd : ∀ z ∈ openDisk ε, (z : Base) ∈ d.U) (hg : Primitive γ g ε)
    (hΩ : UnitMass d.family (d.restrict Ω))
    (he : F.Split P (P.push Ω - Ω) γ hf) (hk : F.BasePotential P f k) :
    HarmonicOnNhd (fun s : ℂ => (1/2 : ℝ) * (localPotential g s + k s) -
      profile n m μ ψ s) (puncturedDisk ε) := by
  refine SemiFlat.harmonic (isOpen_ball.sdiff isClosed_singleton) ?_
  intro s hs
  obtain ⟨C,t,hsC,ht,hv⟩ := M.energy hs
  have hu := hd s hs.1
  have h : Match C d s (d.z s) := ⟨hsC,fun hz => hs.2
    (OnePoint.coe_injective ((d.eq_zero hu).mp hz)),d.bound _ hu,d.left _ hu⟩
  obtain ⟨hs₁,ha⟩ := hg.value hs.1
  obtain ⟨hs₂,hb⟩ := h.current ht hΩ he hk
  have hs₃ := (smooth_energy (C.analytic s hsC) (ht.1 s hsC)
    (C.upper _ hsC)).congr_of_eventuallyEq hv
  have hs₄ := (contDiffAt_const (c := (1/2:ℝ))).mul (hs₁.add hs₂)
  refine ⟨hs₄.sub hs₃,?_⟩
  have hc := energy_dd (C.analytic s hsC) (ht.1 s hsC) (C.upper _ hsC)
  change dd ((fun z : ℂ => (1/2 : ℝ) * (localPotential g z + k z)) -
    profile n m μ ψ) s = 0
  rw [dd,Branches.dd_sub hs₄ hs₃,minusDDC_mul (hs₁.add hs₂),minusDDC_add hs₁ hs₂,
    minusDDC_congr hv]
  unfold dd at ha hb hc
  linarith

end ArchimedeanHeightPairing.SemiFlat
