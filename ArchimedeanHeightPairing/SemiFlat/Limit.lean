module

public import ArchimedeanHeightPairing.SemiFlat.Weak
public import ArchimedeanHeightPairing.Statements.Cohomology
import Mathlib.Tactic

/-!
# The local current and the dynamical height on the same disc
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


/-- Removal of a bounded harmonic singularity identifies the value of the
continuous base potential at the singular fibre as well. -/
theorem extend_identity {u v : ℂ → ℝ} (hδ : 0 < δ)
    (hu : ContinuousOn u (openDisk δ)) (hv : ContinuousOn v (openDisk δ))
    (he : ∀ z ∈ puncturedDisk δ, u z = v z) : ∀ z ∈ openDisk δ, u z = v z := by
  intro z hz
  by_cases hn : z = 0
  · subst z
    have h : u =ᶠ[𝓝[≠] (0:ℂ)] v := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)]
        with s hs ht
      exact he s ⟨ht,hs⟩
    have h₁ := (hu.continuousAt (ball_mem_nhds 0 hδ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    have h₂ := (hv.continuousAt (ball_mem_nhds 0 hδ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    exact tendsto_nhds_unique (h₁.congr' h) h₂
  exact he z ⟨hz,hn⟩

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Both assertions use the same harmonic function and the same Tate term.
The height itself is stated in the native coordinate of the degeneration. -/
@[expose] def Conclusion (P : Over E F.π) (Ω : Form E X)
    (d : F.Chart (↑(0 : ℂ))) (n m : ℕ) (ε : ℝ) (μ ψ : ℂ → ℂ) : Prop :=
  (P.push Ω - Ω).Closed ∧ (P.flip.push Ω - Ω).Closed ∧
  F.Trivial (P.push Ω - Ω) ∧ F.Trivial (P.flip.push Ω - Ω) ∧
  (∀ Z : Irreducible d.family, IsDegree d.family (d.restrict (P.push Ω - Ω)) Z 0 ∧
    IsDegree d.family (d.restrict (P.flip.push Ω - Ω)) Z 0) ∧
  ∃ (δ : ℝ) (h₀ h : ℂ → ℝ), 0 < δ ∧ δ ≤ ε ∧ HarmonicOnNhd h₀ (openDisk δ) ∧
    (let v := fun s => h₀ s + profile n m μ ψ s
     LocalLimit P Ω δ v ∧ ContinuousOn v (openDisk δ) ∧
     IsLogHolderNearZero v ∧ ¬ IsHolderAtZero v) ∧
    Height d.family (d.restrict (P.push Ω - Ω)) (d.restrict (P.flip.push Ω - Ω)) h ∧
    ContinuousOn h (openDisk 1) ∧ IsLogHolderNearZero h ∧ ¬ IsHolderAtZero h

variable [SecondCountableTopology X]

theorem Motion.of_split (M : Motion P n m ε μ ψ) (hp : action d P = 1)
    (hΩ : Ω.Kahler) (hm : UnitMass d.family (d.restrict Ω)) (hγ : γ.Closed)
    (he : F.Split P (P.push Ω - Ω) γ hf) :
    Conclusion P Ω d n m ε μ ψ := by
  obtain ⟨ha,hb,ht,hu,hdeg⟩ := differences hp hΩ
  obtain ⟨k,hk,_⟩ := Fibration.pairing he ht
  obtain ⟨i,hi,_,hh,hc⟩ := pair hm he hk
  obtain ⟨r,g,hr,hle,hd,hg⟩ := choose_disc d hγ M.pos
  obtain ⟨hz,hz'⟩ := parameter hd
  have hIf := (isHolderNearZero_comp_holo hr hz d.center hz').mp (holder hi)
  have hM := M.shrink hr hle
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn hk.1.continuousOn
  have hbd (s : ℂ) (_ : s ∈ puncturedDisk r) : |k s| ≤ A :=
    (Real.norm_eq_abs _).symm.trans_le (hA s (mem_univ _))
  have hreg : ContDiffOn ℝ ∞ (localPotential g) (openDisk r) :=
    fun s hs => (hg.value hs).1.contDiffWithinAt
  obtain ⟨δ,h₀,hδ,hle',hh₀,_,_,_,hl,hn,_,⟨hc',he',_⟩,hl',hn',_⟩ :=
    dynamical_nonHolder_general M.order M.power hr hM.multiplier hM.unit M.origin
      hM.small hreg hbd (hM.harmonic hd hg hm he hk) hIf
  let v := fun s => h₀ s + profile n m μ ψ s
  let u := fun s => 2 * h₀ s - localPotential g s + 2 * profile n m μ ψ s
  have hkc : Continuous (fun s : ℂ => k s) := hk.1.comp OnePoint.continuous_coe
  have hu' : ∀ s ∈ openDisk δ, u s = k s :=
    extend_identity hδ hc' hkc.continuousOn he'
  have hv (s : ℂ) (hs : s ∈ openDisk δ) :
      (1/2:ℝ) * (localPotential g s + k s) = v s := by
    rw [← hu' _ hs]
    unfold v u
    ring
  have hvc : ContinuousOn v (openDisk δ) :=
    (continuousOn_const.mul ((hreg.continuousOn.mono
      (openDisk_mono hle')).add hkc.continuousOn)).congr fun s hs => (hv s hs).symm
  let h := fun z => k (d.x z) - i z
  have heq (s : ℂ) (hs : s ∈ openDisk δ) :
      u s - i (d.z s) = (h ∘ (fun z : ℂ => d.z z)) s := by
    simp only [Function.comp_apply,h,d.left _ (hd s (openDisk_mono hle' hs)),hu' s hs]
  exact ⟨ha,hb,ht,hu,hdeg,δ,h₀,h,hδ,hle'.trans hle,hh₀,
    ⟨hg.limit he hk hle' hv,hvc,hl,hn⟩,hh,hc,
    (isLogHolderNearZero_comp_holo hr hz d.center hz').mpr
      (isLogHolderNearZero_congr_on hδ heq hl'),
    fun bad => hn' (isHolderAtZero_congr_on hδ (fun z hz => (heq z hz).symm)
      ((isHolderAtZero_comp_holo hr hz d.center hz').mp bad))⟩

/-- The cohomological version uses the same marking as the global limit theorem. -/
theorem Motion.of_coordinates (M : Motion P n m ε μ ψ) (hp : action d P = 1)
    (hΩ : Ω.Kahler) (hm : UnitMass d.family (d.restrict Ω))
    (H : Hodge.Coordinates F) (hP : P ∈ H.action.subgroup) :
    Conclusion P Ω d n m ε μ ψ := by
  obtain ⟨f,hf,he,_⟩ := H.marking.dynamics hP hΩ.1
  exact M.of_split hp hΩ hm (H.positive.1.scale _) he

end ArchimedeanHeightPairing.SemiFlat
