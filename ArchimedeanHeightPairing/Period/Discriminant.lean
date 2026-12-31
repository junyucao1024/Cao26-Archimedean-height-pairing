module

public import ArchimedeanHeightPairing.Period.Global
public import ArchimedeanHeightPairing.Period.Vanish
public import ArchimedeanHeightPairing.Symplectic.Singular
import Mathlib.Tactic

/-!
# Existence of a singular fibre in the affine line

If there were none, a continuous choice of nonzero period is possible
on the entire plane. Its square norm is then proportional to the lattice
area, contradicting the finiteness of the total symplectic volume.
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

namespace Symplectic

variable (S : Symplectic E X) [T2Space X]

variable [CompactSpace X]
include S

theorem not_full : ¬ Full F := by
  intro hu
  choose c h using fun s => hu s
  have hl (s) : s ∈ locus F := (c s).regular s (h s)
  have hl' : locus F = univ := eq_univ_of_forall hl
  let A : Atlas (1 : Over E F.π) := {
    c := c, a := fun _ => 0, b := fun _ => 0, mem := fun _ _ => h _
    fixed := by
      intro r _ s _ z
      change (c r).fibre s z = (c r).fibre s (z + point _ 0 0)
      simp [point] }
  obtain ⟨p,hp,hne,hm⟩ := S.section_exists hu
  have hh := S.global_harmonic hp hm hu hne A
  let g := fun s => A.area S s / ‖p s‖^2
  have hn (s) := pow_pos (norm_pos_iff.mpr (S.global_ne hp hm hu hne s)) 2
  have hg (s) : 0 < g s := div_pos (S.area_positive (A.mem _ (hl s))) (hn s)
  have he (s) : A.area S s = g 0 * ‖p s‖^2 :=
    (div_eq_iff (hn s).ne').mp (positive_harmonic hh hg s)
  have hi : Integrable (fun s => ‖p s‖^2) := by
    refine ⟨(hp.norm.pow 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hf := A.area_finite S
    rw [hl', setLIntegral_univ] at hf
    refine lt_of_le_of_lt (b := ENNReal.ofReal (g 0)⁻¹ *
      ∫⁻ s, ENNReal.ofReal (A.area S s)) ?_
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hz := hg 0
    refine lintegral_mono fun s => ?_
    rw [Real.norm_of_nonneg (sq_nonneg (_:ℝ)), ← ENNReal.ofReal_mul
      (inv_nonneg.mpr hz.le),he,inv_mul_cancel_left₀ hz.ne']
  exact hne (Square.entire (fun s _ => S.hol_global hp hm hu s) hi 0)

theorem bad_affine (hu : Uniformized F) : (punctures F).Nonempty := by
  by_contra h
  exact S.not_full (F := F) fun s => hu s (fun hs => h ⟨s,hs⟩)

end Symplectic
end Elliptic
end ArchimedeanHeightPairing
