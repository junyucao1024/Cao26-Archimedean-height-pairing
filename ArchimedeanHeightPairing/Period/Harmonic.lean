module

public import ArchimedeanHeightPairing.Period.Atlas
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic

/-!
# The area divided by the squared length of a period is harmonic

In local coordinates the ratio is Im τ / |u+vτ|² with constant real
u and v. It is the imaginary part of a holomorphic fractional linear
function, including the case v = 0.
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

variable (S : Symplectic E X) (χ : Detector)

open Complex InnerProductSpace

@[expose] def mobius (a b : ℝ) (z : ℂ) :=
  if b = 0 then z / (↑(a^2) : ℂ) else -(point z a b)⁻¹ / (b:ℂ)

theorem mobius_im (z : ℂ) (a b : ℝ) :
    (mobius a b z).im = z.im / ‖point z a b‖^2 := by
  unfold mobius
  split
  next e => rw [div_ofReal_im]; simp [e,point]
  next e =>
    rw [div_ofReal_im,neg_im,inv_im,← Complex.normSq_eq_norm_sq]
    have h : (point z a b).im = b * z.im := by simp [point]
    rw [h]
    simp only [neg_div,neg_neg]
    field_simp

theorem mobius_hol (a b : ℝ) {τ : ℂ → ℂ}
    (ht : AnalyticAt ℂ τ s) (hz : point (τ s) a b ≠ 0) :
    AnalyticAt ℂ (mobius a b ∘ τ) s := by
  by_cases h : b = 0
  · simp only [Function.comp_def, mobius,h, ↓reduceIte]
    exact ht.div_const
  · simp only [Function.comp_def, mobius,h, ↓reduceIte]
    have hp : AnalyticAt ℂ (fun w => point (τ w) a b) s :=
      analyticAt_const.add (analyticAt_const.mul ht)
    exact (hp.inv hz).neg.div_const

namespace Atlas

variable (A : Atlas P) [T2Space X]
    (h : ∀ s ∈ locus F, A.p S χ s ≠ 0)
include h

omit [T2Space X] [IsManifold 𝓘(ℂ, E) ω X] in
theorem positive (hs : s ∈ locus F) : 0 < A.height S χ s :=
  div_pos (S.area_positive (A.mem _ hs)) (pow_pos (norm_pos_iff.mpr (h _ hs)) _)

theorem locally_imaginary (hs : s ∈ locus F) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ A.height S χ =ᶠ[𝓝 s] Complex.im ∘ g := by
  let C := A.c s
  let a := χ.map (A.a s)
  let b := χ.map (A.b s)
  have hu : s ∈ C.U := A.mem _ hs
  have hz : point (C.τ s) a b ≠ 0 := right_ne_zero_of_mul (h s hs)
  refine ⟨_,mobius_hol a b (C.analytic s hu) hz,?_⟩
  filter_upwards [C.isOpen.eventually_mem hu] with w hw
  have he : ‖S.first C w‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (S.first_ne hw))
  change A.area S w / ‖A.p S χ w‖^2 = (mobius a b (C.τ w)).im
  rw [A.local_p S χ hs hw,A.local_area S hw,mobius_im,Symplectic.covolume,
    Symplectic.period,norm_mul,mul_pow]
  exact mul_div_mul_left _ _ he

theorem harmonic {g : ℂ → ℂ} (hg : AnalyticAt ℂ g w) (hw : g w ∈ locus F) :
    HarmonicAt (A.height S χ ∘ g) w := by
  obtain ⟨f,hf,he⟩ := A.locally_imaginary S χ h hw
  exact (harmonicAt_congr_nhds (he.comp_tendsto hg.continuousAt)).2
    (hf.comp hg).harmonicAt_im

end Atlas
end Elliptic
end ArchimedeanHeightPairing
