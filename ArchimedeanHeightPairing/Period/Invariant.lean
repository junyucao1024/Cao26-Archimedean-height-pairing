module

public import ArchimedeanHeightPairing.Period.Detection
import Mathlib.Tactic

/-!
# The covolume and the invariant period

The oriented area of the period lattice is independent of the chart.
Applying a rational linear functional to constant Betti coordinates
changes the integral affine transition law to a linear one. Multiplying
by the first symplectic period therefore gives a single-valued function.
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

open Complex

theorem area_bound {τ σ c : ℂ} (hu : 0 < τ.im) (hv : 0 < σ.im) (hc : c ≠ 0)
    (hl : ∀ w, Period τ w → Period σ (c*w)) :
    σ.im ≤ ‖c‖^2 * τ.im := by
  obtain ⟨m,n,he⟩ := hl 1 (Period.one τ)
  rw [mul_one] at he
  obtain ⟨r,t,hd⟩ := hl τ ⟨0,1,by simp⟩
  have h : ‖c‖^2 * τ.im = (↑(m*t - n*r : ℤ) : ℝ) * σ.im := by
    calc
      _ = c.re * (c * τ).im - c.im * (c * τ).re := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_im, Complex.mul_re]
        ring
      _ = _ := by rw [hd,he]; simp; ring
  have hp : 0 < (↑(m*t - n*r : ℤ) : ℝ) :=
    pos_of_mul_pos_left (h ▸ (show 0 < ‖c‖^2 * τ.im by positivity)) hv.le
  have hi : 0 < m*t - n*r := by exact_mod_cast hp
  have h₁ : (1:ℝ) ≤ ↑(m*t - n*r : ℤ) := by exact_mod_cast (show 1 ≤ m*t - n*r by omega)
  rw [h]
  exact le_mul_of_one_le_left hv.le h₁

theorem area_relation {τ σ c : ℂ} (hu : 0 < τ.im) (hv : 0 < σ.im) (hc : c ≠ 0)
    (hl : ∀ w, Period σ (c*w) ↔ Period τ w) :
    ‖c‖^2 * τ.im = σ.im := by
  refine le_antisymm ?_ (area_bound hu hv hc fun w => (hl w).mpr)
  have he := area_bound hv hu (inv_ne_zero hc) (fun w hw =>
    (hl _).mp (by rw [mul_inv_cancel_left₀ hc]; exact hw))
  rw [norm_inv, inv_pow, inv_mul_eq_div] at he
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp he

theorem Detector.linear {τ σ c : ℂ} (hs : 0 < σ.im)
    (hl : ∀ w, Period σ (c*w) ↔ Period τ w)
    (he : Period σ (point σ a' b' - c * point τ a b)) :
    c * point τ (χ.map a) (χ.map b) = point σ (χ.map a') (χ.map b') := by
  obtain ⟨i,j,hi,hc,hd⟩ := Patch.coordinates hl he
  obtain ⟨rfl,rfl⟩ := point_injective hs hi
  rw [χ.combine,χ.combine,point,mul_add c, ← mul_assoc c,mul_right_comm c,hd,hc,point]
  push_cast
  ring

namespace Symplectic

@[expose] def covolume (C : Patch F) (s : ℂ) := ‖S.first C s‖^2 * (C.τ s).im

@[expose] def period (C : Patch F) (a b : ℝ) (s : ℂ) :=
  S.first C s * point (C.τ s) (χ.map a) (χ.map b)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem area_positive (hs : s ∈ C.U) : 0 < S.covolume C s :=
  mul_pos (pow_pos (norm_pos_iff.mpr (S.first_ne hs)) _) (C.upper _ hs)

theorem hol_period (hs : s ∈ C.U) (a b : ℝ) : AnalyticAt ℂ (S.period χ C a b) s :=
  (S.hol_first hs).mul (analyticAt_const.add (analyticAt_const.mul (C.analytic _ hs)))

variable [T2Space X]

theorem area_eq (hs : s ∈ C.U) (hd : s ∈ D.U) : S.covolume C s = S.covolume D s := by
  obtain ⟨c,_,he,hc,hl⟩ := Patch.transition hs hd
  unfold covolume
  rw [S.ratio hs hd he,norm_mul,mul_pow,mul_comm (‖c‖^2),mul_assoc,
    area_relation (C.upper _ hs) (D.upper _ hd) hc hl]

theorem period_eq (hs : s ∈ C.U) (hd : s ∈ D.U)
    (h : C.Shifted P s a b) (h' : D.Shifted P s a' b') :
    S.period χ C a b s = S.period χ D a' b' s := by
  obtain ⟨_,_,he,_,hl⟩ := Patch.transition hs hd
  have ht := χ.linear (D.upper _ hd) hl (Patch.change_shift hd he h h')
  unfold period
  rw [S.ratio hs hd he,mul_comm _ (S.first D _),mul_assoc,ht]

end Symplectic
end Elliptic
end ArchimedeanHeightPairing
