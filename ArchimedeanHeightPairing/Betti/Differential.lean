module

public import ArchimedeanHeightPairing.Betti.Patch
import Mathlib.Tactic

/-!
# The leading term of the derivative of a lifted translation

Remove the period at the initial point. After division by n the
horizontal component tends to zero, and the vertical one tends to
T' − βτ'. Both limits still hold at moving base points.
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

namespace Patch

open Betti

variable (C : Patch F)

@[expose] def velocity (t : ℂ → ℂ) (s : ℂ) (n : ℕ) (w : ℂ) : Plane :=
  ((n:ℂ)⁻¹, deriv t w - (cut (y C.τ t s) n : ℂ) / n * deriv C.τ w)

variable {C}

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Translation.differential (h : C.Translation P t) (hw : w ∈ C.U) (s z : ℂ)
    (n : ℕ) (hn : 0 < n) :
    (n:ℂ)⁻¹ • fderiv ℂ (C.moveLine t s z n) w 1 = C.velocity t s n w := by
  have ht := (h.1 w hw).differentiableAt.hasDerivAt
  have ha := (C.analytic w hw).differentiableAt.hasDerivAt
  have h' := (hasDerivAt_id' w).prodMk ((((ht.const_mul (n:ℂ)).sub_const
    (cut (x C.τ t s) n : ℂ)).sub (ha.const_mul (cut (y C.τ t s) n : ℂ))).const_add z)
  rw [fderiv_apply_one_eq_deriv, show deriv (C.moveLine t s z n) w = _ from h'.deriv]
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  ext1
  · simp [velocity]
  · simp only [velocity, Prod.smul_snd, smul_eq_mul]
    field_simp

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Translation.tangent (h : C.Translation P t) (hs : s ∈ C.U) (δ : ℂ) :
    Tendsto (fun n => C.velocity t s n (drift s δ n)) atTop (𝓝 (0,shear C.τ t s)) := by
  have ht := (h.1 _ hs).deriv.continuousAt.tendsto.comp (drift_lim s δ)
  have ha := (C.analytic _ hs).deriv.continuousAt.tendsto.comp (drift_lim s δ)
  exact inverse.prodMk_nhds (ht.sub ((cut_lim (y C.τ t s)).mul ha))

theorem Translation.normalized (h : C.Translation P t) (Ω : Form E X) (hw : w ∈ C.U) (s z : ℂ)
    (n : ℕ) (hn : 0 < n) :
    (P.transport n Ω).pull (C.line z) w 1 / (n:ℝ)^2 =
      Ω.pull C.p (C.moveLine t s z n w) (C.velocity t s n w) := by
  have hp : ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω C.p (C.moveLine t s z n w) :=
    C.hol w hw _
  rw [P.transport_pull n (C.line_hol hw z), Ω.pull_congr (h.lift hw s z n),
    Ω.pull_comp (h.analytic hw s z n) hp, ← h.differential hw s z n hn, Ω.pull_smul,
    norm_inv, Complex.norm_natCast, inv_pow, div_eq_mul_inv, mul_comm]

theorem Translation.leading (h : C.Translation P t) (Ω : Form E X) (hs : s ∈ C.U)
    {k : ℕ → ℕ} {σ : ℂ} (hk : Tendsto k atTop atTop)
    (he : Tendsto (fun i => Betti.shift C.τ t s (k i) s) atTop (𝓝 σ)) (z δ : ℂ) :
    Tendsto (fun i => (P.transport (k i) Ω).pull (C.line z) (drift s δ (k i)) 1 /
      (k i:ℝ)^2) atTop
        (𝓝 (‖shear C.τ t s‖^2 * C.vertical Ω s (z + (σ + δ * shear C.τ t s)))) := by
  have ha := move hk he (C.analytic _ hs).differentiableAt (h.1 _ hs).differentiableAt δ
  have hb := (drift_lim s δ).comp hk
  let w := z + (σ + δ * shear C.τ t s)
  have hc := (Ω.pull_smooth (C.hol s hs w) ((0,shear C.τ t s) : Plane)).continuousAt
  have hu := hc.tendsto.comp ((hb.prodMk_nhds (ha.const_add z)).prodMk_nhds
    ((h.tangent hs δ).comp hk))
  have h₁ : Ω.pull C.p (s,w) (0,shear C.τ t s) =
      ‖shear C.τ t s‖^2 * C.vertical Ω s w := by
    simpa [vertical, Prod.smul_mk] using Ω.pull_smul C.p (s,w) (0,1) (shear C.τ t s)
  change Tendsto _ atTop (𝓝 (Ω.pull C.p (s,w) (0,shear C.τ t s))) at hu
  rw [h₁] at hu
  apply hu.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 0), hb.eventually
    (C.isOpen.eventually_mem hs)] with i hi hw
  exact (h.normalized Ω hw s z _ hi).symm

end Patch
end Elliptic
end ArchimedeanHeightPairing
