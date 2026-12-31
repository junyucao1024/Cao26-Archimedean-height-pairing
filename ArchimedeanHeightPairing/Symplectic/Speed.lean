module

public import ArchimedeanHeightPairing.Symplectic.Branch
import Mathlib.Tactic

/-!
# Precise vanishing order of the squared Hamiltonian length

The factor left after division by |x|^(2m−2) is a continuous positive
function at the branch centre. This uses positivity of the metric in
the vertical direction at the centre itself.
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

open Two

variable {m n : ℕ} {v : Plane}

namespace Branch

variable (S : Symplectic E X) (R : Branch F s m)

@[expose] def speed (Ω : Form E X) (v : Plane) :=
  ‖(m:ℂ)‖^2 * Ω.pull R.p v vert / ‖S.jac R.p v‖^2

theorem positive (h : Ω.Positive) : 0 < R.speed S Ω 0 := by
  have hn := R.jac_ne S R.mem
  have hp : 0 < Ω.pull R.p 0 vert := by
    apply h
    intro e
    have he : vert = 0 := R.d.injective R.mem (e.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd he : (1:ℂ) = 0)
  have := R.pos
  unfold speed
  rw [Complex.norm_natCast]
  exact div_pos (mul_pos (by positivity) hp) (pow_pos (norm_pos_iff.mpr hn) 2)

theorem continuous (Ω : Form E X) : ContinuousAt (R.speed S Ω) 0 := by
  have hp := R.hol R.mem
  exact (continuousAt_const.mul (Ω.pull_fixed hp vert).continuousAt).div
    ((S.analytic hp).continuousAt.norm.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (R.jac_ne S R.mem)))

theorem order (Ω : Form E X) :
    ∀ᶠ v in 𝓝 (0:Plane), R.p v ∈ (R.c S).e.source ∧ F.π (R.p v) = (s + v.1^m : ℂ) ∧
      (R.c S).length F Ω (R.p v) = ‖v.1‖^(2*(m-1)) * R.speed S Ω v := by
  filter_upwards [R.nearby S] with v h
  obtain ⟨hv,hc,he⟩ := h
  refine ⟨hc,he.self_of_nhds,?_⟩
  let d := R.c S
  have hp := R.hol hv
  have ht := congrArg (Ω.pull d.e.symm (d.e (R.p v))) (R.derivative S hv hc he)
  have e : Ω.pull d.e.symm (d.e (R.p v)) (fderiv ℂ (d.e ∘ R.p) v vert) =
      Ω.pull R.p v vert :=
    (Ω.pull_comp (d.rep hc hp) (d.inv _ (d.e.map_source hc)) _).symm.trans
      (Ω.pull_congr (d.undo hc hp.continuousAt) _)
  rw [Ω.pull_smul, Ω.pull_smul,e,norm_mul,norm_pow,mul_pow] at ht
  change _ = ‖S.jac R.p v‖^2 * (R.c S).length F Ω (R.p v) at ht
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr (R.jac_ne S hv))
  rw [speed,← mul_div_assoc,eq_div_iff hn,mul_comm,← ht,← pow_mul, mul_comm 2 (m-1)]
  ring

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem center : F.π (R.p 0) = (s:Base) := by
  have he : F.π (R.p 0) = (s + (0:ℂ)^m : ℂ) := R.power.self_of_nhds
  rwa [zero_pow R.pos.ne',add_zero] at he

include S in
theorem simple (R : Branch F s 1) (h : Ω.Positive) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ) F.π (R.p 0) ≠ 0 := by
  intro hz
  obtain ⟨hc,_,he⟩ := (R.order S Ω).self_of_nhds
  have h₀ := ((R.c S).critical hc R.center).mpr hz
  rw [(R.c S).length_zero Ω h₀] at he
  simp only [tsub_self,mul_zero,pow_zero,one_mul] at he
  exact (R.positive S h).ne he

end Branch
end Elliptic
end ArchimedeanHeightPairing
