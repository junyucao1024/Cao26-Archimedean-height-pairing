module

public import ArchimedeanHeightPairing.Tate.Specialization
public import TauCeti.Analysis.Complex.Periodic.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic

/-!
# Local logarithms of multiplicative elliptic fibrations
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Tate

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open ArchimedeanHeightPairing.NonHolder.Core Elliptic

variable {F : Surface E X} {P : Over E F.π} {n : ℕ} {ε δ r R : ℝ} {μ ψ : ℂ → ℂ}
    {s w z : ℂ} {d : F.Chart ↑(0 : ℂ)}


open Function.Periodic TauCeti.Periodic

abbrev nome : ℂ → ℂ := qParam 1

theorem nome_eq (z : ℂ) : nome z = Complex.exp (2 * Real.pi * Complex.I * z) := by
  simp [nome,qParam]

theorem nome_ne (z : ℂ) : nome z ≠ 0 := Complex.exp_ne_zero _

theorem nome_add (z w : ℂ) : nome (z + w) = nome z * nome w := by
  rw [nome_eq,nome_eq,nome_eq,mul_add,Complex.exp_add]

theorem nome_pow (z : ℂ) (k : ℤ) : nome z ^ k = nome ((k:ℂ) * z) := by
  rw [qParam_zpow]
  simp only [nome,qParam,mul_assoc]

theorem nome_one : nome 1 = 1 := by
  rw [nome_eq,mul_one,Complex.exp_two_pi_mul_I]

theorem nome_iff (z w : ℂ) : nome z = nome w ↔ ∃ k : ℤ, z - w = (k : ℂ) := by
  rw [nome_eq,nome_eq,Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  constructor
  · intro he
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    linear_combination he
  intro he
  linear_combination (2 * Real.pi * Complex.I) * he

theorem nome_lattice (τ z w : ℂ) :
    (∃ k : ℤ, nome τ ^ k * nome z = nome w) ↔ ∃ m n : ℤ, z - w = m + n * τ := by
  simp_rw [nome_pow,← nome_add,nome_iff]
  constructor
  · rintro ⟨k,m,he⟩
    exact ⟨m,-k,by push_cast; linear_combination he⟩
  rintro ⟨m,n,he⟩
  exact ⟨-n,m,by push_cast; linear_combination he⟩

theorem nome_upper (z : ℂ) : ‖nome z‖ < 1 ↔ 0 < z.im := by
  rw [nome_eq,norm_exp_two_pi_mul_I_mul_lt_one_iff]

theorem nome_analytic (z : ℂ) : AnalyticAt ℂ nome z :=
  (differentiable_qParam (h := 1)).analyticAt z

theorem nome_deriv (z : ℂ) : deriv nome z ≠ 0 := by
  rw [deriv_qParam,Complex.ofReal_one,div_one]
  exact mul_ne_zero (nome_ne z) Complex.two_pi_I_ne_zero

theorem nome_inverse (z : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (nome z) ∧
      (∀ᶠ w in 𝓝 z, g (nome w) = w) ∧ (∀ᶠ w in 𝓝 (nome z), nome (g w) = w) :=
  ⟨_,(nome_analytic z).analyticAt_localInverse (nome_deriv z),
    (nome_analytic z).hasStrictDerivAt.eventually_left_inverse (nome_deriv z),
    (nome_analytic z).hasStrictDerivAt.eventually_right_inverse (nome_deriv z)⟩

theorem branch {f : ℂ → ℂ} (hf : AnalyticAt ℂ f s) (hn : f s ≠ 0) :
    ∃ a : ℂ → ℂ, ∀ᶠ w in 𝓝 s, AnalyticAt ℂ a w ∧ f w = nome (a w) := by
  obtain ⟨g,hg,_,he⟩ := nome_inverse (invQParam 1 (f s))
  rw [show nome (invQParam 1 (f s)) = f s from qParam_right_inv one_ne_zero hn] at hg he
  refine ⟨g ∘ f,?_⟩
  filter_upwards [(hg.comp hf).eventually_analyticAt,hf.continuousAt.eventually he] with w hw ew
  exact ⟨hw,ew.symm⟩

@[expose] def cylinder (y : Plane) : Plane := (y.1,nome y.2)

theorem hol_cylinder (y : Plane) : ContDiffAt ℂ ω cylinder y :=
  contDiffAt_fst.prodMk ((nome_analytic y.2).contDiffAt.comp (f := Prod.snd) y contDiffAt_snd)

theorem cylinder_inverse (y : Plane) :
    ∃ g : Plane → Plane, ContDiffAt ℂ ω g (cylinder y) ∧
      g ∘ cylinder =ᶠ[𝓝 y] id ∧ cylinder ∘ g =ᶠ[𝓝 (cylinder y)] id := by
  obtain ⟨f,hf,hl,hr⟩ := nome_inverse y.2
  refine ⟨fun a => (a.1,f a.2),contDiffAt_fst.prodMk
    (hf.contDiffAt.comp (f := Prod.snd) (cylinder y) contDiffAt_snd),?_,?_⟩
  · filter_upwards [(continuous_snd.continuousAt (x := y)).eventually hl] with w hw
    exact Prod.ext rfl hw
  filter_upwards [(continuous_snd.continuousAt (x := cylinder y)).eventually hr] with w hw
  exact Prod.ext rfl hw

end ArchimedeanHeightPairing.Tate
