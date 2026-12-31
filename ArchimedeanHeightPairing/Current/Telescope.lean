module

public import ArchimedeanHeightPairing.Current.Evaluation
public import ArchimedeanHeightPairing.Current.Triangle
import Mathlib.Tactic

/-!
# The two telescoping identities

With ξ = P*Ω − Ω and P*ξ − ξ = π*γ − dd f (our dd is −ddᶜ),
the leading term of (Pⁿ)*Ω is n(n−1)/2 times the current π*(γ − dd u).
These are identities of currents on the entire compact surface.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {π : X → B} {b : B} {s : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Current

variable {F : Fibration E X B} {P : Over E F.π} {γ : Form ℂ B}
    {u : B → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f}

namespace Test

variable (Q : Test E X)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem curvature_add {g : X → ℝ} (hc : Continuous f) (hg : Continuous g) :
    Q.curvature (f + g) = Q.curvature f + Q.curvature g := by
  unfold curvature
  rw [← integral_add (Q.curvature_integrable hc) (Q.curvature_integrable hg)]
  simp only [Pi.add_apply, mul_add]

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem curvature_sub {g : X → ℝ} (hc : Continuous f) (hg : Continuous g) :
    Q.curvature (f - g) = Q.curvature f - Q.curvature g := by
  unfold curvature
  rw [← integral_sub (Q.curvature_integrable hc) (Q.curvature_integrable hg)]
  simp only [Pi.sub_apply, mul_sub]

theorem first (he : F.Split P α γ hf) (hu : Continuous u) (n : ℕ) :
    Q.read (P.transport n α) = Q.read α + n * Q.limit F γ u -
      Q.curvature (P.partialSum f (u ∘ F.π) n) := by
  induction n with
  | zero =>
    rw [Q.at_zero]
    simp [curvature, Over.partialSum, Over.remainder]
  | succ n ih =>
    have h := congrArg (fun η => Q.read (P.transport n η)) he
    change Q.read (P.transport n (P.push α - α)) =
      Q.read (P.transport n (Form.pullback F.hol γ - Form.dd hf)) at h
    rw [Q.sub, Q.sub, Q.step, Q.base, Q.transport_dd, ih] at h
    have hg := hu.comp F.hol.continuous
    have h' := hf.continuous.comp (P.e.continuous.iterate n)
    rw [P.partial_succ, Q.curvature_add (P.partial_cont hf.continuous hg n) (h'.sub hg),
      Q.curvature_sub h' hg, Nat.cast_succ]
    unfold limit at h ⊢
    linarith

theorem second (he : F.Split P (P.push Ω - Ω) γ hf) (hu : Continuous u) (n : ℕ) :
    Q.read (P.transport n Ω) = Q.read Ω + n * Q.read (P.push Ω - Ω) +
      ((n:ℝ) * (n - 1) / 2) * Q.limit F γ u - Q.curvature (P.triangle f (u ∘ F.π) n) := by
  induction n with
  | zero =>
    rw [Q.at_zero]
    simp [curvature, Over.triangle]
  | succ n ih =>
    have h := Q.first he hu n
    rw [Q.sub, Q.step, ih] at h
    have hg := hu.comp F.hol.continuous
    rw [P.triangle_succ, Q.curvature_add (P.triangle_cont hf.continuous hg n)
      (P.partial_cont hf.continuous hg n), Nat.cast_succ]
    linarith

end Test
end Current
end ArchimedeanHeightPairing
