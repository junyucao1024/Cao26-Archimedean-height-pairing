module

public import ArchimedeanHeightPairing.Dynamics.Action
import ArchimedeanHeightPairing.NonHolder.AppendixC.HarmonicRemovable
import Mathlib.Tactic

/-!
# The fibrewise coboundary equation and Tate's bound

The smooth part of the pushforward difference is -dd(f) in the
negative curvature convention. Its base summand restricts to zero.
No uniform bound on the preferred potentials is needed.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {π : X → B} {D : Degeneration E X 1} {s : ℂ} {α β Ω : Form E X}
    {f : X → ℝ} {a u : level D.π s → ℝ}

namespace Over

variable (P : Over E D.π) {c m : ℝ} {h k : ℂ → ℝ}

/-- Vertical restriction of T_*α - α = π*β + ddᶜf. -/
@[expose] def Equation (α : Form E X) (f : X → ℝ) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ (q : Line → level D.π s) z, Param E q z →
    (P.push α).pull (Subtype.val ∘ q) z axis + minusDDC (f ∘ Subtype.val ∘ q) z axis =
      α.pull (Subtype.val ∘ q) z axis

@[expose] def Difference (s : ℂ) (f : X → ℝ) (u : level D.π s → ℝ) (c : ℝ) : Prop :=
  ∀ y : level D.π s, f y.val + u ((P.fibre s).e y) - u y = c

@[expose] def Limit (s : ℂ) (f : X → ℝ) (c : ℝ) : Prop :=
  ∃ u, Continuous u ∧ P.Difference s f u c

variable {P}

theorem Equation.constant [T2Space X] (he : P.Equation α f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hs : s ≠ 0) (ht : ‖s‖ < 1) (G : MetricFibre D s)
    (hu : let := G.atlas; let := G.manifold; Potential G.g (Fibre.density D α s) u) :
    ∃ c, P.Difference s f u c := by
  let := G.atlas
  let := G.manifold
  have h := (Form.dd_restriction hf G).add (P.potential G hu)
  have eq : Fibre.density D (Form.dd hf) s + Fibre.density D (P.push α) s =
      Fibre.density D α s := by
    funext x
    obtain ⟨p, w, hw, rfl, _⟩ := through G x
    obtain ⟨V,hv,hx⟩ := D.kahler.cover (p w).val
    apply mul_right_cancel₀ (half_pos (param_positive D hw hv hx)).ne'
    have rep (β : Form E X) := Fibre.represents D β G p w hw V hv hx axis
    simp only [Nat.cast_ofNat] at rep
    rw [Pi.add_apply, add_mul, ← rep _, ← rep _, ← rep _,
      Form.dd_pull hf hw.1, add_comm]
    exact he s hs ht p w hw
  rw [eq] at h
  let := G.connected
  let := G.compact
  let : MeasurableSpace (level D.π s) := borel _
  let : BorelSpace (level D.π s) := ⟨rfl⟩
  exact h.constant hu

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Difference.bound (he : P.Difference s f u c) (hu : Continuous u)
    (G : MetricFibre D s) {M : ℝ} (hM : ∀ x : level D.π s, |f x.val| ≤ M) : |c| ≤ M := by
  let := G.compact
  let := G.connected
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨x⟩ := (inferInstance : Nonempty (level D.π s))
  exact ArchimedeanHeightPairing.NonHolder.AppendixC.tate_birkhoff_bound (fun _ => s)
    (P.fibre s).e.symm.toEquiv {s} (f ∘ Subtype.val) u (fun _ => c) M (fun _ => rfl)
    (by rintro _ rfl; exact ⟨x,rfl⟩) hM
    (fun _ _ => ⟨K, fun y _ => by simpa [Real.norm_eq_abs] using hK y trivial⟩)
    (fun y _ => (he y).symm) s rfl

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem Limit.unique {d : ℝ} (h : P.Limit s f c) (h' : P.Limit s f d)
    (G : MetricFibre D s) : c = d := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,hv'⟩ := h'
  have hh : P.Difference s (fun _ => 0) (u-v) (c-d) := by
    intro x
    simp only [Pi.sub_apply]
    linarith [he x, hv' x]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (hh.bound (hu.sub hv) G (M := 0) (by simp)))

end Over
end ArchimedeanHeightPairing
