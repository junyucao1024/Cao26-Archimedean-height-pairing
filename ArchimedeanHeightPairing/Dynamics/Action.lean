module

public import ArchimedeanHeightPairing.BaseChange.Power
public import ArchimedeanHeightPairing.Fibre.Weight
import Mathlib.Tactic

/-!
# Fibre-preserving automorphisms

Use P = T⁻¹ throughout, so that pushforward by T is pullback by P.
The equivalence of smooth fibres acts on functions by composition.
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

structure Over (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    (π : X → B) where
  e : X ≃ₜ X
  hol : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω e
  inv : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm
  base : ∀ x, π (e x) = π x

namespace Over

variable (P : Over E π)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem base_inv (x : X) : π (P.e.symm x) = π x :=
  (P.base _).symm.trans (congrArg π (P.e.apply_symm_apply x))

@[expose] def flip : Over E π := ⟨P.e.symm, P.inv, P.hol, P.base_inv⟩

@[expose] def push (α : Form E X) := Form.pullback P.hol α

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem iter_base (n : ℕ) (x : X) : π (P.e^[n] x) = π x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', P.base, ih]

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem iter_hol (n : ℕ) : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω P.e^[n] := by
  induction n with
  | zero => exact contMDiff_id
  | succ n ih => exact ih.comp P.hol

@[expose] def transport (n : ℕ) (α : Form E X) := Form.pullback (P.iter_hol n) α

theorem transport_pull (n : ℕ) {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {q : A → X} {z : A} (hq : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω q z) (v : A) :
    (P.transport n α).pull q z v = α.pull (P.e^[n] ∘ q) z v :=
  Form.pullback_apply _ _ hq _

variable (T : Over E D.π)

@[expose] def fibre (s : ℂ) : FibreMap D D s s where
  e := {
    toFun x := ⟨T.e x.val, (T.base _).trans x.property⟩
    invFun y := ⟨T.e.symm y.val, (T.base_inv _).trans y.property⟩
    left_inv x := Subtype.ext (T.e.symm_apply_apply x.val)
    right_inv y := Subtype.ext (T.e.apply_symm_apply y.val)
    continuous_toFun := (T.e.continuous.comp continuous_subtypeVal).subtype_mk _
    continuous_invFun := (T.e.symm.continuous.comp continuous_subtypeVal).subtype_mk _ }
  param := by
    rintro q z ⟨hq, r, hr, he⟩
    refine ⟨(T.hol _).comp _ hq, r ∘ T.e.symm,
      hr.comp_of_eq (T.inv _) (T.e.symm_apply_apply _), ?_⟩
    filter_upwards [he] with w hw
    exact (congrArg r (T.e.symm_apply_apply (q w).val)).trans hw

theorem pulls (α : Form E X) : (T.fibre s).Pulls α (T.push α) :=
  FibreMap.pulls T.hol _ (fun _ => rfl) _

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem inverse (x : level D.π s) :
    (T.fibre s).e ((T.flip.fibre s).e x) = x := Subtype.ext (T.e.apply_symm_apply x.val)

theorem potential (G : MetricFibre D s)
    (hu : let := G.atlas; let := G.manifold; Potential G.g (Fibre.density D α s) u) :
    let := G.atlas; let := G.manifold
    Potential G.g (Fibre.density D (T.push α) s) (u ∘ (T.fibre s).e) :=
  (T.pulls α).potential (Fibre.represents D _ G) (Fibre.represents D _ G) G G hu

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem integrate (G : MetricFibre D s) (Ω : Form E X) (hu : Continuous u) :
    (∫ x, u ((T.fibre s).e x) * Fibre.density D Ω s x ∂G.volume) =
    ∫ y, u y * Fibre.density D (T.flip.push Ω) s y ∂G.volume := by
  have h := (T.flip.pulls Ω).integral (Fibre.represents D Ω G)
    (Fibre.represents D _ G) G G (hu.comp (T.fibre s).e.continuous)
  simpa only [Function.comp_apply, T.inverse] using h.symm

theorem degree (G : MetricFibre D s) (Ω : Form E X) :
    (∫ y, Fibre.density D (T.push Ω) s y ∂G.volume) =
      ∫ y, Fibre.density D Ω s y ∂G.volume := by
  simpa only [one_mul] using (T.pulls Ω).integral (Fibre.represents D Ω G)
    (Fibre.represents D _ G) G G (continuous_const (y := (1 : ℝ)))

theorem difference (Ω : Form E X) : FibreTrivial D (T.push Ω - Ω) := by
  intro s hs ht μ hμ a ha
  obtain ⟨G⟩ := D.metric hs ht
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hi (θ : Form E X) : Integrable (Fibre.density D θ s) G.volume := Poisson.integrable G.g (Fibre.continuous D θ G)
  rw [G.topPower_unique hs hμ (volume_top G), ha.unique G
    ((Fibre.represents D _ G).sub (Fibre.represents D _ G)),
    integral_sub' (hi _) (hi _), T.degree G, sub_self]

end Over
end ArchimedeanHeightPairing
