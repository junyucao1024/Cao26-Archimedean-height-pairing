module

public import ArchimedeanHeightPairing.Current.Base
import Mathlib.Tactic

/-!
# The current-valued pairing on classes

Define the pairing by representatives and show existence and uniqueness
on the orthogonal complement of the fibre in real (1,1)-cohomology.
The global potential on the base is continuous, even at every critical
value, and its class modulo constants is unique.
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

namespace Hodge

variable [CompactSpace X] [T2Space B] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {F : Fibration E X B} {P : Over E F.π}

namespace Marking

variable (M : Marking F)

open Current

variable {x : Space} {η η' : BaseTest B → ℝ}

@[expose] def Pairing (P : Over E F.π) (x : Space) (η : BaseTest B → ℝ) : Prop :=
  ∃ α, Form.Closed α ∧ M.cl α = x ∧
    ∃ (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (u : B → ℝ),
      F.Split P α (M.γ P α) hf ∧ F.BasePotential P f u ∧ Current.η (M.γ P α) u = η

theorem trivial (hα : α.Closed) (hd : degree (M.cl α) = 0) : F.Trivial α := by
  intro b c s hs ht μ hm a ha
  obtain ⟨G⟩ := c.family.metric hs ht
  rw [G.topPower_unique hs hm (volume_top G), M.integral hα c _ hs ht G _ ha,hd]

variable [PreconnectedSpace X] [Nonempty B] {M}

omit [BorelSpace X] in
theorem independent (hα : α.Closed) (hβ : β.Closed) (h : M.cl α = M.cl β)
    {g : X → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f} {hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g}
    (he : F.Split P α (M.γ P α) hf) (he' : F.Split P β (M.γ P β) hg)
    {u v : B → ℝ} (hu : F.BasePotential P f u) (hv : F.BasePotential P g v) :
    (∃ c, ∀ b, u b = v b + c) ∧
      Current.η (M.γ P α) u = Current.η (M.γ P β) v ∧
      ∀ Q : Test E X, Q.limit F (M.γ P α) u = Q.limit F (M.γ P β) v := by
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨x,_⟩ := (F.connected b).nonempty
  let : Nonempty X := ⟨x⟩
  obtain ⟨a,ha,hh⟩ := (M.kernel (hα.sub hβ)).mp (by rw [M.sub hα hβ,h,sub_self])
  have e : M.γ P α = M.γ P β := by rw [γ,γ,h]
  rw [e] at he ⊢
  obtain ⟨c,hc⟩ := he.independent he' hh hu hv
  exact ⟨⟨c,hc⟩,eta_congr _ hv.1 hc,Test.limit_congr _ _ hv.1 hc⟩

omit [BorelSpace X] in
theorem Pairing.unique (h : M.Pairing P x η) (h' : M.Pairing P x η') : η = η' := by
  obtain ⟨α,hα,h₁,_,_,_,he,hu,rfl⟩ := h
  obtain ⟨β,hβ,h₂,_,_,_,he',hv,rfl⟩ := h'
  exact (independent hα hβ (h₁.trans h₂.symm) he he' hu hv).2.1

variable [SecondCountableTopology X] (M)

theorem current (hP : P ∈ M.action.subgroup) (ht : type11 x) (hd : degree x = 0) :
    ∃! η, M.Pairing P x η := by
  obtain ⟨α,hα,rfl⟩ := (M.range x).mp ht
  obtain ⟨f,hf,he,u,hu,_⟩ := M.potential hP hα (M.trivial hα hd)
  have h : M.Pairing P (M.cl α) (Current.η (M.γ P α) u) := ⟨α,hα,rfl,f,hf,u,he,hu,rfl⟩
  exact ⟨_,h,fun _ h' => h'.unique h⟩

end Marking
end Hodge
end ArchimedeanHeightPairing
