module

public import ArchimedeanHeightPairing.Residual.Component
import Mathlib.Tactic

/-!
# Continuation of labels across exceptional curves over regular points

The chosen modification need not be an isomorphism over a regular
central point. A contracted curve over such a point carries the
label of the unique component through its image.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Branches

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {R : Resolution B Y D 0}
    {A : Branches B R.π} {i : A.Index} [T2Space X] [T2Space Y]

open Central

variable (A) {J T₁ : Irreducible D}

@[expose] def owns (J : Irreducible D) (i : A.Index) : Prop :=
  if A.Strict i then i = A.strictTransform J
  else ∃ x ∈ A.support i, x ∈ reg D ∧ x ∈ J.val

theorem owns_unique (h : A.owns J i) (ht : A.owns T₁ i) : J = T₁ := by
  by_cases hi : A.Strict i
  · rw [owns, ite_eq_left hi] at h ht
    exact A.identify.symm.injective (Subtype.ext (h.symm.trans ht))
  rw [owns, ite_eq_right hi] at h ht
  obtain ⟨x,hx,hr,hJ⟩ := h
  obtain ⟨y,hy,_,hT⟩ := ht
  have hc := (A.support i).subsingleton_or_nontrivial.resolve_right hi
  exact A.component_unique hr hJ (hc hy hx ▸ hT)

@[expose] def extended : A.Labels where
  value J i := if A.owns J i then 1 else 0
  binary := by intro J i; split <;> simp
  separated := by
    intro J T hn i
    split
    · next hj => rw [ite_eq_right (fun ht => hn (A.owns_unique hj ht))]; simp
    split <;> norm_num
  strict J i hi := by simp [owns,hi]

theorem extended_value (J : Irreducible D) (hx : x ∈ reg D) (hi : x ∈ A.support i) :
    A.extended.value J i = if x ∈ J.val then 1 else 0 := by
  change (if A.owns J i then (1 : ℝ) else 0) = _
  suffices hh : A.owns J i ↔ x ∈ J.val by rw [hh]
  unfold owns
  split
  · next h =>
      constructor
      · rintro rfl
        rwa [← A.strictTransform_image J]
      intro hJ
      let T := A.identify ⟨i,h⟩
      have ht : A.strictTransform T = i := A.strictTransform_of ⟨i,h⟩
      have hT : x ∈ T.val := by rwa [← A.strictTransform_image T,ht]
      rw [← A.component_unique hx hT hJ,ht]
  · next h =>
      refine ⟨?_,fun hj => ⟨x,hi,hx,hj⟩⟩
      rintro ⟨y,hy,_,hj⟩
      exact ((A.support i).subsingleton_or_nontrivial.resolve_right h) hy hi ▸ hj

end ArchimedeanHeightPairing.Branches
