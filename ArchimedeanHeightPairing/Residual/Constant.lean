module

public import ArchimedeanHeightPairing.Residual.Labels
import Mathlib.Tactic

/-!
# Constancy in a full neighbourhood of a regular central point

For every point above the central point the two labels agree.
The logarithmic edge term therefore vanishes. Properness lets us
work simultaneously on all sheets and descend to the original family.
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

variable [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]


theorem extended_above (J : Irreducible D) (j : level R.π 0) (hx : R.f j.val ∈ reg D) :
    ∀ᶠ y in 𝓝 j.val, R.π y ≠ 0 → A.extended.ambientTest J (R.f y) =
      A.weight J * (if R.f j.val ∈ J.val then 1 else 0) := by
  have hm (p : A.Point) (he : p.val = j.val) :
      A.extended.value J (A.label p) = if R.f j.val ∈ J.val then 1 else 0 :=
    A.extended_value J hx ⟨⟨p,rfl⟩,congrArg R.f he⟩
  have hf : A.factor (A.extended.value J ∘ A.label) j = 0 := by
    rw [factor,jump,Function.comp_apply,Function.comp_apply,
      hm _ (A.alternate_val j),hm _ (A.primary_val j),sub_self,zero_mul]
  filter_upwards [(A.extended.profile J).L.constant_of_factor_eq_zero (A.extended.binary J) j hf]
    with y hy hn
  rw [Labels.ambientTest,R.inv_apply hn,← hm _ (A.primary_val j),← hy hn]
  rfl

theorem extended_near (J : Irreducible D) (hx : x ∈ reg D) :
    ∀ᶠ y in 𝓝 x, D.π y ≠ 0 → A.extended.ambientTest J y =
      A.weight J * (if x ∈ J.val then 1 else 0) := by
  let S := {y | R.π y ≠ 0 → A.extended.ambientTest J (R.f y) =
      A.weight J * (if x ∈ J.val then 1 else 0)}
  have h : x ∉ R.f '' (interior S)ᶜ := by
    rintro ⟨y,hy,rfl⟩
    exact hy (mem_interior_iff_mem_nhds.mpr
      (A.extended_above J ⟨y,R.central.mpr hx.1⟩ hx))
  filter_upwards [(R.proper.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl.eventually_mem h]
    with y hy hn
  have he := R.apply_inv hn
  have hh : R.inv y ∈ S := interior_subset
    (not_not.mp fun h' => hy ⟨_,h',he⟩)
  have hz := hh (mt R.central.mp (by rwa [he]))
  rwa [he] at hz

theorem extended_germs (hx : x ∈ reg D) :
    ∀ᶠ y in 𝓝 x, ∀ (s : ℂ), s ≠ 0 → ∀ z : level D.π (s+0), z.val = y →
      ∀ J, ∀ᶠ w in 𝓝 z, A.extended.upsilon J s w = A.extended.upsilon J s z := by
  filter_upwards [eventually_eventually_nhds.mpr
    (eventually_all.mpr fun J => A.extended_near J hx)] with y hy s hs z hz J
  subst y
  filter_upwards [continuous_subtypeVal.continuousAt.eventually hy] with w hw
  rw [← A.extended.ambient_eq J s w,← A.extended.ambient_eq J s z,
    hw J (Resolution.val_ne hs w),hy.self_of_nhds J (Resolution.val_ne hs z)]

end ArchimedeanHeightPairing.Branches
