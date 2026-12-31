module

public import ArchimedeanHeightPairing.Lelong.Formula
public import ArchimedeanHeightPairing.Vertical.Independent
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic

/-!
# Metrized horizontal Cartier divisors

A local presentation is a quotient of holomorphic functions with a
smooth metric. Orders on each smooth fibre are the orders of the
restricted functions, counted before cancellation. The support upstairs
can thus meet a fibre at points where the two orders cancel.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s : ℂ} {x : X} {q : ℂ → level D.π s}
    {z : ℂ} {v b u : level D.π s → ℝ}

structure Cartier (D : Degeneration E X 1) where
  S : Set X
  closed : IsClosed S
  finite : ∀ s, {x : level D.π s | x.val ∈ S}.Finite
  H : X → ℝ
  θ : Form E X
  Z : ∀ s : ℂ, Cycle (level D.π s)
  presentation : ∀ x : X, ∃ (a b : X → ℂ) (w : X → ℝ),
    SmoothNear E w x ∧
    (∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω a y ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω b y ∧ (y ∈ S ↔ a y = 0 ∨ b y = 0) ∧
      (y ∉ S → H y = w y + (ell (a y) - ell (b y))) ∧
      ∀ (p : ℂ → X) (z : ℂ), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω p z → p z = y →
        θ.pull p z 1 = minusDDC (w ∘ p) z 1) ∧
    ∀ (s : ℂ), s ≠ 0 → ∀ q : ℂ → level D.π s, Disc E q 0 → (q 0).val = x →
      Z s (q 0) = (analyticOrderNatAt (a ∘ Subtype.val ∘ q) 0 : ℤ) -
        analyticOrderNatAt (b ∘ Subtype.val ∘ q) 0

namespace Cartier

variable (C : Cartier D)

@[expose] def DegreeZero : Prop := ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → (C.Z s).degree = 0

@[expose] def logNorm (s : ℂ) : level D.π s → ℝ := C.H ∘ Subtype.val

theorem smooth (hx : x ∉ C.S) : SmoothNear E C.H x := by
  obtain ⟨a, b, w, hw, hp, _⟩ := C.presentation x
  have h : ∀ᶠ y in 𝓝 x, (ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω a y ∧ a y ≠ 0) ∧
      (ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω b y ∧ b y ≠ 0) ∧
      C.H y = w y + (ell (a y) - ell (b y)) := by
    filter_upwards [hp, C.closed.isOpen_compl.eventually_mem hx] with y hy hn
    exact ⟨⟨hy.1, fun h => hn (hy.2.2.1.mpr (.inl h))⟩,
      ⟨hy.2.1, fun h => hn (hy.2.2.1.mpr (.inr h))⟩, hy.2.2.2.1 hn⟩
  have ha : SmoothNear E (ell ∘ a) x :=
    h.mono fun _ hy => (ell_smooth hy.1.2).contMDiffAt.comp _ (hol_smooth hy.1.1)
  have hb : SmoothNear E (ell ∘ b) x :=
    h.mono fun _ hy => (ell_smooth hy.2.1.2).contMDiffAt.comp _ (hol_smooth hy.2.1.1)
  exact (hw.add (ha.sub hb)).congr (h.mono fun _ hy => hy.2.2.symm)

theorem measurable [T2Space X] [MeasurableSpace X] [BorelSpace X] (s : ℂ) :
    Measurable (C.logNorm s) := by
  refine ContinuousOn.measurable_of_countable_compl (s := {x : level D.π s | x.val ∈ C.S}ᶜ)
    (fun x hx => ?_) (by simpa using (C.finite s).countable)
  exact ((C.smooth hx).self.continuousAt.comp continuous_subtypeVal.continuousAt).continuousWithinAt

theorem avoids [T2Space X] (hq : Disc E q 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → (q z).val ∉ C.S := by
  obtain ⟨U, hu, hi⟩ := Lelong.locally_injective hq
  have hn := (show ({x : level D.π s | x.val ∈ C.S} \ {q 0}).Finite from
    (C.finite s).sdiff).isClosed.isOpen_compl.eventually_mem
    (x := q 0) (by simp)
  filter_upwards [hu, hq.continuousAt.eventually hn] with z hz hh hne hm
  exact hh ⟨hm, fun he => hne (hi hz (mem_of_mem_nhds hu) he)⟩

end Cartier
end ArchimedeanHeightPairing
