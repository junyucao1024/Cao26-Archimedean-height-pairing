module

public import ArchimedeanHeightPairing.Divisor.Bump
import Mathlib.Tactic

/-!
# Green functions and the classical Archimedean pairing

A Green function is specified by the current equation. Only values of
its continuous representative near the second cycle are used. Testing
the difference with Poisson solutions proves independence of the choice.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [SecondCountableTopology M]
    {g : KahlerForm 1 M} {f h u v : M → ℝ} {Z W : Cycle M} {x y : M}

@[expose] def Green (g : KahlerForm 1 M) (Z : Cycle M) (f : M → ℝ) : Prop :=
  ∀ a u : M → ℝ, Potential g a u → Integrable (fun z => f z * a z) g.volume ∧
    (∫ z, f z * a z ∂g.volume) = -(Z.eval u) / 2

@[expose] def Archimedean (g : KahlerForm 1 M) (Z W : Cycle M) (d : ℝ) : Prop :=
  ∃ f, Green g Z f ∧ (∀ x ∈ W.support, ∀ᶠ z in 𝓝 x, ContinuousAt f z) ∧ d = W.eval f

variable [ConnectedSpace M]

theorem Green.constant (hf : Green g Z f) (hh : Green g Z h)
    (hx : ∀ᶠ z in 𝓝 x, ContinuousAt (f - h) z)
    (hy : ∀ᶠ z in 𝓝 y, ContinuousAt (f - h) z) :
    f x - h x = f y - h y := by
  refine Green.same (g := g) ?_ hx hy
  intro a ha he
  obtain ⟨u,hu,_⟩ := preferred_existsUnique ha he
  have hi := hf a u hu.1
  have hj := hh a u hu.1
  simp only [Pi.sub_apply, sub_mul, integral_sub hi.1 hj.1, hi.2, hj.2, sub_self]

theorem Archimedean.unique {d e : ℝ} (hd : Archimedean g Z W d) (he : Archimedean g Z W e)
    (hw : W.degree = 0) : d = e := by
  obtain ⟨f,hf,cf,rfl⟩ := hd
  obtain ⟨h,hh,ch,rfl⟩ := he
  have hc (x) (hx : x ∈ W.support) : ∀ᶠ z in 𝓝 x, ContinuousAt (f - h) z := by
    filter_upwards [cf x hx, ch x hx] with z hf hh
    exact hf.sub hh
  rcases W.support.eq_empty_or_nonempty with hz | ⟨x,hx⟩
  · simp [Cycle.eval, hz]
  apply sub_eq_zero.mp
  rw [← Cycle.eval_sub, W.congr (f := f - h) (g := fun _ => f x - h x)
    (fun y hy => hf.constant hh (hc y hy) (hc x hx)), Cycle.eval_const, hw, zero_mul]

end ArchimedeanHeightPairing
