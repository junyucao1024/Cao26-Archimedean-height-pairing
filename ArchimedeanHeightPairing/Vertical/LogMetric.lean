module

public import ArchimedeanHeightPairing.Vertical.Dense
import Mathlib.Tactic

/-!
# Chern forms of real vertical divisors

The logarithm of the squared norm of the canonical section has the
prescribed coefficient for each local branch. Removing the logarithmic
terms gives an ordinary smooth weight. Its negative ddᶜ is the Chern
form, evaluated on all analytic discs.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}
namespace Branches

variable {A : Branches B π} {i : level π 0} {b : A.Index → ℝ} {H q : Y → ℝ} {G : DiscForm Y}


@[expose] def logs (A : Branches B π) (b : A.Index → ℝ) (i : level π 0) (y : Y) :=
  b (A.label (A.primary i)) * ell ((A.atCentre i).e y).1 +
  (if (A.atCentre i).n = 0 then 0 else b (A.label (A.alternate i))) * ell ((A.atCentre i).e y).2

structure Weight (A : Branches B π) (b : A.Index → ℝ) (H : Y → ℝ)
    (i : level π 0) (q : Y → ℝ) : Prop where
  smooth : SmoothNear B q i.val
  formula : ∀ᶠ y in 𝓝 i.val, π y ≠ 0 → H y = q y + A.logs b i y

structure LogMetric (A : Branches B π) (b : A.Index → ℝ) (H : Y → ℝ) (G : DiscForm Y) : Prop where
  smooth : ∀ y, DiscForm.SmoothAt B G y
  chart : ∀ i, ∃ q, A.Weight b H i q ∧ ∀ᶠ y in 𝓝 i.val, DiscForm.Agrees B G (DiscForm.dd q) y

theorem logs_harmonic (A : Branches B π) (b : A.Index → ℝ) (i : level π 0)
    {u : ℂ → Y} {z : ℂ} (hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω u z)
    (hm : u z ∈ (A.atCentre i).e.source) (hn : π (u z) ≠ 0) :
    ContDiffAt ℝ ∞ (A.logs b i ∘ u) z ∧ DiscForm.dd (A.logs b i) u z = 0 := by
  let c := A.atCentre i
  have ha : ContDiffAt ℂ ω (c.e ∘ u) z := ((c.chart hm).comp z hu).contDiffAt
  have hh (a : ℝ) {f : ℂ → ℂ} (hf : ContDiffAt ℂ ω f z) (h : a = 0 ∨ f z ≠ 0) :
      ContDiffAt ℝ ∞ (fun w => a * ell (f w)) z ∧
      minusDDC (fun w => a * ell (f w)) z 1 = 0 := by
    rcases h with h|h
    · subst a
      simp only [zero_mul]
      exact ⟨contDiffAt_const, minusDDC_const _ _⟩
    have he := (ell_smooth h).comp z ((hf.of_le (m := ∞) (by simp)).restrict_scalars ℝ)
    exact ⟨contDiffAt_const.mul he, (minusDDC_mul he a).trans (by rw [minusDDC_ell hf h, mul_zero])⟩
  have hx := hh (b (A.label (A.primary i))) ha.fst (Or.inr (c.fst_ne hm hn))
  have hy := hh (if c.n = 0 then 0 else b (A.label (A.alternate i))) ha.snd
    (by by_cases h : c.n = 0
        · exact Or.inl (ite_eq_left h)
        exact Or.inr (c.snd_ne hm h hn))
  exact ⟨hx.1.add hy.1, (minusDDC_add hx.1 hy.1).trans (by rw [hx.2, hy.2, zero_add])⟩

theorem Weight.curvature (hc : Continuous π) (h : A.Weight b H i q) :
    ∀ᶠ y in 𝓝 i.val, π y ≠ 0 → DiscForm.Agrees B (DiscForm.dd q) (DiscForm.dd H) y ∧
      ∀ (u : ℂ → Y) (z : ℂ), u z = y → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω u z →
        ContDiffAt ℝ ∞ (H ∘ u) z := by
  filter_upwards [h.smooth.nearby, eventually_eventually_nhds.mpr h.formula,
    (A.atCentre i).e.open_source.eventually_mem (A.chart_source i.property)] with y hy he hm hn
  have hh (u : ℂ → Y) (z : ℂ) (e : u z = y) (hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω u z) :
      DiscForm.dd q u z = DiscForm.dd H u z ∧ ContDiffAt ℝ ∞ (H ∘ u) z := by
    subst y
    have hq := (hy.self.comp z (hol_smooth hu)).contDiffAt
    have hl := A.logs_harmonic b i hu hm hn
    have he' : H ∘ u =ᶠ[𝓝 z] (q ∘ u) + (A.logs b i ∘ u) := by
      filter_upwards [hu.continuousAt.eventually he,
        (hc.continuousAt.comp hu.continuousAt).eventually (isOpen_ne.eventually_mem hn)] with w hw hw'
      exact hw hw'
    refine ⟨?_, (hq.add hl.1).congr_of_eventuallyEq he'⟩
    change _ = minusDDC (H ∘ u) z 1
    rw [minusDDC_congr he']
    have ht := minusDDC_add hq hl.1
    rw [show minusDDC (A.logs b i ∘ u) z 1 = 0 from hl.2, add_zero] at ht
    exact ht.symm
  exact ⟨fun u z e hu => (hh u z e hu).1, fun u z e hu => (hh u z e hu).2⟩

section

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {D : Degeneration E X 1} {t : ℂ}
    {R : Resolution B Y D t} {A : Branches B R.π} {b : A.Index → ℝ}

theorem Bridge.weight (L : A.Bridge (A.perSheet b ∘ A.label)) (i : level R.π 0) :
    ∃ q, A.Weight b L.H i q := by
  let c := A.atCentre i
  let u := A.perSheet b (A.label (A.primary i))
  let v := A.perSheet b (A.label (A.alternate i))
  have hl : u * c.m = b (A.label (A.primary i)) := by
    unfold u perSheet
    rw [A.mult_eq, primary_cross]
    exact div_mul_cancel₀ _ (by exact_mod_cast c.pos.ne')
  have hr : v * c.n = if c.n = 0 then 0 else b (A.label (A.alternate i)) := by
    by_cases hn : c.n = 0
    · simp [hn]
    rw [ite_eq_right hn]
    unfold v perSheet
    rw [A.mult_eq, A.alternate_cross i hn]
    exact div_mul_cancel₀ _ (by exact_mod_cast hn)
  refine ⟨fun y => u * ell c.a + L.q i y,
    (SmoothNear.const _).add (L.data i).second, ?_⟩
  filter_upwards [(L.data i).constant _ rfl, (L.data i).eq,
    c.e.open_source.eventually_mem (A.chart_source i.property)] with y hy hy' hm he
  rw [hy' he, hy, c.log_eq hm he]
  change u * (ell c.a + c.m * ell (c.e y).1 + c.n * ell (c.e y).2) + L.q i y +
      (v - u) * c.n * ell (c.e y).2 = u * ell c.a + L.q i y +
      (b (A.label (A.primary i)) * ell (c.e y).1 +
      (if c.n = 0 then 0 else b (A.label (A.alternate i))) * ell (c.e y).2)
  rw [← hl, ← hr]
  ring

end
end Branches
end ArchimedeanHeightPairing
