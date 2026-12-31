module

public import ArchimedeanHeightPairing.AppendixA.Gluing
public import ArchimedeanHeightPairing.Intrinsic.Integrals
import Mathlib.Tactic

/-!
# The log norm of the canonical section on the original surface
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.AppendixA

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic ArchimedeanHeightPairing.LocalGeometry.Reduction Resolution

variable {D : Degeneration E X 1} {C : Irreducible D} {H : X → ℝ}

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y]
    [ChartedSpace B Y] [IsManifold 𝓘(ℂ,B) ω Y] {R : Resolution B Y D 0}
    {A : Branches B R.π}


/-- Local Cartier equations for a component of multiplicity m. Here g
defines C, d defines the complementary divisor, and w is the smooth
metric term in the logarithm of the squared norm. -/
@[expose] def Section (D : Degeneration E X 1) (C : Irreducible D) (m : ℕ) (H : X → ℝ) : Prop :=
  ∀ x, D.π x = 0 → ∃ (g d : X → ℂ) (w : X → ℝ),
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω g x ∧ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω d x ∧
    (∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ w y) ∧
    ∀ᶠ y in 𝓝 x, D.π y = g y ^ m * d y ∧ (g y = 0 ↔ y ∈ C.val) ∧
      (d y = 0 ↔ y ∈ Irreducible.others C) ∧ (D.π y ≠ 0 → H y = ell (g y) + w y)

variable {m : ℕ}

theorem Section.model (h : Section D C m H) (hm : 0 < m) (c : Cross B R.π) :
    Nonempty (Model c (H ∘ R.f)) := by
  obtain ⟨g,d,w,hg,hd,hw,he⟩ := h _ (R.central.mp c.base_centre)
  let p : Plane → X := R.f ∘ c.e.symm
  have hp : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω p 0 :=
    (R.hol _).comp _ (c.param c.zero)
  have hg' : AnalyticAt ℂ (g ∘ p) 0 :=
    (hg.comp (f := p) 0 hp).contDiffAt.analyticAt
  have hd' : AnalyticAt ℂ (d ∘ p) 0 :=
    (hd.comp (f := p) 0 hp).contDiffAt.analyticAt
  have hb : ∀ᶠ z in 𝓝 (0:Plane), (g ∘ p) z * (((g ∘ p) ^ (m-1)) * (d ∘ p)) z =
      c.a * z.1 ^ c.m * z.2 ^ c.n := by
    filter_upwards [hp.continuousAt.eventually he,c.target] with z hz ht
    rw [← c.formula z ht,Resolution.π,sub_zero]
    change g (p z) * (g (p z) ^ (m-1) * d (p z)) = D.π (p z)
    rw [hz.1,← mul_assoc,← pow_succ',Nat.sub_add_cancel hm]
  obtain ⟨i,j,u,_,hj,hu,hn,heq⟩ := monomial c.unit hg' ((hg'.pow _).mul hd') hb
  have hq : SmoothNear Plane (ell ∘ u) 0 := by
    filter_upwards [hu.eventually_analyticAt,
      hu.continuousAt.eventually (isOpen_ne.eventually_mem hn)] with z hz hn'
    exact (ell_smooth hn').contMDiffAt.comp z (hol_smooth hz.contDiffAt.contMDiffAt)
  have hq' : SmoothNear Plane (ell ∘ u) (c.e c.centre) := by rwa [c.at_centre]
  have hw' : SmoothNear E w (R.f c.centre) := hw
  refine ⟨⟨i,j,fun h' => Nat.eq_zero_of_le_zero (h' ▸ hj),
    fun y => ell (u (c.e y)) + w (R.f y),
    (hq'.compose (c.chart c.mem)).add (hw'.compose (R.hol _)),?_⟩⟩
  have ht : Tendsto c.e (𝓝 c.centre) (𝓝 0) := by
    simpa only [c.at_centre] using (c.chart c.mem).continuousAt.tendsto
  filter_upwards [ht.eventually heq, ht.eventually
    (hu.continuousAt.eventually (isOpen_ne.eventually_mem hn)),
    (R.hol c.centre).continuousAt.eventually he,c.source] with y hy hy' he' hm' hny
  have heg : g (R.f y) = u (c.e y) * (c.e y).1 ^ i * (c.e y).2 ^ j := by
    simpa only [Function.comp_apply,p,c.e.left_inv hm'] using hy
  have hv : (c.e y).2 ^ j ≠ 0 := by
    by_cases hzero : c.n = 0
    · simp [Nat.eq_zero_of_le_zero (hzero ▸ hj)]
    exact pow_ne_zero _ (c.snd_ne hm' hzero hny)
  have hh := pow_ne_zero i (c.fst_ne hm' hny)
  rw [Function.comp_apply,he'.2.2.2 (mt R.central.mpr hny),heg,
    ell_mul (mul_ne_zero hy' hh) hv,ell_mul hy' hh,ell_pow,ell_pow]
  ring

end ArchimedeanHeightPairing.AppendixA
