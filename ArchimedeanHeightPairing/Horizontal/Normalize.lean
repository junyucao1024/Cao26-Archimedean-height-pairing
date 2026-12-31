module

public import ArchimedeanHeightPairing.Horizontal.Center
import ArchimedeanHeightPairing.LocalGeometry.Reduction.Analytic
import Mathlib.Tactic

/-!
# Absorbing a unit while preserving a second divisor

The analytic inverse function theorem is applied to (x,y) ↦ (v x,y).
Here v is a nonvanishing m-th root of the unit in the base equation.
The unit of the other monomial is divided by the appropriate power
of v. This refines `ArchimedeanHeightPairing.LocalGeometry.Reduction.absorb_analytic_unit`.
-/

public section
noncomputable section

open Manifold Set Filter TopologicalSpace IsManifold ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Horizontal

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E}

variable {m n a b : ℕ}

theorem absorb {t g : Plane → ℂ} (hm : 0 < m)
    (ht : Monomial t m n) (hg : Monomial g a b) :
    ∃ d : OpenPartialHomeomorph Plane Plane, (0 : Plane) ∈ d.source ∧ d 0 = 0 ∧
      AnalyticAt ℂ (d : Plane → Plane) 0 ∧ AnalyticAt ℂ (d.symm : Plane → Plane) 0 ∧
      (∀ᶠ z in 𝓝 (0 : Plane), t (d z) = z.1 ^ m * z.2 ^ n) ∧
      Monomial (g ∘ d) a b := by
  obtain ⟨u, hu, hu0, ht⟩ := ht
  obtain ⟨w, hw, hw0, hg⟩ := hg
  obtain ⟨v, hv, hv0, he⟩ := analytic_root hu hu0 hm
  let h : Plane → Plane := fun z => (v z * z.1, z.2)
  have hh : AnalyticAt ℂ h 0 := (hv.fun_mul analyticAt_fst).prod analyticAt_snd
  let i := (ContinuousLinearEquiv.unitsEquivAut ℂ (.mk0 (v 0) hv0)).prodCongr
    (ContinuousLinearEquiv.refl ℂ ℂ)
  have hD : HasStrictFDerivAt h i.toContinuousLinearMap 0 := by
    apply ((hv.hasStrictFDerivAt.mul hasStrictFDerivAt_fst).prodMk
      hasStrictFDerivAt_snd).congr_fderiv
    refine ContinuousLinearMap.ext fun z => Prod.ext ?_ rfl
    simp [i, mul_comm]
  let e := hD.toOpenPartialHomeomorph _
  have hx : 0 ∈ e.source := hD.mem_toOpenPartialHomeomorph_source
  have heq : (e : Plane → Plane) = h := rfl
  have he0 : e 0 = 0 := by simp [heq, h]
  have he' : 0 ∈ e.target := he0 ▸ e.map_source hx
  have hi := e.analyticAt_symm' hx hh hD.hasFDerivAt.fderiv
  rw [he0] at hi
  have hi0 : e.symm 0 = 0 := by simpa only [he0] using e.left_inv hx
  have hT : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa only [hi0] using hi.continuousAt.tendsto
  refine ⟨e.symm, he', hi0, hi, hh, ?_, (fun z => w (e.symm z) / v (e.symm z) ^ a), ?_, ?_, ?_⟩
  · have hform : ∀ᶠ z in 𝓝 (0 : Plane), t z = (e z).1 ^ m * (e z).2 ^ n := by
      filter_upwards [ht, he] with z hz hz'
      simp only [heq, h, mul_pow, hz', hz]
    filter_upwards [hT.eventually hform, e.open_target.eventually_mem he'] with z hz hz'
    rw [hz, e.right_inv hz']
  · exact (hw.comp_of_eq hi hi0).div ((hv.comp_of_eq hi hi0).pow a)
      (by simpa [hi0] using pow_ne_zero a hv0)
  · dsimp only
    rw [hi0]
    exact div_ne_zero hw0 (pow_ne_zero _ hv0)
  · have hform : ∀ᶠ z in 𝓝 (0 : Plane),
        g z = (w z / v z ^ a) * (e z).1 ^ a * (e z).2 ^ b := by
      filter_upwards [hg, hv.continuousAt.eventually_ne hv0] with z hz hv'
      simp only [heq, h, mul_pow, hz]
      field_simp
    filter_upwards [hT.eventually hform, e.open_target.eventually_mem he'] with z hz hz'
    rw [Function.comp_apply, hz, e.right_inv hz']

theorem normalized {x : M} {t g : M → ℂ} {q : OpenPartialHomeomorph Plane M}
    (hq : Parametrization x q) (hm : 0 < m)
    (ht : Monomial (t ∘ q) m n) (hg : Monomial (g ∘ q) a b) :
    ∃ c : Cross E t, c.centre = x ∧ Monomial (g ∘ c.e.symm) a b := by
  obtain ⟨d, hd, hd0, hA, hB, ht', hg'⟩ := absorb hm ht hg
  let f := d.trans q
  have h0 : (0 : Plane) ∈ f.source := ⟨hd, show d 0 ∈ q.source by rw [hd0]; exact hq.source⟩
  have hh : ∀ᶠ z in 𝓝 (0 : Plane),
      ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω f z ∧
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Plane) ω f.symm (f z) ∧
      t (f z) = 1 * z.1 ^ m * z.2 ^ n := by
    have hT : Tendsto d (𝓝 0) (𝓝 0) := by simpa only [hd0] using hA.continuousAt.tendsto
    filter_upwards [hA.eventually_analyticAt, hT.eventually hB.eventually_analyticAt,
      f.open_source.eventually_mem h0, ht'] with z ha hb hz he
    refine ⟨(hq.hol _ hz.2).comp z ha.contDiffAt.contMDiffAt, ?_, by rw [one_mul]; exact he⟩
    exact hb.contDiffAt.contMDiffAt.comp_of_eq (hq.inv _ (q.map_source hz.2)) (q.left_inv hz.2)
  obtain ⟨U, hU, ho, hu⟩ := eventually_nhds_iff.mp hh
  let p := f.restrOpen U ho
  have hp : 0 ∈ p.source := ⟨h0, hu⟩
  have h1 : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Plane) ω p.symm p.target := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := p.surjOn hy
    exact (hU z hz.2).2.1.contMDiffWithinAt
  let c : Cross E t := ⟨p.symm, hp, h1, fun z hz => (hU z hz.2).1.contMDiffWithinAt,
    1, m, n, one_ne_zero, hm, fun z hz => (hU z hz.2).2.2⟩
  refine ⟨c, ?_, hg'⟩
  change q (d 0) = x
  rw [hd0, hq.centre]

end ArchimedeanHeightPairing.Horizontal
