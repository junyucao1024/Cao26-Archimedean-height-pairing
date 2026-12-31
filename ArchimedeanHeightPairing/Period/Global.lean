module

public import ArchimedeanHeightPairing.Period.Covering
public import ArchimedeanHeightPairing.Period.Finite
public import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Tactic

/-!
# Global periods on the regular affine plane

A continuous choice of periods is holomorphic. A nonzero choice
never vanishes, and its normalized area is positive harmonic. Use
the harmonic conjugate on the plane and Liouville's theorem.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {s w z : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

open Betti

variable {C D : Patch F} {a b a' b' : ℝ}

namespace Symplectic

variable (S : Symplectic E X) [T2Space X]

variable {p : ℂ → ℂ} (hc : Continuous p) (hm : ∀ s, (s,p s) ∈ S.lattice F)
include hc hm

theorem constant_indices (hs : s ∈ C.U) :
    ∃ i : ℤ × ℤ, ∀ᶠ w in 𝓝 s, p w = S.basis C w i := by
  choose i hi using fun v : C.U => S.basis_exists v.property (hm v.val)
  have h := S.continuous_indices continuous_subtypeVal (hc.comp continuous_subtypeVal)
    (fun v => v.property) i hi
  let v : C.U := ⟨s,hs⟩
  refine ⟨i v,?_⟩
  have ho : IsOpen (Subtype.val '' (i ⁻¹' {i v})) :=
    C.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ ((isOpen_discrete _).preimage h)
  filter_upwards [ho.eventually_mem (show s ∈ _ from ⟨v,rfl,rfl⟩)] with w hw
  obtain ⟨u,hu,rfl⟩ := hw
  rw [← show i u = i v from hu,hi]

variable (hu : Full F)
include hu

theorem hol_global (s : ℂ) : AnalyticAt ℂ p s := by
  obtain ⟨C,hs⟩ := hu s
  obtain ⟨i,h⟩ := S.constant_indices hc hm hs
  exact (S.hol_basis hs i).congr (h.mono fun _ e => e.symm)

variable (hne : p 0 ≠ 0)
include hne

theorem global_ne (s : ℂ) : p s ≠ 0 := by
  intro he
  obtain ⟨C,hs⟩ := hu s
  obtain ⟨i,h⟩ := S.constant_indices hc hm hs
  have e : i = 0 := S.basis_injective hs
    (by rw [← h.self_of_nhds,he];simp [basis, point])
  have hh : p =ᶠ[𝓝 s] fun _ => (0:ℂ) := by
    filter_upwards [h] with w hw
    simp [hw,e,basis,point]
  have ha : AnalyticOnNhd ℂ p univ := fun w _ => S.hol_global hc hm hu w
  exact hne (ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    isPreconnected_univ (mem_univ s) hh (mem_univ 0))

open InnerProductSpace

theorem global_harmonic (A : Atlas P) :
    HarmonicOnNhd (fun s => A.area S s / ‖p s‖^2) univ := by
  intro s _
  obtain ⟨C,hs⟩ := hu s
  obtain ⟨i,he⟩ := S.constant_indices hc hm hs
  have hn : point (C.τ s) i.1 i.2 ≠ 0 := right_ne_zero_of_mul
    (show S.first C s * point (C.τ s) i.1 i.2 ≠ 0 from
      (he.self_of_nhds ▸ S.global_ne hc hm hu hne s : S.basis C s i ≠ 0))
  have hh := mobius_hol _ _ (C.analytic _ hs) hn
  apply (harmonicAt_congr_nhds _).2 hh.harmonicAt_im
  filter_upwards [he,C.isOpen.eventually_mem hs] with w hw h'
  have h₀ : ‖S.first C w‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (S.first_ne h'))
  simp only [A.local_area S h',hw,Function.comp_apply,mobius_im,covolume,basis,norm_mul,mul_pow]
  exact mul_div_mul_left _ _ h₀

omit hne hu hm hc in
theorem positive_harmonic {g : ℂ → ℝ} (hg : HarmonicOnNhd g univ) (h : ∀ s, 0 < g s)
    (s : ℂ) : g s = g 0 := by
  obtain ⟨f,ha,he⟩ := hg.exists_analyticOnNhd_univ_re_eq
  let u := fun z => Complex.exp (-f z)
  have hd : Differentiable ℂ u := Complex.differentiable_exp.comp
    (fun z => (ha z (mem_univ _)).neg.differentiableAt)
  have hm (z) : ‖u z‖ = Real.exp (-g z) := by
    simp only [u,Complex.norm_exp,Complex.neg_re,← he]
  have hb : Bornology.IsBounded (range u) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1,?_⟩
    rintro _ ⟨z,rfl⟩
    rw [hm,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (h _).le
  have e := congrArg norm (hd.apply_eq_apply_of_bounded hb s 0)
  rwa [hm,hm,Real.exp_eq_exp,neg_inj] at e

end Symplectic
end Elliptic
end ArchimedeanHeightPairing
