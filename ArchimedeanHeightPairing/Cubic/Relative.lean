module

public import ArchimedeanHeightPairing.Cubic.Fibre
public import ArchimedeanHeightPairing.Tate.LocalInjectivity
import Mathlib.Tactic

/-!
# Joint holomorphy of the projective parametrization on the whole punctured plane
-/

public section
noncomputable section

open Set Filter Metric TauCeti WeierstrassCurve
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Cubic

variable {n k : ℕ} {s q t z w u v d : ℂ}

open scoped LinearAlgebra.Projectivization

variable {W : WeierstrassCurve ℂ}


open ArchimedeanHeightPairing.NonHolder.Core

structure Suitable (n : ℕ) (s q d : ℂ) : Prop where
  matching : Match (model n s) q d
  small : ‖q‖ < 1
  atZero : q = 0 → s = 0 ∧ d = 1 ∧ 1 ≤ n

theorem Marked.suitable (M : Marked n) (hs : s ∈ openDisk M.ε) :
    Suitable n s (M.Q s) (M.D s) := by
  refine ⟨M.equation _ hs,M.small hs,fun h => ?_⟩
  have he : s = 0 := by_contra fun hn => M.nonzero ⟨hs,hn⟩ h
  exact ⟨he,he.symm ▸ M.scale,M.positive⟩

/-- The choice of individual fibre equivalences has no effect on the
map. On an open band the series forces the values, and deck translates
of those bands cover the remaining points. -/
@[expose] def uniform (n : ℕ) (s q d : ℂ) : ℂ → P2 :=
  if h : q ≠ 0 ∧ Nonempty (Param (model n s) q d) then
    (Classical.choice h.2).image
  else fun z => line (triple 1 d q z)

namespace Suitable

variable (h : Suitable n s q d)

include h

theorem regular (hq : q ≠ 0) :
    ∃ R : Param (model n s) q d, uniform n s q d = R.image := by
  have hu := Param.exists_of_match h.matching rfl rfl hq h.small
  exact ⟨Classical.choice hu,by simp [uniform,hq,hu]⟩

theorem center (hq : q = 0) : uniform n s q d = central := by
  obtain ⟨rfl,rfl,_⟩ := h.atZero hq
  subst q
  simp [uniform]
  rfl

theorem band (hb : Band q z) :
    uniform n s q d z = line (triple 1 d q z) := by
  by_cases hq : q = 0
  · simp [uniform,hq]
  obtain ⟨R,he⟩ := h.regular hq
  rw [he]
  exact R.represents h.matching.nz hb

theorem smooth (hz : z ≠ 0) : Smooth (model n s) (uniform n s q d z) := by
  by_cases hq : q = 0
  · rw [h.center hq,(h.atZero hq).1]
    exact central_smooth (h.atZero hq).2.2 hz
  obtain ⟨R,he⟩ := h.regular hq
  rw [he]
  exact point_smooth _

theorem injective (hz : z ≠ 0) : ∃ U ∈ 𝓝 z, InjOn (uniform n s q d) U := by
  by_cases hq : q = 0
  · rw [h.center hq]
    exact ⟨{w | w ≠ 0},isOpen_ne.mem_nhds hz,fun _ hu _ hv => central_injective hu hv⟩
  obtain ⟨R,he⟩ := h.regular hq
  rw [he]
  exact Tate.local_inj hq h.small hz fun _ _ hu hv => (R.periods hu hv).mp

theorem action (hq : q ≠ 0) (hz : z ≠ 0) (k : ℤ) :
    uniform n s q d (q ^ k * z) = uniform n s q d z := by
  obtain ⟨R,he⟩ := h.regular hq
  rw [he,Param.image,Param.image,R.deck_action hq hz]

end Suitable

section Analytic

variable {Q D : ℂ → ℂ}

@[expose] def relative (n : ℕ) (Q D : ℂ → ℂ) (x : Plane) :=
  uniform n x.1 (Q x.1) (D x.1) x.2

theorem analytic_triple {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {q d z : Y → ℂ} {y : Y} (hq : AnalyticAt ℂ q y) (hd : AnalyticAt ℂ d y)
    (hz : AnalyticAt ℂ z y) (hb : Band (q y) (z y)) :
    AnalyticAt ℂ (fun x => triple 1 (d x) (q x) (z x)) y := by
  have ha := hb.analytic_xyz.comp₂ hq hz
  have hi (i : Fin 3) := analyticAt_pi_iff.mp ha i
  have hc : AnalyticAt ℂ (fun x => shift 1 (d x)) y :=
    ((hd.pow 2).sub analyticAt_const).div analyticAt_const (by norm_num)
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact ((hd.pow 2).mul (hi 0)).add (hc.mul (hi 2))
  · exact (((hd.pow 3).mul (hi 1)).add (((hd.pow 2).mul
      ((hd.sub analyticAt_const).div analyticAt_const (by norm_num))).mul (hi 0))).add
      ((((analyticAt_const.mul hc).neg).div analyticAt_const (by norm_num)).mul (hi 2))
  · exact hi 2

theorem hol_band (ha : AnalyticAt ℂ Q s) (hd : AnalyticAt ℂ D s)
    (h : ∀ᶠ s in 𝓝 s, Suitable n s (Q s) (D s)) (hb : Band (Q s) z) :
    ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Fin 2 → ℂ) ω (relative n Q D) (s,z) := by
  have hq := ha.comp (f := Prod.fst) (x := (s,z)) analyticAt_fst
  have hu := hd.comp (f := Prod.fst) (x := (s,z)) analyticAt_fst
  have hz : AnalyticAt ℂ (fun y : Plane => y.2) (s,z) := analyticAt_snd
  refine Projectivization.contMDiffAt_of_eventually_eq_mk
    (analytic_triple hq hu hz hb).contDiffAt.contMDiffAt ?_
  filter_upwards [(continuous_fst.continuousAt (x := (s,z))).eventually h,
    (hq.prod hz).continuousAt.eventually (Band.opened.eventually_mem hb)] with y hy hm
  have hn := triple_ne 1 (Q y.1) y.2 hy.matching.nz
  exact ⟨hn,(hy.band hm).trans (line_mk hn)⟩

theorem hol_relative (ha : AnalyticAt ℂ Q s) (hd : AnalyticAt ℂ D s)
    (h : ∀ᶠ s in 𝓝 s, Suitable n s (Q s) (D s)) (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Fin 2 → ℂ) ω (relative n Q D) (s,z) := by
  by_cases hq : Q s = 0
  · exact hol_band ha hd h (by rw [hq]; exact Band.center hz)
  obtain ⟨k,hk⟩ := Band.rep hq h.self_of_nhds.small hz
  let g : Plane → Plane := fun y => (y.1,Q y.1 ^ k * y.2)
  have hg : AnalyticAt ℂ g (s,z) := analyticAt_fst.prod
    (((ha.zpow hq).comp (f := Prod.fst) (x := (s,z)) analyticAt_fst).mul analyticAt_snd)
  refine ((hol_band ha hd h hk).comp (f := g) (s,z) hg.contDiffAt.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.continuousAt (x := (s,z))).eventually
    (h.and (ha.continuousAt.eventually_ne hq)),(continuous_snd.continuousAt (x := (s,z))).eventually_ne hz]
    with y hy hy'
  exact (hy.1.action hy.2 hy' k).symm

end Analytic

end ArchimedeanHeightPairing.Cubic
