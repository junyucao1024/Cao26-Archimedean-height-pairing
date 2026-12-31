module

public import ArchimedeanHeightPairing.Cubic.Regular
import Mathlib.Tactic

/-!
# Uniformization after resolving the Weierstrass surface
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Cubic

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]

open TopologicalSpace

open Elliptic ArchimedeanHeightPairing.NonHolder.Core
variable {F : Surface E M} {P : Over E F.π} {n : ℕ} {s z : ℂ} {Q D : ℂ → ℂ}


/-- The inverse of the resolution over the fibrewise smooth locus.
All the conditions are on the original cubic or its resolution map. -/
structure Lifting (F : Surface E M) (n : ℕ) where
  order : n = 1 ∨ n = 2
  lift : ℂ → P2 → M
  base : ∀ s p, Smooth (model n s) p → F.π (lift s p) = (s : Base)
  inj : ∀ s, InjOn (lift s) {p | Smooth (model n s) p}
  onto : ∀ s, (model n s).IsElliptic → ∀ x, F.π x = (s : Base) →
    ∃ p, On (model n s) p ∧ lift s p = x
  good : ∀ s ∈ locus F, (model n s).IsElliptic
  hol : ∀ (f : Plane → P2) (y : Plane),
    ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Fin 2 → ℂ) ω f y →
    (∀ᶠ w in 𝓝 y, Smooth (model n w.1) (f w)) →
    ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω (fun x => lift x.1 (f x)) y

namespace Lifting

variable (L : Lifting F n)

@[expose] def chart (Q D : ℂ → ℂ) (x : Plane) : M :=
  L.lift x.1 (relative n Q D x)

/-- Translation by the indicated section, phrased on ordinary smooth cubics. -/
@[expose] def Translation (P : Over E F.π) : Prop :=
  ∀ s, (model n s).IsElliptic → ∀ a b : (model n s).toAffine.Point,
    point b = pair 2 (-4 + s ^ 6) → P.e (L.lift s (point a)) = L.lift s (point (b + a))

theorem Suitable.elliptic (h : Suitable n s z (D s)) (hz : z ≠ 0) :
    (model n s).IsElliptic := by
  have hv := (TauCeti.isElliptic_complexTateCurve hz h.small).isUnit
  rw [← h.matching.curve rfl rfl,WeierstrassCurve.variableChange_Δ] at hv
  exact ⟨isUnit_of_mul_isUnit_right hv⟩

theorem localIso (hq : AnalyticAt ℂ Q s) (hd : AnalyticAt ℂ D s)
    (h : ∀ᶠ t in 𝓝 s, Suitable n t (Q t) (D t)) (hz : z ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω (L.chart Q D) (s,z) := by
  have hu : ∀ᶠ w in 𝓝 (s,z), Smooth (model n w.1) (relative n Q D w) := by
    filter_upwards [(continuous_fst.continuousAt (x := (s,z))).eventually h,
      (continuous_snd.continuousAt (x := (s,z))).eventually_ne hz] with w hw hw'
    exact hw.smooth hw'
  refine Tate.relative_chart F (L.hol _ _ (hol_relative hq hd h hz) hu)
    (hu.mono fun _ hw => L.base _ _ hw) ?_
  obtain ⟨U,hU,hI⟩ := h.self_of_nhds.injective hz
  refine ⟨U ∩ {w | w ≠ 0},inter_mem hU (isOpen_ne.mem_nhds hz),?_⟩
  intro a ha b hb he
  exact hI ha.1 hb.1 (L.inj s (h.self_of_nhds.smooth ha.2) (h.self_of_nhds.smooth hb.2) he)

theorem quotientAt (hq : AnalyticAt ℂ Q s) (hd : AnalyticAt ℂ D s)
    (h : ∀ᶠ t in 𝓝 s, Suitable n t (Q t) (D t)) (hn : Q s ≠ 0) :
    Tate.QuotientAt F (L.chart Q D) s (Q s) := by
  have hs := h.self_of_nhds
  have he := Suitable.elliptic (D := D) hs hn
  obtain ⟨R,hR⟩ := hs.regular hn
  refine ⟨hs.small,fun _ hz => L.base _ _ (hs.smooth hz),
    fun _ hz => L.localIso hq hd h hz,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,hpx⟩ := L.onto s he x hx
    obtain ⟨w,hw,hw'⟩ := R.surj hp
    exact ⟨w,hw,(congrArg (L.lift s) ((congrFun hR w).trans hw')).trans hpx⟩
  intro a b ha hb
  have hi := L.inj s
  exact (show L.chart Q D (s,a) = L.chart Q D (s,b) ↔
    uniform n s (Q s) (D s) a = uniform n s (Q s) (D s) b from
      ⟨fun h => hi (hs.smooth ha) (hs.smooth hb) h,congrArg (L.lift s)⟩).trans
    (by rw [hR]; exact R.periods ha hb)

include L in
theorem uniformized : Uniformized F := by
  intro s hs
  obtain ⟨Q,D,hq,hd,hn,he⟩ := regular_model (L.good s hs)
  obtain ⟨C,hC,_⟩ := Tate.patch_near (p := L.chart Q D) hs hq hn (by
    filter_upwards [hq.eventually_analyticAt,hd.eventually_analyticAt,
      hq.continuousAt.eventually_ne hn,he.eventually_nhds] with w hw hw' hn' hg
    exact L.quotientAt hw hw' hg hn')
  exact ⟨C,hC⟩

variable (T : Marked n)

def cusp : Tate.Cusp F n T.ε T.ψ where
  order := T.positive
  pos := T.pos
  unit := T.unit
  small := fun _ hs => T.small hs.1
  p := L.chart T.Q T.D
  base := fun _ hs _ hz => L.base _ _ ((T.suitable hs).smooth hz)
  localIso := fun _ hs _ hz => L.localIso (T.parameter hs) (T.analytic _ hs)
    ((isOpen_ball.eventually_mem hs).mono fun _ hw => T.suitable hw) hz
  onto := fun _ hs => (L.quotientAt (T.parameter hs.1) (T.analytic _ hs.1)
    ((isOpen_ball.eventually_mem hs.1).mono fun _ hw => T.suitable hw) (T.nonzero hs)).onto
  deck := fun _ hs => (L.quotientAt (T.parameter hs.1) (T.analytic _ hs.1)
    ((isOpen_ball.eventually_mem hs.1).mono fun _ hw => T.suitable hw) (T.nonzero hs)).deck

theorem cusp_apply (s z : ℂ) :
    (L.cusp T).p (s,z) = L.lift s (uniform n s (T.Q s) (T.D s) z) := by rfl

theorem action (hP : L.Translation P) (hs : s ∈ puncturedDisk T.ε) (hz : z ≠ 0) :
    P.e ((L.cusp T).p (s,z)) = (L.cusp T).p (s,T.μ s * z) := by
  obtain ⟨R,hR⟩ := (T.suitable hs.1).regular (T.nonzero hs)
  obtain ⟨hb,hu,hx,hy⟩ := T.sectionData _ hs.1
  have he : point (R.p (T.μ s)) = pair 2 (-4 + s^6) := by
    change R.image _ = _
    rw [R.represents (T.equation _ hs.1).nz hb,triple_pair _ _ _ hu]
    exact pair_inj.mpr ⟨hx,hy⟩
  change P.e (L.lift s (uniform n s (T.Q s) (T.D s) z)) =
    L.lift s (uniform n s (T.Q s) (T.D s) (T.μ s * z))
  rw [hR,Param.image,Param.image,hP s (T.regular hs) _ _ he,R.mul _ _ hb.nz hz]

theorem motion (hP : L.Translation P) :
    ∃ δ : ℝ, δ ≤ T.ε ∧ SemiFlat.Motion P n 1 δ T.μ T.ψ :=
  (L.cusp T).motion T.multiplier (.inl T.origin) (fun _ hs _ hz => L.action T hP hs hz)

end Lifting
end ArchimedeanHeightPairing.Cubic
