module

public import ArchimedeanHeightPairing.Strict.Transform
public import ArchimedeanHeightPairing.Asymptotic.Sectors
import ArchimedeanHeightPairing.FibreAnalysis.Central.Projection
import Mathlib.Tactic

/-!
# Transverse discs through ordinary points

At an ordinary point of a noncontracted component the order upstairs
is at least the order downstairs. For every transverse parameter
upstairs we can meet the inverse image of the transverse disc
downstairs. The latter assertion uses the one-variable maximum
principle and permits critical points on the component.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic

variable {R : Resolution B Y D 0} {A : Branches B R.π} {i j : A.Index} {x : X}

namespace Resolution

variable {c : Cross B R.π} {d : Cross E D.π}


structure Above (R : Resolution B Y D 0) (c : Cross B R.π) (d : Cross E D.π) : Prop where
  source : c.n = 0
  target : d.n = 0
  centre : R.f c.centre = d.centre
  varies : ¬∀ᶠ w in 𝓝 (0 : ℂ), R.f (c.left w) = d.centre

theorem zero_base (R : Resolution B Y D 0) (y : Y) : D.π (R.f y) = R.π y :=
  (sub_zero _).symm

namespace Above

variable (h : Above R c d)
include h

theorem order : d.m ≤ c.m := by
  have hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω (R.f ∘ c.right) 0 :=
    (R.hol _).comp 0 (c.right_hol c.zero)
  have h0 : (R.f ∘ c.right) 0 = d.centre := h.centre
  have hl := d.order_lower hp (by rw [h0]; exact d.mem) (by rw [h0, d.at_centre]; rfl)
  have he : D.π ∘ (R.f ∘ c.right) =ᶠ[𝓝 0] (fun _ => c.a) * (id : ℂ → ℂ) ^ c.m := by
    filter_upwards [c.right_near] with w hw
    change D.π (R.f (c.e.symm (w, 0))) = c.a * w ^ c.m
    rw [R.zero_base, c.formula _ hw, h.source, pow_zero, mul_one]
  rw [analyticOrderAt_congr he, analyticOrderAt_const_mul (analyticAt_id.pow _),
    ite_eq_right c.unit, analyticOrderAt_pow analyticAt_id, analyticOrderAt_id,
    nsmul_eq_mul, mul_one] at hl
  exact_mod_cast hl

theorem transverse {U : Set Y} (hu : U ∈ 𝓝 c.centre) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∃ y ∈ U, y ∈ c.e.source ∧ (c.e y).1 = w ∧
      R.f y ∈ d.e.source ∧ (d.e (R.f y)).2 = 0 := by
  let F := fun p : Plane => (d.e (R.f (c.e.symm p))).2
  have hf : AnalyticAt ℂ F (0, 0) := by
    have ha := (d.chart d.mem).comp_of_eq ((R.hol _).comp _ (c.param c.zero)) h.centre
    exact ha.contDiffAt.snd.analyticAt
  have hz : F (0, 0) = 0 := by
    change (d.e (R.f c.centre)).2 = 0
    rw [h.centre, d.at_centre]
    rfl
  have ht : Tendsto (R.f ∘ c.e.symm) (𝓝 (0 : Plane)) (𝓝 d.centre) := by
    rw [← h.centre]
    exact (R.hol _).continuousAt.tendsto.comp (c.param c.zero).continuousAt.tendsto
  have hn : ¬∀ᶠ z in 𝓝 (0 : ℂ), F (0, z) = 0 := by
    intro he
    apply h.varies
    have hl : Tendsto (R.f ∘ c.left) (𝓝 0) (𝓝 d.centre) := by
      rw [← h.centre]
      exact (R.hol _).continuousAt.tendsto.comp (c.left_hol c.zero).continuousAt.tendsto
    filter_upwards [he, c.left_near, hl.eventually d.source] with w hw hw' hd
    have hh := (d.central hd).mp ((R.zero_base _).trans (c.left_base hw'))
    exact d.e.injOn hd d.mem ((Prod.ext (hh.resolve_right fun h' => h'.2 h.target) hw).trans
      d.at_centre.symm)
  have hs : ∀ᶠ p in 𝓝 (0 : Plane), p ∈ c.e.target ∧ c.e.symm p ∈ U ∧
      R.f (c.e.symm p) ∈ d.e.source :=
    c.target.and (((c.param c.zero).continuousAt.eventually hu).and (ht.eventually d.source))
  filter_upwards [project_zero hf hz hn hs] with w hw
  obtain ⟨v, ⟨hm, hu', hv⟩, he⟩ := hw
  exact ⟨_, hu', c.e.map_target hm, congrArg Prod.fst (c.e.right_inv hm), hv, he⟩

theorem sheets {U : Set Y} (hu : U ∈ 𝓝 c.centre) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ b ∈ c.roots, ∃ y ∈ U, y ∈ c.e.source ∧
      (c.e y).1 = c.sheet s true b 0 ∧ R.f y ∈ d.e.source ∧ (d.e (R.f y)).2 = 0 := by
  obtain ⟨r, hr, ht⟩ := Metric.mem_nhds_iff.mp (h.transverse hu)
  filter_upwards [self_mem_nhdsWithin, c.scale_rapid.tendsto.eventually (gt_mem_nhds hr)]
    with s hs hs' b hb
  have h0 : (0 : ℂ) ∈ c.domain r false s true :=
    ⟨⟨mem_ball_self hr, by simp [Cross.side]⟩, Or.inl h.source⟩
  exact ht (mem_ball_zero_iff.mpr ((c.x_le hs hb h0).trans_lt hs'))

end Above
end Resolution
end ArchimedeanHeightPairing
