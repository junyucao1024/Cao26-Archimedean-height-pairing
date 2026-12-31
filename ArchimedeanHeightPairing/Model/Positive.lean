module

public import ArchimedeanHeightPairing.Model.Volume
public import ArchimedeanHeightPairing.FibreAnalysis.Normalization.Count
import ArchimedeanHeightPairing.LocalGeometry.Reduction.Analytic
import Mathlib.Tactic

/-!
# Positive area on each strict transform

A nonconstant map admits an immersed disc somewhere. The pulled-back
area density is nonnegative everywhere and strictly positive there.
The multiplicity is included in the area used to normalize the tests.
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

open ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
variable [IsManifold 𝓘(ℂ, E) ω X] {F : Set (Frame X)} {V : Frame X} {x : X}

open ArchimedeanHeightPairing.FibreAnalysis.Spectral
variable {R : Resolution B Y D 0} {A : Branches B R.π} {i : A.Index}
    [T2Space X] [T2Space Y]


namespace MetricForm

theorem somewhere_regular {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hz : f z = 0)
    (hn : ¬∀ᶠ y in 𝓝 z, f y = 0) : ∃ᶠ y in 𝓝 z, deriv f y ≠ 0 := by
  intro h
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and h)
  apply hn
  filter_upwards [ball_mem_nhds z hr] with w hw
  exact (isOpen_ball.is_const_of_deriv_eq_zero isPreconnected_ball
    (fun y hy => (hh hy).1.differentiableAt.differentiableWithinAt)
    (fun y hy => not_not.mp (hh hy).2) hw (mem_ball_self hr)).trans hz

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Line M] [IsManifold 𝓘(ℂ, Line) ω M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
    {f : M → X}

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
theorem some_disc (e : E ≃L[ℂ] Plane) (hf : ContMDiff 𝓘(ℂ, Line) 𝓘(ℂ, E) ω f)
    (hn : (range f).Nontrivial) (b : Background E F) (z : M) :
    ∃ w ∈ (Curve.chart z).target, 0 < form b.toLocalPotentials (f ∘ (Curve.chart z).symm) w := by
  obtain ⟨c⟩ := Curve.Target.exists_of_equiv e (f z)
  obtain ⟨Q, hq⟩ := Curve.nonconstant_coordinate hf hn z c
  let a := Curve.chart z z
  let p := f ∘ (Curve.chart z).symm
  let g := fun w => (Q.q (p w)).1
  have hp : p a = f z := congrArg f ((Curve.chart z).left_inv (Curve.source z))
  have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω p a := (hf _).comp _ (Curve.backward (Curve.target z))
  have hg : AnalyticAt ℂ g a :=
    (Q.hol.self_of_nhds.comp_of_eq ha hp).contDiffAt.fst.analyticAt
  have h0 : g a = 0 := congrArg Prod.fst ((congrArg Q.q hp).trans Q.zero)
  have ht : Tendsto p (𝓝 a) (𝓝 (f z)) := by rw [← hp]; exact ha.continuousAt.tendsto
  obtain ⟨w, hd, hm, hw, h'⟩ := ((somewhere_regular hg h0 hq).and_eventually
    (((Curve.chart z).open_target.eventually_mem (Curve.target z)).and
      (hg.eventually_analyticAt.and (ht.eventually Q.hol)))).exists
  obtain ⟨d, hs, he, hback⟩ := analytic_parameter hw hd
  have hh : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω p w := (hf _).comp _ (Curve.backward hm)
  obtain ⟨V, hv, hx⟩ := b.cover (p w)
  refine ⟨w, hm, ?_⟩
  rw [on_frame _ hh hv hx]
  apply half_pos
  let r := fun y => d.symm (Q.q y).1
  have hr : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω r (p w) :=
    hback.contDiffAt.contMDiffAt.comp (f := Prod.fst ∘ Q.q) (p w)
      (contDiffAt_fst.contMDiffAt.comp _ h')
  have hi : r ∘ p =ᶠ[𝓝 w] id := by
    filter_upwards [d.open_source.eventually_mem hs] with t h
    change d.symm (g t) = t
    rw [← he, d.left_inv h]
  exact b.positive_pull hh hr hi hv hx one_ne_zero

theorem positive_degree (e : E ≃L[ℂ] Plane) (hf : ContMDiff 𝓘(ℂ, Line) 𝓘(ℂ, E) ω f)
    (hn : (range f).Nontrivial) (b : Background E F) (g : KahlerForm 1 M) :
    0 < Curve.degree g (DiscForm.pull f (form b.toLocalPotentials)) := by
  let J := DiscForm.pull f (form b.toLocalPotentials)
  have hj (p : M) : DiscForm.RegularAt Line J p :=
    ((smooth b.toLocalPotentials _).pull (hf p)).toRegularAt
  have hc := (Curve.coefficient_smooth g hj).continuous
  obtain ⟨z⟩ := ‹ConnectedSpace M›.toNonempty
  obtain ⟨w, hw, he⟩ := some_disc e hf hn b z
  apply integral_pos_of_integrable_nonneg_ne_zero hc (Poisson.integrable g hc)
    (x := (Curve.chart z).symm w)
  · intro p
    exact div_nonneg (nonnegative b ((hf _).comp _ (Curve.backward (Curve.target p))))
      (Curve.area_pos g (Curve.target p)).le
  intro h
  change 0 < J (Curve.chart z).symm w at he
  rw [← Curve.coefficient_change g hj hw, h, mul_zero] at he
  exact lt_irrefl _ he

end MetricForm

namespace Branches

theorem Strict.positive (hi : A.Strict i) : 0 < A.deg R.area i :=
  MetricForm.positive_degree (D.coordinates.trans (ContinuousLinearEquiv.finTwoArrow ℂ ℂ))
    (A.curve_hol i) hi D.kahler (A.metric i)

variable (A)

@[expose] def componentArea (C : Irreducible D) :=
  (A.mult (A.strictTransform C) : ℝ) * A.deg R.area (A.strictTransform C)

theorem area_pos (C : Irreducible D) : 0 < A.componentArea C :=
  mul_pos (Nat.cast_pos.mpr (A.mult_pos _)) (A.strictTransform_strict C).positive

theorem count_reduced [SecondCountableTopology X] (h : Reduced D) :
    Central.count E D.π = Fintype.card (Irreducible D) := by
  rw [normalization_reduced D (fun _ h' => h ⟨_, h'⟩), Set.ncard_def]
  exact Nat.card_eq_fintype_card

end Branches
end ArchimedeanHeightPairing
