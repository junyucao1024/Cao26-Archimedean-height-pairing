module

public import ArchimedeanHeightPairing.Curve.Integral
public import ArchimedeanHeightPairing.Surface.Differential
import Mathlib.Tactic

/-!
# Integrating forms and solving on one normalized component

The auxiliary metric disappears in the local expressions for both the
integral and the equation. In particular the potential on an exceptional
curve can be treated in exactly the same coordinates.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ContinuousAlternatingMap
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing.Curve

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Line M] [IsManifold 𝓘(ℂ, Line) ω M]

variable {F G : DiscForm M} (g : KahlerForm 1 M)

@[expose] def coefficient (F : DiscForm M) (x : M) :=
  F (chart x).symm (chart x x) / area g x (chart x x)

theorem coefficient_self (F : DiscForm M) (x : M) :
    area g x (chart x x) * coefficient g F x = F (chart x).symm (chart x x) :=
  mul_div_cancel₀ _ (area_pos g (target x)).ne'

theorem coefficient_change (h : ∀ x, DiscForm.RegularAt Line F x)
    {x : M} {w : ℂ} (hw : w ∈ (chart x).target) :
    area g x w * coefficient g F ((chart x).symm w) = F (chart x).symm w := by
  let y := (chart x).symm w
  let u := chart y ∘ (chart x).symm
  have hy : (chart x).symm w ∈ (chart y).source := source y
  have ht : u w ∈ (chart y).target := (chart y).map_source hy
  have he : (chart x).symm =ᶠ[𝓝 w] (chart y).symm ∘ u := by
    filter_upwards [((chart x).continuousAt_symm hw).eventually
      ((chart y).open_source.eventually_mem hy)] with v hv
    exact ((chart y).left_inv hv).symm
  rw [area_change g hw hy, mul_assoc, coefficient_self, (h y).congr rfl he,
    (h _).comp rfl (backward ht) (transition hw hy)]
  rfl

theorem coefficient_smooth (h : ∀ x, DiscForm.RegularAt Line F x) :
    Smooth 1 (coefficient g F) := by
  refine smooth_iff.mpr fun x => ?_
  have hs := (h _).smooth rfl (backward (target x))
  refine (hs.div (area_smooth g (target x)) (area_pos g (target x)).ne').congr_of_eventuallyEq ?_
  filter_upwards [(chart x).open_target.eventually_mem (target x)] with w hw
  exact (eq_div_iff (area_pos g hw).ne').mpr ((mul_comm _ _).trans (coefficient_change g h hw))

theorem coefficient_sub (F G : DiscForm M) :
    coefficient g (F - G) = coefficient g F - coefficient g G :=
  funext fun _ => sub_div _ _ _

theorem coefficient_dd {u : M → ℝ} (hu : Smooth 1 u) :
    coefficient g (DiscForm.dd u) = curvature g u := by
  funext x
  apply mul_left_cancel₀ (area_pos g (target x)).ne'
  rw [coefficient_self]
  exact trace_centre (potential_curvature g hu) x

theorem regular_dd {u : M → ℝ} (hu : Smooth 1 u) (x : M) :
    DiscForm.RegularAt Line (DiscForm.dd u) x :=
  (DiscForm.dd_smooth (B := Line) (Eventually.of_forall hu)).toRegularAt

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

@[expose] def degree (F : DiscForm M) := ∫ x, coefficient g F x ∂g.volume

theorem degree_sub (h : ∀ x, DiscForm.RegularAt Line F x)
    (h' : ∀ x, DiscForm.RegularAt Line G x) :
    degree g (F - G) = degree g F - degree g G := by
  rw [degree, coefficient_sub]
  exact integral_sub ((coefficient_smooth g h).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    ((coefficient_smooth g h').continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem degree_dd {u : M → ℝ} (hu : Smooth 1 u) : degree g (DiscForm.dd u) = 0 := by
  rw [degree, coefficient_dd g hu]
  exact (potential_curvature g hu).degree

theorem integral_local (h : ∀ x, DiscForm.RegularAt Line F x) (x : M)
    {U : Set ℂ} (ho : IsOpen U) (hs : U ⊆ (chart x).target)
    {f : M → ℝ} (hf : Continuous f) :
    (∫ y in (chart x).symm '' U, f y * coefficient g F y ∂g.volume) =
      ∫ z in U, f ((chart x).symm z) * F (chart x).symm z := by
  rw [chart_integral (f := fun y => f y * coefficient g F y) g x ho hs
    (hf.mul (coefficient_smooth g h).continuous)]
  refine setIntegral_congr_fun ho.measurableSet fun z hz => ?_
  exact (mul_left_comm _ _ _).trans (congrArg (_ * ·) (coefficient_change g h (hs hz)))

theorem solve [ConnectedSpace M] (h : ∀ x, DiscForm.RegularAt Line F x)
    (hz : degree g F = 0) :
    ∃ u : M → ℝ, Smooth 1 u ∧ ∀ x : M, ∀ w ∈ (chart x).target,
      minusDDC (u ∘ (chart x).symm) w 1 = F (chart x).symm w := by
  obtain ⟨u, hu, _⟩ := preferred_existsUnique (g := g) (coefficient_smooth g h) hz
  have he : coefficient g (DiscForm.dd u) = coefficient g F := by
    rw [coefficient_dd g hu.1.1]
    funext x
    rw [curvature, hu.1.2, mul_div_cancel_left₀ _ (neg_ne_zero.mpr (by positivity))]
  refine ⟨u, hu.1.1, fun x w hw => ?_⟩
  exact (coefficient_change g (regular_dd hu.1.1) hw).symm.trans
    ((congrArg (fun a => area g x w * a ((chart x).symm w)) he).trans
      (coefficient_change g h hw))

end ArchimedeanHeightPairing.Curve
