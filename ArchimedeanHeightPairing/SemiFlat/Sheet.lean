module

public import ArchimedeanHeightPairing.SemiFlat.Coordinates
public import ArchimedeanHeightPairing.SemiFlat.Degrees
import Mathlib.Tactic

/-!
# Area on a split elliptic fibre
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.SemiFlat

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace

open Elliptic Elliptic.Components ArchimedeanHeightPairing.LocalGeometry.Reduction

variable {F : Surface E X} {P : Over E F.π} {Ω α β : Form E X} {b : Base} {c : F.Chart b}
    {s z : ℂ} {C : Patch F} {t : ℂ → ℂ} {f : X → ℝ}


variable [CompactSpace X] {u : ℂ}

/-- An affine base parameter and its coordinate in a degeneration chart. -/
structure Match (C : Patch F) (c : F.Chart b) (s u : ℂ) : Prop where
  mem : s ∈ C.U
  good : u ≠ 0
  small : ‖u‖ < 1
  eq : c.x u = (s : Base)

namespace Match

variable (h : Match C c s u)

include h

omit [IsManifold 𝓘(ℂ,E) ω X] [CompactSpace X] in
theorem base (z : ℂ) : F.π (C.p (s,z)) = c.x u := (C.base _ h.mem z).trans h.eq.symm

@[expose] def lift (z : ℂ) : level c.family.π u :=
  ⟨⟨C.p (s,z),show F.π (C.p (s,z)) ∈ c.U by rw [h.base]; exact c.mem _ h.small⟩,
    show c.z (F.π (C.p (s,z))) = u by rw [h.base,c.right _ h.small]⟩

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem disc (z : ℂ) : Disc E h.lift z := by
  have ha : ContDiffAt ℂ ω (fun w : ℂ => (s,w)) z := contDiffAt_const.prodMk contDiffAt_id
  obtain ⟨r,hr,he,_⟩ := C.localInverse _ h.mem z
  refine ⟨Overlap.hol_subtype.mpr ((C.hol _ h.mem z).comp (f := fun w => (s,w)) z
    ha.contMDiffAt),Prod.snd ∘ r ∘ Subtype.val,?_,?_⟩
  · exact contDiffAt_snd.contMDiffAt.comp _ (hr.comp (f := (Subtype.val : c.region → X)) (h.lift z).val (contMDiff_subtypeVal _))
  filter_upwards [ha.continuousAt.eventually he] with w hw
  exact congrArg Prod.snd hw

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem bijective : BijOn h.lift (lin (C.τ s) '' tile) univ := by
  have hp := C.upper s h.mem
  refine ⟨mapsTo_univ _ _,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    have ha := congrArg (fun x : level c.family.π u => x.val.val) he
    obtain ⟨m,n,e⟩ := (C.periods s h.mem _ _).mp ha
    exact congrArg _ (unique hp hz hw e)
  · intro x _
    obtain ⟨w,hw⟩ := C.onto s h.mem x.val.val ((c.map_base x).trans h.eq)
    obtain ⟨z,hz,m,n,he⟩ := fundamental hp w
    exact ⟨_,mem_image_of_mem _ hz,Subtype.ext (Subtype.ext
      (((C.periods _ h.mem _ _).mpr ⟨m,n,he⟩).symm.trans hw))⟩

theorem vertical (Ω : Form E X) (z : ℂ) :
    (c.restrict Ω).pull (Subtype.val ∘ h.lift) z 1 = C.vertical Ω s z := by
  have ha : ContDiffAt ℂ ω (fun w : ℂ => (s,w)) z := contDiffAt_const.prodMk contDiffAt_id
  rw [Fibration.Chart.restrict,Form.pullback_apply _ _ (h.disc z).1]
  change Ω.pull (C.p ∘ fun w => (s,w)) z 1 = _
  rw [Ω.pull_comp ha (C.hol _ h.mem z),fderiv_apply_one_eq_deriv,
    ((hasDerivAt_const z s).prodMk (hasDerivAt_id' z)).deriv]
  rfl

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem integral (G : MetricFibre c.family u) (Ω : Form E X)
    {a g : level c.family.π u → ℝ} (ha : IsDensity (c.restrict Ω) c.family u a)
    (hg : Continuous g) :
    (∫ y, g y * a y ∂G.volume) = (C.τ s).im *
      mean (fun w => g (h.lift (lin (C.τ s) w)) * C.vertical Ω s (lin (C.τ s) w)) := by
  let := G.atlas
  let := G.manifold
  let τ := C.τ s
  have hp := C.upper s h.mem
  have hm := tile_measurable
  have hk := ((ZSpan.fundamentalDomain_isBounded Complex.basisOneI).isCompact_closure).image
    (lin τ).continuous
  have hi := (lin τ).continuous.measurableEmbedding (lin_injective hp)
  have he := Tate.integrate G hk (hi.measurableSet_image.mpr hm)
    (image_mono (show tile ⊆ closure tile from subset_closure)) (fun _ _ => h.disc _)
    h.bijective.injOn (hg.mul (ha.smooth G).continuous)
    (g := fun z => g (h.lift z) * C.vertical Ω s z) (by
      intro z _ V hv hx
      rw [Pi.mul_apply,← h.vertical Ω,← ha.disc (h.disc z) hv hx]
      ring)
  rw [h.bijective.image_eq,setIntegral_univ,change hp _ hm] at he
  exact he.2.2

theorem normalized (hΩ : UnitMass c.family (c.restrict Ω)) :
    (C.τ s).im * mean (fun w => C.vertical Ω s (lin (C.τ s) w)) = 1 := by
  obtain ⟨G⟩ := c.family.metric h.good h.small
  have he := h.integral G Ω (Fibre.represents _ _ G) (continuous_const (y := (1 : ℝ)))
  simpa only [one_mul,hΩ _ h.good h.small G] using he.symm

end Match
end ArchimedeanHeightPairing.SemiFlat
