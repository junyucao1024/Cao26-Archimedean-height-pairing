module

public import ArchimedeanHeightPairing.SemiFlat.Mixed
public import ArchimedeanHeightPairing.Primitive.Global
public import ArchimedeanHeightPairing.Statements.Smooth
import Mathlib.Tactic

/-!
# Fibre potentials for the primitive defect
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

open Two Elliptic.Curvature Lelong Betti

variable {T : Plane → Plane → ℝ} {p : Plane} {u v : Plane → ℝ}

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {U : X → ℝ} {w : ℂ} {γ : Form ℂ Base} {r : ℝ}
    {hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f} {k : Base → ℝ}


/-- The arbitrary values away from the chart will not enter a fibre integral. -/
theorem lift_family (ht : F.Trivial α) (c : F.Chart b) :
    ∃ U : X → ℝ, Regular.Family c.family (c.restrict α) (U ∘ Subtype.val) := by
  obtain ⟨g,hg⟩ := Regular.family_exists (ht b c)
  let U : X → ℝ := Subtype.val.extend g 0
  have he : U ∘ (Subtype.val : c.region → X) = g :=
    funext fun x => Subtype.val_injective.extend_apply g 0 x
  exact ⟨U,he.symm ▸ hg⟩

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ,E) ω X] in
theorem near_match (hs : s ∈ C.U) (hm : (s : Base) ∈ c.U) (hn : (s : Base) ≠ b) :
    ∀ᶠ t : ℂ in 𝓝 s, Match C c t (c.z t) := by
  filter_upwards [C.isOpen.eventually_mem hs,
    OnePoint.continuous_coe.continuousAt.tendsto.eventually (c.U.isOpen.eventually_mem hm),
    OnePoint.continuous_coe.continuousAt.tendsto.eventually (eventually_ne_nhds hn)]
    with t ht ht' h
  exact ⟨ht,mt (c.eq_zero ht').mp h,c.bound _ ht',c.left _ ht'⟩

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ,E) ω X] in
theorem Match.near (h : Match C c s w) : ∀ᶠ t : ℂ in 𝓝 s, Match C c t (c.z t) := by
  apply near_match h.mem
  · rw [← h.eq]; exact c.mem _ h.small
  rw [← h.eq]
  exact fun he => h.good ((c.right w h.small).symm.trans ((congrArg c.z he).trans c.center))

variable [SecondCountableTopology X]

theorem Match.smooth (h : Match C c s w)
    (hU : Regular.Family c.family (c.restrict α) (U ∘ Subtype.val)) (z : ℂ) :
    Reg (U ∘ C.p) (s,z) := by
  filter_upwards [continuousAt_fst.tendsto.eventually h.near] with q hq
  let y := (hq.lift q.2).val
  have hu : c.family.π y ≠ 0 := (hq.lift q.2).property.trans_ne hq.good
  have hs := hU.smooth hu
  have ha : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ U y.val := by
    refine (hs.extend_subtypeVal U).congr_of_eventuallyEq ?_
    filter_upwards [c.region.isOpen.eventually_mem y.property] with x hx
    exact (Subtype.val_injective.extend_apply (U ∘ Subtype.val) U
      (⟨x,hx⟩ : c.region)).symm
  exact (ha.comp q (hol_smooth (C.hol _ hq.mem q.2))).contDiffAt

theorem Match.curvature (h : Match C c s w)
    (hU : Regular.Family c.family (c.restrict α) (U ∘ Subtype.val)) (z : ℂ) :
    Vt (α.pull C.p - minusDDC (U ∘ C.p)) (s,z) = 0 := by
  obtain ⟨G⟩ := c.family.metric h.good h.small
  obtain ⟨V,hv,hx⟩ := c.family.kahler.cover (h.lift z).val
  have ha := (Fibre.represents _ (c.restrict α) G).disc (h.disc z) hv hx
  have hb := disc_curvature (hU w h.good h.small).1 (h.disc z) hv hx
  have hi : ContDiffAt ℂ ω (fun t : ℂ => (s,t)) z := contDiffAt_const.prodMk contDiffAt_id
  change _ = minusDDC ((U ∘ C.p) ∘ fun t => (s,t)) z 1 at hb
  rw [minusDDC_comp (h.smooth hU z).here hi,fderiv_apply_one_eq_deriv,
    ((hasDerivAt_const z s).prodMk (hasDerivAt_id' z)).deriv] at hb
  rw [h.vertical] at ha
  exact sub_eq_zero.mpr (ha.symm.trans hb)

@[expose] def variation (P : Over E F.π) (U f : X → ℝ) (x : X) :=
  U (P.e x) - U x + f x

omit [SecondCountableTopology X] [T2Space X] [BorelSpace X] in
theorem defect_potential
    (hU : Regular.Family c.family (c.restrict α) (U ∘ Subtype.val))
    (hw : w ≠ 0) (hb : ‖w‖ < 1) (G : MetricFibre c.family w) :
    let := G.atlas
    let := G.manifold
    Potential G.g (Fibre.density c.family (c.restrict (Defect.form P α γ r hf)) w)
      (fun y => variation P U f y.val.val) := by
  let := G.atlas
  let := G.manifold
  let A := c.restrict α
  let B := c.restrict (Defect.shift γ r hf F)
  have hu : Potential G.g (Fibre.density c.family A w)
      (fun y => U y.val.val) := G.trace_iff.mp (hU w hw hb).1
  have hv : Potential G.g (Fibre.density c.family B w) (fun y => f y.val.val) := by
    have hx := Defect.vertical (γ := γ) (c := r) (hf := hf) c
    apply (curvature_iff G (Regular.smooth_restriction G hx.1)).mpr
    intro q z hq V hV hy
    exact (hx.2 Line _ z hq.1 w (fun z => (q z).property) axis).symm.trans
      (Fibre.represents _ B G q z hq V hV hy axis)
  have hd := ((Fibre.represents _ ((c.action P).push A) G).sub
    (Fibre.represents _ A G)).add (Fibre.represents _ B G)
  rw [Defect.in_chart,(Fibre.represents _ _ G).unique G hd]
  exact (((c.action P).potential G hu).sub hu).add hv

omit [SecondCountableTopology X] in
theorem Match.self_pair (h : Match C c s w)
    (hU : Regular.Family c.family (c.restrict α) (U ∘ Subtype.val))
    (hk : Overlap.Value F (Defect.form P α γ r hf) s (k s)) :
    k s = cylinder C.τ (fun p =>
      variation P U f (C.p p) * Vt ((Defect.form P α γ r hf).pull C.p) p) s := by
  obtain ⟨G⟩ := c.family.metric h.good h.small
  let := G.atlas
  let := G.manifold
  let D := c.family
  let β := Defect.form P α γ r hf
  obtain ⟨j,hj⟩ := height_exists (α := c.restrict β)
    ((show F.Trivial β from Defect.trivial) b c)
  have hβ := Fibre.represents D (c.restrict β) G
  have hu := defect_potential (P := P) (γ := γ) (r := r) (hf := hf) hU h.good h.small G
  exact (hk _ c h.good h.small h.eq j hj).trans
    ((hj _ h.good h.small _ (volume_top G) _ _ hβ hβ _ (G.trace_iff.mpr hu)).trans
      (h.integral G β hβ hu.1.continuous))

end ArchimedeanHeightPairing.SemiFlat
