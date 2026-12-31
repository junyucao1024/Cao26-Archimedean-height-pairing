module

public import ArchimedeanHeightPairing.Primitive.Finite
public import ArchimedeanHeightPairing.Statements.Smooth
public import ArchimedeanHeightPairing.Fibration.Cover
import Mathlib.Tactic

/-!
# Height pairings computed in different base charts agree

On a common level there is a canonical homeomorphism. It preserves
the embedded point and hence both pulled back forms.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {α β Ω : Form E X} {f : X → ℝ} {x : X}
    {S : Symplectic E X} {A B : FormField V X 2}


open ArchimedeanHeightPairing.FibreAnalysis.Spectral

namespace Overlap

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
    {D : Degeneration E X 1} {D' : Degeneration E Y 1} {s t : ℂ}

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem hol_subtype {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {U : Opens X}
    {q : Z → U} {z : Z} :
    ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,E) ω q z ↔
      ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,E) ω (Subtype.val ∘ q) z :=
  (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).symm

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem ambient_param {U : Opens X} {π : U → ℂ} {q : Line → level π s} {z : Line}
    (h : Param E q z) : ∃ r : X → Line,
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Line) ω r (q z).val.val ∧
      r ∘ Subtype.val ∘ Subtype.val ∘ q =ᶠ[𝓝 z] id := by
  obtain ⟨_,r,hr,he⟩ := h
  let a (x : X) : U := if hx : x ∈ U then ⟨x,hx⟩ else (q z).val
  have ha (x : U) : a x.val = x := by simp only [a,dite_eq_left x.property]
  refine ⟨r ∘ a,contMDiffAt_subtype_iff.mp ?_,?_⟩
  · simpa only [Function.comp_apply,ha] using
      (show ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Line) ω (fun y : U => r (a y.val)) (q z).val by
        simpa only [ha] using hr)
  filter_upwards [he] with w hw
  exact (congrArg r (ha _)).trans hw

variable [CompactSpace X] [T2Space X] {F : Surface E X} {b b' : Base}

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem compare (c : F.Chart b) (d : F.Chart b') (hs : ‖s‖ < 1) (ht : ‖t‖ < 1)
    (he : c.x s = d.x t) :
    ∃ m : FibreMap c.family d.family s t, ∀ x, (m.e x).val.val = x.val.val := by
  have hb (x : level c.family.π s) : F.π x.val.val ∈ d.U := by
    rw [c.map_base x,he]
    exact d.mem _ ht
  let f (x : level c.family.π s) : level d.family.π t :=
    ⟨⟨x.val.val,hb x⟩,by
      change d.z (F.π x.val.val) = t
      rw [c.map_base x,he,d.right _ ht]⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (Subtype.ext
      (congrArg (fun u : level d.family.π t => u.val.val) h)),fun y => ?_⟩
    have hm : F.π y.val.val ∈ c.U := by
      rw [d.map_base y,← he]; exact c.mem _ hs
    exact ⟨⟨⟨y.val.val,hm⟩,show c.z (F.π y.val.val) = s by
      rw [d.map_base y,← he,c.right _ hs]⟩,Subtype.ext (Subtype.ext rfl)⟩
  let : CompactSpace (level c.family.π s) := isCompact_iff_compactSpace.mp (c.family.compact hs)
  have hc : Continuous (Equiv.ofBijective f hf) :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  let e := hc.homeoOfEquivCompactToT2
  refine ⟨⟨e, ?_⟩,fun _ => rfl⟩
  intro q z hq
  obtain ⟨r,hr,heq⟩ := ambient_param hq
  have hh := (contMDiff_subtypeVal _).comp z hq.1
  exact ⟨hol_subtype.mpr hh,
    r ∘ Subtype.val, hr.comp (f := (Subtype.val : d.region → X)) (e (q z)).val (contMDiff_subtypeVal _), heq⟩

omit [T2Space X] in
theorem pulls (c : F.Chart b) (d : F.Chart b') (m : FibreMap c.family d.family s t)
    (he : ∀ x, (m.e x).val.val = x.val.val) (α : Form E X) :
    m.Pulls (d.restrict α) (c.restrict α) := by
  intro q z hq
  have hh : Subtype.val ∘ Subtype.val ∘ m.e ∘ q = Subtype.val ∘ Subtype.val ∘ q :=
    funext fun w => he (q w)
  rw [Fibration.Chart.restrict,Fibration.Chart.restrict,Form.pullback_apply _ _ hq.1,
    Form.pullback_apply _ _ (m.param hq).1,hh]

variable [MeasurableSpace X] [BorelSpace X] {h k : ℂ → ℝ}

theorem same (ha : F.Trivial α) (c : F.Chart b) (d : F.Chart b')
    (hh : Height c.family (c.restrict α) (c.restrict α) h)
    (hk : Height d.family (d.restrict α) (d.restrict α) k)
    (hs : s ≠ 0) (ht : t ≠ 0) (hs' : ‖s‖ < 1) (ht' : ‖t‖ < 1)
    (he : c.x s = d.x t) : h s = k t := by
  obtain ⟨m,hm⟩ := compare c d hs' ht' he
  obtain ⟨G⟩ := c.family.metric hs hs'
  obtain ⟨G'⟩ := d.family.metric ht ht'
  let := G.atlas
  let := G.manifold
  let := G'.atlas
  let := G'.manifold
  let := G'.compact
  obtain ⟨a,h₁⟩ := density_exists G (c.restrict α)
  obtain ⟨a',h₂⟩ := density_exists G' (d.restrict α)
  obtain ⟨u,hu,_⟩ := (ha b' d).preferred ht ht' G' h₂
  have hp := pulls c d m hm α
  exact (hh.value hs hs' G h₁ h₁ (hp.potential h₂ h₁ G G' hu.1)).trans <|
    (hp.integral h₂ h₁ G G' hu.1.smooth.continuous).trans (hk.value ht ht' G' h₂ h₂ hu.1).symm

end Overlap

end ArchimedeanHeightPairing.Elliptic
