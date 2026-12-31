module

public import ArchimedeanHeightPairing.Fibration.Classes
public import ArchimedeanHeightPairing.Fibre.Weight
public import ArchimedeanHeightPairing.Surface.Cutoff
import Mathlib.Tactic

/-!
# Extending a fibrewise cutoff by zero
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Tate

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

open TopologicalSpace


variable {U : Opens X} {f : X → ℝ}

/-- Extension of a form on an open submanifold after multiplication by a
function vanishing in a neighbourhood of every point of the complement. -/
theorem extend_weight (x₀ : U) (α : Form E U)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hz : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, f y = 0) :
    ∃ η : Form E X, Form.pullback (contMDiff_subtypeVal (U := U)) η =
      α.weight (f := f ∘ Subtype.val) (hf.comp (fun x => hol_smooth (contMDiff_subtypeVal x))) ∧
      ∀ x ∉ U, ∀ v, η.eval ⟨x,v⟩ = 0 := by
  let p : X → U := Subtype.val.extend (id : U → U) (fun _ => x₀)
  have h₁ : p ∘ (Subtype.val : U → X) = id :=
    funext fun y => Subtype.val_injective.extend_apply id (fun _ => x₀) y
  have h₂ (x : X) (hx : x ∈ U) : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω p x :=
    (contMDiffAt_id (x := (⟨x,hx⟩ : U))).extend_subtypeVal _
  let g := fun w : TangentBundle 𝓘(ℂ, E) X =>
    f w.proj * α.eval (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) p w)
  have hg : Form.SmoothEval g := by
    intro x v
    let c := chartAt E x
    have hc (z) (hz' : z ∈ c.target) :
        ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm z :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz')
    have hx : x ∈ c.source := mem_chart_source E x
    have ht := c.map_source hx
    have hd : Tendsto (fun w : E × E => c.symm w.1) (𝓝 (c x,v)) (𝓝 x) := by
      have h := ((hc _ ht).continuousAt.comp (f := Prod.fst) (continuousAt_fst (p := (c x,v)))).tendsto
      simpa only [Function.comp_apply,c.left_inv hx] using! h
    by_cases h : x ∈ U
    · have hs := ((hf _).comp _ (hol_smooth (hc _ ht))).contDiffAt.comp
        (c x,v) contDiffAt_fst
      apply (hs.mul (α.pull_smooth ((h₂ _ (by rwa [c.left_inv hx])).comp (c x)
        (hc _ ht)) v)).congr_of_eventuallyEq
      filter_upwards [hd.eventually (U.isOpen.eventually_mem h),
        (continuousAt_fst (p := (c x,v))).eventually (c.open_target.eventually_mem ht)]
        with w hw hw'
      rw [Form.pull, mfderiv_comp _ ((h₂ _ hw).mdifferentiableAt (by simp))
        ((hc _ hw').mdifferentiableAt (by simp))]
      rfl
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hd.eventually (hz x h)] with w hw
      change f (c.symm w.1) * _ = 0
      rw [hw,zero_mul]
  let η : Form E X :=
    { eval := g
      continuous := hg.continuous
      homogeneous := by
        intro x v c
        change f x * α.eval ⟨p x,mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) p x (c • v)⟩ = _
        rw [map_smul,α.homogeneous,mul_left_comm]
        rfl
      quadratic := by
        intro x v w
        let d := mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) p x
        change f x * α.eval ⟨p x,d (v + w)⟩ + f x * α.eval ⟨p x,d (v - w)⟩ =
          2 * (f x * α.eval ⟨p x,d v⟩) + 2 * (f x * α.eval ⟨p x,d w⟩)
        rw [map_add,map_sub,← mul_add,α.quadratic]
        ring
      smooth := hg }
  refine ⟨η,?_,fun x hx v => ?_⟩
  · apply Form.ext_eval
    funext w
    change f w.proj.val * α.eval (tangentMap 𝓘(ℂ,E) 𝓘(ℂ,E) p
        (tangentMap 𝓘(ℂ,E) 𝓘(ℂ,E) Subtype.val w)) = f w.proj.val * α.eval w
    rw [← tangentMap_comp_at w ((h₂ _ w.proj.property).mdifferentiableAt (by simp))
      ((contMDiff_subtypeVal (n := ω) w.proj).mdifferentiableAt (by simp)),h₁,tangentMap_id]
    rfl
  · change f x * _ = 0
    rw [(hz x hx).self_of_nhds,zero_mul]

end ArchimedeanHeightPairing.Tate
