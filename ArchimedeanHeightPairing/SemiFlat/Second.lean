module

public import ArchimedeanHeightPairing.SemiFlat.Drift
import Mathlib.Tactic

/-!
# Averaging the second difference of the Kähler form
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


theorem sample_second (C : Patch F) (Ω : Form E X) (s v w : ℂ) :
    sample C Ω s (2*v) w - sample C Ω s v w -
      (sample C Ω s v w - sample C Ω s 0 w) =
    2 * ‖v‖^2 * C.vertical Ω s (lin (C.τ s) w) := by
  let d := mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ,E) C.p (plane C w s)
  let u : TangentSpace 𝓘(ℂ,Plane) (plane C w s) := (1,slope C s w + v)
  let r : TangentSpace 𝓘(ℂ,Plane) (plane C w s) := (0,v)
  have ha : u + r = ((1,slope C s w + 2 * v) : Plane) := by
    change ((1,slope C s w + v) : Plane) + (0,v) = ((1,slope C s w + 2 * v) : Plane)
    exact Prod.ext (add_zero _) (show slope C s w + v + v = _ by ring)
  have hb : u - r = ((1,slope C s w + 0) : Plane) := by
    change ((1,slope C s w + v) : Plane) - (0,v) = ((1,slope C s w + 0) : Plane)
    exact Prod.ext (sub_zero _) (show slope C s w + v - v = slope C s w + 0 by ring)
  have he := Ω.quadratic _ (d u) (d r)
  rw [← map_add,← map_sub,ha,hb] at he
  have hc : Ω.pull C.p (plane C w s) (0,v) = ‖v‖^2 * C.vertical Ω s (lin (C.τ s) w) := by
    simpa [Elliptic.Patch.vertical,plane,Prod.smul_mk] using
      Ω.pull_smul C.p (plane C w s) (0,1) v
  change sample C Ω s (2*v) w + sample C Ω s 0 w =
    2 * sample C Ω s v w + 2 * Ω.pull C.p (plane C w s) (0,v) at he
  rw [hc] at he
  linarith

@[expose] def along (C : Patch F) (Ω : Form E X) (s w : ℂ) :=
  Ω.pull (path C w) s 1

theorem along_eq (hs : s ∈ C.U) (Ω : Form E X) : along C Ω s = sample C Ω s 0 :=
  funext (sample_path hs Ω)

theorem along_cont (hs : s ∈ C.U) (Ω : Form E X) : Continuous (along C Ω s) := by
  rw [along_eq hs]
  exact sample_cont hs _ _

theorem along_sub (C : Patch F) (α β : Form E X) (s w : ℂ) :
    along C (α - β) s w = along C α s w - along C β s w := Form.sub_eval _ _ _

theorem mean_diff (hs : s ∈ C.U) (α β : Form E X) :
    mean (along C (α - β) s) = mean (along C α s) - mean (along C β s) :=
  (congrArg mean (funext (along_sub C α β s))).trans
    (mean_sub (along_cont hs α) (along_cont hs β))

theorem first_push (P : Over E F.π) (Ω : Form E X) : P.push Ω = P.transport 1 Ω := by
  simpa using P.push_pow 1 Ω

theorem second_push (P : Over E F.π) (Ω : Form E X) :
    P.push (P.push Ω - Ω) = P.transport 2 Ω - P.push Ω := by
  rw [← P.push_pow,pow_two,P.push_mul]
  apply Form.ext_eval
  funext w
  rw [Form.sub_eval]
  exact Form.sub_eval (P.push Ω) Ω _

theorem second_average (hs : s ∈ C.U) (ht : C.Translation P t) (Ω : Form E X) :
    mean (along C (P.push (P.push Ω - Ω) - (P.push Ω - Ω)) s) =
    2 * ‖shear C.τ t s‖^2 * mean (fun w => C.vertical Ω s (lin (C.τ s) w)) := by
  let v := shear C.τ t s
  have ht' (n : ℕ) : mean (along C (P.transport n Ω) s) =
      mean (sample C Ω s (n * v)) := mean_transport hs ht _ n
  rw [second_push,first_push,mean_diff hs,mean_diff hs,mean_diff hs,ht',ht',along_eq hs]
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul]
  rw [← mean_sub (sample_cont hs Ω (2*v)) (sample_cont hs Ω v),
    ← mean_sub (sample_cont hs Ω v) (sample_cont hs Ω 0)]
  have h₁ : Continuous (fun w => sample C Ω s (2*v) w - sample C Ω s v w) :=
    (sample_cont hs Ω _).sub (sample_cont hs Ω _)
  have h₂ : Continuous (fun w => sample C Ω s v w - sample C Ω s 0 w) :=
    (sample_cont hs Ω _).sub (sample_cont hs Ω _)
  rw [← mean_sub h₁ h₂,← mean_mul]
  exact congrArg mean (funext (sample_second C Ω s v))

variable {γ : Form ℂ Base} {k : Base → ℝ}
    {hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f} [CompactSpace X]

@[expose] def baseValue (γ : Form ℂ Base) (s : ℂ) : ℝ :=
  γ.pull (fun z : ℂ => (z : Base)) s 1

omit [CompactSpace X] in
theorem split_mean (hs : s ∈ C.U) (he : F.Split P α γ hf) :
    mean (along C (P.push α - α) s) = baseValue γ s - dd (haar C f) s := by
  rw [he,mean_diff hs,(haar_derivative hs hf).2]
  have h : along C (Form.pullback F.hol γ) s = fun _ => baseValue γ s := by
    funext w
    rw [along,Form.pullback_apply _ _ (path_hol hs w),γ.pull_congr (path_base hs w)]
    rfl
  rw [h,mean_const]
  rfl

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {u : ℂ}

/-- The smooth density of the limiting current on a punctured chart.
Averaging the second difference eliminates every horizontal or mixed
coefficient. Only the mass of the vertical restriction survives. -/
theorem Match.current (h : Match C c s u) (ht : C.Translation P t)
    (hΩ : UnitMass c.family (c.restrict Ω))
    (he : F.Split P (P.push Ω - Ω) γ hf) (hk : F.BasePotential P f k) :
    ContDiffAt ℝ ∞ (fun x : ℂ => k x) s ∧
    (baseValue γ s - dd (fun x : ℂ => k x) s)/2 = ‖shear C.τ t s‖^2 / (C.τ s).im := by
  have ha := potential_eq h.mem ht hf.continuous hk
  refine ⟨(haar_derivative h.mem hf).1.congr_of_eventuallyEq ha,?_⟩
  have hm := h.normalized hΩ
  rw [dd,minusDDC_congr ha,← dd,← split_mean h.mem he,second_average h.mem ht]
  rw [div_eq_div_iff (by norm_num : (2:ℝ) ≠ 0) (C.upper _ h.mem).ne']
  linear_combination 2 * ‖shear C.τ t s‖^2 * hm

end ArchimedeanHeightPairing.SemiFlat
