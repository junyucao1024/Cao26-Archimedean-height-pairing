module

public import ArchimedeanHeightPairing.SemiFlat.Potential
import Mathlib.Tactic

/-!
# Cancellation of the mixed components of a translated closed form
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

variable [SecondCountableTopology X]


/-- A Hermitian form has only a horizontal entry. -/
@[expose] def Horizontal (Q : Plane → ℝ) : Prop := Q vert = 0 ∧ R Q = 0 ∧ J Q = 0

theorem Horizontal.det {Q : Plane → ℝ} (h : Horizontal Q) : Gram.det Q = 0 := by
  rw [determinant,h.1,h.2.1,h.2.2]
  ring

theorem Horizontal.subtract {Q T : Plane → ℝ} (h : Horizontal Q) (h' : Horizontal T) (r : ℝ) :
    Horizontal (fun w => Q w - r * T w) := by
  have hr : R (fun w => Q w - r * T w) = R Q - r * R T := by unfold R; ring
  have hj : J (fun w => Q w - r * T w) = J Q - r * J T := by unfold J; ring
  exact ⟨by simp only [h.1,h'.1,mul_zero,sub_zero],by rw [hr,h.2.1,h'.2.1,mul_zero,sub_zero],
    by rw [hj,h.2.2,h'.2.2,mul_zero,sub_zero]⟩

theorem Horizontal.comparison {Q T : Plane → ℝ} (h : Horizontal (T-Q)) :
    (T + T - Q) vert = T vert ∧ mixed Q (T + T - Q) = 2 * Gram.det T := by
  have hv : T vert - Q vert = 0 := h.1
  refine ⟨by simp only [Pi.sub_apply,Pi.add_apply]; linarith,?_⟩
  rw [show (T+T-Q) = fun w => 2 * T w - Q w by ext; simp [two_mul],
    Curvature.difference,h.det,sub_zero]

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [SecondCountableTopology X] in
theorem base_only (hs : s ∈ C.U) (γ : Form ℂ Base) (z : ℂ) :
    Horizontal ((Form.pullback F.hol γ).pull C.p (s,z)) := by
  have he : F.π ∘ C.p =ᶠ[𝓝 (s,z)] (fun w : ℂ => (w:Base)) ∘ Prod.fst := by
    filter_upwards [continuousAt_fst.tendsto.eventually (C.isOpen.eventually_mem hs)] with q hq
    exact C.base _ hq _
  have h (v : Plane) : (Form.pullback F.hol γ).pull C.p (s,z) v =
      γ.pull (fun w : ℂ => (w:Base)) s v.1 := by
    rw [Form.pullback_apply _ _ (C.hol s hs z),γ.pull_congr he,
      γ.pull_comp contDiffAt_fst (Sphere.contMDiff_coe _),hasFDerivAt_fst.fderiv]
    rfl
  have h₀ := γ.pull_smul (fun w : ℂ => (w:Base)) s 1 0
  simp only [zero_smul,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul] at h₀
  simp [Horizontal,R,J,h,vert,horiz,h₀]

omit [IsManifold 𝓘(ℂ,E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] in
theorem translate_only (hs : s ∈ C.U) (h : ∀ z, Local T (s,z))
    (hz : ∀ z, Vt T =ᶠ[𝓝 (s,z)] fun _ => 0) (hd : Descends C.τ T s) (z w a : ℂ) :
    Horizontal (T (s,w) ∘ tilt a - T (s,z)) := by
  obtain ⟨hr,hj⟩ := coefficient_constant hs h hz hd w z
  change R (T (s,w)) = R (T (s,z)) at hr
  change J (T (s,w)) = J (T (s,z)) at hj
  have hv (u : ℂ) : T (s,u) vert = 0 := (hz u).eq_of_nhds
  obtain ⟨_,hr',hj'⟩ := (h w).quadratic.change a
  have e₁ (Q T : Plane → ℝ) : R (Q-T) = R Q - R T := by simp only [R,Pi.sub_apply]; ring
  have e₂ (Q T : Plane → ℝ) : J (Q-T) = J Q - J T := by simp only [J,Pi.sub_apply]; ring
  simp only [Horizontal,Pi.sub_apply,Function.comp_apply,tilt_vert,hv,e₁,e₂,hr',hj',hr,hj,
    mul_zero,add_zero,sub_self,and_self]

theorem variation_reg (h : Match C c s w) (ht : C.Translation P t)
    (hU : Regular.Family c.family (c.restrict α) (U ∘ Subtype.val))
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) (z : ℂ) :
    Reg (variation P U f ∘ C.p) (s,z) := by
  have hg : Reg (f ∘ C.p) (s,z) := by
    filter_upwards [continuousAt_fst.tendsto.eventually (C.isOpen.eventually_mem h.mem)]
      with p hp
    exact ((hf _).comp _ (hol_smooth (C.hol _ hp p.2))).contDiffAt
  have hr := reg_comp (p := (s,z)) (q := Symplectic.shift t)
    (h.smooth hU (z+t s)) (shift_hol (ht.1 s h.mem))
  refine ((hr.sub (h.smooth hU z)).add hg).of_eq ?_
  filter_upwards [continuousAt_fst.tendsto.eventually (C.isOpen.eventually_mem h.mem)]
    with p hp
  exact congrArg (fun y => U y - U (C.p p) + f (C.p p)) (ht.2 _ hp _)

theorem horizontal_defect (h : Match C c s w) (ht : C.Translation P t)
    (ha : α.Closed) (hU : Regular.Family c.family (c.restrict α) (U ∘ Subtype.val))
    (γ : Form ℂ Base) (r : ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) (z : ℂ) :
    Horizontal ((Defect.form P α γ r hf).pull C.p (s,z) -
      minusDDC (variation P U f ∘ C.p) (s,z)) := by
  let T := α.pull C.p - minusDDC (U ∘ C.p)
  have hT (z : ℂ) : Local T (s,z) := (closed_lift h.mem ha z).sub (Local.derived (h.smooth hU z))
  have hz (z : ℂ) : Vt T =ᶠ[𝓝 (s,z)] fun _ => 0 := by
    filter_upwards [continuousAt_fst.tendsto.eventually h.near] with p hp
    exact hp.curvature hU p.2
  have hd : Descends C.τ T s := (descends h.mem α).sub
    (descends_dd (C.analytic _ h.mem) (h.smooth hU)
      ((C.isOpen.eventually_mem h.mem).mono fun _ hs y l =>
        congrArg U (deck_equal hs y l)))
  have h₀ := (translate_only h.mem hT hz hd z (z+t s) (deriv t s)).subtract
    (base_only h.mem γ z) r
  convert h₀ using 1
  let σ := Symplectic.shift t
  have he : P.e ∘ C.p =ᶠ[𝓝 (s,z)] C.p ∘ σ := by
    filter_upwards [continuousAt_fst.tendsto.eventually (C.isOpen.eventually_mem h.mem)]
      with q hq
    exact ht.2 _ hq _
  have hv : variation P U f ∘ C.p =ᶠ[𝓝 (s,z)] ((U ∘ C.p) ∘ σ) - (U ∘ C.p) + (f ∘ C.p) := by
    filter_upwards [he] with p hp
    exact congrArg (fun y => U y - U (C.p p) + f (C.p p)) hp
  have hg : Reg (f ∘ C.p) (s,z) := by
    filter_upwards [continuousAt_fst.tendsto.eventually (C.isOpen.eventually_mem h.mem)]
      with p hp
    exact ((hf _).comp _ (hol_smooth (C.hol _ hp p.2))).contDiffAt
  have hh : ContDiffAt ℂ ω σ (s,z) := shift_hol (ht.1 s h.mem)
  have hr : Reg (U ∘ C.p) (σ (s,z)) := h.smooth hU _
  have hi := reg_comp hr hh
  have hα (v : Plane) : (P.push α).pull C.p (s,z) v =
      α.pull C.p (s,z+t s) (tilt (deriv t s) v) := by
    have hq : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω C.p (σ (s,z)) := C.hol s h.mem _
    rw [Over.push,Form.pullback_apply P.hol _ (C.hol _ h.mem _),α.pull_congr he,
      α.pull_comp hh hq,shift_der (p := (s,z)) (ht.1 _ h.mem)]
    rfl
  have hβ (v : Plane) : (Defect.form P α γ r hf).pull C.p (s,z) v =
      (P.push α).pull C.p (s,z) v - α.pull C.p (s,z) v -
        r * (Form.pullback F.hol γ).pull C.p (s,z) v + minusDDC (f ∘ C.p) (s,z) v := by
    rw [← Form.dd_pull hf (C.hol s h.mem z)]
    simp only [Defect.form,Form.pull,Form.add_eval,Form.sub_eval,Form.smul_eval]
  funext v
  rw [Pi.sub_apply,hβ,hα,minusDDC_congr hv,dd_add (f := (U ∘ C.p) ∘ σ - U ∘ C.p)
    (hi.sub (h.smooth hU z)) hg,dd_sub hi (h.smooth hU z),Pi.add_apply,Pi.sub_apply,
    minusDDC_comp hr.here hh,shift_der (p := (s,z)) (ht.1 s h.mem)]
  simp only [T,Pi.sub_apply,Function.comp_apply,σ,Symplectic.shift]
  ring

end ArchimedeanHeightPairing.SemiFlat
