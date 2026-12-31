module

public import ArchimedeanHeightPairing.Ricci.Tangent
public import ArchimedeanHeightPairing.FibreAnalysis.Semi.Form
import Mathlib.Tactic

/-!
# Closed forms in the two surface formalisms

The charts from the volume form permit us to use a Euclidean
model without changing the topology or the points. The conversion
is local for every closed form, including indefinite forms.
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

namespace Symplectic

@[expose] def Presents (S : Symplectic E X) (α : Form E X) (A : FormField V X 2) : Prop :=
  ∀ x, (A x).IsOneOne ∧ ∀ v : Plane,
    α.pull (S.c x).e.symm ((S.c x).e x) v = quadratic (A x) v

namespace Presents

theorem positive (h : S.Presents α A) : α.Positive ↔ A.IsPositive := by
  constructor
  · intro hα x
    refine ⟨(h x).1,fun v hv => ?_⟩
    obtain ⟨w,rfl⟩ := basis.surjective v
    change 0 < quadratic (A x) w
    rw [← (h x).2]
    refine hα _ _ (fun hz => hv ?_)
    have he := (S.c x).injective ((S.c x).e.map_source (S.cover x)) (hz.trans (_root_.map_zero _).symm)
    exact (congrArg basis he).trans (_root_.map_zero _)
  intro hA x v hv
  rw [(S.c x).eval_inverse (S.cover x)]
  refine lt_of_lt_of_eq ?_ ((h x).2 _).symm
  exact (hA x).2 _ ((map_ne_zero_iff basis basis.injective).mpr
    ((S.c x).vector_ne (S.cover x) hv))

theorem unique (h : S.Presents α A) (h' : S.Presents α B) : A = B := by
  funext x
  refine form_ext (h x).1 (h' x).1 fun v => ?_
  obtain ⟨w,rfl⟩ := basis.surjective v
  exact ((h x).2 w).symm.trans ((h' x).2 w)

theorem sub (h : S.Presents α A) (k : S.Presents β B) : S.Presents (α-β) (A-B) := by
  intro x
  refine ⟨(h x).1.sub (k x).1,fun v => ?_⟩
  simp only [Form.pull,Form.sub_eval]
  exact congrArg₂ (· - ·) ((h x).2 v) ((k x).2 v)

theorem scale (h : S.Presents α A) (r : ℝ) : S.Presents (r • α) (r • A) :=
  fun x => ⟨fun v w => congrArg (r * ·) ((h x).1 v w),
    fun v => congrArg (r * ·) ((h x).2 v)⟩

end Presents

namespace Adapted

variable [ChartedSpace V X] [IsManifold 𝓘(ℂ,V) ω X] (h : S.Adapted)
include h

omit [IsManifold 𝓘(ℂ,V) ω X] in
theorem levi_chart (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ f x)
    (he : ∀ (q : ℂ → X) z, q z = x → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ω q z →
      ((-(2 * Real.pi))⁻¹ • α).pull q z 1 = minusDDC (f ∘ q) z 1) :
    (mddbar 2 f x).IsOneOne ∧ ∀ v : Plane,
      α.pull (S.c x).e.symm ((S.c x).e x) v = quadratic (mddbar 2 f x) v := by
  let e := chartAt V x
  have hx : e.symm (e x) = x := e.left_inv (mem_chart_source _ _)
  have hv := h.inv x
  have hd : ContDiffAt ℝ 2 (f ∘ e.symm) (e x) :=
    (hf.comp_of_eq (hol_smooth hv) hx).contDiffAt.of_le (by simp)
  refine ⟨isOneOne_ddbar hd,fun v => ?_⟩
  have ht : α.pull e.symm (e x) (basis v) = α.pull (S.c x).e.symm ((S.c x).e x) v := by
    unfold e
    rw [h x]
    exact (S.c x).pull_euclidean (S.cover x) α v
  have hu := test_vector (α := (-(2 * Real.pi))⁻¹ • α) (f := f)
    hv (show ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ f (e.symm (e x)) by rwa [hx])
    (fun q w eq => he q w (eq.trans hx)) (basis v)
  change (-(2 * Real.pi))⁻¹ * α.pull e.symm (e x) (basis v) =
    -levi (f ∘ e.symm) (e x) (basis v) / (4 * Real.pi) at hu
  change _ = ddbar (f ∘ e.symm) (e x) ![basis v, Complex.I • basis v]
  rw [← ht,ddbar_eval hd]
  have := Real.pi_pos
  field_simp at hu
  linarith

variable [T2Space X] [CompactSpace X]

theorem closed (ha : α.Closed) :
    ∃ A : FormField V X 2, S.Presents α A ∧ LocallyPotential A := by
  have hg (x : X) := ha.scale (-(2 * Real.pi))⁻¹ x
  choose g hg using hg
  let A := fun x => mddbar 2 (g x) x
  have hA : S.Presents α A := by
    intro x
    obtain ⟨hx,he⟩ := mem_of_mem_nhds (hg x)
    exact h.levi_chart hx he
  refine ⟨A,hA,fun x => ?_⟩
  obtain ⟨p,hp,hp'⟩ := extend_smooth_germ ((hg x).mono (fun _ hy => h.to_solver hy.1))
  refine ⟨p,hp,?_⟩
  filter_upwards [hg x,hp'.eventuallyEq_nhds] with y hy he
  have hc := h.levi_chart hy.1 hy.2
  rw [mddbar_congr he]
  refine form_ext (hA y).1 hc.1 fun v => ?_
  obtain ⟨w,rfl⟩ := basis.surjective v
  exact ((hA y).2 w).symm.trans (hc.2 w)

theorem metric (hΩ : Ω.Kahler) :
    ∃ G : KahlerForm 2 X, S.Presents Ω G.toFormField := by
  obtain ⟨A,hA,hl⟩ := h.closed hΩ.1
  exact ⟨⟨A,hl.smooth,hA.positive.mp hΩ.2,hl.closed⟩,hA⟩

end Adapted
end Symplectic

end ArchimedeanHeightPairing.Elliptic
