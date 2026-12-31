module

public import ArchimedeanHeightPairing.SemiFlat.Trace
public import ArchimedeanHeightPairing.Primitive.Liouville
public import ArchimedeanHeightPairing.Primitive.Finite
public import ArchimedeanHeightPairing.Primitive.Sphere
import Mathlib.Tactic

/-!
# Vanishing of the primitive defect without a cohomology marking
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


variable [CompactSpace X] [T2Space X] {S : Symplectic E X} {k : Base → ℝ}

theorem density_continuous (S : Symplectic E X) (hb : β.Closed) :
    Continuous (S.density β) := by
  obtain ⟨_,_,h⟩ := S.atlas
  obtain ⟨_,ha,_⟩ := h.closed hb
  exact ha.smooth.continuous

/-- Negativity is strict on any fibre on which the primitive form is nonzero. -/
theorem rigidity (hs : s ∈ C.U) (hb : β.Closed) (hn : S.Negative β) :
    let r := cylinder C.τ (fun p => 2 * Gram.det (β.pull C.p p)) s
    r ≤ 0 ∧ (r = 0 → ∀ x, F.π x = (s : Base) → S.density β x = 0) := by
  let g (w : ℂ) := S.density β (point C s w)
  have hg : Continuous g := by
    apply (density_continuous S hb).comp
    exact continuous_iff_continuousAt.mpr fun w =>
      (C.hol _ hs (lin (C.τ s) w)).continuousAt.comp
        (f := fun z => (s,lin (C.τ s) z))
        (continuousAt_const.prodMk_nhds (lin _).continuous.continuousAt)
  have hp (w : ℂ) (m n : ℤ) : g (m + n * Complex.I + w) = g w := by
    apply congrArg (S.density β)
    exact (C.periods _ hs _ _).mpr ⟨m,n,by rw [map_add,lin_int,add_sub_cancel_right]⟩
  have hle (w) : g w ≤ 0 := (hn _).1
  let a := 8 * ‖S.first C s‖^2
  have hpos : 0 < (C.τ s).im * a := mul_pos (C.upper _ hs)
    (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr (S.first_ne hs))))
  have he : cylinder C.τ (fun p => 2 * Gram.det (β.pull C.p p)) s =
      ((C.τ s).im * a) * mean g := by
    obtain ⟨_,_,h⟩ := S.atlas
    obtain ⟨_,ha,_⟩ := h.closed hb
    rw [cylinder,mul_assoc,← mean_mul a g]
    refine congrArg (_ * ·) (congrArg mean (funext fun w => ?_))
    rw [ha.jacobian (C.hol _ hs _),S.constant hs]
    simp only [g,point,a]
    ring
  dsimp only
  rw [he]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos hpos.le (integral_nonpos hle),fun hz x hx => ?_⟩
  obtain ⟨z,rfl⟩ := C.onto _ hs x hx
  have hv := mean_zero hg hle hp ((mul_eq_zero.mp hz).resolve_left hpos.ne')
    (betti (C.τ s) z)
  simpa only [g,point,lin_betti (C.upper _ hs)] using hv

omit [T2Space X] in
theorem zero_everywhere {g : X → ℝ} (hg : Continuous g)
    (hz : ∀ s ∈ locus F, ∀ x, F.π x = (s : Base) → g x = 0) (x : X) : g x = 0 := by
  by_contra hn
  have hs := (F.finite.insert (OnePoint.infty : Base)).sdiff (t := {F.π x})
  have hm : F.π x ∈ ((insert (OnePoint.infty : Base) F.bad) \ {F.π x})ᶜ :=
    fun h => h.2 rfl
  apply F.not_constant x (F.π x)
  filter_upwards [F.hol.continuous.continuousAt.eventually
    (hs.isClosed.isOpen_compl.eventually_mem hm),hg.continuousAt.eventually_ne hn] with y hy he
  by_contra h
  have hu : F.π y ∉ insert (OnePoint.infty : Base) F.bad := fun hb => hy ⟨hb,h⟩
  obtain ⟨s,hs⟩ := OnePoint.ne_infty_iff_exists.mp (fun eq => hu (.inl eq))
  exact he (hz s (by show (s : Base) ∉ F.bad; rw [hs]; exact fun h' => hu (.inr h')) y hs.symm)

variable [PreconnectedSpace X]

theorem patch (S : Symplectic E X) (hu : Uniformized F) (hm : ∀ x, S.multiplier P x = 1)
    (hs : s ∈ locus F) : ∃ (C : Patch F) (t : ℂ → ℂ), s ∈ C.U ∧ C.Translation P t := by
  obtain ⟨C,h⟩ := hu s hs
  obtain ⟨t,ht,he⟩ := S.translated h _ (hm (C.p (s,0)))
  obtain ⟨r,hr,h'⟩ := Metric.mem_nhds_iff.mp (ht.eventually_analyticAt.and he)
  have hsub : ball s r ⊆ C.U := fun _ hu => (h' hu).2.1
  obtain ⟨D,hD,_,hp⟩ := C.restrict_exists isOpen_ball hsub
  refine ⟨D,t,by rw [hD]; exact mem_ball_self hr,?_⟩
  unfold Patch.Translation
  rw [hD,hp]
  exact ⟨fun _ hz => (h' hz).1,fun _ hz => (h' hz).2.2⟩

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- On a compact holomorphic symplectic surface, the fibrewise translation and
the action on the components imply the required second-difference splitting. -/
theorem split (S : Symplectic E X) (hu : Uniformized F) (hm : ∀ x, S.multiplier P x = 1)
    (hp : ∀ b ∈ F.bad, ∃ c : F.Chart b, action c P = 1)
    (ha : α.Closed) (hα : F.Trivial α) :
    ∃ (γ : Form ℂ Base) (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f),
      γ.Closed ∧ F.Split P α γ hf := by
  obtain ⟨r,f,hf,hn⟩ := Defect.choose S P ha FS.kahler
  let β := Defect.form P α FS.base r hf
  have hb : β.Closed := Defect.closed ha FS.kahler.1
  obtain ⟨k,hk,hv⟩ := Defect.global (α := α) (γ := FS.base) (c := r) (hf := hf) hp
  have H (s : ℂ) (hs : s ∈ locus F) :
      ContDiffAt ℝ ∞ (fun s : ℂ => k s) s ∧ dd (fun s : ℂ => k s) s ≤ 0 ∧
      (dd (fun s : ℂ => k s) s = 0 → ∀ x, F.π x = (s : Base) → S.density β x = 0) := by
    obtain ⟨C,t,hc,ht⟩ := patch S hu hm hs
    obtain ⟨h₁,h₂⟩ := trace hc ht ha hα FS.kahler.1 hv
    refine ⟨h₁,?_⟩
    rw [h₂]
    exact rigidity hc hb hn
  have h₀ (s : ℂ) (hs : s ∈ locus F) := SphereMaximum.zero hk
    (fun t h => ⟨(H t h).1,(H t h).2.1⟩) hs
  have hg := zero_everywhere (F := F) (density_continuous S hb)
    (fun s hs => (H s hs).2.2 (h₀ s hs))
  exact ⟨r • FS.base,f,hf,FS.kahler.1.scale r,
    Defect.split fun w => (hn w.1).2 (hg w.1) w.2⟩

end ArchimedeanHeightPairing.SemiFlat
