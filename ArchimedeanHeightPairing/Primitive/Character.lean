module

public import ArchimedeanHeightPairing.Primitive.Limit
public import ArchimedeanHeightPairing.Symplectic.Action
import Mathlib.Tactic

/-!
# The holomorphic character detects translations

Postcompose a torus chart with the automorphism. Comparison of its
period with the original identifies the character on the volume
form with the linear coefficient of the affine map.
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


variable {F : Surface E X} {P : Over E F.π} {C : Patch F} {s : ℂ}

namespace Patch

@[expose] def post (C : Patch F) (P : Over E F.π) : Patch F where
  U := C.U
  isOpen := C.isOpen
  regular := C.regular
  τ := C.τ
  analytic := C.analytic
  upper := C.upper
  p := P.e ∘ C.p
  hol s hs z := (P.hol _).comp _ (C.hol s hs z)
  base s hs z := (P.base _).trans (C.base s hs z)
  onto s hs x hx := by
    obtain ⟨z,hz⟩ := C.onto s hs (P.e.symm x) ((P.base_inv _).trans hx)
    exact ⟨z,(congrArg P.e hz).trans (P.e.apply_symm_apply _)⟩
  periods s hs z w := P.e.injective.eq_iff.trans (C.periods _ hs z w)
  localInverse s hs z := by
    obtain ⟨q,hq,he,he'⟩ := C.localInverse _ hs z
    refine ⟨q ∘ P.e.symm,hq.comp_of_eq (P.inv _) (P.e.symm_apply_apply _),?_,?_⟩
    · filter_upwards [he] with w hw
      exact (congrArg q (P.e.symm_apply_apply _)).trans hw
    · have hh := P.e.symm.continuous.tendsto (P.e (C.p (s,z)))
      rw [P.e.symm_apply_apply] at hh
      filter_upwards [hh.eventually he'] with x hx
      exact (congrArg P.e hx).trans (P.e.apply_symm_apply _)

end Patch

namespace Symplectic

variable (S : Symplectic E X) [T2Space X] [PreconnectedSpace X] [CompactSpace X]

theorem linear (P : Over E F.π) (hs : s ∈ C.U) (x : X) :
    ∃ b, ∀ z, P.e (C.fibre s z) = C.fibre s (b + S.multiplier P x * z) := by
  obtain ⟨a,b,h⟩ := Patch.change_affine hs hs P
  have he : S.first (C.post P) s = a * S.first C s :=
    S.ratio (C := C.post P) hs hs h
  change S.jac (P.e ∘ C.p) (s,0) = _ at he
  rw [S.action P (C.hol _ hs 0),S.same P _ x,S.constant hs] at he
  rw [mul_right_cancel₀ (S.first_ne hs) he]
  exact ⟨b,h⟩

theorem translated (hs : s ∈ C.U) (x : X) (hp : S.multiplier P x = 1) :
    ∃ t : ℂ → ℂ, AnalyticAt ℂ t s ∧ ∀ᶠ r in 𝓝 s,
      r ∈ C.U ∧ ∀ z, P.e (C.p (r,z)) = C.p (r,z+t r) := by
  obtain ⟨t,ht,he⟩ := C.germ hs (q := P.e ∘ C.line 0) (b := id)
    ((P.hol _).comp s (C.line_hol hs 0)) (by
      filter_upwards [C.isOpen.eventually_mem hs] with r hr
      exact (P.base _).trans (C.base _ hr 0)) rfl
  refine ⟨t,ht,?_⟩
  filter_upwards [C.isOpen.eventually_mem hs, he] with r hr h
  obtain ⟨b,hb⟩ := S.linear P hr x
  have hh : C.fibre r b = C.fibre r (t r) := by
    change P.e (C.fibre r 0) = C.fibre r (t r) at h
    simpa only [hb,mul_zero,add_zero] using h
  refine ⟨hr, fun z => ?_⟩
  change P.e (C.fibre r z) = C.fibre r (z+t r)
  rw [hb,hp,one_mul,add_comm z]
  exact C.change hr hh z

end Symplectic

end ArchimedeanHeightPairing.Elliptic
