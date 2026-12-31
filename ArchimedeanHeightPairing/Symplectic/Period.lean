module

public import ArchimedeanHeightPairing.Symplectic.Hamiltonian
import Mathlib.Tactic

/-!
# The first period in the symplectic normalization

The Jacobian of a torus chart is constant on each lifted fibre.
It is the first period a of the vertical Hamiltonian vector and
the pair (a, aτ) transforms by integral changes of basis.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {s w z : ℂ} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

variable {x : X} {u v : Plane} {p : Plane → X}

namespace Symplectic

variable (S : Symplectic E X) {C D : Patch F}

theorem compare (hs : s ∈ C.U) (hd : s ∈ D.U) {a : ℂ}
    (he : ∀ u, C.p (s,z+u) = D.p (s,w+a*u)) :
    S.jac C.p (s,z) = a * S.jac D.p (s,w) := by
  have e : C.p (s,z) = D.p (s,w) := by simpa using he 0
  let d := S.c (C.p (s,z))
  have hx : C.p (s,z) ∈ d.e.source := S.cover _
  have hy : D.p (s,w) ∈ d.e.source := e ▸ hx
  have e' : (fun u => d.e (C.p (s,z+1*u))) = fun u => d.e (D.p (s,w+a*u)) := by
    funext u
    rw [one_mul,he]
  have h₁ := d.slope hs hx 1
  rw [e', one_smul] at h₁
  have ht := h₁.unique (d.slope hd hy a)
  rw [d.vertical hs hx, d.vertical hd hy, ← mul_smul, ← e] at ht
  rw [S.jac_chart (C.hol s hs z) hx, S.jac_chart (D.hol s hd w) hy]
  exact smul_left_injective ℂ (d.regular hs hx) ht

variable [IsManifold 𝓘(ℂ, E) ω X]

@[expose] def first (C : Patch F) (s : ℂ) := S.jac C.p (s,0)

theorem hol_first (hs : s ∈ C.U) : AnalyticAt ℂ (S.first C) s :=
  (S.analytic (C.hol _ hs 0)).comp (f := fun w => (w,0))
    (analyticAt_id.prod analyticAt_const)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem first_ne (hs : s ∈ C.U) : S.first C s ≠ 0 := by
  obtain ⟨q,hq,he,_⟩ := C.localInverse _ hs 0
  exact S.nonzero (C.hol _ hs 0) hq he

theorem constant (hs : s ∈ C.U) (z : ℂ) : S.jac C.p (s,z) = S.first C s := by
  let g (w : ℂ) := S.jac C.p (s,w)
  have hg : Differentiable ℂ g := fun w =>
    ((S.analytic (C.hol _ hs w)).comp (f := fun u => (s,u))
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  have he (u v : ℂ) (h : C.fibre s u = C.fibre s v) : g u = g v := by
    have hh (b) : C.p (s,u+b) = C.p (s,v+1*b) := by rw [one_mul]; exact C.change hs h b
    simpa [g] using S.compare hs hs hh
  exact hg.apply_eq_apply_of_bounded (C.bounded hs hg.continuous he) z 0

theorem ratio (hs : s ∈ C.U) (hd : s ∈ D.U) {a b : ℂ}
    (he : ∀ u, C.fibre s u = D.fibre s (b+a*u)) :
    S.first C s = a * S.first D s := by
  have h (u) : C.p (s,0+u) = D.p (s,b+a*u) := by rw [zero_add]; exact he _
  rw [← S.constant hs 0, ← S.constant hd b, S.compare hs hd h]

theorem vertical (hs : s ∈ C.U) (hx : C.p (s,z) ∈ (S.c x).e.source) :
    fderiv ℂ ((S.c x).e ∘ C.p) (s,z) Two.vert =
      S.first C s • (S.c x).Z F ((S.c x).e (C.p (s,z))) := by
  rw [(S.c x).vertical hs hx, ← S.jac_chart (C.hol _ hs _) hx, S.constant hs z]

end Symplectic
end Elliptic
end ArchimedeanHeightPairing
