module

public import ArchimedeanHeightPairing.Symplectic.Period
public import Mathlib.Geometry.Manifold.Complex
import Mathlib.Tactic

/-!
# Character of the holomorphic two-form

Taking the ratio in a local holomorphic volume coordinate defines
a holomorphic scalar function on the whole surface. Use the maximum
principle for compact complex manifolds to make it a scalar.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {s w z : ℂ} {α β Ω : Form E X} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

namespace Symplectic

variable (S : Symplectic E X) (P : Over E F.π) {x : X} {v : Plane} {q : Plane → X}

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem compose {g : Plane → Plane} (hg : DifferentiableAt ℂ g v)
    (hq : ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω q (g v)) :
    S.jac (q ∘ g) v = S.jac q (g v) * Two.jac g v :=
  Two.chain hg (((S.c _).rep (S.cover _) hq).differentiableAt (by simp))

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem congr {p : Plane → X} (e : p =ᶠ[𝓝 v] q) : S.jac p v = S.jac q v := by
  unfold jac
  rw [e.eq_of_nhds]
  exact Two.congr (e.fun_comp _)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem coord (hx : v ∈ (S.c x).e.target) : S.jac (S.c x).e.symm v = 1 := by
  let d := S.c x
  have e : d.e ∘ d.e.symm =ᶠ[𝓝 v] id :=
    (d.e.open_target.eventually_mem hx).mono fun _ h => d.e.right_inv h
  rw [S.jac_chart (d.inv _ hx) (d.e.map_target hx), Two.congr e, Two.jac, fderiv_id, Two.det]
  simp [Two.horiz,Two.vert]

@[expose] def multiplier (x : X) :=
  S.jac (P.e ∘ (S.c x).e.symm) ((S.c x).e x)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem action (hq : ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω q v) :
    S.jac (P.e ∘ q) v = S.multiplier P (q v) * S.jac q v := by
  let d := S.c (q v)
  have hx : q v ∈ d.e.source := S.cover _
  rw [S.congr ((d.undo hx hq.continuousAt).symm.fun_comp P.e)]
  exact S.compose (q := P.e ∘ d.e.symm) ((d.rep hx hq).differentiableAt (by simp))
    ((P.hol _).comp _ (d.inv _ (d.e.map_source hx)))

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem local_multiplier {y : X} (hy : y ∈ (S.c x).e.source) :
    S.multiplier P y = S.jac (P.e ∘ (S.c x).e.symm) ((S.c x).e y) := by
  have hu := (S.c x).e.map_source hy
  rw [S.action P ((S.c x).inv _ hu),S.coord hu,mul_one,(S.c x).e.left_inv hy]

theorem hol_multiplier : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω (S.multiplier P) := by
  intro x
  let d := S.c x
  have hx : x ∈ d.e.source := S.cover _
  have h := S.analytic ((P.hol _).comp _ (d.inv _ (d.e.map_source hx)))
  refine ((h.contDiffAt.contMDiffAt).comp x (d.hol x hx)).congr_of_eventuallyEq ?_
  filter_upwards [d.e.open_source.eventually_mem hx] with y hy
  exact S.local_multiplier P hy

theorem same [CompactSpace X] [PreconnectedSpace X] (x y : X) :
    S.multiplier P x = S.multiplier P y :=
  ((S.hol_multiplier P).mdifferentiable (by simp)).apply_eq_of_compactSpace x y

end Symplectic
end Elliptic
end ArchimedeanHeightPairing
