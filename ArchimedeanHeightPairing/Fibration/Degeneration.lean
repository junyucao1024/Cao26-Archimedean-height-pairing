module

public import ArchimedeanHeightPairing.Fibration.Family
-- Use the same TopCat.of.chartedSpace instance as the independent statements.
public import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Tactic

/-!
# The degeneration and automorphism in disc coordinates
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {π : X → B} {b : B} {s : ℂ} {α β Ω : Form E X} {f : X → ℝ}

theorem Form.ext_eval {α β : Form E X} (h : α.eval = β.eval) : α = β := by
  cases α
  cases β
  congr

namespace Fibration

variable {F : Fibration E X B}

namespace Chart

variable (c : F.Chart b)

omit [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ) ω B] in
theorem submersion (x : c.region) (hn : c.base x ≠ 0) :
    Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) c.base x) := by
  have hy : F.π x.val ∈ c.U := x.property
  have hg := F.regular x.val (c.good _ hy (mt (c.eq_zero hy).mpr hn))
  have h := (c.forward _ hy).mdifferentiableAt (by simp)
  have h₁ := (F.hol x.val).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) Subtype.val x :=
    (contMDiff_subtypeVal x).mdifferentiableAt one_ne_zero
  change Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) (c.z ∘ F.π ∘ Subtype.val) x)
  rw [mfderiv_comp x h (h₁.comp x h₂), mfderiv_comp x h₁ h₂,
    TauCeti.Manifold.mfderiv_subtype_val]
  exact (c.toBaseDisc.submersion hy).comp (hg.comp
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℂ, E)) x).surjective)

variable [CompactSpace X] [T2Space B]

@[expose] def family : Degeneration E c.region 1 where
  coordinates := F.coordinates
  π := c.base
  holomorphic x := (c.forward _ x.property).comp x ((F.hol _).comp x (contMDiff_subtypeVal x))
  disc x := c.bound _ x.property
  proper r _ hr := c.proper r hr
  connected := c.connected
  submersion := c.submersion
  frames := Restrict.frame c.region '' F.frames
  kahler := Restrict.background c.region F.kahler

@[expose] def restrict (α : Form E X) : Form E c.region :=
  Form.pullback contMDiff_subtypeVal α

@[expose] def localMap (P : Over E F.π) (x : c.region) : c.region :=
  ⟨P.e x.val, show F.π (P.e x.val) ∈ c.U by rw [P.base]; exact x.property⟩

omit [CompactSpace X] [T2Space B] [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ) ω B] in
theorem local_hol (P : Over E F.π) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω (c.localMap P) :=
  ContMDiff.restrict_of_val_eq P.hol (fun _ => rfl)

@[expose] def action (P : Over E F.π) : Over E c.family.π where
  e := {
    toFun := c.localMap P
    invFun := c.localMap P.flip
    left_inv x := Subtype.ext (P.e.symm_apply_apply x.val)
    right_inv x := Subtype.ext (P.e.apply_symm_apply x.val)
    continuous_toFun := (c.local_hol P).continuous
    continuous_invFun := (c.local_hol P.flip).continuous }
  hol := c.local_hol P
  inv := c.local_hol P.flip
  base x := congrArg c.z (P.base x.val)

omit [IsManifold 𝓘(ℂ) ω B] in
theorem restrict_push (P : Over E F.π) (α : Form E X) :
    c.restrict (P.push α) = (c.action P).push (c.restrict α) := by
  suffices h : (c.restrict (P.push α)).eval = ((c.action P).push (c.restrict α)).eval by
    exact Form.ext_eval h
  funext w
  change α.eval (tangentMap _ _ P.e (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) Subtype.val w)) =
    α.eval (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) Subtype.val (tangentMap _ _ (c.action P).e w))
  rw [← tangentMap_comp_at _ (P.hol.mdifferentiable (by simp) _) (contMDiff_subtypeVal.mdifferentiable
      one_ne_zero _), ← tangentMap_comp_at _ (contMDiff_subtypeVal.mdifferentiable one_ne_zero _)
        ((c.action P).hol.mdifferentiable (by simp) _)]
  rfl

end Chart
end Fibration
end ArchimedeanHeightPairing
