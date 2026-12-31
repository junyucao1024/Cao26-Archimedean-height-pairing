module

public import ArchimedeanHeightPairing.SemiFlat.Pair
public import ArchimedeanHeightPairing.Current.Weak
public import ArchimedeanHeightPairing.Ricci.Tangent
import Mathlib.Tactic

/-!
# The local current identity on all test functions, including the central fibre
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

open ArchimedeanHeightPairing.NonHolder.Core ArchimedeanHeightPairing.NonHolder.Modulus ArchimedeanHeightPairing.NonHolder.AppendixC InnerProductSpace

variable {n m : ℕ} {ε δ : ℝ} {μ ψ : ℂ → ℂ}
    {γ : Form ℂ Base} {k g : Base → ℝ} {hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f}
    {d : F.Chart (↑(0 : ℂ))}


/-- Tests lying over a disc in the affine chart. -/
@[expose] def OverDisc (F : Surface E X) (Q : Current.Test E X) (ε : ℝ) : Prop :=
  ∀ z ∈ Q.K, F.π (Q.p z) ∈ ((↑) : ℂ → Base) '' openDisk ε

/-- Weak convergence to the pullback of ddᶜ of a base potential.
The test curvature operator uses minus-ddᶜ. -/
@[expose] def LocalLimit (P : Over E F.π) (Ω : Form E X) (ε : ℝ) (v : ℂ → ℝ) : Prop :=
  ∀ Q : Current.Test E X, OverDisc F Q ε →
    Tendsto (fun n : ℕ => Q.read (P.transport n Ω) / (n:ℝ)^2) atTop
      (𝓝 (-Q.curvature (v ∘ Sphere.affineChart ∘ F.π)))

variable {Q : Current.Test E X}

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem OverDisc.mono (hQ : OverDisc F Q δ) (hle : δ ≤ ε) : OverDisc F Q ε :=
  fun z hz => image_mono (openDisk_mono hle) (hQ z hz)

theorem Primitive.smoothNear (hg : Primitive γ g ε) (hQ : OverDisc F Q ε) :
    ∀ z ∈ Q.K, SmoothNear Plane (g ∘ F.π ∘ Q.p) z := by
  intro z hz
  have hm := (F.hol _).continuousAt.comp (Q.hol _ hz).continuousAt
  filter_upwards [Q.hol_near hz,hm.eventually
    ((OnePoint.isOpenMap_coe _ isOpen_ball).eventually_mem (hQ z hz))] with w hw hw'
  obtain ⟨u,hu,he⟩ := hw'
  exact (hg.smooth u hu).comp_of_eq (hol_smooth ((F.hol _).comp w hw)) he.symm

theorem Primitive.read (hg : Primitive γ g ε) (hQ : OverDisc F Q ε) :
    Q.read (Form.pullback F.hol γ) = Q.curvature (g ∘ F.π) := by
  change _ = ∫ z, Q.L z * (g ∘ F.π ∘ Q.p) z
  rw [← Q.parts (hg.smoothNear hQ)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ Q.K
  · obtain ⟨u,hu,he⟩ := hQ z hz
    have h := hg.smooth u hu
    have ha := hg.exact' u hu
    rw [he] at h ha
    dsimp only
    rw [Form.pullback_apply F.hol _ (Q.hol _ hz),
      test_vector ((F.hol _).comp _ (Q.hol _ hz)) h ha Q.v]
  · simp [(Q.off hz).1]

variable [CompactSpace X]

theorem Primitive.limit (hg : Primitive γ g ε)
    (he : F.Split P (P.push Ω - Ω) γ hf) (hk : F.BasePotential P f k)
    {v : ℂ → ℝ} (hle : δ ≤ ε)
    (hv : ∀ s ∈ openDisk δ, (1/2:ℝ) * (localPotential g s + k s) = v s) :
    LocalLimit P Ω δ v := by
  intro Q hQ
  have h := Q.weak he hk
  suffices Q.limit F γ k / 2 = -Q.curvature (v ∘ Sphere.affineChart ∘ F.π) by rwa [← this]
  have hQ' := hQ.mono hle
  have hi : Integrable (fun z => Q.L z * (g ∘ F.π) (Q.p z)) :=
    Q.integrable_mul Q.continuous_L Q.support_L
      (fun z hz => (hg.smoothNear hQ' z hz).self.continuousAt)
  have hj := Q.curvature_integrable (hk.1.comp F.hol.continuous)
  rw [Current.Test.limit,hg.read hQ']
  unfold Current.Test.curvature
  rw [← integral_sub hi hj,← integral_div,← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ Q.K
  · obtain ⟨s,hs,hu⟩ := hQ z hz
    simp only [Function.comp_apply,← hu,Sphere.affineChart_coe,← hv s hs,localPotential]
    ring
  · simp [(Q.off hz).2]

end ArchimedeanHeightPairing.SemiFlat
