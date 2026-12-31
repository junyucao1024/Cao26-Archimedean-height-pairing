module

public import ArchimedeanHeightPairing.Primitive.Sphere
public import ArchimedeanHeightPairing.Elliptic.Locus
public import ArchimedeanHeightPairing.Fibration.Classes
import Mathlib.Tactic

/-!
# The primitive defect of a fibrewise automorphism

All inputs in the projection step are geometric. The base form
can be any Kähler form on the sphere, including the explicit
Fubini–Study form.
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


variable {F : Surface E X} {P : Over E F.π} {γ : Form ℂ Base}

namespace Defect

theorem nonneg (hγ : γ.Positive) (w : TangentBundle 𝓘(ℂ,E) X) :
    0 ≤ (Form.pullback F.hol γ).eval w := by
  let u := tangentMap 𝓘(ℂ,E) 𝓘(ℂ) F.π w
  change 0 ≤ γ.eval ⟨u.proj,u.2⟩
  by_cases h : u.2 = 0
  · rw [h]
    have hh := γ.homogeneous u.proj 0 0
    simp at hh
    exact hh.ge
  exact (hγ _ _ h).le

theorem nonzero (F : Surface E X) (hγ : γ.Positive) :
    ∃ w, (Form.pullback F.hol γ).eval w ≠ 0 := by
  obtain ⟨s, hs⟩ := (dense_locus F).nonempty
  obtain ⟨x,hx⟩ := F.connected (s:Base) |>.nonempty
  have h : F.π x ∉ F.bad := by rw [show F.π x = (s:Base) from hx]; exact hs
  let v : TangentSpace 𝓘(ℂ) (F.π x) := (1:ℂ)
  have hv : v ≠ 0 := one_ne_zero (α := ℂ)
  obtain ⟨u,hu⟩ := F.regular x h v
  exact ⟨⟨x,u⟩,(hγ _ _ (hu.trans_ne hv)).ne'⟩

@[expose] def form (P : Over E F.π) (α : Form E X) (γ : Form ℂ Base) (c : ℝ)
    {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) :=
  P.push α - α - c • Form.pullback F.hol γ + Form.dd hf

variable {c : ℝ} {hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f}

theorem closed (ha : α.Closed) (hg : γ.Closed) : (form P α γ c hf).Closed := by
  have he := ((ha.push P).sub ha).sub ((hg.pullback F.hol).scale c)
  have hh := he.sub ((Form.closed_dd hf).scale (-1))
  convert hh using 1
  apply Form.ext_eval
  funext w
  simp only [form,Form.add_eval,Form.sub_eval,Form.smul_eval]
  ring

theorem split (hz : ∀ w, (form P α γ c hf).eval w = 0) : F.Split P α (c • γ) hf := by
  apply Form.ext_eval
  funext w
  have h := hz w
  rw [form,Form.add_eval,Form.sub_eval,Form.smul_eval] at h
  rw [Form.sub_eval (Form.pullback _ _)]
  change _ = c * (Form.pullback F.hol γ).eval w - (Form.dd hf).eval w
  linarith

variable [T2Space X] [CompactSpace X] [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]

theorem choose (S : Symplectic E X) (P : Over E F.π) (ha : α.Closed) (hg : γ.Kahler) :
    ∃ (c : ℝ) (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f),
      S.Negative (form P α γ c hf) := by
  obtain ⟨x,_⟩ := (F.connected (0:ℂ)).nonempty
  let : ConnectedSpace X := ⟨⟨x⟩⟩
  exact S.primitive (MetricForm.kahler F.kahler) ((ha.push P).sub ha)
    (hg.1.pullback F.hol) (nonneg hg.2) (nonzero F hg.2)

end Defect

end ArchimedeanHeightPairing.Elliptic
