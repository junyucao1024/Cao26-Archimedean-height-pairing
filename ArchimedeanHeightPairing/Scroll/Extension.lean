module

public import ArchimedeanHeightPairing.Embedded.Extension
public import ArchimedeanHeightPairing.Scroll.Projection
import Mathlib.Tactic

/-!
# Descent of a fibrewise map from local ambient formulas
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Scroll

open ArchimedeanHeightPairing.Cubic Polarization Projectivization


variable {n : ℕ} {b d : Fin 2} {i j : Fin 3} {s w : ℂ} {p e : P2}

open Embedded

variable {x y : Raw} {z : Space}


namespace Data

variable (D : Data n)

theorem extension {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [ChartedSpace B D.points] [IsManifold 𝓘(ℂ,B) ω D.points]
    (H : Induced (Fin 35 → ℂ) B D.points) (hs : IsClosed D.points)
    {G : D.points → D.points → Prop} (hd : Dense {a | ∃ c, G a c})
    (h : ∀ b, ∀ x ∈ D.patch b, (b = 0 ∨ x.1 = 0) →
      ∃ F : Raw → Space, ContMDiffAt R J ω F x ∧
      ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ D.patch b, ∀ z, G (D.point b y hy) z → F y = z.val) :
    ∃ T : D.points → D.points, ContMDiff 𝓘(ℂ,B) 𝓘(ℂ,B) ω T ∧ ∀ a c, G a c → T a = c := by
  apply Embedded.extension H hs hd
  intro a
  have hrep : ∃ b, ∃ x, ∃ hx : x ∈ D.patch b, D.point b x hx = a ∧ (b = 0 ∨ x.1 = 0) := by
    by_cases he : D.π a = OnePoint.infty
    · obtain ⟨p,e,hx,he⟩ := D.infinite he
      exact ⟨1,_,hx,he,Or.inr rfl⟩
    obtain ⟨s,h₀⟩ := OnePoint.ne_infty_iff_exists.mp he
    obtain ⟨p,e,hx,he⟩ := D.finite h₀.symm
    exact ⟨0,_,hx,he,Or.inl rfl⟩
  obtain ⟨b,x,hx,rfl,hb⟩ := hrep
  obtain ⟨F,hF,he⟩ := h b x hx hb
  obtain ⟨i,hi⟩ := exists_coord x.2.1
  obtain ⟨j,hj⟩ := exists_coord x.2.2
  have ha := D.germ hx hi hj
  have hc := ha.inv.comp (f := (Subtype.val : D.points → Space)) (D.point b x hx) (H.hol _)
  refine ⟨_,hF.comp_of_eq hc ha.at_center,?_⟩
  have ht : Tendsto (extract b i j ∘ Subtype.val) (𝓝 (D.point b x hx)) (𝓝 x) := by
    have ht := hc.continuousAt.tendsto
    rwa [Function.comp_apply,show (D.point b x hx).val = chart n b x from rfl,ha.at_center] at ht
  filter_upwards [ht.eventually he,(H.hol (D.point b x hx)).continuousAt.eventually ha.right]
    with a hu hr z hz
  have hv := hr a.property
  have e : a = D.point b _ hv.1 := Subtype.ext hv.2.symm
  exact hu hv.1 z (Eq.mp (congrArg (fun w => G w z) e) hz)

end Data

end ArchimedeanHeightPairing.Scroll
