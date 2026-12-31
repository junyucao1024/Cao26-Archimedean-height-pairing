module

public import ArchimedeanHeightPairing.Kodaira.TypeI
import Mathlib.Tactic

/-!
# The marked global sections and their values in the group law
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Kodaira

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core
open Elliptic (Base)
open ArchimedeanHeightPairing.Weierstrass

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}

variable {hn : n = 1 ∨ n = 2} {a c' : Base}

variable [ChartedSpace Plane (Surface hn)]
    [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)]
    (H : Induced (Fin 35 → ℂ) Plane (Surface hn))
    (c : (fibration H).Chart (↑(0:ℂ)))

open Shift Sign
variable {T : Over Plane (fibration H).π}


theorem section_smooth (hn : n = 1 ∨ n = 2) (b : Fin 2) (s : ℂ) :
    Smooth (W n b s) (forward.sectionPoint b s) := by
  by_cases h : b = 0 ∨ s = 0
  · exact forward.smooth_section hn h
  obtain ⟨hb,hs⟩ := not_or.mp h
  obtain rfl : b = 1 := by omega
  have hs' := inv_ne_zero hs
  have he := forward.transport_marked hn hs'
  rw [W_infty,← inv_inv s,←he]
  exact point_smooth (transport hn hs' (forward.marked hn s⁻¹))

theorem section_overlap (hn : n = 1 ∨ n = 2) (s : ℂ) (hs : s ≠ 0) :
    up hn 1 s⁻¹ (forward.sectionPoint 1 s⁻¹) = up hn 0 s (forward.sectionPoint 0 s) := by
  apply Subtype.ext
  rw [up_eq hn (section_smooth hn 1 _),←forward.point_marked hn s,
    up_infinite hn hs,forward.transport_marked]
  change embed n 1 s⁻¹ _ (direction n 1 _ _) = _
  rw [direction_infty]

@[expose] def markedSection : K3.Section (fibration H) where
  σ := fun s => up hn 0 s (forward.sectionPoint 0 s)
  σ' := fun w => up hn 1 w (forward.sectionPoint 1 w)
  finite := fun s => up_hol H contMDiffAt_id (forward.hol 0 s)
    (Eventually.of_forall (section_smooth hn 0))
  infinity := fun s => up_hol H contMDiffAt_id (forward.hol 1 s)
    (Eventually.of_forall (section_smooth hn 1))
  change := section_overlap hn
  base := fun s => base_up hn (section_smooth hn 0 s)

@[expose] def σ (L : K3.Section (fibration H)) : Base → Surface hn :=
  complete L.σ (L.σ' 0)

theorem σ_hol (L : K3.Section (fibration H)) : ContMDiff 𝓘(ℂ) 𝓘(ℂ,Plane) ω (σ H L) := by
  refine hol_complete L.finite (L.infinity 0) ?_
  intro s hs
  simpa only [inv_inv] using (L.change _ (inv_ne_zero hs)).symm

theorem σ_base (L : K3.Section (fibration H)) (z : Base) :
    (fibration H).π (σ H L z) = z := by
  have h : (fibration H).π ∘ σ H L = id :=
    Continuous.ext_on (OnePoint.denseRange_coe (X := ℂ)) ((fibration H).hol.continuous.comp
      (σ_hol H L).continuous) continuous_id (by rintro _ ⟨s,rfl⟩; exact L.base s)
  exact congrFun h z

theorem translates (hT : (lifting H).Translation T) (z : Base) :
    T.e (σ H (zeroSection H) z) = σ H (markedSection H) z := by
  have hf : T.e ∘ (zeroSection H).σ = (markedSection H).σ := by
    apply Continuous.ext_on (Elliptic.dense_locus (fibration H))
      (T.e.continuous.comp (zeroSection H).finite.continuous) (markedSection H).finite.continuous
    intro s hs
    have he := hT s ((lifting H).good s hs) 0 (forward.marked hn s) (marked_forward hn s)
    rw [point_zero,add_zero,point_marked] at he
    exact he
  have h : T.e ∘ σ H (zeroSection H) = σ H (markedSection H) :=
    Continuous.ext_on (OnePoint.denseRange_coe (X := ℂ)) (T.e.continuous.comp
      (σ_hol H (zeroSection H)).continuous) (σ_hol H (markedSection H)).continuous
      (by rintro _ ⟨s,rfl⟩; exact congrFun hf s)
  exact congrFun h z

theorem affine_section (s : ℂ) :
    σ H (markedSection H) ↑s = up hn 0 s (pair 2 (-4+s^6)) := by
  change up hn 0 s (forward.sectionPoint 0 s) = _
  rw [←point_marked _ hn s,marked_forward]

theorem infinite_section :
    σ H (markedSection H) OnePoint.infty = up hn 1 0 (pair 0 1) := by
  change up hn 1 0 (forward.sectionPoint 1 0) = _
  norm_num [sectionPoint,Sign.first,Sign.second,Sign.slope,Sign.sign]

end ArchimedeanHeightPairing.Kodaira
