module

public import ArchimedeanHeightPairing.Weierstrass.Sections
import Mathlib.Tactic

/-!
# The elliptic fibrations and the resolution map over the smooth locus
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Weierstrass

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}

variable {hn : n = 1 ∨ n = 2} [ChartedSpace Plane (Surface hn)]
    [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)]
    (H : Induced (Fin 35 → ℂ) Plane (Surface hn))


@[expose] def start (hn : n = 1 ∨ n = 2) : Surface hn :=
  (data hn).point 0 (0,origin,direction n 0 0 origin)
    ((graph (arrow_origin _ _ _)).mpr ⟨on_origin _,rfl⟩)

/-- The inverse of the blowdown away from its centre. -/
@[expose] def up (hn : n = 1 ∨ n = 2) (b : Fin 2) (s : ℂ) (p : P2) : Surface hn :=
  into (Surface hn) (start hn) (embed n b s p (direction n b s p))

theorem up_eq (hn : n = 1 ∨ n = 2) (h : Smooth (W n b s) p) :
    up hn b s p = (data hn).point b (s,p,direction n b s p)
      ((graph (smooth_away h)).mpr ⟨h.on,rfl⟩) :=
  Subtype.ext (into_val ((data hn).mem ((graph (smooth_away h)).mpr ⟨h.on,rfl⟩)))

theorem up_point (hn : n = 1 ∨ n = 2) (hx : (s,p,e) ∈ resolved n b)
    (h : Smooth (W n b s) p) : up hn b s p = (data hn).point b (s,p,e) hx := by
  rw [up_eq hn h]
  exact (data hn).point_inj.mpr (by rw [((graph (smooth_away h)).mp hx).2])

theorem base_up (hn : n = 1 ∨ n = 2) (h : Smooth (W n b s) p) :
    (data hn).π (up hn b s p) = base b s := by
  rw [up_eq hn h]
  exact (data hn).π_point _

theorem up_inj (hn : n = 1 ∨ n = 2) (b : Fin 2) (s : ℂ) :
    InjOn (up hn b s) {p | Smooth (W n b s) p} := by
  intro p hp q hq he
  rw [up_eq hn hp,up_eq hn hq] at he
  exact congrArg (fun x : Raw => x.2.1) ((data hn).point_inj.mp he)

theorem up_onto (hn : n = 1 ∨ n = 2) (h : (W n 0 s).IsElliptic)
    (a : Surface hn) (ha : (data hn).π a = ↑s) :
    ∃ p, On (W n 0 s) p ∧ up hn 0 s p = a := by
  obtain ⟨p,e,hx,he⟩ := (data hn).finite (s := s) ha
  have hr : (s,p,e) ∈ resolved n 0 := hx
  have hp : On (W n 0 s) p := on hr
  have hs : Smooth (W n 0 s) p := hp.smooth
  have hu := up_point (b := 0) (s := s) (p := p) (e := e) hn hr hs
  exact ⟨p,hp,hu.trans he⟩

include H

omit [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)] in
theorem submersion_of_coordinates (h : x ∈ resolved n b) (hs : Submersive n b x)
    (hb : b = 0 ∨ x.1 = 0) :
    Function.Surjective (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ) (data hn).π ((data hn).point b x h)) := by
  obtain ⟨g,hg,he,hr⟩ := hs.section
  let a := (data hn).point b x h
  have hu : ∀ᶠ z in 𝓝 x.1, chart n b (g z) ∈ Surface hn :=
    hr.mono (fun _ hy => (data hn).mem hy.1)
  have hm := H.into_hol a ((chart_hol n b _).comp _ hg) hu
  refine section_criterion ((data hn).hol H _) hm ?_ ?_ hb
  · apply Subtype.ext
    exact (into_val hu.self_of_nhds).trans (congrArg (chart n b) he)
  filter_upwards [hr,hu] with z hz hz'
  have ht : (into (Surface hn) a ∘ (chart n b ∘ g)) z = (data hn).point b (g z) hz.1 :=
    Subtype.ext (into_val hz')
  rw [Function.comp_apply,ht]
  exact ((data hn).π_point hz.1).trans (congrArg (base b) hz.2)

omit [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)] in
theorem submersion_at (h : x ∈ resolved n b) (hs : Smooth (W n b x.1) x.2.1)
    (hb : b = 0 ∨ x.1 = 0) :
    Function.Surjective (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ) (data hn).π ((data hn).point b x h)) :=
  submersion_of_coordinates H h (smooth_coordinates h hs) hb

omit [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)] in
theorem submersion (a : Surface hn) (ha : (data hn).π a ∉ bad n) :
    Function.Surjective (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ) (data hn).π a) := by
  by_cases he : (data hn).π a = OnePoint.infty
  · obtain ⟨p,e,h,rfl⟩ := (data hn).infinite he
    let := infinity_elliptic hn
    exact submersion_at H h (on h).smooth (Or.inr rfl)
  obtain ⟨s,hs⟩ := OnePoint.ne_infty_iff_exists.mp he
  have hπ : (data hn).π a = ↑s := hs.symm
  rw [hπ,mem_bad,not_not] at ha
  obtain ⟨p,e,h,rfl⟩ := (data hn).finite hπ
  let h' : (W n 0 s).IsElliptic := ha
  exact submersion_at H h (on h).smooth (Or.inl rfl)

@[expose] def fibration : Elliptic.Surface Plane (Surface hn) where
  coordinates := (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm
  π := (data hn).π
  hol := (data hn).hol H
  connected := connected hn
  bad := bad n
  finite := bad_finite hn
  regular := submersion H
  frames := Polarization.frames Plane (Subtype.val : Surface hn → Scroll.Space)
  kahler := kahler hn H

omit [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)] in
theorem total_connected : ConnectedSpace (Surface hn) := by
  let : CompactSpace (Surface hn) := isCompact_iff_compactSpace.mp (compact hn)
  exact connected_total ((data hn).hol H).continuous (connected hn)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M]
    [ChartedSpace E M] {z : M}


omit [IsManifold 𝓘(ℂ,Plane) ω (Surface hn)] in
theorem up_hol {a : M → ℂ} {f : M → P2}
    (ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω a z) (hf : ContMDiffAt 𝓘(ℂ,E) P ω f z)
    (hs : ∀ᶠ y in 𝓝 z, Smooth (W n b (a y)) (f y)) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Plane) ω (fun y => up hn b (a y) (f y)) z := by
  have hh := direction_hol ha hf (smooth_away hs.self_of_nhds)
  apply H.into_hol (start hn) (embed_hol n b ha hf hh)
  filter_upwards [hs] with y hy
  exact (data hn).mem ((graph (smooth_away hy)).mpr ⟨hy.on,rfl⟩)

@[expose] def lifting : Lifting (fibration H) n where
  order := hn
  lift := up hn 0
  base := fun _ _ h => base_up hn (b := 0) h
  inj := up_inj hn 0
  onto := fun _ => up_onto hn
  good := fun _ hs => by
    by_contra he
    exact hs (mem_bad.mpr he)
  hol := fun _ _ hf hs => up_hol H (b := 0) contDiffAt_fst.contMDiffAt hf hs

theorem uniformized : Elliptic.Uniformized (fibration H) := (lifting H).uniformized

end ArchimedeanHeightPairing.Weierstrass
