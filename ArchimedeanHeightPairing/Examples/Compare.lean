module

public import ArchimedeanHeightPairing.Examples.Consequences
import Mathlib.Tactic

/-!
# Simultaneous realization of the two height obstructions
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Appendices
open Elliptic Hodge.Coordinates


open Weierstrass Embedded ArchimedeanHeightPairing.NonHolder.Core

theorem chart {n : ℕ} {hn : n = 1 ∨ n = 2}
    [ChartedSpace Plane (Weierstrass.Surface hn)]
    [IsManifold 𝓘(ℂ,Plane) ω (Weierstrass.Surface hn)]
    (H : Induced (Fin 35 → ℂ) Plane (Weierstrass.Surface hn))
    (c : (fibration H).Chart (↑(0:ℂ))) (M : Cubic.Marked n)
    {T : Over Plane (fibration H).π} (hT : (lifting H).Translation T) :
    TateChart (F := fibration H) T M.μ (fun s => s ^ n * M.ψ s) := by
  let A := (lifting H).cusp M
  refine ⟨A.p,?_⟩
  filter_upwards [isOpen_ball.eventually_mem (zero_mem_openDisk M.pos)] with s hs
  refine ⟨fun z hz => ⟨(A.localIso _ hs _ hz).contMDiffAt,A.base _ hs _ hz,?_⟩,
    fun h => ⟨norm_pos_iff.mpr (A.nz ⟨hs,h⟩),A.small _ ⟨hs,h⟩,A.onto _ ⟨hs,h⟩,A.deck _ ⟨hs,h⟩⟩⟩
  by_cases h : s = 0
  · subst s
    dsimp [A]
    rw [M.origin,Kodaira.center H c M hz,
      Kodaira.center H c M (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hz)]
    exact Kodaira.central_action H c hT hz
  exact (lifting H).action M hT ⟨hs,h⟩ hz

theorem examples {n : ℕ} (hn : n = 1 ∨ n = 2) : Appendices.Examples n := by
  let : CompactSpace (Weierstrass.Surface hn) := isCompact_iff_compactSpace.mp (compact hn)
  let : MeasurableSpace (Weierstrass.Surface hn) := borel _
  let : BorelSpace (Weierstrass.Surface hn) := ⟨rfl⟩
  obtain ⟨_c,_m,H,hR⟩ := explicit_K3 hn
  obtain ⟨hK,_,hu,M,T,δ,ε,c,_,hcount,hcrit,hr,_,hT,hδ,hc,_,_,_,hB,hC⟩ := hR
  obtain ⟨hord,⟨Ω,hΩ,hu'⟩,m,hm,heven,_,hglob⟩ := hC
  obtain ⟨S⟩ := hK.2.2.2.2.2.1
  have h₀ := zero_mem_openDisk M.pos
  refine ⟨Weierstrass.Surface hn,_,_c,_m,inferInstance,inferInstance,inferInstance,_,
    inferInstance,fibration H,T,c.region,c.family,δ,M.μ,M.ψ,
    hK.2.1,projective Subtype.val_injective H.hol H.injective,⟨S⟩,
    K3.cousin S hΩ (no_differential H),hu,hord,hδ,hr,hcount,hcrit,?_,
    M.multiplier.1.analyticOnNhd isOpen_ball _ h₀,M.origin,
    M.unit.1.analyticOnNhd isOpen_ball _ h₀,M.leading,chart H c M hT,?_,
    ⟨Ω,(normalized c).mpr ⟨hΩ,hu'⟩⟩,m,hm,heven,?_⟩
  · intro s hs
    rw [←hc]
    simpa only [image_singleton] using! c.range_eq (S := {s}) (by rintro _ rfl; exact hs)
  · obtain ⟨η,h,b,a,ha,he,hf,hd,hh,heq,hc',hl,hn'⟩ := hB.1
    exact ⟨η,h,a,b,ha,he,⟨hf,hd⟩,hh,heq,obstruction hc' hl hn'⟩
  intro Λ hω
  obtain ⟨hk,hmass⟩ := (normalized c).mp hω
  exact dynamics c (hglob Λ hk hmass)

end ArchimedeanHeightPairing.Appendices
