module

public import ArchimedeanHeightPairing.Lelong.Disc
public import ArchimedeanHeightPairing.Surface.Cutoff
import Mathlib.Tactic

/-!
# Logarithmic metric germs on a smooth curve

Only the order and the curvature of the smooth part of each germ enter
the formula. In particular no choice of sheet is needed at ramification.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing
namespace Lelong

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {D : Degeneration E X 1} {s : ℂ} {x : level D.π s} {q : ℂ → level D.π s}
    {z : ℂ} {Z : Cycle (level D.π s)} {H v b u : level D.π s → ℝ}

@[expose] def Germ (D : Degeneration E X 1) (s : ℂ) (Z : Cycle (level D.π s))
    (H b : level D.π s → ℝ) : Prop :=
  ∀ q : ℂ → level D.π s, Disc E q 0 → ∃ g : ℂ → ℝ, SmoothNear ℂ g 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), (z ≠ 0 → H (q z) = g z + (Z (q 0) : ℝ) * ell z) ∧
      ∀ V ∈ D.frames, (q z).val ∈ V.domain → areaFactor V q z * b (q z) = dd g z

structure Chart (D : Degeneration E X 1) (s : ℂ) (Z : Cycle (level D.π s))
    (H b : level D.π s → ℝ) where
  p : ℂ → level D.π s
  r : ℝ
  pos : 0 < r
  small : r ≤ 1/2
  V : Frame X
  frame : V ∈ D.frames
  valid : ∀ z ∈ closedBall (0 : ℂ) r, Disc E p z ∧ (p z).val ∈ V.domain
  inj : InjOn p (closedBall 0 r)
  isolated : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → p z ∉ Z.support
  g : ℂ → ℝ
  smooth : ContDiff ℝ ∞ g
  eq : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → H (p z) = g z + (Z (p 0) : ℝ) * ell z
  curv : ∀ z ∈ ball (0 : ℂ) r, areaFactor V p z * b (p z) = dd g z

namespace Chart

variable (P : Chart D s Z H b)

@[expose] def K := ball (0 : ℂ) P.r

@[expose] def window := P.p '' P.K

theorem center : (0 : ℂ) ∈ P.K := mem_ball_self P.pos

theorem disc (z) (hz : z ∈ P.K) : Disc E P.p z :=
  (P.valid z (ball_subset_closedBall hz)).1

theorem domain (z) (hz : z ∈ P.K) : (P.p z).val ∈ P.V.domain :=
  (P.valid z (ball_subset_closedBall hz)).2

theorem injective : InjOn P.p P.K := P.inj.mono ball_subset_closedBall

theorem exists_window [T2Space X] [IsManifold 𝓘(ℂ, E) ω X]
    (G : MetricFibre D s) (h : Germ D s Z H b) (x : level D.π s) :
    ∃ P : Chart D s Z H b, P.window ∈ 𝓝 x := by
  obtain ⟨q, hq, rfl, hn⟩ := centered_disc G x
  obtain ⟨V, hv, hx⟩ := D.kahler.cover (q 0).val
  obtain ⟨g, hg, he⟩ := h q hq
  obtain ⟨f, hf, hf'⟩ := hg.extend
  obtain ⟨U, hu, hi⟩ := locally_injective hq
  let S := (Z.support : Set (level D.π s)) \ {q 0}
  have hs : Sᶜ ∈ 𝓝 (q 0) := (show S.Finite from Z.support.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds
    (by simp [S])
  have h₀ : ∀ᶠ z in 𝓝 (0 : ℂ), Disc E q z ∧ (q z).val ∈ V.domain ∧ z ∈ U ∧
      q z ∉ S ∧ z ∈ closedBall (0 : ℂ) (1/2) ∧
      (z ≠ 0 → H (q z) = f z + (Z (q 0) : ℝ) * ell z) ∧
      areaFactor V q z * b (q z) = dd f z := by
    filter_upwards [disc_near hq, hq.1.continuousAt (V.isOpen.mem_nhds hx), hu,
      hq.continuousAt hs, closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1/2 by norm_num),
      he, hf'.eventuallyEq_nhds] with z hz hx hu hs ht he hf
    exact ⟨hz, hx, hu, hs, ht, by rw [hf.eq_of_nhds]; exact he.1,
      (he.2 V hv hx).trans (minusDDC_congr hf.symm 1)⟩
  obtain ⟨r, hr, ha⟩ := nhds_basis_closedBall.mem_iff.mp h₀
  have hh := hi.mono (show closedBall 0 r ⊆ U from fun _ hz => (ha hz).2.2.1)
  have hr' : r ≤ 1/2 := by
    have ht := (ha (show (r : ℂ) ∈ closedBall (0 : ℂ) r by
      simp [mem_closedBall, abs_of_pos hr])).2.2.2.2.1
    simpa [mem_closedBall, abs_of_pos hr] using ht
  refine ⟨⟨q, r, hr, hr', V, hv, fun z hz => ⟨(ha hz).1, (ha hz).2.1⟩, hh, ?_,
    f, contMDiff_iff_contDiff.mp hf, fun z hz => (ha (ball_subset_closedBall hz)).2.2.2.2.2.1,
    fun z hz => (ha (ball_subset_closedBall hz)).2.2.2.2.2.2⟩, hn r hr⟩
  intro z hz hne hm
  exact (ha (ball_subset_closedBall hz)).2.2.2.1
    ⟨hm, fun he => hne (hh (ball_subset_closedBall hz) (mem_closedBall_self hr.le) he)⟩

end Chart
end Lelong
end ArchimedeanHeightPairing
