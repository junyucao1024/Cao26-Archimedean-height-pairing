module

public import ArchimedeanHeightPairing.Smooth.Rows
import Mathlib.Tactic

/-!
# No nonzero invariant vector on the compact parameter space

An invariant vector must agree on duplicate samples. Descend it to
the genuine fibre, transfer the integral operator and apply the
maximum principle there.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Regular

open MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s t : ℂ} {V : Frame X} {α β : Form E X}
    {a b u : level D.π t → ℝ} {p : X → ℝ}

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

namespace Cover.Good

open Sections

variable {H : Cover D s} (ht : H.Good t)
include ht

theorem integral_row (G : MetricFibre D t) (x : X) {r w : C(H.B,ℝ)}
    (hr : ∀ b, r b = H.row x t b) (hc : Continuous u) (hw : ∀ b, w b = u (ht.fibre b)) :
    H.L (r * w) = ∫ y, (H.M x y.val - 1) * u y ∂G.volume := by
  apply ht.integrate G (r * w) (((ht.continuous_M x).sub continuous_const).mul hc)
  intro b
  rw [mul_apply, hr, hw, row, mul_assoc]
  rfl

theorem apply_operator (G : MetricFibre D t) (b : H.B) {w : C(H.B,ℝ)}
    (hc : Continuous u) (hw : ∀ b, w b = u (ht.fibre b)) :
    operator H.L (pack H.k t) w b =
      ∫ y, (H.M (H.point t b) y.val - 1) * u y ∂G.volume :=
  ht.integral_row G _ (r := (pack H.k t).curry b)
    (fun c => ht.matrix.packed.self_of_nhds (b,c)) hc hw

theorem kernel (w : C(H.B,ℝ))
    (he : ∀ b, operator H.L (pack H.k t) w b = w b) : w = 0 := by
  have hh (b c : H.B) (hb : ht.fibre b = ht.fibre c) : w b = w c := by
    have heq : (pack H.k t).curry b = (pack H.k t).curry c := by
      ext a
      have hx : H.point t b = H.point t c := congrArg Subtype.val hb
      change pack H.k t (b,a) = pack H.k t (c,a)
      rw [ht.matrix.packed.self_of_nhds, ht.matrix.packed.self_of_nhds, k, k, hx]
    rw [← he b, ← he c, Sections.apply, Sections.apply, heq]
  obtain ⟨v,hv,hve⟩ := ht.descend w.continuous hh
  obtain ⟨G⟩ := D.metric ht.ne ht.norm
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  have hz : v = 0 := by
    apply maximum (μ := G.g.volume) (M := fun x y => H.M x.val y.val) hv
      (fun x => ht.continuous_M x.val) (fun x => ht.nonneg_M x.val) ht.diagonal (ht.mass G)
    intro x
    obtain ⟨b,rfl⟩ := ht.surj x
    exact (ht.apply_operator G b hv (fun b => (hve b).symm)).symm.trans
      ((he b).trans (hve b).symm)
  ext b
  rw [← hve,hz]
  rfl

theorem integral_eq (G : MetricFibre D t) (ha : IsDensity α D t a)
    (hc : Continuous u) (hu : TraceEq E 1 D.π D.frames t u (fun x => -(2 * Real.pi) * a x))
    (hz : (∫ y, u y ∂G.volume) = 0)
    (x : level D.π t) :
    u x - (∫ y, (H.M x.val y.val - 1) * u y ∂G.volume) = H.g α x.val := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hi : Integrable (fun y : level D.π t => H.M x.val y.val * u y) G.volume :=
    Poisson.integrable G.g ((ht.continuous_M x.val).mul hc)
  simp only [sub_mul,one_mul]
  rw [integral_sub hi (Poisson.integrable G.g hc), hz, sub_zero]
  exact ht.equation G ha hc hu x

end Cover.Good

end ArchimedeanHeightPairing.Regular
