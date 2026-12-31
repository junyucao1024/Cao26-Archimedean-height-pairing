module

public import ArchimedeanHeightPairing.Symplectic.Speed
import Mathlib.Tactic

/-!
# Flat nearby fibres force equal component multiplicities

Compare the two generic charts on the common arc s + t^(mn). The
squared lengths vanish with respective orders 2n(m−1) and 2m(n−1).
Equality forces m = n. Thus one only needs absence of multiple fibres,
without invoking a list of the configurations of Kodaira.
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

open Two

variable {m n : ℕ} {v : Plane}

namespace Branch

variable (S : Symplectic E X) (R : Branch F s m)

theorem unique_exponent {a b : ℂ → ℝ} (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (h : 0 < a 0) (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖^m * a z = ‖z‖^n * b z) : n ≤ m := by
  by_contra! hn
  have ht : Tendsto (fun z => ‖z‖^(n-m) * b z) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    simpa [zero_pow (Nat.sub_pos_of_lt hn).ne'] using!
      (((continuousAt_id (x := (0:ℂ))).norm.pow (n-m)).mul hb).continuousWithinAt
        (s := {(0:ℂ)}ᶜ) |>.tendsto
  have h' : Tendsto a (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin,he] with z hz e
    apply mul_left_cancel₀ (pow_ne_zero m (norm_ne_zero_iff.mpr hz))
    rw [← mul_assoc, ← pow_add,Nat.add_sub_of_le hn.le,e]
  exact h.ne (tendsto_nhds_unique h' ha.continuousWithinAt.tendsto)

@[expose] def arc (n : ℕ) (z : ℂ) : Plane := (z^n,0)

theorem lim_arc (hn : 0 < n) : Tendsto (arc n) (𝓝 (0:ℂ)) (𝓝 0) := by
  have h : Continuous (arc n) := (continuous_id.pow n).prodMk continuous_const
  simpa [arc,zero_pow hn.ne',Prod.mk_zero_zero] using h.tendsto 0

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem regular_arc (F : Surface E X) (s : ℂ) (hn : 0 < n) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), s + z^n ∈ locus F := by
  have ht : Tendsto (fun z => s + z^n) (𝓝[≠] (0:ℂ)) (𝓝[≠] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [zero_pow hn.ne'] using! tendsto_nhdsWithin_of_tendsto_nhds
        (s := {(0:ℂ)}ᶜ) (((continuous_const (y := s)).add (continuous_id.pow n)).tendsto (0:ℂ))
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun e : s + z^n = s => pow_ne_zero n hz (add_eq_left.mp e)
  exact ht.eventually ((nhdsNE_le_cofinite _) (finite_punctures F).compl_mem_cofinite)

variable (hu : Uniformized F) (hΩ : Ω.Positive) (h : ∀ C : Patch F, ∀ w ∈ C.U, C.Flat Ω w)
include R S hu hΩ h

theorem compare (T : Branch F s n) : n ≤ m := by
  have hp := R.pos
  have hq := T.pos
  have e : ∀ᶠ z in 𝓝[≠] (0:ℂ),
      ‖z‖^(n*(2*(m-1))) * R.speed S Ω (arc n z) =
      ‖z‖^(m*(2*(n-1))) * T.speed S Ω (arc m z) := by
    filter_upwards [tendsto_nhdsWithin_of_tendsto_nhds (lim_arc hq) |>.eventually (R.order S Ω),
      tendsto_nhdsWithin_of_tendsto_nhds (lim_arc hp) |>.eventually (T.order S Ω),
      regular_arc F s (Nat.mul_pos hq hp)] with z hv hw hz
    obtain ⟨C,hc⟩ := hu _ hz
    have hx := hv.2.1
    have hy := hw.2.1
    simp only [arc,← pow_mul,mul_comm m n] at hx hy
    have hh := S.same_length hc (h _ _ hc) hv.1 hw.1 hx hy
    simpa only [arc,norm_pow,← pow_mul] using hv.2.2.symm.trans (hh.trans hw.2.2)
  have hc := unique_exponent
    (a := R.speed S Ω ∘ arc n) (b := T.speed S Ω ∘ arc m)
    (by simpa [ContinuousAt, arc, zero_pow hq.ne'] using! (R.continuous S Ω).tendsto.comp (lim_arc hq))
    (by simpa [ContinuousAt, arc, zero_pow hp.ne'] using! (T.continuous S Ω).tendsto.comp (lim_arc hp))
    (by simpa [arc,zero_pow hq.ne'] using! R.positive S hΩ) e
  rw [← mul_assoc,← mul_assoc,Nat.mul_sub,Nat.mul_sub] at hc
  simp only [mul_one] at hc
  have hmn : m * 2 * n = n * 2 * m := by ring
  have hm : m * 2 ≤ m * 2 * n := Nat.le_mul_of_pos_right _ hq
  have hn : n * 2 ≤ n * 2 * m := Nat.le_mul_of_pos_right _ hp
  omega

end Branch
end Elliptic
end ArchimedeanHeightPairing
