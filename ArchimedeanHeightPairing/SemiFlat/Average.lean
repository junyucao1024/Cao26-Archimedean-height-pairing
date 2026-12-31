module

public import ArchimedeanHeightPairing.SemiFlat.Sheet
public import ArchimedeanHeightPairing.Fibration.Pairing
import Mathlib.Tactic

/-!
# The stable potential is the Haar mean on each regular fibre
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


variable {a : ℝ}

theorem mean_bound {g : ℂ → ℝ} (hg : Continuous g) (h : ∀ z, |g z| ≤ a) :
    |mean g| ≤ a := by
  rw [abs_le]
  constructor
  · exact (mean_const (-a)).symm.le.trans
      (integral_mono (integrable continuous_const) (integrable hg) (fun w => (abs_le.mp (h w)).1))
  · exact (integral_mono (integrable hg) (integrable continuous_const)
      (fun w => (abs_le.mp (h w)).2)).trans (mean_const a).le

@[expose] def point (C : Patch F) (s w : ℂ) := C.p (s,lin (C.τ s) w)

@[expose] def haar (C : Patch F) (f : X → ℝ) (s : ℂ) := mean (fun w => f (point C s w))

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem point_cont (hs : s ∈ C.U) : Continuous (point C s) := by
  rw [continuous_iff_continuousAt]
  intro w
  exact (C.hol _ hs _).continuousAt.comp (f := fun w => (s,lin (C.τ s) w))
    (continuousAt_const.prodMk_nhds (lin _).continuous.continuousAt)

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem point_period (hs : s ∈ C.U) (w : ℂ) (m n : ℤ) :
    point C s (m + n * Complex.I + w) = point C s w := by
  rw [point,point,map_add,lin_int]
  apply (C.periods _ hs _ _).mpr
  exact ⟨m,n,by ring⟩

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem point_iter (hs : s ∈ C.U) (ht : C.Translation P t) (w : ℂ) (n : ℕ) :
    P.e^[n] (point C s w) = point C s (betti (C.τ s) (n * t s) + w) := by
  rw [point,ht.iter hs,point,map_add,lin_betti (C.upper _ hs),add_comm]

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem haar_iter (hs : s ∈ C.U) (ht : C.Translation P t) (f : X → ℝ) (n : ℕ) :
    haar C (f ∘ P.e^[n]) s = haar C f s := by
  unfold haar
  simp_rw [Function.comp_apply,point_iter hs ht]
  exact mean_shift (fun w => f (point C s w)) (fun w m k => congrArg f (point_period hs w m k)) _

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem haar_remainder (hs : s ∈ C.U) (ht : C.Translation P t) (hf : Continuous f)
    (a : ℝ) (n : ℕ) :
    haar C (P.remainder f a n) s = (n:ℝ) * (haar C f s - a) := by
  induction n with
  | zero => simp [Over.remainder,haar,mean]
  | succ n ih =>
    have hg : Continuous (fun w => f (P.e^[n] (point C s w))) :=
      hf.comp ((P.hol.continuous.iterate n).comp (point_cont hs))
    have hk : Continuous (fun w => P.remainder f a n (point C s w)) :=
      continuous_finsetSum _ fun i _ =>
        (hf.comp ((P.hol.continuous.iterate i).comp (point_cont hs))).sub continuous_const
    have he : haar C (P.remainder f a (n+1)) s = haar C (P.remainder f a n) s +
        (haar C (f ∘ P.e^[n]) s - a) := by
      unfold haar
      simp only [Over.remainder,Finset.sum_range_succ,Function.comp_apply]
      exact (mean_add hk (hg.sub (continuous_const (y := a)))).trans
        (congrArg (_ + ·) ((mean_sub hg (continuous_const (y := a))).trans
          (congrArg (_ - ·) (mean_const a))))
    rw [he,ih,haar_iter hs ht,Nat.cast_succ]
    ring

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem stable_mean (hs : s ∈ C.U) (ht : C.Translation P t) (hf : Continuous f)
    (ha : F.Stable P f (s : Base) a) : haar C f s = a := by
  obtain ⟨K,_,hK⟩ := ha
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n,hn⟩ := exists_nat_gt (K / |haar C f s - a|)
  have hk : Continuous (fun w => P.remainder f a n (point C s w)) :=
    continuous_finsetSum _ fun i _ =>
      (hf.comp ((P.hol.continuous.iterate i).comp (point_cont hs))).sub continuous_const
  have hh : |haar C (P.remainder f a n) s| ≤ K :=
    mean_bound hk (fun w => hK (point C s w) (C.base _ hs _) n)
  rw [haar_remainder hs ht hf,abs_mul,Nat.abs_cast] at hh
  exact not_lt.mpr hh ((div_lt_iff₀ hp).mp hn)

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem potential_eq {k : Base → ℝ} (hs : s ∈ C.U) (ht : C.Translation P t)
    (hf : Continuous f) (hk : F.BasePotential P f k) :
    (fun z : ℂ => k z) =ᶠ[𝓝 s] haar C f := by
  filter_upwards [C.isOpen.eventually_mem hs] with w hw
  exact (stable_mean hw ht hf (hk.2 _ (C.regular _ hw))).symm

end ArchimedeanHeightPairing.SemiFlat
