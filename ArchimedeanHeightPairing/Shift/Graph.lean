module

public import ArchimedeanHeightPairing.Shift.Local
public import ArchimedeanHeightPairing.Scroll.Extension
import Mathlib.Tactic

/-!
# Translation on the regular locus, expressed in both trivializations
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Shift

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.Weierstrass

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}


variable {hn : n = 1 ∨ n = 2} {δ : Sign}

namespace Sign


@[expose] def Graph (δ : Sign) (hn : n = 1 ∨ n = 2) (a z : Surface hn) : Prop :=
  ∃ s : ℂ, (model n s).IsElliptic ∧ ∃ c : (model n s).toAffine.Point,
    up hn 0 s (point c) = a ∧ up hn 0 s (point (δ.marked hn s + c)) = z

@[expose] def Restriction (δ : Sign) (n : ℕ) (b : Fin 2) (x : Raw) (z : Scroll.Space) : Prop :=
  x.1 ≠ 0 ∧ ∃ a c : (W n b x.1).toAffine.Point,
    point a = δ.sectionPoint b x.1 ∧ point c = x.2.1 ∧
    embed n b x.1 (point (a+c)) (direction n b x.1 (point (a+c))) = z

theorem Graph.flip {a z : Surface hn} (h : δ.Graph hn a z) : δ.flip.Graph hn z a := by
  obtain ⟨s,hs,c,rfl,rfl⟩ := h
  exact ⟨s,hs,_,rfl,by rw [marked_flip,neg_add_cancel_left]⟩

theorem Graph.base {a z : Surface hn} (h : δ.Graph hn a z) :
    (data hn).π z = (data hn).π a := by
  obtain ⟨s,_,c,rfl,rfl⟩ := h
  exact (base_up hn (b := 0) (s := s) (point_smooth (δ.marked hn s + c))).trans
    (base_up hn (b := 0) (s := s) (point_smooth c)).symm

theorem direction_infty (n : ℕ) (s : ℂ) (p : P2) : direction n 1 s p = p := by
  simp [direction,arrow,exceptional]

theorem finite_restriction (δ : Sign) (hn : n = 1 ∨ n = 2) (hs : s ≠ 0)
    (c : (model n s).toAffine.Point) (he : chart n 0 x = (up hn 0 s (point c)).val) :
    δ.Restriction n 0 x (up hn 0 s (point (δ.marked hn s + c))).val := by
  have hy : x = (s,point c,direction n 0 s (point c)) :=
    injective n 0 (he.trans (up_finite hn s c))
  subst x
  exact ⟨hs,δ.marked hn s,c,δ.point_marked hn s,rfl,(up_finite _ _ _).symm⟩

theorem infinite_restriction (δ : Sign) (hn : n = 1 ∨ n = 2) (hs : s ≠ 0)
    (c : (model n s).toAffine.Point) (he : chart n 1 x = (up hn 0 s (point c)).val) :
    δ.Restriction n 1 x (up hn 0 s (point (δ.marked hn s + c))).val := by
  let T := transport hn hs
  have hy : x = (s⁻¹,point (T c),point (T c)) :=
    injective n 1 (he.trans (up_infinite hn hs c))
  subst x
  refine ⟨inv_ne_zero hs,T (δ.marked hn s),T c,δ.transport_marked hn hs,rfl,?_⟩
  rw [direction_infty,up_infinite hn hs,map_add]
  rfl
theorem Graph.restrict {z : Surface hn} {hx : x ∈ resolved n b}
    (h : δ.Graph hn ((data hn).point b x hx) z) : δ.Restriction n b x z.val := by
  obtain ⟨s,hs,c,he,rfl⟩ := h
  have hs' : s ≠ 0 := fun h => center_singular hn (h ▸ hs)
  fin_cases b
  · exact δ.finite_restriction hn hs' c (congrArg Subtype.val he.symm)
  · exact δ.infinite_restriction hn hs' c (congrArg Subtype.val he.symm)

theorem away_at_center (hs : s = 0) (he : exceptional n b) (h : (s,p,e) ∈ resolved n b)
    (ha : arrow n b s p.rep ≠ 0) : Smooth (W n b s) p := by
  obtain ⟨rfl,rfl⟩ := he
  subst s
  have ho := on h
  rw [W_finite] at ho ⊢
  exact central_smooth ho (fun hp => ha (arrow_zero.mpr ⟨⟨rfl,rfl⟩,rfl,hp⟩))

theorem target_ne (δ : Sign) (hn : n = 1 ∨ n = 2) (hx : x ∈ resolved n b)
    (h : arrow n b x.1 x.2.1.rep ≠ 0)
    {f : Raw → P2} (hf : ∀ a c : (W n b x.1).toAffine.Point,
      point a = δ.sectionPoint b x.1 → point c = x.2.1 → f x = point (a+c)) :
    arrow n b x.1 (f x).rep ≠ 0 := by
  intro he
  obtain ⟨he',hs,_⟩ := arrow_zero.mp he
  obtain ⟨c,hc⟩ := smooth_iff.mp (away_at_center hs he' hx h)
  obtain ⟨a,ha⟩ := smooth_iff.mp (δ.smooth_section hn (b := b) (Or.inr hs))
  rw [hf a c ha hc] at he
  exact smooth_away (n := n) (b := b) (s := x.1) (point_smooth (a+c)) he

/-- At every point off the exceptional curve we obtain a relative projective formula,
including at singular points of the Weierstrass fibres. -/
theorem away (δ : Sign) (hn : n = 1 ∨ n = 2) (hx : x ∈ resolved n b)
    (hb : b = 0 ∨ x.1 = 0) (h : arrow n b x.1 x.2.1.rep ≠ 0) :
    ∃ F : Raw → Scroll.Space, ContMDiffAt R J ω F x ∧
      ∀ᶠ y in 𝓝 x, ∀ z, δ.Restriction n b y z → F y = z := by
  obtain ⟨f,hf,he⟩ := δ.formula hn hb hx
  have ha : ContMDiffAt R 𝓘(ℂ) ω Prod.fst x := contMDiffAt_fst
  have hv := direction_hol ha hf (δ.target_ne hn hx h he.self_of_nhds)
  refine ⟨_,embed_hol n b ha hf hv,?_⟩
  filter_upwards [he] with y hy z hz
  obtain ⟨_,a,c,ha,hc,rfl⟩ := hz
  rw [hy _ _ ha hc]

end Sign

end ArchimedeanHeightPairing.Shift
