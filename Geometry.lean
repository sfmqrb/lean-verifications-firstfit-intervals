import Shared
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Interval geometry for the First-Fit bound

The endpoint order can be any linear order, in particular the real line.
The only assumptions on the column updates in the tall-column lemma are
the specified initialization and retention of covered and supported columns.
-/

open scoped Classical

namespace FirstFit

/-- An interval representation together with a Grundy coloring.
Vertices are distinct even when their closed intervals coincide. -/
structure Wall (V α : Type) [LinearOrder α] where
  left : V → α
  right : V → α
  nonempty : ∀ v, left v ≤ right v
  col : V → ℕ
  m : ℕ
  bounds : ∀ v, 1 ≤ col v ∧ col v ≤ m
  top : ∃ v, col v = m
  proper : ∀ v w, v ≠ w → (∃ p, (left v ≤ p ∧ p ≤ right v) ∧
    (left w ≤ p ∧ p ≤ right w)) → col v ≠ col w
  lower : ∀ v h, 1 ≤ h → h < col v → ∃ w, col w = h ∧
    ∃ p, (left v ≤ p ∧ p ≤ right v) ∧ (left w ≤ p ∧ p ≤ right w)

namespace Wall

variable {V α : Type} [LinearOrder α] (G : Wall V α)

/-- Membership in the closed interval of a vertex. -/
def contains (v : V) (p : α) : Prop := G.left v ≤ p ∧ p ≤ G.right v

/-- Nonempty intersection, including at a shared endpoint. -/
def meets (v w : V) : Prop := ∃ p, G.contains v p ∧ G.contains w p

/-- Coverage at a height is the existence of a covering vertex of that color. -/
def covered (h : ℕ) (p : α) : Prop := ∃ v, G.col v = h ∧ G.contains v p

theorem m_pos : 1 ≤ G.m := by
  obtain ⟨v, hv⟩ := G.top
  exact (G.bounds v).1.trans hv.le

/-- The same-color case uses the vertex itself. -/
theorem witness (v : V) (h : ℕ) (hh : 1 ≤ h) (hv : h ≤ G.col v) :
    ∃ w, G.col w = h ∧ G.meets v w := by
  rcases hv.eq_or_lt with he | hl
  · exact ⟨v, he.symm, G.left v, ⟨le_rfl, G.nonempty v⟩, ⟨le_rfl, G.nonempty v⟩⟩
  · exact G.lower v h hh hl

/-- A finite set of vertices forms a clique when its distinct members meet. -/
def isClique (s : Finset V) : Prop :=
  ∀ v ∈ s, ∀ w ∈ s, v ≠ w → G.meets v w

variable [Fintype V]

/-- The maximum cardinality of a clique in the represented graph. -/
noncomputable def omega : ℕ :=
  (Finset.univ.powerset.filter G.isClique).sup Finset.card

/-- Counting the colors present at a point cannot exceed the clique number. -/
theorem load_le (x : α) :
    ((Finset.Icc 1 G.m).filter (fun h => G.covered h x)).card ≤ G.omega := by
  let H := (Finset.Icc 1 G.m).filter (fun h => G.covered h x)
  have hits (h : ↥H) : ∃ v, G.col v = h.val ∧ G.contains v x :=
    (Finset.mem_filter.mp h.property).2
  obtain ⟨pick, spec⟩ := Classical.axiomOfChoice hits
  have distinct : Function.Injective pick := by
    intro i j he
    exact Subtype.ext ((spec i).1.symm.trans ((congrArg G.col he).trans (spec j).1))
  have clique : G.isClique (H.attach.image pick) := by
    intro v hv w hw _
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨x, (spec i).2, (spec j).2⟩
  have member : H.attach.image pick ∈ Finset.univ.powerset.filter G.isClique :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), clique⟩
  simpa only [Finset.card_image_of_injective _ distinct, Finset.card_attach] using
    Finset.le_sup (f := Finset.card) member

/-- Property (P). One of the two left endpoints witnesses any intersection. -/
theorem meets_iff_common_column (v w : V) :
    G.meets v w ↔ ∃ p ∈ Finset.univ.image G.left, G.contains v p ∧ G.contains w p := by
  constructor
  · rintro ⟨p, hpv, hpw⟩
    rcases le_total (G.left v) (G.left w) with h | h
    · exact ⟨G.left w, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩,
        ⟨h, hpw.1.trans hpv.2⟩, ⟨le_rfl, G.nonempty w⟩⟩
    · exact ⟨G.left v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩,
        ⟨le_rfl, G.nonempty v⟩, ⟨h, hpv.1.trans hpw.2⟩⟩
  · rintro ⟨p, _, hv, hw⟩
    exact ⟨p, hv, hw⟩

omit [Fintype V] in
/-- Choose representatives with the fewest strictly intervening columns.
Since the intervals meet, an intervening column would belong to at least
one of them and could replace the corresponding representative. -/
theorem close_pair (s : Finset α) (v w : V) (hwit : G.meets v w)
    (hv : ∃ x ∈ s, G.contains v x) (hw : ∃ y ∈ s, G.contains w y) :
    ∃ u ∈ s, G.contains v u ∧ ∃ z ∈ s, G.contains w z ∧
      (u = z ∨ Nearest s u z ∨ Nearest s z u) := by
  let A := s.filter (G.contains v)
  let B := s.filter (G.contains w)
  let gap (x y : α) := s.filter (fun r => x < r ∧ r < y ∨ y < r ∧ r < x)
  have pairs : (A ×ˢ B).Nonempty := by
    obtain ⟨x, hx, hxv⟩ := hv
    obtain ⟨y, hy, hyw⟩ := hw
    exact ⟨(x,y), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hx,hxv⟩, Finset.mem_filter.mpr ⟨hy,hyw⟩⟩⟩
  obtain ⟨⟨u,z⟩, huz, least⟩ :=
    Finset.exists_min_image (A ×ˢ B) (fun t => (gap t.1 t.2).card) pairs
  obtain ⟨hu, hz⟩ := Finset.mem_product.mp huz
  obtain ⟨hus, huv⟩ := Finset.mem_filter.mp hu
  obtain ⟨hzs, hzw⟩ := Finset.mem_filter.mp hz
  have swap (x y : α) : gap x y = gap y x := by
    ext r
    simp only [gap, Finset.mem_filter, or_comm]
  have shorter {x y r : α} (hr : r ∈ gap x y) :
      (gap r y).card < (gap x y).card := by
    have sub : gap r y ⊆ gap x y := by
      intro t ht
      obtain ⟨hts, ht⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨hts, ?_⟩
      rcases (Finset.mem_filter.mp hr).2 with ⟨a,b⟩ | ⟨a,b⟩ <;>
        rcases ht with ⟨c,d⟩ | ⟨c,d⟩
      · exact Or.inl ⟨a.trans c,d⟩
      · exact (lt_asymm b (c.trans d)).elim
      · exact (lt_asymm a (c.trans d)).elim
      · exact Or.inr ⟨c,d.trans b⟩
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
      ⟨r, hr, by simp [gap]⟩)
  have no_gap (r : α) (hr : r ∈ gap u z) : False := by
    obtain ⟨hrs, hbetween⟩ := Finset.mem_filter.mp hr
    have inside : G.contains v r ∨ G.contains w r := by
      obtain ⟨p, hpv, hpw⟩ := hwit
      rcases hbetween with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases le_total r p with l | l
      · exact Or.inl ⟨huv.1.trans a.le, l.trans hpv.2⟩
      · exact Or.inr ⟨hpw.1.trans l, b.le.trans hzw.2⟩
      · exact Or.inr ⟨hzw.1.trans a.le, l.trans hpw.2⟩
      · exact Or.inl ⟨hpv.1.trans l, b.le.trans huv.2⟩
    rcases inside with hrv | hrw
    · exact not_le_of_gt (shorter hr) (least (r,z) (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hrs,hrv⟩,hz⟩))
    · have smaller := shorter (show r ∈ gap z u by rwa [swap])
      rw [swap r u, swap z u] at smaller
      exact not_le_of_gt smaller (least (u,r) (Finset.mem_product.mpr
        ⟨hu,Finset.mem_filter.mpr ⟨hrs,hrw⟩⟩))
  refine ⟨u, hus, huv, z, hzs, hzw, ?_⟩
  rcases lt_trichotomy u z with lt | eq | gt
  · exact Or.inr <| Or.inl ⟨lt, fun r hr a b =>
      no_gap r (Finset.mem_filter.mpr ⟨hr, Or.inl ⟨a,b⟩⟩)⟩
  · exact Or.inl eq
  · exact Or.inr <| Or.inr ⟨gt, fun r hr a b =>
      no_gap r (Finset.mem_filter.mpr ⟨hr, Or.inr ⟨a,b⟩⟩)⟩

variable (S : ℕ → Finset α)
  (hinit : S 1 = (Finset.univ.image G.left).filter (G.covered 1))
  (hretain : ∀ h, 1 ≤ h → h < G.m → ∀ x ∈ S h,
    NearCover (S h) (G.covered (h+1)) x → x ∈ S (h+1))

include hinit hretain in
/-- Tall-column lemma. It works even if extra columns are added at an update. -/
theorem tall (h : ℕ) (hh : 1 ≤ h) (v : V) (hv : h ≤ G.col v) :
    ∃ x ∈ S h, G.contains v x := by
  induction h generalizing v with
  | zero => exact False.elim ((Nat.not_succ_le_zero 0) hh)
  | succ n ih =>
    obtain ⟨w, hc, hmeet⟩ := G.witness v (n+1) hh hv
    by_cases hn : n = 0
    · subst n
      obtain ⟨x, hx, hxv, hxw⟩ := (G.meets_iff_common_column v w).mp hmeet
      refine ⟨x, ?_, hxv⟩
      rw [hinit]
      exact Finset.mem_filter.mpr ⟨hx, w, hc, hxw⟩
    · have hp : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hlt : n < G.m := hv.trans (G.bounds v).2
      obtain ⟨u, hu, huv, z, hz, hzw, rel⟩ := G.close_pair (S n) v w hmeet
        (ih hp v (Nat.le_of_succ_le hv)) (ih hp w (Nat.le_of_succ_le hc.ge))
      have hcov : G.covered (n+1) z := ⟨w, hc, hzw⟩
      refine ⟨u, hretain n hp hlt u hu ?_, huv⟩
      rcases rel with eq | near
      · exact Or.inl (eq.symm ▸ hcov)
      · exact Or.inr ⟨z, hz, hcov, near⟩

include hinit hretain in
theorem tall_nonempty : (S G.m).Nonempty := by
  obtain ⟨v, hv⟩ := G.top
  obtain ⟨x, hx, _⟩ := G.tall S hinit hretain G.m G.m_pos v hv.ge
  exact ⟨x, hx⟩

include hinit hretain in
/-- Every update below the top has a covered column in the old set. -/
theorem covered_exists (h : ℕ) (hh : 1 ≤ h) (h' : h < G.m) :
    ∃ x ∈ S h, G.covered (h+1) x := by
  obtain ⟨v, hv⟩ := G.top
  obtain ⟨w, hw, _⟩ := G.witness v (h+1) (Nat.succ_pos h) (h'.trans_eq hv.symm)
  obtain ⟨x, hx, hxw⟩ := G.tall S hinit hretain h hh w (Nat.le_of_succ_le hw.ge)
  exact ⟨x, hx, w, hw, hxw⟩

end Wall

end FirstFit
