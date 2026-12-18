import Greedy
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Replacing intervals by closed bounded subintervals

No assumption of boundedness or inclusion of endpoints is made on the input.
The construction preserves the intersection relation on the same vertex set.
-/

open scoped Classical

namespace FirstFit

/-- In a finite family of nonempty order-convex sets, take one point from each
nonempty pairwise intersection. Also choose one point per interval.
Each interval is replaced by the closed hull of its own chosen point
and the points chosen for its intersections. -/
theorem closed_subintervals {V α : Type} [Fintype V] [LinearOrder α]
    (I : V → Set α) (hne : ∀ v, (I v).Nonempty)
    (hconv : ∀ v, (I v).OrdConnected) :
    ∃ G : Representation V α, (∀ v, Set.Icc (G.left v) (G.right v) ⊆ I v) ∧
      ∀ v w, G.meets v w ↔ (I v ∩ I w).Nonempty := by
  -- Each vertex contributes its own point. For a meeting pair,
  -- choice on the intersection is symmetric in the two vertices.
  let pick (v w : V) := if h : (I v ∩ I w).Nonempty then h.some else (hne v).some
  let inside (v : V) := insert (hne v).some (Finset.univ.image (pick v))
  have chosen (v : V) (p : α) (hp : p ∈ inside v) : p ∈ I v := by
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact (hne v).some_mem
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
    unfold pick
    split
    · rename_i h
      exact h.some_mem.1
    · exact (hne v).some_mem
  have common (v w : V) (h : (I v ∩ I w).Nonempty) :
      ∃ p, p ∈ inside v ∧ p ∈ inside w := by
    have he : pick w v = pick v w := by
      unfold pick
      simp only [Set.inter_comm (I w) (I v), dif_pos h]
    exact ⟨pick v w, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩),
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, he⟩)⟩
  have has (v : V) : (inside v).Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  let G : Representation V α :=
    { left := fun v => (inside v).min' (has v)
      right := fun v => (inside v).max' (has v)
      nonempty := fun v => (inside v).min'_le _ ((inside v).max'_mem (has v)) }
  have sub (v : V) : Set.Icc (G.left v) (G.right v) ⊆ I v :=
    (hconv v).out (chosen v _ ((inside v).min'_mem (has v)))
      (chosen v _ ((inside v).max'_mem (has v)))
  have bounds (v : V) (p : α) (hp : p ∈ inside v) :
      G.left v ≤ p ∧ p ≤ G.right v :=
    ⟨(inside v).min'_le p hp, (inside v).le_max' p hp⟩
  refine ⟨G, sub, ?_⟩
  intro v w
  constructor
  · rintro ⟨p, hpv, hpw⟩
    exact ⟨p, sub v hpv, sub w hpw⟩
  · intro h
    obtain ⟨p, hpv, hpw⟩ := common v w h
    exact ⟨p, bounds v p hpv, bounds w p hpw⟩

end FirstFit
