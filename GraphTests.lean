import GraphCheck
import Offline
import Mathlib.Data.Finset.Sort
open FirstFit
open scoped Classical

namespace RefGraphs
variable {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}

theorem title_claim (hg : GraphCheck.IsIntervalGraph G) (rank c : V → ℕ)
    (hr : Function.Injective rank) (hc : GraphCheck.Follows G rank c) :
    ((Finset.univ.image c).card : ℝ) < (3 + 2 * Real.sqrt 2) * G.cliqueNum := by
  linarith only [GraphCheck.firstFit_bound hg rank c hr hc, Real.sqrt_nonneg 2]

omit [Nonempty V] in
theorem graph_max (hg : GraphCheck.IsIntervalGraph G) :
    IsGreatest {n : ℕ | ∃ c : V → ℕ, GraphCheck.Grundy G c ∧
      (Finset.univ.image c).card = n} (GraphCheck.chiFF G) := by
  obtain ⟨R,h⟩ := GraphCheck.representation hg
  rw [GraphCheck.chiFF_eq h]
  constructor
  · obtain ⟨r,hr,ht⟩ := R.chiFF_attained
    exact ⟨R.firstFit r, GraphCheck.follows_grundy hr ((GraphCheck.follows_iff h r _).mpr rfl), ht⟩
  · rintro _ ⟨c, hc, rfl⟩
    let r := fun v => c v * Fintype.card V + (Fintype.equivFin V v).val
    have early (x y : V) (hxy : c x < c y) : r x < r y := by
      calc
        _ < c x * Fintype.card V + Fintype.card V :=
          Nat.add_lt_add_left (Fintype.equivFin V x).isLt _
        _ = (c x + 1) * Fintype.card V := (Nat.succ_mul _ _).symm
        _ ≤ c y * Fintype.card V := Nat.mul_le_mul_right _ hxy
        _ ≤ _ := Nat.le_add_right _ _
    have hr : Function.Injective r := by
      intro x y hxy
      rcases lt_trichotomy (c x) (c y) with a | a | a
      · exact ((early x y a).ne hxy).elim
      · dsimp [r] at hxy
        rw [a] at hxy
        exact (Fintype.equivFin V).injective (Fin.val_injective (Nat.add_left_cancel hxy))
      · exact ((early y x a).ne hxy.symm).elim
    have hf : GraphCheck.Follows G r c := by
      intro v
      refine ⟨⟨hc.1 v, fun w a _ => (hc.2.1 v w a).symm⟩, ?_⟩
      intro k hk
      by_contra! hv
      obtain ⟨w,ha,he⟩ := hc.2.2 v k hk.1 hv
      exact hk.2 w ha (early _ _ (he.trans_lt hv)) he
    rw [(GraphCheck.follows_iff h r c).mp hf]
    exact R.firstFit_le_chiFF r hr

theorem depth_original (I : V → Set ℝ) (hn : ∀ v, (I v).Nonempty)
    (ho : ∀ v, (I v).OrdConnected) (ha : ∀ v w, v ≠ w →
      (G.Adj v w ↔ (I v ∩ I w).Nonempty)) :
    IsGreatest {n : ℕ | ∃ x : ℝ, (Finset.univ.filter fun v => x ∈ I v).card = n}
      G.cliqueNum := by
  obtain ⟨R,hsub,hm⟩ := closed_subintervals I hn ho
  have hr : GraphCheck.Represents R G := fun v w h => (ha v w h).trans (hm v w).symm
  have upper (x : ℝ) : (Finset.univ.filter fun v => x ∈ I v).card ≤ G.cliqueNum := by
    let s := Finset.univ.filter fun v => x ∈ I v
    have hs : G.IsClique (s : Set V) := by
      intro v hv w hw hne
      exact (ha v w hne).mpr ⟨x, (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hw).2⟩
    exact SimpleGraph.IsClique.card_le_cliqueNum (tc := hs)
  constructor
  · obtain ⟨v,hv⟩ := R.omega_at_left
    refine ⟨R.left v, le_antisymm (upper _) ?_⟩
    rw [← GraphCheck.omega_eq hr, ← hv]
    apply Finset.card_le_card
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub w (Finset.mem_filter.mp hw).2⟩
  · rintro _ ⟨x,rfl⟩
    exact upper x

omit [Fintype V] [Nonempty V] in
theorem height_zero_above (W : Wall V ℝ) (i : ℕ) (hi : W.m < i) (x : ℝ) :
    ¬W.covered i x := by
  rintro ⟨v,he,_⟩
  exact (not_le.mpr hi) (he ▸ (W.bounds v).2)

theorem cost_inward {a b : ℕ} {q : ℝ} (hq : 0 < q) (h1 : q < 1) (h : a < b) :
    runCost q a (b+1) < runCost q (a+1) b := by
  have hs : q^(b+1) < q^(a+1) := pow_lt_pow_right_of_lt_one₀ hq h1 (by omega)
  have he : runCost q (a+1) b - runCost q a (b+1) = q * (q^(a+1)-q^(b+1)) := by
    unfold runCost
    rw [pow_succ q (b+1), pow_succ q (a+1)]
    field_simp [(sub_pos.mpr h1).ne']
    ring
  exact sub_pos.mp (he.symm ▸ mul_pos hq (sub_pos.mpr hs))
end RefGraphs

namespace RefGraphs
def P4 : SimpleGraph (Fin 4) :=
  ⟨fun i j => i.val + 1 = j.val ∨ j.val + 1 = i.val,
    fun _ _ a => a.symm, by intro i h; rcases h with h | h <;> omega⟩

theorem path_ivl : GraphCheck.IsIntervalGraph P4 := by
  refine ⟨fun v => Set.Icc (v.val : ℝ) (v.val+1), fun v => Set.nonempty_Icc.mpr (by simp),
    fun _ => Set.ordConnected_Icc, ?_⟩
  intro v w h
  change (v.val+1=w.val ∨ w.val+1=v.val) ↔ _
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc, max_le_iff, le_min_iff, le_min_iff]
  norm_cast
  have hw : v.val ≠ w.val := fun e => h (Fin.ext e)
  omega

theorem path_check (r c : Fin 4 → ℕ)
    (ok : ∀ v, 1 ≤ c v ∧ c v ≤ 3 ∧
      (∀ w, (v.val+1=w.val ∨ w.val+1=v.val) → r w < r v → c w ≠ c v) ∧
      ∀ k : Fin 4, 0 < k.val → k.val < c v → ∃ w, (v.val+1=w.val ∨ w.val+1=v.val) ∧
        r w < r v ∧ c w = k.val) :
    GraphCheck.Follows P4 r c := by
  intro v
  obtain ⟨a,b,d,e⟩ := ok v
  refine ⟨⟨a,d⟩, ?_⟩
  intro k hk
  by_contra! hv
  obtain ⟨w,he,hr,hc⟩ := e ⟨k, by omega⟩ hk.1 hv
  exact hk.2 w he hr hc

def badRank (i : Fin 4) : ℕ := if i.val = 0 then 0 else if i.val = 3 then 1 else i.val + 1
def badColor (i : Fin 4) : ℕ := if i.val = 0 ∨ i.val = 3 then 1 else i.val + 1
def goodColor (i : Fin 4) : ℕ := i.val % 2 + 1

theorem order_dependence :
    GraphCheck.IsIntervalGraph P4 ∧
    Function.Injective (@Fin.val 4) ∧ GraphCheck.Follows P4 Fin.val goodColor ∧
    (Finset.univ.image goodColor).card = 2 ∧
    Function.Injective badRank ∧ GraphCheck.Follows P4 badRank badColor ∧
    (Finset.univ.image badColor).card = 3 := by
  refine ⟨path_ivl, Fin.val_injective, path_check _ _ (by decide), by decide, ?_,
    path_check _ _ (by decide), by decide⟩
  show ∀ i j, badRank i = badRank j → i = j
  decide
#print axioms title_claim
#print axioms graph_max
#print axioms depth_original
#print axioms height_zero_above
#print axioms cost_inward
#print axioms order_dependence
end RefGraphs

namespace RefGraphs
variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem rank_to_permutation (r : V → ℕ) (hr : Function.Injective r) :
    ∃ p : Fin (Fintype.card V) ≃ V, ∀ c, GraphCheck.Follows G r c ↔
        GraphCheck.Follows G (Fin.val ∘ p.symm) c := by
  letI : LinearOrder V := LinearOrder.lift' r hr
  let e := Fintype.orderIsoFinOfCardEq V rfl
  have cmp (v w : V) : (e.symm.toEquiv v).val < (e.symm.toEquiv w).val ↔ r v < r w := e.symm.lt_iff_lt
  refine ⟨e.toEquiv, fun c => ?_⟩
  simp only [GraphCheck.Follows, Function.comp_apply, OrderIso.toEquiv_symm,
    cmp]

theorem permutation_max (hg : GraphCheck.IsIntervalGraph G) :
    IsGreatest {n : ℕ | ∃ (p : Fin (Fintype.card V) ≃ V) (c : V → ℕ),
      GraphCheck.Follows G (Fin.val ∘ p.symm) c ∧ (Finset.univ.image c).card = n}
      (GraphCheck.chiFF G) := by
  obtain ⟨R,h⟩ := GraphCheck.representation hg
  rw [GraphCheck.chiFF_eq h]
  constructor
  · obtain ⟨r,hr,ht⟩ := R.chiFF_attained
    obtain ⟨p,hp⟩ := rank_to_permutation (G := G) r hr
    exact ⟨p,R.firstFit r,(hp _).mp ((GraphCheck.follows_iff h r _).mpr rfl),ht⟩
  · rintro _ ⟨p,c,hc,rfl⟩
    rw [(GraphCheck.follows_iff h _ c).mp hc]
    exact R.firstFit_le_chiFF _ (Fin.val_injective.comp p.symm.injective)

theorem empty_title_failure :
    let G : SimpleGraph (Fin 0) := ⊥
    let f : Fin 0 → ℕ := Fin.val
    GraphCheck.IsIntervalGraph G ∧ Function.Injective f ∧ GraphCheck.Follows G f f ∧
      ¬ ((Finset.univ.image f).card : ℝ) < (3 + 2 * Real.sqrt 2) * G.cliqueNum := by
  intro G f
  refine ⟨⟨fun _ => ∅, fun v => Fin.elim0 v, fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩,
    Fin.val_injective, fun v => Fin.elim0 v, ?_⟩
  obtain ⟨s,hs⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := G)
  have hz : s.card = 0 := Nat.eq_zero_of_le_zero ((Finset.card_le_univ s).trans (by simp))
  rw [← hs.card_eq,hz]
  simp

#print axioms rank_to_permutation
#print axioms permutation_max
#print axioms empty_title_failure
end RefGraphs
