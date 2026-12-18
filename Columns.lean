import Geometry

/-!
# From a pointwise certificate to a bound on a wall

The update actually removes the columns that cannot pay. Changes in the
neighbor set are handled in `neighbor_gain`, including a missing neighbor
and several simultaneous removals. No candidate survivor is assumed.
-/
namespace FirstFit
open scoped Classical
noncomputable section
variable {α : Type} [LinearOrder α] {K θ ν μ : ℝ}

structure State (α : Type) where
  live : Finset α
  bank : α → ℝ

namespace State
variable (s : State α) (C : α → Prop) (r : α → ℝ)

def ok : Prop := ∀ x ∈ s.live, 0 ≤ s.bank x

def step : State α where
  live := s.live.filter (fun x => NearCover s.live C x ∨ 0 ≤ s.bank x + r x)
  bank x := s.bank x + r x

theorem sub : (s.step C r).live ⊆ s.live := Finset.filter_subset _ _

theorem keep {x : α} (hx : x ∈ s.live) (hc : NearCover s.live C x) :
    x ∈ (s.step C r).live := Finset.mem_filter.mpr ⟨hx, Or.inl hc⟩

theorem removed {y : α} (hy : y ∈ s.live) (hd : y ∉ (s.step C r).live) :
    ¬NearCover s.live C y ∧ s.bank y < -r y := by
  have h : ¬(NearCover s.live C y ∨ 0 ≤ s.bank y + r y) :=
    fun hp => hd (Finset.mem_filter.mpr ⟨hy, hp⟩)
  exact ⟨fun h' => h (Or.inl h'), by
    have hl : s.bank y + r y < 0 := lt_of_not_ge (fun p => h (Or.inr p))
    linarith⟩

theorem step_ok_of_safe (hs : s.ok)
    (hsafe : ∀ x ∈ s.live, NearCover s.live C x → 0 ≤ r x) : (s.step C r).ok := by
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨hy, h | h⟩
  · exact add_nonneg (hs x hy) (hsafe x hy h)
  · exact h

theorem step_ok (hs : s.ok) (hr : Cert s.live C r K θ ν μ) : (s.step C r).ok :=
  s.step_ok_of_safe C r hs hr.safe

theorem nv_nonneg (hs : s.ok) (x : α) (b : Bool) : 0 ≤ nv s.live x b s.bank := by
  unfold nv
  split
  · rename_i ex
    exact hs _ ex.choose_spec.1
  · exact le_rfl

theorem neighbor_gain (hs : (s.step C r).ok) (x : α) (b : Bool) :
    nv s.live x b s.bank + nv s.live x b r ≤
      nv (s.step C r).live x b (s.step C r).bank := by
  by_cases hy : ∃ y, Side s.live x b y
  · obtain ⟨y,hy⟩ := hy
    rw [nv_eq hy, nv_eq hy]
    by_cases ha : y ∈ (s.step C r).live
    · have hn : Side (s.step C r).live x b y := by
        refine ⟨ha, ?_⟩
        have hn := hy.2
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hn ⊢ <;>
          exact ⟨hn.1, fun z hz => hn.2 z (s.sub C r hz)⟩
      rw [nv_eq hn]
      exact le_rfl
    · have h := (s.removed C r hy.1 ha).2
      exact le_trans (by linarith : s.bank y + r y ≤ 0) (nv_nonneg _ hs x b)
  · rw [nv_none hy, nv_none hy, add_zero]
    exact nv_nonneg _ hs x b

def potential (ν μ : ℝ) (x : α) :=
  ν * s.bank x - μ * (nv s.live x false s.bank + nv s.live x true s.bank)

/-- Equation (5.2). Compare with the proposed changes before removals. -/
theorem change_le (hs : s.ok)
    (hsafe : ∀ y ∈ s.live, NearCover s.live C y → 0 ≤ r y)
    (hm : 0 ≤ μ) (x : α) (_hx : x ∈ (s.step C r).live) :
    (s.step C r).potential ν μ x - s.potential ν μ x ≤
      ν * r x - μ * (nv s.live x false r + nv s.live x true r) := by
  have hp := s.step_ok_of_safe C r hs hsafe
  have hu := mul_le_mul_of_nonneg_left (add_le_add
    (s.neighbor_gain C r hp x false) (s.neighbor_gain C r hp x true)) hm
  unfold potential
  rw [show (s.step C r).bank x = s.bank x + r x from rfl]
  linarith only [hu]
/-- Lemma 5.4 requires the numerical inequality only at the chosen position. -/
theorem one_height_local (hs : s.ok)
    (hsafe : ∀ y ∈ s.live, NearCover s.live C y → 0 ≤ r y)
    (hm : 0 ≤ μ) (x : α) (hx : x ∈ (s.step C r).live)
    (he : ν * r x - μ * (nv s.live x false r + nv s.live x true r)
      ≤ K * (if C x then 1 else 0) - θ) :
    (s.step C r).potential ν μ x - s.potential ν μ x ≤
      K * (if C x then 1 else 0) - θ :=
  (s.change_le C r hs hsafe hm x hx).trans he

theorem one_height (hs : s.ok) (hr : Cert s.live C r K θ ν μ)
    (hm : 0 ≤ μ) (x : α) (hx : x ∈ (s.step C r).live) :
    (s.step C r).potential ν μ x - s.potential ν μ x ≤
      K * (if C x then 1 else 0) - θ :=
  s.one_height_local C r hs hr.safe hm x hx (hr.bound x (s.sub C r hx))

/-- Both inequalities at the final column in Section 5.1. -/
theorem final_potential (hs : s.ok) (hm : 0 ≤ μ) (hn : 2*μ ≤ ν)
    (x : α) (hx : x ∈ s.live) (mx : ∀ y ∈ s.live, s.bank y ≤ s.bank x) :
    0 ≤ (ν - 2*μ) * s.bank x ∧ (ν - 2*μ) * s.bank x ≤ s.potential ν μ x := by
  have h (b : Bool) : nv s.live x b s.bank ≤ s.bank x := by
    unfold nv
    split
    · rename_i he
      exact mx _ he.choose_spec.1
    · exact hs _ hx
  refine ⟨mul_nonneg (sub_nonneg.mpr hn) (hs _ hx), ?_⟩
  unfold potential
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (h false) (h true)) hm]

theorem max_nonneg (hs : s.ok) (hm : 0 ≤ μ) (hn : 2*μ ≤ ν)
    (x : α) (hx : x ∈ s.live) (mx : ∀ y ∈ s.live, s.bank y ≤ s.bank x) :
    0 ≤ s.potential ν μ x := by
  obtain ⟨h₁, h₂⟩ := s.final_potential hs hm hn x hx mx
  exact h₁.trans h₂

end State

/-- Only nonempty covered rows need admit a certificate. -/
def Admits (α : Type) [LinearOrder α] (K θ ν μ : ℝ) : Prop :=
  ∀ (s : Finset α) (C : α → Prop), (∃ x ∈ s, C x) → ∃ r, Cert s C r K θ ν μ

namespace Wall
variable {V : Type} [Fintype V] (G : Wall V α)

/-- An arbitrary certified choice on each nonempty row. -/
def selectRate (K θ ν μ : ℝ) (s : Finset α) (C : α → Prop) : α → ℝ :=
  Classical.epsilon fun r => Cert s C r K θ ν μ

def start : State α where
  live := (Finset.univ.image G.left).filter (G.covered 1)
  bank _ := 0

def stage (K θ ν μ : ℝ) : ℕ → State α
  | 0 => G.start
  | h+1 => if h = 0 then G.start else
      let s := stage K θ ν μ h
      s.step (G.covered (h+1)) (selectRate K θ ν μ s.live (G.covered (h+1)))

theorem stage_one : G.stage K θ ν μ 1 = G.start := by simp [stage]
theorem stage_next {h : ℕ} (hp : 1 ≤ h) :
    G.stage K θ ν μ (h+1) = (G.stage K θ ν μ h).step (G.covered (h+1))
      (selectRate K θ ν μ (G.stage K θ ν μ h).live (G.covered (h+1))) := by
  rw [stage, if_neg (Nat.ne_of_gt hp)]

theorem retention (h : ℕ) (hp : 1 ≤ h) (_ : h < G.m)
    (x : α) (hx : x ∈ (G.stage K θ ν μ h).live)
    (hs : NearCover (G.stage K θ ν μ h).live (G.covered (h+1)) x) :
    x ∈ (G.stage K θ ν μ (h+1)).live := by
  rw [G.stage_next hp]
  exact State.keep _ _ _ hx hs

theorem stage_cert (ha : Admits α K θ ν μ) {h : ℕ} (hp : 1 ≤ h) (hlt : h < G.m) :
    Cert (G.stage K θ ν μ h).live (G.covered (h+1))
      (selectRate K θ ν μ (G.stage K θ ν μ h).live (G.covered (h+1))) K θ ν μ := by
  have e := G.covered_exists (fun j => (G.stage K θ ν μ j).live)
    (by dsimp only; rw [G.stage_one]; rfl) G.retention h hp hlt
  exact Classical.epsilon_spec (ha _ _ e)

def load (x : α) (h : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 h, if G.covered j x then (1 : ℝ) else 0

omit [Fintype V] in
theorem load_next (h : ℕ) (x : α) : G.load x (h+1) =
    G.load x h + (if G.covered (h+1) x then 1 else 0) := by
  have he : Finset.Icc 1 (h+1) = insert (h+1) (Finset.Icc 1 h) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold load
  rw [he, Finset.sum_insert (by simp), add_comm]

theorem prefix_bound (ha : Admits α K θ ν μ) (hm : 0 ≤ μ) (h : ℕ)
    (hp : 1 ≤ h) (hu : h ≤ G.m) :
    (G.stage K θ ν μ h).ok ∧ ∀ x ∈ (G.stage K θ ν μ h).live,
      (G.stage K θ ν μ h).potential ν μ x ≤ K * (G.load x h - 1) - θ * (h - (1:ℝ)) := by
  induction h, hp using Nat.le_induction with
  | base =>
    rw [G.stage_one]
    refine ⟨fun _ _ => le_rfl, ?_⟩
    intro x hx
    have hc : G.covered 1 x := (Finset.mem_filter.mp hx).2
    have zero (b : Bool) : nv G.start.live x b G.start.bank = 0 := by
      unfold nv
      split <;> rfl
    unfold State.potential
    rw [zero, zero]
    simp [start, load, hc, Finset.filter_singleton]
  | succ h hp ih =>
    have hh : h < G.m := hu
    obtain ⟨ok, prev⟩ := ih hh.le
    have cert := G.stage_cert ha hp hh
    rw [G.stage_next hp]
    refine ⟨State.step_ok _ _ _ ok cert, ?_⟩
    intro x hx
    have old := prev x (State.sub _ _ _ hx)
    have step := State.one_height _ _ _ ok cert hm x hx
    rw [G.load_next, Nat.cast_succ]
    linarith only [old, step]

/-- Every per-height certificate with nonnegative terminal potential gives this bound. -/
theorem certificate_bound (ha : Admits α K θ ν μ) (hk : 0 ≤ K) (ht : 0 < θ)
    (hm : 0 ≤ μ) (hn : 2*μ ≤ ν) :
    (G.m : ℝ) ≤ 1 + (K/θ) * ((G.omega : ℝ) - 1) := by
  have live := G.tall_nonempty (fun j => (G.stage K θ ν μ j).live)
    (by dsimp only; rw [G.stage_one]; rfl) G.retention
  obtain ⟨x,hx,mx⟩ := Finset.exists_max_image _ (G.stage K θ ν μ G.m).bank live
  obtain ⟨ok,hb⟩ := G.prefix_bound ha hm G.m G.m_pos le_rfl
  have pos := State.max_nonneg _ ok hm hn x hx mx
  have hw : G.load x G.m ≤ (G.omega : ℝ) := by
    unfold load
    rw [Finset.sum_boole]
    exact_mod_cast G.load_le x
  have hs := pos.trans (hb x hx)
  have hle := mul_le_mul_of_nonneg_left hw hk
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ ht]
  linarith

end Wall
end
end FirstFit
