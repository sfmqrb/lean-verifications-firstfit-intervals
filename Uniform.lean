import Asymmetric
import Direct

/-!
# A single rule on status words

A word is specified by its length and the covered positions. The supported
letters are the other positions adjacent to a covered one. All remaining
positions are quiet. We check that the quantification over arbitrary
integer rows gives exactly the existence of one fixed rule on such words.
-/

namespace FirstFit.Words
open Finset

structure Word where
  length : ℕ
  mark : ℤ → Bool
  inside : ∀ i, mark i = true → 1 ≤ i ∧ i ≤ length

abbrev Vector := ℤ → ℝ
abbrev Operator := Vector → ℤ → ℝ

/-- The extension by zero and the two sign conditions apply even
on words with no covered positions. -/
def Signs (a b : ℤ) (C : ℤ → Bool) (r : Vector) : Prop :=
  (∀ i, (i < a ∨ b < i) → r i = 0) ∧
  (∀ i, a ≤ i → i ≤ b →
    (C (i-1) = true ∨ C i = true ∨ C (i+1) = true) → 0 ≤ r i) ∧
  (∀ i, a ≤ i → i ≤ b →
    C (i-1) = false → C i = false → C (i+1) = false → r i ≤ 0)

/-- A fixed rule, with no access to credits, history, coordinates or height. -/
def HasRule (B : Operator) (L θ : ℝ) : Prop :=
  ∃ r : Word → Vector, ∀ X : Word,
    Signs 1 X.length X.mark (r X) ∧
    ((∃ i, X.mark i = true) →
      ∀ (i : ℤ), 1 ≤ i → i ≤ X.length → B (r X) i ≤ (if X.mark i then L else 0) - θ)

/-- Separate witnesses on the finite integer intervals used by the proofs. -/
def HasRows (B : Operator) (L θ : ℝ) : Prop :=
  ∀ (a b : ℤ) (C : ℤ → Bool),
    (∀ i, C i = true → a ≤ i ∧ i ≤ b) → (∃ i, C i = true) →
    ∃ r : Vector, Signs a b C r ∧
      ∀ i, a ≤ i → i ≤ b → B r i ≤ (if C i then L else 0) - θ

def Shifts (B : Operator) : Prop :=
  ∀ (r : Vector) (k i : ℤ), B (fun j => r (j+k)) i = B r (i+k)

variable {L θ ν μ μL μR : ℝ} {B : Operator}

theorem rule_iff_rows (hs : Shifts B) : HasRule B L θ ↔ HasRows B L θ := by
  classical
  constructor
  · rintro ⟨r,hr⟩ a b C hc hn
    let k := 1-a
    let X : Word := ⟨(b+k).toNat, fun i => C (i-k), by
      intro i hi
      obtain ⟨l,u⟩ := hc (i-k) hi
      dsimp [k] at *
      omega⟩
    have hmark (i : ℤ) : X.mark (i+k) = C i := by simp [X]
    have hne : ∃ i, X.mark i = true := by
      obtain ⟨i,hi⟩ := hn
      exact ⟨i+k, (hmark i).trans hi⟩
    have hpos : a ≤ b := by
      obtain ⟨i,hi⟩ := hn
      exact (hc i hi).1.trans (hc i hi).2
    have hl : (X.length : ℤ) = b+k := Int.toNat_of_nonneg (by unfold k; omega)
    obtain ⟨⟨hz,hp,hq⟩,hb⟩ := hr X
    refine ⟨fun j => r X (j+k), ⟨?_,?_,?_⟩, ?_⟩
    · intro i hi
      apply hz
      unfold k at *
      omega
    · intro i hi hu hn'
      apply hp _ (by unfold k; omega) (by omega)
      rw [show i+k-1 = i-1+k by omega, show i+k+1 = i+1+k by omega,
        hmark, hmark, hmark]
      exact hn'
    · intro i hi hu h₁ h₂ h₃
      apply hq _ (by unfold k; omega) (by omega)
      · rwa [show i+k-1 = i-1+k by omega, hmark]
      · rwa [hmark]
      · rwa [show i+k+1 = i+1+k by omega, hmark]
    · intro i hi hu
      rw [hs, ← hmark i]
      exact hb hne _ (by unfold k; omega) (by omega)
  · intro h
    have aux (X : Word) : ∃ v : Vector, Signs 1 X.length X.mark v ∧
        ((∃ i, X.mark i = true) →
        ∀ (i : ℤ), 1 ≤ i → i ≤ X.length → B v i ≤ (if X.mark i then L else 0) - θ) := by
      by_cases hn : ∃ i, X.mark i = true
      · obtain ⟨v,hv,he⟩ := h 1 X.length X.mark X.inside hn
        exact ⟨v,hv,fun _ => he⟩
      · exact ⟨fun _ => 0, ⟨fun _ _ => rfl, fun _ _ _ _ => le_rfl,
          fun _ _ _ _ _ _ => le_rfl⟩, fun ex => (hn ex).elim⟩
    exact ⟨fun X => (aux X).choose, fun X => (aux X).choose_spec⟩

noncomputable def nearest (ν μ : ℝ) : Operator :=
  fun r i => ν*r i - μ*(r (i-1) + r (i+1))

noncomputable def directed (ν μL μR : ℝ) : Operator :=
  fun r i => ν*r i - (μL*r (i-1) + μR*r (i+1))

noncomputable def longer (ν : ℝ) (D : ℕ) (m : ℕ → ℝ) : Operator :=
  fun r i => ν*r i - FiniteRange.interp D m r i

theorem symmetric_iff (ht : 0 < θ) (hl : 0 ≤ L) (hn : 0 ≤ ν) (hm : 0 ≤ μ) :
    PerHeightCertificate L θ ν μ ↔ HasRule (nearest ν μ) L θ := by
  have hs : Shifts (nearest ν μ) := by
    intro r k i
    simp only [nearest, show i+k-1 = i-1+k by omega, show i+k+1 = i+1+k by omega]
  rw [rule_iff_rows hs]
  constructor
  · intro h a b C hc he
    obtain ⟨r,hz,hp,hq,hb⟩ := h.row a b C hc he
    exact ⟨r, ⟨hz,hp,hq⟩, hb⟩
  · intro h
    refine ⟨ht,hl,hn,hm,?_⟩
    intro a b C hc he
    obtain ⟨r,⟨hz,hp,hq⟩,hb⟩ := h a b C hc he
    exact ⟨r,hz,hp,hq,hb⟩

theorem asymmetric_iff (ht : 0 < θ) (hl : 0 ≤ L) (hn : 0 ≤ ν)
    (hL : 0 ≤ μL) (hR : 0 ≤ μR) :
    AsymmetricCertificate L θ ν μL μR ↔ HasRule (directed ν μL μR) L θ := by
  have hs : Shifts (directed ν μL μR) := by
    intro r k i
    simp only [directed, show i+k-1 = i-1+k by omega, show i+k+1 = i+1+k by omega]
  rw [rule_iff_rows hs]
  constructor
  · intro h a b C hc he
    obtain ⟨r,hz,hp,hq,hb⟩ := h.row a b C hc he
    exact ⟨r, ⟨hz,hp,hq⟩, hb⟩
  · intro h
    refine ⟨ht,hl,hn,hL,hR,?_⟩
    intro a b C hc he
    obtain ⟨r,⟨hz,hp,hq⟩,hb⟩ := h a b C hc he
    exact ⟨r,hz,hp,hq,hb⟩

theorem finite_iff {D : ℕ} {m : ℕ → ℝ} (hD : 0 < D) (ht : 0 < θ)
    (hl : 0 ≤ L) (hn : 0 ≤ ν) (hm : ∀ d ∈ range D, 0 ≤ m d) :
    FiniteRangeCertificate D m L θ ν ↔ HasRule (longer ν D m) L θ := by
  have hs : Shifts (longer ν D m) := by
    intro r k i
    unfold longer FiniteRange.interp
    congr 1
    apply sum_congr rfl
    intro d _
    rw [show i+k-((d:ℤ)+1) = i-((d:ℤ)+1)+k by omega,
        show i+k+((d:ℤ)+1) = i+((d:ℤ)+1)+k by omega]
  rw [rule_iff_rows hs]
  constructor
  · intro h a b C hc he
    obtain ⟨r,hz,hp,hq,hb⟩ := h.row a b C (fun i h => mem_Icc.mpr (hc i h)) he
    refine ⟨r,⟨?_,?_,?_⟩,?_⟩
    · intro i h
      exact hz i (by simp only [mem_Icc]; omega)
    · exact fun i h₁ h₂ => hp i (mem_Icc.mpr ⟨h₁,h₂⟩)
    · exact fun i h₁ h₂ => hq i (mem_Icc.mpr ⟨h₁,h₂⟩)
    · exact fun i h₁ h₂ => hb i (mem_Icc.mpr ⟨h₁,h₂⟩)
  · intro h
    refine ⟨hD,ht,hl,hn,hm,?_⟩
    intro a b C hc he
    obtain ⟨r,⟨hz,hp,hq⟩,hb⟩ := h a b C (fun i h => mem_Icc.mp (hc i h)) he
    refine ⟨r,?_,?_,?_,?_⟩
    · intro i h
      exact hz i (by simp only [mem_Icc] at h; omega)
    · exact fun i h => hp i (mem_Icc.mp h).1 (mem_Icc.mp h).2
    · exact fun i h => hq i (mem_Icc.mp h).1 (mem_Icc.mp h).2
    · exact fun i h => hb i (mem_Icc.mp h).1 (mem_Icc.mp h).2

end FirstFit.Words
