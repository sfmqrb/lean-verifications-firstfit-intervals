import PaperTent

/-!
# The geometric test on Y_N

The same test applies after the asymmetric change of weights.
-/
namespace FirstFit.FiniteRange
noncomputable section
open Finset
variable {D : ℕ} {μ : ℕ → ℝ} {L θ ν : ℝ}
variable {q A : ℝ}

private lemma shape_bounds (hq : 0 < q) (h1 : q < 1) (ha : 1 ≤ A) (i : ℤ) :
    0 ≤ shape q A i ∧ shape q A i ≤ A := by
  unfold shape
  split
  · exact ⟨zero_le_one, ha⟩
  · have ha0 : 0 ≤ A := zero_le_one.trans ha
    exact ⟨mul_nonneg ha0 (pow_nonneg hq.le _),
      mul_le_of_le_one_right ha0 (pow_le_one₀ hq.le h1.le)⟩

private lemma center_value (he : 2 * A * (∑ d ∈ range D, μ d * q^d) = ν) :
    interp D μ (shape q A) 0 = ν := by
  unfold interp
  rw [← he, mul_sum]
  apply sum_congr rfl
  intro d _
  have hn : (d:ℤ)+1 ≠ 0 := by omega
  have hn' : ((d:ℤ)+1).natAbs-1 = d := by omega
  rw [zero_sub, zero_add, shape_neg, shape, if_neg hn, hn']
  ring

private lemma quiet_shape (h : Tests D μ L θ ν)
    (hq : 0 < q) (h1 : q < 1) (ha : 1 ≤ A) (hAq : A*q ≤ 1)
    (he : ν*q ≤ (1+q^2)*(∑ d ∈ range D, μ d * q^d))
    (i : ℤ) (hi : 2 ≤ i.natAbs) :
    ν * shape q A i ≤ interp D μ (shape q A) i := by
  apply le_of_mul_le_mul_left _ hq
  calc
    _ = ν*q * shape q A i := by ring
    _ ≤ (1+q^2)*(∑ d ∈ range D, μ d * q^d)*shape q A i :=
      mul_le_mul_of_nonneg_right he (shape_bounds hq h1 ha i).1
    _ ≤ q * interp D μ (shape q A) i := by
      unfold interp
      rw [mul_sum, sum_mul, mul_sum]
      refine sum_le_sum ?_
      intro d hd
      have hp := mul_le_mul_of_nonneg_left (shape_pair hq h1 ha hAq i hi d) (h.hμ d hd)
      linarith only [hp]

private lemma shift_down (h : Tests D μ L θ ν)
    {w v : ℤ → ℝ} {e : ℝ} (he : 0 ≤ e) (hw : ∀ i, v i - e ≤ w i)
    (i : ℤ) :
    interp D μ v i - ν * e ≤ interp D μ w i := by
  calc
    _ ≤ interp D μ v i - (2 * ∑ d ∈ range D, μ d) * e :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right h.dominate he) _
    _ ≤ interp D μ w i := by
      unfold interp
      rw [mul_sum, sum_mul, ← sum_sub_distrib]
      refine sum_le_sum ?_
      intro d hd
      have h1 := mul_le_mul_of_nonneg_left (hw (i-((d:ℤ)+1))) (h.hμ d hd)
      have h2 := mul_le_mul_of_nonneg_left (hw (i+((d:ℤ)+1))) (h.hμ d hd)
      linarith only [h1,h2]

private lemma interp_mono (h : Tests D μ L θ ν) {w v : ℤ → ℝ}
    (hw : ∀ i, w i ≤ v i) (i : ℤ) : interp D μ w i ≤ interp D μ v i := by
  unfold interp
  exact sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left
    (add_le_add (hw _) (hw _)) (h.hμ d hd))

private lemma interp_max (h : Tests D μ L θ ν) {w : ℤ → ℝ}
    (hw : ∀ i, w i ≤ A) (ha : 0 ≤ A) (i : ℤ) : interp D μ w i ≤ ν * A := by
  calc
    _ ≤ interp D μ (fun _ => A) i := interp_mono h hw i
    _ = (2 * ∑ d ∈ range D, μ d) * A := by
      unfold interp
      rw [mul_sum, sum_mul]
      exact sum_congr rfl (fun d _ => by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right h.dominate ha

/-- A finite test with geometric weights. The center and the two protected
neighbors keep their full weights. Each quiet position pays the same small
truncation error, so the entire function vanishes outside the finite row. -/
theorem geometric_test (h : Tests D μ L θ ν)
    (hq : 0 < q) (h1 : q < 1) (ha : 1 ≤ A) (hAq : A*q ≤ 1)
    (hcenter : 2 * A * (∑ d ∈ range D, μ d * q^d) = ν)
    (hquiet : ν*q ≤ (1+q^2)*(∑ d ∈ range D, μ d * q^d))
    (N : ℕ) (hN : 0 < N) :
    (∑ i ∈ Icc (-(N:ℤ)-1) ((N:ℤ)+1), finiteWeight q A N i) ≤ L / θ := by
  have ha0 : 0 < A := zero_lt_one.trans_le ha
  let e := A*q^N
  have he : 0 ≤ e := by unfold e; positivity
  let w := fun i : ℤ => if i.natAbs ≤ 1 then shape q A i else max 0 (shape q A i - e)
  have hc (i : ℤ) (hi : i.natAbs ≤ 1) : w i = shape q A i := if_pos hi
  have hz : w 0 = 1 := by simp [w,shape]
  have hw (i : ℤ) : shape q A i - e ≤ w i := by
    unfold w
    split
    · exact sub_le_self _ he
    · exact le_max_right ..
  have hn (i : ℤ) : 0 ≤ w i := by
    unfold w
    split
    · exact (shape_bounds hq h1 ha i).1
    · exact le_max_left ..
  have hu (i : ℤ) : w i ≤ shape q A i := by
    unfold w
    split
    · exact le_rfl
    · exact max_le (shape_bounds hq h1 ha i).1 (sub_le_self _ he)
  have hs (i : ℤ) (_ : i ∈ Icc (-(N:ℤ)-1) ((N:ℤ)+1)) (hi : i.natAbs ≤ 1) :
      interp D μ w i ≤ ν * w i := by
    by_cases h0 : i = 0
    · subst i
      rw [hz, mul_one]
      exact (interp_mono h hu 0).trans_eq (center_value hcenter)
    · rw [hc i hi, shape, if_neg h0, show i.natAbs-1 = 0 by omega, pow_zero, mul_one]
      exact interp_max h (fun j => (hu j).trans (shape_bounds hq h1 ha j).2) ha0.le _
  have hout (i : ℤ) (hi : i ∉ Icc (-(N:ℤ)-1) ((N:ℤ)+1)) : w i = 0 := by
    simp only [mem_Icc] at hi
    have hbound : shape q A i ≤ e := by
      rw [shape, if_neg (by omega)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq.le h1.le (by omega)) ha0.le
    unfold w
    rw [if_neg (by omega),max_eq_left (sub_nonpos.mpr hbound)]
  have hq' (i : ℤ) (hi : i ∈ Icc (-(N:ℤ)-1) ((N:ℤ)+1)) (hi' : 2 ≤ i.natAbs) :
      ν * w i ≤ interp D μ w i := by
    have hf : w i = shape q A i - e := by
      simp only [mem_Icc] at hi
      have hb : e ≤ shape q A i := by
        rw [shape, if_neg (by omega)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hq.le h1.le (by omega)) ha0.le
      unfold w
      rw [if_neg (by omega), max_eq_right (sub_nonneg.mpr hb)]
    rw [hf, mul_sub]
    exact (sub_le_sub (quiet_shape h hq h1 ha hAq hquiet i hi') (le_refl (ν * e))).trans
      (shift_down h he hw i)
  have hsums : (∑ i ∈ Icc (-(N:ℤ)-1) ((N:ℤ)+1), finiteWeight q A N i) =
      ∑ i ∈ Icc (-(N:ℤ)-1) ((N:ℤ)+1), w i := by
    apply sum_congr rfl
    intro i hi
    simp only [mem_Icc] at hi
    by_cases h0 : i = 0
    · subst i
      simp [finiteWeight, hz]
    by_cases hi1 : i.natAbs = 1
    · rw [hc i hi1.le]
      simp [finiteWeight, shape, h0, hi1]
    have hle : i.natAbs ≤ N+1 := by omega
    have hb : e ≤ shape q A i := by
      rw [shape, if_neg h0]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq.le h1.le (by omega)) ha0.le
    unfold w
    rw [finiteWeight, if_neg h0, if_neg hi1, if_pos hle, if_neg (by omega : ¬i.natAbs ≤ 1),
      max_eq_right (sub_nonneg.mpr hb), shape, if_neg h0]
    exact mul_sub _ _ _
  rw [hsums]
  · apply (le_div_iff₀ h.hθ).mpr
    have HH := h.bound (a:=-(N:ℤ)-1) (b:=((N:ℤ)+1)) (by omega) (by omega)
      w hout (fun i _ => hn i) hs hq'
      (Or.inr ⟨by omega, fun i => by simp [w]⟩)
    rw [hz,mul_one,mul_comm] at HH
    exact HH

end
end FirstFit.FiniteRange
