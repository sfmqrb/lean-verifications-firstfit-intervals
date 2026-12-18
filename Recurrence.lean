import Asymmetric

/-!
# Optional cross-check by finite recurrences

These proofs use only finite centered rows. This module is loaded by
the audit after the manuscript proofs, never by the manuscript proofs.
-/

namespace FirstFit
namespace PerHeightCertificate

variable {L θ ν μ : ℝ}

/-- The row S C forces positive neighbor weight. -/
theorem mu_pos (h : PerHeightCertificate L θ ν μ) : 0 < μ := by
  obtain ⟨r, _, hs, _, he⟩ := h.row (-1) 0 (fun i => decide (i = 0))
    (by intro i hi; simp at hi; omega) ⟨0, by decide⟩
  have h₁ := hs (-1) (by decide) (by decide) (by right; right; decide)
  have h₂ := he (-1) (by decide) (by decide)
  apply lt_of_le_of_ne h.mu_nonneg
  intro hz
  rw [← hz] at h₂
  norm_num at h₂
  linarith [h.theta_pos, mul_nonneg h.nu_nonneg h₁]

/-- Long centered rows after averaging the two sides.
The normalized variables are minus μ times the average rate at distance j. -/
def CenteredTests (L θ t : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ p : ℕ → ℝ,
    p 1 ≤ 0 ∧
    (∀ j, 2 ≤ j → j ≤ N → 0 ≤ p j) ∧
    2 * p 1 - t * p 0 ≤ L - θ ∧
    ∀ i, i + 1 ≤ N → p i + p (i+2) + θ ≤ t * p (i+1)

/-- Extract only the rows Q^(N-1) S C S Q^(N-1). -/
theorem centered (h : PerHeightCertificate L θ ν μ) :
    CenteredTests L θ (ν / μ) := by
  intro N hN
  obtain ⟨r, _, hs, hq, he⟩ :=
    h.row (-(N : ℤ)) (N : ℤ) (fun i => decide (i = 0))
      (by intro i hi; simp at hi; omega) ⟨0, by decide⟩
  let p : ℕ → ℝ := fun j => -(μ / 2) * (r (j : ℤ) + r (-(j : ℤ)))
  have hm : ν / μ * μ = ν := div_mul_cancel₀ _ h.mu_pos.ne'
  have hnorm (j : ℕ) : (ν / μ) * p j =
      -(ν / 2) * (r (j : ℤ) + r (-(j : ℤ))) := by
    dsimp [p]
    calc
      _ = -(ν / μ * μ / 2) * (r (j : ℤ) + r (-(j : ℤ))) := by ring
      _ = _ := by rw [hm]
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · have ha := hs 1 (by omega) (by omega) (by left; decide)
    have hb := hs (-1) (by omega) (by omega) (by right; right; decide)
    simp only [p, Nat.cast_one]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [h.mu_pos]) (add_nonneg ha hb)
  · intro j hj hjN
    have ha := hq (j : ℤ) (by omega) (by omega) (by simp; omega)
      (by simp; omega) (by simp; omega)
    have hb := hq (-(j : ℤ)) (by omega) (by omega) (by simp; omega)
      (by simp; omega) (by simp; omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [h.mu_pos]) (add_nonpos ha hb)
  · have hc := he 0 (by omega) (by omega)
    rw [hnorm]
    norm_num [p] at hc ⊢
    linarith only [hc]
  · intro i hi
    have ha := he ((i : ℤ) + 1) (by omega) (by omega)
    have hb := he (-((i : ℤ) + 1)) (by omega) (by omega)
    have hx : (i : ℤ) + 1 ≠ 0 := by omega
    have hy : -((i : ℤ) + 1) ≠ 0 := by omega
    simp only [decide_eq_true_eq, hx, hy, if_false] at ha hb
    rw [show (i : ℤ) + 1 - 1 = i by omega,
        show (i : ℤ) + 1 + 1 = ((i+2 : ℕ) : ℤ) by omega] at ha
    rw [show -((i : ℤ) + 1) - 1 = -((i+2 : ℕ) : ℤ) by omega,
        show -((i : ℤ) + 1) + 1 = -(i : ℤ) by omega] at hb
    rw [hnorm, Nat.cast_add i 1, Nat.cast_one]
    dsimp only [p]
    linarith only [ha, hb]

/-- A finite concave sequence lies above its chord at the first interior point. -/
private lemma chord (k : ℕ) (f : ℕ → ℝ)
    (hend : 0 ≤ f (k+1))
    (hconc : ∀ i, i < k → f i + f (i+2) ≤ 2 * f (i+1)) :
    (k : ℝ) * f 0 ≤ ((k : ℝ) + 1) * f 1 := by
  induction k generalizing f with
  | zero => simpa using hend
  | succ k ih =>
    have htail := ih (fun j => f (j+1)) (by simpa using hend)
      (by intro i hi; exact hconc (i+1) (by omega))
    have hfirst := mul_le_mul_of_nonneg_left (hconc 0 (by omega))
      (show 0 ≤ (k : ℝ) + 1 by positivity)
    simp only [Nat.cast_succ] at *
    linarith only [htail, hfirst]

/-- If t < 2, each long quiet segment is concave. Applying the chord bound
in both directions at its middle contradicts the recurrence. -/
theorem two_le {t : ℝ} (h : CenteredTests L θ t) (hθ : 0 < θ) : 2 ≤ t := by
  by_contra! ht
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (2 - t))
  have hk' := (div_lt_iff₀ (by linarith : 0 < 2 - t)).mp hk
  obtain ⟨p, _, hp, _, hr⟩ := h (2*k+4) (by omega)
  have conc (i : ℕ) (h₁ : 1 ≤ i) (h₂ : i+1 ≤ 2*k+4) :
      p i + p (i+2) ≤ 2 * p (i+1) := by
    linarith only [hr i h₂, hθ,
      mul_le_mul_of_nonneg_right ht.le (hp (i+1) (by omega) h₂)]
  let m := k+3
  have hleft := chord k (fun j => p (m-j))
    (hp _ (by dsimp [m]; omega) (by dsimp [m]; omega)) (by
      intro i hi
      have hc := conc (m-(i+2)) (by dsimp [m]; omega) (by dsimp [m]; omega)
      rw [show m - (i+2) + 2 = m - i by dsimp [m]; omega,
          show m - (i+2) + 1 = m - (i+1) by dsimp [m]; omega, add_comm] at hc
      exact hc)
  have hright := chord k (fun j => p (m+j))
    (hp _ (by dsimp [m]; omega) (by dsimp [m]; omega)) (by
      intro i hi
      simpa only [Nat.add_assoc] using conc (m+i) (by dsimp [m]; omega)
        (by dsimp [m]; omega))
  have hmid := hr (m-1) (by dsimp [m]; omega)
  rw [show m - 1 + 2 = m + 1 by rfl,
      show m - 1 + 1 = m by rfl] at hmid
  have hb : ((k : ℝ)+1)*t ≤ 2*k := by linarith
  have hf := mul_le_mul_of_nonneg_right hb (hp m (by dsimp [m]; omega) (by dsimp [m]; omega))
  have hk1 : 0 < (k : ℝ)+1 := by positivity
  have he := mul_le_mul_of_nonneg_left hmid hk1.le
  simp only [Nat.sub_zero, Nat.add_zero] at hleft hright
  linarith only [hleft, hright, he, hf, mul_pos hk1 hθ]

/-- Finite comparison principle for the slopes p(i+2) - q*p(i+1).
A violation of the claimed limit forces them to decrease by at least δ
at every step. The resulting quadratic bound contradicts nonnegativity. -/
private lemma slope_bound {t q B δ : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (htq : q*t ≤ 1 + q^2) (hδ : 0 < δ) (hdef : δ = q*θ - (1-q)*B)
    (p : ℕ → ℝ) (N : ℕ) (hneg : p 1 ≤ 0)
    (hp : ∀ j, 2 ≤ j → j ≤ N → 0 ≤ p j)
    (hr : ∀ i, i+1 ≤ N → p i + p (i+2) + θ ≤ t * p (i+1))
    (hstart : p 2 - q * p 1 ≤ B) :
    ∀ i : ℕ, i+2 ≤ N →
      p (i+2) - q * p (i+1) ≤ B - i*δ ∧
      p (i+2) ≤ (i+1 : ℝ)*(B-i*δ/2) := by
  intro i
  induction i with
  | zero =>
    intro _
    norm_num
    exact ⟨by linarith only [hstart], by linarith only [hstart, mul_nonpos_of_nonneg_of_nonpos hq.le hneg]⟩
  | succ i ih =>
    intro hi
    obtain ⟨hD, hP⟩ := ih (by omega)
    have hpos := hp (i+2) (by omega) (by omega)
    have he := mul_le_mul_of_nonneg_left (hr (i+1) (by omega)) hq.le
    have hsq := mul_le_mul_of_nonneg_right htq hpos
    have hcorr : 0 ≤ ((i : ℝ)+1)*(1-q)*δ :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hq')) hδ.le
    have hnext : p (i+3) - q * p (i+2) ≤ B - ((i : ℝ)+1)*δ := by
      apply le_of_mul_le_mul_left _ hq
      linarith only [he, hsq, hD, hcorr, hdef]
    rw [Nat.cast_succ]
    exact ⟨hnext, by linarith only [hP, hnext, mul_le_mul_of_nonneg_right hq' hpos]⟩

/-- Valid even at q = 1. At that endpoint it excludes t = 2. -/
theorem sharp_inequality {t q : ℝ} (h : CenteredTests L θ t) (hθ : 0 < θ)
    (hq : 0 < q) (hq' : q ≤ 1) (htq : q*t ≤ 1 + q^2) :
    t * θ ≤ (1-q) * (L-θ) := by
  have ht := two_le h hθ
  have ht0 : 0 < t := by linarith
  by_contra! hbad
  let B := (L-θ) / t - θ
  let δ := q*θ - (1-q)*B
  have hB : t * (B + θ) = L - θ := by
    dsimp [B]
    rw [sub_add_cancel, mul_div_cancel₀ _ ht0.ne']
  have hδ : 0 < δ := by
    apply pos_of_mul_pos_right _ ht0.le
    dsimp [δ]
    linarith only [hbad, hB, congrArg (fun x : ℝ => q*x) hB]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * B / δ)
  obtain ⟨p, hneg, hp, hc, hr⟩ := h (n+2) (by omega)
  have hcoef : 0 ≤ t * (t-q) - 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hq' ht0.le]
  have hstart : p 2 - q * p 1 ≤ B := by
    apply le_of_mul_le_mul_left _ ht0
    have hr₀ := mul_le_mul_of_nonneg_left (hr 0 (by omega)) ht0.le
    linarith only [hc, hr₀, hB, mul_nonpos_of_nonneg_of_nonpos hcoef hneg]
  have hh := (slope_bound hq hq' htq hδ rfl p (n+2) hneg hp hr hstart n le_rfl).2
  have hlarge : 2*B < (n : ℝ)*δ := (div_lt_iff₀ hδ).mp hn
  have hm : B - (n : ℝ)*δ/2 < 0 := by
    rw [sub_neg, lt_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm B]
    exact hlarge
  exact (not_lt_of_ge (hp (n+2) (by omega) le_rfl))
    (lt_of_le_of_lt hh (mul_neg_of_pos_of_neg (by positivity) hm))

theorem two_lt {t : ℝ} (h : CenteredTests L θ t) (hθ : 0 < θ) : 2 < t := by
  by_contra! ht
  have hh := sharp_inequality (q := 1) h hθ (by norm_num) le_rfl (by linarith)
  have ht0 : 0 < t := by linarith [two_le h hθ]
  linarith [mul_pos ht0 hθ]

/-- Parameter-specific sharp lower bound. -/
theorem ratio_ge_runK {t q : ℝ} (h : CenteredTests L θ t) (hθ : 0 < θ)
    (hq : 0 < q) (hq' : q < 1) (he : q + 1/q = t) :
    runK q ≤ L / θ := by
  have htq : q*t ≤ 1 + q^2 := by
    rw [← he, mul_add, mul_div_cancel₀ _ hq.ne']
    linarith
  have hb := sharp_inequality h hθ hq hq'.le htq
  unfold runK
  apply (div_le_div_iff₀ (sub_pos.mpr hq') hθ).mpr
  rw [← he] at hb
  linarith only [hb]

end PerHeightCertificate

/-- The sharp barrier already follows from the centered tests alone. -/
theorem centered_barrier {L θ ν μ : ℝ}
    (hmu : 0 < μ) (hθ : 0 < θ) (h : PerHeightCertificate.CenteredTests L θ (ν/μ)) :
    0 < μ ∧ 2 * μ < ν ∧
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧ q + 1/q = ν/μ ∧ runK q ≤ L/θ) ∧
    3 + 2 * Real.sqrt 2 ≤ L/θ ∧
    (L/θ = 3 + 2 * Real.sqrt 2 → ν/μ = 2 * Real.sqrt 2) := by
  have ht := PerHeightCertificate.two_lt h hθ
  obtain ⟨q, hq, hq', he⟩ := PerHeightCertificate.root_exists ht
  have hk := PerHeightCertificate.ratio_ge_runK h hθ hq hq' he
  have hm := runK_lower hq hq'
  refine ⟨hmu, (lt_div_iff₀ hmu).mp ht, ⟨q, hq, hq', he, hk⟩,
    hm.trans hk, ?_⟩
  intro hmin
  have hqs := (runK_eq_min_iff hq hq').mp (le_antisymm (hk.trans hmin.le) hm)
  rw [← he, hqs, run_nu_star]

/-- Theorem 6.1, symmetric immediate neighbors. The matching construction
uses the run rule with parameters (1+1/q, 1-q, q+1/q, 1). -/
theorem perHeightCertificate_recurrence {L θ ν μ : ℝ}
    (h : PerHeightCertificate L θ ν μ) :
    0 < μ ∧ 2 * μ < ν ∧
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧ q + 1/q = ν/μ ∧ runK q ≤ L/θ) ∧
    3 + 2 * Real.sqrt 2 ≤ L/θ ∧
    (L/θ = 3 + 2 * Real.sqrt 2 → ν/μ = 2 * Real.sqrt 2) := by
  exact centered_barrier h.mu_pos h.theta_pos h.centered

namespace AsymmetricCertificate
open PerHeightCertificate
variable {L θ ν μL μR : ℝ}

/-- Multiplying a single off-center inequality by a geometric factor
replaces both neighboring coefficients by their geometric mean. -/
private lemma tilt {d a b μ x y z : ℝ} (hd : 0 < d)
    (ha : d * a = μ) (hb : d * μ = b) (i : ℕ)
    (h : ν * y - (a * x + b * z) ≤ 0 - θ) :
    ν * (d^(i+1) * y) - μ * (d^i * x + d^(i+2) * z) ≤ -(d^(i+1) * θ) := by
  have hprev : d ^ (i+1) * a = μ * d^i := by rw [pow_succ, mul_assoc, ha, mul_comm]
  have hnext : d ^ (i+1) * b = μ * d^(i+2) := by rw [← hb, pow_succ d (i+1)]; ring
  calc
    _ = ν * (d^(i+1) * y) - ((d^(i+1)*a)*x + (d^(i+1)*b)*z) := by
      rw [hprev, hnext]; ring
    _ = d^(i+1) * (ν * y - (a * x + b * z)) := by ring
    _ ≤ d^(i+1) * (0 - θ) := mul_le_mul_of_nonneg_left h (pow_pos hd _).le
    _ = _ := by ring

private lemma reciprocal_pair {d e : ℝ} (hd : 0 < d) (hde : d * e = 1) (n : ℕ) :
    2 ≤ d^n + e^n := by
  have hm : d^n * e^n = 1 := by rw [← mul_pow, hde, one_pow]
  apply le_of_mul_le_mul_left _ (pow_pos hd n)
  linarith only [hm, sq_nonneg (d^n-1)]

/-- The asymmetric certificate gives exactly the centered tests required by
the symmetric lower bound. -/
theorem centered (h : AsymmetricCertificate L θ ν μL μR) :
    CenteredTests L θ (ν / Real.sqrt (μL * μR)) := by
  let μ := Real.sqrt (μL * μR)
  let d := μR / μ
  let e := μL / μ
  obtain ⟨hL, hR⟩ := h.weights_pos
  have hp := mul_pos hL hR
  have hμ : 0 < μ := Real.sqrt_pos.mpr hp
  have hsquare : μ * μ = μL * μR := Real.mul_self_sqrt hp.le
  have hd : 0 < d := div_pos hR hμ
  have he : 0 < e := div_pos hL hμ
  have hR' : d * μ = μR := div_mul_cancel₀ _ hμ.ne'
  have hL' : e * μ = μL := div_mul_cancel₀ _ hμ.ne'
  have hdL : d * μL = μ := by
    dsimp only [d]
    rw [div_mul_eq_mul_div, mul_comm μR μL, ← hsquare, mul_div_cancel_right₀ _ hμ.ne']
  have heR : e * μR = μ := by
    dsimp only [e]
    rw [div_mul_eq_mul_div, ← hsquare, mul_div_cancel_right₀ _ hμ.ne']
  have hde : d * e = 1 := by
    rw [show e = μL / μ from rfl, ← mul_div_assoc, hdL, div_self hμ.ne']
  intro N hN
  obtain ⟨r, _, hsafe, hquiet, hbound⟩ :=
    h.row (-(N : ℤ)) (N : ℤ) (fun i => decide (i = 0))
      (by intro i hi; simp at hi; omega) ⟨0, by decide⟩
  let p : ℕ → ℝ := fun j => -(μ / 2) * (d^j * r (j : ℤ) + e^j * r (-(j : ℤ)))
  have hnorm (j : ℕ) : (ν / μ) * p j =
      -(ν / 2) * (d^j * r (j : ℤ) + e^j * r (-(j : ℤ))) := by
    dsimp only [p]
    calc
      _ = -(ν / μ * μ / 2) * (d^j * r (j : ℤ) + e^j * r (-(j : ℤ))) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hμ.ne']
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · have ha := hsafe 1 (by omega) (by omega) (by left; decide)
    have hb := hsafe (-1) (by omega) (by omega) (by right; right; decide)
    simp only [p, Nat.cast_one, pow_one]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hμ])
      (add_nonneg (mul_nonneg hd.le ha) (mul_nonneg he.le hb))
  · intro j hj hjN
    have ha := hquiet (j : ℤ) (by omega) (by omega) (by simp; omega)
      (by simp; omega) (by simp; omega)
    have hb := hquiet (-(j : ℤ)) (by omega) (by omega) (by simp; omega)
      (by simp; omega) (by simp; omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [hμ])
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (pow_pos hd j).le ha)
        (mul_nonpos_of_nonneg_of_nonpos (pow_pos he j).le hb))
  · have hc := hbound 0 (by omega) (by omega)
    rw [hnorm]
    norm_num [p] at hc ⊢
    rw [← hL', ← hR'] at hc
    linarith only [hc]
  · intro i hi
    have ha := hbound ((i : ℤ) + 1) (by omega) (by omega)
    have hb := hbound (-((i : ℤ) + 1)) (by omega) (by omega)
    have hx : (i : ℤ) + 1 ≠ 0 := by omega
    have hy : -((i : ℤ) + 1) ≠ 0 := by omega
    simp only [decide_eq_true_eq, hx, hy, if_false] at ha hb
    rw [show (i : ℤ) + 1 - 1 = i by omega,
        show (i : ℤ) + 1 + 1 = ((i+2 : ℕ) : ℤ) by omega] at ha
    rw [show -((i : ℤ) + 1) - 1 = -((i+2 : ℕ) : ℤ) by omega,
        show -((i : ℤ) + 1) + 1 = -(i : ℤ) by omega, add_comm (μL * _)] at hb
    have hright := tilt hd hdL hR' i ha
    have hleft := tilt he heR hL' i hb
    have hforce := mul_le_mul_of_nonneg_right (reciprocal_pair hd hde (i+1)) h.theta_pos.le
    rw [hnorm, Nat.cast_add i 1, Nat.cast_one]
    dsimp only [p]
    linarith only [hright, hleft, hforce]

end AsymmetricCertificate

/-- Proposition 6.3(a). Both weights are positive and the parameter-specific
lower bound uses their geometric mean. -/
theorem asymmetricCertificate_recurrence {L θ ν μL μR : ℝ}
    (h : AsymmetricCertificate L θ ν μL μR) :
    0 < μL ∧ 0 < μR ∧ 0 < Real.sqrt (μL * μR) ∧ 2 * Real.sqrt (μL * μR) < ν ∧
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧ q + 1/q = ν / Real.sqrt (μL * μR) ∧
      3 + 2 * Real.sqrt 2 ≤ runK q ∧ runK q ≤ L/θ) ∧
    3 + 2 * Real.sqrt 2 ≤ L/θ ∧
    (L/θ = 3 + 2 * Real.sqrt 2 → ν / Real.sqrt (μL * μR) = 2 * Real.sqrt 2) := by
  obtain ⟨hl, hr⟩ := h.weights_pos
  obtain ⟨hm, hν, ⟨q, hq, hq', ht, hk⟩, hb, he⟩ :=
    centered_barrier (Real.sqrt_pos.mpr (mul_pos hl hr)) h.theta_pos h.centered
  exact ⟨hl, hr, hm, hν, ⟨q, hq, hq', ht, runK_lower hq hq', hk⟩, hb, he⟩

end FirstFit
