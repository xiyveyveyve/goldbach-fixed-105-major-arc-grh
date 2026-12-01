import Mathlib

/-!
Elementary model energy bound (`V ≤ 6 * n`) for the fixed-105 major arcs of
`L-goldbach-cut-ecc49321b47da9fbbe2a2b95` (`Cut58ca4ad8fdff53030ef36c23` child 3).

No prime distribution input is used: Parseval over `[-1/2, 1/2]` gives full-period
mean square `n` for the geometric sum `∑ k ∈ Icc 1 n, e(k β)`, and the finite
rational sum `∑ q ∈ Icc 1 105, μ(q)^2 / φ(q)` is strictly below `6`.
-/

namespace Conjectures.Goldbach.Fixed105ModelEnergy_aux

open Finset MeasureTheory Real
open scoped ComplexConjugate

noncomputable section

def E (x : ℝ) : ℂ := Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I)

def geomSum (n : ℕ) (b : ℝ) : ℂ := ∑ k ∈ Finset.Icc (1 : ℕ) n, E (↑k * b)

theorem E_mul_conj (x y : ℝ) : E x * conj (E y) = E (x - y) := by
  unfold E
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem intervalIntegral_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      convert IntervalIntegrable.sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj)) using 1
      ext x
      simp
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hfs, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

theorem integral_cos_two_pi_int {m : ℤ} (hm : m ≠ 0) :
    ∫ b in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), Real.cos (2 * Real.pi * (m : ℝ) * b) = 0 := by
  have hc : (2 : ℝ) * Real.pi * (m : ℝ) ≠ 0 := by
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmR
  have hderiv : ∀ b ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
      HasDerivAt (fun x : ℝ => Real.sin (2 * Real.pi * (m : ℝ) * x) / (2 * Real.pi * (m : ℝ)))
        (Real.cos (2 * Real.pi * (m : ℝ) * b)) b := by
    intro b _
    have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * (m : ℝ) * x) (2 * Real.pi * (m : ℝ)) b := by
      simpa using (hasDerivAt_id b).const_mul (2 * Real.pi * (m : ℝ))
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * Real.pi * (m : ℝ) * x))
        (Real.cos (2 * Real.pi * (m : ℝ) * b) * (2 * Real.pi * (m : ℝ))) b :=
      (Real.hasDerivAt_sin (2 * Real.pi * (m : ℝ) * b)).comp b h1
    have h3 := h2.div_const (2 * Real.pi * (m : ℝ))
    convert h3 using 1
    field_simp [hc]
  have hint : IntervalIntegrable (fun b : ℝ => Real.cos (2 * Real.pi * (m : ℝ) * b))
      volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : 2 * Real.pi * (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) * Real.pi := by ring
  have h2 : 2 * Real.pi * (m : ℝ) * (-(1 / 2 : ℝ)) = ((-m : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [h1, h2, Real.sin_int_mul_pi, Real.sin_int_mul_pi]
  ring

theorem parseval_geomSum (n : ℕ) :
    ∫ b in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖geomSum n b‖ ^ (2 : ℕ) = (n : ℝ) := by
  have hpt : ∀ b : ℝ, ‖geomSum n b‖ ^ (2 : ℕ) =
      ∑ k ∈ Finset.Icc (1 : ℕ) n, ∑ j ∈ Finset.Icc (1 : ℕ) n,
        Real.cos (2 * Real.pi * (((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * b) := by
    intro b
    have hnorm : ‖geomSum n b‖ ^ (2 : ℕ) = (geomSum n b * conj (geomSum n b)).re := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm]
    unfold geomSum
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, E_mul_conj, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    unfold E
    rw [Complex.exp_ofReal_mul_I_re]
    congr 1
    push_cast
    ring
  simp_rw [hpt]
  rw [intervalIntegral_finset_sum]
  · have hinner_int : ∀ k ∈ Finset.Icc (1 : ℕ) n,
        (∫ b in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ∑ j ∈ Finset.Icc (1 : ℕ) n,
          Real.cos (2 * Real.pi * (((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * b)) =
        ∑ j ∈ Finset.Icc (1 : ℕ) n, ∫ b in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
          Real.cos (2 * Real.pi * (((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * b) := by
      intro k _
      exact intervalIntegral_finset_sum (Finset.Icc 1 n)
        (fun j b => Real.cos (2 * Real.pi * (((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * b)) _ _
        (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [Finset.sum_congr rfl hinner_int]
    have hinner : ∀ k ∈ Finset.Icc (1 : ℕ) n,
        (∑ j ∈ Finset.Icc (1 : ℕ) n,
          ∫ b in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
            Real.cos (2 * Real.pi * (((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * b)) = 1 := by
      intro k hk
      rw [Finset.sum_eq_single k]
      · simp
        norm_num
      · intro j _ hjk
        have hne : (k : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk.symm)
        exact integral_cos_two_pi_int hne
      · intro hnk; exact absurd hk hnk
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc]
    simp
  · intro k _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem geomSum_window_le {n : ℕ} {h : ℝ} (hh1 : h ≤ 1 / 2) :
    ∫ b in (-h)..h, ‖geomSum n b‖ ^ (2 : ℕ) ≤ (n : ℝ) := by
  have hcont : Continuous (fun b : ℝ => ‖geomSum n b‖ ^ (2 : ℕ)) := by
    unfold geomSum E
    fun_prop
  have hnn : ∀ b : ℝ, 0 ≤ ‖geomSum n b‖ ^ (2 : ℕ) := fun b => by positivity
  have h1 : ∫ b in (-h)..h, ‖geomSum n b‖ ^ (2 : ℕ) ≤
      ∫ b in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖geomSum n b‖ ^ (2 : ℕ) := by
    have hsplit1 : ∫ b in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖geomSum n b‖ ^ (2 : ℕ) =
        (∫ b in (-(1 / 2 : ℝ))..(-h), ‖geomSum n b‖ ^ (2 : ℕ)) +
        (∫ b in (-h)..(1 / 2 : ℝ), ‖geomSum n b‖ ^ (2 : ℕ)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have hsplit2 : ∫ b in (-h)..(1 / 2 : ℝ), ‖geomSum n b‖ ^ (2 : ℕ) =
        (∫ b in (-h)..h, ‖geomSum n b‖ ^ (2 : ℕ)) +
        (∫ b in h..(1 / 2 : ℝ), ‖geomSum n b‖ ^ (2 : ℕ)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have ha : 0 ≤ ∫ b in (-(1 / 2 : ℝ))..(-h), ‖geomSum n b‖ ^ (2 : ℕ) :=
      intervalIntegral.integral_nonneg (by linarith) (fun b _ => hnn b)
    have hb : 0 ≤ ∫ b in h..(1 / 2 : ℝ), ‖geomSum n b‖ ^ (2 : ℕ) :=
      intervalIntegral.integral_nonneg hh1 (fun b _ => hnn b)
    linarith
  linarith [parseval_geomSum n]

def moebiusTermQ (q : ℕ) : ℚ :=
  if Squarefree q then (1 : ℚ) / (q.totient : ℚ) else 0

theorem moebius_sq_div_totient_le_Q (q : ℕ) :
    ((ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) / (q.totient : ℝ)) = (moebiusTermQ q : ℝ) := by
  unfold moebiusTermQ
  by_cases hsq : Squarefree q
  · simp only [hsq, ↓reduceIte, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    have h1 : (((-1 : ℤ) ^ ArithmeticFunction.cardFactors q : ℤ) : ℝ) ^ (2 : ℕ) = 1 := by
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h1]
  · simp only [hsq, ↓reduceIte, Rat.cast_zero]
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

def sqfreeCheck (q : ℕ) : Bool :=
  (List.range' 2 9).all (fun d => decide (Nat.mod q (d * d) ≠ 0))

theorem sqfreeCheck_eq {q : ℕ} (hq1 : 1 ≤ q) (hq105 : q ≤ 105) :
    sqfreeCheck q = true ↔ Squarefree q := by
  unfold sqfreeCheck
  simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range']
  constructor
  · intro h d hd
    by_contra hnu
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · simp at hd; omega
      · exact hnu isUnit_one
    have hdd : d * d ≤ q := Nat.le_of_dvd (by omega) hd
    have hd10 : d ≤ 10 := by nlinarith
    exact h d ⟨d - 2, by omega, by omega⟩ (Nat.mod_eq_zero_of_dvd hd)
  · intro hsq d ⟨i, hi, hdi⟩ hmod
    have hdvd : d * d ∣ q := Nat.dvd_of_mod_eq_zero hmod
    have hu : IsUnit d := hsq d hdvd
    rw [Nat.isUnit_iff] at hu
    omega

def totientFast (q : ℕ) : ℕ :=
  (List.range q).countP (fun a => decide (Nat.gcd a q = 1))

theorem totientFast_eq (q : ℕ) : totientFast q = q.totient := by
  unfold totientFast
  rw [Nat.totient_eq_card_coprime]
  have h1 : (List.range q).countP (fun a => decide (Nat.gcd a q = 1)) =
      ((List.range q).filter (fun a => decide (Nat.gcd a q = 1))).length :=
    List.countP_eq_length_filter
  rw [h1]
  have h2 : (Finset.range q).filter (fun a => q.Coprime a) =
      ((List.range q).filter (fun a => decide (Nat.gcd a q = 1))).toFinset := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
      List.mem_range, decide_eq_true_eq, Nat.Coprime, Nat.gcd_comm]
  rw [h2, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]

def moebiusTermFast (q : ℕ) : ℚ :=
  if sqfreeCheck q then (1 : ℚ) / (totientFast q : ℚ) else 0

theorem list_sum_moebiusTermFast_le_six :
    ((List.range' 1 105).map moebiusTermFast).sum ≤ 6 := by
  decide +kernel

theorem sum_moebius_sq_div_totient_le_six :
    (∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
      (ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) / (q.totient : ℝ)) ≤ 6 := by
  have heq : ∀ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
      (ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) / (q.totient : ℝ) = (moebiusTermFast q : ℝ) := by
    intro q hq
    rw [moebius_sq_div_totient_le_Q]
    unfold moebiusTermQ moebiusTermFast
    rw [totientFast_eq]
    have hiff := sqfreeCheck_eq (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2
    by_cases hs : Squarefree q
    · simp [hs, hiff.mpr hs]
    · have hf : sqfreeCheck q = false := Bool.eq_false_iff.mpr fun h => hs (hiff.mp h)
      simp [hs, hf]
  rw [Finset.sum_congr rfl heq, ← Rat.cast_sum]
  have hlist : (∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), moebiusTermFast q) =
      ((List.range' 1 105).map moebiusTermFast).sum := by
    have hset : Finset.Icc (1 : ℕ) (105 : ℕ) = (List.range' 1 105).toFinset := by
      ext q
      simp only [Finset.mem_Icc, List.mem_toFinset, List.mem_range']
      constructor
      · intro ⟨h1, h2⟩; exact ⟨q - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [hset, List.sum_toFinset _ (List.nodup_range')]
  rw [hlist]
  exact_mod_cast list_sum_moebiusTermFast_le_six

theorem fixed105_model_energy :
    ∀ (n : ℕ), (4000000000000000000 : ℕ) < n → (30 : ℕ) ∣ n →
      (↑n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)) →
      ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ a ∈ Finset.range q with a.Coprime q,
        (∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
          ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) *
            ∑ k ∈ Finset.Icc (1 : ℕ) n, E (↑k * b)‖ ^ (2 : ℕ))
        ≤ (6 : ℝ) * (↑n : ℝ) := by
  intro n hn _ _
  have hterm : ∀ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
      (∑ a ∈ Finset.range q with a.Coprime q,
        ∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
          ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) *
            geomSum n b‖ ^ (2 : ℕ)) ≤
      ((ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) / (q.totient : ℝ)) * (n : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hphi_pos : 0 < q.totient := Nat.totient_pos.mpr hq1
    have hphiR : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast hphi_pos
    have hh1 : (105 : ℝ) / ((q : ℝ) * (n : ℝ)) ≤ 1 / 2 := by
      have hqn : (210 : ℝ) ≤ (q : ℝ) * (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have h2 : (210 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 210 ≤ n)
        nlinarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hpull : ∀ b : ℝ,
        ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * geomSum n b‖ ^ (2 : ℕ) =
          ((ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) / (q.totient : ℝ) ^ (2 : ℕ)) *
            ‖geomSum n b‖ ^ (2 : ℕ) := by
      intro b
      rw [norm_mul, mul_pow, norm_div, div_pow]
      simp only [Complex.norm_intCast, Complex.norm_natCast, sq_abs]
    simp_rw [hpull, intervalIntegral.integral_const_mul]
    rw [Finset.sum_const]
    have hcard : ((Finset.range q).filter (fun a => a.Coprime q)).card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext a
      simp [Nat.coprime_comm]
    rw [hcard, nsmul_eq_mul]
    have hwin := geomSum_window_le (n := n) hh1
    have hcoef_nn : 0 ≤ (ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) / (q.totient : ℝ) ^ (2 : ℕ) := by
      positivity
    calc (q.totient : ℝ) *
          (((ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) / (q.totient : ℝ) ^ (2 : ℕ)) *
            ∫ b in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)), ‖geomSum n b‖ ^ (2 : ℕ))
        ≤ (q.totient : ℝ) *
          (((ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) / (q.totient : ℝ) ^ (2 : ℕ)) * (n : ℝ)) := by
            gcongr
      _ = ((ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) / (q.totient : ℝ)) * (n : ℝ) := by
            field_simp [hphiR.ne']
  calc (∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ a ∈ Finset.range q with a.Coprime q,
          ∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
            ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) *
              ∑ k ∈ Finset.Icc (1 : ℕ) n, E (↑k * b)‖ ^ (2 : ℕ))
      ≤ ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
          ((ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) / (q.totient : ℝ)) * (n : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
          (ArithmeticFunction.moebius q : ℝ) ^ (2 : ℕ) / (q.totient : ℝ)) * (n : ℝ) := by
        rw [← Finset.sum_mul]
    _ ≤ (6 : ℝ) * (n : ℝ) := by
        exact mul_le_mul_of_nonneg_right sum_moebius_sq_div_totient_le_six (Nat.cast_nonneg n)

end
end Conjectures.Goldbach.Fixed105ModelEnergy_aux

theorem Conjectures.Goldbach.Fixed105ModelEnergy :
    have E : ℝ → ℂ := fun (x : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I);
    ∀ (n : ℕ), (4000000000000000000 : ℕ) < n → (30 : ℕ) ∣ n →
      (↑n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)) →
      ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ a ∈ Finset.range q with a.Coprime q,
        (∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
          ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) *
            ∑ k ∈ Finset.Icc (1 : ℕ) n, E (↑k * b)‖ ^ (2 : ℕ))
        ≤ (6 : ℝ) * (↑n : ℝ) :=
  Conjectures.Goldbach.Fixed105ModelEnergy_aux.fixed105_model_energy
