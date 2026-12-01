import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.FiniteFixedNonunitMangoldt
import Conjectures.Goldbach.FiniteMajorPhaseReducedParseval
import Conjectures.Goldbach.FiniteFixedChiConstantMode

section
open scoped BigOperators
open MeasureTheory

namespace Conjectures.Goldbach.Fixed105ApproxEnergyFromLargePsi_aux

noncomputable def E (x : ℝ) : ℂ :=
  Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I)

noncomputable def psiAP (q a m : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (m + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
    ArithmeticFunction.vonMangoldt k

noncomputable def D (q a m : ℕ) : ℝ :=
  psiAP q a m - (m : ℝ) / (Nat.totient q : ℝ)

noncomputable def F (q a n : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (1 : ℕ) n,
    (((if Nat.mod k q = Nat.mod a q then ArithmeticFunction.vonMangoldt k else 0) -
      1 / (Nat.totient q : ℝ) : ℝ) : ℂ) * E ((k : ℝ) * β)

theorem norm_E (x : ℝ) : ‖E x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem E_add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_E_sub_one_le (β : ℝ) : ‖E β - 1‖ ≤ 2 * Real.pi * |β| := by
  have hE : E β = Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) := by
    unfold E
    rw [mul_comm]
  rw [hE]
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * β))

theorem sum_by_parts_complex (f g : ℕ → ℂ) (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ Finset.range n, f k * g k =
      f (n - 1) * (∑ k ∈ Finset.range n, g k) -
        ∑ j ∈ Finset.range (n - 1), (f (j + 1) - f j) * (∑ k ∈ Finset.range (j + 1), g k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 0 < m + 1 := Nat.succ_pos m
    have ih' := ih hm
    change ∑ k ∈ Finset.range (m + 1 + 1), f k * g k =
      f (m + 1) * (∑ k ∈ Finset.range (m + 1 + 1), g k) -
        ∑ j ∈ Finset.range (m + 1), (f (j + 1) - f j) * (∑ k ∈ Finset.range (j + 1), g k)
    change ∑ k ∈ Finset.range (m + 1), f k * g k =
      f m * (∑ k ∈ Finset.range (m + 1), g k) -
        ∑ j ∈ Finset.range m, (f (j + 1) - f j) * (∑ k ∈ Finset.range (j + 1), g k) at ih'
    rw [Finset.sum_range_succ, ih',
      Finset.sum_range_succ (fun j => (f (j + 1) - f j) * ∑ k ∈ Finset.range (j + 1), g k),
      Finset.sum_range_succ g (m + 1)]
    ring

theorem abel_F_bound (q a n t : ℕ) (β : ℝ) (ht : t ≤ n) :
    ‖F q a n β‖ ≤ |D q a n| +
      2 * Real.pi * |β| * (∑ m ∈ Finset.Ico 0 t, |D q a m|) +
      2 * Real.pi * |β| * (∑ m ∈ Finset.Ico t n, |D q a m|) := by
  let w (k : ℕ) : ℝ := if Nat.mod k q = Nat.mod a q then ArithmeticFunction.vonMangoldt k else 0
  let bReal (k : ℕ) : ℝ := w (k + 1) - 1 / (Nat.totient q : ℝ)
  let b (k : ℕ) : ℂ := (bReal k : ℂ)
  let phase (k : ℕ) : ℂ := E (((k + 1 : ℕ) : ℝ) * β)
  let B : ℝ := 2 * Real.pi * |β|
  have hB : 0 ≤ B := by unfold B; positivity
  have hunit (k : ℕ) : ‖phase k‖ = 1 := norm_E _
  have hstep (k : ℕ) : phase (k + 1) = phase k * E β := by
    dsimp only [phase]
    rw [← E_add]
    congr 1
    push_cast
    ring
  have hdiff (k : ℕ) : ‖phase (k + 1) - phase k‖ ≤ B := by
    rw [hstep, show phase k * E β - phase k = phase k * (E β - 1) by ring,
      norm_mul, hunit, one_mul]
    exact norm_E_sub_one_le β
  have hPrefixReal (m : ℕ) : (∑ k ∈ Finset.range m, bReal k) = D q a m := by
    have hzero : w 0 = 0 := by simp [w]
    have hshift := Finset.sum_range_succ' w m
    simp only [hzero, add_zero] at hshift
    dsimp only [bReal]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hshift]
    simp only [D, psiAP, Finset.sum_filter, w]
    ring
  have hPrefix (m : ℕ) : ‖∑ k ∈ Finset.range m, b k‖ = |D q a m| := by
    change ‖∑ k ∈ Finset.range m, (bReal k : ℂ)‖ = _
    rw [← Complex.ofReal_sum, hPrefixReal, Complex.norm_real, Real.norm_eq_abs]
  have hF_eq : F q a n β = ∑ k ∈ Finset.range n, phase k • b k := by
    unfold F
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      have := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro i hi j hj hij
      have := Finset.mem_Icc.mp hi
      have := Finset.mem_Icc.mp hj
      omega
    · intro k hk
      have := Finset.mem_range.mp hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have := Finset.mem_Icc.mp hk
      have hk1 : k - 1 + 1 = k := by omega
      simp only [phase, b, bReal, w, hk1, smul_eq_mul, mul_comm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have ht0 : t = 0 := by omega
    subst ht0
    simp [F, D, psiAP]
  · have hAbel := sum_by_parts_complex phase b n hn
    have hMain : ‖phase (n - 1) * ∑ k ∈ Finset.range n, b k‖ = |D q a n| := by
      rw [norm_mul, hunit, one_mul, hPrefix]
    have hTerms : (∑ j ∈ Finset.range (n - 1), |D q a (j + 1)|) ≤
        ∑ m ∈ Finset.range n, |D q a m| := by
      have hReindex : (∑ j ∈ Finset.range (n - 1), |D q a (j + 1)|) =
          ∑ m ∈ Finset.Ico 1 n, |D q a m| := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
        · intro i _ j _ hij; omega
        · intro j hj; have := Finset.mem_Ico.mp hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; rfl
      rw [hReindex]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
      · intro m _ _; exact abs_nonneg _
    have hTail : ‖∑ j ∈ Finset.range (n - 1),
        (phase (j + 1) - phase j) * ∑ k ∈ Finset.range (j + 1), b k‖ ≤
        B * (∑ m ∈ Finset.range n, |D q a m|) := by
      calc ‖∑ j ∈ Finset.range (n - 1),
            (phase (j + 1) - phase j) * ∑ k ∈ Finset.range (j + 1), b k‖
          ≤ ∑ j ∈ Finset.range (n - 1),
              ‖(phase (j + 1) - phase j) * ∑ k ∈ Finset.range (j + 1), b k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (n - 1), B * |D q a (j + 1)| := by
            apply Finset.sum_le_sum
            intro j _
            rw [norm_mul, hPrefix]
            exact mul_le_mul_of_nonneg_right (hdiff j) (abs_nonneg _)
        _ = B * ∑ j ∈ Finset.range (n - 1), |D q a (j + 1)| := (Finset.mul_sum _ _ _).symm
        _ ≤ B * ∑ m ∈ Finset.range n, |D q a m| := mul_le_mul_of_nonneg_left hTerms hB
    have hSplit : ∑ m ∈ Finset.range n, |D q a m| =
        (∑ m ∈ Finset.Ico 0 t, |D q a m|) + (∑ m ∈ Finset.Ico t n, |D q a m|) := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_consecutive (fun m => |D q a m|) (Nat.zero_le t) ht]
    have hNorm : ‖F q a n β‖ ≤ |D q a n| + B * ∑ m ∈ Finset.range n, |D q a m| := by
      rw [hF_eq]
      simp_rw [smul_eq_mul]
      rw [hAbel]
      calc ‖phase (n - 1) * ∑ k ∈ Finset.range n, b k -
            ∑ j ∈ Finset.range (n - 1), (phase (j + 1) - phase j) * ∑ k ∈ Finset.range (j + 1), b k‖
          ≤ ‖phase (n - 1) * ∑ k ∈ Finset.range n, b k‖ +
              ‖∑ j ∈ Finset.range (n - 1), (phase (j + 1) - phase j) * ∑ k ∈ Finset.range (j + 1), b k‖ :=
            norm_sub_le _ _
        _ ≤ |D q a n| + B * ∑ m ∈ Finset.range n, |D q a m| := by
            rw [hMain]
            linarith [hTail]
    rw [hSplit, mul_add] at hNorm
    linarith

theorem abs_D_trivial (q a m : ℕ) (hq : 1 ≤ q) (hm : m ≤ 10 ^ 15) :
    |D q a m| ≤ (36 : ℝ) * (m : ℝ) + 36 := by
  have hpsi_nonneg : 0 ≤ psiAP q a m := by
    unfold psiAP
    exact Finset.sum_nonneg (fun k _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hpsi_le : psiAP q a m ≤ (35 : ℝ) * ((m : ℝ) + 1) := by
    unfold psiAP
    calc ∑ k ∈ (Finset.range (m + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
          ArithmeticFunction.vonMangoldt k
        ≤ ∑ k ∈ Finset.range (m + 1), ArithmeticFunction.vonMangoldt k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro k _ _; exact ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ ∑ _k ∈ Finset.range (m + 1), (35 : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h1 : ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp
          · have hkR : (k : ℝ) ≤ (10 ^ 15 : ℝ) := by exact_mod_cast hkm.trans hm
            have hlog : Real.log (k : ℝ) ≤ Real.log (10 ^ 15 : ℝ) :=
              Real.log_le_log (by positivity) hkR
            have hlog35 : Real.log (10 ^ 15 : ℝ) ≤ 35 := by
              rw [Real.log_le_iff_le_exp (by positivity)]
              have he : (2.71 : ℝ) ≤ Real.exp 1 := by
                have := Real.exp_one_gt_d9
                linarith
              calc (10 ^ 15 : ℝ) ≤ (2.71 : ℝ) ^ 35 := by norm_num
                _ ≤ (Real.exp 1) ^ 35 := pow_le_pow_left₀ (by norm_num) he 35
                _ = Real.exp 35 := by rw [← Real.exp_nat_mul]; norm_num
            linarith
      _ = (35 : ℝ) * ((m : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hphi : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
    have : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    exact_mod_cast this
  have hmain_nonneg : 0 ≤ (m : ℝ) / (Nat.totient q : ℝ) := by positivity
  have hmain_le : (m : ℝ) / (Nat.totient q : ℝ) ≤ (m : ℝ) :=
    div_le_self (Nat.cast_nonneg m) hphi
  unfold D
  rw [abs_le]
  constructor <;> linarith

theorem sum_range_nat_half_le (N : ℕ) :
    (∑ m ∈ Finset.range N, (m : ℝ)) ≤ (N : ℝ) ^ 2 / 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem norm_F_le_of_large_psi {q r n T : ℕ} {β : ℝ}
    (hq1 : 1 ≤ q) (hn : (4000000000000000000 : ℕ) < n)
    (hT : T = 1000000000000000)
    (hβ : |β| ≤ (105 : ℝ) / ((q : ℝ) * (n : ℝ)))
    (hLarge : ∀ m : ℕ, T ≤ m → m ≤ n → |D q r m| ≤ (m : ℝ) / (2 * 10 ^ 5)) :
    ‖F q r n β‖ ≤ (n : ℝ) * (1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5)) := by
  have ht : T ≤ n := by omega
  have hT_le : T ≤ 10 ^ 15 := by omega
  have hTR : (T : ℝ) = (10 : ℝ) ^ 15 := by
    rw [hT]
    norm_num
  have hAb := abel_F_bound q r n T β ht
  have hDn : |D q r n| ≤ (n : ℝ) / (2 * 10 ^ 5) := hLarge n ht le_rfl
  have hS1 : (∑ m ∈ Finset.Ico 0 T, |D q r m|) ≤ (37 : ℝ) * (T : ℝ) ^ 2 := by
    rw [Nat.Ico_zero_eq_range]
    calc ∑ m ∈ Finset.range T, |D q r m|
        ≤ ∑ m ∈ Finset.range T, ((36 : ℝ) * (m : ℝ) + 36) := by
          apply Finset.sum_le_sum
          intro m hm
          exact abs_D_trivial q r m hq1 ((Finset.mem_range.mp hm).le.trans hT_le)
      _ = 36 * (∑ m ∈ Finset.range T, (m : ℝ)) + 36 * (T : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          ring
      _ ≤ 36 * ((T : ℝ) ^ 2 / 2) + 36 * (T : ℝ) := by
          linarith [sum_range_nat_half_le T]
      _ ≤ 37 * (T : ℝ) ^ 2 := by
          rw [hTR]
          norm_num
  have hS2 : (∑ m ∈ Finset.Ico T n, |D q r m|) ≤ (n : ℝ) ^ 2 / (4 * 10 ^ 5) := by
    calc ∑ m ∈ Finset.Ico T n, |D q r m|
        ≤ ∑ m ∈ Finset.Ico T n, (m : ℝ) / (2 * 10 ^ 5) := by
          apply Finset.sum_le_sum
          intro m hm
          have hm' := Finset.mem_Ico.mp hm
          exact hLarge m hm'.1 hm'.2.le
      _ ≤ ∑ m ∈ Finset.range n, (m : ℝ) / (2 * 10 ^ 5) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
          · intro m _ _; positivity
      _ = (∑ m ∈ Finset.range n, (m : ℝ)) / (2 * 10 ^ 5) := (Finset.sum_div _ _ _).symm
      _ ≤ ((n : ℝ) ^ 2 / 2) / (2 * 10 ^ 5) :=
          div_le_div_of_nonneg_right (sum_range_nat_half_le n) (by positivity)
      _ = (n : ℝ) ^ 2 / (4 * 10 ^ 5) := by ring
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hnR : (4000000000000000000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpi : Real.pi ≤ 3.15 := by linarith [Real.pi_lt_d2]
  have h2piβ : 2 * Real.pi * |β| ≤ 661.5 / ((q : ℝ) * (n : ℝ)) := by
    have h1 : 2 * Real.pi * |β| ≤ 2 * 3.15 * ((105 : ℝ) / ((q : ℝ) * (n : ℝ))) := by
      have hpi0 : 0 ≤ 2 * Real.pi := by positivity
      calc 2 * Real.pi * |β| ≤ 2 * Real.pi * ((105 : ℝ) / ((q : ℝ) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hβ hpi0
        _ ≤ 2 * 3.15 * ((105 : ℝ) / ((q : ℝ) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show 2 * (3.15 : ℝ) * ((105 : ℝ) / ((q : ℝ) * (n : ℝ))) =
      661.5 / ((q : ℝ) * (n : ℝ)) by ring]
  have hS12 : (∑ m ∈ Finset.Ico 0 T, |D q r m|) +
      (∑ m ∈ Finset.Ico T n, |D q r m|) ≤
      (n : ℝ) ^ 2 * (1 / (4 * 10 ^ 5) + 1 / 400000) := by
    have h10 : (37 : ℝ) * (T : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / 400000 := by
      rw [hTR]
      have hsq : (4000000000000000000 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      linarith [show (37 : ℝ) * ((10 : ℝ) ^ 15) ^ 2 ≤ (4000000000000000000 : ℝ) ^ 2 / 400000 by norm_num]
    have hring : (n : ℝ) ^ 2 * (1 / (4 * 10 ^ 5) + 1 / 400000) =
        (n : ℝ) ^ 2 / (4 * 10 ^ 5) + (n : ℝ) ^ 2 / 400000 := by ring
    linarith
  have hTail : 2 * Real.pi * |β| * (∑ m ∈ Finset.Ico 0 T, |D q r m|) +
      2 * Real.pi * |β| * (∑ m ∈ Finset.Ico T n, |D q r m|) ≤
      (n : ℝ) * (350 / ((q : ℝ) * 10 ^ 5)) := by
    rw [← mul_add]
    have hsum_nonneg : 0 ≤ (∑ m ∈ Finset.Ico 0 T, |D q r m|) +
        (∑ m ∈ Finset.Ico T n, |D q r m|) := by
      exact add_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    calc 2 * Real.pi * |β| * ((∑ m ∈ Finset.Ico 0 T, |D q r m|) +
            (∑ m ∈ Finset.Ico T n, |D q r m|))
        ≤ (661.5 / ((q : ℝ) * (n : ℝ))) *
            ((n : ℝ) ^ 2 * (1 / (4 * 10 ^ 5) + 1 / 400000)) := by
          exact mul_le_mul h2piβ hS12 hsum_nonneg (by positivity)
      _ = (n : ℝ) * (661.5 * (1 / (4 * 10 ^ 5) + 1 / 400000) / (q : ℝ)) := by
          field_simp
      _ ≤ (n : ℝ) * (350 / ((q : ℝ) * 10 ^ 5)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [show (350 : ℝ) / ((q : ℝ) * 10 ^ 5) = (350 / 10 ^ 5) / (q : ℝ) by ring]
          apply div_le_div_of_nonneg_right _ (le_of_lt hqR)
          norm_num
  have hring2 : (n : ℝ) * (1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5)) =
      (n : ℝ) / (2 * 10 ^ 5) + (n : ℝ) * (350 / ((q : ℝ) * 10 ^ 5)) := by ring
  linarith

noncomputable def S (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (1 : ℕ) n, ↑(ArithmeticFunction.vonMangoldt k) * E ((k : ℝ) * t)

noncomputable def V (n : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (1 : ℕ) n, E ((k : ℝ) * β)

noncomputable def Rnc (q a n : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ (Finset.Icc (1 : ℕ) n).filter (fun k => ¬ Nat.Coprime k q),
    ↑(ArithmeticFunction.vonMangoldt k) * E ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β))

theorem E_mul_mod (q a k : ℕ) (hq : 0 < q) :
    E ((k : ℝ) * ((a : ℝ) / (q : ℝ))) = E ((a : ℝ) * ((Nat.mod k q : ℕ) : ℝ) / (q : ℝ)) := by
  unfold E
  have hdiv : (k : ℕ) = q * (k / q) + Nat.mod k q := (Nat.div_add_mod k q).symm
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have harg : (k : ℝ) * ((a : ℝ) / (q : ℝ)) =
      (a : ℝ) * ((Nat.mod k q : ℕ) : ℝ) / (q : ℝ) + (((a * (k / q) : ℕ) : ℤ) : ℝ) := by
    have hkR : (k : ℝ) = (q : ℝ) * ((k / q : ℕ) : ℝ) + ((Nat.mod k q : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    have haR : (((a * (k / q) : ℕ) : ℤ) : ℝ) = (a : ℝ) * ((k / q : ℕ) : ℝ) := by
      rw [Int.cast_natCast, Nat.cast_mul]
    rw [hkR, haR]
    field_simp [hq0]
    ring
  rw [harg]
  have h1 : (↑((2 : ℝ) * Real.pi * ((a : ℝ) * ((Nat.mod k q : ℕ) : ℝ) / (q : ℝ) +
      (((a * (k / q) : ℕ) : ℤ) : ℝ))) : ℂ) * Complex.I =
      (↑((2 : ℝ) * Real.pi * ((a : ℝ) * ((Nat.mod k q : ℕ) : ℝ) / (q : ℝ))) : ℂ) * Complex.I +
        (((a * (k / q) : ℕ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem S_sub_model_eq (q a n : ℕ) (β : ℝ) (hq : 0 < q) (ha : Nat.Coprime a q) :
    S n ((a : ℝ) / (q : ℝ) + β) -
      (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * V n β =
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        F q r n β * E ((a : ℝ) * (r : ℝ) / (q : ℝ))) + Rnc q a n β := by
  have hram : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      E ((a : ℝ) * (r : ℝ) / (q : ℝ))) = (ArithmeticFunction.moebius q : ℂ) := by
    have h := Conjectures.Goldbach.FiniteFixedChiConstantMode a q hq ha
    convert h using 2 with r
    unfold E
    congr 1
    push_cast
    ring
  have hVsplit : (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * V n β =
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        (∑ k ∈ Finset.Icc (1 : ℕ) n, ((1 / (q.totient : ℝ) : ℝ) : ℂ) * E ((k : ℝ) * β)) *
          E ((a : ℝ) * (r : ℝ) / (q : ℝ)) := by
    rw [← Finset.mul_sum, hram]
    unfold V
    rw [← Finset.mul_sum]
    push_cast
    ring
  have hFsplit : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      F q r n β * E ((a : ℝ) * (r : ℝ) / (q : ℝ))) =
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        (∑ k ∈ Finset.Icc (1 : ℕ) n,
          ((if Nat.mod k q = Nat.mod r q then ArithmeticFunction.vonMangoldt k else 0 : ℝ) : ℂ) *
            E ((k : ℝ) * β)) * E ((a : ℝ) * (r : ℝ) / (q : ℝ))) -
      (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * V n β := by
    rw [hVsplit, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← sub_mul]
    congr 1
    unfold F
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  have hScop : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      (∑ k ∈ Finset.Icc (1 : ℕ) n,
        ((if Nat.mod k q = Nat.mod r q then ArithmeticFunction.vonMangoldt k else 0 : ℝ) : ℂ) *
          E ((k : ℝ) * β)) * E ((a : ℝ) * (r : ℝ) / (q : ℝ))) =
      ∑ k ∈ (Finset.Icc (1 : ℕ) n).filter (fun k => Nat.Coprime k q),
        ↑(ArithmeticFunction.vonMangoldt k) * E ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    have hcop_mod_iff : ∀ k : ℕ, Nat.Coprime (Nat.mod k q) q ↔ Nat.Coprime k q := by
      intro k
      simp only [Nat.coprime_iff_gcd_eq_one]
      have h1 : Nat.gcd q k = Nat.gcd (Nat.mod k q) q := by
        rw [Nat.gcd_rec q k]
        rfl
      rw [Nat.gcd_comm k q, h1]
    by_cases hk : Nat.Coprime k q
    · rw [if_pos hk]
      have hmod_lt : Nat.mod k q < q := Nat.mod_lt k hq
      have hmod_cop : Nat.Coprime (Nat.mod k q) q := (hcop_mod_iff k).mpr hk
      rw [Finset.sum_eq_single (Nat.mod k q)]
      · have hmod_eq : Nat.mod (Nat.mod k q) q = Nat.mod k q := Nat.mod_eq_of_lt hmod_lt
        rw [hmod_eq, if_pos rfl]
        have hE : E ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
            E ((k : ℝ) * β) * E ((a : ℝ) * ((Nat.mod k q : ℕ) : ℝ) / (q : ℝ)) := by
          rw [mul_add, E_add, E_mul_mod q a k hq, mul_comm]
        rw [hE]
        ring
      · intro r hr hne
        have hr_lt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hrmod : Nat.mod r q = r := Nat.mod_eq_of_lt hr_lt
        rw [hrmod, if_neg (Ne.symm hne)]
        simp
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmod_lt, hmod_cop⟩) hnot
    · rw [if_neg hk]
      apply Finset.sum_eq_zero
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hr_lt : r < q := Finset.mem_range.mp hr'.1
      have hrmod : Nat.mod r q = r := Nat.mod_eq_of_lt hr_lt
      rw [hrmod]
      have hne : Nat.mod k q ≠ r := by
        intro heq
        apply hk
        exact (hcop_mod_iff k).mp (heq ▸ hr'.2)
      rw [if_neg hne]
      simp
  have hSsplit : S n ((a : ℝ) / (q : ℝ) + β) =
      (∑ k ∈ (Finset.Icc (1 : ℕ) n).filter (fun k => Nat.Coprime k q),
        ↑(ArithmeticFunction.vonMangoldt k) * E ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β))) +
      Rnc q a n β := by
    unfold S Rnc
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => Nat.Coprime k q) _).symm
  rw [hFsplit, hScop, hSsplit]
  ring

theorem norm_Rnc_le {q a n : ℕ} {β : ℝ} (hq1 : 1 ≤ q) (hq105 : q ≤ 105)
    (hn : (4000000000000000000 : ℕ) < n) (hn' : (n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ))) :
    ‖Rnc q a n β‖ ≤ (n : ℝ) / (10 : ℝ) ^ 9 := by
  have h1 : ‖Rnc q a n β‖ ≤
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime k q),
        ArithmeticFunction.vonMangoldt k := by
    unfold Rnc
    calc ‖∑ k ∈ (Finset.Icc (1 : ℕ) n).filter (fun k => ¬ Nat.Coprime k q),
            ↑(ArithmeticFunction.vonMangoldt k) * E ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖
        ≤ ∑ k ∈ (Finset.Icc (1 : ℕ) n).filter (fun k => ¬ Nat.Coprime k q),
            ‖↑(ArithmeticFunction.vonMangoldt k) * E ((k : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ (Finset.Icc (1 : ℕ) n).filter (fun k => ¬ Nat.Coprime k q),
            ArithmeticFunction.vonMangoldt k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime k q),
            ArithmeticFunction.vonMangoldt k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            have hk' := Finset.mem_filter.mp hk
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk'.1).2; omega), hk'.2⟩
          · intro k _ _; exact ArithmeticFunction.vonMangoldt_nonneg
  have h2 := Conjectures.Goldbach.FiniteFixedNonunitMangoldt q n hq1 (by omega)
  have hpf : (q.primeFactors.card : ℝ) ≤ 105 := by
    have hsub : q.primeFactors ⊆ Finset.Icc 1 105 := by
      intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      exact Finset.mem_Icc.mpr ⟨hp'.1.one_lt.le, (Nat.le_of_dvd (by omega) hp'.2.1).trans hq105⟩
    have hcard : q.primeFactors.card ≤ 105 := by
      calc q.primeFactors.card ≤ (Finset.Icc 1 105).card := Finset.card_le_card hsub
        _ = 105 := by decide
    exact_mod_cast hcard
  have hlogn : Real.log (n : ℝ) ≤ 55 := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog1 : Real.log (n : ℝ) < Real.exp (19 / 5 : ℝ) := by
      have := Real.log_lt_log hn0 hn'
      simpa [Real.log_exp] using this
    have h4 : Real.exp (19 / 5 : ℝ) ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
    have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have h4' : Real.exp 4 ≤ (2.72 : ℝ) ^ 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le he 4
    linarith [hlog1, h4, h4', show (2.72 : ℝ) ^ 4 ≤ 55 by norm_num]
  have hnR : (4000000000000000000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hprod : (q.primeFactors.card : ℝ) * Real.log (n : ℝ) ≤ 105 * 55 := by
    have h55 : Real.log (n : ℝ) ≤ 55 := by linarith
    exact mul_le_mul hpf h55 hlog_nonneg (by norm_num)
  linarith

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


theorem energy_q_le {q n T : ℕ}
    (hq1 : 1 ≤ q) (hq105 : q ≤ 105)
    (hn : (4000000000000000000 : ℕ) < n) (hn' : (n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)))
    (hT : T = 1000000000000000)
    (hLarge : ∀ r m : ℕ, r < q → Nat.Coprime r q → T ≤ m → m ≤ n →
      |D q r m| ≤ (m : ℝ) / (2 * 10 ^ 5)) :
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      (∫ (b : ℝ) in (-((105 : ℝ) / ((q : ℝ) * (n : ℝ))))..((105 : ℝ) / ((q : ℝ) * (n : ℝ))),
        ‖S n ((a : ℝ) / (q : ℝ) + b) -
          (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * V n b‖ ^ (2 : ℕ)) ≤
      (n : ℝ) * (420 * (q.totient : ℝ) *
        ((1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5)) ^ 2 + 1 / (10 : ℝ) ^ 18)) := by
  let h : ℝ := (105 : ℝ) / ((q : ℝ) * (n : ℝ))
  have hh0 : 0 ≤ h := by unfold h; positivity
  have hcont : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Continuous (fun b : ℝ =>
        ‖S n ((a : ℝ) / (q : ℝ) + b) -
          (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * V n b‖ ^ (2 : ℕ)) := by
    intro a _
    unfold S V E
    fun_prop
  have hsum_int : (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ∫ (b : ℝ) in (-h)..h,
        ‖S n ((a : ℝ) / (q : ℝ) + b) -
          (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * V n b‖ ^ (2 : ℕ)) =
      ∫ (b : ℝ) in (-h)..h,
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖S n ((a : ℝ) / (q : ℝ) + b) -
            (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * V n b‖ ^ (2 : ℕ) := by
    symm
    exact intervalIntegral_finset_sum
      ((Finset.range q).filter (fun a => Nat.Coprime a q)) _ (-h) h
      (fun a ha => (hcont a ha).intervalIntegrable _ _)
  rw [hsum_int]
  have hpt : ∀ b ∈ Set.uIcc (-h) h,
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖S n ((a : ℝ) / (q : ℝ) + b) -
          (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * V n b‖ ^ (2 : ℕ)) ≤
        2 * (q : ℝ) * (q.totient : ℝ) *
          ((n : ℝ) * (1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5))) ^ 2 +
        2 * (q.totient : ℝ) * ((n : ℝ) / (10 : ℝ) ^ 9) ^ 2 := by
    intro b hb
    have hb_abs : |b| ≤ h := by
      rw [Set.uIcc_of_le (by linarith)] at hb
      rw [abs_le]
      exact hb
    have hsplit : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖S n ((a : ℝ) / (q : ℝ) + b) -
          (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * V n b‖ ^ (2 : ℕ) ≤
        2 * ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
              F q r n b * E ((a : ℝ) * (r : ℝ) / (q : ℝ))‖ ^ (2 : ℕ) +
        2 * ((n : ℝ) / (10 : ℝ) ^ 9) ^ (2 : ℕ) := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      rw [S_sub_model_eq q a n b (by omega) ha'.2]
      have htri : ‖(∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            F q r n b * E ((a : ℝ) * (r : ℝ) / (q : ℝ))) + Rnc q a n b‖ ≤
          ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            F q r n b * E ((a : ℝ) * (r : ℝ) / (q : ℝ))‖ + ‖Rnc q a n b‖ :=
        norm_add_le _ _
      have hR : ‖Rnc q a n b‖ ≤ (n : ℝ) / (10 : ℝ) ^ 9 := norm_Rnc_le hq1 hq105 hn hn'
      have htri2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hR2 := pow_le_pow_left₀ (norm_nonneg _) hR 2
      nlinarith [sq_nonneg (‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            F q r n b * E ((a : ℝ) * (r : ℝ) / (q : ℝ))‖ - ‖Rnc q a n b‖),
        htri2, hR2]
    have hsum1 := Finset.sum_le_sum hsplit
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum1
    have hcard : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
      simp [Nat.totient, Nat.coprime_comm]
    rw [hcard] at hsum1
    have hpars : (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          F q r n b * E ((a : ℝ) * (r : ℝ) / (q : ℝ))‖ ^ 2) ≤
        (q : ℝ) * ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖F q r n b‖ ^ 2 :=
      Conjectures.Goldbach.FiniteMajorPhaseReducedParseval q (fun r => F q r n b) (by omega)
    have hFsum : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖F q r n b‖ ^ 2) ≤
        (q.totient : ℝ) * ((n : ℝ) * (1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5))) ^ 2 := by
      calc ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ‖F q r n b‖ ^ 2
          ≤ ∑ _r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
              ((n : ℝ) * (1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5))) ^ 2 := by
            apply Finset.sum_le_sum
            intro r hr
            have hr' := Finset.mem_filter.mp hr
            have hF := norm_F_le_of_large_psi hq1 hn hT hb_abs
              (fun m hm1 hm2 => hLarge r m (Finset.mem_range.mp hr'.1) hr'.2 hm1 hm2)
            exact pow_le_pow_left₀ (norm_nonneg _) hF 2
        _ = (q.totient : ℝ) * ((n : ℝ) * (1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5))) ^ 2 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
    nlinarith [hsum1, hpars, hFsum, hq0]
  have hint_lhs : IntervalIntegrable (fun b : ℝ =>
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖S n ((a : ℝ) / (q : ℝ) + b) -
          (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * V n b‖ ^ (2 : ℕ))
      volume (-h) h := by
    have hC : Continuous (fun b : ℝ =>
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖S n ((a : ℝ) / (q : ℝ) + b) -
            (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * V n b‖ ^ (2 : ℕ)) := by
      unfold S V E
      fun_prop
    exact hC.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by linarith : -h ≤ h) hint_lhs
    intervalIntegrable_const (fun b hb => hpt b (by rw [Set.uIcc_of_le (by linarith)]; exact hb))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have h1q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hlen : h - -h = 210 / ((q : ℝ) * (n : ℝ)) := by unfold h; ring
  rw [hlen] at hmono
  have hbound : 210 / ((q : ℝ) * (n : ℝ)) *
      (2 * (q : ℝ) * (q.totient : ℝ) *
          ((n : ℝ) * (1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5))) ^ 2 +
        2 * (q.totient : ℝ) * ((n : ℝ) / (10 : ℝ) ^ 9) ^ 2) ≤
      (n : ℝ) * (420 * (q.totient : ℝ) *
        ((1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5)) ^ 2 + 1 / (10 : ℝ) ^ 18)) := by
    have hterm2 : 210 / ((q : ℝ) * (n : ℝ)) * (2 * (q.totient : ℝ) * ((n : ℝ) / (10 : ℝ) ^ 9) ^ 2) ≤
        (n : ℝ) * (420 * (q.totient : ℝ) * (1 / (10 : ℝ) ^ 18)) := by
      have h1 : 210 / ((q : ℝ) * (n : ℝ)) * (2 * (q.totient : ℝ) * ((n : ℝ) / (10 : ℝ) ^ 9) ^ 2) =
          (n : ℝ) * (420 * (q.totient : ℝ) * (1 / (10 : ℝ) ^ 18)) / (q : ℝ) := by
        field_simp
        ring
      rw [h1]
      exact div_le_self (by positivity) h1q
    have hterm1 : 210 / ((q : ℝ) * (n : ℝ)) *
        (2 * (q : ℝ) * (q.totient : ℝ) *
          ((n : ℝ) * (1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5))) ^ 2) =
        (n : ℝ) * (420 * (q.totient : ℝ) *
          (1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5)) ^ 2) := by
      field_simp
      ring
    linarith [mul_add (210 / ((q : ℝ) * (n : ℝ)))
      (2 * (q : ℝ) * (q.totient : ℝ) *
        ((n : ℝ) * (1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5))) ^ 2)
      (2 * (q.totient : ℝ) * ((n : ℝ) / (10 : ℝ) ^ 9) ^ 2)]
  exact hmono.trans hbound

theorem sum_budget_le :
    (∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
      420 * (q.totient : ℝ) *
        ((1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5)) ^ 2 + 1 / (10 : ℝ) ^ 18)) ≤
      (1 : ℝ) / 10 := by
  have hterm : ∀ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
      420 * (q.totient : ℝ) *
        ((1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5)) ^ 2 + 1 / (10 : ℝ) ^ 18) ≤
      420 * ((105 : ℝ) / (2 * 10 ^ 10) + 2 * 350 / (2 * 10 ^ 10) +
        350 ^ 2 / ((q : ℝ) * 10 ^ 10) + 105 / (10 : ℝ) ^ 18) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq105 : q ≤ 105 := (Finset.mem_Icc.mp hq).2
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    have hphi_le_q : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    have hphi_le_105 : (q.totient : ℝ) ≤ 105 := by
      have : q.totient ≤ 105 := (Nat.totient_le q).trans hq105
      exact_mod_cast this
    have hexp : (q.totient : ℝ) *
        ((1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5)) ^ 2 + 1 / (10 : ℝ) ^ 18) =
        (q.totient : ℝ) / (4 * 10 ^ 10) +
          ((q.totient : ℝ) / (q : ℝ)) * (350 / 10 ^ 10) +
          ((q.totient : ℝ) / (q : ℝ)) * (350 ^ 2 / ((q : ℝ) * 10 ^ 10)) +
          (q.totient : ℝ) / (10 : ℝ) ^ 18 := by
      field_simp
      ring
    have hdiv1 : (q.totient : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hqR).mpr hphi_le_q
    rw [mul_assoc, hexp]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h1 : (q.totient : ℝ) / (4 * 10 ^ 10) ≤ 105 / (2 * 10 ^ 10) := by linarith
    have h2 : (q.totient : ℝ) / (q : ℝ) * (350 / 10 ^ 10) ≤ 2 * 350 / (2 * 10 ^ 10) := by
      nlinarith
    have h3 : (q.totient : ℝ) / (q : ℝ) * (350 ^ 2 / ((q : ℝ) * 10 ^ 10)) ≤
        350 ^ 2 / ((q : ℝ) * 10 ^ 10) := by
      have : 0 ≤ (350 : ℝ) ^ 2 / ((q : ℝ) * 10 ^ 10) := by positivity
      nlinarith
    have h4 : (q.totient : ℝ) / (10 : ℝ) ^ 18 ≤ 105 / (10 : ℝ) ^ 18 := by linarith
    linarith
  have hharm : (∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), (1 : ℝ) / (q : ℝ)) ≤ 7 := by
    have hblk : ∀ k : ℕ, (∑ q ∈ Finset.Ico ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)), (1 : ℝ) / (q : ℝ)) ≤ 1 := by
      intro k
      calc ∑ q ∈ Finset.Ico ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)), (1 : ℝ) / (q : ℝ)
          ≤ ∑ _q ∈ Finset.Ico ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1)), (1 : ℝ) / (((2 : ℕ) ^ k : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro q hq
            have hqlo : (2 : ℕ) ^ k ≤ q := (Finset.mem_Ico.mp hq).1
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hqlo)
        _ = (((2 : ℕ) ^ (k + 1) - (2 : ℕ) ^ k : ℕ) : ℝ) * ((1 : ℝ) / (((2 : ℕ) ^ k : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ = 1 := by
            have hsub : (2 : ℕ) ^ (k + 1) - (2 : ℕ) ^ k = (2 : ℕ) ^ k := by
              rw [pow_succ]
              omega
            rw [hsub]
            have hpos : (((2 : ℕ) ^ k : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hpos]
    have hsub : Finset.Icc (1 : ℕ) (105 : ℕ) ⊆ Finset.Ico ((2 : ℕ) ^ 0) ((2 : ℕ) ^ 7) := by
      intro q hq
      have hq' := Finset.mem_Icc.mp hq
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hdyadic : ∀ m : ℕ, (∑ q ∈ Finset.Ico ((2 : ℕ) ^ 0) ((2 : ℕ) ^ m), (1 : ℝ) / (q : ℝ)) ≤ (m : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hle : (2 : ℕ) ^ 0 ≤ (2 : ℕ) ^ m := Nat.one_le_two_pow
        have hle2 : (2 : ℕ) ^ m ≤ (2 : ℕ) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
        rw [← Finset.sum_Ico_consecutive (fun q : ℕ => (1 : ℝ) / (q : ℝ)) hle hle2]
        push_cast
        linarith [ih, hblk m]
    calc ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), (1 : ℝ) / (q : ℝ)
        ≤ ∑ q ∈ Finset.Ico ((2 : ℕ) ^ 0) ((2 : ℕ) ^ 7), (1 : ℝ) / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (7 : ℝ) := by simpa using hdyadic 7
  have hfinal : 420 * (105 * ((105 : ℝ) / (2 * 10 ^ 10) + 2 * 350 / (2 * 10 ^ 10) + 105 / (10 : ℝ) ^ 18) +
        (350 ^ 2 / 10 ^ 10) * ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), (1 : ℝ) / (q : ℝ)) ≤ 1 / 10 := by
    generalize hH : (∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), (1 : ℝ) / (q : ℝ)) = H at hharm
    nlinarith [hharm]
  calc ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
        420 * (q.totient : ℝ) *
          ((1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5)) ^ 2 + 1 / (10 : ℝ) ^ 18)
      ≤ ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
          420 * ((105 : ℝ) / (2 * 10 ^ 10) + 2 * 350 / (2 * 10 ^ 10) +
            350 ^ 2 / ((q : ℝ) * 10 ^ 10) + 105 / (10 : ℝ) ^ 18) := Finset.sum_le_sum hterm
    _ = 420 * (105 * ((105 : ℝ) / (2 * 10 ^ 10) + 2 * 350 / (2 * 10 ^ 10) + 105 / (10 : ℝ) ^ 18) +
          (350 ^ 2 / 10 ^ 10) * ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), (1 : ℝ) / (q : ℝ)) := by
        rw [← Finset.mul_sum]
        apply congrArg ((420 : ℝ) * ·)
        simp_rw [show ∀ q : ℕ, (105 : ℝ) / (2 * 10 ^ 10) + 2 * 350 / (2 * 10 ^ 10) +
            350 ^ 2 / ((q : ℝ) * 10 ^ 10) + 105 / (10 : ℝ) ^ 18 =
            ((105 : ℝ) / (2 * 10 ^ 10) + 2 * 350 / (2 * 10 ^ 10) + 105 / (10 : ℝ) ^ 18) +
            (350 ^ 2 / 10 ^ 10) * ((1 : ℝ) / (q : ℝ)) by intro q; ring]
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
          ← Finset.mul_sum]
        have hcard : ((105 + 1 - 1 : ℕ) : ℝ) = 105 := by norm_num
        rw [hcard]
    _ ≤ 1 / 10 := hfinal

end Conjectures.Goldbach.Fixed105ApproxEnergyFromLargePsi_aux
end

section
theorem hLargePsi_of_Main :
    ∀ (q a m : ℕ), 1 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q → 1000000000000000 ≤ m →
      |(∑ k ∈ (Finset.range (m + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
          ArithmeticFunction.vonMangoldt k) - (m : ℝ) / (Nat.totient q : ℝ)|
        ≤ (m : ℝ) / (2 * 10 ^ 5) := by
  have hRH_zeta : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs_re hs1 hz
    have htriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      linarith
    have hhalf := riemannZeta_eq_zero_re s hz htriv hs1
    linarith
  have hRH_L : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
    LFunction_ne_zero_of_half_lt_re
  intro q a m hq1 hq105 haq hacop hm
  have hm_real : (1000000000000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hfloor : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
  have hsum_range_eq_Icc (P : ℕ → Prop) [DecidablePred P] :
      (∑ k ∈ (Finset.range (m + 1)).filter P, ArithmeticFunction.vonMangoldt k) =
        ∑ k ∈ (Finset.Icc 1 m).filter P, ArithmeticFunction.vonMangoldt k := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hk.2⟩
    · intro k hk hnot
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hnot
      have hk_bad : ¬ (1 ≤ k ∧ k ≤ m) := fun h => hnot ⟨h, hk.2⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simp
  let t : ℝ := (m : ℝ) / 1000000000000000
  have ht1 : 1 ≤ t := by
    dsimp [t]
    linarith
  have ht0 : 0 ≤ t := by linarith
  let u : ℝ := t ^ (1 / 8 : ℝ)
  have hu1 : 1 ≤ u := Real.one_le_rpow ht1 (by norm_num)
  have hu0 : 0 ≤ u := by linarith
  have hu8 : u ^ 8 = t := by
    dsimp [u]
    rw [← Real.rpow_natCast (t ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul ht0]
    norm_num
  have hsqrt_t : Real.sqrt t = u ^ 4 := by
    dsimp [u]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul ht0]
    norm_num
  have hm_eq_u8 : (m : ℝ) = 1000000000000000 * u ^ 8 := by
    rw [hu8]
    dsimp [t]
    ring
  have hsqrt_m : Real.sqrt (m : ℝ) ≤ 31622777 * u ^ 4 := by
    have hm_t : (m : ℝ) = 1000000000000000 * t := by
      dsimp [t]
      ring
    rw [hm_t, Real.sqrt_mul (by norm_num), hsqrt_t]
    have hsqrt_15 : Real.sqrt 1000000000000000 ≤ 31622777 := by
      rw [Real.sqrt_le_iff]
      norm_num
    exact mul_le_mul_of_nonneg_right hsqrt_15 (by positivity)
  have hlog_m : Real.log (m : ℝ) ≤ 43 * u := by
    have hm_t : (m : ℝ) = 1000000000000000 * t := by
      dsimp [t]
      ring
    rw [hm_t, Real.log_mul (by norm_num) (by linarith)]
    have hlog15 : Real.log 1000000000000000 ≤ 35 := by
      have hexp1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h15 : (1000000000000000 : ℝ) ≤ Real.exp 35 := by
        calc
          (1000000000000000 : ℝ) ≤ (2.71 : ℝ) ^ 35 := by norm_num
          _ ≤ (Real.exp 1) ^ 35 := pow_le_pow_left₀ (by norm_num) hexp1 35
          _ = Real.exp 35 := by rw [← Real.exp_nat_mul]; norm_num
      calc
        Real.log 1000000000000000 ≤ Real.log (Real.exp 35) :=
          Real.log_le_log (by norm_num) h15
        _ = 35 := Real.log_exp 35
    have hlogt : Real.log t ≤ 8 * u := by
      have hdiv := Real.log_le_rpow_div ht0 (by norm_num : (0 : ℝ) < 1 / 8)
      dsimp [u]
      linarith
    linarith
  have hlog_m0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  have hpi : (3.14 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hu4_le : u ^ 4 ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
  have hu5_le : u ^ 5 ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
  have hu6_le : u ^ 6 ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
  have hu1_le : u ≤ u ^ 8 := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
  rcases Nat.lt_trichotomy q 2 with hq_lt2 | rfl | hq_ge3
  · have hq_eq1 : q = 1 := by omega
    subst hq_eq1
    have ha0 : a = 0 := by omega
    subst ha0
    have hphi : Nat.totient 1 = 1 := by decide
    have hkmod1 : ∀ k : ℕ, Nat.mod k 1 = 0 := fun k => Nat.mod_one k
    have hIcc : (Finset.Icc 1 m).filter (fun k => Nat.mod k 1 = Nat.mod 0 1) = Finset.Icc 1 m := by
      ext k
      simp [hkmod1]
    rw [hsum_range_eq_Icc, hIcc, hphi, Nat.cast_one, div_one]
    have hschoen := Conjectures.Goldbach.RhSchoenfeldPsi hRH_zeta (m : ℝ) (by linarith)
    rw [hfloor] at hschoen
    refine hschoen.trans ?_
    have h1 : (Real.log (m : ℝ)) ^ 2 ≤ 1849 * u ^ 2 := by
      nlinarith [hlog_m, hlog_m0, hu1]
    have h2 : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 ≤
        (31622777 * u ^ 4) * (1849 * u ^ 2) :=
      mul_le_mul hsqrt_m h1 (sq_nonneg _) (by positivity)
    have h3 : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) ≤
        (31622777 * 1849 / (8 * 3.14)) * u ^ 6 := by
      calc Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi)
          ≤ ((31622777 * u ^ 4) * (1849 * u ^ 2)) / (8 * 3.14) :=
            div_le_div₀ (by positivity) h2 (by positivity) (by linarith)
        _ = (31622777 * 1849 / (8 * 3.14)) * u ^ 6 := by ring
    calc
      Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi)
          ≤ (31622777 * 1849 / (8 * 3.14)) * u ^ 6 := h3
      _ ≤ (31622777 * 1849 / (8 * 3.14)) * u ^ 8 :=
          mul_le_mul_of_nonneg_left hu6_le (by norm_num)
      _ ≤ (1000000000000000 / (2 * 10 ^ 5)) * u ^ 8 :=
          mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hu0 8)
      _ = (m : ℝ) / (2 * 10 ^ 5) := by rw [hm_eq_u8]; ring
  · have ha1 : a = 1 := by
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl
      · simp at hacop
      · rfl
    subst ha1
    have hphi : Nat.totient 2 = 1 := by decide
    rw [hphi, Nat.cast_one, div_one]
    have hschoen := Conjectures.Goldbach.RhSchoenfeldPsi hRH_zeta (m : ℝ) (by linarith)
    rw [hfloor] at hschoen
    have hnonunit := Conjectures.Goldbach.FiniteFixedNonunitMangoldt 2 m (by omega) (by omega)
    have hcard : (2 : ℕ).primeFactors.card = 1 := by
      rw [Nat.Prime.primeFactors Nat.prime_two, Finset.card_singleton]
    rw [hcard, Nat.cast_one, one_mul] at hnonunit
    have hsplit : (∑ k ∈ Finset.range (m + 1), ArithmeticFunction.vonMangoldt k) =
        (∑ k ∈ (Finset.range (m + 1)).filter (fun k => Nat.mod k 2 = Nat.mod 1 2),
          ArithmeticFunction.vonMangoldt k) +
        (∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ Nat.Coprime k 2),
          ArithmeticFunction.vonMangoldt k) := by
      have hiff : ∀ k, (Nat.mod k 2 = Nat.mod 1 2) ↔ Nat.Coprime k 2 := by
        intro k
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        have h12 : Nat.mod 1 2 = 1 := by decide
        rw [h12]
        constructor
        · intro hk h2d
          have h0 : Nat.mod k 2 = 0 := Nat.mod_eq_zero_of_dvd h2d
          exact Nat.zero_ne_one (h0.symm.trans hk)
        · intro hndvd
          set r := Nat.mod k 2
          have hr_lt : r < 2 := Nat.mod_lt k (by decide)
          have hr_ne0 : r ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
          omega
      have hcongr : (Finset.range (m + 1)).filter (fun k => Nat.mod k 2 = Nat.mod 1 2) =
          (Finset.range (m + 1)).filter (fun k => Nat.Coprime k 2) := by
        ext k
        simp [hiff k]
      rw [hcongr]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1))
        (fun k => Nat.Coprime k 2) ArithmeticFunction.vonMangoldt).symm
    have hsum_all : (∑ k ∈ Finset.range (m + 1), ArithmeticFunction.vonMangoldt k) =
        ∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k := by
      have := hsum_range_eq_Icc (fun _ => True)
      simpa using this
    have hnonneg_nonunit : 0 ≤ ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ Nat.Coprime k 2),
        ArithmeticFunction.vonMangoldt k :=
      Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hdiff_le : |(∑ k ∈ (Finset.range (m + 1)).filter (fun k => Nat.mod k 2 = Nat.mod 1 2),
        ArithmeticFunction.vonMangoldt k) - (m : ℝ)| ≤
        Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) + Real.log (m : ℝ) := by
      have heq : (∑ k ∈ (Finset.range (m + 1)).filter (fun k => Nat.mod k 2 = Nat.mod 1 2),
          ArithmeticFunction.vonMangoldt k) - (m : ℝ) =
          ((∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ)) -
          (∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ Nat.Coprime k 2),
            ArithmeticFunction.vonMangoldt k) := by
        linarith [hsplit, hsum_all]
      rw [heq]
      calc
        |((∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ)) -
            (∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ Nat.Coprime k 2),
              ArithmeticFunction.vonMangoldt k)|
            ≤ |(∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k) - (m : ℝ)| +
              |∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ Nat.Coprime k 2),
                ArithmeticFunction.vonMangoldt k| := abs_sub _ _
        _ ≤ Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) + Real.log (m : ℝ) := by
            rw [abs_of_nonneg hnonneg_nonunit]
            exact add_le_add hschoen hnonunit
    refine hdiff_le.trans ?_
    have h1 : (Real.log (m : ℝ)) ^ 2 ≤ 1849 * u ^ 2 := by
      nlinarith [hlog_m, hlog_m0, hu1]
    have h2 : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) ≤
        (31622777 * 1849 / (8 * 3.14)) * u ^ 6 := by
      calc Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi)
          ≤ ((31622777 * u ^ 4) * (1849 * u ^ 2)) / (8 * 3.14) :=
            div_le_div₀ (by positivity) (mul_le_mul hsqrt_m h1 (sq_nonneg _) (by positivity))
              (by positivity) (by linarith)
        _ = (31622777 * 1849 / (8 * 3.14)) * u ^ 6 := by ring
    calc
      Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) + Real.log (m : ℝ)
          ≤ (31622777 * 1849 / (8 * 3.14)) * u ^ 6 + 43 * u := add_le_add h2 hlog_m
      _ ≤ (31622777 * 1849 / (8 * 3.14)) * u ^ 8 + 43 * u ^ 8 := by gcongr
      _ = (31622777 * 1849 / (8 * 3.14) + 43) * u ^ 8 := by ring
      _ ≤ (1000000000000000 / (2 * 10 ^ 5)) * u ^ 8 :=
          mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hu0 8)
      _ = (m : ℝ) / (2 * 10 ^ 5) := by rw [hm_eq_u8]; ring
  · have hq3 : 3 ≤ q := hq_ge3
    have hgm := Conjectures.Goldbach.GmUnsmoothPsiAp hRH_L (m : ℝ) q a (by linarith) hq3 hacop
    rw [hfloor] at hgm
    have hfilt_eq : (Finset.Icc 1 m).filter (fun k => Nat.mod k q = Nat.mod a q) =
        (Finset.Icc 1 m).filter (fun k => Nat.ModEq q k a) := by
      ext k
      rw [Finset.mem_filter, Finset.mem_filter]
      rfl
    rw [hsum_range_eq_Icc, hfilt_eq]
    refine hgm.trans ?_
    have hlog_q : Real.log (q : ℝ) ≤ 5 := by
      have hexp1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hq_exp : (q : ℝ) ≤ Real.exp 5 := by
        have hq_r : (q : ℝ) ≤ 105 := by exact_mod_cast hq105
        calc (q : ℝ) ≤ 105 := hq_r
          _ ≤ (2.71 : ℝ) ^ 5 := by norm_num
          _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) hexp1 5
          _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      calc Real.log (q : ℝ) ≤ Real.log (Real.exp 5) := Real.log_le_log hq0 hq_exp
        _ = 5 := Real.log_exp 5
    have hlog_q0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
    have hterm1 : (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) ≤ 1849 * u ^ 2 / (8 * 3.14) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith)
      nlinarith [hlog_m, hlog_m0, hu1]
    have hterm2 : Real.log (q : ℝ) * Real.log (m : ℝ) / (2 * Real.pi) ≤ 5 * (43 * u) / (2 * 3.14) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith)
      exact mul_le_mul hlog_q hlog_m hlog_m0 (by norm_num)
    have hterm3 : (3 / 4 : ℝ) * Real.log (m : ℝ) ≤ (3 / 4 : ℝ) * (43 * u) := by linarith [hlog_m]
    have hterm4 : (1 / 2 : ℝ) * Real.log (q : ℝ) ≤ (5 / 2 : ℝ) := by linarith [hlog_q]
    have hbr_pos : 0 ≤ (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) +
        Real.log (q : ℝ) * Real.log (m : ℝ) / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log (m : ℝ) + (1 / 2 : ℝ) * Real.log (q : ℝ) := by positivity
    have hbr_le : (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) +
        Real.log (q : ℝ) * Real.log (m : ℝ) / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log (m : ℝ) + (1 / 2 : ℝ) * Real.log (q : ℝ) ≤
        1849 * u ^ 2 / (8 * 3.14) + 5 * (43 * u) / (2 * 3.14) + (3 / 4 : ℝ) * (43 * u) + 5 / 2 := by
      linarith [hterm1, hterm2, hterm3, hterm4]
    have hprod : Real.sqrt (m : ℝ) * ((Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) +
        Real.log (q : ℝ) * Real.log (m : ℝ) / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log (m : ℝ) + (1 / 2 : ℝ) * Real.log (q : ℝ)) ≤
        (31622777 * u ^ 4) *
          (1849 * u ^ 2 / (8 * 3.14) + 5 * (43 * u) / (2 * 3.14) + (3 / 4 : ℝ) * (43 * u) + 5 / 2) :=
      mul_le_mul hsqrt_m hbr_le hbr_pos (by positivity)
    calc
      Real.sqrt (m : ℝ) * ((Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) +
          Real.log (q : ℝ) * Real.log (m : ℝ) / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log (m : ℝ) + (1 / 2 : ℝ) * Real.log (q : ℝ))
          ≤ (31622777 * u ^ 4) *
              (1849 * u ^ 2 / (8 * 3.14) + 5 * (43 * u) / (2 * 3.14) + (3 / 4 : ℝ) * (43 * u) + 5 / 2) := hprod
      _ = 31622777 * (1849 / (8 * 3.14) * u ^ 6 + 215 / (2 * 3.14) * u ^ 5 +
              129 / 4 * u ^ 5 + 5 / 2 * u ^ 4) := by ring
      _ ≤ 31622777 * (1849 / (8 * 3.14) * u ^ 8 + 215 / (2 * 3.14) * u ^ 8 +
              129 / 4 * u ^ 8 + 5 / 2 * u ^ 8) := by gcongr
      _ = (31622777 * (1849 / (8 * 3.14) + 215 / (2 * 3.14) + 129 / 4 + 5 / 2)) * u ^ 8 := by ring
      _ ≤ (1000000000000000 / (2 * 10 ^ 5)) * u ^ 8 :=
          mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hu0 8)
      _ = (m : ℝ) / (2 * 10 ^ 5) := by rw [hm_eq_u8]; ring
end

theorem Conjectures.Cuts.Task9e04cd08156dd8dd0d687232 : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → ∑ x7 ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ x8 ∈ Finset.range x7 with x8.Coprime x7, ∫ (x9 : ℝ) in -((105 : ℝ) / (↑x7 * ↑x3))..(105 : ℝ) / (↑x7 * ↑x3), ‖x2 x3 (↑x8 / ↑x7 + x9) - ↑(ArithmeticFunction.moebius x7) / ↑x7.totient * ∑ x10 ∈ Finset.Icc (1 : ℕ) x3, x1 (↑x10 * x9)‖ ^ (2 : ℕ) ≤ ↑x3 / (10 : ℝ)) := by
  dsimp only
  intro n hn _ hn'
  calc ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ a ∈ Finset.range q with a.Coprime q,
        (∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
          ‖(∑ k ∈ Finset.Icc (1 : ℕ) n, ↑(ArithmeticFunction.vonMangoldt k) *
              Complex.exp (↑((2 : ℝ) * Real.pi * (↑k * (↑a / ↑q + b))) * Complex.I)) -
            (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) *
              ∑ k ∈ Finset.Icc (1 : ℕ) n,
                Complex.exp (↑((2 : ℝ) * Real.pi * (↑k * b)) * Complex.I)‖ ^ (2 : ℕ))
      ≤ ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
          (n : ℝ) * (420 * (q.totient : ℝ) *
            ((1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5)) ^ 2 + 1 / (10 : ℝ) ^ 18)) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq' := Finset.mem_Icc.mp hq
        exact Conjectures.Goldbach.Fixed105ApproxEnergyFromLargePsi_aux.energy_q_le
          hq'.1 hq'.2 hn hn' rfl (fun r m hr hcop hm1 _ => hLargePsi_of_Main q r m hq'.1 hq'.2 hr hcop hm1)
    _ = (n : ℝ) * ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ),
          420 * (q.totient : ℝ) *
            ((1 / (2 * 10 ^ 5) + 350 / ((q : ℝ) * 10 ^ 5)) ^ 2 + 1 / (10 : ℝ) ^ 18) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (n : ℝ) * ((1 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_left Conjectures.Goldbach.Fixed105ApproxEnergyFromLargePsi_aux.sum_budget_le
          (Nat.cast_nonneg n)
    _ = (n : ℝ) / 10 := by ring
