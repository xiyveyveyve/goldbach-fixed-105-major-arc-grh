import Mathlib

open scoped BigOperators
open MeasureTheory

namespace Conjectures.Goldbach.Fixed105ArcGeometry

noncomputable def E (x : ℝ) : ℂ :=
  Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I)

noncomputable def S (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (1 : ℕ) n, ↑(ArithmeticFunction.vonMangoldt k) * E (↑k * t)

noncomputable def F (n : ℕ) (t : ℝ) : ℂ :=
  S n t ^ (2 : ℕ) * E (-↑n * t)

noncomputable def hq (n q : ℕ) : ℝ :=
  (105 : ℝ) / ((q : ℝ) * (n : ℝ))

def arcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ (q : ℕ) (a : ℕ) (z : ℤ),
    (1 : ℕ) ≤ q ∧ q ≤ (105 : ℕ) ∧ a < q ∧ a.Coprime q ∧
      |t - ((a : ℝ) / (q : ℝ) + (z : ℝ))| ≤ hq n q}

theorem continuous_E : Continuous E := by
  unfold E
  fun_prop

theorem continuous_S (n : ℕ) : Continuous (S n) := by
  unfold S E
  fun_prop

theorem continuous_F (n : ℕ) : Continuous (F n) := by
  unfold F
  exact ((continuous_S n).pow 2).mul (continuous_E.comp (continuous_const.mul continuous_id))

theorem E_add_int (x : ℝ) (z : ℤ) : E (x + (z : ℝ)) = E x := by
  unfold E
  have h : (↑((2 : ℝ) * Real.pi * (x + (z : ℝ))) : ℂ) * Complex.I =
      (↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I +
        (z : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem S_add_one (n : ℕ) (t : ℝ) : S n (t + 1) = S n t := by
  unfold S
  apply Finset.sum_congr rfl
  intro k _
  have hk : (k : ℝ) * (t + 1) = (k : ℝ) * t + ((k : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hk, E_add_int]

theorem F_add_one (n : ℕ) (t : ℝ) : F n (t + 1) = F n t := by
  unfold F
  rw [S_add_one]
  have hn : -(n : ℝ) * (t + 1) = -(n : ℝ) * t + ((- (n : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hn, E_add_int]

theorem hq_pos {n q : ℕ} (hn : (4000000000000000000 : ℕ) < n) (hq1 : 1 ≤ q) :
    0 < hq n q := by
  unfold hq
  positivity

theorem hq_add_lt_inv_mul {n q s : ℕ} (hn : (4000000000000000000 : ℕ) < n)
    (hq1 : 1 ≤ q) (hq105 : q ≤ 105) (hs1 : 1 ≤ s) (hs105 : s ≤ 105) :
    hq n q + hq n s < 1 / ((q : ℝ) * (s : ℝ)) := by
  unfold hq
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hsR : (0 : ℝ) < (s : ℝ) := by positivity
  have hnR : (4000000000000000000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hqs : (q : ℝ) + (s : ℝ) ≤ 210 := by
    have hq' : (q : ℝ) ≤ 105 := by exact_mod_cast hq105
    have hs' : (s : ℝ) ≤ 105 := by exact_mod_cast hs105
    linarith
  have hnum : (105 : ℝ) * ((q : ℝ) + (s : ℝ)) < (n : ℝ) := by linarith
  have hden : (0 : ℝ) < (q : ℝ) * (s : ℝ) * (n : ℝ) := by positivity
  rw [div_add_div _ _ (by positivity) (by positivity)]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem hq_lt_inv {n q : ℕ} (hn : (4000000000000000000 : ℕ) < n)
    (hq1 : 1 ≤ q) (hq105 : q ≤ 105) :
    hq n q < 1 / (q : ℝ) := by
  have h := hq_add_lt_inv_mul hn hq1 hq105 (by omega : 1 ≤ 1) (by omega : 1 ≤ 105)
  have h1 : 0 < hq n 1 := hq_pos hn (by omega)
  simp only [Nat.cast_one, mul_one] at h
  linarith

theorem hq_one_lt_half {n : ℕ} (hn : (4000000000000000000 : ℕ) < n) :
    hq n 1 < 1 / 2 := by
  have h := hq_add_lt_inv_mul hn (by omega : 1 ≤ 1) (by omega : 1 ≤ 105)
    (by omega : 1 ≤ 1) (by omega : 1 ≤ 105)
  simp only [Nat.cast_one, mul_one, div_one] at h
  linarith

theorem reduced_frac_sep {q a s b : ℕ} (hq1 : 1 ≤ q) (hs1 : 1 ≤ s)
    (ha : a.Coprime q) (hb : b.Coprime s) (hne : (q, a) ≠ (s, b)) :
    1 / ((q : ℝ) * (s : ℝ)) ≤ |(a : ℝ) / (q : ℝ) - (b : ℝ) / (s : ℝ)| := by
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hsR : (0 : ℝ) < (s : ℝ) := by positivity
  have hne_mul : (a : ℤ) * (s : ℤ) ≠ (b : ℤ) * (q : ℤ) := by
    intro heq
    have hnat : a * s = b * q := by exact_mod_cast heq
    have hq_dvd_s : q ∣ s := by
      have h1 : q ∣ a * s := ⟨b, by linarith⟩
      exact (ha.symm).dvd_of_dvd_mul_left h1
    have hs_dvd_q : s ∣ q := by
      have h1 : s ∣ b * q := ⟨a, by linarith⟩
      exact (hb.symm).dvd_of_dvd_mul_left h1
    have hqs : q = s := Nat.dvd_antisymm hq_dvd_s hs_dvd_q
    subst hqs
    have hab : a = b := Nat.eq_of_mul_eq_mul_right (by omega) hnat
    exact hne (Prod.ext rfl hab)
  have hdiff : (a : ℝ) / (q : ℝ) - (b : ℝ) / (s : ℝ) =
      (((a : ℤ) * (s : ℤ) - (b : ℤ) * (q : ℤ) : ℤ) : ℝ) / ((q : ℝ) * (s : ℝ)) := by
    push_cast
    field_simp
  rw [hdiff, abs_div, abs_of_pos (mul_pos hqR hsR)]
  apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos hqR hsR))
  have hne0 : (a : ℤ) * (s : ℤ) - (b : ℤ) * (q : ℤ) ≠ 0 := sub_ne_zero.mpr hne_mul
  have habs1 : (1 : ℤ) ≤ |(a : ℤ) * (s : ℤ) - (b : ℤ) * (q : ℤ)| :=
    Int.one_le_abs hne0
  exact_mod_cast habs1

def arcPairsOf (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (2 : ℕ) Q).biUnion fun q =>
    ((Finset.range q).filter (fun a => a.Coprime q)).image (fun a => (q, a))

theorem mem_arcPairsOf {Q : ℕ} {p : ℕ × ℕ} :
    p ∈ arcPairsOf Q ↔ 2 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
  unfold arcPairsOf
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨q, ⟨hq2, hqQ⟩, a, ⟨ha, hcop⟩, rfl⟩
    exact ⟨hq2, hqQ, ha, hcop⟩
  · rintro ⟨hq2, hqQ, ha, hcop⟩
    exact ⟨p.1, ⟨hq2, hqQ⟩, p.2, ⟨ha, hcop⟩, Prod.ext rfl rfl⟩

theorem setIntegral_finset_biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (t : ι → Set ℝ) (f : ℝ → ℂ)
    (hmeas : ∀ i ∈ s, MeasurableSet (t i))
    (hdisj : (s : Set ι).PairwiseDisjoint t)
    (hint : ∀ i ∈ s, IntegrableOn f (t i) volume) :
    ∫ x in ⋃ i ∈ s, t i, f x = ∑ i ∈ s, ∫ x in t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hdisj_i : Disjoint (t i) (⋃ j ∈ s, t j) := by
      rw [Set.disjoint_iUnion_right]
      intro j
      rw [Set.disjoint_iUnion_right]
      intro hj
      exact hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    have hmeas_s : MeasurableSet (⋃ j ∈ s, t j) :=
      Finset.measurableSet_biUnion s (fun j hj => hmeas j (Finset.mem_insert_of_mem hj))
    have hint_i : IntegrableOn f (t i) volume := hint i (Finset.mem_insert_self i s)
    have hint_s : IntegrableOn f (⋃ j ∈ s, t j) volume :=
      integrableOn_finset_iUnion.mpr (fun j hj => hint j (Finset.mem_insert_of_mem hj))
    have hunion : (⋃ j ∈ insert i s, t j) = t i ∪ ⋃ j ∈ s, t j := by
      ext x
      simp
    rw [hunion, MeasureTheory.setIntegral_union hdisj_i hmeas_s hint_i hint_s,
      Finset.sum_insert hi, ih (fun j hj => hmeas j (Finset.mem_insert_of_mem hj))
        (hdisj.subset (Finset.subset_insert i s))
        (fun j hj => hint j (Finset.mem_insert_of_mem hj))]

noncomputable def I0 (n : ℕ) : Set ℝ := Set.Icc (0 : ℝ) (hq n 1)

noncomputable def I1 (n : ℕ) : Set ℝ := Set.Icc (1 - hq n 1) (1 : ℝ)

noncomputable def Iqa (n : ℕ) (p : ℕ × ℕ) : Set ℝ :=
  Set.Icc ((p.2 : ℝ) / (p.1 : ℝ) - hq n p.1) ((p.2 : ℝ) / (p.1 : ℝ) + hq n p.1)

theorem arc_a_ge_one {q a : ℕ} (hq2 : 2 ≤ q) (hcop : a.Coprime q) : 1 ≤ a := by
  by_contra h
  push_neg at h
  have ha0 : a = 0 := by omega
  subst ha0
  simp only [Nat.coprime_zero_left] at hcop
  omega

theorem Icc_inter_arcs_eq {n : ℕ} (hn : (4000000000000000000 : ℕ) < n)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ p, p ∈ P ↔ 2 ≤ p.1 ∧ p.1 ≤ 105 ∧ p.2 < p.1 ∧ p.2.Coprime p.1) :
    Set.Icc (0 : ℝ) (1 : ℝ) ∩ arcs n =
      I0 n ∪ I1 n ∪ ⋃ p ∈ P, Iqa n p := by
  ext t
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_union, Set.mem_iUnion, I0, I1, Iqa, arcs,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨ht0, ht1⟩, q, a, z, hq1, hq105, ha, hcop, hdist⟩
    rw [abs_le] at hdist
    by_cases hq_eq : q = 1
    · subst hq_eq
      have ha0 : a = 0 := by omega
      subst ha0
      simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add] at hdist
      have hh : hq n 1 < 1 / 2 := hq_one_lt_half hn
      have hz_ge : (-1 : ℝ) < (z : ℝ) := by linarith
      have hz_le : (z : ℝ) < 2 := by linarith
      have hz01 : z = 0 ∨ z = 1 := by
        have h1 : (-1 : ℤ) < z := by exact_mod_cast hz_ge
        have h2 : z < 2 := by exact_mod_cast hz_le
        omega
      rcases hz01 with rfl | rfl
      · left; left
        simp only [Int.cast_zero, sub_zero] at hdist
        exact ⟨ht0, hdist.2⟩
      · left; right
        simp only [Int.cast_one] at hdist
        exact ⟨by linarith, ht1⟩
    · have hq2 : 2 ≤ q := by omega
      have ha1 : 1 ≤ a := arc_a_ge_one hq2 hcop
      have hqR : (0 : ℝ) < (q : ℝ) := by positivity
      have ha_lo : 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hqR)
        exact_mod_cast ha1
      have ha_hi : (a : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
        have h1 : (a : ℝ) ≤ (q : ℝ) - 1 := by
          have : a + 1 ≤ q := by omega
          have : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
          linarith
        rw [div_le_iff₀ hqR]
        have h2 : (1 - 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) - 1 := by field_simp
        linarith
      have hh : hq n q < 1 / (q : ℝ) := hq_lt_inv hn hq1 hq105
      have hz0 : z = 0 := by
        have h1 : (-1 : ℝ) < (z : ℝ) := by linarith
        have h2 : (z : ℝ) < 1 := by linarith
        have h1' : (-1 : ℤ) < z := by exact_mod_cast h1
        have h2' : z < 1 := by exact_mod_cast h2
        omega
      subst hz0
      simp only [Int.cast_zero, add_zero] at hdist
      right
      refine ⟨(q, a), (hP (q, a)).mpr ⟨hq2, hq105, ha, hcop⟩, ?_, ?_⟩
      · linarith
      · linarith
  · rintro ((⟨ht0, hth⟩ | ⟨hth, ht1⟩) | ⟨p, hp, hlo, hhi⟩)
    · have hh : hq n 1 < 1 / 2 := hq_one_lt_half hn
      refine ⟨⟨ht0, by linarith⟩, 1, 0, 0, le_rfl, by omega, by omega, by simp, ?_⟩
      simp only [Nat.cast_zero, Nat.cast_one, zero_div, Int.cast_zero, add_zero, sub_zero]
      rw [abs_le]
      exact ⟨by linarith, hth⟩
    · have hh : hq n 1 < 1 / 2 := hq_one_lt_half hn
      refine ⟨⟨by linarith, ht1⟩, 1, 0, 1, le_rfl, by omega, by omega, by simp, ?_⟩
      simp only [Nat.cast_zero, Nat.cast_one, zero_div, Int.cast_one, zero_add]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · rcases (hP p).mp hp with ⟨hq2, hq105, ha, hcop⟩
      have ha1 : 1 ≤ p.2 := arc_a_ge_one hq2 hcop
      have hqR : (0 : ℝ) < (p.1 : ℝ) := by positivity
      have hh : hq n p.1 < 1 / (p.1 : ℝ) := hq_lt_inv hn (by omega) hq105
      have ha_lo : 1 / (p.1 : ℝ) ≤ (p.2 : ℝ) / (p.1 : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hqR)
        exact_mod_cast ha1
      have ha_hi : (p.2 : ℝ) / (p.1 : ℝ) ≤ 1 - 1 / (p.1 : ℝ) := by
        have h1 : (p.2 : ℝ) ≤ (p.1 : ℝ) - 1 := by
          have : p.2 + 1 ≤ p.1 := by omega
          have : (p.2 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast this
          linarith
        rw [div_le_iff₀ hqR]
        have h2 : (1 - 1 / (p.1 : ℝ)) * (p.1 : ℝ) = (p.1 : ℝ) - 1 := by field_simp
        linarith
      refine ⟨⟨by linarith, by linarith⟩, p.1, p.2, 0, by omega, hq105, ha, hcop, ?_⟩
      simp only [Int.cast_zero, add_zero]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩

theorem disjoint_I0_I1 {n : ℕ} (hn : (4000000000000000000 : ℕ) < n) :
    Disjoint (I0 n) (I1 n) := by
  rw [Set.disjoint_left]
  intro t ht0 ht1
  have hh : hq n 1 < 1 / 2 := hq_one_lt_half hn
  linarith [ht0.2, ht1.1]

theorem disjoint_I0_Iqa {n : ℕ} (hn : (4000000000000000000 : ℕ) < n)
    {p : ℕ × ℕ} (hq2 : 2 ≤ p.1) (hq105 : p.1 ≤ 105) (hcop : p.2.Coprime p.1) :
    Disjoint (I0 n) (Iqa n p) := by
  have ha1 : 1 ≤ p.2 := arc_a_ge_one hq2 hcop
  have hqR : (0 : ℝ) < (p.1 : ℝ) := by positivity
  have ha_lo : 1 / (p.1 : ℝ) ≤ (p.2 : ℝ) / (p.1 : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hqR)
    exact_mod_cast ha1
  have hsum : hq n 1 + hq n p.1 < 1 / (p.1 : ℝ) := by
    have h := hq_add_lt_inv_mul hn (by omega : 1 ≤ 1) (by omega : 1 ≤ 105) (by omega) hq105
    simpa using h
  rw [Set.disjoint_left]
  intro t ht0 htp
  linarith [ht0.2, htp.1]

theorem disjoint_I1_Iqa {n : ℕ} (hn : (4000000000000000000 : ℕ) < n)
    {p : ℕ × ℕ} (hq2 : 2 ≤ p.1) (hq105 : p.1 ≤ 105) (ha : p.2 < p.1) :
    Disjoint (I1 n) (Iqa n p) := by
  have hqR : (0 : ℝ) < (p.1 : ℝ) := by positivity
  have ha_hi : (p.2 : ℝ) / (p.1 : ℝ) ≤ 1 - 1 / (p.1 : ℝ) := by
    have h1 : (p.2 : ℝ) ≤ (p.1 : ℝ) - 1 := by
      have : p.2 + 1 ≤ p.1 := by omega
      have : (p.2 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast this
      linarith
    rw [div_le_iff₀ hqR]
    have h2 : (1 - 1 / (p.1 : ℝ)) * (p.1 : ℝ) = (p.1 : ℝ) - 1 := by field_simp
    linarith
  have hsum : hq n 1 + hq n p.1 < 1 / (p.1 : ℝ) := by
    have h := hq_add_lt_inv_mul hn (by omega : 1 ≤ 1) (by omega : 1 ≤ 105) (by omega) hq105
    simpa using h
  rw [Set.disjoint_left]
  intro t ht1 htp
  linarith [ht1.1, htp.2]

theorem pairwiseDisjoint_Iqa {n : ℕ} (hn : (4000000000000000000 : ℕ) < n)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ p, p ∈ P ↔ 2 ≤ p.1 ∧ p.1 ≤ 105 ∧ p.2 < p.1 ∧ p.2.Coprime p.1) :
    (P : Set (ℕ × ℕ)).PairwiseDisjoint (Iqa n) := by
  intro p hp r hr hne
  rcases (hP p).mp hp with ⟨hp2, hp105, _, hpcop⟩
  rcases (hP r).mp hr with ⟨hr2, hr105, _, hrcop⟩
  have hsep : 1 / ((p.1 : ℝ) * (r.1 : ℝ)) ≤ |(p.2 : ℝ) / (p.1 : ℝ) - (r.2 : ℝ) / (r.1 : ℝ)| :=
    reduced_frac_sep (by omega) (by omega) hpcop hrcop hne
  have hsum : hq n p.1 + hq n r.1 < 1 / ((p.1 : ℝ) * (r.1 : ℝ)) :=
    hq_add_lt_inv_mul hn (by omega) hp105 (by omega) hr105
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro t htp htr
  have h1 : |(p.2 : ℝ) / (p.1 : ℝ) - (r.2 : ℝ) / (r.1 : ℝ)| ≤ hq n p.1 + hq n r.1 := by
    rw [abs_le]
    exact ⟨by linarith [htp.2, htr.1], by linarith [htp.1, htr.2]⟩
  linarith

theorem setIntegral_Icc_eq_interval {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Set.Icc a b, f t = ∫ t in a..b, f t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

theorem integral_I0_add_I1 {n : ℕ} (hn : (4000000000000000000 : ℕ) < n) :
    (∫ t in I0 n, F n t) + (∫ t in I1 n, F n t) =
      ∫ b in (-hq n 1)..(hq n 1), F n ((0 : ℝ) / (1 : ℝ) + b) := by
  have hh0 : 0 ≤ hq n 1 := le_of_lt (hq_pos hn (by omega))
  have h0 : ∫ t in I0 n, F n t = ∫ b in (0 : ℝ)..(hq n 1), F n b :=
    setIntegral_Icc_eq_interval hh0
  have h1 : ∫ t in I1 n, F n t = ∫ b in (-hq n 1)..(0 : ℝ), F n b := by
    rw [I1, setIntegral_Icc_eq_interval (by linarith)]
    have hshift : ∫ t in (1 - hq n 1)..(1 : ℝ), F n t =
        ∫ b in (-hq n 1)..(0 : ℝ), F n (b + 1) := by
      have := intervalIntegral.integral_comp_add_right (f := F n) (a := -hq n 1) (b := 0) (d := (1 : ℝ))
      simp [sub_eq_add_neg, add_comm]
    rw [hshift]
    apply intervalIntegral.integral_congr
    intro b _
    exact F_add_one n b
  rw [h0, h1, add_comm]
  have hint1 : IntervalIntegrable (F n) volume (-hq n 1) 0 :=
    (continuous_F n).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (F n) volume 0 (hq n 1) :=
    (continuous_F n).intervalIntegrable _ _
  rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  simp

theorem integral_Iqa_eq {n : ℕ} (hn : (4000000000000000000 : ℕ) < n)
    {p : ℕ × ℕ} (hq2 : 2 ≤ p.1) :
    ∫ t in Iqa n p, F n t =
      ∫ b in (-hq n p.1)..(hq n p.1), F n ((p.2 : ℝ) / (p.1 : ℝ) + b) := by
  have hh0 : 0 ≤ hq n p.1 := le_of_lt (hq_pos hn (by omega))
  rw [Iqa, setIntegral_Icc_eq_interval (by linarith)]
  have := intervalIntegral.integral_comp_add_left (f := F n)
    (a := -hq n p.1) (b := hq n p.1) (d := (p.2 : ℝ) / (p.1 : ℝ))
  simp [sub_eq_add_neg]

theorem fixed105_arc_geometry_eq {n : ℕ} (hn : (4000000000000000000 : ℕ) < n) :
    ∫ t in Set.Icc (0 : ℝ) (1 : ℝ) ∩ arcs n, F n t =
      ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ a ∈ Finset.range q with a.Coprime q,
        ∫ b in (-hq n q)..(hq n q), F n ((a : ℝ) / (q : ℝ) + b) := by
  have hmain : ∀ (P : Finset (ℕ × ℕ)),
      (∀ p, p ∈ P ↔ 2 ≤ p.1 ∧ p.1 ≤ 105 ∧ p.2 < p.1 ∧ p.2.Coprime p.1) →
      ∫ t in Set.Icc (0 : ℝ) (1 : ℝ) ∩ arcs n, F n t =
        (∫ b in (-hq n 1)..(hq n 1), F n ((0 : ℝ) / (1 : ℝ) + b)) +
          ∑ p ∈ P, ∫ b in (-hq n p.1)..(hq n p.1), F n ((p.2 : ℝ) / (p.1 : ℝ) + b) := by
    intro P hP
    rw [Icc_inter_arcs_eq hn P hP]
    have hF : Continuous (F n) := continuous_F n
    have hInt0 : IntegrableOn (F n) (I0 n) volume := hF.integrableOn_Icc
    have hInt1 : IntegrableOn (F n) (I1 n) volume := hF.integrableOn_Icc
    have hIntP : ∀ p ∈ P, IntegrableOn (F n) (Iqa n p) volume :=
      fun p _ => hF.integrableOn_Icc
    have hIntUnionP : IntegrableOn (F n) (⋃ p ∈ P, Iqa n p) volume :=
      integrableOn_finset_iUnion.mpr hIntP
    have hDisj01 : Disjoint (I0 n) (I1 n) := disjoint_I0_I1 hn
    have hDisj01P : Disjoint (I0 n ∪ I1 n) (⋃ p ∈ P, Iqa n p) := by
      rw [Set.disjoint_iUnion_right]
      intro p
      rw [Set.disjoint_iUnion_right]
      intro hp
      rcases (hP p).mp hp with ⟨hq2, hq105, ha, hcop⟩
      exact Disjoint.union_left (disjoint_I0_Iqa hn hq2 hq105 hcop)
        (disjoint_I1_Iqa hn hq2 hq105 ha)
    have hMeasP : MeasurableSet (⋃ p ∈ P, Iqa n p) :=
      Finset.measurableSet_biUnion P (fun _ _ => measurableSet_Icc)
    rw [MeasureTheory.setIntegral_union hDisj01P hMeasP (hInt0.union hInt1) hIntUnionP]
    rw [MeasureTheory.setIntegral_union hDisj01 measurableSet_Icc hInt0 hInt1]
    rw [setIntegral_finset_biUnion P (Iqa n) (F n)
      (fun _ _ => measurableSet_Icc) (pairwiseDisjoint_Iqa hn P hP) hIntP]
    rw [integral_I0_add_I1 hn]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    exact integral_Iqa_eq hn ((hP p).mp hp).1
  rw [hmain (arcPairsOf 105) (fun p => mem_arcPairsOf)]
  have hsumP : ∀ Q : ℕ,
      ∑ p ∈ arcPairsOf Q, ∫ b in (-hq n p.1)..(hq n p.1), F n ((p.2 : ℝ) / (p.1 : ℝ) + b) =
        ∑ q ∈ Finset.Icc (2 : ℕ) Q, ∑ a ∈ Finset.range q with a.Coprime q,
          ∫ b in (-hq n q)..(hq n q), F n ((a : ℝ) / (q : ℝ) + b) := by
    intro Q
    unfold arcPairsOf
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_image]
      intro a1 _ a2 _ h
      exact (Prod.mk.inj h).2
    · intro q1 _ q2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨a1, _, rfl⟩
      rcases hp2 with ⟨a2, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  rw [hsumP 105]
  have hsplit : Finset.Icc (1 : ℕ) (105 : ℕ) = insert 1 (Finset.Icc (2 : ℕ) (105 : ℕ)) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hq1_sum : (∑ a ∈ Finset.range 1 with a.Coprime 1,
      ∫ b in (-hq n 1)..(hq n 1), F n ((a : ℝ) / ((1 : ℕ) : ℝ) + b)) =
      ∫ b in (-hq n 1)..(hq n 1), F n ((0 : ℝ) / (1 : ℝ) + b) := by
    simp
  rw [hq1_sum]

theorem fixed105_arc_geometry :
    (have E' : ℝ → ℂ := fun (x : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I);
      have S' : ℕ → ℝ → ℂ := fun (n : ℕ) (t : ℝ) =>
        ∑ k ∈ Finset.Icc (1 : ℕ) n, ↑(ArithmeticFunction.vonMangoldt k) * E' (↑k * t);
      have arcs' : ℕ → Set ℝ := fun (n : ℕ) =>
        {t : ℝ | ∃ (q : ℕ) (a : ℕ) (z : ℤ),
          (1 : ℕ) ≤ q ∧ q ≤ (105 : ℕ) ∧ a < q ∧ a.Coprime q ∧
            |t - (↑a / ↑q + ↑z)| ≤ (105 : ℝ) / (↑q * ↑n)};
      ∀ (n : ℕ), (4000000000000000000 : ℕ) < n → (30 : ℕ) ∣ n →
        (↑n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)) →
        (∫ (t : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ arcs' n,
          S' n t ^ (2 : ℕ) * E' (-↑n * t)).re ≤
          ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ a ∈ Finset.range q with a.Coprime q,
            (∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
              S' n (↑a / ↑q + b) ^ (2 : ℕ) * E' (-↑n * (↑a / ↑q + b))).re) := by
  dsimp only
  intro n hn _ _
  have heq := fixed105_arc_geometry_eq hn
  change (∫ t in Set.Icc (0 : ℝ) (1 : ℝ) ∩ arcs n, F n t).re ≤ _
  rw [heq, Complex.re_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro q _
  rw [Complex.re_sum]
  rfl

end Conjectures.Goldbach.Fixed105ArcGeometry

theorem Conjectures.Goldbach.Fixed105ArcGeometry :
    (have E' : ℝ → ℂ := fun (x : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I);
      have S' : ℕ → ℝ → ℂ := fun (n : ℕ) (t : ℝ) =>
        ∑ k ∈ Finset.Icc (1 : ℕ) n, ↑(ArithmeticFunction.vonMangoldt k) * E' (↑k * t);
      have arcs' : ℕ → Set ℝ := fun (n : ℕ) =>
        {t : ℝ | ∃ (q : ℕ) (a : ℕ) (z : ℤ),
          (1 : ℕ) ≤ q ∧ q ≤ (105 : ℕ) ∧ a < q ∧ a.Coprime q ∧
            |t - (↑a / ↑q + ↑z)| ≤ (105 : ℝ) / (↑q * ↑n)};
      ∀ (n : ℕ), (4000000000000000000 : ℕ) < n → (30 : ℕ) ∣ n →
        (↑n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)) →
        (∫ (t : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ arcs' n,
          S' n t ^ (2 : ℕ) * E' (-↑n * t)).re ≤
          ∑ q ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ a ∈ Finset.range q with a.Coprime q,
            (∫ (b : ℝ) in (-((105 : ℝ) / (↑q * ↑n)))..((105 : ℝ) / (↑q * ↑n)),
              S' n (↑a / ↑q + b) ^ (2 : ℕ) * E' (-↑n * (↑a / ↑q + b))).re) :=
  Conjectures.Goldbach.Fixed105ArcGeometry.fixed105_arc_geometry
