import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.FiniteFixedNonunitMangoldt
import Conjectures.Goldbach.FiniteMajorPhaseReducedParseval
import Conjectures.Goldbach.FiniteFixedChiConstantMode
import Conjectures.Cuts.Cut58ca4ad8fdff53030ef36c23

section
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
end

section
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
end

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
    exact Conjectures.Goldbach.Fixed105ModelEnergy_aux.intervalIntegral_finset_sum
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

theorem Conjectures.Cuts.Taskecc49321b47da9fbbe2a2b95 : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) =>   ∑ x5 ∈ Finset.Icc (1 : ℕ) (105 : ℕ),     ∑ x6 ∈ Finset.range x5 with x6.Coprime x5,       have x7 : ℝ := (105 : ℝ) / (↑x5 * ↑x4);       (∫ (x8 : ℝ) in -x7..x7, (↑(ArithmeticFunction.moebius x5) / ↑x5.totient * ∑ x9 ∈ Finset.Icc (1 : ℕ) x4, x1 (↑x9 * x8)) ^ (2 : ℕ) * x1 (-↑x4 * (↑x6 / ↑x5 + x8))).re; ∀ (x5 : ℕ), (4000000000000000000 : ℕ) < x5 → (30 : ℕ) ∣ x5 → ↑x5 < Real.exp (Real.exp (19 / 5 : ℝ)) → (∫ (x9 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ x3 x5, x2 x5 x9 ^ (2 : ℕ) * x1 (-↑x5 * x9)).re ≤ x4 x5 + (33 / 20 : ℝ) * ↑x5) := by
  refine Conjectures.Cuts.Cut58ca4ad8fdff53030ef36c23
    Conjectures.Goldbach.Fixed105ArcGeometry
    ?_
    Conjectures.Goldbach.Fixed105ModelEnergy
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
