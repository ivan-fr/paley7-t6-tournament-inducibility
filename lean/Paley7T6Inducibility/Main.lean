import Paley7T6Inducibility.Defs
import Paley7T6Inducibility.SimplexIneq
import Paley7T6Inducibility.LowerBound
import Paley7T6Inducibility.Cleaning
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# Exact Inducibility of the Unique 6-Vertex Paley Subtournament `T₆(P₇)`

Proves unconditionally (pure kernel, strictly `[propext, Classical.choice, Quot.sound]`):

1. `finite_upper_bound`: For EVERY `n : ℕ` and EVERY tournament `T : Tournament n`:
     `16806 * countT6 T ≤ n ^ 6 + 24 * N0_flag * n ^ 5`
   where `N0_flag = 10^15`.
2. `maxCountT6_upper_bound`: For EVERY `n : ℕ`:
     `16806 * maxCountT6 n ≤ n ^ 6 + 24 * N0_flag * n ^ 5`.
3. `paley7_t6_inducibility_exact`:
     `Tendsto (fun n => (maxCountT6 n : ℝ) / (Nat.choose n 6 : ℝ)) atTop (nhds (120 / 2801))`,
   establishing `I(T₆(P₇)) = 120 / 2801`.
-/

namespace Paley7T6Inducibility

open FlagCert Bernstein Filter Topology

private lemma countT6_le_choose6 {n : ℕ} (T : Tournament n) :
    countT6 T ≤ Nat.choose n 6 := by
  unfold countT6 Tournament.countCopy
  calc (((Finset.univ : Finset (Fin n)).powersetCard 6).filter (fun S => T.Induces T6P7 S)).card
      ≤ ((Finset.univ : Finset (Fin n)).powersetCard 6).card := Finset.card_filter_le _ _
    _ = Nat.choose n 6 := by rw [Finset.card_powersetCard, Finset.card_fin]

private lemma exists_extremal_tournament (n : ℕ) :
    ∃ T : Tournament n, countT6 T = maxCountT6 n ∧ ∀ T' : Tournament n, countT6 T' ≤ countT6 T := by
  let S : Set ℕ := { c | ∃ T : Tournament n, countT6 T = c }
  have hne : S.Nonempty := ⟨countT6 (P7Balanced n), P7Balanced n, rfl⟩
  have hbdd : BddAbove S := ⟨Nat.choose n 6, fun c ⟨T, hT⟩ => hT ▸ countT6_le_choose6 T⟩
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  rcases hmem with ⟨T, hT⟩
  refine ⟨T, hT, fun T' => ?_⟩
  rw [hT]
  exact le_csSup hbdd ⟨T', rfl⟩

private lemma sum_pow5_le_pow5_sum (a : Fin 7 → ℕ) :
    ∑ i : Fin 7, a i ^ 5 ≤ (∑ i : Fin 7, a i) ^ 5 := by
  have h1 : ∀ i : Fin 7, a i ^ 5 ≤ a i * (∑ j : Fin 7, a j) ^ 4 := fun i => by
    have hle : a i ≤ ∑ j : Fin 7, a j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hpow : a i ^ 4 ≤ (∑ j : Fin 7, a j) ^ 4 := Nat.pow_le_pow_left hle 4
    calc a i ^ 5 = a i * a i ^ 4 := by ring
      _ ≤ a i * (∑ j : Fin 7, a j) ^ 4 := Nat.mul_le_mul_left _ hpow
  calc ∑ i : Fin 7, a i ^ 5
      ≤ ∑ i : Fin 7, a i * (∑ j : Fin 7, a j) ^ 4 := Finset.sum_le_sum fun i _ => h1 i
    _ = (∑ i : Fin 7, a i) * (∑ j : Fin 7, a j) ^ 4 := by rw [← Finset.sum_mul]
    _ = (∑ i : Fin 7, a i) ^ 5 := by ring

/-- **Main Quantitative Finite-Order Upper Bound**:
For EVERY `n : ℕ` and EVERY tournament `T : Tournament n`:
  `16806 * countT6 T ≤ n ^ 6 + 24 * N0_flag * n ^ 5`. -/
theorem finite_upper_bound : ∀ (n : ℕ) (T : Tournament n),
    16806 * countT6 T ≤ n ^ 6 + 24 * FlagCert.N0_flag * n ^ 5 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < FlagCert.N0_flag
    · intro T
      have h1 : 720 * countT6 T ≤ n ^ 6 := by
        have hch := countT6_le_choose6 T
        have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 6
        have hle := Nat.descFactorial_le_pow n 6
        have hfac : Nat.factorial 6 = 720 := by decide
        rw [hfac] at hdesc
        nlinarith
      have h2 : 16806 * countT6 T ≤ 24 * n ^ 6 := by omega
      have h3 : n ^ 6 ≤ FlagCert.N0_flag * n ^ 5 := by
        calc n ^ 6 = n * n ^ 5 := by ring
          _ ≤ FlagCert.N0_flag * n ^ 5 := Nat.mul_le_mul_right _ (le_of_lt hn)
      nlinarith
    · have hn_ge : FlagCert.N0_flag ≤ n := le_of_not_gt hn
      cases n with
      | zero => unfold N0_flag at hn_ge; omega
      | succ m =>
      intro T
      by_contra hbad
      push_neg at hbad
      -- Pick a global maximizer `Tmax` on `Fin (m + 1)`
      rcases exists_extremal_tournament (m + 1) with ⟨Tmax, _, hmax⟩
      have hgt : (m + 1) ^ 6 + 24 * FlagCert.N0_flag * (m + 1) ^ 5 < 16806 * countT6 Tmax := by
        have := hmax T; omega
      -- Every vertex of `Tmax` satisfies `6 * (m+1)^5 < 16806 * degT6 Tmax v` via `ih m`!
      have hdeg : ∀ v : Fin (m + 1), 6 * (m + 1) ^ 5 < 16806 * Bernstein.degT6 Tmax v := by
        intro v
        have hdel := countT6_eq_delete_add_deg Tmax v
        have hih := ih m (Nat.lt_succ_self m) (deleteVert Tmax v)
        have hm_ge : 10 ≤ m := by unfold N0_flag at hn_ge; omega
        have hC_ge : 100 ≤ 24 * FlagCert.N0_flag := by unfold N0_flag; norm_num
        have hstep : m ^ 6 + 24 * FlagCert.N0_flag * m ^ 5 + 6 * (m + 1) ^ 5 ≤
            (m + 1) ^ 6 + 24 * FlagCert.N0_flag * (m + 1) ^ 5 := by
          have hZ : ((m : ℤ) ^ 6 + (24 * (FlagCert.N0_flag : ℤ)) * (m : ℤ) ^ 5 + 6 * ((m : ℤ) + 1) ^ 5) ≤
              ((m : ℤ) + 1) ^ 6 + (24 * (FlagCert.N0_flag : ℤ)) * ((m : ℤ) + 1) ^ 5 := by
            have hmZ : (10 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge
            have hCZ : (100 : ℤ) ≤ 24 * (FlagCert.N0_flag : ℤ) := by exact_mod_cast hC_ge
            have hdiff : ((m : ℤ) + 1) ^ 6 + (24 * (FlagCert.N0_flag : ℤ)) * ((m : ℤ) + 1) ^ 5 -
                ((m : ℤ) ^ 6 + (24 * (FlagCert.N0_flag : ℤ)) * (m : ℤ) ^ 5 + 6 * ((m : ℤ) + 1) ^ 5) =
                (5 * (24 * (FlagCert.N0_flag : ℤ)) - 15) * (m : ℤ) ^ 4 +
                (10 * (24 * (FlagCert.N0_flag : ℤ)) - 40) * (m : ℤ) ^ 3 +
                (10 * (24 * (FlagCert.N0_flag : ℤ)) - 45) * (m : ℤ) ^ 2 +
                (5 * (24 * (FlagCert.N0_flag : ℤ)) - 24) * (m : ℤ) +
                ((24 * (FlagCert.N0_flag : ℤ)) - 5) := by ring
            nlinarith [pow_nonneg (by linarith : (0 : ℤ) ≤ (m : ℤ)) 2,
                       pow_nonneg (by linarith : (0 : ℤ) ≤ (m : ℤ)) 3,
                       pow_nonneg (by linarith : (0 : ℤ) ≤ (m : ℤ)) 4]
          exact_mod_cast hZ
        omega
      -- By `extremal_is_clean_P7_blowup`, `Tmax` is a clean `P₇` blow-up with all 7 parts `< m + 1`!
      rcases extremal_is_clean_P7_blowup hn_ge Tmax hmax hgt hdeg with ⟨part, hclean, hlt_n⟩
      have hblow := countT6_clean_blowup Tmax part hclean
      let a : Fin 7 → ℕ := fun i => (partFiber part i).card
      have hsum_a : ∑ i : Fin 7, a i = m + 1 := by
        dsimp [a, partFiber]
        rw [← Finset.card_biUnion]
        · have huniv : Finset.univ.biUnion (fun i : Fin 7 => Finset.univ.filter (fun v : Fin (m + 1) => part v = i)) =
              Finset.univ := by ext v; simp
          rw [huniv, Finset.card_univ, Fintype.card_fin]
        · intro i _ j _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      -- Apply strong induction hypothesis to each of the 7 part fibers!
      have hfib_ub : ∀ i : Fin 7, 16806 * countT6In Tmax (partFiber part i) ≤
          a i ^ 6 + 24 * FlagCert.N0_flag * a i ^ 5 := by
        intro i
        rcases countT6In_eq_induced Tmax (partFiber part i) with ⟨Ti, hTi⟩
        rw [hTi]
        exact ih (a i) (hlt_n i) Ti
      have hsum_fib : 16806 * (∑ i : Fin 7, countT6In Tmax (partFiber part i)) ≤
          (∑ i : Fin 7, a i ^ 6) + 24 * FlagCert.N0_flag * (∑ i : Fin 7, a i ^ 5) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => hfib_ub i
      have hsimp := simplex_ineq_nat a
      have hpow5 := sum_pow5_le_pow5_sum a
      rw [hsum_a] at hsimp hpow5
      have hblow' : countT6 Tmax = e6Fun a + ∑ i : Fin 7, countT6In Tmax (partFiber part i) := hblow
      have htot : 16806 * countT6 Tmax ≤ (m + 1) ^ 6 + 24 * FlagCert.N0_flag * (m + 1) ^ 5 := by
        rw [hblow', mul_add]
        have h1 : 24 * FlagCert.N0_flag * (∑ i : Fin 7, a i ^ 5) ≤ 24 * FlagCert.N0_flag * (m + 1) ^ 5 :=
          Nat.mul_le_mul_left _ hpow5
        omega
      omega

/-- Universal upper bound for `maxCountT6 n` for EVERY `n : ℕ`. -/
theorem maxCountT6_upper_bound (n : ℕ) :
    16806 * maxCountT6 n ≤ n ^ 6 + 24 * FlagCert.N0_flag * n ^ 5 := by
  rcases exists_extremal_tournament n with ⟨T, hT, _⟩
  rw [← hT]
  exact finite_upper_bound n T

private lemma tendsto_choose6_div_pow6 :
    Tendsto (fun n : ℕ => (Nat.choose n 6 : ℝ) / ((n : ℝ) ^ 6)) atTop (nhds (1 / 720 : ℝ)) := by
  have h_eq : ∀ᶠ n : ℕ in atTop,
      (Nat.choose n 6 : ℝ) / ((n : ℝ) ^ 6) =
        (1 / 720 : ℝ) * (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * (1 - 3 / (n : ℝ)) *
        (1 - 4 / (n : ℝ)) * (1 - 5 / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 6] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdesc : n.descFactorial 6 = 720 * Nat.choose n 6 := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 6
      have hf : Nat.factorial 6 = 720 := by decide
      rw [hf] at h; exact h
    have hsub : ∀ k : ℕ, k ≤ n → ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := fun k hk => by
      have : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
      exact_mod_cast this
    have hdescR : 720 * (Nat.choose n 6 : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5) := by
      have h1 : (n.descFactorial 6 : ℝ) = 720 * (Nat.choose n 6 : ℝ) := by exact_mod_cast hdesc
      rw [← h1]
      simp only [Nat.descFactorial, Nat.sub_zero]; push_cast
      rw [hsub 1 (by omega), hsub 2 (by omega), hsub 3 (by omega), hsub 4 (by omega), hsub 5 (by omega)]; ring
    field_simp [hn0]
    linarith
  have hlim : Tendsto (fun n : ℕ =>
      (1 / 720 : ℝ) * (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * (1 - 3 / (n : ℝ)) *
      (1 - 4 / (n : ℝ)) * (1 - 5 / (n : ℝ)))
      atTop (nhds ((1 / 720 : ℝ) * (1 - 0) * (1 - 0) * (1 - 0) * (1 - 0) * (1 - 0))) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hmul : ∀ c : ℝ, Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (nhds 0) := fun c => by
      simpa [div_eq_mul_inv] using hinv.const_mul c
    exact (((((tendsto_const_nhds.mul (tendsto_const_nhds.sub (hmul 1))).mul
      (tendsto_const_nhds.sub (hmul 2))).mul
      (tendsto_const_nhds.sub (hmul 3))).mul
      (tendsto_const_nhds.sub (hmul 4))).mul
      (tendsto_const_nhds.sub (hmul 5)))
  simpa using hlim.congr' (h_eq.mono fun _ h => h.symm)

/-- **Exact Inducibility of the Unique 6-Vertex Paley Subtournament `T₆(P₇)`**:
  `I(T₆(P₇)) = lim_{n → ∞} maxCountT6(n) / C(n, 6) = 120 / 2801`. -/
theorem paley7_t6_inducibility_exact :
    Tendsto (fun n : ℕ => (maxCountT6 n : ℝ) / (Nat.choose n 6 : ℝ)) atTop (nhds (120 / 2801 : ℝ)) := by
  have hpow6 : Tendsto (fun n : ℕ => (maxCountT6 n : ℝ) / ((n : ℝ) ^ 6)) atTop (nhds (1 / 16806 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => (1 / 16806 : ℝ) - (500 / 16806 : ℝ) / (n : ℝ))
      (h := fun n : ℕ => (1 / 16806 : ℝ) + ((24 * FlagCert.N0_flag : ℝ) / 16806) / (n : ℝ))
      ?_ ?_ ?_ ?_
    · have h0 : Tendsto (fun n : ℕ => (500 / 16806 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (500 / 16806 : ℝ)
      simpa using tendsto_const_nhds.sub h0
    · have h0 : Tendsto (fun n : ℕ => ((24 * FlagCert.N0_flag : ℝ) / 16806) / (n : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using tendsto_one_div_atTop_nhds_zero_nat.const_mul ((24 * FlagCert.N0_flag : ℝ) / 16806)
      simpa using tendsto_const_nhds.add h0
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlb : (n : ℝ) ^ 6 ≤ 16806 * (maxCountT6 n : ℝ) + 500 * (n : ℝ) ^ 5 := by
        exact_mod_cast maxCountT6_lower_bound n
      have hmul : ((1 / 16806 : ℝ) - (500 / 16806 : ℝ) / (n : ℝ)) * (n : ℝ) ^ 6 =
          ((n : ℝ) ^ 6 - 500 * (n : ℝ) ^ 5) / 16806 := by field_simp [ne_of_gt hn_pos]
      rw [le_div_iff₀ (pow_pos hn_pos 6), hmul]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hub : 16806 * (maxCountT6 n : ℝ) ≤ (n : ℝ) ^ 6 + (24 * FlagCert.N0_flag : ℝ) * (n : ℝ) ^ 5 := by
        exact_mod_cast maxCountT6_upper_bound n
      have hmul : ((1 / 16806 : ℝ) + ((24 * FlagCert.N0_flag : ℝ) / 16806) / (n : ℝ)) * (n : ℝ) ^ 6 =
          ((n : ℝ) ^ 6 + (24 * FlagCert.N0_flag : ℝ) * (n : ℝ) ^ 5) / 16806 := by
        field_simp [ne_of_gt hn_pos]
      rw [div_le_iff₀ (pow_pos hn_pos 6), hmul]
      linarith
  have hdiv := hpow6.div tendsto_choose6_div_pow6 (by norm_num : (1 / 720 : ℝ) ≠ 0)
  have heq : ∀ᶠ n : ℕ in atTop,
      ((maxCountT6 n : ℝ) / ((n : ℝ) ^ 6)) / ((Nat.choose n 6 : ℝ) / ((n : ℝ) ^ 6)) =
      (maxCountT6 n : ℝ) / (Nat.choose n 6 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn6 : (n : ℝ) ^ 6 ≠ 0 := pow_ne_zero 6 (Nat.cast_ne_zero.mpr (by omega))
    field_simp [hn6]
  have hlim : (1 / 16806 : ℝ) / (1 / 720 : ℝ) = 120 / 2801 := by norm_num
  rw [hlim] at hdiv
  exact hdiv.congr' heq

end Paley7T6Inducibility
