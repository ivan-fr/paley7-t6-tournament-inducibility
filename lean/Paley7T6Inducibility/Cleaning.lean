import Paley7T6Inducibility.Defs
import Paley7T6Inducibility.LowerBound
import Paley7T6Inducibility.FlagCert.FiniteAvg
import Paley7T6Inducibility.Bernstein.Engine
import Paley7T6Inducibility.Bernstein.Boxes
import Paley7T6Inducibility.Bernstein.VertexDeg
import Paley7T6Inducibility.Bernstein.SimFlip
import Mathlib.Tactic

/-!
# Quantitative Stability-to-Exact Cleaning for `T₆(P₇)` (`extremal_is_clean_P7_blowup`)

Proves unconditionally that for every `n ≥ N0_flag` (`10^15`), any extremal `n`-vertex tournament `T`
violating the universal bound `16806 * countT6 T ≤ n^6 + 24 * N0_flag * n^5` with minimum vertex
degree `6 * n^5 < 16806 * degT6 T v` must be a **clean `P₇` blow-up** with all 7 parts `< n`:
1. Order-7 flag-algebra stability (`exists_stable_T11_seed`): `20*eb + 120*ea + 200*bal ≤ 1/40`.
2. Pass-1 half-cube elimination (5 symmetry orbits under `G = Aut(P₇) × {id, negFlip}`): every
   vertex `v ∈ Fin n` lies in a unique `P₇`-corner half-cube `[0, 1/2]^6`.
3. Original-`P` cube contraction (`[0, 1/2]`, `slope = 1`) + absorption of `B` into `c : Fin n → Fin 7`:
   `B_A = ∅`, `D_A ≤ 1/80`, `ea_A ≤ 1/2000`, `d'_k(v) ≤ 51/100`, `dmax ≤ 1/5`.
4. 6-step Stage-A contraction via 5 pure-kernel corner-max cubes (`Boxes.lean`): `dmax ≤ 1/60`.
5. Stage-B simultaneous-flip closure (`simFlip_countT6_strict_increase`): `(badEdges T c).card = 0`.
-/

namespace Paley7T6Inducibility

open FlagCert Bernstein
open scoped Classical

/-! ## Section 1: Exact Symmetries of `polyFull` and `polyX0` -/

private lemma bitFacR_flip (p : Fin 7 → ℝ) (σ : Equiv.Perm (Fin 7)) (fl : Bool) (j : Fin 7) (b : Bool) :
    bitFacR (fun k => if fl then 1 - p (σ k) else p (σ k)) j b =
      bitFacR p (σ j) (xor b fl) := by
  cases fl <;> cases b <;> simp [bitFacR]

/-- Exact invariance of `polyFull` under `G = Aut(P₇) × {id, negFlip}`. -/
lemma polyFull_symm (p : Fin 7 → ℝ) (σ : Equiv.Perm (Fin 7)) (fl : Bool)
    (hσ : ∀ a b : Fin 7, a ≠ b → P7.adj (σ a) (σ b) = xor (P7.adj a b) fl) :
    polyFull (fun k => if fl then 1 - p (σ k) else p (σ k)) = polyFull p := by
  unfold polyFull
  rw [← Equiv.sum_comp σ (fun x => ∑ y ∈ Finset.univ.erase x,
    ∏ k ∈ (Finset.univ.erase x).erase y, bitFacR p k (P7.adj x k))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have himg1 : (Finset.univ.erase x).image σ = Finset.univ.erase (σ x) := by
    ext z; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨y, hyx, rfl⟩; exact fun h => hyx (σ.injective h)
    · intro hzx; exact ⟨σ.symm z, fun h => hzx (by rw [← h, σ.apply_symm_apply]), σ.apply_symm_apply z⟩
  rw [← himg1, Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
  refine Finset.sum_congr rfl fun y hy => ?_
  have himg2 : ((Finset.univ.erase x).erase y).image σ = (Finset.univ.erase (σ x)).erase (σ y) := by
    ext z; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨k, ⟨hky, hkx⟩, rfl⟩; exact ⟨fun h => hky (σ.injective h), fun h => hkx (σ.injective h)⟩
    · rintro ⟨hzy, hzx⟩
      exact ⟨σ.symm z, ⟨fun h => hzy (by rw [← h, σ.apply_symm_apply]), fun h => hzx (by rw [← h, σ.apply_symm_apply])⟩,
        σ.apply_symm_apply z⟩
  rw [himg1, ← himg2, Finset.prod_image (fun _ _ _ _ h => σ.injective h)]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hkx : x ≠ k := Ne.symm (Finset.mem_erase.mp (Finset.erase_subset y _ hk)).1
  rw [bitFacR_flip, hσ x k hkx]

/-- Translation automorphism `k ↦ (k + r) mod 7` of `P₇`. -/
private def p7Shift (r : Fin 7) : Equiv.Perm (Fin 7) where
  toFun k := ⟨(k.val + r.val) % 7, Nat.mod_lt _ (by omega)⟩
  invFun k := ⟨(k.val + 7 - r.val) % 7, Nat.mod_lt _ (by omega)⟩
  left_inv k := Fin.ext (by dsimp; omega)
  right_inv k := Fin.ext (by dsimp; omega)

private lemma p7Shift_adj (r a b : Fin 7) :
    P7.adj (p7Shift r a) (p7Shift r b) = P7.adj a b := by
  revert r a b; decide

private lemma p7Shift_zero (r : Fin 7) : p7Shift r 0 = r :=
  Fin.ext (by simp [p7Shift, Nat.mod_eq_of_lt r.isLt])

/-- `polyX0` evaluated at `p ∘ p7Shift r` equals the `x = r` slice of `polyFull p`. -/
lemma polyX0_p7Shift (p : Fin 7 → ℝ) (r : Fin 7) :
    polyX0 (fun k => p (p7Shift r k)) =
      ∑ y ∈ Finset.univ.erase r,
        ∏ k ∈ (Finset.univ.erase r).erase y, bitFacR p k (P7.adj r k) := by
  unfold polyX0
  have himg1 : (Finset.univ.erase (0 : Fin 7)).image (p7Shift r) = Finset.univ.erase r := by
    ext z; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨y, hy0, rfl⟩; exact fun h => hy0 ((p7Shift r).injective (h.trans (p7Shift_zero r).symm))
    · intro hzr
      refine ⟨(p7Shift r).symm z, fun h => hzr ?_, (p7Shift r).apply_symm_apply z⟩
      rw [← (p7Shift r).apply_symm_apply z, h, p7Shift_zero]
  rw [← himg1, Finset.sum_image (fun _ _ _ _ h => (p7Shift r).injective h)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have himg2 : ((Finset.univ.erase (0 : Fin 7)).erase y).image (p7Shift r) =
      (Finset.univ.erase r).erase (p7Shift r y) := by
    ext z; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨k, ⟨hky, hk0⟩, rfl⟩
      exact ⟨fun h => hky ((p7Shift r).injective h),
        fun h => hk0 ((p7Shift r).injective (h.trans (p7Shift_zero r).symm))⟩
    · rintro ⟨hzy, hzr⟩
      refine ⟨(p7Shift r).symm z, ⟨fun h => hzy (by rw [← h, (p7Shift r).apply_symm_apply]),
        fun h => hzr (by rw [← (p7Shift r).apply_symm_apply z, h, p7Shift_zero])⟩,
        (p7Shift r).apply_symm_apply z⟩
  rw [himg1, ← himg2, Finset.prod_image (fun _ _ _ _ h => (p7Shift r).injective h)]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hadj : P7.adj 0 k = P7.adj r (p7Shift r k) := by
    have h := p7Shift_adj r 0 k; rw [p7Shift_zero] at h; exact h.symm
  rw [hadj]; cases P7.adj r (p7Shift r k) <;> rfl

/-! ### Pure-Kernel 42-Element Group Coverage of All 114 Non-`P₇` Half-Cubes -/

private def p7GroupMap (c : Fin 7) (s : Nat) (fl : Bool) (k : Fin 7) : Fin 7 :=
  let mult := if fl then (7 - s) % 7 else s
  ⟨(mult * k.val + c.val) % 7, Nat.mod_lt _ (by omega)⟩

private def actHalfMask (m : Nat) (c : Fin 7) (s : Nat) (fl : Bool) : Nat :=
  ((List.finRange 7).map fun k =>
    let sig := p7GroupMap c s fl k
    let b := (((m >>> sig.val) &&& 1) != 0)
    if xor b fl then (1 <<< k.val) else 0).sum

private def isP7HalfMask (m : Nat) : Bool :=
  (List.finRange 7).any fun r =>
    (List.finRange 7).all fun k =>
      if k == r then true else (((m >>> k.val) &&& 1) != 0) == P7.adj r k

private theorem all_nonP7_masks_covered :
    (List.finRange 128).all (fun m =>
      isP7HalfMask m.val ||
      (List.finRange 7).any fun c =>
        ([1, 2, 4] : List Nat).any fun s =>
          ([false, true] : List Bool).any fun fl =>
            let m' := actHalfMask m.val c s fl
            m' == 0 || m' == 1 || m' == 3 || m' == 7 || m' == 13) = true := by
  decide +kernel

private theorem p7GroupMap_props :
    ∀ (c : Fin 7) (fl : Bool), ∀ s ∈ ([1, 2, 4] : List Nat),
      (∀ a b : Fin 7, p7GroupMap c s fl a = p7GroupMap c s fl b → a = b) ∧
      (∀ a b : Fin 7, a ≠ b → P7.adj (p7GroupMap c s fl a) (p7GroupMap c s fl b) = xor (P7.adj a b) fl) := by
  decide +kernel

private lemma actHalfMask_bit (m : Nat) (c : Fin 7) (s : Nat) (fl : Bool) (j : Fin 7) :
    (((actHalfMask m c s fl >>> j.val) &&& 1) != 0) =
      xor (((m >>> (p7GroupMap c s fl j).val) &&& 1) != 0) fl := by
  let f (k : Fin 7) : Nat :=
    if xor (((m >>> (p7GroupMap c s fl k).val) &&& 1) != 0) fl then 1 else 0
  have hf_lt : ∀ k : Fin 7, f k < 2 := fun k => by dsimp [f]; split_ifs <;> omega
  have hsum : actHalfMask m c s fl =
      f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6 := by
    unfold actHalfMask
    have h7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
    have hbit : ∀ k : Fin 7,
        (if xor (((m >>> (p7GroupMap c s fl k).val) &&& 1) != 0) fl then 1 <<< k.val else 0) =
        2 ^ k.val * f k := fun k => by
      dsimp only [f]; split_ifs <;> simp [Nat.shiftLeft_eq]
    rw [h7]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hbit]
    change 2 ^ 0 * f 0 + (2 ^ 1 * f 1 + (2 ^ 2 * f 2 + (2 ^ 3 * f 3 + (2 ^ 4 * f 4 + (2 ^ 5 * f 5 + 2 ^ 6 * f 6))))) = _
    ring
  rw [hsum, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have h0 := hf_lt 0; have h1 := hf_lt 1; have h2 := hf_lt 2; have h3 := hf_lt 3
  have h4 := hf_lt 4; have h5 := hf_lt 5; have h6 := hf_lt 6
  fin_cases j <;> dsimp only
  · rw [show (f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6) / 2 ^ 0 % 2 = f 0 by omega]
    dsimp [f]; cases xor (((m >>> (p7GroupMap c s fl 0).val) &&& 1) != 0) fl <;> rfl
  · rw [show (f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6) / 2 ^ 1 % 2 = f 1 by omega]
    dsimp [f]; cases xor (((m >>> (p7GroupMap c s fl 1).val) &&& 1) != 0) fl <;> rfl
  · rw [show (f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6) / 2 ^ 2 % 2 = f 2 by omega]
    dsimp [f]; cases xor (((m >>> (p7GroupMap c s fl 2).val) &&& 1) != 0) fl <;> rfl
  · rw [show (f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6) / 2 ^ 3 % 2 = f 3 by omega]
    dsimp [f]; cases xor (((m >>> (p7GroupMap c s fl 3).val) &&& 1) != 0) fl <;> rfl
  · rw [show (f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6) / 2 ^ 4 % 2 = f 4 by omega]
    dsimp [f]; cases xor (((m >>> (p7GroupMap c s fl 4).val) &&& 1) != 0) fl <;> rfl
  · rw [show (f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6) / 2 ^ 5 % 2 = f 5 by omega]
    dsimp [f]; cases xor (((m >>> (p7GroupMap c s fl 5).val) &&& 1) != 0) fl <;> rfl
  · rw [show (f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6) / 2 ^ 6 % 2 = f 6 by omega]
    dsimp [f]; cases xor (((m >>> (p7GroupMap c s fl 6).val) &&& 1) != 0) fl <;> rfl

/-- **Pass-1 Half-Cube Theorem**: If `p : Fin 7 → [0, 1]` does NOT lie in any of the 7
`P₇`-corner half-cubes, then `polyFull p ≤ 7 / 2`! -/
theorem nonP7_halfCube_le (p : Fin 7 → ℝ) (hp01 : ∀ j : Fin 7, 0 ≤ p j ∧ p j ≤ 1)
    (hnot : ¬ ∃ r : Fin 7, ∀ k : Fin 7, k ≠ r →
      (P7.adj r k = true → 1 / 2 ≤ p k) ∧ (P7.adj r k = false → p k ≤ 1 / 2)) :
    polyFull p ≤ 7 / 2 := by
  let b (j : Fin 7) : Nat := if 1 / 2 ≤ p j then 1 else 0
  have hb_lt : ∀ j : Fin 7, b j < 2 := fun j => by dsimp [b]; split_ifs <;> omega
  let mv : Nat := b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 + 64 * b 6
  have hmv_lt : mv < 128 := by
    have h0 := hb_lt 0; have h1 := hb_lt 1; have h2 := hb_lt 2; have h3 := hb_lt 3
    have h4 := hb_lt 4; have h5 := hb_lt 5; have h6 := hb_lt 6
    dsimp [mv]; omega
  have hmv_bit : ∀ j : Fin 7, (((mv >>> j.val) &&& 1) != 0) = decide (1 / 2 ≤ p j) := by
    intro j
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have h0 := hb_lt 0; have h1 := hb_lt 1; have h2 := hb_lt 2; have h3 := hb_lt 3
    have h4 := hb_lt 4; have h5 := hb_lt 5; have h6 := hb_lt 6
    have hdiv : mv / 2 ^ j.val % 2 = b j := by
      fin_cases j <;> dsimp [mv] <;> omega
    rw [hdiv]
    dsimp [b]
    by_cases h : 1 / 2 ≤ p j <;> simp only [h, ↓reduceIte, decide_true, decide_false] <;> decide
  -- Show `isP7HalfMask mv = false` from `hnot`!
  have hnot_p7 : isP7HalfMask mv = false := by
    by_contra h
    have htrue : isP7HalfMask mv = true := by cases h1 : isP7HalfMask mv <;> simp [h1] at h ⊢
    unfold isP7HalfMask at htrue
    rw [List.any_eq_true] at htrue
    rcases htrue with ⟨r, _, hr⟩
    rw [List.all_eq_true] at hr
    apply hnot
    refine ⟨r, fun k hkr => ?_⟩
    have hk := hr k (List.mem_finRange k)
    have hne : (k == r) = false := beq_false_of_ne hkr
    simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hmv_bit k] at hk
    constructor
    · intro hadj; rw [hadj] at hk; exact of_decide_eq_true hk
    · intro hadj; rw [hadj] at hk
      have : ¬ (1 / 2 ≤ p k) := of_decide_eq_false hk
      linarith
  -- Apply `all_nonP7_masks_covered` to find `(c, s, fl)` mapping `mv` to `{0, 1, 3, 7, 13}`!
  have hcov := List.all_eq_true.mp all_nonP7_masks_covered ⟨mv, hmv_lt⟩ (List.mem_finRange _)
  simp only [hnot_p7, Bool.false_or, List.any_eq_true, List.mem_finRange, true_and] at hcov
  rcases hcov with ⟨c, s, hs, fl, _, hm'⟩
  rcases p7GroupMap_props c fl s hs with ⟨hinj, hadj⟩
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective (p7GroupMap c s fl) (Finite.injective_iff_bijective.mp hinj)
  let p' : Fin 7 → ℝ := fun k => if fl then 1 - p (σ k) else p (σ k)
  rw [← polyFull_symm p σ fl hadj]
  have hm'_cases : actHalfMask mv c s fl = 0 ∨ actHalfMask mv c s fl = 1 ∨
      actHalfMask mv c s fl = 3 ∨ actHalfMask mv c s fl = 7 ∨ actHalfMask mv c s fl = 13 := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hm'; tauto
  refine pass1_rep_bound hm'_cases p' fun j => ?_
  have hbit' := actHalfMask_bit mv c s fl j
  rw [hmv_bit (p7GroupMap c s fl j)] at hbit'
  have hσj : σ j = p7GroupMap c s fl j := rfl
  rw [← hσj] at hbit'
  have h01 := hp01 (σ j)
  dsimp [halfCubeA, halfCubeB, p']
  rw [hbit']
  cases fl <;> by_cases hge : 1 / 2 ≤ p (σ j) <;>
    simp only [hge, decide_true, decide_false, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] <;>
    push_cast <;> constructor <;> linarith

/-! ## Section 2: Unified Degree & Single-Vertex Reorientation Bounds -/

set_option maxHeartbeats 1600000 in
/-- Unified Pass-1 degree upper bound for ANY seeded partition `P : PartitionStats T` with
`bal ≤ (1/89)^2` (`w_k ≥ 1/7 - 1/89 > 0`) and `eb, ea` as in `PartitionStats`:
`7^5 * degT6 T v / n^5 ≤ (6/5) * polyFull (pOutOf T V v) + (7/120)*(87/80)^5 + (16807/24)*eb + (16807/12)*ea`. -/
private lemma degT6_pass1_ub {n : ℕ} (hn : 1 ≤ n) (T : Tournament n) (P : PartitionStats T)
    (hbal : (P.bal : ℝ) ≤ (1 / 89 : ℝ) ^ 2) (v : Fin n) :
    let V (k : Fin 7) := P.goodFiber k
    (7 : ℝ) ^ 5 * (degT6 T v : ℝ) ≤
      ((6 / 5 : ℝ) * polyFull (pOutOf T V v) + (7 / 120 : ℝ) * (87 / 80 : ℝ) ^ 5 +
        (16807 / 24 : ℝ) * (P.epsB : ℝ) + (16807 / 12 : ℝ) * (P.epsE : ℝ)) * (n : ℝ) ^ 5 := by
  intro V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hV_disj : ∀ a b : Fin 7, a ≠ b → Disjoint (V a) (V b) := fun a b hab => by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact hab (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  let w (k : Fin 7) : ℝ := ((V k).card : ℝ) / (n : ℝ)
  have hw_nn : ∀ k : Fin 7, 0 ≤ w k := fun k => by positivity
  have hw_sum : ∑ k : Fin 7, w k ≤ 1 := by
    have hq := P.sum_w_add_epsB (by omega)
    have hR : (∑ k : Fin 7, (P.w k : ℝ)) + (P.epsB : ℝ) = 1 := by exact_mod_cast hq
    have henn : (0 : ℝ) ≤ (P.epsB : ℝ) := by unfold PartitionStats.epsB; positivity
    have hw_eq : ∀ k : Fin 7, (P.w k : ℝ) = w k := fun k => by simp [PartitionStats.w, w, V]
    simp_rw [hw_eq] at hR; linarith
  have hw_bal : ∑ k : Fin 7, (w k - 1 / 7) ^ 2 ≤ (1 / 89 : ℝ) ^ 2 := by
    have heq : (P.bal : ℝ) = ∑ k : Fin 7, (w k - 1 / 7) ^ 2 := by
      unfold PartitionStats.bal; push_cast
      refine Finset.sum_congr rfl fun k _ => ?_; simp [PartitionStats.w, w, V]
    linarith
  have hw_bounds : ∀ k : Fin 7, 1 / 7 - 1 / 89 ≤ w k ∧ w k ≤ 1 / 7 + 1 / 89 := fun k => by
    have hsq : (w k - 1 / 7) ^ 2 ≤ (1 / 89 : ℝ) ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun j : Fin 7 => (w j - 1 / 7) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)) hw_bal
    constructor <;> nlinarith [sq_nonneg (w k - 1 / 7 + 1 / 89), sq_nonneg (w k - 1 / 7 - 1 / 89)]
  have hV_pos : ∀ k : Fin 7, 0 < (V k).card := fun k => by
    have hposR : (0 : ℝ) < ((V k).card : ℝ) := by
      have := (hw_bounds k).1
      have hmul : w k * (n : ℝ) = ((V k).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hn_pos)
      nlinarith
    exact Nat.cast_pos.mp hposR
  -- Unordered bad crossing edges inside `V \ B`: `2 * E.card = P.badCrossOrdered`!
  let E : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
    uv.1.val < uv.2.val ∧
    match P.part uv.1, P.part uv.2 with
    | some a, some b => a ≠ b ∧ T.adj uv.1 uv.2 ≠ P7.adj a b
    | _, _ => false
  have hE_card2 : 2 * E.card = P.badCrossOrdered := by
    let All := (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
      match P.part uv.1, P.part uv.2 with
      | some a, some b => a ≠ b ∧ T.adj uv.1 uv.2 ≠ P7.adj a b
      | _, _ => false
    let Gt := All.filter fun uv => uv.2.val < uv.1.val
    have hGt_eq : Gt.card = E.card := by
      refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
      · intro uv huv; rcases Finset.mem_filter.mp huv with ⟨hA, hlt⟩
        have h2 := (Finset.mem_filter.mp hA).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
        cases h1 : P.part uv.1 <;> cases h2' : P.part uv.2 <;> simp [h1, h2'] at h2 ⊢
        rcases h2 with ⟨hne, hneA⟩
        refine ⟨Ne.symm hne, ?_⟩
        have huv_ne : uv.1 ≠ uv.2 := fun h => hne (Option.some.inj (h1.symm.trans (h ▸ h2')))
        rw [T.total uv.2 uv.1 (Ne.symm huv_ne), P7.total _ _ (Ne.symm hne)]
        intro heq; exact hneA (by rw [← Bool.not_not (T.adj uv.1 uv.2), heq, Bool.not_not])
      · intro p1 _ p2 _ h; rcases Prod.mk.inj h with ⟨h2, h1⟩; exact Prod.ext h1 h2
      · intro uv huv; rcases (Finset.mem_filter.mp huv).2 with ⟨hlt, h2⟩
        refine ⟨(uv.2, uv.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hlt⟩, rfl⟩
        cases h1 : P.part uv.1 <;> cases h2' : P.part uv.2 <;> simp [h1, h2'] at h2 ⊢
        rcases h2 with ⟨hne, hneA⟩
        refine ⟨Ne.symm hne, ?_⟩
        have huv_ne : uv.1 ≠ uv.2 := fun h => hne (Option.some.inj (h1.symm.trans (h ▸ h2')))
        rw [T.total uv.2 uv.1 (Ne.symm huv_ne), P7.total _ _ (Ne.symm hne)]
        intro heq; exact hneA (by rw [← Bool.not_not (T.adj uv.1 uv.2), heq, Bool.not_not])
    have hdisj : Disjoint E Gt := by
      rw [Finset.disjoint_left]; intro uv h1 h2
      have a1 := (Finset.mem_filter.mp h1).2.1; have a2 := (Finset.mem_filter.mp h2).2; omega
    have hunion : E ∪ Gt = All := by
      ext uv; simp only [E, Gt, All, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hne : uv.1.val ≠ uv.2.val := fun heq => by
          have : uv.1 = uv.2 := Fin.ext heq; rw [this] at h
          cases h1 : P.part uv.2 <;> simp [h1] at h
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hlt, h⟩
        · exact Or.inr ⟨h, hgt⟩
    have hc := Finset.card_union_of_disjoint hdisj
    have hAll : All.card = P.badCrossOrdered := by unfold PartitionStats.badCrossOrdered; congr 1
    rw [hunion, hGt_eq, hAll] at hc; omega
  -- Split `degT6 T v` (`S ∈ (univ.erase v).powersetCard 5` inducing `T6P7` with `v`) into 4 classes:
  --   1. Touching `P.badSet` (`≤ |B|*n^4/24`)
  --   2. Containing a bad crossing edge from `E` (`≤ E.card*n^3/6 = badCrossOrdered*n^3/12`)
  --   3. Clean `5-0` inside some `V r` (`≤ ∑_r C(|V r|, 5) ≤ (7/120)*(w_max*n)^5`)
  --   4. Clean rainbow `1-1-1-1-1` (`≤ ∑_x ∑_{y ≠ x} ∏_{k ≠ x,y} (bitFacR p k (P7.adj x k) * |V k|)`)!
  rw [degT6_eq_powerset5]
  let Deg := ((Finset.univ.erase v).powersetCard 5).filter fun S => T.Induces T6P7 (insert v S)
  have hDeg_eq : (((Finset.univ.erase v).powersetCard 5).filter (fun S => T.Induces T6P7 (insert v S))).card = Deg.card := by
    congr 1
  change (7 : ℝ) ^ 5 * ((((Finset.univ.erase v).powersetCard 5).filter fun S => T.Induces T6P7 (insert v S)).card : ℝ) ≤ _
  rw [hDeg_eq]
  let D_B := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S => (S ∩ P.badSet).Nonempty
  let D_E := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S => ∃ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2
  let D_50 := (Finset.univ : Finset (Fin 7)).biUnion fun r => (V r).powersetCard 5
  let D_rain (x y : Fin 7) : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S =>
      ∀ k ∈ (Finset.univ.erase x).erase y, (S ∩ (V k).filter (fun u => T.adj v u = P7.adj x k)).card = 1
  have hcover : Deg ⊆ D_B ∪ D_E ∪ D_50 ∪
      (Finset.univ : Finset (Fin 7)).biUnion (fun x => (Finset.univ.erase x).biUnion (fun y => D_rain x y)) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSP, hSind⟩
    rcases Finset.mem_powersetCard.mp hSP with ⟨hSsub, hScard⟩
    have hvnot : v ∉ S := fun hm => (Finset.mem_erase.mp (hSsub hm)).1 rfl
    have hSPU : S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    by_cases hB : (S ∩ P.badSet).Nonempty
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hSPU, hB⟩)))
    by_cases hE : ∃ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSPU, hE⟩)))
    -- Otherwise `S` is CLEAN on `P.part`! Apply `clean5_T6_dichotomy`!
    have hgood : ∀ u ∈ S, (P.part u).isSome = true := by
      intro u hu
      cases hp : P.part u with
      | some _ => rfl
      | none =>
        exfalso; apply hB
        exact ⟨u, Finset.mem_inter.mpr ⟨hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩⟩
    have hclean : ∀ u ∈ S, ∀ w ∈ S, ∀ pu pw : Fin 7,
        P.part u = some pu → P.part w = some pw → pu ≠ pw → T.adj u w = P7.adj pu pw := by
      intro u hu w hw pu pw hpu hpw hne
      by_contra hbad
      have huw : u ≠ w := fun h => hne (Option.some.inj (hpu.symm.trans (h ▸ hpw)))
      rcases lt_or_gt_of_ne (fun h => huw (Fin.ext h)) with hlt | hlt
      · exact hE ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by simp [hpu, hpw, hne, hbad]⟩, hu, hw, huw⟩
      · have hbad' : T.adj w u ≠ P7.adj pw pu := by
          rw [T.total w u (Ne.symm huw), P7.total pw pu (Ne.symm hne)]
          intro heq; cases h1 : T.adj u w <;> cases h2 : P7.adj pu pw <;> simp [h1, h2] at heq hbad
        exact hE ⟨(w, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by simp [hpu, hpw, Ne.symm hne, hbad']⟩, hw, hu, Ne.symm huw⟩
    rcases clean5_T6_dichotomy T P.part v hvnot hScard hgood hclean hSind with ⟨r, hr⟩ | hrain
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩))
      exact Finset.mem_powersetCard.mpr ⟨fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr u hu⟩, hScard⟩
    · -- Clean rainbow `S`! Apply `rainbow5_T6_iff`!
      let pf : Fin n → Fin 7 := fun u => match P.part u with | some k => k | none => 0
      have hpf_eq : ∀ u ∈ S, P.part u = some (pf u) := fun u hu => by
        rcases Option.isSome_iff_exists.mp (hgood u hu) with ⟨k, hk⟩; simp [pf, hk]
      have hpf_inj : Set.InjOn pf S := fun a ha b hb hab => by
        by_contra hne; exact hrain a ha b hb hne (by rw [hpf_eq a ha, hpf_eq b hb, hab])
      have hcl_pf : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → T.adj u w = P7.adj (pf u) (pf w) := fun u hu w hw huw =>
        hclean u hu w hw (pf u) (pf w) (hpf_eq u hu) (hpf_eq w hw) (fun h => huw (hpf_inj hu hw h))
      rcases (rainbow5_T6_iff T v hvnot hScard pf hpf_inj hcl_pf).mp hSind with ⟨x, hxnot, hxadj⟩
      have hcomp_card : (Finset.univ \ S.image pf).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_image_of_injOn hpf_inj, hScard]
      have hrem1 : ((Finset.univ \ S.image pf).erase x).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnot⟩), hcomp_card]
      rcases Finset.card_eq_one.mp hrem1 with ⟨y, hy⟩
      have hy_mem : y ∈ (Finset.univ \ S.image pf).erase x := by rw [hy]; simp
      have hyx : y ≠ x := (Finset.mem_erase.mp hy_mem).1
      have hynot : y ∉ S.image pf := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hy_mem).2).2
      have himg_eq : S.image pf = (Finset.univ.erase x).erase y := by
        ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hk; exact ⟨fun h => hynot (h ▸ hk), fun h => hxnot (h ▸ hk)⟩
        · rintro ⟨hky, hkx⟩; by_contra hkn
          have hm : k ∈ (Finset.univ \ S.image pf).erase x :=
            Finset.mem_erase.mpr ⟨hkx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkn⟩⟩
          rw [hy, Finset.mem_singleton] at hm; exact hky hm
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨hSPU, fun k hk => ?_⟩⟩⟩)
      have hk_in : k ∈ S.image pf := by rw [himg_eq]; exact hk
      rcases Finset.mem_image.mp hk_in with ⟨u, huS, hup⟩
      have hI : S ∩ (V k).filter (fun z => T.adj v z = P7.adj x k) = {u} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_filter, V, PartitionStats.goodFiber, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hzS, hzp, _⟩
          have hpz : pf z = k := Option.some.inj ((hpf_eq z hzS).symm.trans hzp)
          exact hpf_inj hzS huS (hpz.trans hup.symm)
        · rintro hz; rw [hz]; exact ⟨huS, hup ▸ hpf_eq u huS, hup ▸ hxadj u huS⟩
      rw [hI, Finset.card_singleton]
  -- Bound each of the 4 terms in `ℝ`!
  have hDB_le : 24 * (D_B.card : ℝ) ≤ (P.badSet.card : ℝ) * (n : ℝ) ^ 4 := by
    exact_mod_cast card_5subsets_touching_set P.badSet
  have hDE_le : 12 * (D_E.card : ℝ) ≤ (P.badCrossOrdered : ℝ) * (n : ℝ) ^ 3 := by
    have h6 := card_5subsets_containing_edge E
    have h6R : 6 * (D_E.card : ℝ) ≤ (E.card : ℝ) * (n : ℝ) ^ 3 := by exact_mod_cast h6
    have h2R : 2 * (E.card : ℝ) = (P.badCrossOrdered : ℝ) := by exact_mod_cast hE_card2
    have h2n : 2 * (E.card : ℝ) * (n : ℝ) ^ 3 = (P.badCrossOrdered : ℝ) * (n : ℝ) ^ 3 := by rw [← h2R]
    linarith
  have hD50_le : (7 : ℝ) ^ 5 * (D_50.card : ℝ) ≤ (7 / 120 : ℝ) * (87 / 80 : ℝ) ^ 5 * (n : ℝ) ^ 5 := by
    have hnat : 120 * D_50.card ≤ ∑ r : Fin 7, (V r).card ^ 5 := by
      calc 120 * D_50.card ≤ 120 * ∑ r : Fin 7, ((V r).powersetCard 5).card := Nat.mul_le_mul_left 120 Finset.card_biUnion_le
        _ = ∑ r : Fin 7, 120 * Nat.choose (V r).card 5 := by rw [Finset.mul_sum]; simp [Finset.card_powersetCard]
        _ ≤ ∑ r : Fin 7, (V r).card ^ 5 := by
            refine Finset.sum_le_sum fun r _ => ?_
            have h := Nat.descFactorial_eq_factorial_mul_choose (V r).card 5
            have hle := Nat.descFactorial_le_pow (V r).card 5
            have hf : Nat.factorial 5 = 120 := by decide
            rw [hf] at h; nlinarith
    have hR : 120 * (D_50.card : ℝ) ≤ ∑ r : Fin 7, ((V r).card : ℝ) ^ 5 := by exact_mod_cast hnat
    have heach : ∀ r : Fin 7, (7 : ℝ) ^ 5 * ((V r).card : ℝ) ^ 5 ≤ (87 / 80 : ℝ) ^ 5 * (n : ℝ) ^ 5 := fun r => by
      have h7w : 7 * ((V r).card : ℝ) ≤ (87 / 80 : ℝ) * (n : ℝ) := by
        have h1 := (hw_bounds r).2
        have hmul : w r * (n : ℝ) = ((V r).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hn_pos)
        nlinarith
      have hpow := pow_le_pow_left₀ (by positivity) h7w 5
      linarith [show (7 * ((V r).card : ℝ)) ^ 5 = (7 : ℝ) ^ 5 * ((V r).card : ℝ) ^ 5 by ring,
                show ((87 / 80 : ℝ) * (n : ℝ)) ^ 5 = (87 / 80 : ℝ) ^ 5 * (n : ℝ) ^ 5 by ring]
    have hsum7 : ∑ r : Fin 7, (7 : ℝ) ^ 5 * ((V r).card : ℝ) ^ 5 ≤ 7 * ((87 / 80 : ℝ) ^ 5 * (n : ℝ) ^ 5) := by
      calc _ ≤ ∑ _r : Fin 7, ((87 / 80 : ℝ) ^ 5 * (n : ℝ) ^ 5) := Finset.sum_le_sum fun r _ => heach r
        _ = 7 * ((87 / 80 : ℝ) ^ 5 * (n : ℝ) ^ 5) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    rw [← Finset.mul_sum] at hsum7
    linarith
  have hDrain_le : (7 : ℝ) ^ 5 * (((Finset.univ : Finset (Fin 7)).biUnion fun x =>
        (Finset.univ.erase x).biUnion fun y => D_rain x y).card : ℝ) ≤
      (6 / 5 : ℝ) * polyFull (pOutOf T V v) * (n : ℝ) ^ 5 := by
    have hbi : (((Finset.univ : Finset (Fin 7)).biUnion fun x =>
          (Finset.univ.erase x).biUnion fun y => D_rain x y).card : ℝ) ≤
        ∑ x : Fin 7, ∑ y ∈ Finset.univ.erase x, ((D_rain x y).card : ℝ) := by
      have hnat : ((Finset.univ : Finset (Fin 7)).biUnion fun x =>
            (Finset.univ.erase x).biUnion fun y => D_rain x y).card ≤
          ∑ x : Fin 7, ∑ y ∈ Finset.univ.erase x, (D_rain x y).card :=
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
      exact_mod_cast hnat
    have heach_xy : ∀ x : Fin 7, ∀ y ∈ Finset.univ.erase x,
        (7 : ℝ) ^ 5 * ((D_rain x y).card : ℝ) ≤
          (6 / 5 : ℝ) * (∏ k ∈ (Finset.univ.erase x).erase y, bitFacR (pOutOf T V v) k (P7.adj x k)) * (n : ℝ) ^ 5 := by
      intro x y hy
      have hxy : y ≠ x := (Finset.mem_erase.mp hy).1
      let S5 := (Finset.univ.erase x).erase y
      have hS5_card : S5.card = 5 := by
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      have hc := card_rainbow_finset hS5_card (fun k => (V k).filter (fun u => T.adj v u = P7.adj x k))
        (fun a _ b _ hab => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hV_disj a b hab))
      have hcR : ((D_rain x y).card : ℝ) =
          (∏ k ∈ S5, bitFacR (pOutOf T V v) k (P7.adj x k)) * (∏ k ∈ S5, ((V k).card : ℝ)) := by
        change (((((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S =>
          ∀ k ∈ S5, (S ∩ (V k).filter (fun u => T.adj v u = P7.adj x k)).card = 1).card) : ℝ) = _
        rw [hc, Nat.cast_prod]
        simp_rw [fun k => card_filter_eq_bitFacR T V v k (hV_pos k) (P7.adj x k)]
        rw [Finset.prod_mul_distrib]
      have hprod_w : ∏ k ∈ S5, ((V k).card : ℝ) = (∏ k ∈ S5, w k) * (n : ℝ) ^ 5 := by
        have h1 : ∀ k : Fin 7, ((V k).card : ℝ) = w k * (n : ℝ) := fun k => (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, hS5_card]
      have hub := prod5_distinct_ub (by norm_num : (0 : ℝ) ≤ 1 / 89) hw_nn hw_sum hw_bal hxy
      have hub65 : (1 + (14 / 5 : ℝ) * (1 / 89 : ℝ)) ^ 5 ≤ 6 / 5 := by norm_num
      have hbf_nn : 0 ≤ ∏ k ∈ S5, bitFacR (pOutOf T V v) k (P7.adj x k) :=
        Finset.prod_nonneg fun k _ => by
          have hb := pOutOf_bounds T V v k; cases P7.adj x k <;> simp [bitFacR] <;> linarith
      rw [hcR, hprod_w]
      have hmul : (7 : ℝ) ^ 5 * ((∏ k ∈ S5, bitFacR (pOutOf T V v) k (P7.adj x k)) * ((∏ k ∈ S5, w k) * (n : ℝ) ^ 5)) =
          ((7 : ℝ) ^ 5 * ∏ k ∈ S5, w k) * (∏ k ∈ S5, bitFacR (pOutOf T V v) k (P7.adj x k)) * (n : ℝ) ^ 5 := by ring
      rw [hmul]
      have hn5 : (0 : ℝ) ≤ (n : ℝ) ^ 5 := by positivity
      have hle : (7 : ℝ) ^ 5 * ∏ k ∈ S5, w k ≤ 6 / 5 := le_trans hub hub65
      nlinarith [mul_nonneg hbf_nn hn5]
    calc (7 : ℝ) ^ 5 * (((Finset.univ : Finset (Fin 7)).biUnion fun x =>
            (Finset.univ.erase x).biUnion fun y => D_rain x y).card : ℝ)
        ≤ (7 : ℝ) ^ 5 * (∑ x : Fin 7, ∑ y ∈ Finset.univ.erase x, ((D_rain x y).card : ℝ)) := by nlinarith
      _ = ∑ x : Fin 7, ∑ y ∈ Finset.univ.erase x, (7 : ℝ) ^ 5 * ((D_rain x y).card : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ ≤ ∑ x : Fin 7, ∑ y ∈ Finset.univ.erase x,
            (6 / 5 : ℝ) * (∏ k ∈ (Finset.univ.erase x).erase y, bitFacR (pOutOf T V v) k (P7.adj x k)) * (n : ℝ) ^ 5 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy => heach_xy x y hy
      _ = (6 / 5 : ℝ) * polyFull (pOutOf T V v) * (n : ℝ) ^ 5 := by
          unfold polyFull
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  have hDeg_nat : Deg.card ≤ D_B.card + D_E.card + D_50.card +
      ((Finset.univ : Finset (Fin 7)).biUnion fun x => (Finset.univ.erase x).biUnion fun y => D_rain x y).card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (D_B ∪ D_E ∪ D_50)
      ((Finset.univ : Finset (Fin 7)).biUnion fun x => (Finset.univ.erase x).biUnion fun y => D_rain x y)
    have h3 := Finset.card_union_le (D_B ∪ D_E) D_50
    have h4 := Finset.card_union_le D_B D_E
    omega
  have hDeg_R : (Deg.card : ℝ) ≤ (D_B.card : ℝ) + (D_E.card : ℝ) + (D_50.card : ℝ) +
      (((Finset.univ : Finset (Fin 7)).biUnion fun x => (Finset.univ.erase x).biUnion fun y => D_rain x y).card : ℝ) := by
    exact_mod_cast hDeg_nat
  have heb_eq : (P.badSet.card : ℝ) * (n : ℝ) ^ 4 = (P.epsB : ℝ) * (n : ℝ) ^ 5 := by
    unfold PartitionStats.epsB; push_cast; field_simp [ne_of_gt hn_pos]
  have hea_eq : (P.badCrossOrdered : ℝ) * (n : ℝ) ^ 3 = (P.epsE : ℝ) * (n : ℝ) ^ 5 := by
    unfold PartitionStats.epsE; push_cast; field_simp [ne_of_gt hn_pos]
  have h75 : (7 : ℝ) ^ 5 = 16807 := by norm_num
  rw [heb_eq] at hDB_le
  rw [hea_eq] at hDE_le
  nlinarith

set_option maxHeartbeats 2400000 in
/-- **Unified Single-Vertex Reorientation Inequality** (works identically for Original `P` AND Stage `A`!):
Given `part : Fin n → Option (Fin 7)` with fibers `V k`, bad set `B`, unordered bad crossing edges `E`
inside `V \ B`, balance `bal ≤ (1/80)^2`, and vertex `v : Fin n` with target corner `r : Fin 7`:
If `countT6 (reorientVert T part v r) ≤ countT6 T` (extremality!), then for ANY upper bound `ErrR`
on the dirty/B-touching 5-subset count `((D_B ∪ D_dirtyT).card : ℝ)` in `T` (where `D_dirtyT` are
5-subsets `S ⊆ (univ.erase v) \ B` containing a bad edge in `E` and inducing `T6P7` with `v` in `T`),
letting `d_k = ((V k).filter (T.adj v u ≠ P7.adj r k)).card / |V k|` (`k ≠ r`) and
`q k = if k = 0 then pOutOf T V v r else d_{p7Shift r k}`:
`cubeSlopeObj (6/5) (4/5) (1/6) 0 q + (7^5 / n^5) * (ErrR + |D_r| + vPerturb) ≥ 0`! -/
private lemma reorient_master_ineq {n : ℕ} (hn : 1 ≤ n) (T : Tournament n)
    (part : Fin n → Option (Fin 7)) (v : Fin n) (r : Fin 7)
    (hext : countT6 (reorientVert T part v r) ≤ countT6 T)
    (hbal : ∑ k : Fin 7, (((Finset.univ.filter (fun u : Fin n => part u = some k)).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ (1 / 80 : ℝ) ^ 2)
    (E : Finset (Fin n × Fin n))
    (hE_spec : ∀ e : Fin n × Fin n, e ∈ E ↔
      e.1.val < e.2.val ∧
      match part e.1, part e.2 with
      | some a, some b => a ≠ b ∧ T.adj e.1 e.2 ≠ P7.adj a b
      | _, _ => false)
    (ErrT : ℝ)
    (hErrT : ((((Finset.univ.erase v).powersetCard 5).filter fun S =>
        T.Induces T6P7 (insert v S) ∧
        ((∃ u ∈ S, part u = none) ∨ (∃ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S))).card : ℝ) ≤ ErrT) :
    let V (k : Fin 7) : Finset (Fin n) := Finset.univ.filter (fun u => part u = some k)
    let M : ℕ := (Finset.univ : Finset (Fin 7)).sup (fun k => (V k).card)
    let q : Fin 7 → ℝ := fun k =>
      if k = 0 then pOutOf T V v r
      else (((V (p7Shift r k)).filter (fun u => T.adj v u ≠ P7.adj r (p7Shift r k))).card : ℝ) /
        ((V (p7Shift r k)).card : ℝ)
    0 ≤ (6 / 5 : ℝ) * (polyFull (corner0ToP q) - polyX0 (corner0ToP q)) -
        (4 / 5 : ℝ) * (6 - polyX0 (corner0ToP q)) +
        (1 / 6 : ℝ) * (∑ k ∈ Finset.univ.erase (0 : Fin 7), (q k) ^ 2) +
        (7 : ℝ) ^ 5 * (ErrT + 4 * (E.card : ℝ) * (M : ℝ) ^ 3 +
          (if part v = some r ∨ part v = none then 0 else 6 * (n : ℝ) ^ 4)) / (n : ℝ) ^ 5 := by
  intro V M q
  let R := reorientVert T part v r
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hV_disj : ∀ a b : Fin 7, a ≠ b → Disjoint (V a) (V b) := fun a b hab => by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact hab (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  let w (k : Fin 7) : ℝ := ((V k).card : ℝ) / (n : ℝ)
  have hw_nn : ∀ k : Fin 7, 0 ≤ w k := fun k => by positivity
  have hw_sum : ∑ k : Fin 7, w k ≤ 1 := by
    have hdisj : ∀ a ∈ (Finset.univ : Finset (Fin 7)), ∀ b ∈ (Finset.univ : Finset (Fin 7)), a ≠ b → Disjoint (V a) (V b) :=
      fun a _ b _ hab => hV_disj a b hab
    have hle : (∑ k : Fin 7, (V k).card) ≤ n := by
      rw [← Finset.card_biUnion hdisj]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hleR : ∑ k : Fin 7, ((V k).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    calc ∑ k : Fin 7, w k = (∑ k : Fin 7, ((V k).card : ℝ)) / (n : ℝ) := by rw [Finset.sum_div]
      _ ≤ (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hleR (le_of_lt hn_pos)
      _ = 1 := div_self (ne_of_gt hn_pos)
  have hw_bounds : ∀ k : Fin 7, 1 / 7 - 1 / 80 ≤ w k ∧ w k ≤ 1 / 7 + 1 / 80 := fun k => by
    have hsq : (w k - 1 / 7) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun j : Fin 7 => (((Finset.univ.filter (fun u : Fin n => part u = some j)).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)) hbal
    constructor <;> nlinarith [sq_nonneg (w k - 1 / 7 + 1 / 80), sq_nonneg (w k - 1 / 7 - 1 / 80)]
  have hV_pos : ∀ k : Fin 7, 0 < (V k).card := fun k => by
    have hposR : (0 : ℝ) < ((V k).card : ℝ) := by
      have := (hw_bounds k).1
      have hmul : w k * (n : ℝ) = ((V k).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hn_pos)
      nlinarith
    exact Nat.cast_pos.mp hposR
  -- Notice `corner0ToP q` equals `fun k => pOutOf T V v (p7Shift r k)`!
  have hcorner_eq : corner0ToP q = fun k => pOutOf T V v (p7Shift r k) := by
    funext k
    by_cases hk0 : k = 0
    · subst hk0; simp [corner0ToP, q, p7Shift_zero]
    · simp only [corner0ToP, hk0, ↓reduceIte, q]
      have hP7eq : P7.adj 0 k = P7.adj r (p7Shift r k) := by
        have h := p7Shift_adj r 0 k; rw [p7Shift_zero] at h; exact h.symm
      rw [hP7eq]
      have hposR : (0 : ℝ) < ((V (p7Shift r k)).card : ℝ) := Nat.cast_pos.mpr (hV_pos _)
      have hdisjF : Disjoint ((V (p7Shift r k)).filter (fun u => T.adj v u = true))
          ((V (p7Shift r k)).filter (fun u => T.adj v u = false)) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
        rw [a1] at a2; simp at a2
      have hunionF : (V (p7Shift r k)).filter (fun u => T.adj v u = true) ∪
          (V (p7Shift r k)).filter (fun u => T.adj v u = false) = V (p7Shift r k) := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; cases ha : T.adj v u <;> [exact Or.inr ⟨h, rfl⟩; exact Or.inl ⟨h, rfl⟩]
      have hsumF : (((V (p7Shift r k)).filter (fun u => T.adj v u = true)).card : ℝ) +
          (((V (p7Shift r k)).filter (fun u => T.adj v u = false)).card : ℝ) = ((V (p7Shift r k)).card : ℝ) := by
        exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisjF, hunionF])
      cases hdir : P7.adj r (p7Shift r k)
      · simp only [Bool.false_eq_true, ↓reduceIte, pOutOf]
        have hfeq : (V (p7Shift r k)).filter (fun u => T.adj v u ≠ false) =
            (V (p7Shift r k)).filter (fun u => T.adj v u = true) := by
          ext u; simp only [Finset.mem_filter]; cases T.adj v u <;> simp
        rw [hfeq]
      · simp only [↓reduceIte, pOutOf]
        have hfeq : (V (p7Shift r k)).filter (fun u => T.adj v u ≠ true) =
            (V (p7Shift r k)).filter (fun u => T.adj v u = false) := by
          ext u; simp only [Finset.mem_filter]; cases T.adj v u <;> simp
        rw [hfeq]; field_simp [ne_of_gt hposR]; linarith
  -- By `countT6_reorientVert_sub` and `hext`: `degT6 R v ≤ degT6 T v`!
  have hdeg_le : degT6 R v ≤ degT6 T v := by
    have hsub := countT6_reorientVert_sub T part v r
    have hextR : (countT6 R : ℝ) ≤ (countT6 T : ℝ) := by exact_mod_cast hext
    have hR : (degT6 R v : ℝ) ≤ (degT6 T v : ℝ) := by linarith
    exact_mod_cast hR
  rw [degT6_eq_powerset5, degT6_eq_powerset5] at hdeg_le
  -- Compare `R` vs `T` on 5-subsets `S ∈ (univ.erase v).powersetCard 5`:
  -- Let `P5 := (univ.erase v).powersetCard 5`.
  -- Let `Same50 := P5.filter (fun S => S ⊆ V r ∧ T.Induces T6P7 (insert v S))` (IDENTICAL in `R` and `T`!).
  -- Let `CleanRainR := P5.filter (fun S => (∃ y ≠ r, ∀ k ∈ (univ.erase r).erase y, (S ∩ V k).card = 1) ∧ ∀ e ∈ E, ¬(e.1 ∈ S ∧ e.2 ∈ S))`
  --   (ALL of `CleanRainR` induce `T6P7` in `R`!).
  -- Let `CleanRainR_goodT := CleanRainR.filter (fun S => ∀ u ∈ S, ∀ k, part u = some k → T.adj v u = P7.adj r k)`
  --   (these induce `T6P7` in BOTH `R` and `T`, so they cancel!).
  -- Let `GainR := CleanRainR \ CleanRainR_goodT` (disjoint from `Same50` and `CleanRainR_goodT`, ALL in `R`!).
  -- In `T`, every `S` inducing `T6P7` with `v` that is NOT in `Same50 ∪ CleanRainR_goodT` lies in:
  --   (a) `ErrSet` (touches `B` or contains an edge in `E`, card `≤ ErrT`), OR
  --   (b) `Clean50_other` (clean `5-0` in `V k` for `k ≠ r`, card `≤ ∑_{k ≠ r} (1/12) d_k^2 |V k|^5`), OR
  --   (c) `CleanRain_otherX` (clean rainbow matching some `x ≠ r`, card `≤ ∑_{x ≠ r} ∑_{y ≠ x} ∏_{k ≠ x,y} (bitFacR p k (P7.adj x k) * |V k|)`).
  -- Hence `|GainR| ≤ |ErrSet| + |Clean50_other| + |CleanRain_otherX|`!!
  let P5 := (Finset.univ.erase v).powersetCard 5
  let Same50 := P5.filter fun S => S ⊆ V r ∧ T.Induces T6P7 (insert v S)
  let CleanRainR := P5.filter fun S =>
    (∃ y : Fin 7, y ≠ r ∧ ∀ k ∈ (Finset.univ.erase r).erase y, (S ∩ V k).card = 1) ∧
    (∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S))
  let CleanRainR_goodT := CleanRainR.filter fun S =>
    ∀ u ∈ S, ∀ k : Fin 7, part u = some k → T.adj v u = P7.adj r k
  let GainR := CleanRainR \ CleanRainR_goodT
  let ErrSet := P5.filter fun S => T.Induces T6P7 (insert v S) ∧
    ((∃ u ∈ S, part u = none) ∨ (∃ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S))
  let Clean50_other (k : Fin 7) := ((V k).erase v |>.powersetCard 5).filter fun S => T.Induces T6P7 (insert v S)
  let CleanRain_x (x y : Fin 7) := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S =>
    ∀ k ∈ (Finset.univ.erase x).erase y, (S ∩ (V k).filter (fun u => T.adj v u = P7.adj x k)).card = 1
  -- Show `Same50 ∪ CleanRainR` are all in `R`'s `T6P7` set, and `Same50` is disjoint from `CleanRainR`!
  have hSame_in_R : Same50 ⊆ P5.filter (fun S => R.Induces T6P7 (insert v S)) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSP, hSVr, ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩⟩
    refine Finset.mem_filter.mpr ⟨hSP, f, ⟨hf_inj, fun a b => ?_⟩, hf_img⟩
    rw [hf_adj a b]
    have ha : f a ∈ insert v S := by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ a)
    have hb : f b ∈ insert v S := by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ b)
    rcases Finset.mem_insert.mp ha with haV | haS <;> rcases Finset.mem_insert.mp hb with hbV | hbS
    · rw [haV, hbV, T.irrefl, R.irrefl]
    · rw [haV]; exact (reorientVert_adj_same_part T part v r (Finset.mem_filter.mp (hSVr hbS)).2).1.symm
    · rw [hbV]; exact (reorientVert_adj_same_part T part v r (Finset.mem_filter.mp (hSVr haS)).2).2.symm
    · have hneA : f a ≠ v := (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hSP).1 haS)).1
      have hneB : f b ≠ v := (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hSP).1 hbS)).1
      exact (reorientVert_adj_other T part v r hneA hneB).symm
  have hCR_in_R : CleanRainR ⊆ P5.filter (fun S => R.Induces T6P7 (insert v S)) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSP, ⟨y, hyr, hrain⟩, hnoE⟩
    rcases Finset.mem_powersetCard.mp hSP with ⟨hSsub, hScard⟩
    have hvnot : v ∉ S := fun hm => (Finset.mem_erase.mp (hSsub hm)).1 rfl
    refine Finset.mem_filter.mpr ⟨hSP, ?_⟩
    let A := (Finset.univ.erase r).erase y
    have hAcard : A.card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyr, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    have hS_eq : A.biUnion (fun k => S ∩ V k) = S := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => by rcases Finset.mem_biUnion.mp hz with ⟨_, _, h⟩; exact (Finset.mem_inter.mp h).1) ?_
      rw [Finset.card_biUnion]
      · rw [Finset.sum_congr rfl fun k hk => hrain k hk, Finset.sum_const, smul_eq_mul, mul_one, hAcard, hScard]
      · intro a _ b _ hab; exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hV_disj a b hab)
    let pf : Fin n → Fin 7 := fun u => match part u with | some k => k | none => 0
    have hS_inA : ∀ u ∈ S, pf u ∈ A ∧ part u = some (pf u) := fun u hu => by
      rw [← hS_eq] at hu; rcases Finset.mem_biUnion.mp hu with ⟨k, hk, hzk⟩
      have hp := (Finset.mem_filter.mp (Finset.mem_inter.mp hzk).2).2
      simp [pf, hp, hk]
    have hpf_inj : Set.InjOn pf S := fun a ha b hb hab => by
      have haA := (hS_inA a ha).1; have hpa := (hS_inA a ha).2; have hpb := (hS_inA b hb).2
      have h1 : a ∈ S ∩ V (pf a) := Finset.mem_inter.mpr ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩⟩
      have h2 : b ∈ S ∩ V (pf a) := Finset.mem_inter.mpr ⟨hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab ▸ hpb⟩⟩
      exact Finset.card_le_one.mp (le_of_eq (hrain (pf a) haA)) a h1 b h2
    have hcleanR : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R.adj a b = P7.adj (pf a) (pf b) := by
      intro a ha b hb hab
      have hane : a ≠ v := fun h => hvnot (h ▸ ha)
      have hbne : b ≠ v := fun h => hvnot (h ▸ hb)
      rw [reorientVert_adj_other T part v r hane hbne]
      have hpne : pf a ≠ pf b := fun h => hab (hpf_inj ha hb h)
      have hpa := (hS_inA a ha).2; have hpb := (hS_inA b hb).2
      by_contra hbad
      rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hlt
      · exact hnoE (a, b) ((hE_spec (a, b)).mpr ⟨hlt, by simp [hpa, hpb, hpne, hbad]⟩) ⟨ha, hb⟩
      · have hbad' : T.adj b a ≠ P7.adj (pf b) (pf a) := by
          rw [T.total b a (Ne.symm hab), P7.total (pf b) (pf a) (Ne.symm hpne)]
          intro heq; cases h1 : T.adj a b <;> cases h2 : P7.adj (pf a) (pf b) <;> simp [h1, h2] at heq hbad
        exact hnoE (b, a) ((hE_spec (b, a)).mpr ⟨hlt, by simp [hpa, hpb, Ne.symm hpne, hbad']⟩) ⟨hb, ha⟩
    rw [rainbow5_T6_iff R v hvnot hScard pf hpf_inj hcleanR]
    refine ⟨r, fun hm => ?_, fun u hu => ?_⟩
    · rcases Finset.mem_image.mp hm with ⟨u, huS, hup⟩
      exact (Finset.mem_erase.mp (Finset.erase_subset y _ (hS_inA u huS).1)).1 hup
    · have hne : u ≠ v := fun h => hvnot (h ▸ hu)
      have hkr : pf u ≠ r := (Finset.mem_erase.mp (Finset.erase_subset y _ (hS_inA u hu).1)).1
      exact (reorientVert_adj_diff_part T part v r hne (hS_inA u hu).2 hkr).1
  have hCRg_in_T : CleanRainR_goodT ⊆ P5.filter (fun S => T.Induces T6P7 (insert v S)) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hCR, hgoodT⟩
    rcases Finset.mem_filter.mp (hCR_in_R hCR) with ⟨hSP, ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩⟩
    rcases Finset.mem_filter.mp hCR with ⟨_, ⟨y, hyr, hrain⟩, _⟩
    have hvnot : v ∉ S := fun hm => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hSP).1 hm)).1 rfl
    have hAcard : ((Finset.univ.erase r).erase y).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyr, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    have hS_eq : ((Finset.univ.erase r).erase y).biUnion (fun k => S ∩ V k) = S := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => by rcases Finset.mem_biUnion.mp hz with ⟨_, _, h⟩; exact (Finset.mem_inter.mp h).1) ?_
      rw [Finset.card_biUnion]
      · rw [Finset.sum_congr rfl fun k hk => hrain k hk, Finset.sum_const, smul_eq_mul, mul_one, hAcard, (Finset.mem_powersetCard.mp hSP).2]
      · intro a _ b _ hab; exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hV_disj a b hab)
    have hR_eq_T : ∀ a ∈ insert v S, ∀ b ∈ insert v S, R.adj a b = T.adj a b := by
      intro a ha b hb
      rcases Finset.mem_insert.mp ha with haV | haS <;> rcases Finset.mem_insert.mp hb with hbV | hbS
      · rw [haV, hbV]; simp [R.irrefl, T.irrefl]
      · rw [haV]; rw [← hS_eq] at hbS; rcases Finset.mem_biUnion.mp hbS with ⟨k, hk, hzk⟩
        have hpk := (Finset.mem_filter.mp (Finset.mem_inter.mp hzk).2).2
        have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.erase_subset y _ hk)).1
        have hne : b ≠ v := fun h => hvnot (h ▸ (Finset.mem_inter.mp hzk).1)
        rw [(reorientVert_adj_diff_part T part v r hne hpk hkr).1, hgoodT b (Finset.mem_inter.mp hzk).1 k hpk]
      · rw [hbV]; rw [← hS_eq] at haS; rcases Finset.mem_biUnion.mp haS with ⟨k, hk, hzk⟩
        have hpk := (Finset.mem_filter.mp (Finset.mem_inter.mp hzk).2).2
        have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.erase_subset y _ hk)).1
        have hne : a ≠ v := fun h => hvnot (h ▸ (Finset.mem_inter.mp hzk).1)
        rw [(reorientVert_adj_diff_part T part v r hne hpk hkr).2, T.total a v hne, P7.total k r hkr,
            hgoodT a (Finset.mem_inter.mp hzk).1 k hpk]
      · exact reorientVert_adj_other T part v r (fun h => hvnot (h ▸ haS)) (fun h => hvnot (h ▸ hbS))
    refine Finset.mem_filter.mpr ⟨hSP, f, ⟨hf_inj, fun a b => ?_⟩, hf_img⟩
    rw [hf_adj a b, hR_eq_T (f a) (by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ a))
      (f b) (by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ b))]
  -- Disjointness: `Same50` is disjoint from `CleanRainR`!
  have hdisj_SC : Disjoint Same50 CleanRainR := by
    rw [Finset.disjoint_left]; intro S h1 h2
    have hSVr := (Finset.mem_filter.mp h1).2.1
    rcases (Finset.mem_filter.mp h2).2.1 with ⟨y, hyr, hrain⟩
    -- Pick any `k ∈ (univ.erase r).erase y`: `(S ∩ V k).card = 1`, so some `u ∈ S ∩ V k`, contradicting `S ⊆ V r`!
    have hApos : 0 < ((Finset.univ.erase r).erase y).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyr, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.card_pos.mp hApos with ⟨k, hk⟩
    rcases Finset.card_pos.mp (by rw [hrain k hk]; omega) with ⟨u, hu⟩
    rcases Finset.mem_inter.mp hu with ⟨huS, huVk⟩
    exact Finset.disjoint_left.mp (hV_disj k r (Finset.mem_erase.mp (Finset.erase_subset y _ hk)).1) huVk (hSVr huS)
  -- Cover `T`'s non-`(Same50 ∪ CleanRainR_goodT)` 5-subsets!
  have hT_cover : (P5.filter (fun S => T.Induces T6P7 (insert v S))) \ (Same50 ∪ CleanRainR_goodT) ⊆
      ErrSet ∪ ((Finset.univ.erase r).biUnion Clean50_other) ∪
      ((Finset.univ.erase r).biUnion fun x => (Finset.univ.erase x).biUnion fun y => CleanRain_x x y) := by
    intro S hS
    rcases Finset.mem_sdiff.mp hS with ⟨hST, hSnot⟩
    rcases Finset.mem_filter.mp hST with ⟨hSP, hSind⟩
    rcases Finset.mem_powersetCard.mp hSP with ⟨hSsub, hScard⟩
    have hvnot : v ∉ S := fun hm => (Finset.mem_erase.mp (hSsub hm)).1 rfl
    have hSPU : S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    by_cases hErr : (∃ u ∈ S, part u = none) ∨ (∃ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hSP, hSind, hErr⟩))
    push Not at hErr
    have hgood : ∀ u ∈ S, (part u).isSome = true := fun u hu =>
      Option.isSome_iff_ne_none.mpr (hErr.1 u hu)
    have hclean : ∀ u ∈ S, ∀ w ∈ S, ∀ pu pw : Fin 7,
        part u = some pu → part w = some pw → pu ≠ pw → T.adj u w = P7.adj pu pw := by
      intro u hu w hw pu pw hpu hpw hne
      by_contra hbad
      have huw : u ≠ w := fun h => hne (Option.some.inj (hpu.symm.trans (h ▸ hpw)))
      rcases lt_or_gt_of_ne (fun h => huw (Fin.ext h)) with hlt | hlt
      · exact hErr.2 (u, w) ((hE_spec (u, w)).mpr ⟨hlt, by simp [hpu, hpw, hne, hbad]⟩) hu hw
      · have hbad' : T.adj w u ≠ P7.adj pw pu := by
          rw [T.total w u (Ne.symm huw), P7.total pw pu (Ne.symm hne)]
          intro heq; cases h1 : T.adj u w <;> cases h2 : P7.adj pu pw <;> simp [h1, h2] at heq hbad
        exact hErr.2 (w, u) ((hE_spec (w, u)).mpr ⟨hlt, by simp [hpu, hpw, Ne.symm hne, hbad']⟩) hw hu
    rcases clean5_T6_dichotomy T part v hvnot hScard hgood hclean hSind with ⟨k, hk⟩ | hrain
    · by_cases hkr : k = r
      · subst hkr; exfalso
        exact hSnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hSP, fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk u hu⟩, hSind⟩))
      · refine Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ _⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun u hu => Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp (hSsub hu)).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk u hu⟩⟩, hScard⟩, hSind⟩⟩))
    · let pf : Fin n → Fin 7 := fun u => match part u with | some k => k | none => 0
      have hpf_eq : ∀ u ∈ S, part u = some (pf u) := fun u hu => by
        rcases Option.isSome_iff_exists.mp (hgood u hu) with ⟨k, hk⟩; simp [pf, hk]
      have hpf_inj : Set.InjOn pf S := fun a ha b hb hab => by
        by_contra hne; exact hrain a ha b hb hne (by rw [hpf_eq a ha, hpf_eq b hb, hab])
      have hcl_pf : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → T.adj u w = P7.adj (pf u) (pf w) := fun u hu w hw huw =>
        hclean u hu w hw (pf u) (pf w) (hpf_eq u hu) (hpf_eq w hw) (fun h => huw (hpf_inj hu hw h))
      rcases (rainbow5_T6_iff T v hvnot hScard pf hpf_inj hcl_pf).mp hSind with ⟨x, hxnot, hxadj⟩
      have hcomp_card : (Finset.univ \ S.image pf).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_image_of_injOn hpf_inj, hScard]
      have hrem1 : ((Finset.univ \ S.image pf).erase x).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnot⟩), hcomp_card]
      rcases Finset.card_eq_one.mp hrem1 with ⟨y, hy⟩
      have hy_mem : y ∈ (Finset.univ \ S.image pf).erase x := by rw [hy]; simp
      have hyx : y ≠ x := (Finset.mem_erase.mp hy_mem).1
      have hynot : y ∉ S.image pf := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hy_mem).2).2
      have himg_eq : S.image pf = (Finset.univ.erase x).erase y := by
        ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hk; exact ⟨fun h => hynot (h ▸ hk), fun h => hxnot (h ▸ hk)⟩
        · rintro ⟨hky, hkx⟩; by_contra hkn
          have hm : k ∈ (Finset.univ \ S.image pf).erase x :=
            Finset.mem_erase.mpr ⟨hkx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkn⟩⟩
          rw [hy, Finset.mem_singleton] at hm; exact hky hm
      by_cases hxr : x = r
      · subst hxr; exfalso
        apply hSnot; refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hSP, ⟨y, hyx, fun k hk => ?_⟩,
          fun e he ⟨h1, h2⟩ => hErr.2 e he h1 h2⟩, fun u hu k hpk => ?_⟩)
        · have hk_in : k ∈ S.image pf := by rw [himg_eq]; exact hk
          rcases Finset.mem_image.mp hk_in with ⟨u, huS, hup⟩
          have hI : S ∩ V k = {u} := by
            ext z; simp only [Finset.mem_inter, V, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨hzS, hzp⟩; exact hpf_inj hzS huS ((Option.some.inj ((hpf_eq z hzS).symm.trans hzp)).trans hup.symm)
            · rintro hz; rw [hz]; exact ⟨huS, hup ▸ hpf_eq u huS⟩
          rw [hI, Finset.card_singleton]
        · have hkeq : k = pf u := Option.some.inj (hpk.symm.trans (hpf_eq u hu))
          rw [hkeq]; exact hxadj u hu
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_erase.mpr ⟨hxr, Finset.mem_univ _⟩,
          Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ _⟩,
            Finset.mem_filter.mpr ⟨hSPU, fun k hk => ?_⟩⟩⟩)
        have hk_in : k ∈ S.image pf := by rw [himg_eq]; exact hk
        rcases Finset.mem_image.mp hk_in with ⟨u, huS, hup⟩
        have hI : S ∩ (V k).filter (fun z => T.adj v z = P7.adj x k) = {u} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_filter, V, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hzS, hzp, _⟩; exact hpf_inj hzS huS ((Option.some.inj ((hpf_eq z hzS).symm.trans hzp)).trans hup.symm)
          · rintro hz; rw [hz]; exact ⟨huS, hup ▸ hpf_eq u huS, hup ▸ hxadj u huS⟩
        rw [hI, Finset.card_singleton]
  -- Deduce `GainR.card ≤ ErrSet.card + ∑_{k≠r} |Clean50_other k| + ∑_{x≠r} ∑_{y≠x} |CleanRain_x x y|`!
  have hGain_le_Loss : GainR.card ≤ ErrSet.card +
      (∑ k ∈ Finset.univ.erase r, (Clean50_other k).card) +
      (∑ x ∈ Finset.univ.erase r, ∑ y ∈ Finset.univ.erase x, (CleanRain_x x y).card) := by
    have hdisj_SG : Disjoint (Same50 ∪ CleanRainR_goodT) GainR := by
      rw [Finset.disjoint_left]; intro S h1 h2
      rcases Finset.mem_sdiff.mp h2 with ⟨hCR, hnotG⟩
      rcases Finset.mem_union.mp h1 with hS50 | hG
      · exact Finset.disjoint_left.mp hdisj_SC hS50 hCR
      · exact hnotG hG
    have hsubR : (Same50 ∪ CleanRainR_goodT) ∪ GainR ⊆ P5.filter (fun S => R.Induces T6P7 (insert v S)) :=
      Finset.union_subset (Finset.union_subset hSame_in_R (Finset.Subset.trans (Finset.filter_subset _ _) hCR_in_R))
        (Finset.Subset.trans Finset.sdiff_subset hCR_in_R)
    have hsubT : Same50 ∪ CleanRainR_goodT ⊆ P5.filter (fun S => T.Induces T6P7 (insert v S)) :=
      Finset.union_subset (fun S hS => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.2⟩) hCRg_in_T
    have hcR := Finset.card_le_card hsubR
    rw [Finset.card_union_of_disjoint hdisj_SG] at hcR
    have hcT := Finset.card_sdiff_add_card_eq_card hsubT
    have hdeg_le' : (P5.filter (fun S => R.Induces T6P7 (insert v S))).card ≤
        (P5.filter (fun S => T.Induces T6P7 (insert v S))).card := by
      convert hdeg_le using 2
    have hG_le_sdiff : GainR.card ≤ ((P5.filter (fun S => T.Induces T6P7 (insert v S))) \ (Same50 ∪ CleanRainR_goodT)).card := by
      omega
    have hcov_card : ((P5.filter (fun S => T.Induces T6P7 (insert v S))) \ (Same50 ∪ CleanRainR_goodT)).card ≤
        ErrSet.card + (∑ k ∈ Finset.univ.erase r, (Clean50_other k).card) +
        (∑ x ∈ Finset.univ.erase r, ∑ y ∈ Finset.univ.erase x, (CleanRain_x x y).card) := by
      have h1 := Finset.card_le_card hT_cover
      have h2 := Finset.card_union_le (ErrSet ∪ (Finset.univ.erase r).biUnion Clean50_other)
        ((Finset.univ.erase r).biUnion fun x => (Finset.univ.erase x).biUnion fun y => CleanRain_x x y)
      have h3 := Finset.card_union_le ErrSet ((Finset.univ.erase r).biUnion Clean50_other)
      have h4 : ((Finset.univ.erase r).biUnion Clean50_other).card ≤ ∑ k ∈ Finset.univ.erase r, (Clean50_other k).card :=
        Finset.card_biUnion_le
      have h5 : ((Finset.univ.erase r).biUnion fun x => (Finset.univ.erase x).biUnion fun y => CleanRain_x x y).card ≤
          ∑ x ∈ Finset.univ.erase r, ∑ y ∈ Finset.univ.erase x, (CleanRain_x x y).card :=
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
      omega
    exact le_trans hG_le_sdiff hcov_card
  -- Lower bound `GainR.card`:
  -- `RainAll_r(y) = {S ∈ P5 | ∀ k ∈ (univ.erase r).erase y, |S ∩ V k| = 1}` are pairwise disjoint over `y ≠ r`,
  -- each has size `∏_{k ≠ r, y} |V k \ {v}|`, minus `goodT` (`≤ ∏ |V k ∩ N_v^{P7(r,k)}|`), minus `Dr` (`≤ 4*E.card*M^3`)!
  have hGainR_lb :
      (7 : ℝ) ^ 5 * (GainR.card : ℝ) ≥
        (4 / 5 : ℝ) * (6 - polyX0 (corner0ToP q)) * (n : ℝ) ^ 5 -
        (7 : ℝ) ^ 5 * (4 * (E.card : ℝ) * (M : ℝ) ^ 3 +
          (if part v = some r ∨ part v = none then 0 else 6 * (n : ℝ) ^ 4)) := by
    let RainAll_r (y : Fin 7) := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S =>
      ∀ k ∈ (Finset.univ.erase r).erase y, (S ∩ (V k).erase v).card = 1
    let RainBad_r (y : Fin 7) := (RainAll_r y).filter fun S =>
      ¬ (∀ k ∈ (Finset.univ.erase r).erase y, (S ∩ ((V k).erase v).filter (fun u => T.adj v u = P7.adj r k)).card = 1)
    let Dr := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S =>
      (∃ y : Fin 7, y ≠ r ∧ ∀ k ∈ (Finset.univ.erase r).erase y, (S ∩ V k).card = 1) ∧
      (∃ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S)
    have hdisj_RB : ∀ y1 ∈ Finset.univ.erase r, ∀ y2 ∈ Finset.univ.erase r, y1 ≠ y2 →
        Disjoint (RainBad_r y1) (RainBad_r y2) := by
      intro y1 hy1 y2 hy2 hne; show Disjoint _ _; rw [Finset.disjoint_left]; intro S h1 h2
      have h1a := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have h2a := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hScard : S.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2
      have hAcard : ((Finset.univ.erase r).erase y1).card = 5 := by
        rw [Finset.card_erase_of_mem hy1, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      have hunion1 : ((Finset.univ.erase r).erase y1).biUnion (fun k => S ∩ (V k).erase v) = S := by
        refine Finset.eq_of_subset_of_card_le (fun z hz => by rcases Finset.mem_biUnion.mp hz with ⟨_, _, h⟩; exact (Finset.mem_inter.mp h).1) ?_
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl fun k hk => h1a k hk, Finset.sum_const, smul_eq_mul, mul_one, hAcard, hScard]
        · intro a _ b _ hab; exact Disjoint.mono (Finset.Subset.trans Finset.inter_subset_right (Finset.erase_subset v _))
            (Finset.Subset.trans Finset.inter_subset_right (Finset.erase_subset v _)) (hV_disj a b hab)
      have hy1_in : y1 ∈ (Finset.univ.erase r).erase y2 := Finset.mem_erase.mpr ⟨hne, hy1⟩
      rcases Finset.card_pos.mp (by rw [h2a y1 hy1_in]; omega) with ⟨z, hz⟩
      rcases Finset.mem_inter.mp hz with ⟨hzS, hzV⟩
      rw [← hunion1] at hzS; rcases Finset.mem_biUnion.mp hzS with ⟨k, hk, hzk⟩
      exact Finset.disjoint_left.mp (hV_disj k y1 (Finset.mem_erase.mp hk).1)
        (Finset.erase_subset v _ (Finset.mem_inter.mp hzk).2) (Finset.erase_subset v _ hzV)
    have hsub_union : ((Finset.univ.erase r).biUnion RainBad_r) \ Dr ⊆ GainR := by
      intro S hS
      rcases Finset.mem_sdiff.mp hS with ⟨hU, hnotDr⟩
      rcases Finset.mem_biUnion.mp hU with ⟨y, hy, hSy⟩
      rcases Finset.mem_filter.mp hSy with ⟨hRA, hnotG⟩
      rcases Finset.mem_filter.mp hRA with ⟨hSPU, hrainE⟩
      have hScard : S.card = 5 := (Finset.mem_powersetCard.mp hSPU).2
      have hAcard : ((Finset.univ.erase r).erase y).card = 5 := by
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      have hunion1 : ((Finset.univ.erase r).erase y).biUnion (fun k => S ∩ (V k).erase v) = S := by
        refine Finset.eq_of_subset_of_card_le (fun z hz => by rcases Finset.mem_biUnion.mp hz with ⟨_, _, h⟩; exact (Finset.mem_inter.mp h).1) ?_
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl fun k hk => hrainE k hk, Finset.sum_const, smul_eq_mul, mul_one, hAcard, hScard]
        · intro a _ b _ hab; exact Disjoint.mono (Finset.Subset.trans Finset.inter_subset_right (Finset.erase_subset v _))
            (Finset.Subset.trans Finset.inter_subset_right (Finset.erase_subset v _)) (hV_disj a b hab)
      have hvnot : v ∉ S := fun hm => by
        rw [← hunion1] at hm; rcases Finset.mem_biUnion.mp hm with ⟨k, _, hzk⟩
        exact (Finset.mem_erase.mp (Finset.mem_inter.mp hzk).2).1 rfl
      have hrainV : ∀ k ∈ (Finset.univ.erase r).erase y, (S ∩ V k).card = 1 := fun k hk => by
        have heq : S ∩ V k = S ∩ (V k).erase v := by
          ext z; simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨hzS, hzV⟩; exact ⟨hzS, fun h => hvnot (h ▸ hzS), hzV⟩
          · rintro ⟨hzS, _, hzV⟩; exact ⟨hzS, hzV⟩
        rw [heq]; exact hrainE k hk
      have hnoE : ∀ e ∈ E, ¬ (e.1 ∈ S ∧ e.2 ∈ S) := fun e he ⟨h1, h2⟩ =>
        hnotDr (Finset.mem_filter.mpr ⟨hSPU, ⟨y, (Finset.mem_erase.mp hy).1, hrainV⟩, e, he, h1, h2⟩)
      have hSP5 : S ∈ P5 := Finset.mem_powersetCard.mpr ⟨fun z hz => Finset.mem_erase.mpr ⟨fun h => hvnot (h ▸ hz), Finset.mem_univ _⟩, hScard⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hSP5, ⟨y, (Finset.mem_erase.mp hy).1, hrainV⟩, hnoE⟩, fun hG => ?_⟩
      have hgoodT := (Finset.mem_filter.mp hG).2
      apply hnotG; intro k hk
      have heq : S ∩ ((V k).erase v).filter (fun u => T.adj v u = P7.adj r k) = S ∩ (V k).erase v := by
        ext z; simp only [Finset.mem_inter, Finset.mem_filter]
        constructor
        · rintro ⟨hzS, hzE, _⟩; exact ⟨hzS, hzE⟩
        · rintro ⟨hzS, hzE⟩
          exact ⟨hzS, hzE, hgoodT z hzS k (Finset.mem_filter.mp (Finset.erase_subset v _ hzE)).2⟩
      rw [heq]; exact hrainE k hk
    -- Bound `Dr.card ≤ 4 * E.card * M^3` via `card_dirty_rainbow5_missing_le`!
    have hDr_le : Dr.card ≤ 4 * E.card * M ^ 3 := by
      refine card_dirty_rainbow5_missing_le part M (fun k => Finset.le_sup (f := fun k => (V k).card) (Finset.mem_univ k)) E ?_ r
      intro e he
      have h2 := ((hE_spec e).mp he).2
      cases h1 : part e.1 <;> cases h2' : part e.2 <;> simp [h1, h2'] at h2
      exact ⟨_, _, rfl, rfl, h2.1⟩
    -- Lower bound `(RainBad_r y).card` for each `y ∈ univ.erase r`!
    have hRB_each : ∀ y ∈ Finset.univ.erase r,
        (7 : ℝ) ^ 5 * ((RainBad_r y).card : ℝ) ≥
          (4 / 5 : ℝ) * (1 - ∏ k ∈ (Finset.univ.erase r).erase y, bitFacR (pOutOf T V v) k (P7.adj r k)) * (n : ℝ) ^ 5 -
          (7 : ℝ) ^ 5 * (if part v = some r ∨ part v = none then 0 else (n : ℝ) ^ 4) := by
      intro y hy
      let S5 := (Finset.univ.erase r).erase y
      have hS5_card : S5.card = 5 := by
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      let RainGood_r := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S =>
        ∀ k ∈ S5, (S ∩ ((V k).erase v).filter (fun u => T.adj v u = P7.adj r k)).card = 1
      have hsubG : RainGood_r ⊆ RainAll_r y := by
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSPU, h1⟩
        refine Finset.mem_filter.mpr ⟨hSPU, fun k hk => ?_⟩
        have hScard : S.card = 5 := (Finset.mem_powersetCard.mp hSPU).2
        have hunion : S5.biUnion (fun j => S ∩ ((V j).erase v).filter (fun u => T.adj v u = P7.adj r j)) = S := by
          refine Finset.eq_of_subset_of_card_le (fun z hz => by rcases Finset.mem_biUnion.mp hz with ⟨_, _, h⟩; exact (Finset.mem_inter.mp h).1) ?_
          rw [Finset.card_biUnion]
          · rw [Finset.sum_congr rfl fun j hj => h1 j hj, Finset.sum_const, smul_eq_mul, mul_one, hS5_card, hScard]
          · intro a _ b _ hab
            exact Disjoint.mono (Finset.Subset.trans Finset.inter_subset_right (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset v _)))
              (Finset.Subset.trans Finset.inter_subset_right (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset v _))) (hV_disj a b hab)
        have heq : S ∩ (V k).erase v = S ∩ ((V k).erase v).filter (fun u => T.adj v u = P7.adj r k) := by
          refine Finset.Subset.antisymm (fun z hz => ?_) (Finset.inter_subset_inter_left (Finset.filter_subset _ _))
          rcases Finset.mem_inter.mp hz with ⟨hzS, hzE⟩
          rw [← hunion] at hzS; rcases Finset.mem_biUnion.mp hzS with ⟨j, hj, hzj⟩
          have hjk : j = k := by
            by_contra hne
            exact Finset.disjoint_left.mp (hV_disj j k hne)
              (Finset.erase_subset v _ (Finset.filter_subset _ _ (Finset.mem_inter.mp hzj).2)) (Finset.erase_subset v _ hzE)
          subst hjk; exact hzj
        rw [heq]; exact h1 k hk
      have hRB_eq : RainBad_r y = RainAll_r y \ RainGood_r := by
        ext S; simp only [RainBad_r, RainAll_r, RainGood_r, Finset.mem_sdiff, Finset.mem_filter]; tauto
      have hdiff_nat := Finset.card_sdiff_add_card_eq_card hsubG
      rw [← hRB_eq] at hdiff_nat
      have hcAll := card_rainbow_finset hS5_card (fun k => (V k).erase v)
        (fun a _ b _ hab => Disjoint.mono (Finset.erase_subset v _) (Finset.erase_subset v _) (hV_disj a b hab))
      have hcGood := card_rainbow_finset hS5_card (fun k => ((V k).erase v).filter (fun u => T.adj v u = P7.adj r k))
        (fun a _ b _ hab => Disjoint.mono (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset v _))
          (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.erase_subset v _)) (hV_disj a b hab))
      have hGood_le : RainGood_r.card ≤ ∏ k ∈ S5, ((V k).filter (fun u => T.adj v u = P7.adj r k)).card := by
        change (((((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S =>
          ∀ k ∈ S5, (S ∩ ((V k).erase v).filter (fun u => T.adj v u = P7.adj r k)).card = 1).card)) ≤ _
        rw [hcGood]
        refine prod_le_prod_nat S5 _ _ fun k _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v _))
      have hAll_ge : (∏ k ∈ S5, (V k).card) ≤ (RainAll_r y).card + (if part v = some r ∨ part v = none then 0 else n ^ 4) := by
        have hpe := prod_erase_vert_ge hS5_card V v (fun a _ b _ hab => hV_disj a b hab)
        change _ ≤ (((((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S =>
          ∀ k ∈ S5, (S ∩ (V k).erase v).card = 1).card)) + _
        rw [hcAll]
        by_cases hv_rn : part v = some r ∨ part v = none
        · have hall : ∀ k ∈ S5, v ∉ V k := fun k hk hm => by
            have hp := (Finset.mem_filter.mp hm).2
            rcases hv_rn with hr | hn'
            · exact (Finset.mem_erase.mp (Finset.erase_subset y _ hk)).1 (Option.some.inj (hp.symm.trans hr))
            · rw [hn'] at hp; cases hp
          simp only [hv_rn, ↓reduceIte]; rw [if_pos hall] at hpe; exact hpe
        · simp only [hv_rn, ↓reduceIte]
          split_ifs at hpe <;> omega
      have hRB_geR : ((RainBad_r y).card : ℝ) ≥
          (∏ k ∈ S5, ((V k).card : ℝ)) * (1 - ∏ k ∈ S5, bitFacR (pOutOf T V v) k (P7.adj r k)) -
          (if part v = some r ∨ part v = none then 0 else (n : ℝ) ^ 4) := by
        have h1 : ((RainBad_r y).card : ℝ) + (RainGood_r.card : ℝ) = ((RainAll_r y).card : ℝ) := by exact_mod_cast hdiff_nat
        have h2 : (∏ k ∈ S5, ((V k).card : ℝ)) ≤ ((RainAll_r y).card : ℝ) +
            (if part v = some r ∨ part v = none then 0 else (n : ℝ) ^ 4) := by
          by_cases hv_rn : part v = some r ∨ part v = none
          · simp only [hv_rn, ↓reduceIte, add_zero] at hAll_ge ⊢
            have h' : ((∏ k ∈ S5, (V k).card : ℕ) : ℝ) ≤ ((RainAll_r y).card : ℝ) := by exact_mod_cast hAll_ge
            rwa [Nat.cast_prod] at h'
          · simp only [hv_rn, ↓reduceIte] at hAll_ge ⊢
            have h' : ((∏ k ∈ S5, (V k).card : ℕ) : ℝ) ≤ ((RainAll_r y).card : ℝ) + (n : ℝ) ^ 4 := by exact_mod_cast hAll_ge
            rwa [Nat.cast_prod] at h'
        have h3 : (RainGood_r.card : ℝ) ≤ (∏ k ∈ S5, ((V k).card : ℝ)) * (∏ k ∈ S5, bitFacR (pOutOf T V v) k (P7.adj r k)) := by
          have hgR : (RainGood_r.card : ℝ) ≤ ∏ k ∈ S5, (((V k).filter (fun u => T.adj v u = P7.adj r k)).card : ℝ) := by
            have := (by exact_mod_cast hGood_le : (RainGood_r.card : ℝ) ≤ ((∏ k ∈ S5, _ : ℕ) : ℝ))
            rwa [Nat.cast_prod] at this
          simp_rw [fun k => card_filter_eq_bitFacR T V v k (hV_pos k) (P7.adj r k)] at hgR
          rw [Finset.prod_mul_distrib, mul_comm] at hgR; exact hgR
        linarith
      have hprod_w : ∏ k ∈ S5, ((V k).card : ℝ) = (∏ k ∈ S5, w k) * (n : ℝ) ^ 5 := by
        have h1 : ∀ k : Fin 7, ((V k).card : ℝ) = w k * (n : ℝ) := fun k => (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, hS5_card]
      have hlb := prod5_distinct_lb (by norm_num : (0 : ℝ) ≤ 1 / 80) hw_nn hbal (Finset.mem_erase.mp hy).1
      have hlb45 : (4 / 5 : ℝ) ≤ 1 - (63 / 4 : ℝ) * (1 / 80 : ℝ) := by norm_num
      have hfac_nn : 0 ≤ 1 - ∏ k ∈ S5, bitFacR (pOutOf T V v) k (P7.adj r k) := by
        have hle1 : ∏ k ∈ S5, bitFacR (pOutOf T V v) k (P7.adj r k) ≤ 1 := by
          calc ∏ k ∈ S5, bitFacR (pOutOf T V v) k (P7.adj r k) ≤ ∏ _k ∈ S5, (1 : ℝ) :=
                prod_le_prod_real S5 _ _ (fun k _ => by have := pOutOf_bounds T V v k; cases P7.adj r k <;> simp [bitFacR] <;> linarith)
                  (fun k _ => by have := pOutOf_bounds T V v k; cases P7.adj r k <;> simp [bitFacR] <;> linarith)
            _ = 1 := by simp
        linarith
      rw [hprod_w] at hRB_geR
      have hn5 : (0 : ℝ) ≤ (n : ℝ) ^ 5 := by positivity
      have h75_ge : (4 / 5 : ℝ) ≤ (7 : ℝ) ^ 5 * ∏ k ∈ S5, w k := le_trans hlb45 hlb
      nlinarith [mul_nonneg hfac_nn hn5]
    -- Sum `hRB_each` over `y ∈ Finset.univ.erase r` (`6` terms) and subtract `Dr.card`!
    have hcard_G_ge : (∑ y ∈ Finset.univ.erase r, (RainBad_r y).card) ≤ GainR.card + Dr.card := by
      have h1 := Finset.card_le_card hsub_union
      have h2 := Finset.card_sdiff_add_card_inter ((Finset.univ.erase r).biUnion RainBad_r) Dr
      have h3 : (((Finset.univ.erase r).biUnion RainBad_r) ∩ Dr).card ≤ Dr.card := Finset.card_le_card Finset.inter_subset_right
      rw [Finset.card_biUnion (fun y1 hy1 y2 hy2 hne => hdisj_RB y1 hy1 y2 hy2 hne)] at h2
      omega
    have hcard_GR : (∑ y ∈ Finset.univ.erase r, ((RainBad_r y).card : ℝ)) ≤ (GainR.card : ℝ) + (Dr.card : ℝ) := by
      exact_mod_cast hcard_G_ge
    have hDrR : (Dr.card : ℝ) ≤ 4 * (E.card : ℝ) * (M : ℝ) ^ 3 := by exact_mod_cast hDr_le
    have hsum_RB := Finset.sum_le_sum hRB_each
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_RB
    have hpx_eq : ∑ y ∈ Finset.univ.erase r,
        ∏ k ∈ (Finset.univ.erase r).erase y, bitFacR (pOutOf T V v) k (P7.adj r k) =
        polyX0 (corner0ToP q) := by
      rw [hcorner_eq, polyX0_p7Shift]
    rw [hpx_eq] at hsum_RB
    split_ifs at hsum_RB ⊢ <;> linarith
  -- Upper bound `∑_{k ≠ r} |Clean50_other k|` by `(1/6) * (∑_{k ≠ 0} (q k)^2) * n^5 / 7^5`!
  have h50_ub : (7 : ℝ) ^ 5 * (∑ k ∈ Finset.univ.erase r, ((Clean50_other k).card : ℝ)) ≤
      (1 / 6 : ℝ) * (∑ k ∈ Finset.univ.erase (0 : Fin 7), (q k) ^ 2) * (n : ℝ) ^ 5 := by
    have himg : (Finset.univ.erase (0 : Fin 7)).image (p7Shift r) = Finset.univ.erase r := by
      ext z; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨k, hk0, rfl⟩; exact fun h => hk0 ((p7Shift r).injective (h.trans (p7Shift_zero r).symm))
      · intro hzr; exact ⟨(p7Shift r).symm z, fun h => hzr (by rw [← (p7Shift r).apply_symm_apply z, h, p7Shift_zero]), (p7Shift r).apply_symm_apply z⟩
    rw [← himg, Finset.sum_image (fun _ _ _ _ h => (p7Shift r).injective h), Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk0 => ?_
    have hkne0 : k ≠ 0 := (Finset.mem_erase.mp hk0).1
    let kr := p7Shift r k
    have hbd := clean50_T6_bound T v ((V kr).erase v) (Finset.notMem_erase v (V kr)) (P7.adj r kr)
    have hbdR : ((Clean50_other kr).card : ℝ) * 12 ≤
        ((((V kr).erase v).filter (fun u => T.adj v u ≠ P7.adj r kr)).card : ℝ) ^ 2 * (((V kr).erase v).card : ℝ) ^ 3 := by
      exact_mod_cast hbd
    have hle1 : ((((V kr).erase v).filter (fun u => T.adj v u ≠ P7.adj r kr)).card : ℝ) ≤
        (((V kr).filter (fun u => T.adj v u ≠ P7.adj r kr)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v _))
    have hle2 : (((V kr).erase v).card : ℝ) ≤ ((V kr).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset v _)
    have hq_eq : (((V kr).filter (fun u => T.adj v u ≠ P7.adj r kr)).card : ℝ) = q k * ((V kr).card : ℝ) := by
      simp only [q, hkne0, ↓reduceIte, kr]
      exact (div_mul_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr (hV_pos kr)))).symm
    have h7w : 7 * ((V kr).card : ℝ) ≤ (87 / 80 : ℝ) * (n : ℝ) := by
      have h1 := (hw_bounds kr).2
      have hmul : w kr * (n : ℝ) = ((V kr).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hn_pos)
      nlinarith
    have h75_le : (7 : ℝ) ^ 5 * ((V kr).card : ℝ) ^ 5 ≤ 2 * (n : ℝ) ^ 5 := by
      have hpow := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (Nat.cast_nonneg _)) h7w 5
      have hnum : (87 / 80 : ℝ) ^ 5 ≤ 2 := by norm_num
      have hn5 : (0 : ℝ) ≤ (n : ℝ) ^ 5 := pow_nonneg (le_of_lt hn_pos) 5
      nlinarith [show (7 * ((V kr).card : ℝ)) ^ 5 = (7 : ℝ) ^ 5 * ((V kr).card : ℝ) ^ 5 by ring,
                 show ((87 / 80 : ℝ) * (n : ℝ)) ^ 5 = (87 / 80 : ℝ) ^ 5 * (n : ℝ) ^ 5 by ring]
    have hsq_le : ((((V kr).erase v).filter (fun u => T.adj v u ≠ P7.adj r kr)).card : ℝ) ^ 2 * (((V kr).erase v).card : ℝ) ^ 3 ≤
        (q k) ^ 2 * ((V kr).card : ℝ) ^ 5 := by
      have hp1 : ((((V kr).erase v).filter (fun u => T.adj v u ≠ P7.adj r kr)).card : ℝ) ^ 2 ≤ (q k * ((V kr).card : ℝ)) ^ 2 := by
        rw [← hq_eq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle1 2
      have hp2 : (((V kr).erase v).card : ℝ) ^ 3 ≤ ((V kr).card : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hle2 3
      calc _ ≤ (q k * ((V kr).card : ℝ)) ^ 2 * ((V kr).card : ℝ) ^ 3 :=
            mul_le_mul hp1 hp2 (pow_nonneg (Nat.cast_nonneg _) 3) (sq_nonneg _)
        _ = (q k) ^ 2 * ((V kr).card : ℝ) ^ 5 := by ring
    have hq2_nn : 0 ≤ (q k) ^ 2 := sq_nonneg _
    nlinarith
  -- Upper bound `∑_{x ≠ r} ∑_{y ≠ x} |CleanRain_x x y|` by `(6/5) * (polyFull - polyX0) * n^5 / 7^5`!
  have hOtherX_ub :
      (7 : ℝ) ^ 5 * (∑ x ∈ Finset.univ.erase r, ∑ y ∈ Finset.univ.erase x, ((CleanRain_x x y).card : ℝ)) ≤
        (6 / 5 : ℝ) * (polyFull (corner0ToP q) - polyX0 (corner0ToP q)) * (n : ℝ) ^ 5 := by
    have heach_xy : ∀ x ∈ Finset.univ.erase r, ∀ y ∈ Finset.univ.erase x,
        (7 : ℝ) ^ 5 * ((CleanRain_x x y).card : ℝ) ≤
          (6 / 5 : ℝ) * (∏ k ∈ (Finset.univ.erase x).erase y, bitFacR (pOutOf T V v) k (P7.adj x k)) * (n : ℝ) ^ 5 := by
      intro x _ y hy
      have hxy : y ≠ x := (Finset.mem_erase.mp hy).1
      let S5 := (Finset.univ.erase x).erase y
      have hS5_card : S5.card = 5 := by
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      have hc := card_rainbow_finset hS5_card (fun k => (V k).filter (fun u => T.adj v u = P7.adj x k))
        (fun a _ b _ hab => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hV_disj a b hab))
      have hcR : ((CleanRain_x x y).card : ℝ) =
          (∏ k ∈ S5, bitFacR (pOutOf T V v) k (P7.adj x k)) * (∏ k ∈ S5, ((V k).card : ℝ)) := by
        change (((((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S =>
          ∀ k ∈ S5, (S ∩ (V k).filter (fun u => T.adj v u = P7.adj x k)).card = 1).card) : ℝ) = _
        rw [hc, Nat.cast_prod]
        simp_rw [fun k => card_filter_eq_bitFacR T V v k (hV_pos k) (P7.adj x k)]
        rw [Finset.prod_mul_distrib]
      have hprod_w : ∏ k ∈ S5, ((V k).card : ℝ) = (∏ k ∈ S5, w k) * (n : ℝ) ^ 5 := by
        have h1 : ∀ k : Fin 7, ((V k).card : ℝ) = w k * (n : ℝ) := fun k => (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, hS5_card]
      have hub := prod5_distinct_ub (by norm_num : (0 : ℝ) ≤ 1 / 80) hw_nn hw_sum hbal hxy
      have hub65 : (1 + (14 / 5 : ℝ) * (1 / 80 : ℝ)) ^ 5 ≤ 6 / 5 := by norm_num
      have hbf_nn : 0 ≤ ∏ k ∈ S5, bitFacR (pOutOf T V v) k (P7.adj x k) :=
        Finset.prod_nonneg fun k _ => by have := pOutOf_bounds T V v k; cases P7.adj x k <;> simp [bitFacR] <;> linarith
      rw [hcR, hprod_w]
      have hmul : (7 : ℝ) ^ 5 * ((∏ k ∈ S5, bitFacR (pOutOf T V v) k (P7.adj x k)) * ((∏ k ∈ S5, w k) * (n : ℝ) ^ 5)) =
          ((7 : ℝ) ^ 5 * ∏ k ∈ S5, w k) * (∏ k ∈ S5, bitFacR (pOutOf T V v) k (P7.adj x k)) * (n : ℝ) ^ 5 := by ring
      rw [hmul]
      have hn5 : (0 : ℝ) ≤ (n : ℝ) ^ 5 := by positivity
      have hle : (7 : ℝ) ^ 5 * ∏ k ∈ S5, w k ≤ 6 / 5 := le_trans hub hub65
      nlinarith [mul_nonneg hbf_nn hn5]
    have hdiff_eq : polyFull (corner0ToP q) - polyX0 (corner0ToP q) =
        ∑ x ∈ Finset.univ.erase r, ∑ y ∈ Finset.univ.erase x,
          ∏ k ∈ (Finset.univ.erase x).erase y, bitFacR (pOutOf T V v) k (P7.adj x k) := by
      rw [hcorner_eq, polyX0_p7Shift]
      have hpf : polyFull (fun k => pOutOf T V v (p7Shift r k)) = polyFull (pOutOf T V v) := by
        simpa using polyFull_symm (pOutOf T V v) (p7Shift r) false (fun a b _ => by simp [p7Shift_adj])
      rw [hpf]
      unfold polyFull
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      ring
    rw [hdiff_eq, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun y hy => heach_xy x hx y hy
  -- Combine `hGain_le_Loss`, `hGainR_lb`, `h50_ub`, `hOtherX_ub`, and `hErrT`!
  have hGL_R : (GainR.card : ℝ) ≤ (ErrSet.card : ℝ) +
      (∑ k ∈ Finset.univ.erase r, ((Clean50_other k).card : ℝ)) +
      (∑ x ∈ Finset.univ.erase r, ∑ y ∈ Finset.univ.erase x, ((CleanRain_x x y).card : ℝ)) := by
    exact_mod_cast hGain_le_Loss
  have h75_GL : (7 : ℝ) ^ 5 * (GainR.card : ℝ) ≤
      (7 : ℝ) ^ 5 * ErrT +
      (7 : ℝ) ^ 5 * (∑ k ∈ Finset.univ.erase r, ((Clean50_other k).card : ℝ)) +
      (7 : ℝ) ^ 5 * (∑ x ∈ Finset.univ.erase r, ∑ y ∈ Finset.univ.erase x, ((CleanRain_x x y).card : ℝ)) := by
    nlinarith
  have hn5_pos : (0 : ℝ) < (n : ℝ) ^ 5 := pow_pos hn_pos 5
  have hscaled : 0 ≤ ((6 / 5 : ℝ) * (polyFull (corner0ToP q) - polyX0 (corner0ToP q)) -
      (4 / 5 : ℝ) * (6 - polyX0 (corner0ToP q)) +
      (1 / 6 : ℝ) * (∑ k ∈ Finset.univ.erase (0 : Fin 7), (q k) ^ 2)) * (n : ℝ) ^ 5 +
      (7 : ℝ) ^ 5 * (ErrT + 4 * (E.card : ℝ) * (M : ℝ) ^ 3 +
        (if part v = some r ∨ part v = none then 0 else 6 * (n : ℝ) ^ 4)) := by
    linarith
  have hdiv : ((6 / 5 : ℝ) * (polyFull (corner0ToP q) - polyX0 (corner0ToP q)) -
      (4 / 5 : ℝ) * (6 - polyX0 (corner0ToP q)) +
      (1 / 6 : ℝ) * (∑ k ∈ Finset.univ.erase (0 : Fin 7), (q k) ^ 2) +
      (7 : ℝ) ^ 5 * (ErrT + 4 * (E.card : ℝ) * (M : ℝ) ^ 3 +
        (if part v = some r ∨ part v = none then 0 else 6 * (n : ℝ) ^ 4)) / (n : ℝ) ^ 5) * (n : ℝ) ^ 5 =
      ((6 / 5 : ℝ) * (polyFull (corner0ToP q) - polyX0 (corner0ToP q)) -
      (4 / 5 : ℝ) * (6 - polyX0 (corner0ToP q)) +
      (1 / 6 : ℝ) * (∑ k ∈ Finset.univ.erase (0 : Fin 7), (q k) ^ 2)) * (n : ℝ) ^ 5 +
      (7 : ℝ) ^ 5 * (ErrT + 4 * (E.card : ℝ) * (M : ℝ) ^ 3 +
        (if part v = some r ∨ part v = none then 0 else 6 * (n : ℝ) ^ 4)) := by
    field_simp [ne_of_gt hn5_pos]
  nlinarith

set_option maxHeartbeats 2400000 in
private lemma stageA_to_clean_P7_blowup {n : ℕ} (hn1 : 1 ≤ n) (T : Tournament n)
    (c : Fin n → Fin 7)
    (hmax : ∀ T' : Tournament n, countT6 T' ≤ countT6 T)
    (hbal_A : ∑ k : Fin 7, (((partFiber c k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ (1 / 80 : ℝ) ^ 2)
    (hwA_bounds : ∀ k : Fin 7, (73 / 560 : ℝ) * (n : ℝ) ≤ ((partFiber c k).card : ℝ) ∧
      ((partFiber c k).card : ℝ) ≤ (87 / 560 : ℝ) * (n : ℝ))
    (hVA_pos : ∀ k : Fin 7, 0 < (partFiber c k).card)
    (hdmax_init : ∀ v : Fin n, ((badNeighOf T c v).card : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ))
    (hdk_init : ∀ v : Fin n, ∀ k : Fin 7, k ≠ c v →
      (((partFiber c k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((partFiber c k).card : ℝ) ≤ 13 / 25)
    (hea_A : (2 * (badEdges T c).card : ℝ) ≤ (1 / 2000 : ℝ) * (n : ℝ) ^ 2) :
    IsCleanP7Blowup T c ∧ ∀ i : Fin 7, (partFiber c i).card < n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let VA (k : Fin 7) : Finset (Fin n) := partFiber c k
  -- Step 4 (7-Step Stage-A Contraction on total partition `A` (`partA := fun u => some (c u)`)):
  -- First prove the single Stage-A contraction step lemma!
  let EA := badEdges T c
  let MA : ℕ := (Finset.univ : Finset (Fin 7)).sup (fun k => (VA k).card)
  have hMA_ge : ∀ k : Fin 7, (VA k).card ≤ MA := fun k => Finset.le_sup (f := fun k => (VA k).card) (Finset.mem_univ k)
  have hMA_leR : (MA : ℝ) ≤ (87 / 560 : ℝ) * (n : ℝ) := by
    rcases Finset.exists_mem_eq_sup Finset.univ ⟨0, Finset.mem_univ 0⟩ (fun k => (VA k).card) with ⟨k, _, hk⟩
    dsimp only [MA]; rw [hk]; exact (hwA_bounds k).2
  have hstageA_step : ∀ (hi slope d_cur : ℝ), 0 < slope →
      (∀ q : Fin 7 → ℝ, (0 ≤ q 0 ∧ q 0 ≤ 1) → (∀ k : Fin 7, k ≠ 0 → 0 ≤ q k ∧ q k ≤ hi) →
        cubeSlopeObj (6 / 5) (4 / 5) (1 / 6) slope q ≤ 0) →
      (∀ v : Fin n, ∀ k : Fin 7, k ≠ c v →
        (((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((VA k).card : ℝ) ≤ hi) →
      (∀ v : Fin n, ((badNeighOf T c v).card : ℝ) ≤ d_cur * (n : ℝ)) →
      let S_new := (16807 * ((43 / 6 : ℝ) * (87 / 560 : ℝ) ^ 3 * (1 / 2000 : ℝ) +
        (1 / 8 : ℝ) * (1 / 2000 : ℝ) ^ 2 + (1 / 4 : ℝ) * (1 / 2000 : ℝ) * d_cur)) / slope
      (∀ v : Fin n, ∀ k : Fin 7, k ≠ c v →
        (((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((VA k).card : ℝ) ≤ S_new) ∧
      (∀ v : Fin n, ((badNeighOf T c v).card : ℝ) ≤ ((87 / 560 : ℝ) * S_new) * (n : ℝ)) := by
    intro hi slope d_cur hslope_pos hcube_box hdk_cur hd_cur S_new
    let Dcur : ℕ := (Finset.univ : Finset (Fin n)).sup (fun u => (badNeighOf T c u).card)
    have hDcur_ge : ∀ u : Fin n, (badNeighOf T c u).card ≤ Dcur := fun u =>
      Finset.le_sup (f := fun u => (badNeighOf T c u).card) (Finset.mem_univ u)
    have hDcur_leR : (Dcur : ℝ) ≤ d_cur * (n : ℝ) := by
      rcases Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hn1⟩, Finset.mem_univ _⟩ (fun u => (badNeighOf T c u).card) with ⟨u, _, hu⟩
      dsimp only [Dcur]; rw [hu]; exact hd_cur u
    -- For ANY `v : Fin n`, prove `∑_{k ≠ c v} d'_k(v) ≤ S_new`!
    have hsum_new : ∀ v : Fin n,
        (∑ k ∈ Finset.univ.erase (c v),
          (((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((VA k).card : ℝ)) ≤ S_new := by
      intro v
      -- Bound `ErrSet` in Stage A (no `B`, split into `k = 1` via `stageA_k1_multiset_bound` and `k ≥ 2` via `card_5subsets_ge2_edges_le`)!
      have hErrA : ((((Finset.univ.erase v).powersetCard 5).filter fun S =>
          T.Induces T6P7 (insert v S) ∧
          ((∃ u ∈ S, (some (c u) : Option (Fin 7)) = none) ∨ (∃ e ∈ EA, e.1 ∈ S ∧ e.2 ∈ S))).card : ℝ) ≤
          (31 / 3 : ℝ) * (EA.card : ℝ) * (MA : ℝ) ^ 3 +
          (1 / 2 : ℝ) * (EA.card : ℝ) ^ 2 * (n : ℝ) +
          (1 / 2 : ℝ) * (EA.card : ℝ) * (Dcur : ℝ) * (n : ℝ) ^ 2 := by
        let Err := ((Finset.univ.erase v).powersetCard 5).filter fun S =>
          T.Induces T6P7 (insert v S) ∧
          ((∃ u ∈ S, (some (c u) : Option (Fin 7)) = none) ∨ (∃ e ∈ EA, e.1 ∈ S ∧ e.2 ∈ S))
        let Err1 := Err.filter fun S => (EA.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).card = 1
        let Err2 := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S =>
          ∃ e1 ∈ EA, ∃ e2 ∈ EA, e1 ≠ e2 ∧ e1.1 ∈ S ∧ e1.2 ∈ S ∧ e2.1 ∈ S ∧ e2.2 ∈ S
        have hcov : Err ⊆ Err1 ∪ Err2 := by
          intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSP, _, hnone | ⟨e, he, h1, h2⟩⟩
          · rcases hnone with ⟨_, _, hc'⟩; cases hc'
          · by_cases hcard1 : (EA.filter (fun e' => e'.1 ∈ S ∧ e'.2 ∈ S)).card = 1
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS, hcard1⟩)
            · have hpos : 0 < (EA.filter (fun e' => e'.1 ∈ S ∧ e'.2 ∈ S)).card :=
                Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, h1, h2⟩⟩
              have hgt1 : 1 < (EA.filter (fun e' => e'.1 ∈ S ∧ e'.2 ∈ S)).card := by omega
              rcases Finset.one_lt_card.mp hgt1 with ⟨e1, he1, e2, he2, hne⟩
              rcases Finset.mem_filter.mp he1 with ⟨he1E, h11, h12⟩
              rcases Finset.mem_filter.mp he2 with ⟨he2E, h21, h22⟩
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hSP).2⟩,
                 e1, he1E, e2, he2E, hne, h11, h12, h21, h22⟩)
        -- Bound `6 * Err1.card ≤ 62 * EA.card * MA^3` via `stageA_k1_multiset_bound`!
        have hErr1_le : 6 * Err1.card ≤ 62 * EA.card * MA ^ 3 := by
          let Good3 (e : Fin n × Fin n) := ((Finset.univ : Finset (Fin n)).powersetCard 3).filter fun T3 =>
            e.1 ∉ T3 ∧ e.2 ∉ T3 ∧ T.Induces T11 (insert e.1 (insert e.2 T3)) ∧
            (∀ x ∈ insert e.1 (insert e.2 T3), ∀ y ∈ insert e.1 (insert e.2 T3),
              c x ≠ c y → ¬ ({x, y} = ({e.1, e.2} : Finset (Fin n))) → T.adj x y = P7.adj (c x) (c y))
          have hsub1 : Err1 ⊆ EA.biUnion fun e => (Good3 e).image fun T3 => insert e.1 (insert e.2 T3) := by
            intro S hS
            rcases Finset.mem_filter.mp hS with ⟨hSE, hcard1⟩
            rcases Finset.mem_filter.mp hSE with ⟨hSP, hSind, _⟩
            rcases Finset.mem_powersetCard.mp hSP with ⟨hSsub, hScard⟩
            have hvnot : v ∉ S := fun hm => (Finset.mem_erase.mp (hSsub hm)).1 rfl
            have hT11 : T.Induces T11 S := by
              have h := induces_T11_of_induces_T6P7_erase T hSind (Finset.mem_insert_self v S)
              rwa [Finset.erase_insert hvnot] at h
            rcases Finset.card_eq_one.mp hcard1 with ⟨e, he_eq⟩
            have he_m : e ∈ EA.filter (fun e' => e'.1 ∈ S ∧ e'.2 ∈ S) := by rw [he_eq]; simp
            rcases Finset.mem_filter.mp he_m with ⟨heE, h1S, h2S⟩
            have h12 : e.1 ≠ e.2 := fun h => by have := (Finset.mem_filter.mp heE).2.1; rw [h] at this; omega
            let T3 := (S.erase e.1).erase e.2
            have h2m : e.2 ∈ S.erase e.1 := Finset.mem_erase.mpr ⟨Ne.symm h12, h2S⟩
            have hrec : insert e.1 (insert e.2 T3) = S := by rw [Finset.insert_erase h2m, Finset.insert_erase h1S]
            have hT3_card : T3.card = 3 := by rw [Finset.card_erase_of_mem h2m, Finset.card_erase_of_mem h1S, hScard]
            refine Finset.mem_biUnion.mpr ⟨e, heE, Finset.mem_image.mpr ⟨T3, Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT3_card⟩,
               fun h => (Finset.mem_erase.mp (Finset.erase_subset e.2 _ h)).1 rfl,
               Finset.notMem_erase e.2 _, hrec.symm ▸ hT11, fun x hx y hy hcxy hnot => ?_⟩, hrec⟩⟩
            rw [hrec] at hx hy
            by_contra hbad
            have hxy : x ≠ y := fun h => hcxy (by rw [h])
            rcases lt_or_gt_of_ne (fun h => hxy (Fin.ext h)) with hlt' | hlt'
            · have hm : (x, y) ∈ EA.filter (fun e' => e'.1 ∈ S ∧ e'.2 ∈ S) :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hcxy, hbad⟩, hx, hy⟩
              rw [he_eq, Finset.mem_singleton] at hm; exact hnot (by rw [← hm])
            · have hm : (y, x) ∈ EA.filter (fun e' => e'.1 ∈ S ∧ e'.2 ∈ S) :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', Ne.symm hcxy, flip_ne_adj T c hcxy hbad⟩, hy, hx⟩
              rw [he_eq, Finset.mem_singleton] at hm; exact hnot (by rw [← hm, Finset.pair_comm])
          calc 6 * Err1.card
              ≤ 6 * ∑ e ∈ EA, ((Good3 e).image fun T3 => insert e.1 (insert e.2 T3)).card :=
                Nat.mul_le_mul_left 6 (le_trans (Finset.card_le_card hsub1) Finset.card_biUnion_le)
            _ ≤ 6 * ∑ e ∈ EA, (Good3 e).card := Nat.mul_le_mul_left 6 (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
            _ = ∑ e ∈ EA, 6 * (Good3 e).card := by rw [Finset.mul_sum]
            _ ≤ ∑ _e ∈ EA, 62 * MA ^ 3 := by
                refine Finset.sum_le_sum fun e he => ?_
                rcases (Finset.mem_filter.mp he).2 with ⟨_, hp_ne, hbad⟩
                have h := stageA_k1_multiset_bound T c MA hMA_ge hp_ne hbad
                dsimp only at h; convert h
            _ = 62 * EA.card * MA ^ 3 := by rw [Finset.sum_const, smul_eq_mul]; ring
        -- Bound `4 * Err2.card ≤ 2 * EA.card^2 * n + 2 * EA.card * Dcur * n^2` via `card_5subsets_ge2_edges_le`!
        have hErr2_le : 4 * Err2.card ≤ 2 * EA.card ^ 2 * n + 2 * EA.card * Dcur * n ^ 2 := by
          have h := card_5subsets_ge2_edges_le EA Dcur (fun e he => (Finset.mem_filter.mp he).2.1)
            (fun u => by rw [card_badEdges_incident_eq]; exact hDcur_ge u)
          dsimp only at h; convert h
        have hE_nat : Err.card ≤ Err1.card + Err2.card := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
        have hER : (Err.card : ℝ) ≤ (Err1.card : ℝ) + (Err2.card : ℝ) := by exact_mod_cast hE_nat
        have h1R : 6 * (Err1.card : ℝ) ≤ 62 * (EA.card : ℝ) * (MA : ℝ) ^ 3 := by exact_mod_cast hErr1_le
        have h2R : 4 * (Err2.card : ℝ) ≤ 2 * (EA.card : ℝ) ^ 2 * (n : ℝ) + 2 * (EA.card : ℝ) * (Dcur : ℝ) * (n : ℝ) ^ 2 := by
          exact_mod_cast hErr2_le
        linarith
      have hEA_spec : ∀ e : Fin n × Fin n, e ∈ EA ↔
          e.1.val < e.2.val ∧ match (some (c e.1) : Option (Fin 7)), (some (c e.2) : Option (Fin 7)) with
          | some a, some b => a ≠ b ∧ T.adj e.1 e.2 ≠ P7.adj a b | _, _ => false := fun e => by simp [EA, badEdges]
      have hbalA' : ∑ k : Fin 7, (((Finset.univ.filter (fun u : Fin n => (some (c u) : Option (Fin 7)) = some k)).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := by
        simpa [VA, partFiber] using hbal_A
      have hmaster := reorient_master_ineq hn1 T (fun u => some (c u)) v (c v) (hmax _) hbalA' EA hEA_spec _ hErrA
      dsimp only at hmaster
      -- Notice `if some (c v) = some (c v) ∨ ... then 0 else ...` simplifies to `0`!!
      rw [if_pos (Or.inl rfl), add_zero] at hmaster
      let q : Fin 7 → ℝ := fun k =>
        if k = 0 then pOutOf T VA v (c v)
        else (((VA (p7Shift (c v) k)).filter (fun u => T.adj v u ≠ P7.adj (c v) (p7Shift (c v) k))).card : ℝ) /
          ((VA (p7Shift (c v) k)).card : ℝ)
      have hq_eq : (fun k : Fin 7 =>
          if k = 0 then pOutOf T (fun j => Finset.univ.filter (fun u => (some (c u) : Option (Fin 7)) = some j)) v (c v)
          else (((Finset.univ.filter (fun u => (some (c u) : Option (Fin 7)) = some (p7Shift (c v) k))).filter
            (fun u => T.adj v u ≠ P7.adj (c v) (p7Shift (c v) k))).card : ℝ) /
            ((Finset.univ.filter (fun u => (some (c u) : Option (Fin 7)) = some (p7Shift (c v) k))).card : ℝ)) = q := by
        funext k; simp [q, VA, partFiber]
      have hq_sq : (∑ k ∈ Finset.univ.erase (0 : Fin 7),
          (if k = 0 then pOutOf T (fun j => Finset.univ.filter (fun u => (some (c u) : Option (Fin 7)) = some j)) v (c v)
           else (((Finset.univ.filter (fun u => (some (c u) : Option (Fin 7)) = some (p7Shift (c v) k))).filter
             (fun u => T.adj v u ≠ P7.adj (c v) (p7Shift (c v) k))).card : ℝ) /
             ((Finset.univ.filter (fun u => (some (c u) : Option (Fin 7)) = some (p7Shift (c v) k))).card : ℝ)) ^ 2) =
          ∑ k ∈ Finset.univ.erase (0 : Fin 7), (q k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => by rw [← congr_fun hq_eq k]
      have hMA_eq : (Finset.univ : Finset (Fin 7)).sup
          (fun k => (Finset.univ.filter (fun u => (some (c u) : Option (Fin 7)) = some k)).card) = MA := by
        simp [MA, VA, partFiber]
      rw [hq_eq, hq_sq, hMA_eq] at hmaster
      have hbox := hcube_box q (by simpa [q] using pOutOf_bounds T VA v (c v)) (fun k hk0 => by
        simp only [q, hk0, ↓reduceIte]
        have hne : p7Shift (c v) k ≠ c v := fun h => hk0 ((p7Shift (c v)).injective (h.trans (p7Shift_zero (c v)).symm))
        exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), hdk_cur v (p7Shift (c v) k) hne⟩)
      unfold cubeSlopeObj at hbox
      -- Bound the error term by `S_new * slope`!
      have hEA_ub : (EA.card : ℝ) ≤ (1 / 4000 : ℝ) * (n : ℝ) ^ 2 := by linarith
      have hMA3_ub : (MA : ℝ) ^ 3 ≤ ((87 / 560 : ℝ) * (n : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg MA) hMA_leR 3
      have herr_num :
          ((31 / 3 : ℝ) * (EA.card : ℝ) * (MA : ℝ) ^ 3 + (1 / 2 : ℝ) * (EA.card : ℝ) ^ 2 * (n : ℝ) +
           (1 / 2 : ℝ) * (EA.card : ℝ) * (Dcur : ℝ) * (n : ℝ) ^ 2 + 4 * (EA.card : ℝ) * (MA : ℝ) ^ 3) ≤
          ((43 / 6 : ℝ) * (87 / 560 : ℝ) ^ 3 * (1 / 2000 : ℝ) + (1 / 8 : ℝ) * (1 / 2000 : ℝ) ^ 2 +
           (1 / 4 : ℝ) * (1 / 2000 : ℝ) * d_cur) * (n : ℝ) ^ 5 := by
        have h1 : (43 / 3 : ℝ) * (EA.card : ℝ) * (MA : ℝ) ^ 3 ≤
            (43 / 3 : ℝ) * ((1 / 4000 : ℝ) * (n : ℝ) ^ 2) * ((87 / 560 : ℝ) * (n : ℝ)) ^ 3 := by gcongr
        have h2 : (1 / 2 : ℝ) * (EA.card : ℝ) ^ 2 * (n : ℝ) ≤
            (1 / 2 : ℝ) * ((1 / 4000 : ℝ) * (n : ℝ) ^ 2) ^ 2 * (n : ℝ) := by gcongr
        have h3 : (1 / 2 : ℝ) * (EA.card : ℝ) * (Dcur : ℝ) * (n : ℝ) ^ 2 ≤
            (1 / 2 : ℝ) * ((1 / 4000 : ℝ) * (n : ℝ) ^ 2) * (d_cur * (n : ℝ)) * (n : ℝ) ^ 2 := by gcongr
        linarith [show (43 / 3 : ℝ) * ((1 / 4000 : ℝ) * (n : ℝ) ^ 2) * ((87 / 560 : ℝ) * (n : ℝ)) ^ 3 =
            (43 / 6 : ℝ) * (87 / 560 : ℝ) ^ 3 * (1 / 2000 : ℝ) * (n : ℝ) ^ 5 by ring,
          show (1 / 2 : ℝ) * ((1 / 4000 : ℝ) * (n : ℝ) ^ 2) ^ 2 * (n : ℝ) =
            (1 / 8 : ℝ) * (1 / 2000 : ℝ) ^ 2 * (n : ℝ) ^ 5 by ring,
          show (1 / 2 : ℝ) * ((1 / 4000 : ℝ) * (n : ℝ) ^ 2) * (d_cur * (n : ℝ)) * (n : ℝ) ^ 2 =
            (1 / 4 : ℝ) * (1 / 2000 : ℝ) * d_cur * (n : ℝ) ^ 5 by ring]
      have hn5_pos : (0 : ℝ) < (n : ℝ) ^ 5 := pow_pos hn_pos 5
      have hdiv_le : (7 : ℝ) ^ 5 * ((31 / 3 : ℝ) * (EA.card : ℝ) * (MA : ℝ) ^ 3 +
          (1 / 2 : ℝ) * (EA.card : ℝ) ^ 2 * (n : ℝ) +
          (1 / 2 : ℝ) * (EA.card : ℝ) * (Dcur : ℝ) * (n : ℝ) ^ 2 +
          4 * (EA.card : ℝ) * (MA : ℝ) ^ 3) / (n : ℝ) ^ 5 ≤ slope * S_new := by
        have hS : slope * S_new = 16807 * ((43 / 6 : ℝ) * (87 / 560 : ℝ) ^ 3 * (1 / 2000 : ℝ) +
            (1 / 8 : ℝ) * (1 / 2000 : ℝ) ^ 2 + (1 / 4 : ℝ) * (1 / 2000 : ℝ) * d_cur) := by
          dsimp [S_new]; exact mul_div_cancel₀ _ (ne_of_gt hslope_pos)
        rw [hS, div_le_iff₀ hn5_pos]
        have h75 : (7 : ℝ) ^ 5 = 16807 := by norm_num
        nlinarith
      have hsum_q : ∑ k ∈ Finset.univ.erase (0 : Fin 7), q k =
          ∑ k ∈ Finset.univ.erase (c v),
            (((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((VA k).card : ℝ) := by
        have himg : (Finset.univ.erase (0 : Fin 7)).image (p7Shift (c v)) = Finset.univ.erase (c v) := by
          ext z; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨k, hk0, rfl⟩; exact fun h => hk0 ((p7Shift (c v)).injective (h.trans (p7Shift_zero (c v)).symm))
          · intro hzr; exact ⟨(p7Shift (c v)).symm z, fun h => hzr (by rw [← (p7Shift (c v)).apply_symm_apply z, h, p7Shift_zero]), (p7Shift (c v)).apply_symm_apply z⟩
        rw [← himg, Finset.sum_image (fun _ _ _ _ h => (p7Shift (c v)).injective h)]
        refine Finset.sum_congr rfl fun k hk => by simp [q, (Finset.mem_erase.mp hk).1]
      have hmul_le : slope * ∑ k ∈ Finset.univ.erase (c v),
          (((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((VA k).card : ℝ) ≤ slope * S_new := by
        rw [← hsum_q]; linarith
      exact le_of_mul_le_mul_left hmul_le hslope_pos
    refine ⟨fun v k hkr => ?_, fun v => ?_⟩
    · exact le_trans (Finset.single_le_sum
        (f := fun j : Fin 7 => (((VA j).filter (fun u => T.adj v u ≠ P7.adj (c v) j)).card : ℝ) / ((VA j).card : ℝ))
        (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ _⟩)) (hsum_new v)
    · -- `|badNeighOf T c v| = ∑_{k ≠ c v} |VA k ∩ bad(v)| ≤ (87/560)*n * ∑_{k ≠ c v} d'_k(v) ≤ (87/560)*S_new*n`!
      have hbn_eq : (badNeighOf T c v).card = ∑ k ∈ Finset.univ.erase (c v),
          ((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card := by
        have hdisj : ∀ a ∈ Finset.univ.erase (c v), ∀ b ∈ Finset.univ.erase (c v), a ≠ b →
            Disjoint ((VA a).filter (fun u => T.adj v u ≠ P7.adj (c v) a))
                     ((VA b).filter (fun u => T.adj v u ≠ P7.adj (c v) b)) := fun a _ b _ hab => by
          rw [Finset.disjoint_left]; intro u h1 h2
          have ca := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have cb := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          exact hab (ca.symm.trans cb)
        rw [← Finset.card_biUnion hdisj]
        congr 1; ext u; simp only [badNeighOf, VA, partFiber, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        constructor
        · rintro ⟨hcu, hadj⟩; exact ⟨c u, Ne.symm hcu, rfl, hadj⟩
        · rintro ⟨k, hk, rfl, hadj⟩; exact ⟨Ne.symm hk, hadj⟩
      rw [hbn_eq, Nat.cast_sum]
      have hpt : ∀ k ∈ Finset.univ.erase (c v),
          (((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) ≤
            ((87 / 560 : ℝ) * (n : ℝ)) *
              ((((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((VA k).card : ℝ)) := fun k _ => by
        have hposR : (0 : ℝ) < ((VA k).card : ℝ) := Nat.cast_pos.mpr (hVA_pos k)
        calc (((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ)
            = ((VA k).card : ℝ) * ((((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((VA k).card : ℝ)) := by
                rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hposR)]
          _ ≤ ((87 / 560 : ℝ) * (n : ℝ)) * ((((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((VA k).card : ℝ)) :=
                mul_le_mul_of_nonneg_right (hwA_bounds k).2 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      calc ∑ k ∈ Finset.univ.erase (c v), (((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ)
          ≤ ∑ k ∈ Finset.univ.erase (c v), ((87 / 560 : ℝ) * (n : ℝ)) *
              ((((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((VA k).card : ℝ)) := Finset.sum_le_sum hpt
        _ = ((87 / 560 : ℝ) * (n : ℝ)) * ∑ k ∈ Finset.univ.erase (c v),
              ((((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((VA k).card : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ ((87 / 560 : ℝ) * (n : ℝ)) * S_new := mul_le_mul_of_nonneg_left (hsum_new v) (by positivity)
        _ = ((87 / 560 : ℝ) * S_new) * (n : ℝ) := by ring
  -- Execute the 7 contraction steps cleanly!
  have hs1 := hstageA_step (13 / 25) (19 / 20) (1 / 5) (by norm_num) cubeSlope_13_25 hdk_init hdmax_init
  have hd1 : ∀ v : Fin n, ((badNeighOf T c v).card : ℝ) ≤ (11 / 100 : ℝ) * (n : ℝ) := by
    have h : (87 / 560 : ℝ) * ((16807 * ((43 / 6 : ℝ) * (87 / 560 : ℝ) ^ 3 * (1 / 2000 : ℝ) +
      (1 / 8 : ℝ) * (1 / 2000 : ℝ) ^ 2 + (1 / 4 : ℝ) * (1 / 2000 : ℝ) * (1 / 5 : ℝ))) / (19 / 20 : ℝ)) ≤ 11 / 100 := by norm_num
    intro v; exact le_trans (hs1.2 v) (mul_le_mul_of_nonneg_right h (le_of_lt hn_pos))
  have hs2 := hstageA_step (13 / 25) (19 / 20) (11 / 100) (by norm_num) cubeSlope_13_25 hdk_init hd1
  have hd2 : ∀ v : Fin n, ((badNeighOf T c v).card : ℝ) ≤ (8 / 100 : ℝ) * (n : ℝ) := by
    have h : (87 / 560 : ℝ) * ((16807 * ((43 / 6 : ℝ) * (87 / 560 : ℝ) ^ 3 * (1 / 2000 : ℝ) +
      (1 / 8 : ℝ) * (1 / 2000 : ℝ) ^ 2 + (1 / 4 : ℝ) * (1 / 2000 : ℝ) * (11 / 100 : ℝ))) / (19 / 20 : ℝ)) ≤ 8 / 100 := by norm_num
    intro v; exact le_trans (hs2.2 v) (mul_le_mul_of_nonneg_right h (le_of_lt hn_pos))
  have hs3 := hstageA_step (13 / 25) (19 / 20) (8 / 100) (by norm_num) cubeSlope_13_25 hdk_init hd2
  have hdk3 : ∀ v : Fin n, ∀ k : Fin 7, k ≠ c v →
      (((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((VA k).card : ℝ) ≤ 9 / 20 := fun v k hkr =>
    le_trans (hs3.1 v k hkr) (by dsimp only; norm_num)
  have hd3 : ∀ v : Fin n, ((badNeighOf T c v).card : ℝ) ≤ (7 / 100 : ℝ) * (n : ℝ) := by
    have h : (87 / 560 : ℝ) * ((16807 * ((43 / 6 : ℝ) * (87 / 560 : ℝ) ^ 3 * (1 / 2000 : ℝ) +
      (1 / 8 : ℝ) * (1 / 2000 : ℝ) ^ 2 + (1 / 4 : ℝ) * (1 / 2000 : ℝ) * (8 / 100 : ℝ))) / (19 / 20 : ℝ)) ≤ 7 / 100 := by norm_num
    intro v; exact le_trans (hs3.2 v) (mul_le_mul_of_nonneg_right h (le_of_lt hn_pos))
  have hs4 := hstageA_step (9 / 20) (23 / 20) (7 / 100) (by norm_num) cubeSlope_9_20 hdk3 hd3
  have hdk4 : ∀ v : Fin n, ∀ k : Fin 7, k ≠ c v →
      (((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((VA k).card : ℝ) ≤ 1 / 3 := fun v k hkr =>
    le_trans (hs4.1 v k hkr) (by dsimp only; norm_num)
  have hd4 : ∀ v : Fin n, ((badNeighOf T c v).card : ℝ) ≤ (52 / 1000 : ℝ) * (n : ℝ) := by
    have h : (87 / 560 : ℝ) * ((16807 * ((43 / 6 : ℝ) * (87 / 560 : ℝ) ^ 3 * (1 / 2000 : ℝ) +
      (1 / 8 : ℝ) * (1 / 2000 : ℝ) ^ 2 + (1 / 4 : ℝ) * (1 / 2000 : ℝ) * (7 / 100 : ℝ))) / (23 / 20 : ℝ)) ≤ 52 / 1000 := by norm_num
    intro v; exact le_trans (hs4.2 v) (mul_le_mul_of_nonneg_right h (le_of_lt hn_pos))
  have hs5 := hstageA_step (1 / 3) (8 / 5) (52 / 1000) (by norm_num) cubeSlope_1_3 hdk4 hd4
  have hdk5 : ∀ v : Fin n, ∀ k : Fin 7, k ≠ c v →
      (((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((VA k).card : ℝ) ≤ 1 / 4 := fun v k hkr =>
    le_trans (hs5.1 v k hkr) (by dsimp only; norm_num)
  have hd5 : ∀ v : Fin n, ((badNeighOf T c v).card : ℝ) ≤ (35 / 1000 : ℝ) * (n : ℝ) := by
    have h : (87 / 560 : ℝ) * ((16807 * ((43 / 6 : ℝ) * (87 / 560 : ℝ) ^ 3 * (1 / 2000 : ℝ) +
      (1 / 8 : ℝ) * (1 / 2000 : ℝ) ^ 2 + (1 / 4 : ℝ) * (1 / 2000 : ℝ) * (52 / 1000 : ℝ))) / (8 / 5 : ℝ)) ≤ 35 / 1000 := by norm_num
    intro v; exact le_trans (hs5.2 v) (mul_le_mul_of_nonneg_right h (le_of_lt hn_pos))
  have hs6 := hstageA_step (1 / 4) 2 (35 / 1000) (by norm_num) cubeSlope_1_4 hdk5 hd5
  have hdk6 : ∀ v : Fin n, ∀ k : Fin 7, k ≠ c v →
      (((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((VA k).card : ℝ) ≤ 3 / 20 := fun v k hkr =>
    le_trans (hs6.1 v k hkr) (by dsimp only; norm_num)
  have hd6 : ∀ v : Fin n, ((badNeighOf T c v).card : ℝ) ≤ (25 / 1000 : ℝ) * (n : ℝ) := by
    have h : (87 / 560 : ℝ) * ((16807 * ((43 / 6 : ℝ) * (87 / 560 : ℝ) ^ 3 * (1 / 2000 : ℝ) +
      (1 / 8 : ℝ) * (1 / 2000 : ℝ) ^ 2 + (1 / 4 : ℝ) * (1 / 2000 : ℝ) * (35 / 1000 : ℝ))) / (2 : ℝ)) ≤ 25 / 1000 := by norm_num
    intro v; exact le_trans (hs6.2 v) (mul_le_mul_of_nonneg_right h (le_of_lt hn_pos))
  have hs7 := hstageA_step (3 / 20) (27 / 10) (25 / 1000) (by norm_num) cubeSlope_3_20 hdk6 hd6
  have hd_final : ∀ v : Fin n, ((badNeighOf T c v).card : ℝ) ≤ (1 / 60 : ℝ) * (n : ℝ) := by
    have h : (87 / 560 : ℝ) * ((16807 * ((43 / 6 : ℝ) * (87 / 560 : ℝ) ^ 3 * (1 / 2000 : ℝ) +
      (1 / 8 : ℝ) * (1 / 2000 : ℝ) ^ 2 + (1 / 4 : ℝ) * (1 / 2000 : ℝ) * (25 / 1000 : ℝ))) / (27 / 10 : ℝ)) ≤ 1 / 60 := by norm_num
    intro v; exact le_trans (hs7.2 v) (mul_le_mul_of_nonneg_right h (le_of_lt hn_pos))
  -- Step 5 (Stage-B Simultaneous Flip Closure): `(badEdges T c).card = 0`!
  have hE_zero : (badEdges T c).card = 0 := by
    by_contra hne
    have hEpos : 0 < (badEdges T c).card := Nat.pos_of_ne_zero hne
    have hlt := simFlip_countT6_strict_increase hn1 T c hEpos hbal_A hea_A hd_final
    have hle := hmax (cleanBlowupOf T c)
    omega
  -- Conclude `IsCleanP7Blowup T c` and `∀ i, (partFiber c i).card < n`!
  refine ⟨?_, ?_⟩
  · intro u v huv
    by_contra hne
    have huv_ne : u ≠ v := fun h => huv (by rw [h])
    rcases lt_or_gt_of_ne (fun h => huv_ne (Fin.ext h)) with hlt | hlt
    · have hm : (u, v) ∈ badEdges T c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, huv, hne⟩
      have hpos := Finset.card_pos.mpr ⟨(u, v), hm⟩; omega
    · have hm : (v, u) ∈ badEdges T c :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, Ne.symm huv, flip_ne_adj T c huv hne⟩
      have hpos := Finset.card_pos.mpr ⟨(v, u), hm⟩; omega
  · intro i
    have hltR : ((VA i).card : ℝ) < (n : ℝ) := by linarith [(hwA_bounds i).2]
    exact_mod_cast hltR


/-! ## Section 3: Main Cleaning Theorem (`extremal_is_clean_P7_blowup`) -/

set_option maxHeartbeats 4000000 in
/-- **Main Quantitative Stability-to-Exact Cleaning Theorem for `T₆(P₇)`**:
For every `n ≥ N0_flag` (`10^15`), any extremal tournament `T` on `Fin n` satisfying
`n^6 + 24 * N0_flag * n^5 < 16806 * countT6 T` and `∀ v, 6 * n^5 < 16806 * degT6 T v`
is a clean `P₇` blow-up `part : Fin n → Fin 7` with every part fiber strictly smaller than `n`! -/
theorem extremal_is_clean_P7_blowup {n : ℕ} (hn : FlagCert.N0_flag ≤ n) (T : Tournament n)
    (hmax : ∀ T' : Tournament n, countT6 T' ≤ countT6 T)
    (hgt : n ^ 6 + 24 * FlagCert.N0_flag * n ^ 5 < 16806 * countT6 T)
    (hdeg : ∀ v : Fin n, 6 * n ^ 5 < 16806 * degT6 T v) :
    ∃ part : Fin n → Fin 7, IsCleanP7Blowup T part ∧ ∀ i : Fin 7, (partFiber part i).card < n := by
  have hn1 : 1 ≤ n := le_trans (by unfold N0_flag; norm_num) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_big : (1000000000000000 : ℝ) ≤ (n : ℝ) := by
    have : (1000000000000000 : ℕ) ≤ n := by unfold N0_flag at hn; norm_num at hn; exact hn
    exact_mod_cast this
  -- Step 0: Invoke Order-7 Flag-Algebra Stability (`exists_stable_T11_seed`)!
  have hdens : 120 * Nat.choose n 6 ≤ 2801 * countT6 T := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 6
    have hle := Nat.descFactorial_le_pow n 6
    have hf : Nat.factorial 6 = 720 := by decide
    rw [hf] at hdesc
    omega
  rcases exists_stable_T11_seed hn T hdens with ⟨P, hstab⟩
  have hstabR : 20 * (P.epsB : ℝ) + 120 * (P.epsE : ℝ) + 200 * (P.bal : ℝ) ≤ 1 / 40 := by
    have h : ((20 * P.epsB + 120 * P.epsE + 200 * P.bal : ℚ) : ℝ) ≤ ((1 / 40 : ℚ) : ℝ) := by exact_mod_cast hstab
    push_cast at h; exact h
  have heb_eq_top : (P.badSet.card : ℝ) = (P.epsB : ℝ) * (n : ℝ) := by
    unfold PartitionStats.epsB; push_cast; exact (div_mul_cancel₀ _ (ne_of_gt hn_pos)).symm
  have hea_eq_top : (P.badCrossOrdered : ℝ) = (P.epsE : ℝ) * (n : ℝ) ^ 2 := by
    unfold PartitionStats.epsE; push_cast; exact (div_mul_cancel₀ _ (ne_of_gt (pow_pos hn_pos 2))).symm
  have heb_nn : (0 : ℝ) ≤ (P.epsB : ℝ) := by unfold PartitionStats.epsB; positivity
  have hea_nn : (0 : ℝ) ≤ (P.epsE : ℝ) := by unfold PartitionStats.epsE; positivity
  have hbal_nn : (0 : ℝ) ≤ (P.bal : ℝ) := by
    unfold PartitionStats.bal; push_cast; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have heb_le : (P.epsB : ℝ) ≤ 1 / 800 := by linarith
  have hea_le : (P.epsE : ℝ) ≤ 1 / 4800 := by linarith
  have hbal_le : (P.bal : ℝ) ≤ (1 / 89 : ℝ) ^ 2 := by
    have : (P.bal : ℝ) ≤ 1 / 8000 := by linarith
    have : (1 / 8000 : ℝ) ≤ (1 / 89 : ℝ) ^ 2 := by norm_num
    linarith
  let V (k : Fin 7) := P.goodFiber k
  have hV_disj : ∀ a b : Fin 7, a ≠ b → Disjoint (V a) (V b) := fun a b hab => by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact hab (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  have hwP_bounds : ∀ k : Fin 7, (1 / 7 - 1 / 89 : ℝ) * (n : ℝ) ≤ ((V k).card : ℝ) ∧
      ((V k).card : ℝ) ≤ (1 / 7 + 1 / 89 : ℝ) * (n : ℝ) := fun k => by
    have hsq : (((V k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ (1 / 89 : ℝ) ^ 2 := by
      have heq : (P.bal : ℝ) = ∑ j : Fin 7, (((V j).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 := by
        unfold PartitionStats.bal; push_cast
        refine Finset.sum_congr rfl fun j _ => ?_; simp [PartitionStats.w, V]
      rw [heq] at hbal_le
      exact le_trans (Finset.single_le_sum (f := fun j : Fin 7 => (((V j).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)) hbal_le
    have habs : -(1 / 89 : ℝ) ≤ ((V k).card : ℝ) / (n : ℝ) - 1 / 7 ∧
        ((V k).card : ℝ) / (n : ℝ) - 1 / 7 ≤ 1 / 89 := by
      constructor <;> nlinarith [sq_nonneg (((V k).card : ℝ) / (n : ℝ) - 1 / 7 + 1 / 89),
                                 sq_nonneg (((V k).card : ℝ) / (n : ℝ) - 1 / 7 - 1 / 89)]
    have hmul : (((V k).card : ℝ) / (n : ℝ)) * (n : ℝ) = ((V k).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hn_pos)
    constructor <;> nlinarith
  have hV_pos : ∀ k : Fin 7, 0 < (V k).card := fun k => by
    have : (0 : ℝ) < ((V k).card : ℝ) := by linarith [(hwP_bounds k).1]
    exact Nat.cast_pos.mp this
  -- Step 1 (Pass-1): Every vertex `v ∈ Fin n` lies in a `P₇`-corner half-cube `[0, 1/2]^6`!
  have hex_corner : ∀ v : Fin n, ∃ r : Fin 7, ∀ k : Fin 7, k ≠ r →
      (((V k).filter (fun u => T.adj v u ≠ P7.adj r k)).card : ℝ) / ((V k).card : ℝ) ≤ 1 / 2 := by
    intro v
    by_contra hnone
    have hnot : ¬ ∃ r : Fin 7, ∀ k : Fin 7, k ≠ r →
        (P7.adj r k = true → 1 / 2 ≤ pOutOf T V v k) ∧ (P7.adj r k = false → pOutOf T V v k ≤ 1 / 2) := by
      rintro ⟨r, hr⟩; apply hnone; refine ⟨r, fun k hkr => ?_⟩
      have hposR : (0 : ℝ) < ((V k).card : ℝ) := Nat.cast_pos.mpr (hV_pos k)
      have hdisjF : Disjoint ((V k).filter (fun u => T.adj v u = true))
          ((V k).filter (fun u => T.adj v u = false)) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; rw [a1] at a2; simp at a2
      have hunionF : (V k).filter (fun u => T.adj v u = true) ∪ (V k).filter (fun u => T.adj v u = false) = V k := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; cases ha : T.adj v u <;> [exact Or.inr ⟨h, rfl⟩; exact Or.inl ⟨h, rfl⟩]
      have hsumF : (((V k).filter (fun u => T.adj v u = true)).card : ℝ) +
          (((V k).filter (fun u => T.adj v u = false)).card : ℝ) = ((V k).card : ℝ) := by
        exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisjF, hunionF])
      cases hdir : P7.adj r k
      · have hle := (hr k hkr).2 hdir
        have hfeq : (V k).filter (fun u => T.adj v u ≠ false) = (V k).filter (fun u => T.adj v u = true) := by
          ext u; simp only [Finset.mem_filter]; cases T.adj v u <;> simp
        simpa [hfeq, pOutOf] using hle
      · have hge := (hr k hkr).1 hdir
        have hfeq : (V k).filter (fun u => T.adj v u ≠ true) = (V k).filter (fun u => T.adj v u = false) := by
          ext u; simp only [Finset.mem_filter]; cases T.adj v u <;> simp
        rw [hfeq]; unfold pOutOf at hge; rw [div_le_iff₀ hposR]; rw [le_div_iff₀ hposR] at hge; linarith
    have hpf_le : polyFull (pOutOf T V v) ≤ 7 / 2 :=
      nonP7_halfCube_le (pOutOf T V v) (fun j => pOutOf_bounds T V v j) hnot
    have hub := degT6_pass1_ub hn1 T P hbal_le v
    have hdegR : 6 * (n : ℝ) ^ 5 < 16806 * (degT6 T v : ℝ) := by exact_mod_cast hdeg v
    have h75 : (7 : ℝ) ^ 5 = 16807 := by norm_num
    have hn5 : (0 : ℝ) < (n : ℝ) ^ 5 := pow_pos hn_pos 5
    have hnum : (6 / 5 : ℝ) * (7 / 2 : ℝ) + (7 / 120 : ℝ) * (87 / 80 : ℝ) ^ 5 +
        (16807 / 24 : ℝ) * (1 / 800 : ℝ) + (16807 / 12 : ℝ) * (1 / 4800 : ℝ) < 6 := by norm_num
    nlinarith
  -- Choose `c : Fin n → Fin 7` from `hex_corner`!
  let c : Fin n → Fin 7 := fun v => (hex_corner v).choose
  have hc_half : ∀ v : Fin n, ∀ k : Fin 7, k ≠ c v →
      (((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((V k).card : ℝ) ≤ 1 / 2 :=
    fun v => (hex_corner v).choose_spec
  -- Step 2 (Orig-P Cube `[0, 1/2]`, `slope = 1`): For EVERY `v : Fin n`, `∑_{k ≠ c v} d_k^P(v) ≤ 6 / 5`!
  have hP_sum_d : ∀ v : Fin n,
      (∑ k ∈ Finset.univ.erase (c v),
        (((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((V k).card : ℝ)) ≤ 6 / 5 := by
    intro v
    let EP : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
      uv.1.val < uv.2.val ∧
      match P.part uv.1, P.part uv.2 with
      | some a, some b => a ≠ b ∧ T.adj uv.1 uv.2 ≠ P7.adj a b
      | _, _ => false
    have hEP_spec : ∀ e : Fin n × Fin n, e ∈ EP ↔
        e.1.val < e.2.val ∧ match P.part e.1, P.part e.2 with
        | some a, some b => a ≠ b ∧ T.adj e.1 e.2 ≠ P7.adj a b | _, _ => false := fun e => by
      simp [EP]
    have hEP_card2 : 2 * EP.card = P.badCrossOrdered := by
      let All := (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
        match P.part uv.1, P.part uv.2 with
        | some a, some b => a ≠ b ∧ T.adj uv.1 uv.2 ≠ P7.adj a b | _, _ => false
      let Gt := All.filter fun uv => uv.2.val < uv.1.val
      have hGt_eq : Gt.card = EP.card := by
        refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
        · intro uv huv; rcases Finset.mem_filter.mp huv with ⟨hA, hlt⟩
          have h2 := (Finset.mem_filter.mp hA).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
          cases h1 : P.part uv.1 <;> cases h2' : P.part uv.2 <;> simp [h1, h2'] at h2 ⊢
          rcases h2 with ⟨hne, hneA⟩; refine ⟨Ne.symm hne, ?_⟩
          have huv_ne : uv.1 ≠ uv.2 := fun h => hne (Option.some.inj (h1.symm.trans (h ▸ h2')))
          rw [T.total uv.2 uv.1 (Ne.symm huv_ne), P7.total _ _ (Ne.symm hne)]
          intro heq; exact hneA (by rw [← Bool.not_not (T.adj uv.1 uv.2), heq, Bool.not_not])
        · intro p1 _ p2 _ h; rcases Prod.mk.inj h with ⟨h2, h1⟩; exact Prod.ext h1 h2
        · intro uv huv; rcases (Finset.mem_filter.mp huv).2 with ⟨hlt, h2⟩
          refine ⟨(uv.2, uv.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hlt⟩, rfl⟩
          cases h1 : P.part uv.1 <;> cases h2' : P.part uv.2 <;> simp [h1, h2'] at h2 ⊢
          rcases h2 with ⟨hne, hneA⟩; refine ⟨Ne.symm hne, ?_⟩
          have huv_ne : uv.1 ≠ uv.2 := fun h => hne (Option.some.inj (h1.symm.trans (h ▸ h2')))
          rw [T.total uv.2 uv.1 (Ne.symm huv_ne), P7.total _ _ (Ne.symm hne)]
          intro heq; exact hneA (by rw [← Bool.not_not (T.adj uv.1 uv.2), heq, Bool.not_not])
      have hdisj : Disjoint EP Gt := by
        rw [Finset.disjoint_left]; intro uv h1 h2; have a1 := (Finset.mem_filter.mp h1).2.1; have a2 := (Finset.mem_filter.mp h2).2; omega
      have hunion : EP ∪ Gt = All := by
        ext uv; simp only [EP, Gt, All, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          have hne : uv.1.val ≠ uv.2.val := fun heq => by
            have : uv.1 = uv.2 := Fin.ext heq; rw [this] at h; cases h1 : P.part uv.2 <;> simp [h1] at h
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨hlt, h⟩
          · exact Or.inr ⟨h, hgt⟩
      have hc := Finset.card_union_of_disjoint hdisj
      have hAll : All.card = P.badCrossOrdered := by unfold PartitionStats.badCrossOrdered; congr 1
      rw [hunion, hGt_eq, hAll] at hc; omega
    have hErrT : ((((Finset.univ.erase v).powersetCard 5).filter fun S =>
        T.Induces T6P7 (insert v S) ∧
        ((∃ u ∈ S, P.part u = none) ∨ (∃ e ∈ EP, e.1 ∈ S ∧ e.2 ∈ S))).card : ℝ) ≤
        ((P.epsB : ℝ) / 24 + (P.epsE : ℝ) / 12) * (n : ℝ) ^ 5 := by
      let DB := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S => (S ∩ P.badSet).Nonempty
      let DE := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S => ∃ e ∈ EP, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2
      have hsub : (((Finset.univ.erase v).powersetCard 5).filter fun S =>
          T.Induces T6P7 (insert v S) ∧ ((∃ u ∈ S, P.part u = none) ∨ (∃ e ∈ EP, e.1 ∈ S ∧ e.2 ∈ S))) ⊆ DB ∪ DE := by
        intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSP, _, hB | hE⟩
        · rcases hB with ⟨u, huS, hup⟩
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hSP).2⟩,
             u, Finset.mem_inter.mpr ⟨huS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup⟩⟩⟩)
        · rcases hE with ⟨e, he, h1, h2⟩
          have hne : e.1 ≠ e.2 := fun h => by have := (Finset.mem_filter.mp he).2.1; rw [h] at this; omega
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hSP).2⟩, e, he, h1, h2, hne⟩)
      have hc1 : ((((Finset.univ.erase v).powersetCard 5).filter fun S =>
          T.Induces T6P7 (insert v S) ∧ ((∃ u ∈ S, P.part u = none) ∨ (∃ e ∈ EP, e.1 ∈ S ∧ e.2 ∈ S))).card : ℝ) ≤
          (DB.card : ℝ) + (DE.card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le DB DE)
      have hDB_le : 24 * (DB.card : ℝ) ≤ (P.epsB : ℝ) * (n : ℝ) ^ 5 := by
        have h := (by exact_mod_cast card_5subsets_touching_set P.badSet : 24 * (DB.card : ℝ) ≤ (P.badSet.card : ℝ) * (n : ℝ) ^ 4)
        have heq : (P.badSet.card : ℝ) * (n : ℝ) ^ 4 = (P.epsB : ℝ) * (n : ℝ) ^ 5 := by rw [heb_eq_top]; ring
        linarith
      have hDE_le : 12 * (DE.card : ℝ) ≤ (P.epsE : ℝ) * (n : ℝ) ^ 5 := by
        have h := (by exact_mod_cast card_5subsets_containing_edge EP : 6 * (DE.card : ℝ) ≤ (EP.card : ℝ) * (n : ℝ) ^ 3)
        have h2 : 2 * (EP.card : ℝ) = (P.badCrossOrdered : ℝ) := by exact_mod_cast hEP_card2
        have h2n : 2 * (EP.card : ℝ) * (n : ℝ) ^ 3 = (P.badCrossOrdered : ℝ) * (n : ℝ) ^ 3 := by rw [← h2]
        have heq : (P.badCrossOrdered : ℝ) * (n : ℝ) ^ 3 = (P.epsE : ℝ) * (n : ℝ) ^ 5 := by rw [hea_eq_top]; ring
        linarith
      linarith
    have hbal80 : ∑ k : Fin 7, (((Finset.univ.filter (fun u : Fin n => P.part u = some k)).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := by
      have heq : (P.bal : ℝ) = ∑ k : Fin 7, (((V k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 := by
        unfold PartitionStats.bal; push_cast
        refine Finset.sum_congr rfl fun j _ => ?_; simp [PartitionStats.w, V]
      have h89 : (1 / 89 : ℝ) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := by norm_num
      change ∑ k : Fin 7, (((V k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ (1 / 80 : ℝ) ^ 2
      linarith
    have hmaster := reorient_master_ineq hn1 T P.part v (c v) (hmax _) hbal80 EP hEP_spec
      (((P.epsB : ℝ) / 24 + (P.epsE : ℝ) / 12) * (n : ℝ) ^ 5) hErrT
    let q : Fin 7 → ℝ := fun k =>
      if k = 0 then pOutOf T V v (c v)
      else (((V (p7Shift (c v) k)).filter (fun u => T.adj v u ≠ P7.adj (c v) (p7Shift (c v) k))).card : ℝ) /
        ((V (p7Shift (c v) k)).card : ℝ)
    have hcube := cubeSlope_half q (by simpa [q] using pOutOf_bounds T V v (c v)) (fun k hk0 => by
      simp only [q, hk0, ↓reduceIte]
      have hne : p7Shift (c v) k ≠ c v := fun h => hk0 ((p7Shift (c v)).injective (h.trans (p7Shift_zero (c v)).symm))
      exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), hc_half v (p7Shift (c v) k) hne⟩)
    unfold cubeSlopeObj at hcube
    -- Bound `M ≤ (1/7 + 1/89)*n`, `EP.card ≤ (1/2)*ea*n^2`, and `6*n^4 / n^5 ≤ 6 / 10^15`!
    let M : ℕ := (Finset.univ : Finset (Fin 7)).sup (fun k => (V k).card)
    change 0 ≤ (6 / 5 : ℝ) * (polyFull (corner0ToP q) - polyX0 (corner0ToP q)) -
        (4 / 5 : ℝ) * (6 - polyX0 (corner0ToP q)) +
        (1 / 6 : ℝ) * (∑ k ∈ Finset.univ.erase (0 : Fin 7), (q k) ^ 2) +
        (7 : ℝ) ^ 5 * ((((P.epsB : ℝ) / 24 + (P.epsE : ℝ) / 12) * (n : ℝ) ^ 5) + 4 * (EP.card : ℝ) * (M : ℝ) ^ 3 +
          (if P.part v = some (c v) ∨ P.part v = none then 0 else 6 * (n : ℝ) ^ 4)) / (n : ℝ) ^ 5 at hmaster
    have hM_le : (M : ℝ) ≤ (1 / 7 + 1 / 89 : ℝ) * (n : ℝ) := by
      rcases Finset.exists_mem_eq_sup Finset.univ ⟨0, Finset.mem_univ 0⟩ (fun k => (V k).card) with ⟨k, _, hk⟩
      dsimp only [M]; rw [hk]; exact (hwP_bounds k).2
    have hEP_R : (EP.card : ℝ) = (P.epsE : ℝ) * (n : ℝ) ^ 2 / 2 := by
      have h2 : 2 * (EP.card : ℝ) = (P.badCrossOrdered : ℝ) := by exact_mod_cast hEP_card2
      linarith [hea_eq_top]
    have hM3 : (M : ℝ) ^ 3 ≤ ((1 / 7 + 1 / 89 : ℝ) * (n : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 3
    have hEM3 : 4 * (EP.card : ℝ) * (M : ℝ) ^ 3 ≤ 2 * (P.epsE : ℝ) * (1 / 7 + 1 / 89 : ℝ) ^ 3 * (n : ℝ) ^ 5 := by
      rw [hEP_R]
      have h1 : 4 * ((P.epsE : ℝ) * (n : ℝ) ^ 2 / 2) * (M : ℝ) ^ 3 ≤
          4 * ((P.epsE : ℝ) * (n : ℝ) ^ 2 / 2) * ((1 / 7 + 1 / 89 : ℝ) * (n : ℝ)) ^ 3 := by gcongr
      linarith [show 4 * ((P.epsE : ℝ) * (n : ℝ) ^ 2 / 2) * ((1 / 7 + 1 / 89 : ℝ) * (n : ℝ)) ^ 3 =
        2 * (P.epsE : ℝ) * (1 / 7 + 1 / 89 : ℝ) ^ 3 * (n : ℝ) ^ 5 by ring]
    have hpert : (if P.part v = some (c v) ∨ P.part v = none then (0 : ℝ) else 6 * (n : ℝ) ^ 4) ≤ 6 * (n : ℝ) ^ 4 := by
      split_ifs
      · positivity
      · exact le_refl _
    have h6n : 6 * (n : ℝ) ^ 4 / (n : ℝ) ^ 5 ≤ 6 / 1000000000000000 := by
      have h1 : 6 * (n : ℝ) ^ 4 / (n : ℝ) ^ 5 = 6 / (n : ℝ) := by
        rw [show (n : ℝ) ^ 5 = (n : ℝ) * (n : ℝ) ^ 4 by ring,
            mul_div_mul_right _ _ (ne_of_gt (pow_pos hn_pos 4))]
      rw [h1]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn_big
    have hsum_eq : ∑ k ∈ Finset.univ.erase (0 : Fin 7), q k =
        ∑ k ∈ Finset.univ.erase (c v),
          (((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((V k).card : ℝ) := by
      have himg : (Finset.univ.erase (0 : Fin 7)).image (p7Shift (c v)) = Finset.univ.erase (c v) := by
        ext z; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨k, hk0, rfl⟩; exact fun h => hk0 ((p7Shift (c v)).injective (h.trans (p7Shift_zero (c v)).symm))
        · intro hzr; exact ⟨(p7Shift (c v)).symm z, fun h => hzr (by rw [← (p7Shift (c v)).apply_symm_apply z, h, p7Shift_zero]), (p7Shift (c v)).apply_symm_apply z⟩
      rw [← himg, Finset.sum_image (fun _ _ _ _ h => (p7Shift (c v)).injective h)]
      refine Finset.sum_congr rfl fun k hk => by simp [q, (Finset.mem_erase.mp hk).1]
    have hn5_pos : (0 : ℝ) < (n : ℝ) ^ 5 := pow_pos hn_pos 5
    have hdiv_ub : (7 : ℝ) ^ 5 * ((((P.epsB : ℝ) / 24 + (P.epsE : ℝ) / 12) * (n : ℝ) ^ 5) +
        4 * (EP.card : ℝ) * (M : ℝ) ^ 3 +
        (if P.part v = some (c v) ∨ P.part v = none then 0 else 6 * (n : ℝ) ^ 4)) / (n : ℝ) ^ 5 ≤ 6 / 5 := by
      have h1 : ((((P.epsB : ℝ) / 24 + (P.epsE : ℝ) / 12) * (n : ℝ) ^ 5) + 4 * (EP.card : ℝ) * (M : ℝ) ^ 3 +
          (if P.part v = some (c v) ∨ P.part v = none then 0 else 6 * (n : ℝ) ^ 4)) / (n : ℝ) ^ 5 ≤
          (P.epsB : ℝ) / 24 + (P.epsE : ℝ) / 12 + 2 * (P.epsE : ℝ) * (1 / 7 + 1 / 89 : ℝ) ^ 3 + 6 / 1000000000000000 := by
        rw [add_div, add_div]
        have ha : (((P.epsB : ℝ) / 24 + (P.epsE : ℝ) / 12) * (n : ℝ) ^ 5) / (n : ℝ) ^ 5 = (P.epsB : ℝ) / 24 + (P.epsE : ℝ) / 12 :=
          mul_div_cancel_right₀ _ (ne_of_gt hn5_pos)
        have hb : 4 * (EP.card : ℝ) * (M : ℝ) ^ 3 / (n : ℝ) ^ 5 ≤ 2 * (P.epsE : ℝ) * (1 / 7 + 1 / 89 : ℝ) ^ 3 := by
          rw [div_le_iff₀ hn5_pos]; exact hEM3
        have hc' : (if P.part v = some (c v) ∨ P.part v = none then (0 : ℝ) else 6 * (n : ℝ) ^ 4) / (n : ℝ) ^ 5 ≤ 6 / 1000000000000000 :=
          le_trans (div_le_div_of_nonneg_right hpert (le_of_lt hn5_pos)) h6n
        linarith
      have hnum : (7 : ℝ) ^ 5 * ((1 / 800 : ℝ) / 24 + (1 / 4800 : ℝ) / 12 +
          2 * (1 / 4800 : ℝ) * (1 / 7 + 1 / 89 : ℝ) ^ 3 + 6 / 1000000000000000) ≤ 6 / 5 := by norm_num
      have hmono : (P.epsB : ℝ) / 24 + (P.epsE : ℝ) / 12 + 2 * (P.epsE : ℝ) * (1 / 7 + 1 / 89 : ℝ) ^ 3 ≤
          (1 / 800 : ℝ) / 24 + (1 / 4800 : ℝ) / 12 + 2 * (1 / 4800 : ℝ) * (1 / 7 + 1 / 89 : ℝ) ^ 3 := by
        have hpos3 : (0 : ℝ) ≤ (1 / 7 + 1 / 89 : ℝ) ^ 3 := by positivity
        nlinarith
      have hmul_div : (7 : ℝ) ^ 5 * ((((P.epsB : ℝ) / 24 + (P.epsE : ℝ) / 12) * (n : ℝ) ^ 5) +
          4 * (EP.card : ℝ) * (M : ℝ) ^ 3 +
          (if P.part v = some (c v) ∨ P.part v = none then 0 else 6 * (n : ℝ) ^ 4)) / (n : ℝ) ^ 5 =
          (7 : ℝ) ^ 5 * (((((P.epsB : ℝ) / 24 + (P.epsE : ℝ) / 12) * (n : ℝ) ^ 5) +
            4 * (EP.card : ℝ) * (M : ℝ) ^ 3 +
            (if P.part v = some (c v) ∨ P.part v = none then 0 else 6 * (n : ℝ) ^ 4)) / (n : ℝ) ^ 5) := by ring
      rw [hmul_div]; nlinarith
    rw [← hsum_eq]; linarith
  -- Step 3 (Absorb `B` and moved vertices into `c : Fin n → Fin 7`, creating total partition `A` with `B_A = ∅`)!
  let Moved : Finset (Fin n) := Finset.univ.filter fun v => (P.part v).isSome ∧ P.part v ≠ some (c v)
  let Bmove : Finset (Fin n) := P.badSet ∪ Moved
  -- In `P₇`, any two distinct vertices `i ≠ r` disagree on 3 of the other 5 vertices!
  have hP7_disagree3 : ∀ i r : Fin 7, i ≠ r →
      (((Finset.univ.erase i).erase r).filter (fun k => P7.adj i k ≠ P7.adj r k)).card = 3 := by
    decide +kernel
  -- Every moved vertex `v ∈ Moved` (`P.part v = some i`, `c v = r ≠ i`) has at least `(9/5) * (1/7 - 1/89) * n`
  -- bad crossing neighbors in `V \ B` under `P`!
  have hMoved_deg : ∀ v ∈ Moved,
      (((Finset.univ : Finset (Fin n)).filter fun u =>
        match P.part v, P.part u with
        | some i, some k => i ≠ k ∧ T.adj v u ≠ P7.adj i k
        | _, _ => false).card : ℝ) ≥ (4 / 17 : ℝ) * (n : ℝ) := by
    intro v hvM
    rcases (Finset.mem_filter.mp hvM).2 with ⟨hsome, hne_c⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨i, hpi⟩
    have hir : i ≠ c v := fun h => hne_c (by rw [hpi, h])
    let Sdiff := ((Finset.univ.erase i).erase (c v)).filter (fun k => P7.adj i k ≠ P7.adj (c v) k)
    have hSdiff_card : Sdiff.card = 3 := hP7_disagree3 i (c v) hir
    let BadP := (Finset.univ : Finset (Fin n)).filter fun u =>
      match P.part v, P.part u with
      | some a, some b => a ≠ b ∧ T.adj v u ≠ P7.adj a b
      | _, _ => false
    have hsub : Sdiff.biUnion (fun k => (V k).filter (fun u => T.adj v u = P7.adj (c v) k)) ⊆ BadP := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨k, hkS, huF⟩
      rcases Finset.mem_filter.mp huF with ⟨huV, huadj⟩
      have hpk : P.part u = some k := (Finset.mem_filter.mp huV).2
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.erase_subset (c v) _ (Finset.mem_filter.mp hkS).1)).1
      have hdis : P7.adj i k ≠ P7.adj (c v) k := (Finset.mem_filter.mp hkS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [hpi, hpk, huadj]; exact ⟨Ne.symm hki, Ne.symm hdis⟩
    have hdisj : ∀ a ∈ Sdiff, ∀ b ∈ Sdiff, a ≠ b →
        Disjoint ((V a).filter (fun u => T.adj v u = P7.adj (c v) a))
                 ((V b).filter (fun u => T.adj v u = P7.adj (c v) b)) :=
      fun a _ b _ hab => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hV_disj a b hab)
    have hcard_ge : (∑ k ∈ Sdiff, (((V k).filter (fun u => T.adj v u = P7.adj (c v) k)).card : ℝ)) ≤ (BadP.card : ℝ) := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdisj] at hc
      exact_mod_cast hc
    -- For each `k ∈ Sdiff`: `|V k ∩ {T.adj v u = P7(c v, k)}| = (1 - d_k^P(v)) * |V k| ≥ (1 - d_k^P(v)) * (1/7 - 1/89) * n`!
    have heach_k : ∀ k ∈ Sdiff,
        (((V k).filter (fun u => T.adj v u = P7.adj (c v) k)).card : ℝ) ≥
          (1 - (((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((V k).card : ℝ)) *
            ((1 / 7 - 1 / 89 : ℝ) * (n : ℝ)) := by
      intro k _
      have hdisjF : Disjoint ((V k).filter (fun u => T.adj v u = P7.adj (c v) k))
          ((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)) := by
        rw [Finset.disjoint_left]; intro u h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunionF : (V k).filter (fun u => T.adj v u = P7.adj (c v) k) ∪
          (V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k) = V k := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hsumF : (((V k).filter (fun u => T.adj v u = P7.adj (c v) k)).card : ℝ) +
          (((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) = ((V k).card : ℝ) := by
        exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisjF, hunionF])
      have hposR : (0 : ℝ) < ((V k).card : ℝ) := Nat.cast_pos.mpr (hV_pos k)
      have hfac_nn : 0 ≤ 1 - (((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((V k).card : ℝ) := by
        have hle : (((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) ≤ ((V k).card : ℝ) := by
          linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (((V k).filter (fun u => T.adj v u = P7.adj (c v) k)).card : ℝ))]
        rw [sub_nonneg, div_le_one hposR]; exact hle
      have heq : (((V k).filter (fun u => T.adj v u = P7.adj (c v) k)).card : ℝ) =
          (1 - (((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((V k).card : ℝ)) * ((V k).card : ℝ) := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hposR)]; linarith
      rw [heq]; exact mul_le_mul_of_nonneg_left (hwP_bounds k).1 hfac_nn
    have hsum_d_le : ∑ k ∈ Sdiff, (((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((V k).card : ℝ) ≤ 6 / 5 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1, Finset.mem_univ _⟩) (fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (hP_sum_d v)
    have hsum_ge := Finset.sum_le_sum heach_k
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, hSdiff_card, nsmul_eq_mul] at hsum_ge
    push_cast at hsum_ge
    have hnum : (4 / 17 : ℝ) ≤ (3 - 6 / 5 : ℝ) * (1 / 7 - 1 / 89 : ℝ) := by norm_num
    change (BadP.card : ℝ) ≥ (4 / 17 : ℝ) * (n : ℝ)
    nlinarith
  -- Deduce `|Moved| / n ≤ (17 / 4) * ea_P` AND `|E_stay| + (4/17)*|Moved|*n ≤ P.badCrossOrdered`!
  let E_stay := (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
    uv.1 ∉ Bmove ∧ uv.2 ∉ Bmove ∧
    match P.part uv.1, P.part uv.2 with
    | some a, some b => a ≠ b ∧ T.adj uv.1 uv.2 ≠ P7.adj a b
    | _, _ => false
  have hStay_Mov : (E_stay.card : ℝ) + (4 / 17 : ℝ) * (Moved.card : ℝ) * (n : ℝ) ≤ (P.badCrossOrdered : ℝ) := by
    let E_all := (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
      match P.part uv.1, P.part uv.2 with
      | some a, some b => a ≠ b ∧ T.adj uv.1 uv.2 ≠ P7.adj a b
      | _, _ => false
    let E_mov := E_all.filter fun uv => uv.1 ∈ Moved
    have hdisj_SM : Disjoint E_stay E_mov := by
      rw [Finset.disjoint_left]; intro uv h1 h2
      exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_union_right _ (Finset.mem_filter.mp h2).2)
    have hsub_SM : E_stay ∪ E_mov ⊆ E_all :=
      Finset.union_subset (fun uv huv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huv).2.2.2⟩) (Finset.filter_subset _ _)
    have hcard_le : E_stay.card + E_mov.card ≤ E_all.card := by
      rw [← Finset.card_union_of_disjoint hdisj_SM]; exact Finset.card_le_card hsub_SM
    have hEmov_eq : E_mov.card = ∑ v ∈ Moved, ((Finset.univ : Finset (Fin n)).filter fun u =>
        match P.part v, P.part u with
        | some i, some k => i ≠ k ∧ T.adj v u ≠ P7.adj i k | _, _ => false).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Moved) (fun uv huv => (Finset.mem_filter.mp huv).2)]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.card_eq_sum_ones]
      refine Finset.card_bij (fun uv _ => uv.2) ?_ ?_ ?_
      · intro uv huv; rcases Finset.mem_filter.mp huv with ⟨hM, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).2⟩
      · intro p1 hp1 p2 hp2 h2; exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) h2
      · intro u hu; exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, hv⟩, rfl⟩, rfl⟩
    have hEmov_ge : (4 / 17 : ℝ) * (Moved.card : ℝ) * (n : ℝ) ≤ (E_mov.card : ℝ) := by
      rw [hEmov_eq, Nat.cast_sum]
      calc (4 / 17 : ℝ) * (Moved.card : ℝ) * (n : ℝ)
          = ∑ _v ∈ Moved, (4 / 17 : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum hMoved_deg
    have hEall_eq : E_all.card = P.badCrossOrdered := by unfold PartitionStats.badCrossOrdered; congr 1
    rw [hEall_eq] at hcard_le
    have hcR : (E_stay.card : ℝ) + (E_mov.card : ℝ) ≤ (P.badCrossOrdered : ℝ) := by exact_mod_cast hcard_le
    linarith
  have hMoved_le : (Moved.card : ℝ) ≤ (17 / 4 : ℝ) * (P.epsE : ℝ) * (n : ℝ) := by
    have h1 : (4 / 17 : ℝ) * (Moved.card : ℝ) * (n : ℝ) ≤ (P.badCrossOrdered : ℝ) := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (E_stay.card : ℝ))]
    rw [hea_eq_top] at h1
    nlinarith [hn_pos]
  have hBmove_le : (Bmove.card : ℝ) ≤ ((P.epsB : ℝ) + (17 / 4 : ℝ) * (P.epsE : ℝ)) * (n : ℝ) := by
    have hu : (Bmove.card : ℝ) ≤ (P.badSet.card : ℝ) + (Moved.card : ℝ) := by exact_mod_cast Finset.card_union_le P.badSet Moved
    linarith [heb_eq_top]
  -- Now define the total partition `A` (`partA := c`, fibers `VA k := partFiber c k`) and verify its 4 invariants:
  --   (A1) `bal_A ≤ (1 / 80)^2`,
  --   (A2) `∀ v, |badNeighOf T c v| ≤ (1 / 5) * n`,
  --   (A3) `∀ v, ∀ k ≠ c v, |bad'_k(v)| / |VA k| ≤ 13 / 25`,
  --   (A4) `2 * (badEdges T c).card ≤ (1 / 2000) * n^2`!
  let VA (k : Fin 7) : Finset (Fin n) := partFiber c k
  -- (A1) Balance of `VA`: `∑_k |(|VA k| - |V k|)| ≤ |B| + 2 * |Moved|`!
  have hbal_A : ∑ k : Fin 7, (((VA k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := by
    have hdiff_each : ∀ k : Fin 7, |((VA k).card : ℝ) - ((V k).card : ℝ)| ≤
        (((VA k) \ (V k)).card : ℝ) + (((V k) \ (VA k)).card : ℝ) := by
      intro k
      have h1 := Finset.card_sdiff_add_card_inter (VA k) (V k)
      have h2 := Finset.card_sdiff_add_card_inter (V k) (VA k)
      rw [Finset.inter_comm] at h2
      have h1R : (((VA k) \ (V k)).card : ℝ) + (((VA k) ∩ (V k)).card : ℝ) = ((VA k).card : ℝ) := by exact_mod_cast h1
      have h2R : (((V k) \ (VA k)).card : ℝ) + (((VA k) ∩ (V k)).card : ℝ) = ((V k).card : ℝ) := by exact_mod_cast h2
      rw [abs_le]; constructor <;>
        linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (((VA k) \ (V k)).card : ℝ)),
                  (Nat.cast_nonneg _ : (0 : ℝ) ≤ (((V k) \ (VA k)).card : ℝ))]
    have hsum_add : ∑ k : Fin 7, ((VA k) \ (V k)).card ≤ Bmove.card := by
      have hdisj : ∀ a ∈ (Finset.univ : Finset (Fin 7)), ∀ b ∈ (Finset.univ : Finset (Fin 7)), a ≠ b →
          Disjoint ((VA a) \ (V a)) ((VA b) \ (V b)) := fun a _ b _ hab => by
        rw [Finset.disjoint_left]; intro u h1 h2
        have ca := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
        have cb := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
        exact hab (ca.symm.trans cb)
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card fun u hu => ?_
      rcases Finset.mem_biUnion.mp hu with ⟨k, _, huk⟩
      rcases Finset.mem_sdiff.mp huk with ⟨huA, huNotV⟩
      have hcu : c u = k := (Finset.mem_filter.mp huA).2
      cases hp : P.part u with
      | none => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      | some j =>
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp], ?_⟩)
        intro heq; apply huNotV; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu ▸ heq⟩
    have hsum_rem : ∑ k : Fin 7, ((V k) \ (VA k)).card ≤ Moved.card := by
      have hdisj : ∀ a ∈ (Finset.univ : Finset (Fin 7)), ∀ b ∈ (Finset.univ : Finset (Fin 7)), a ≠ b →
          Disjoint ((V a) \ (VA a)) ((V b) \ (VA b)) := fun a _ b _ hab =>
        Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hV_disj a b hab)
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card fun u hu => ?_
      rcases Finset.mem_biUnion.mp hu with ⟨k, _, huk⟩
      rcases Finset.mem_sdiff.mp huk with ⟨huV, huNotA⟩
      have hpu : P.part u = some k := (Finset.mem_filter.mp huV).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpu], fun heq => huNotA ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.some.inj (heq.symm.trans hpu)⟩
    -- Let `δ k := |VA k|/n - |V k|/n`, so `∑ |δ k| ≤ (Bmove + Moved)/n ≤ eb + (17/2)*ea ≤ 2*(eb + 6*ea)`!
    let u_var : ℝ := (P.epsB : ℝ) + 6 * (P.epsE : ℝ)
    have hu_nn : 0 ≤ u_var := by dsimp [u_var]; linarith
    have hsum_delta : ∑ k : Fin 7, |((VA k).card : ℝ) / (n : ℝ) - ((V k).card : ℝ) / (n : ℝ)| ≤ 2 * u_var := by
      have h1 : ∀ k : Fin 7, |((VA k).card : ℝ) / (n : ℝ) - ((V k).card : ℝ) / (n : ℝ)| =
          |((VA k).card : ℝ) - ((V k).card : ℝ)| / (n : ℝ) := fun k => by
        rw [← sub_div, abs_div, abs_of_pos hn_pos]
      simp_rw [h1, ← Finset.sum_div]
      rw [div_le_iff₀ hn_pos]
      have haddR : ∑ k : Fin 7, (((VA k) \ (V k)).card : ℝ) ≤ (Bmove.card : ℝ) := by exact_mod_cast hsum_add
      have hremR : ∑ k : Fin 7, (((V k) \ (VA k)).card : ℝ) ≤ (Moved.card : ℝ) := by exact_mod_cast hsum_rem
      have hsum_le : ∑ k : Fin 7, |((VA k).card : ℝ) - ((V k).card : ℝ)| ≤ (Bmove.card : ℝ) + (Moved.card : ℝ) := by
        calc _ ≤ ∑ k : Fin 7, ((((VA k) \ (V k)).card : ℝ) + (((V k) \ (VA k)).card : ℝ)) := Finset.sum_le_sum fun k _ => hdiff_each k
          _ = (∑ k : Fin 7, (((VA k) \ (V k)).card : ℝ)) + ∑ k : Fin 7, (((V k) \ (VA k)).card : ℝ) := Finset.sum_add_distrib
          _ ≤ (Bmove.card : ℝ) + (Moved.card : ℝ) := by linarith
      dsimp [u_var]; nlinarith
    -- Triangle inequality: `∑ ((w_k - 1/7) + δ_k)^2 ≤ (sqrt(bal_P) + 2*u_var)^2 ≤ (1/80)^2`!
    -- Without `sqrt`: `∑ (x_k + δ_k)^2 = ∑ x_k^2 + 2 ∑ x_k δ_k + ∑ δ_k^2`, and by Cauchy-Schwarz + `∑ δ_k^2 ≤ (∑ |δ_k|)^2 ≤ (2*u)^2`:
    -- Wait: let `B0 := 1/80 - 2*u_var ≥ 0` (since `20*u_var ≤ 1/40 ⇒ u_var ≤ 1/800 ⇒ 2*u_var ≤ 1/400 < 1/80`!).
    -- We have `bal_P ≤ 1/8000 - u_var/10 ≤ B0^2`!
    -- And `2 * ∑ x_k δ_k ≤ 2 * (∑ x_k^2 / (2*B0) * ... )` — even simpler:
    -- `2 * x_k * δ_k ≤ (|δ_k| / B0) * x_k^2 + B0 * |δ_k|`? NO, just AM-GM with scalar `t = 2*u_var / B0`:
    --   `∑ (x_k + δ_k)^2 ≤ (1 + t) * ∑ x_k^2 + (1 + 1/t) * ∑ δ_k^2`? Even simpler without `t = 0` case split:
    --   For ANY `B0 > 0`, `2 * (∑ x_k * δ_k) ≤ (2*u_var / B0) * (∑ x_k^2) + (B0 / (2*u_var)) * ...`
    --   Best (ZERO division by `u_var`!): `∀ k, 2 * x_k * δ_k ≤ 2 * |x_k| * |δ_k|`, and `(∑ |x_k| * |δ_k|)^2 ≤ (∑ x_k^2) * (∑ δ_k^2) ≤ B0^2 * (2*u_var)^2`,
    --   so `∑ |x_k| * |δ_k| ≤ B0 * (2*u_var)`!!
    let B0 : ℝ := 1 / 80 - 2 * u_var
    have hu_le : u_var ≤ 1 / 800 := by dsimp [u_var]; linarith
    have hB0_nn : 0 ≤ B0 := by dsimp [B0]; linarith
    have hbal_B0 : (P.bal : ℝ) ≤ B0 ^ 2 := by
      dsimp [B0, u_var] at hstabR hu_nn ⊢
      nlinarith [sq_nonneg ((P.epsB : ℝ) + 6 * (P.epsE : ℝ))]
    have hbalP_eq : (P.bal : ℝ) = ∑ k : Fin 7, (((V k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 := by
      unfold PartitionStats.bal; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_; simp [PartitionStats.w, V]
    let x (k : Fin 7) : ℝ := ((V k).card : ℝ) / (n : ℝ) - 1 / 7
    let δ (k : Fin 7) : ℝ := ((VA k).card : ℝ) / (n : ℝ) - ((V k).card : ℝ) / (n : ℝ)
    have hsum_δ2 : ∑ k : Fin 7, (δ k) ^ 2 ≤ (2 * u_var) ^ 2 := by
      have h1 : ∑ k : Fin 7, (δ k) ^ 2 ≤ (∑ k : Fin 7, |δ k|) ^ 2 := by
        have hpt : ∀ k : Fin 7, (δ k) ^ 2 ≤ |δ k| * (∑ j : Fin 7, |δ j|) := fun k => by
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j : Fin 7 => |δ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
            (abs_nonneg _)
        calc ∑ k : Fin 7, (δ k) ^ 2
            ≤ ∑ k : Fin 7, |δ k| * (∑ j : Fin 7, |δ j|) := Finset.sum_le_sum fun k _ => hpt k
          _ = (∑ k : Fin 7, |δ k|) * (∑ j : Fin 7, |δ j|) := by rw [← Finset.sum_mul]
          _ = (∑ k : Fin 7, |δ k|) ^ 2 := by rw [sq]
      have h2 : (∑ k : Fin 7, |δ k|) ^ 2 ≤ (2 * u_var) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum_delta 2
      linarith
    have hcross_sq : (∑ k : Fin 7, x k * δ k) ^ 2 ≤ (B0 * (2 * u_var)) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 7)) x δ
      have hx2 : ∑ k : Fin 7, (x k) ^ 2 ≤ B0 ^ 2 := by rw [← hbalP_eq]; exact hbal_B0
      have h1 : (∑ k : Fin 7, (x k) ^ 2) * (∑ k : Fin 7, (δ k) ^ 2) ≤ B0 ^ 2 * (2 * u_var) ^ 2 :=
        mul_le_mul hx2 hsum_δ2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg B0)
      linarith [show B0 ^ 2 * (2 * u_var) ^ 2 = (B0 * (2 * u_var)) ^ 2 by ring]
    have hcross_le : ∑ k : Fin 7, x k * δ k ≤ B0 * (2 * u_var) := by
      by_contra hlt; push Not at hlt
      nlinarith [mul_nonneg hB0_nn hu_nn]
    have hexp : ∑ k : Fin 7, (((VA k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 =
        (∑ k : Fin 7, (x k) ^ 2) + 2 * (∑ k : Fin 7, x k * δ k) + ∑ k : Fin 7, (δ k) ^ 2 := by
      have hpt : ∀ k : Fin 7, (((VA k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 = (x k) ^ 2 + 2 * (x k * δ k) + (δ k) ^ 2 := fun k => by
        dsimp [x, δ]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp]
    have hx2 : ∑ k : Fin 7, (x k) ^ 2 ≤ B0 ^ 2 := by rw [← hbalP_eq]; exact hbal_B0
    have hB0_id : B0 ^ 2 + 2 * (B0 * (2 * u_var)) + (2 * u_var) ^ 2 = (1 / 80 : ℝ) ^ 2 := by dsimp [B0]; ring
    linarith
  -- (A2) Initial max bad degree in `A`: `∀ v, |badNeighOf T c v| ≤ (1 / 5) * n`!
  have hdmax_init : ∀ v : Fin n, ((badNeighOf T c v).card : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ) := by
    intro v
    have hsub : badNeighOf T c v ⊆ Bmove ∪ (Finset.univ.erase (c v)).biUnion
        (fun k => (V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)) := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨hcu, hadj⟩
      by_cases huB : u ∈ Bmove
      · exact Finset.mem_union_left _ huB
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c u, Finset.mem_erase.mpr ⟨Ne.symm hcu, Finset.mem_univ _⟩, ?_⟩)
        have hpu : P.part u = some (c u) := by
          cases hp : P.part u with
          | none => exfalso; exact huB (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
          | some j =>
            by_contra hne; exact huB (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp], by rw [hp]; exact hne⟩))
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩, hadj⟩
    have hc_le : ((badNeighOf T c v).card : ℝ) ≤ (Bmove.card : ℝ) +
        ∑ k ∈ Finset.univ.erase (c v), (((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) := by
      have h1 : (badNeighOf T c v).card ≤ Bmove.card +
          ∑ k ∈ Finset.univ.erase (c v), ((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card :=
        le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
      exact_mod_cast h1
    have hsum_le : ∑ k ∈ Finset.univ.erase (c v), (((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) ≤
        ((1 / 7 + 1 / 89 : ℝ) * (n : ℝ)) * (6 / 5 : ℝ) := by
      have hpt : ∀ k ∈ Finset.univ.erase (c v),
          (((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) ≤
          ((1 / 7 + 1 / 89 : ℝ) * (n : ℝ)) * ((((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((V k).card : ℝ)) := by
        intro k _
        have hposR : (0 : ℝ) < ((V k).card : ℝ) := Nat.cast_pos.mpr (hV_pos k)
        calc (((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ)
            = ((V k).card : ℝ) * ((((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((V k).card : ℝ)) := by
                rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hposR)]
          _ ≤ ((1 / 7 + 1 / 89 : ℝ) * (n : ℝ)) * ((((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((V k).card : ℝ)) :=
                mul_le_mul_of_nonneg_right (hwP_bounds k).2 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      calc _ ≤ ∑ k ∈ Finset.univ.erase (c v), ((1 / 7 + 1 / 89 : ℝ) * (n : ℝ)) *
              ((((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((V k).card : ℝ)) := Finset.sum_le_sum hpt
        _ = ((1 / 7 + 1 / 89 : ℝ) * (n : ℝ)) * ∑ k ∈ Finset.univ.erase (c v),
              ((((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((V k).card : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ ((1 / 7 + 1 / 89 : ℝ) * (n : ℝ)) * (6 / 5 : ℝ) := mul_le_mul_of_nonneg_left (hP_sum_d v) (mul_nonneg (by norm_num) (le_of_lt hn_pos))
    have hBm_1800 : (Bmove.card : ℝ) ≤ (1 / 800 : ℝ) * (n : ℝ) := by
      have : (P.epsB : ℝ) + (17 / 4 : ℝ) * (P.epsE : ℝ) ≤ 1 / 800 := by linarith
      nlinarith
    have hnum : (1 / 800 : ℝ) + (1 / 7 + 1 / 89 : ℝ) * (6 / 5 : ℝ) ≤ 1 / 5 := by norm_num
    nlinarith
  -- (A3) Initial per-part bad fraction in `A`: `∀ v, ∀ k ≠ c v, d'_k(v) ≤ 13 / 25`!
  have hwA_bounds : ∀ k : Fin 7, (73 / 560 : ℝ) * (n : ℝ) ≤ ((VA k).card : ℝ) ∧
      ((VA k).card : ℝ) ≤ (87 / 560 : ℝ) * (n : ℝ) := fun k => by
    have hsq : (((VA k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun j : Fin 7 => (((VA j).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)) hbal_A
    have habs : -(1 / 80 : ℝ) ≤ ((VA k).card : ℝ) / (n : ℝ) - 1 / 7 ∧
        ((VA k).card : ℝ) / (n : ℝ) - 1 / 7 ≤ 1 / 80 := by
      constructor <;> nlinarith [sq_nonneg (((VA k).card : ℝ) / (n : ℝ) - 1 / 7 + 1 / 80),
                                 sq_nonneg (((VA k).card : ℝ) / (n : ℝ) - 1 / 7 - 1 / 80)]
    have hmul : (((VA k).card : ℝ) / (n : ℝ)) * (n : ℝ) = ((VA k).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hn_pos)
    constructor <;> nlinarith
  have hVA_pos : ∀ k : Fin 7, 0 < (VA k).card := fun k => by
    have : (0 : ℝ) < ((VA k).card : ℝ) := by linarith [(hwA_bounds k).1]
    exact Nat.cast_pos.mp this
  have hdk_init : ∀ v : Fin n, ∀ k : Fin 7, k ≠ c v →
      (((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) / ((VA k).card : ℝ) ≤ 13 / 25 := by
    intro v k hkr
    have hVA_ge : (V k).card ≤ (VA k).card + Moved.card := by
      have h1 := Finset.card_sdiff_add_card_inter (V k) (VA k)
      have hsub : (V k) \ (VA k) ⊆ Moved := fun u hu => by
        rcases Finset.mem_sdiff.mp hu with ⟨huV, huNotA⟩
        have hpu : P.part u = some k := (Finset.mem_filter.mp huV).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpu], fun h => huNotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.some.inj (h.symm.trans hpu)⟩)⟩
      have h2 := Finset.card_le_card hsub
      have h3 : ((V k) ∩ (VA k)).card ≤ (VA k).card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hbad_le : ((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card ≤
        ((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card + Bmove.card := by
      have hsub : (VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k) ⊆
          (V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k) ∪ Bmove := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huA, hadj⟩
        have hcu : c u = k := (Finset.mem_filter.mp huA).2
        by_cases huB : u ∈ Bmove
        · exact Finset.mem_union_right _ huB
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hadj⟩)
          cases hp : P.part u with
          | none => exfalso; exact huB (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
          | some j =>
            by_contra hne; exact huB (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp], by rw [hcu]; exact hne⟩))
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hbadR : (((VA k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) ≤
        (((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) + (Bmove.card : ℝ) := by exact_mod_cast hbad_le
    have hVAR : ((V k).card : ℝ) ≤ ((VA k).card : ℝ) + (Moved.card : ℝ) := by exact_mod_cast hVA_ge
    have hhalf : (((V k).filter (fun u => T.adj v u ≠ P7.adj (c v) k)).card : ℝ) ≤ (1 / 2 : ℝ) * ((V k).card : ℝ) := by
      have h := hc_half v k hkr
      have hpos := Nat.cast_pos.mpr (hV_pos k)
      rw [div_le_iff₀ hpos] at h; linarith
    have hposA : (0 : ℝ) < ((VA k).card : ℝ) := Nat.cast_pos.mpr (hVA_pos k)
    rw [div_le_iff₀ hposA]
    -- Need `(1/2)*|V k| + |Bmove| ≤ (13/25)*(|V k| - |Moved|)` ↔ `|Bmove| + (13/25)*|Moved| ≤ (1/50)*|V k|`!
    have hBm_bound : (Bmove.card : ℝ) + (13 / 25 : ℝ) * (Moved.card : ℝ) ≤ (1 / 50 : ℝ) * ((V k).card : ℝ) := by
      have h1 : (Bmove.card : ℝ) + (13 / 25 : ℝ) * (Moved.card : ℝ) ≤
          ((P.epsB : ℝ) + (38 / 25 : ℝ) * (17 / 4 : ℝ) * (P.epsE : ℝ)) * (n : ℝ) := by linarith
      have hnum : (1 / 800 : ℝ) + (38 / 25 : ℝ) * (17 / 4 : ℝ) * (1 / 4800 : ℝ) ≤ (1 / 50 : ℝ) * (1 / 7 - 1 / 89 : ℝ) := by
        norm_num
      have h2 : (P.epsB : ℝ) + (38 / 25 : ℝ) * (17 / 4 : ℝ) * (P.epsE : ℝ) ≤ (1 / 50 : ℝ) * (1 / 7 - 1 / 89 : ℝ) := by
        linarith
      have hVk_lb := (hwP_bounds k).1
      nlinarith [hn_pos]
    linarith
  -- (A4) Bad crossing density in `A`: `2 * (badEdges T c).card ≤ (1 / 2000) * n^2`!
  have hea_A : (2 * (badEdges T c).card : ℝ) ≤ (1 / 2000 : ℝ) * (n : ℝ) ^ 2 := by
    let AllA := (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
      c uv.1 ≠ c uv.2 ∧ T.adj uv.1 uv.2 ≠ P7.adj (c uv.1) (c uv.2)
    have hAllA_card : AllA.card = 2 * (badEdges T c).card := by
      rw [← sum_card_badNeighOf_eq]
      simp only [badNeighOf, AllA, Finset.card_filter]
      exact (Fintype.sum_prod_type _).symm
    -- Every `(x, y) ∈ AllA` is EITHER in `E_stay`, OR `x ∈ Bmove` (with `y ∈ badNeighOf T c x`),
    -- OR `y ∈ Bmove` (with `x ∈ badNeighOf T c y`)!
    have hsub : AllA ⊆ E_stay ∪
        (Bmove.biUnion fun x => (badNeighOf T c x).image fun y => (x, y)) ∪
        (Bmove.biUnion fun y => (badNeighOf T c y).image fun x => (x, y)) := by
      intro uv huv
      rcases (Finset.mem_filter.mp huv).2 with ⟨hcne, hadj⟩
      by_cases h1 : uv.1 ∈ Bmove
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨uv.1, h1, Finset.mem_image.mpr ⟨uv.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcne, hadj⟩, rfl⟩⟩))
      · by_cases h2 : uv.2 ∈ Bmove
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨uv.2, h2, Finset.mem_image.mpr ⟨uv.1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Ne.symm hcne, flip_ne_adj T c hcne hadj⟩, rfl⟩⟩)
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, ?_⟩))
          have hp1 : P.part uv.1 = some (c uv.1) := by
            cases hp : P.part uv.1 with
            | none => exfalso; exact h1 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
            | some j => by_contra hne; exact h1 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp], by rw [hp]; exact hne⟩))
          have hp2 : P.part uv.2 = some (c uv.2) := by
            cases hp : P.part uv.2 with
            | none => exfalso; exact h2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
            | some j => by_contra hne; exact h2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp], by rw [hp]; exact hne⟩))
          simp [hp1, hp2, hcne, hadj]
    have hc_le : (AllA.card : ℝ) ≤ (E_stay.card : ℝ) + 2 * (Bmove.card : ℝ) * ((1 / 5 : ℝ) * (n : ℝ)) := by
      have hbi1 : (Bmove.biUnion fun x => (badNeighOf T c x).image fun y => (x, y)).card ≤
          ∑ x ∈ Bmove, (badNeighOf T c x).card :=
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
      have hbi2 : (Bmove.biUnion fun y => (badNeighOf T c y).image fun x => (x, y)).card ≤
          ∑ y ∈ Bmove, (badNeighOf T c y).card :=
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
      have hnat : AllA.card ≤ E_stay.card + 2 * ∑ x ∈ Bmove, (badNeighOf T c x).card := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le
          (E_stay ∪ (Bmove.biUnion fun x => (badNeighOf T c x).image fun y => (x, y)))
          (Bmove.biUnion fun y => (badNeighOf T c y).image fun x => (x, y))
        have h3 := Finset.card_union_le E_stay
          (Bmove.biUnion fun x => (badNeighOf T c x).image fun y => (x, y))
        omega
      have hsumR : (∑ x ∈ Bmove, ((badNeighOf T c x).card : ℝ)) ≤ (Bmove.card : ℝ) * ((1 / 5 : ℝ) * (n : ℝ)) := by
        calc _ ≤ ∑ _x ∈ Bmove, ((1 / 5 : ℝ) * (n : ℝ)) := Finset.sum_le_sum fun x _ => hdmax_init x
          _ = (Bmove.card : ℝ) * ((1 / 5 : ℝ) * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hnatR : (AllA.card : ℝ) ≤ (E_stay.card : ℝ) + 2 * ∑ x ∈ Bmove, ((badNeighOf T c x).card : ℝ) := by
        exact_mod_cast hnat
      linarith
    -- Now combine `hStay_Mov` (`|E_stay| + (4/17)*|Moved|*n ≤ ea_P * n^2`) with `|Bmove| ≤ |B| + |Moved|`!
    have hBm_sum : (Bmove.card : ℝ) ≤ (P.badSet.card : ℝ) + (Moved.card : ℝ) := by exact_mod_cast Finset.card_union_le P.badSet Moved
    have hAllA_R : (2 * (badEdges T c).card : ℝ) = (AllA.card : ℝ) := by exact_mod_cast hAllA_card.symm
    rw [hAllA_R]
    have h1 : (AllA.card : ℝ) ≤ (P.badCrossOrdered : ℝ) + (2 / 5 : ℝ) * (P.badSet.card : ℝ) * (n : ℝ) +
        (14 / 85 : ℝ) * (Moved.card : ℝ) * (n : ℝ) := by nlinarith [hn_pos]
    have h2 : (14 / 85 : ℝ) * (Moved.card : ℝ) * (n : ℝ) ≤ (7 / 10 : ℝ) * (P.epsE : ℝ) * (n : ℝ) ^ 2 := by
      nlinarith [hMoved_le, hn_pos]
    have h3 : (2 / 5 : ℝ) * (P.epsB : ℝ) + (17 / 10 : ℝ) * (P.epsE : ℝ) ≤ 1 / 2000 := by linarith
    have h4 : (AllA.card : ℝ) ≤ ((2 / 5 : ℝ) * (P.epsB : ℝ) + (17 / 10 : ℝ) * (P.epsE : ℝ)) * (n : ℝ) ^ 2 := by
      rw [hea_eq_top, heb_eq_top] at h1; nlinarith
    nlinarith [sq_nonneg (n : ℝ)]
  exact ⟨c, stageA_to_clean_P7_blowup hn1 T c hmax hbal_A hwA_bounds hVA_pos hdmax_init hdk_init hea_A⟩

end Paley7T6Inducibility
