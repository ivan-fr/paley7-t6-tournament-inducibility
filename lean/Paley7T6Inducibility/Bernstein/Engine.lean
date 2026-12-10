import Paley7T6Inducibility.Defs
import Mathlib.Tactic

/-!
# Multilinear & Convex-Quadratic Corner-Maximum Certification Engine

For `T₆(P₇)`, because every 5-subset of `T₆(P₇)` induces the prime tournament `T₁₁`,
ALL mixed non-rainbow 5-part-types vanish identically in vertex-degree and single-vertex
reorientation counts. Consequently:
1. The normalized rainbow vertex-degree polynomial `polyFull : (Fin 7 → ℝ) → ℝ` is
   strictly **multilinear** (degree ≤ 1 in each coordinate `p₀, ..., p₆`).
2. The single-vertex reorientation objective on a `P₇`-corner cube `[0, hi]^6 × [0, 1]`,
     `cubeSlopeVal c_ub c_lb c50 slope p0 d`,
   is affine in `p0` and **convex quadratic** (nonnegative `d_k²` coefficient `c50 ≥ 0`)
   in each `d_k`.

Therefore BOTH objectives attain their global maximum over any axis-aligned box at the
`2^7 = 128` corners (`convexQuad7_le_of_corners`). Checking all 128 corners in exact
scaled `Int` arithmetic via `decide +kernel` gives a 100% pure-kernel proof of every
Pass-1 and Stage-A box inequality with ZERO floats and ZERO Bernstein subdivision!
-/

namespace Paley7T6Inducibility.Bernstein

/-- Linear indicator factor: `p j` if `b = true`, `1 - p j` if `b = false`. -/
def bitFacR (p : Fin 7 → ℝ) (j : Fin 7) (b : Bool) : ℝ :=
  if b then p j else 1 - p j

/-- Normalized rainbow `T₆(P₇)` degree polynomial (summed over all `7 × 6 = 42` ordered pairs
`(x, y)` with `x ≠ y`, each a product over the 5 remaining parts `k ∉ {x, y}`). -/
def polyFull (p : Fin 7 → ℝ) : ℝ :=
  ∑ x : Fin 7, ∑ y ∈ Finset.univ.erase x,
    ∏ k ∈ (Finset.univ.erase x).erase y, bitFacR p k (P7.adj x k)

/-- The `x = 0` slice of `polyFull p` (6 terms `y ∈ {1, ..., 6}`). -/
def polyX0 (p : Fin 7 → ℝ) : ℝ :=
  ∑ y ∈ Finset.univ.erase (0 : Fin 7),
    ∏ k ∈ (Finset.univ.erase (0 : Fin 7)).erase y, bitFacR p k (P7.adj 0 k)

/-- Map corner-0 coordinates `(p0, d)` (where `d k` is the bad fraction in part `k ≠ 0`,
i.e., `d k = 1 - p k` if `P7.adj 0 k = true` and `d k = p k` if `P7.adj 0 k = false`)
to full out-fraction coordinates `p : Fin 7 → ℝ`. -/
def corner0ToP (q : Fin 7 → ℝ) : Fin 7 → ℝ :=
  fun k =>
    if k = 0 then q 0
    else if P7.adj 0 k then 1 - q k else q k

/-- Reorientation objective at corner 0 in terms of `q : Fin 7 → ℝ` where `q 0 = p₀ ∈ [0, 1]`
and `q k = d_k ∈ [0, hi]` for `k ≠ 0`. -/
def cubeSlopeObj (c_ub c_lb c50 slope : ℝ) (q : Fin 7 → ℝ) : ℝ :=
  c_ub * (polyFull (corner0ToP q) - polyX0 (corner0ToP q)) -
  c_lb * (6 - polyX0 (corner0ToP q)) +
  c50 * (∑ k ∈ Finset.univ.erase (0 : Fin 7), (q k) ^ 2) +
  slope * (∑ k ∈ Finset.univ.erase (0 : Fin 7), q k)

/-! ### 1. Generic Convex-Quadratic Corner-Maximum Theorem on `[lo, hi]^7` -/

/-- A 1D convex quadratic `a * t^2 + b * t + c` (`a ≥ 0`) on `[lo, hi]` is bounded above
by `M` whenever both endpoints are `≤ M`. -/
private lemma convexQuad_le_of_endpoints {a b c lo hi t M : ℝ} (ha : 0 ≤ a)
    (hlo : lo ≤ t) (hhi : t ≤ hi)
    (hL : a * lo ^ 2 + b * lo + c ≤ M) (hR : a * hi ^ 2 + b * hi + c ≤ M) :
    a * t ^ 2 + b * t + c ≤ M := by
  by_cases heq : lo = hi
  · have ht : t = lo := le_antisymm (heq ▸ hhi) hlo
    rw [ht]; exact hL
  · have hpos : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne (le_trans hlo hhi) heq)
    have hid :
        (hi - t) * (a * lo ^ 2 + b * lo + c) + (t - lo) * (a * hi ^ 2 + b * hi + c) -
        (hi - lo) * (a * t ^ 2 + b * t + c) =
        a * (hi - lo) * (t - lo) * (hi - t) := by ring
    have hnn : 0 ≤ a * (hi - lo) * (t - lo) * (hi - t) := by
      have h1 : 0 ≤ t - lo := sub_nonneg.mpr hlo
      have h2 : 0 ≤ hi - t := sub_nonneg.mpr hhi
      have h3 : 0 ≤ hi - lo := le_of_lt hpos
      positivity
    have hmul : (hi - lo) * (a * t ^ 2 + b * t + c) ≤ (hi - lo) * M := by
      have h1 : (hi - t) * (a * lo ^ 2 + b * lo + c) ≤ (hi - t) * M :=
        mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hhi)
      have h2 : (t - lo) * (a * hi ^ 2 + b * hi + c) ≤ (t - lo) * M :=
        mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hlo)
      linarith
    exact le_of_mul_le_mul_left hmul hpos

/-- Any function `F : (Fin 7 → ℝ) → ℝ` that is convex-quadratic in each coordinate
attains its maximum over `∏ j, [lo j, hi j]` at the `2^7 = 128` corners. -/
theorem convexQuad7_le_of_corners (F : (Fin 7 → ℝ) → ℝ) (lo hi : Fin 7 → ℝ) (M : ℝ)
    (hcvx : ∀ (p : Fin 7 → ℝ) (j : Fin 7),
      ∃ a b c : ℝ, 0 ≤ a ∧ ∀ t : ℝ, F (Function.update p j t) = a * t ^ 2 + b * t + c)
    (hcorn : ∀ mask : Fin 128,
      F (fun j => if ((mask.val >>> j.val) &&& 1) != 0 then hi j else lo j) ≤ M) :
    ∀ p : Fin 7 → ℝ, (∀ j : Fin 7, lo j ≤ p j ∧ p j ≤ hi j) → F p ≤ M := by
  -- Induction on `m = 7 - k` (`0 ≤ m ≤ 7`): if all coordinates `j.val < 7 - m` are already at `lo j` or `hi j`, then `F p ≤ M`.
  suffices hstep : ∀ (m : ℕ), m ≤ 7 →
      ∀ p : Fin 7 → ℝ,
        (∀ j : Fin 7, j.val < 7 - m → p j = lo j ∨ p j = hi j) →
        (∀ j : Fin 7, lo j ≤ p j ∧ p j ≤ hi j) →
        F p ≤ M by
    intro p hp
    exact hstep 7 (le_refl 7) p (fun j hj => by omega) hp
  intro m
  induction m with
  | zero =>
    intro _ p hfixed _
    -- Construct the `mask : Fin 128` matching `p` on all 7 coordinates.
    let bit (j : Fin 7) : Nat := if p j = hi j then 1 else 0
    let mv : Nat :=
      bit 0 + 2 * bit 1 + 4 * bit 2 + 8 * bit 3 + 16 * bit 4 + 32 * bit 5 + 64 * bit 6
    have hbit_lt : ∀ j : Fin 7, bit j < 2 := fun j => by dsimp [bit]; split_ifs <;> omega
    have hmv_lt : mv < 128 := by
      have h0 := hbit_lt 0; have h1 := hbit_lt 1; have h2 := hbit_lt 2; have h3 := hbit_lt 3
      have h4 := hbit_lt 4; have h5 := hbit_lt 5; have h6 := hbit_lt 6
      dsimp [mv]; omega
    have hpeq : p = fun j : Fin 7 => if ((mv >>> j.val) &&& 1) != 0 then hi j else lo j := by
      funext j
      have hbit_eq : ((mv >>> j.val) &&& 1) = bit j := by
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
        have h0 := hbit_lt 0; have h1 := hbit_lt 1; have h2 := hbit_lt 2; have h3 := hbit_lt 3
        have h4 := hbit_lt 4; have h5 := hbit_lt 5; have h6 := hbit_lt 6
        fin_cases j <;> dsimp [mv] <;> omega
      rw [hbit_eq]
      dsimp [bit]
      rcases hfixed j (by omega) with hlo | hhi
      · by_cases heq : p j = hi j
        · simp [heq]
        · simp [hlo]
      · simp [hhi]
    rw [hpeq]
    exact hcorn ⟨mv, hmv_lt⟩
  | succ m ih =>
    intro hm p hfixed hbox
    let j0 : Fin 7 := ⟨6 - m, by omega⟩
    rcases hcvx p j0 with ⟨a, b, c, ha, hquad⟩
    have hupd_self : Function.update p j0 (p j0) = p := Function.update_eq_self j0 p
    rw [← hupd_self, hquad (p j0)]
    refine convexQuad_le_of_endpoints ha (hbox j0).1 (hbox j0).2 ?_ ?_
    · rw [← hquad (lo j0)]
      refine ih (by omega) (Function.update p j0 (lo j0)) ?_ ?_
      · intro j hj
        by_cases hjj : j = j0
        · subst hjj; simp
        · rw [Function.update_of_ne hjj]
          exact hfixed j (by
            have hne : j.val ≠ 6 - m := fun h => hjj (Fin.ext h)
            omega)
      · intro j
        by_cases hjj : j = j0
        · subst hjj; simp; exact le_trans (hbox j0).1 (hbox j0).2
        · rw [Function.update_of_ne hjj]; exact hbox j
    · rw [← hquad (hi j0)]
      refine ih (by omega) (Function.update p j0 (hi j0)) ?_ ?_
      · intro j hj
        by_cases hjj : j = j0
        · subst hjj; simp
        · rw [Function.update_of_ne hjj]
          exact hfixed j (by
            have hne : j.val ≠ 6 - m := fun h => hjj (Fin.ext h)
            omega)
      · intro j
        by_cases hjj : j = j0
        · subst hjj; simp; exact le_trans (hbox j0).1 (hbox j0).2
        · rw [Function.update_of_ne hjj]; exact hbox j

/-! ### 2. Affine / Convex-Quadratic Structure of `polyFull`, `polyX0`, and `cubeSlopeObj` -/

private lemma prod_bitFacR_affine (S : Finset (Fin 7)) (f : Fin 7 → Bool)
    (p : Fin 7 → ℝ) (j : Fin 7) :
    ∃ b c : ℝ, ∀ t : ℝ,
      (∏ k ∈ S, bitFacR (Function.update p j t) k (f k)) = b * t + c := by
  by_cases hj : j ∈ S
  · let rest : ℝ := ∏ k ∈ S.erase j, bitFacR p k (f k)
    have hrest : ∀ t : ℝ,
        (∏ k ∈ S.erase j, bitFacR (Function.update p j t) k (f k)) = rest := fun t => by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [bitFacR, Function.update_of_ne hne]
    cases hf : f j
    · refine ⟨-rest, rest, fun t => ?_⟩
      rw [← Finset.mul_prod_erase S _ hj, hrest t]
      simp [bitFacR, hf]; ring
    · refine ⟨rest, 0, fun t => ?_⟩
      rw [← Finset.mul_prod_erase S _ hj, hrest t]
      simp [bitFacR, hf]; ring
  · refine ⟨0, ∏ k ∈ S, bitFacR p k (f k), fun t => ?_⟩
    simp only [zero_mul, zero_add]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hne : k ≠ j := fun h => hj (h ▸ hk)
    simp [bitFacR, Function.update_of_ne hne]

private lemma sum_affine {α : Type*} (s : Finset α) (g : α → ℝ → ℝ)
    (h : ∀ x ∈ s, ∃ b c : ℝ, ∀ t, g x t = b * t + c) :
    ∃ b c : ℝ, ∀ t, (∑ x ∈ s, g x t) = b * t + c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun _ => by simp⟩
  | @insert a s ha ih =>
    rcases h a (Finset.mem_insert_self a s) with ⟨ba, ca, hga⟩
    rcases ih (fun x hx => h x (Finset.mem_insert_of_mem hx)) with ⟨bs, cs, hgs⟩
    refine ⟨ba + bs, ca + cs, fun t => ?_⟩
    rw [Finset.sum_insert ha, hga t, hgs t]; ring

lemma polyFull_affine (p : Fin 7 → ℝ) (j : Fin 7) :
    ∃ b c : ℝ, ∀ t : ℝ, polyFull (Function.update p j t) = b * t + c := by
  unfold polyFull
  refine sum_affine Finset.univ _ fun x _ => ?_
  refine sum_affine (Finset.univ.erase x) _ fun y _ => ?_
  exact prod_bitFacR_affine ((Finset.univ.erase x).erase y) (fun k => P7.adj x k) p j

lemma polyX0_affine (p : Fin 7 → ℝ) (j : Fin 7) :
    ∃ b c : ℝ, ∀ t : ℝ, polyX0 (Function.update p j t) = b * t + c := by
  unfold polyX0
  refine sum_affine (Finset.univ.erase (0 : Fin 7)) _ fun y _ => ?_
  exact prod_bitFacR_affine ((Finset.univ.erase (0 : Fin 7)).erase y) (fun k => P7.adj 0 k) p j

private lemma corner0ToP_update (q : Fin 7 → ℝ) (j : Fin 7) (t : ℝ) :
    corner0ToP (Function.update q j t) =
      Function.update (corner0ToP q) j
        (if j = 0 then t else if P7.adj 0 j then 1 - t else t) := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp only [corner0ToP, Function.update_self]
    by_cases h0 : k = 0 <;> simp [h0]
  · simp only [corner0ToP, Function.update_of_ne hk]
    by_cases h0 : k = 0
    · subst h0; simp [Function.update_of_ne hk]
    · simp [h0]

lemma cubeSlopeObj_convexQuad (c_ub c_lb c50 slope : ℝ) (hc50 : 0 ≤ c50)
    (q : Fin 7 → ℝ) (j : Fin 7) :
    ∃ a b c : ℝ, 0 ≤ a ∧ ∀ t : ℝ,
      cubeSlopeObj c_ub c_lb c50 slope (Function.update q j t) = a * t ^ 2 + b * t + c := by
  rcases polyFull_affine (corner0ToP q) j with ⟨bf, cf, hpf⟩
  rcases polyX0_affine (corner0ToP q) j with ⟨bx, cx, hpx⟩
  let S2rest : ℝ := ∑ k ∈ (Finset.univ.erase (0 : Fin 7)).erase j, (q k) ^ 2
  let S1rest : ℝ := ∑ k ∈ (Finset.univ.erase (0 : Fin 7)).erase j, q k
  have hS2 : ∀ t : ℝ,
      (∑ k ∈ Finset.univ.erase (0 : Fin 7), (Function.update q j t k) ^ 2) =
      (if j = 0 then 0 else t ^ 2) +
        (if j = 0 then ∑ k ∈ Finset.univ.erase (0 : Fin 7), (q k) ^ 2 else S2rest) := by
    intro t
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    · have hjmem : j ∈ Finset.univ.erase (0 : Fin 7) := Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩
      simp only [hj0, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ hjmem]
      simp only [Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have hS1 : ∀ t : ℝ,
      (∑ k ∈ Finset.univ.erase (0 : Fin 7), Function.update q j t k) =
      (if j = 0 then 0 else t) +
        (if j = 0 then ∑ k ∈ Finset.univ.erase (0 : Fin 7), q k else S1rest) := by
    intro t
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    · have hjmem : j ∈ Finset.univ.erase (0 : Fin 7) := Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩
      simp only [hj0, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ hjmem]
      simp only [Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  by_cases hj0 : j = 0
  · refine ⟨0, c_ub * (bf - bx) + c_lb * bx,
      c_ub * (cf - cx) - c_lb * (6 - cx) +
      c50 * (∑ k ∈ Finset.univ.erase (0 : Fin 7), (q k) ^ 2) +
      slope * (∑ k ∈ Finset.univ.erase (0 : Fin 7), q k), le_refl 0, fun t => ?_⟩
    unfold cubeSlopeObj
    rw [corner0ToP_update, if_pos hj0, hpf t, hpx t, hS2 t, hS1 t]
    simp only [hj0, ↓reduceIte]; ring
  · by_cases hadj : P7.adj 0 j = true
    · refine ⟨c50, -(c_ub * (bf - bx) + c_lb * bx) + slope,
        c_ub * (bf + cf - bx - cx) - c_lb * (6 - bx - cx) + c50 * S2rest + slope * S1rest, hc50, fun t => ?_⟩
      unfold cubeSlopeObj
      rw [corner0ToP_update, if_neg hj0, if_pos hadj, hpf (1 - t), hpx (1 - t), hS2 t, hS1 t]
      simp only [hj0, ↓reduceIte]; ring
    · refine ⟨c50, c_ub * (bf - bx) + c_lb * bx + slope,
        c_ub * (cf - cx) - c_lb * (6 - cx) + c50 * S2rest + slope * S1rest, hc50, fun t => ?_⟩
      unfold cubeSlopeObj
      rw [corner0ToP_update, if_neg hj0, if_neg hadj, hpf t, hpx t, hS2 t, hS1 t]
      simp only [hj0, ↓reduceIte]; ring

/-! ### 3. Fast Pure-`Int` Kernel Evaluators (`decide +kernel`) & Exact Soundness Bridges -/

/-- Exact integer scaled `bitFac`: `num` if `b = true`, `K - num` if `b = false`. -/
def bitFacInt (K : Int) (num : Int) (b : Bool) : Int :=
  if b then num else K - num

/-- Fast list-based exact integer evaluator for `K^5 * polyFull (nums / K)`. -/
def polyFullInt (K : Int) (nums : Fin 7 → Int) : Int :=
  ((List.finRange 7).map fun x =>
    (((List.finRange 7).filter (fun y => y != x)).map fun y =>
      (((List.finRange 7).filter (fun k => k != x && k != y)).map fun k =>
        bitFacInt K (nums k) (P7.adj x k)).prod).sum).sum

/-- Fast list-based exact integer evaluator for `K^5 * polyX0 (nums / K)`. -/
def polyX0Int (K : Int) (nums : Fin 7 → Int) : Int :=
  (((List.finRange 7).filter (fun y => y != 0)).map fun y =>
    (((List.finRange 7).filter (fun k => k != 0 && k != y)).map fun k =>
      bitFacInt K (nums k) (P7.adj 0 k)).prod).sum

private lemma list_finRange_sum_eq {α : Type*} [AddCommMonoid α] (f : Fin 7 → α) :
    ((List.finRange 7).map f).sum = ∑ x : Fin 7, f x := by
  have h : (List.finRange 7).toFinset = Finset.univ := by ext x; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange 7), h]

private lemma list_finRange_erase_sum_eq {α : Type*} [AddCommMonoid α] (x : Fin 7) (f : Fin 7 → α) :
    (((List.finRange 7).filter (fun y => y != x)).map f).sum = ∑ y ∈ Finset.univ.erase x, f y := by
  rw [← List.sum_toFinset _ ((List.nodup_finRange 7).filter _)]
  congr 1; ext y; simp

private lemma list_finRange_erase2_prod_eq {α : Type*} [CommMonoid α] (x y : Fin 7) (f : Fin 7 → α) :
    (((List.finRange 7).filter (fun k => k != x && k != y)).map f).prod =
      ∏ k ∈ (Finset.univ.erase x).erase y, f k := by
  rw [← List.prod_toFinset _ ((List.nodup_finRange 7).filter _)]
  congr 1; ext k; simp [and_comm]

private lemma card_erase2_fin7 {x y : Fin 7} (hxy : y ≠ x) :
    ((Finset.univ.erase x).erase y).card = 5 := by
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin]

lemma polyFullInt_cast {K : Int} (hK : (K : ℝ) ≠ 0) (nums : Fin 7 → Int) :
    (polyFullInt K nums : ℝ) = (K : ℝ) ^ 5 * polyFull (fun j => (nums j : ℝ) / (K : ℝ)) := by
  unfold polyFullInt polyFull
  rw [list_finRange_sum_eq]
  simp_rw [list_finRange_erase_sum_eq, list_finRange_erase2_prod_eq]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hxy : y ≠ x := (Finset.mem_erase.mp hy).1
  have hcard : ((Finset.univ.erase x).erase y).card = 5 := card_erase2_fin7 hxy
  have hfac : ∀ k : Fin 7, (bitFacInt K (nums k) (P7.adj x k) : ℝ) =
      (K : ℝ) * bitFacR (fun j => (nums j : ℝ) / (K : ℝ)) k (P7.adj x k) := fun k => by
    cases P7.adj x k <;> simp [bitFacInt, bitFacR] <;> field_simp [hK]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, hcard]

lemma polyX0Int_cast {K : Int} (hK : (K : ℝ) ≠ 0) (nums : Fin 7 → Int) :
    (polyX0Int K nums : ℝ) = (K : ℝ) ^ 5 * polyX0 (fun j => (nums j : ℝ) / (K : ℝ)) := by
  unfold polyX0Int polyX0
  rw [list_finRange_erase_sum_eq]
  simp_rw [list_finRange_erase2_prod_eq]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hxy : y ≠ 0 := (Finset.mem_erase.mp hy).1
  have hcard : ((Finset.univ.erase (0 : Fin 7)).erase y).card = 5 := card_erase2_fin7 hxy
  have hfac : ∀ k : Fin 7, (bitFacInt K (nums k) (P7.adj 0 k) : ℝ) =
      (K : ℝ) * bitFacR (fun j => (nums j : ℝ) / (K : ℝ)) k (P7.adj 0 k) := fun k => by
    cases P7.adj 0 k <;> simp [bitFacInt, bitFacR] <;> field_simp [hK]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, hcard]

/-- Pure-kernel Pass-1 checker: verifies `polyFull p ≤ Mnum / Mden` on `∏ [A_j/K, B_j/K]`
by testing all 128 corners in exact integer arithmetic (`Mden * polyFullInt ≤ Mnum * K^5`). -/
def checkPass1Box (K : Int) (A B : Fin 7 → Int) (Mnum Mden : Int) : Bool :=
  (List.finRange 128).all fun mask =>
    let nums : Fin 7 → Int := fun j => if ((mask.val >>> j.val) &&& 1) != 0 then B j else A j
    decide (Mden * polyFullInt K nums ≤ Mnum * K ^ 5)

/-- Soundness of `checkPass1Box`: if `checkPass1Box K A B Mnum Mden = true`, then
`polyFull p ≤ Mnum / Mden` for EVERY `p` in the box `∏ [A_j/K, B_j/K]`. -/
theorem pass1Box_sound {K : Int} (hK : 0 < K) (A B : Fin 7 → Int)
    {Mnum Mden : Int} (hMden : 0 < Mden)
    (hok : checkPass1Box K A B Mnum Mden = true) :
    ∀ p : Fin 7 → ℝ,
      (∀ j : Fin 7, (A j : ℝ) / (K : ℝ) ≤ p j ∧ p j ≤ (B j : ℝ) / (K : ℝ)) →
      polyFull p ≤ (Mnum : ℝ) / (Mden : ℝ) := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hMR : (0 : ℝ) < (Mden : ℝ) := by exact_mod_cast hMden
  refine convexQuad7_le_of_corners polyFull
    (fun j => (A j : ℝ) / (K : ℝ)) (fun j => (B j : ℝ) / (K : ℝ)) ((Mnum : ℝ) / (Mden : ℝ)) ?_ ?_
  · intro p j
    rcases polyFull_affine p j with ⟨b, c, h⟩
    exact ⟨0, b, c, le_refl 0, fun t => by simp [h t]⟩
  · intro mask
    have hmem : mask ∈ List.finRange 128 := List.mem_finRange mask
    unfold checkPass1Box at hok
    rw [List.all_eq_true] at hok
    have hdec := hok mask hmem
    simp only [decide_eq_true_eq] at hdec
    let nums : Fin 7 → Int := fun j => if ((mask.val >>> j.val) &&& 1) != 0 then B j else A j
    have hpt : (fun j : Fin 7 => if ((mask.val >>> j.val) &&& 1) != 0 then (B j : ℝ) / (K : ℝ) else (A j : ℝ) / (K : ℝ)) =
        fun j : Fin 7 => (nums j : ℝ) / (K : ℝ) := by
      funext j; dsimp [nums]; split_ifs <;> rfl
    rw [hpt]
    have hcast : (Mden : ℝ) * (polyFullInt K nums : ℝ) ≤ (Mnum : ℝ) * (K : ℝ) ^ 5 := by
      exact_mod_cast hdec
    rw [polyFullInt_cast (ne_of_gt hKR) nums] at hcast
    have hK5 : (0 : ℝ) < (K : ℝ) ^ 5 := pow_pos hKR 5
    rw [le_div_iff₀ hMR]
    have h1 : (Mden : ℝ) * polyFull (fun j => (nums j : ℝ) / (K : ℝ)) * (K : ℝ) ^ 5 ≤
        (Mnum : ℝ) * (K : ℝ) ^ 5 := by linarith
    have h2 : polyFull (fun j => (nums j : ℝ) / (K : ℝ)) * (Mden : ℝ) * (K : ℝ) ^ 5 ≤
        (Mnum : ℝ) * (K : ℝ) ^ 5 := by linarith
    exact le_of_mul_le_mul_right h2 hK5

/-- Pure-kernel Cube-Slope checker at corner 0:
checks `cubeSlopeObj (6/5) (4/5) (1/6) (sNum / sDen) q ≤ 0` on `[0, 1] × [0, hiNum / K]^6`
by testing all 128 corners in exact integer arithmetic (common denominator `30 * sDen * K^5`). -/
def checkCubeSlopeBox (K hiNum sNum sDen : Int) : Bool :=
  (List.finRange 128).all fun mask =>
    let q : Fin 7 → Int := fun j =>
      if ((mask.val >>> j.val) &&& 1) != 0 then (if j = 0 then K else hiNum) else 0
    let p : Fin 7 → Int := fun k =>
      if k = 0 then q 0 else if P7.adj 0 k then K - q k else q k
    let pf : Int := polyFullInt K p
    let px : Int := polyX0Int K p
    let s2 : Int := (((List.finRange 7).filter (fun k => k != 0)).map fun k => q k * q k).sum
    let s1 : Int := (((List.finRange 7).filter (fun k => k != 0)).map fun k => q k).sum
    -- Multiply `cubeSlopeObj (6/5) (4/5) (1/6) (sNum/sDen)` by `30 * sDen * K^5`:
    --   `36 * sDen * (pf - px) - 24 * sDen * (6 * K^5 - px) + 5 * sDen * K^3 * s2 + 30 * sNum * K^4 * s1 ≤ 0`
    decide (36 * sDen * (pf - px) - 24 * sDen * (6 * K ^ 5 - px) +
            5 * sDen * K ^ 3 * s2 + 30 * sNum * K ^ 4 * s1 ≤ 0)

/-- Soundness of `checkCubeSlopeBox`: if `checkCubeSlopeBox K hiNum sNum sDen = true`,
then `cubeSlopeObj (6/5) (4/5) (1/6) (sNum/sDen) q ≤ 0` for EVERY `q` with
`0 ≤ q 0 ≤ 1` and `0 ≤ q k ≤ hiNum / K` (`k ≠ 0`). -/
theorem cubeSlopeBox_sound {K hiNum sNum sDen : Int} (hK : 0 < K) (hsDen : 0 < sDen)
    (hok : checkCubeSlopeBox K hiNum sNum sDen = true) :
    ∀ q : Fin 7 → ℝ,
      (0 ≤ q 0 ∧ q 0 ≤ 1) →
      (∀ k : Fin 7, k ≠ 0 → 0 ≤ q k ∧ q k ≤ (hiNum : ℝ) / (K : ℝ)) →
      cubeSlopeObj (6 / 5) (4 / 5) (1 / 6) ((sNum : ℝ) / (sDen : ℝ)) q ≤ 0 := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsR : (0 : ℝ) < (sDen : ℝ) := by exact_mod_cast hsDen
  let lo : Fin 7 → ℝ := fun _ => 0
  let hi : Fin 7 → ℝ := fun j => if j = 0 then 1 else (hiNum : ℝ) / (K : ℝ)
  intro q hq0 hqk
  have hbox : ∀ j : Fin 7, lo j ≤ q j ∧ q j ≤ hi j := fun j => by
    by_cases hj : j = 0
    · subst hj; simpa [lo, hi] using hq0
    · simpa [lo, hi, hj] using hqk j hj
  refine convexQuad7_le_of_corners
    (cubeSlopeObj (6 / 5) (4 / 5) (1 / 6) ((sNum : ℝ) / (sDen : ℝ))) lo hi 0
    (cubeSlopeObj_convexQuad (6 / 5) (4 / 5) (1 / 6) ((sNum : ℝ) / (sDen : ℝ)) (by norm_num))
    ?_ q hbox
  intro mask
  have hmem : mask ∈ List.finRange 128 := List.mem_finRange mask
  unfold checkCubeSlopeBox at hok
  rw [List.all_eq_true] at hok
  have hdec := hok mask hmem
  simp only [decide_eq_true_eq] at hdec
  let qI : Fin 7 → Int := fun j =>
    if ((mask.val >>> j.val) &&& 1) != 0 then (if j = 0 then K else hiNum) else 0
  let pI : Fin 7 → Int := fun k =>
    if k = 0 then qI 0 else if P7.adj 0 k then K - qI k else qI k
  have hqR : (fun j : Fin 7 => if ((mask.val >>> j.val) &&& 1) != 0 then hi j else lo j) =
      fun j : Fin 7 => (qI j : ℝ) / (K : ℝ) := by
    funext j; dsimp [qI, lo, hi]
    split_ifs <;> simp [div_self (ne_of_gt hKR)]
  have hpR : corner0ToP (fun j => (qI j : ℝ) / (K : ℝ)) = fun k => (pI k : ℝ) / (K : ℝ) := by
    funext k; dsimp [corner0ToP, pI]
    split_ifs
    · rfl
    · push_cast; field_simp [ne_of_gt hKR]
    · rfl
  rw [hqR]
  unfold cubeSlopeObj
  rw [hpR]
  have hpf := polyFullInt_cast (ne_of_gt hKR) pI
  have hpx := polyX0Int_cast (ne_of_gt hKR) pI
  have hs2_cast :
      ((((List.finRange 7).filter (fun k => k != 0)).map fun k => qI k * qI k).sum : ℝ) =
      (K : ℝ) ^ 2 * ∑ k ∈ Finset.univ.erase (0 : Fin 7), ((qI k : ℝ) / (K : ℝ)) ^ 2 := by
    rw [list_finRange_erase_sum_eq]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [ne_of_gt hKR]
  have hs1_cast :
      ((((List.finRange 7).filter (fun k => k != 0)).map fun k => qI k).sum : ℝ) =
      (K : ℝ) * ∑ k ∈ Finset.univ.erase (0 : Fin 7), ((qI k : ℝ) / (K : ℝ)) := by
    rw [list_finRange_erase_sum_eq]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [ne_of_gt hKR]
  have hdecR :
      36 * (sDen : ℝ) * ((polyFullInt K pI : ℝ) - (polyX0Int K pI : ℝ)) -
      24 * (sDen : ℝ) * (6 * (K : ℝ) ^ 5 - (polyX0Int K pI : ℝ)) +
      5 * (sDen : ℝ) * (K : ℝ) ^ 3 * ((((List.finRange 7).filter (fun k => k != 0)).map fun k => qI k * qI k).sum : ℝ) +
      30 * (sNum : ℝ) * (K : ℝ) ^ 4 * ((((List.finRange 7).filter (fun k => k != 0)).map fun k => qI k).sum : ℝ) ≤ 0 := by
    exact_mod_cast hdec
  rw [hpf, hpx, hs2_cast, hs1_cast] at hdecR
  have hfac_pos : (0 : ℝ) < 30 * (sDen : ℝ) * (K : ℝ) ^ 5 := by positivity
  have hid :
      (30 * (sDen : ℝ) * (K : ℝ) ^ 5) *
        ((6 / 5 : ℝ) * (polyFull (fun k => (pI k : ℝ) / (K : ℝ)) - polyX0 (fun k => (pI k : ℝ) / (K : ℝ))) -
         (4 / 5 : ℝ) * (6 - polyX0 (fun k => (pI k : ℝ) / (K : ℝ))) +
         (1 / 6 : ℝ) * (∑ k ∈ Finset.univ.erase (0 : Fin 7), ((qI k : ℝ) / (K : ℝ)) ^ 2) +
         ((sNum : ℝ) / (sDen : ℝ)) * (∑ k ∈ Finset.univ.erase (0 : Fin 7), (qI k : ℝ) / (K : ℝ))) =
      36 * (sDen : ℝ) * ((K : ℝ) ^ 5 * polyFull (fun k => (pI k : ℝ) / (K : ℝ)) - (K : ℝ) ^ 5 * polyX0 (fun k => (pI k : ℝ) / (K : ℝ))) -
      24 * (sDen : ℝ) * (6 * (K : ℝ) ^ 5 - (K : ℝ) ^ 5 * polyX0 (fun k => (pI k : ℝ) / (K : ℝ))) +
      5 * (sDen : ℝ) * (K : ℝ) ^ 3 * ((K : ℝ) ^ 2 * ∑ k ∈ Finset.univ.erase (0 : Fin 7), ((qI k : ℝ) / (K : ℝ)) ^ 2) +
      30 * (sNum : ℝ) * (K : ℝ) ^ 4 * ((K : ℝ) * ∑ k ∈ Finset.univ.erase (0 : Fin 7), (qI k : ℝ) / (K : ℝ)) := by
    field_simp [ne_of_gt hsR]
    ring
  have hmul : (30 * (sDen : ℝ) * (K : ℝ) ^ 5) *
      ((6 / 5 : ℝ) * (polyFull (fun k => (pI k : ℝ) / (K : ℝ)) - polyX0 (fun k => (pI k : ℝ) / (K : ℝ))) -
       (4 / 5 : ℝ) * (6 - polyX0 (fun k => (pI k : ℝ) / (K : ℝ))) +
       (1 / 6 : ℝ) * (∑ k ∈ Finset.univ.erase (0 : Fin 7), ((qI k : ℝ) / (K : ℝ)) ^ 2) +
       ((sNum : ℝ) / (sDen : ℝ)) * (∑ k ∈ Finset.univ.erase (0 : Fin 7), (qI k : ℝ) / (K : ℝ))) ≤
      (30 * (sDen : ℝ) * (K : ℝ) ^ 5) * 0 := by
    rw [hid, mul_zero]; exact hdecR
  exact le_of_mul_le_mul_left hmul hfac_pos

end Paley7T6Inducibility.Bernstein
