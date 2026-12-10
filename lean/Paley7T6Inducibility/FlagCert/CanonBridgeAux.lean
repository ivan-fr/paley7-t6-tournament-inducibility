import Paley7T6Inducibility.Defs
import Paley7T6Inducibility.Classify7
import Paley7T6Inducibility.FlagCert.Params
import Paley7T6Inducibility.FlagCert.Shard01
import Paley7T6Inducibility.FlagCert.Shard02
import Paley7T6Inducibility.FlagCert.Shard03
import Paley7T6Inducibility.FlagCert.Shard04
import Paley7T6Inducibility.FlagCert.Shard05
import Paley7T6Inducibility.FlagCert.Shard06
import Paley7T6Inducibility.FlagCert.Shard07
import Paley7T6Inducibility.FlagCert.Shard08
import Paley7T6Inducibility.FlagCert.Shard09
import Paley7T6Inducibility.FlagCert.Shard10
import Paley7T6Inducibility.FlagCert.Shard11
import Paley7T6Inducibility.FlagCert.Shard12
import Mathlib.Tactic

/-!
# Canonical Position Bridge (`Perm (Fin 7)` Averaging)

Connects the fast kernel evaluator `hostCertLHS H` (verified on all 456 canonical hosts
by `Shard01`..`Shard12`) to the canonical 1-position evaluator `canonTerm (H.induced e)`
summed over all `e : Equiv.Perm (Fin 7)`:
  `∑ e : Equiv.Perm (Fin 7), canonTerm (H.induced e e.injective) = 20 * hostCertLHS H`.

Immediate consequences:
1. `sum_perm_canonTerm_iso`: Isomorphism invariance of the `S₇`-sum.
2. `all_tourn7_canon_bound`: Every `H : Tournament 7` satisfies
   `∑ e : Equiv.Perm (Fin 7), canonTerm (H.induced e e.injective) ≤ 20 * certBoundNum`.
-/

namespace Paley7T6Inducibility.FlagCert

set_option maxRecDepth 4000

/-- Combining all 12 pure-kernel shards yields the exact certificate inequality on all 456 hosts. -/
theorem host7_cert_all (hi : Fin 456) : hostCertLHS (host7 hi) ≤ certBoundNum := by
  have hrange : ∀ start len : Nat, checkHostRange start len = true →
      start ≤ hi.val → hi.val < start + len → hostCertLHS (host7 hi) ≤ certBoundNum := by
    intro start len hchk hlo hhi
    unfold checkHostRange at hchk
    simp only [List.all_eq_true, List.mem_finRange, forall_true_left] at hchk
    have hc := hchk ⟨hi.val - start, by omega⟩
    dsimp only at hc
    have heq : start + (hi.val - start) = hi.val := by omega
    simp only [heq, hi.isLt, ↓reduceDIte, decide_eq_true_eq] at hc
    exact hc
  by_cases h0 : hi.val < 38
  · exact hrange 0 38 shard01_ok (by omega) h0
  by_cases h1 : hi.val < 76
  · exact hrange 38 38 shard02_ok (by omega) h1
  by_cases h2 : hi.val < 114
  · exact hrange 76 38 shard03_ok (by omega) h2
  by_cases h3 : hi.val < 152
  · exact hrange 114 38 shard04_ok (by omega) h3
  by_cases h4 : hi.val < 190
  · exact hrange 152 38 shard05_ok (by omega) h4
  by_cases h5 : hi.val < 228
  · exact hrange 190 38 shard06_ok (by omega) h5
  by_cases h6 : hi.val < 266
  · exact hrange 228 38 shard07_ok (by omega) h6
  by_cases h7 : hi.val < 304
  · exact hrange 266 38 shard08_ok (by omega) h7
  by_cases h8 : hi.val < 342
  · exact hrange 304 38 shard09_ok (by omega) h8
  by_cases h9 : hi.val < 380
  · exact hrange 342 38 shard10_ok (by omega) h9
  by_cases h10 : hi.val < 418
  · exact hrange 380 38 shard11_ok (by omega) h10
  exact hrange 418 38 shard12_ok (by omega) (by omega)

def bbit (b : Bool) : Nat := if b then 1 else 0

/-- Exact predicate: vertices `0..4` of `H : Tournament 7` match `T₁₁` in exact canonical order. -/
def isCanonT11 (H : Tournament 7) : Bool :=
  (List.finRange 5).all fun a =>
    (List.finRange 5).all fun b =>
      H.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ == T11.adj a b

lemma isCanonT11_iff (H : Tournament 7) :
    isCanonT11 H = true ↔
      ∀ a b : Fin 5, H.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = T11.adj a b := by
  unfold isCanonT11
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq]

/-- Pair stability weight `140*bv + 1680*ba + 200*bal` for vertices `5, 6` relative to canonical `0..4`. -/
def canonPairPhi (H : Tournament 7) : Int :=
  let su := bbit (H.adj 5 0) + (bbit (H.adj 5 1) <<< 1) + (bbit (H.adj 5 2) <<< 2) +
            (bbit (H.adj 5 3) <<< 3) + (bbit (H.adj 5 4) <<< 4)
  let sv := bbit (H.adj 6 0) + (bbit (H.adj 6 1) <<< 1) + (bbit (H.adj 6 2) <<< 2) +
            (bbit (H.adj 6 3) <<< 3) + (bbit (H.adj 6 4) <<< 4)
  let pu := sigToPart.getD su 7
  let pv := sigToPart.getD sv 7
  let gu : Int := if pu < 7 then 1 else 0
  let gv : Int := if pv < 7 then 1 else 0
  let bv : Int := (1 - gu) + (1 - gv)
  let ba : Int :=
    if hp : pu < 7 ∧ pv < 7 then
      if pu ≠ pv ∧ H.adj 5 6 ≠ P7.adj ⟨pu, hp.1⟩ ⟨pv, hp.2⟩ then 1 else 0
    else 0
  let same : Int := if pu < 7 ∧ pu = pv then 1 else 0
  let bal : Int := 14 * same - 2 * (gu + gv) + 2
  140 * bv + 1680 * ba + 200 * bal

/-- Canonical single-position SOS evaluation for block 0 (`t=1, m=4`). -/
def canonBlk0Val (H : Tournament 7) (v : Array Int) : Int :=
  let m1 := bbit (H.adj 0 1) + (bbit (H.adj 0 2) <<< 1) + (bbit (H.adj 0 3) <<< 2) +
            (bbit (H.adj 1 2) <<< 3) + (bbit (H.adj 1 3) <<< 4) + (bbit (H.adj 2 3) <<< 5)
  let m2 := bbit (H.adj 0 4) + (bbit (H.adj 0 5) <<< 1) + (bbit (H.adj 0 6) <<< 2) +
            (bbit (H.adj 4 5) <<< 3) + (bbit (H.adj 4 6) <<< 4) + (bbit (H.adj 5 6) <<< 5)
  (v.getD (blk0Cls.getD m1 0) 0) * (v.getD (blk0Cls.getD m2 0) 0)

def canonBlk0 (H : Tournament 7) : Int :=
  ∑ r : Fin blkVecs0.size, canonBlk0Val H (blkVecs0[r])

/-- Canonical single-position SOS evaluation for a `(t=3, m=5)` block. -/
def isSigma3 (H : Tournament 7) (sigmaMask : Nat) : Bool :=
  let sa := Tournament.ofBitmask 3 sigmaMask
  (H.adj 0 1 == sa.adj 0 1) && (H.adj 0 2 == sa.adj 0 2) && (H.adj 1 2 == sa.adj 1 2)

def canonBlk35Val (H : Tournament 7) (cls : Array Nat) (v : Array Int) : Int :=
  let e1 := bbit (H.adj 0 3) + (bbit (H.adj 1 3) <<< 1) + (bbit (H.adj 2 3) <<< 2) +
            (bbit (H.adj 0 4) <<< 3) + (bbit (H.adj 1 4) <<< 4) + (bbit (H.adj 2 4) <<< 5) +
            (bbit (H.adj 3 4) <<< 6)
  let e2 := bbit (H.adj 0 5) + (bbit (H.adj 1 5) <<< 1) + (bbit (H.adj 2 5) <<< 2) +
            (bbit (H.adj 0 6) <<< 3) + (bbit (H.adj 1 6) <<< 4) + (bbit (H.adj 2 6) <<< 5) +
            (bbit (H.adj 5 6) <<< 6)
  (v.getD (cls.getD e1 0) 0) * (v.getD (cls.getD e2 0) 0)

def canonBlk35 (H : Tournament 7) (sigmaMask : Nat) (cls : Array Nat) (vecs : Array (Array Int)) : Int :=
  if isSigma3 H sigmaMask then
    ∑ r : Fin vecs.size, canonBlk35Val H cls (vecs[r])
  else 0

/-- Exact predicate: vertices `0..5` of `H : Tournament 7` match `T₆(P₇)` in exact canonical order. -/
def isCanonT6 (H : Tournament 7) : Bool :=
  (List.finRange 6).all fun a =>
    (List.finRange 6).all fun b =>
      H.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ == T6P7.adj a b

lemma isCanonT6_iff (H : Tournament 7) :
    isCanonT6 H = true ↔
      ∀ a b : Fin 6, H.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = T6P7.adj a b := by
  unfold isCanonT6
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq]

/-- Sum of all 3 active canonical single-position SOS blocks on `H : Tournament 7`. -/
def canonAllSOS (H : Tournament 7) : Int :=
  canonBlk0 H +
  canonBlk35 H blk1SigmaMask blk1Cls blkVecs1 +
  canonBlk35 H blk2SigmaMask blk2Cls blkVecs2

/-- Total canonical single-position term whose sum over `e : Perm (Fin 7)` equals `60 * hostCertLHS H`. -/
def canonTerm (H : Tournament 7) : Int :=
  (if isCanonT11 H then (3600 * canonPairPhi H - 1260) * (certScale * certScale) else 0)
  + ((if isCanonT6 H then 16800 * 2801 else 0) - 8400) * (certScale * certScale)
  + 420 * canonAllSOS H

/-- The `S₇`-averaged `canonTerm` is manifestly invariant under tournament isomorphism. -/
lemma sum_perm_canonTerm_iso {H₁ H₂ : Tournament 7} (h : H₁.IsIso H₂) :
    (∑ e : Equiv.Perm (Fin 7), canonTerm (H₁.induced e e.injective)) =
    (∑ e : Equiv.Perm (Fin 7), canonTerm (H₂.induced e e.injective)) := by
  rcases h with ⟨f, hf⟩
  have hpoint : ∀ e : Equiv.Perm (Fin 7),
      H₁.induced e e.injective = H₂.induced (e.trans f) (e.trans f).injective := by
    intro e
    cases H₁ with | mk adj1 irr1 tot1 =>
    cases H₂ with | mk adj2 irr2 tot2 =>
    simp only [Tournament.induced, Tournament.mk.injEq]
    funext i j
    exact hf (e i) (e j)
  calc (∑ e : Equiv.Perm (Fin 7), canonTerm (H₁.induced e e.injective))
      = ∑ e : Equiv.Perm (Fin 7), canonTerm (H₂.induced (e.trans f) (e.trans f).injective) := by
          refine Finset.sum_congr rfl fun e _ => ?_; rw [hpoint e]
    _ = ∑ e : Equiv.Perm (Fin 7), canonTerm (H₂.induced e e.injective) := by
          let Φ : Equiv.Perm (Fin 7) ≃ Equiv.Perm (Fin 7) :=
            { toFun := fun e => e.trans f
              invFun := fun e => e.trans f.symm
              left_inv := fun e => by ext x; simp
              right_inv := fun e => by ext x; simp }
          exact Fintype.sum_equiv Φ _ _ (fun _ => rfl)

/-- Helper: `blk0Cls` is invariant under all 6 permutations of `{1, 2, 3}` fixing `0`. -/
lemma blk0Cls_perm_inv (H : Tournament 7) (p0 a1 a2 a3 b1 b2 b3 : Fin 7)
    (hset : ({a1, a2, a3} : Finset (Fin 7)) = {b1, b2, b3})
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb23 : b2 ≠ b3) :
    blk0Cls.getD
      (bbit (H.adj p0 a1) + (bbit (H.adj p0 a2) <<< 1) + (bbit (H.adj p0 a3) <<< 2) +
       (bbit (H.adj a1 a2) <<< 3) + (bbit (H.adj a1 a3) <<< 4) + (bbit (H.adj a2 a3) <<< 5)) 0 =
    blk0Cls.getD
      (bbit (H.adj p0 b1) + (bbit (H.adj p0 b2) <<< 1) + (bbit (H.adj p0 b3) <<< 2) +
       (bbit (H.adj b1 b2) <<< 3) + (bbit (H.adj b1 b3) <<< 4) + (bbit (H.adj b2 b3) <<< 5)) 0 := by
  have hmem1 : b1 ∈ ({a1, a2, a3} : Finset (Fin 7)) := by rw [hset]; simp
  have hmem2 : b2 ∈ ({a1, a2, a3} : Finset (Fin 7)) := by rw [hset]; simp
  have hmem3 : b3 ∈ ({a1, a2, a3} : Finset (Fin 7)) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2 hmem3
  have hswap23 : ∀ x y z : Fin 7, y ≠ z →
      blk0Cls.getD
        (bbit (H.adj p0 x) + (bbit (H.adj p0 z) <<< 1) + (bbit (H.adj p0 y) <<< 2) +
         (bbit (H.adj x z) <<< 3) + (bbit (H.adj x y) <<< 4) + (bbit (H.adj z y) <<< 5)) 0 =
      blk0Cls.getD
        (bbit (H.adj p0 x) + (bbit (H.adj p0 y) <<< 1) + (bbit (H.adj p0 z) <<< 2) +
         (bbit (H.adj x y) <<< 3) + (bbit (H.adj x z) <<< 4) + (bbit (H.adj y z) <<< 5)) 0 := by
    intro x y z hyz
    have hyz' := H.total z y (Ne.symm hyz)
    rw [hyz']
    set c0 := H.adj p0 x; set c1 := H.adj p0 y; set c2 := H.adj p0 z
    set c3 := H.adj x y; set c4 := H.adj x z; set c5 := H.adj y z
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> decide
  have hswap12 : ∀ x y z : Fin 7, x ≠ y →
      blk0Cls.getD
        (bbit (H.adj p0 y) + (bbit (H.adj p0 x) <<< 1) + (bbit (H.adj p0 z) <<< 2) +
         (bbit (H.adj y x) <<< 3) + (bbit (H.adj y z) <<< 4) + (bbit (H.adj x z) <<< 5)) 0 =
      blk0Cls.getD
        (bbit (H.adj p0 x) + (bbit (H.adj p0 y) <<< 1) + (bbit (H.adj p0 z) <<< 2) +
         (bbit (H.adj x y) <<< 3) + (bbit (H.adj x z) <<< 4) + (bbit (H.adj y z) <<< 5)) 0 := by
    intro x y z hxy
    have hxy' := H.total y x (Ne.symm hxy)
    rw [hxy']
    set c0 := H.adj p0 x; set c1 := H.adj p0 y; set c2 := H.adj p0 z
    set c3 := H.adj x y; set c4 := H.adj x z; set c5 := H.adj y z
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> decide
  rcases hmem1 with h1 | h1 | h1 <;> rcases hmem2 with h2 | h2 | h2 <;> rcases hmem3 with h3 | h3 | h3
  all_goals rw [h1, h2, h3]
  all_goals try rfl
  all_goals try (exfalso; first | exact hb12 (h1.trans h2.symm) | exact hb13 (h1.trans h3.symm) | exact hb23 (h2.trans h3.symm))
  · exact (hswap23 a1 a2 a3 ha23).symm
  · exact (hswap12 a1 a2 a3 ha12).symm
  · exact (hswap12 a1 a2 a3 ha12).symm.trans (hswap23 a2 a1 a3 ha13).symm
  · exact (hswap23 a1 a2 a3 ha23).symm.trans (hswap12 a1 a3 a2 ha13).symm
  · exact ((hswap12 a1 a2 a3 ha12).symm.trans (hswap23 a2 a1 a3 ha13).symm).trans (hswap12 a2 a3 a1 ha23).symm

private lemma blk12Cls_swap_bool (c0 c1 c2 c3 c4 c5 c6 : Bool) :
    let e12 := bbit c0 + (bbit c1 <<< 1) + (bbit c2 <<< 2) +
               (bbit c3 <<< 3) + (bbit c4 <<< 4) + (bbit c5 <<< 5) +
               (bbit c6 <<< 6)
    let e21 := bbit c3 + (bbit c4 <<< 1) + (bbit c5 <<< 2) +
               (bbit c0 <<< 3) + (bbit c1 <<< 4) + (bbit c2 <<< 5) +
               (bbit (!c6) <<< 6)
    blk1Cls.getD e21 0 = blk1Cls.getD e12 0 ∧ blk2Cls.getD e21 0 = blk2Cls.getD e12 0 := by
  revert c0 c1 c2 c3 c4 c5 c6
  decide +kernel

/-- Helper: `blk1Cls` and `blk2Cls` are invariant under swapping the two unpinned vertices `u1, u2`. -/
lemma blk12Cls_swap (H : Tournament 7) (p0 p1 p2 u1 u2 : Fin 7) (h12 : u1 ≠ u2) :
    let e12 := bbit (H.adj p0 u1) + (bbit (H.adj p1 u1) <<< 1) + (bbit (H.adj p2 u1) <<< 2) +
               (bbit (H.adj p0 u2) <<< 3) + (bbit (H.adj p1 u2) <<< 4) + (bbit (H.adj p2 u2) <<< 5) +
               (bbit (H.adj u1 u2) <<< 6)
    let e21 := bbit (H.adj p0 u2) + (bbit (H.adj p1 u2) <<< 1) + (bbit (H.adj p2 u2) <<< 2) +
               (bbit (H.adj p0 u1) <<< 3) + (bbit (H.adj p1 u1) <<< 4) + (bbit (H.adj p2 u1) <<< 5) +
               (bbit (H.adj u2 u1) <<< 6)
    blk1Cls.getD e21 0 = blk1Cls.getD e12 0 ∧ blk2Cls.getD e21 0 = blk2Cls.getD e12 0 := by
  dsimp only
  rw [H.total u2 u1 (Ne.symm h12)]
  exact blk12Cls_swap_bool (H.adj p0 u1) (H.adj p1 u1) (H.adj p2 u1) (H.adj p0 u2) (H.adj p1 u2) (H.adj p2 u2) (H.adj u1 u2)

/-- Helper: `Array.foldl` of linear addition equals `Finset.sum`. -/
lemma array_foldl_add {α : Type*} (arr : Array α) (g : α → Int) (init : Int) :
    arr.foldl (fun s x => s + g x) init = init + ∑ i : Fin arr.size, g (arr[i]) := by
  rcases arr with ⟨l⟩
  rw [← Array.foldl_toList]
  change l.foldl (fun s x => s + g x) init = init + ∑ i : Fin l.length, g l[i]
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, List.length_cons, Fin.sum_univ_succ]
      rw [ih (init + g a)]
      change init + g a + ∑ i : Fin t.length, g t[i] = init + (g a + ∑ i : Fin t.length, g t[i])
      ring

/-- Helper: `List.flatMap` followed by `List.map` and `List.sum`. -/
lemma list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → Int) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Helper: `List.foldl` of linear addition equals `List.sum`. -/
lemma list_foldl_add {α : Type*} (l : List α) (g : α → Int) (init : Int) :
    l.foldl (fun s x => s + g x) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (init + g a)]
      ring

/-- Helper: symmetric `dotVecs` equals `2 * ∑ r, v[r][i1] * v[r][i2]`. -/
lemma dotVecs_eq_two_sum (vecs : Array (Array Int)) (i1 i2 : Nat) :
    vecs.foldl (fun s v => s + 2 * (v.getD i1 0) * (v.getD i2 0)) 0 =
      2 * ∑ r : Fin vecs.size, (vecs[r].getD i1 0) * (vecs[r].getD i2 0) := by
  rw [array_foldl_add, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_; ring

/-- Fiber count for block 0: given `p0 : Fin 7` and a 3+3 split `(V1, V2)` of `Fin 7 \ {p0}`,
exactly `36` permutations `e : Perm (Fin 7)` satisfy `e 0 = p0`, `{e 1, e 2, e 3} = V1`, `{e 4, e 5, e 6} = V2`. -/
lemma card_perm_blk0_fiber (p0 : Fin 7) (V1 V2 : Finset (Fin 7))
    (h1 : V1.card = 3) (h2 : V2.card = 3)
    (hp1 : p0 ∉ V1) (hp2 : p0 ∉ V2) (hd : Disjoint V1 V2) :
    (Finset.univ.filter (fun e : Equiv.Perm (Fin 7) =>
      e 0 = p0 ∧ ({e 1, e 2, e 3} : Finset (Fin 7)) = V1 ∧
      ({e 4, e 5, e 6} : Finset (Fin 7)) = V2)).card = 36 := by
  -- Biject with `(Fin 3 ≃ V1) × (Fin 3 ≃ V2)`!
  have hcard1 : Fintype.card V1 = 3 := by rw [Fintype.card_coe, h1]
  have hcard2 : Fintype.card V2 = 3 := by rw [Fintype.card_coe, h2]
  have hU : insert p0 (V1 ∪ V2) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [hp1, hp2]), Finset.card_union_of_disjoint hd, h1, h2]; simp
  let E1 : Fin 3 ≃ V1 := (Fintype.equivFinOfCardEq hcard1).symm
  let E2 : Fin 3 ≃ V2 := (Fintype.equivFinOfCardEq hcard2).symm
  have hprod_card : Fintype.card (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) = 36 := by decide
  rw [← hprod_card]
  refine Finset.card_bij
    (fun e he =>
      have he' := (Finset.mem_filter.mp he).2
      have hm1 : ∀ k : Fin 3, e ⟨k.val + 1, by omega⟩ ∈ V1 := fun k => by
        rw [← he'.2.1]; fin_cases k <;> simp
      have hm2 : ∀ k : Fin 3, e ⟨k.val + 4, by omega⟩ ∈ V2 := fun k => by
        rw [← he'.2.2]; fin_cases k <;> simp
      let f1 : Fin 3 → Fin 3 := fun k => E1.symm ⟨e ⟨k.val + 1, by omega⟩, hm1 k⟩
      let f2 : Fin 3 → Fin 3 := fun k => E2.symm ⟨e ⟨k.val + 4, by omega⟩, hm2 k⟩
      (Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp fun a b hab => by
         have := congrArg (fun x => (E1 x).val) hab
         simp only [f1, Equiv.apply_symm_apply] at this
         have hfin := e.injective this
         exact Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega)),
       Equiv.ofBijective f2 (Finite.injective_iff_bijective.mp fun a b hab => by
         have := congrArg (fun x => (E2 x).val) hab
         simp only [f2, Equiv.apply_symm_apply] at this
         have hfin := e.injective this
         exact Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega))))
    (fun _ _ => Finset.mem_univ _)
    ?_ ?_
  · intro e₁ he₁ e₂ he₂ heq
    rcases Prod.mk.inj heq with ⟨hq1, hq2⟩
    apply Equiv.ext; intro i
    have h1' := (Finset.mem_filter.mp he₁).2
    have h2' := (Finset.mem_filter.mp he₂).2
    fin_cases i
    all_goals dsimp only
    · exact h1'.1.trans h2'.1.symm
    · have := congrArg (fun p : Equiv.Perm (Fin 3) => (E1 (p 0)).val) hq1; simpa using this
    · have := congrArg (fun p : Equiv.Perm (Fin 3) => (E1 (p 1)).val) hq1; simpa using this
    · have := congrArg (fun p : Equiv.Perm (Fin 3) => (E1 (p 2)).val) hq1; simpa using this
    · have := congrArg (fun p : Equiv.Perm (Fin 3) => (E2 (p 0)).val) hq2; simpa using this
    · have := congrArg (fun p : Equiv.Perm (Fin 3) => (E2 (p 1)).val) hq2; simpa using this
    · have := congrArg (fun p : Equiv.Perm (Fin 3) => (E2 (p 2)).val) hq2; simpa using this
  · intro ⟨q1, q2⟩ _
    let f : Fin 7 → Fin 7 := fun i =>
      if hi0 : i.val = 0 then p0
      else if hi1 : i.val < 4 then (E1 (q1 ⟨i.val - 1, by omega⟩)).val
      else (E2 (q2 ⟨i.val - 4, by omega⟩)).val
    have hfinj : Function.Injective f := by
      intro a b hab
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · simp only [f, ha0, hb0, ↓reduceDIte] at hab
        split_ifs at hab with hb1
        · exact absurd (hab ▸ (E1 _).property) hp1
        · exact absurd (hab ▸ (E2 _).property) hp2
      · simp only [f, ha0, hb0, ↓reduceDIte] at hab
        split_ifs at hab with ha1
        · exact absurd (hab.symm ▸ (E1 _).property) hp1
        · exact absurd (hab.symm ▸ (E2 _).property) hp2
      · simp only [f, ha0, hb0, ↓reduceDIte] at hab
        by_cases ha1 : a.val < 4 <;> by_cases hb1 : b.val < 4
        · simp only [ha1, hb1, ↓reduceDIte] at hab
          have := q1.injective (E1.injective (Subtype.ext hab))
          exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
        · simp only [ha1, hb1, ↓reduceDIte] at hab
          exact absurd (Finset.disjoint_left.mp hd (E1 _).property (hab ▸ (E2 _).property)) id
        · simp only [ha1, hb1, ↓reduceDIte] at hab
          exact absurd (Finset.disjoint_left.mp hd (hab ▸ (E1 _).property) (E2 _).property) id
        · simp only [ha1, hb1, ↓reduceDIte] at hab
          have := q2.injective (E2.injective (Subtype.ext hab))
          exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
    let e : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have he0 : e 0 = p0 := by simp [e, f]
    have he1 : ({e 1, e 2, e 3} : Finset (Fin 7)) = V1 := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact (E1 _).property
      · rw [h1, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [e.injective.ne]
        · simp [e.injective.ne]
    have he2 : ({e 4, e 5, e 6} : Finset (Fin 7)) = V2 := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact (E2 _).property
      · rw [h2, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [e.injective.ne]
        · simp [e.injective.ne]
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0, he1, he2⟩, ?_⟩
    refine Prod.ext (Equiv.ext fun k => ?_) (Equiv.ext fun k => ?_)
    · change E1.symm ⟨f ⟨k.val + 1, by omega⟩, _⟩ = q1 k
      have hlt : k.val + 1 < 4 := by omega
      have hne : k.val + 1 ≠ 0 := by omega
      simp only [f, hne, hlt, ↓reduceDIte, Nat.add_sub_cancel]
      exact E1.symm_apply_apply (q1 k)
    · change E2.symm ⟨f ⟨k.val + 4, by omega⟩, _⟩ = q2 k
      have hlt : ¬ (k.val + 4 < 4) := by omega
      have hne : k.val + 4 ≠ 0 := by omega
      simp only [f, hne, hlt, ↓reduceDIte, Nat.add_sub_cancel]
      exact E2.symm_apply_apply (q2 k)

/-- Fiber count for blocks 1 & 2 (`t=3, m=5`): given distinct `p0, p1, p2` and disjoint 2-sets `V1, V2`
partitioning `Fin 7 \ {p0, p1, p2}`, exactly `4` permutations `e : Perm (Fin 7)` map `0..2` to `p0..p2`,
`{3,4}` to `V1`, `{5,6}` to `V2`. -/
lemma card_perm_blk35_fiber (p0 p1 p2 : Fin 7) (V1 V2 : Finset (Fin 7))
    (hp01 : p0 ≠ p1) (hp02 : p0 ≠ p2) (hp12 : p1 ≠ p2)
    (h1 : V1.card = 2) (h2 : V2.card = 2)
    (hd1 : ∀ p ∈ ({p0, p1, p2} : Finset (Fin 7)), p ∉ V1)
    (hd2 : ∀ p ∈ ({p0, p1, p2} : Finset (Fin 7)), p ∉ V2)
    (hd12 : Disjoint V1 V2) :
    (Finset.univ.filter (fun e : Equiv.Perm (Fin 7) =>
      e 0 = p0 ∧ e 1 = p1 ∧ e 2 = p2 ∧
      ({e 3, e 4} : Finset (Fin 7)) = V1 ∧ ({e 5, e 6} : Finset (Fin 7)) = V2)).card = 4 := by
  rcases Finset.card_eq_two.mp h1 with ⟨u1, u2, hu12, rfl⟩
  rcases Finset.card_eq_two.mp h2 with ⟨w1, w2, hw12, rfl⟩
  have hfour : ({(u1, u2, w1, w2), (u2, u1, w1, w2), (u1, u2, w2, w1), (u2, u1, w2, w1)} :
      Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp [hu12, hw12, Ne.symm hu12, Ne.symm hw12]
  rw [← hfour]
  refine Finset.card_bij (fun e _ => (e 3, e 4, e 5, e 6)) ?_ ?_ ?_
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    have h34 : (e 3 = u1 ∧ e 4 = u2) ∨ (e 3 = u2 ∧ e 4 = u1) := by
      have hm3 : e 3 ∈ ({u1, u2} : Finset (Fin 7)) := by rw [← he'.2.2.2.1]; simp
      have hm4 : e 4 ∈ ({u1, u2} : Finset (Fin 7)) := by rw [← he'.2.2.2.1]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm3 hm4
      have hne : e 3 ≠ e 4 := e.injective.ne (by decide)
      rcases hm3 with h3 | h3 <;> rcases hm4 with h4 | h4
      · exact absurd (h3.trans h4.symm) hne
      · left; exact ⟨h3, h4⟩
      · right; exact ⟨h3, h4⟩
      · exact absurd (h3.trans h4.symm) hne
    have h56 : (e 5 = w1 ∧ e 6 = w2) ∨ (e 5 = w2 ∧ e 6 = w1) := by
      have hm5 : e 5 ∈ ({w1, w2} : Finset (Fin 7)) := by rw [← he'.2.2.2.2]; simp
      have hm6 : e 6 ∈ ({w1, w2} : Finset (Fin 7)) := by rw [← he'.2.2.2.2]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm5 hm6
      have hne : e 5 ≠ e 6 := e.injective.ne (by decide)
      rcases hm5 with h5 | h5 <;> rcases hm6 with h6 | h6
      · exact absurd (h5.trans h6.symm) hne
      · left; exact ⟨h5, h6⟩
      · right; exact ⟨h5, h6⟩
      · exact absurd (h5.trans h6.symm) hne
    rcases h34 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h56 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> simp [h3, h4, h5, h6]
  · intro e₁ he₁ e₂ he₂ heq
    have h1' := (Finset.mem_filter.mp he₁).2
    have h2' := (Finset.mem_filter.mp he₂).2
    simp only [Prod.mk.injEq] at heq
    apply Equiv.ext; intro i; fin_cases i
    all_goals dsimp only
    · exact h1'.1.trans h2'.1.symm
    · exact h1'.2.1.trans h2'.2.1.symm
    · exact h1'.2.2.1.trans h2'.2.2.1.symm
    · exact heq.1
    · exact heq.2.1
    · exact heq.2.2.1
    · exact heq.2.2.2
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    have hbuild : ∀ a b c d : Fin 7, ({a, b} : Finset (Fin 7)) = {u1, u2} → ({c, d} : Finset (Fin 7)) = {w1, w2} →
        a ≠ b → c ≠ d →
        ∃ e, ∃ (_ : e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) =>
          e 0 = p0 ∧ e 1 = p1 ∧ e 2 = p2 ∧
          ({e 3, e 4} : Finset (Fin 7)) = {u1, u2} ∧ ({e 5, e 6} : Finset (Fin 7)) = {w1, w2})),
          (e 3, e 4, e 5, e 6) = (a, b, c, d) := by
      intro a b c d hab hcd hneab hnecd
      let f : Fin 7 → Fin 7 := fun i =>
        if i.val = 0 then p0
        else if i.val = 1 then p1
        else if i.val = 2 then p2
        else if i.val = 3 then a
        else if i.val = 4 then b
        else if i.val = 5 then c
        else d
      have haV : a ∈ ({u1, u2} : Finset (Fin 7)) := by rw [← hab]; simp
      have hbV : b ∈ ({u1, u2} : Finset (Fin 7)) := by rw [← hab]; simp
      have hcW : c ∈ ({w1, w2} : Finset (Fin 7)) := by rw [← hcd]; simp
      have hdW : d ∈ ({w1, w2} : Finset (Fin 7)) := by rw [← hcd]; simp
      have hgrp0 : ∀ i : Fin 7, i.val < 3 → f i ∈ ({p0, p1, p2} : Finset (Fin 7)) := fun i hi => by
        have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        rcases h with h | h | h <;> (dsimp only [f]; simp [h])
      have hgrp1 : ∀ i : Fin 7, 3 ≤ i.val → i.val < 5 → f i ∈ ({u1, u2} : Finset (Fin 7)) := fun i h1 h2 => by
        have h : i.val = 3 ∨ i.val = 4 := by omega
        rcases h with h | h <;> (dsimp only [f]; simp [h, haV, hbV])
      have hgrp2 : ∀ i : Fin 7, 5 ≤ i.val → f i ∈ ({w1, w2} : Finset (Fin 7)) := fun i h1 => by
        have hi := i.isLt
        have h : i.val = 5 ∨ i.val = 6 := by omega
        rcases h with h | h <;> (dsimp only [f]; simp [h, hcW, hdW])
      have hfinj : Function.Injective f := by
        intro x y hxy
        by_cases hx0 : x.val < 3
        · by_cases hy0 : y.val < 3
          · have hx : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
            have hy : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 := by omega
            rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
              (simp only [f, hx, hy, ↓reduceIte] at hxy;
               first | exact Fin.ext (by omega) | exact absurd hxy hp01 | exact absurd hxy hp02 | exact absurd hxy hp12 | exact absurd hxy.symm hp01 | exact absurd hxy.symm hp02 | exact absurd hxy.symm hp12)
          · by_cases hy1 : y.val < 5
            · exact absurd (hxy ▸ hgrp1 y (by omega) hy1) (hd1 _ (hgrp0 x hx0))
            · exact absurd (hxy ▸ hgrp2 y (by omega)) (hd2 _ (hgrp0 x hx0))
        · by_cases hx1 : x.val < 5
          · by_cases hy0 : y.val < 3
            · exact absurd (hxy.symm ▸ hgrp1 x (by omega) hx1) (hd1 _ (hgrp0 y hy0))
            · by_cases hy1 : y.val < 5
              · have hx : x.val = 3 ∨ x.val = 4 := by omega
                have hy : y.val = 3 ∨ y.val = 4 := by omega
                rcases hx with hx | hx <;> rcases hy with hy | hy <;>
                  (simp only [f, hx, hy, ↓reduceIte] at hxy;
                   first | exact Fin.ext (by omega) | exact absurd hxy hneab | exact absurd hxy.symm hneab)
              · exact absurd (Finset.disjoint_left.mp hd12 (hgrp1 x (by omega) hx1) (hxy ▸ hgrp2 y (by omega))) id
          · by_cases hy0 : y.val < 3
            · exact absurd (hxy.symm ▸ hgrp2 x (by omega)) (hd2 _ (hgrp0 y hy0))
            · by_cases hy1 : y.val < 5
              · exact absurd (Finset.disjoint_left.mp hd12 (hgrp1 y (by omega) hy1) (hxy.symm ▸ hgrp2 x (by omega))) id
              · have hx : x.val = 5 ∨ x.val = 6 := by have := x.isLt; omega
                have hy : y.val = 5 ∨ y.val = 6 := by have := y.isLt; omega
                rcases hx with hx | hx <;> rcases hy with hy | hy <;>
                  (simp only [f, hx, hy, ↓reduceIte] at hxy;
                   first | exact Fin.ext (by omega) | exact absurd hxy hnecd | exact absurd hxy.symm hnecd)
      let e : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, rfl, hab, hcd⟩, rfl⟩
    rcases ht with rfl | rfl | rfl | rfl
    · exact hbuild u1 u2 w1 w2 rfl rfl hu12 hw12
    · exact hbuild u2 u1 w1 w2 (Finset.pair_comm u2 u1) rfl (Ne.symm hu12) hw12
    · exact hbuild u1 u2 w2 w1 rfl (Finset.pair_comm w2 w1) hu12 (Ne.symm hw12)
    · exact hbuild u2 u1 w2 w1 (Finset.pair_comm u2 u1) (Finset.pair_comm w2 w1) (Ne.symm hu12) (Ne.symm hw12)

/-- Fiber count for `t=5` (both `objPhi` and `blk56`): given 5 distinct vertices `y : Fin 5 → Fin 7`
and the remaining two vertices `{u, v} = univ \ im(y)`, exactly `2` permutations `e : Perm (Fin 7)`
satisfy `e 0..4 = y 0..4` (mapping `(5, 6)` to `(u, v)` and `(v, u)`). -/
lemma card_perm_5_fiber (y : Fin 5 → Fin 7) (hy : Function.Injective y) (u v : Fin 7)
    (huv : u ≠ v) (hu : ∀ k : Fin 5, y k ≠ u) (hv : ∀ k : Fin 5, y k ≠ v) :
    (Finset.univ.filter (fun e : Equiv.Perm (Fin 7) =>
      (∀ k : Fin 5, e ⟨k.val, by omega⟩ = y k))).card = 2 := by
  have htwo : ({(u, v), (v, u)} : Finset (Fin 7 × Fin 7)).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp [huv]
  rw [← htwo]
  have hU : Finset.univ = insert u (insert v (Finset.univ.image y)) := by
    apply Eq.symm; apply Finset.eq_univ_of_card
    have hu' : u ∉ insert v (Finset.univ.image y) := by simp [huv, hu]
    have hv' : v ∉ Finset.univ.image y := by simp [hv]
    rw [Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hv',
        Finset.card_image_of_injective _ hy, Finset.card_fin]; simp
  refine Finset.card_bij (fun e _ => (e 5, e 6)) ?_ ?_ ?_
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    have hnot : ∀ a : Fin 7, a = e 5 ∨ a = e 6 → a = u ∨ a = v := by
      intro a ha
      have hmem : a ∈ insert u (insert v (Finset.univ.image y)) := by rw [← hU]; exact Finset.mem_univ a
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with rfl | rfl | ⟨k, rfl⟩
      · left; rfl
      · right; rfl
      · exfalso
        rcases ha with h5 | h6
        · rw [← he' k] at h5; exact absurd (e.injective h5) (fun h => by have hk := k.isLt; have := congrArg Fin.val h; dsimp at this; omega)
        · rw [← he' k] at h6; exact absurd (e.injective h6) (fun h => by have hk := k.isLt; have := congrArg Fin.val h; dsimp at this; omega)
    have h5 := hnot (e 5) (Or.inl rfl)
    have h6 := hnot (e 6) (Or.inr rfl)
    have hne : e 5 ≠ e 6 := e.injective.ne (by decide)
    rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6
    · exact absurd (h5.trans h6.symm) hne
    · simp [h5, h6]
    · simp [h5, h6]
    · exact absurd (h5.trans h6.symm) hne
  · intro e₁ he₁ e₂ he₂ heq
    have h1' := (Finset.mem_filter.mp he₁).2
    have h2' := (Finset.mem_filter.mp he₂).2
    simp only [Prod.mk.injEq] at heq
    apply Equiv.ext; intro i; fin_cases i
    all_goals dsimp only
    · exact (h1' 0).trans (h2' 0).symm
    · exact (h1' 1).trans (h2' 1).symm
    · exact (h1' 2).trans (h2' 2).symm
    · exact (h1' 3).trans (h2' 3).symm
    · exact (h1' 4).trans (h2' 4).symm
    · exact heq.1
    · exact heq.2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have hmk : ∀ a b : Fin 7, a ≠ b → (∀ k : Fin 5, y k ≠ a) → (∀ k : Fin 5, y k ≠ b) →
        ∃ e, ∃ (_ : e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) => ∀ k : Fin 5, e ⟨k.val, by omega⟩ = y k)),
          (e 5, e 6) = (a, b) := by
      intro a b hab ha hb
      let f : Fin 7 → Fin 7 := fun i =>
        if hi : i.val < 5 then y ⟨i.val, hi⟩
        else if i.val = 5 then a else b
      have hfinj : Function.Injective f := by
        intro x z hxz
        by_cases hx : x.val < 5 <;> by_cases hz : z.val < 5
        · simp only [f, hx, hz, ↓reduceDIte] at hxz
          exact Fin.ext (congrArg (Fin.val : Fin 5 → Nat) (hy hxz))
        · simp only [f, hx, hz, ↓reduceDIte] at hxz
          split_ifs at hxz with hz5
          · exact absurd hxz (ha _)
          · exact absurd hxz (hb _)
        · simp only [f, hx, hz, ↓reduceDIte] at hxz
          split_ifs at hxz with hx5
          · exact absurd hxz.symm (ha _)
          · exact absurd hxz.symm (hb _)
        · simp only [f, hx, hz, ↓reduceDIte] at hxz
          split_ifs at hxz with hx5 hz5 hz5
          · exact Fin.ext (by omega)
          · exact absurd hxz hab
          · exact absurd hxz.symm hab
          · exact Fin.ext (by omega)
      refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun k => ?_⟩
        change f ⟨k.val, by omega⟩ = y k; simp [f, k.isLt]
      · simp [f]
    rcases hp with rfl | rfl
    · exact hmk u v huv hu hv
    · exact hmk v u (Ne.symm huv) hv hu

/-- Symmetry of `canonPairPhi` under swapping vertices `5` and `6`. -/
lemma canonPairPhi_swap56 (H : Tournament 7) :
    canonPairPhi (H.induced (Equiv.swap (5 : Fin 7) 6) (Equiv.swap _ _).injective) = canonPairPhi H := by
  unfold canonPairPhi
  have h56 : H.adj 6 5 = !(H.adj 5 6) := H.total 6 5 (by decide)
  have h0 : Equiv.swap (5 : Fin 7) 6 0 = 0 := by decide
  have h1 : Equiv.swap (5 : Fin 7) 6 1 = 1 := by decide
  have h2 : Equiv.swap (5 : Fin 7) 6 2 = 2 := by decide
  have h3 : Equiv.swap (5 : Fin 7) 6 3 = 3 := by decide
  have h4 : Equiv.swap (5 : Fin 7) 6 4 = 4 := by decide
  dsimp only [Tournament.induced]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, h0, h1, h2, h3, h4]
  set su := bbit (H.adj 5 0) + (bbit (H.adj 5 1) <<< 1) + (bbit (H.adj 5 2) <<< 2) +
            (bbit (H.adj 5 3) <<< 3) + (bbit (H.adj 5 4) <<< 4)
  set sv := bbit (H.adj 6 0) + (bbit (H.adj 6 1) <<< 1) + (bbit (H.adj 6 2) <<< 2) +
            (bbit (H.adj 6 3) <<< 3) + (bbit (H.adj 6 4) <<< 4)
  set pu := sigToPart.getD su 7
  set pv := sigToPart.getD sv 7
  have hba :
      (if hp : pv < 7 ∧ pu < 7 then
        if pv ≠ pu ∧ H.adj 6 5 ≠ P7.adj ⟨pv, hp.1⟩ ⟨pu, hp.2⟩ then (1 : Int) else 0 else 0) =
      (if hp : pu < 7 ∧ pv < 7 then
        if pu ≠ pv ∧ H.adj 5 6 ≠ P7.adj ⟨pu, hp.1⟩ ⟨pv, hp.2⟩ then (1 : Int) else 0 else 0) := by
    by_cases hpu : pu < 7 <;> by_cases hpv : pv < 7
    · simp only [hpu, hpv, and_self, ↓reduceDIte]
      by_cases hne : pu = pv
      · simp [hne]
      · have hne' : pv ≠ pu := Ne.symm hne
        simp only [hne, hne', ne_eq, not_false_eq_true, true_and]
        have hP := P7.total ⟨pv, hpv⟩ ⟨pu, hpu⟩ (fun h => hne' (congrArg Fin.val h))
        rw [h56, hP]
        cases H.adj 5 6 <;> cases P7.adj ⟨pu, hpu⟩ ⟨pv, hpv⟩ <;> simp
    · simp [hpu, hpv]
    · simp [hpu, hpv]
    · simp [hpu, hpv]
  have hsame : (if pv < 7 ∧ pv = pu then (1 : Int) else 0) = (if pu < 7 ∧ pu = pv then 1 else 0) := by
    by_cases h : pu = pv
    · simp [h]
    · have h' : pv ≠ pu := Ne.symm h; simp [h, h']
  rw [hba, hsame]
  ring

def encodeT11Perm' (e : Equiv.Perm (Fin 5)) : Nat :=
  let T := T11.induced e e.injective
  (if T.adj 0 1 then 1 else 0) + ((if T.adj 0 2 then 1 else 0) <<< 1) + ((if T.adj 0 3 then 1 else 0) <<< 2) + ((if T.adj 0 4 then 1 else 0) <<< 3) +
  ((if T.adj 1 2 then 1 else 0) <<< 4) + ((if T.adj 1 3 then 1 else 0) <<< 5) + ((if T.adj 1 4 then 1 else 0) <<< 6) +
  ((if T.adj 2 3 then 1 else 0) <<< 7) + ((if T.adj 2 4 then 1 else 0) <<< 8) + ((if T.adj 3 4 then 1 else 0) <<< 9)

set_option maxHeartbeats 800000 in
lemma t11MaskTable_complete' : ∀ e : Equiv.Perm (Fin 5), t11MaskTable.getD (encodeT11Perm' e) 0 ≠ 0 := by
  decide +kernel

set_option maxHeartbeats 800000 in
lemma t11MaskTable_sound' : ∀ m : Fin 1024,
    let ent := t11MaskTable.getD m.val 0
    ent ≠ 0 → checkPackedIso 5 T11 (Tournament.ofBitmask 5 m.val) (ent - 1) = true := by
  decide +kernel

private def t6DelEmb : Fin 6 → Fin 5 → Fin 6
  | ⟨0, _⟩ => fun i => match i with | ⟨0,_⟩ => 1 | ⟨1,_⟩ => 2 | ⟨2,_⟩ => 3 | ⟨3,_⟩ => 4 | ⟨4,_⟩ => 5
  | ⟨1, _⟩ => fun i => match i with | ⟨0,_⟩ => 3 | ⟨1,_⟩ => 5 | ⟨2,_⟩ => 0 | ⟨3,_⟩ => 2 | ⟨4,_⟩ => 4
  | ⟨2, _⟩ => fun i => match i with | ⟨0,_⟩ => 3 | ⟨1,_⟩ => 0 | ⟨2,_⟩ => 4 | ⟨3,_⟩ => 1 | ⟨4,_⟩ => 5
  | ⟨3, _⟩ => fun i => match i with | ⟨0,_⟩ => 0 | ⟨1,_⟩ => 4 | ⟨2,_⟩ => 1 | ⟨3,_⟩ => 5 | ⟨4,_⟩ => 2
  | ⟨4, _⟩ => fun i => match i with | ⟨0,_⟩ => 1 | ⟨1,_⟩ => 3 | ⟨2,_⟩ => 5 | ⟨3,_⟩ => 0 | ⟨4,_⟩ => 2
  | ⟨5, _⟩ => fun i => match i with | ⟨0,_⟩ => 0 | ⟨1,_⟩ => 1 | ⟨2,_⟩ => 2 | ⟨3,_⟩ => 3 | ⟨4,_⟩ => 4

private lemma t6DelEmb_props : ∀ w : Fin 6,
    (∀ a b : Fin 5, a ≠ b → t6DelEmb w a ≠ t6DelEmb w b) ∧
    (∀ a : Fin 5, t6DelEmb w a ≠ w) ∧
    (∀ a b : Fin 5, T11.adj a b = T6P7.adj (t6DelEmb w a) (t6DelEmb w b)) ∧
    (let sig := bbit (T6P7.adj w (t6DelEmb w 0)) + (bbit (T6P7.adj w (t6DelEmb w 1)) <<< 1) +
                (bbit (T6P7.adj w (t6DelEmb w 2)) <<< 2) + (bbit (T6P7.adj w (t6DelEmb w 3)) <<< 3) +
                (bbit (T6P7.adj w (t6DelEmb w 4)) <<< 4)
     sig = 5 ∨ sig = 11) := by
  decide

private lemma t6_of_sig5_or_11 (H : Tournament 7) (v0 : Fin 7) (y : Fin 5 → Fin 7)
    (hy_emb : Tournament.IsEmb T11 H y) (hv0_ne : ∀ k : Fin 5, y k ≠ v0)
    (hsig : (bbit (H.adj v0 (y 0)) + (bbit (H.adj v0 (y 1)) <<< 1) + (bbit (H.adj v0 (y 2)) <<< 2) +
             (bbit (H.adj v0 (y 3)) <<< 3) + (bbit (H.adj v0 (y 4)) <<< 4)) = 5 ∨
            (bbit (H.adj v0 (y 0)) + (bbit (H.adj v0 (y 1)) <<< 1) + (bbit (H.adj v0 (y 2)) <<< 2) +
             (bbit (H.adj v0 (y 3)) <<< 3) + (bbit (H.adj v0 (y 4)) <<< 4)) = 11) :
    H.Induces T6P7 (insert v0 (Finset.univ.image y)) := by
  have hb_lt : ∀ k : Fin 5, bbit (H.adj v0 (y k)) < 2 := fun k => by
    unfold bbit; split_ifs <;> omega
  have hbit_val : ∀ (b0 b1 b2 b3 b4 : Nat), b0 < 2 → b1 < 2 → b2 < 2 → b3 < 2 → b4 < 2 →
      b0 + (b1 <<< 1) + (b2 <<< 2) + (b3 <<< 3) + (b4 <<< 4) = 5 →
      b0 = 1 ∧ b1 = 0 ∧ b2 = 1 ∧ b3 = 0 ∧ b4 = 0 := by
    intro b0 b1 b2 b3 b4 h0 h1 h2 h3 h4 hs
    simp only [Nat.shiftLeft_eq] at hs; omega
  have hbit_val11 : ∀ (b0 b1 b2 b3 b4 : Nat), b0 < 2 → b1 < 2 → b2 < 2 → b3 < 2 → b4 < 2 →
      b0 + (b1 <<< 1) + (b2 <<< 2) + (b3 <<< 3) + (b4 <<< 4) = 11 →
      b0 = 1 ∧ b1 = 1 ∧ b2 = 0 ∧ b3 = 1 ∧ b4 = 0 := by
    intro b0 b1 b2 b3 b4 h0 h1 h2 h3 h4 hs
    simp only [Nat.shiftLeft_eq] at hs; omega
  have hbit_eq : ∀ b : Bool, (bbit b = 1 → b = true) ∧ (bbit b = 0 → b = false) := by
    intro b; cases b <;> simp [bbit]
  rcases hsig with h5 | h11
  · rcases hbit_val _ _ _ _ _ (hb_lt 0) (hb_lt 1) (hb_lt 2) (hb_lt 3) (hb_lt 4) h5 with ⟨c0, c1, c2, c3, c4⟩
    have ha0 : H.adj v0 (y 0) = true := (hbit_eq _).1 c0
    have ha1 : H.adj v0 (y 1) = false := (hbit_eq _).2 c1
    have ha2 : H.adj v0 (y 2) = true := (hbit_eq _).1 c2
    have ha3 : H.adj v0 (y 3) = false := (hbit_eq _).2 c3
    have ha4 : H.adj v0 (y 4) = false := (hbit_eq _).2 c4
    let f : Fin 6 → Fin 7 := fun i => match i with
      | ⟨0, _⟩ => y 0 | ⟨1, _⟩ => y 1 | ⟨2, _⟩ => y 2 | ⟨3, _⟩ => y 3 | ⟨4, _⟩ => y 4 | ⟨5, _⟩ => v0
    have hf_inj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [f] at hab
      all_goals solve
        | rfl
        | exact absurd (hy_emb.1 hab) (by decide)
        | exact absurd hab (hv0_ne _)
        | exact absurd hab.symm (hv0_ne _)
    refine ⟨f, ⟨hf_inj, fun a b => ?_⟩, ?_⟩
    · fin_cases a <;> fin_cases b <;> dsimp [f]
      all_goals first
        | exact (T6P7.irrefl _).trans (H.irrefl _).symm
        | (rw [← hy_emb.2]; decide)
        | (rw [H.total _ _ (hv0_ne _), ha0]; decide)
        | (rw [H.total _ _ (hv0_ne _), ha1]; decide)
        | (rw [H.total _ _ (hv0_ne _), ha2]; decide)
        | (rw [H.total _ _ (hv0_ne _), ha3]; decide)
        | (rw [H.total _ _ (hv0_ne _), ha4]; decide)
        | (rw [ha0]; decide)
        | (rw [ha1]; decide)
        | (rw [ha2]; decide)
        | (rw [ha3]; decide)
        | (rw [ha4]; decide)
    · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f]
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨5, rfl⟩
        · fin_cases k <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩]
  · rcases hbit_val11 _ _ _ _ _ (hb_lt 0) (hb_lt 1) (hb_lt 2) (hb_lt 3) (hb_lt 4) h11 with ⟨c0, c1, c2, c3, c4⟩
    have ha0 : H.adj v0 (y 0) = true := (hbit_eq _).1 c0
    have ha1 : H.adj v0 (y 1) = true := (hbit_eq _).1 c1
    have ha2 : H.adj v0 (y 2) = false := (hbit_eq _).2 c2
    have ha3 : H.adj v0 (y 3) = true := (hbit_eq _).1 c3
    have ha4 : H.adj v0 (y 4) = false := (hbit_eq _).2 c4
    let f : Fin 6 → Fin 7 := fun i => match i with
      | ⟨0, _⟩ => v0 | ⟨1, _⟩ => y 0 | ⟨2, _⟩ => y 1 | ⟨3, _⟩ => y 2 | ⟨4, _⟩ => y 3 | ⟨5, _⟩ => y 4
    have hf_inj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [f] at hab
      all_goals solve
        | rfl
        | exact absurd (hy_emb.1 hab) (by decide)
        | exact absurd hab (hv0_ne _)
        | exact absurd hab.symm (hv0_ne _)
    refine ⟨f, ⟨hf_inj, fun a b => ?_⟩, ?_⟩
    · fin_cases a <;> fin_cases b <;> dsimp [f]
      all_goals first
        | exact (T6P7.irrefl _).trans (H.irrefl _).symm
        | (rw [← hy_emb.2]; decide)
        | (rw [H.total _ _ (hv0_ne _), ha0]; decide)
        | (rw [H.total _ _ (hv0_ne _), ha1]; decide)
        | (rw [H.total _ _ (hv0_ne _), ha2]; decide)
        | (rw [H.total _ _ (hv0_ne _), ha3]; decide)
        | (rw [H.total _ _ (hv0_ne _), ha4]; decide)
        | (rw [ha0]; decide)
        | (rw [ha1]; decide)
        | (rw [ha2]; decide)
        | (rw [ha3]; decide)
        | (rw [ha4]; decide)
    · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f]
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨0, rfl⟩
        · fin_cases k <;> [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩]

private lemma s6_props (drop : Fin 7) :
    let s6 := ((List.finRange 7).filter (fun w => w != drop)).toArray
    s6.size = 6 ∧
    (∀ i j : Fin 6, i ≠ j → s6.getD i.val 0 ≠ s6.getD j.val 0) ∧
    (∀ i : Fin 6, s6.getD i.val 0 ≠ drop) := by
  revert drop; decide

lemma isT6Drop_iff (H : Tournament 7) (drop : Fin 7) :
    isT6Drop H drop = true ↔ H.Induces T6P7 (Finset.univ.erase drop) := by
  have hs := s6_props drop
  let s6 := ((List.finRange 7).filter (fun w => w != drop)).toArray
  let v0 : Fin 7 := s6.getD 0 0
  let a : Fin 5 → Fin 7 := fun k => s6.getD (1 + k.val) 0
  have ha_inj : Function.Injective a := fun i j hij => by
    by_contra hne
    have hne6 : (⟨1 + i.val, by omega⟩ : Fin 6) ≠ ⟨1 + j.val, by omega⟩ := fun h =>
      hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    exact hs.2.1 _ _ hne6 hij
  have hv0_ne_a : ∀ k : Fin 5, a k ≠ v0 := fun k =>
    hs.2.1 ⟨1 + k.val, by omega⟩ 0 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have himg_s6 : insert v0 (Finset.univ.image a) = Finset.univ.erase drop := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ x⟩
      rcases hx with rfl | ⟨k, rfl⟩
      · exact hs.2.2 0
      · exact hs.2.2 ⟨1 + k.val, by omega⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ drop), Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ ha_inj, Finset.card_fin]
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩; exact hv0_ne_a k hk
  let m10 : Nat :=
    bbit (H.adj (a 0) (a 1)) + (bbit (H.adj (a 0) (a 2)) <<< 1) + (bbit (H.adj (a 0) (a 3)) <<< 2) + (bbit (H.adj (a 0) (a 4)) <<< 3) +
    (bbit (H.adj (a 1) (a 2)) <<< 4) + (bbit (H.adj (a 1) (a 3)) <<< 5) + (bbit (H.adj (a 1) (a 4)) <<< 6) +
    (bbit (H.adj (a 2) (a 3)) <<< 7) + (bbit (H.adj (a 2) (a 4)) <<< 8) + (bbit (H.adj (a 3) (a 4)) <<< 9)
  have hm10_lt : m10 < 1024 := by
    have hb : ∀ x y : Fin 7, bbit (H.adj x y) ≤ 1 := fun x y => by unfold bbit; split_ifs <;> omega
    dsimp only [m10]; simp only [Nat.shiftLeft_eq]
    have := hb (a 0) (a 1); have := hb (a 0) (a 2); have := hb (a 0) (a 3); have := hb (a 0) (a 4)
    have := hb (a 1) (a 2); have := hb (a 1) (a 3); have := hb (a 1) (a 4)
    have := hb (a 2) (a 3); have := hb (a 2) (a 4); have := hb (a 3) (a 4); omega
  have hmask_adj : ∀ i j : Fin 5, (Tournament.ofBitmask 5 m10).adj i j = H.adj (a i) (a j) := by
    have hb : ∀ x y : Fin 7, bbit (H.adj x y) < 2 := fun x y => by unfold bbit; split_ifs <;> omega
    have htest : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) (k : Fin 10),
        (bbit b0 + (bbit b1 <<< 1) + (bbit b2 <<< 2) + (bbit b3 <<< 3) + (bbit b4 <<< 4) +
         (bbit b5 <<< 5) + (bbit b6 <<< 6) + (bbit b7 <<< 7) + (bbit b8 <<< 8) + (bbit b9 <<< 9)).testBit k.val =
        match k with
        | ⟨0,_⟩ => b0 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b2 | ⟨3,_⟩ => b3 | ⟨4,_⟩ => b4
        | ⟨5,_⟩ => b5 | ⟨6,_⟩ => b6 | ⟨7,_⟩ => b7 | ⟨8,_⟩ => b8 | ⟨9,_⟩ => b9 := by
      intro b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 k
      have hl : ∀ b : Bool, bbit b < 2 := fun b => by cases b <;> decide
      have h0 := hl b0; have h1 := hl b1; have h2 := hl b2; have h3 := hl b3; have h4 := hl b4
      have h5 := hl b5; have h6 := hl b6; have h7 := hl b7; have h8 := hl b8; have h9 := hl b9
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      simp only [Nat.shiftLeft_eq]
      fin_cases k <;> dsimp only
      · have hm : (bbit b0 + bbit b1 * 2 ^ 1 + bbit b2 * 2 ^ 2 + bbit b3 * 2 ^ 3 + bbit b4 * 2 ^ 4 +
            bbit b5 * 2 ^ 5 + bbit b6 * 2 ^ 6 + bbit b7 * 2 ^ 7 + bbit b8 * 2 ^ 8 + bbit b9 * 2 ^ 9) / 2 ^ 0 % 2 = bbit b0 := by omega
        rw [hm]; cases b0 <;> decide
      · have hm : (bbit b0 + bbit b1 * 2 ^ 1 + bbit b2 * 2 ^ 2 + bbit b3 * 2 ^ 3 + bbit b4 * 2 ^ 4 +
            bbit b5 * 2 ^ 5 + bbit b6 * 2 ^ 6 + bbit b7 * 2 ^ 7 + bbit b8 * 2 ^ 8 + bbit b9 * 2 ^ 9) / 2 ^ 1 % 2 = bbit b1 := by omega
        rw [hm]; cases b1 <;> decide
      · have hm : (bbit b0 + bbit b1 * 2 ^ 1 + bbit b2 * 2 ^ 2 + bbit b3 * 2 ^ 3 + bbit b4 * 2 ^ 4 +
            bbit b5 * 2 ^ 5 + bbit b6 * 2 ^ 6 + bbit b7 * 2 ^ 7 + bbit b8 * 2 ^ 8 + bbit b9 * 2 ^ 9) / 2 ^ 2 % 2 = bbit b2 := by omega
        rw [hm]; cases b2 <;> decide
      · have hm : (bbit b0 + bbit b1 * 2 ^ 1 + bbit b2 * 2 ^ 2 + bbit b3 * 2 ^ 3 + bbit b4 * 2 ^ 4 +
            bbit b5 * 2 ^ 5 + bbit b6 * 2 ^ 6 + bbit b7 * 2 ^ 7 + bbit b8 * 2 ^ 8 + bbit b9 * 2 ^ 9) / 2 ^ 3 % 2 = bbit b3 := by omega
        rw [hm]; cases b3 <;> decide
      · have hm : (bbit b0 + bbit b1 * 2 ^ 1 + bbit b2 * 2 ^ 2 + bbit b3 * 2 ^ 3 + bbit b4 * 2 ^ 4 +
            bbit b5 * 2 ^ 5 + bbit b6 * 2 ^ 6 + bbit b7 * 2 ^ 7 + bbit b8 * 2 ^ 8 + bbit b9 * 2 ^ 9) / 2 ^ 4 % 2 = bbit b4 := by omega
        rw [hm]; cases b4 <;> decide
      · have hm : (bbit b0 + bbit b1 * 2 ^ 1 + bbit b2 * 2 ^ 2 + bbit b3 * 2 ^ 3 + bbit b4 * 2 ^ 4 +
            bbit b5 * 2 ^ 5 + bbit b6 * 2 ^ 6 + bbit b7 * 2 ^ 7 + bbit b8 * 2 ^ 8 + bbit b9 * 2 ^ 9) / 2 ^ 5 % 2 = bbit b5 := by omega
        rw [hm]; cases b5 <;> decide
      · have hm : (bbit b0 + bbit b1 * 2 ^ 1 + bbit b2 * 2 ^ 2 + bbit b3 * 2 ^ 3 + bbit b4 * 2 ^ 4 +
            bbit b5 * 2 ^ 5 + bbit b6 * 2 ^ 6 + bbit b7 * 2 ^ 7 + bbit b8 * 2 ^ 8 + bbit b9 * 2 ^ 9) / 2 ^ 6 % 2 = bbit b6 := by omega
        rw [hm]; cases b6 <;> decide
      · have hm : (bbit b0 + bbit b1 * 2 ^ 1 + bbit b2 * 2 ^ 2 + bbit b3 * 2 ^ 3 + bbit b4 * 2 ^ 4 +
            bbit b5 * 2 ^ 5 + bbit b6 * 2 ^ 6 + bbit b7 * 2 ^ 7 + bbit b8 * 2 ^ 8 + bbit b9 * 2 ^ 9) / 2 ^ 7 % 2 = bbit b7 := by omega
        rw [hm]; cases b7 <;> decide
      · have hm : (bbit b0 + bbit b1 * 2 ^ 1 + bbit b2 * 2 ^ 2 + bbit b3 * 2 ^ 3 + bbit b4 * 2 ^ 4 +
            bbit b5 * 2 ^ 5 + bbit b6 * 2 ^ 6 + bbit b7 * 2 ^ 7 + bbit b8 * 2 ^ 8 + bbit b9 * 2 ^ 9) / 2 ^ 8 % 2 = bbit b8 := by omega
        rw [hm]; cases b8 <;> decide
      · have hm : (bbit b0 + bbit b1 * 2 ^ 1 + bbit b2 * 2 ^ 2 + bbit b3 * 2 ^ 3 + bbit b4 * 2 ^ 4 +
            bbit b5 * 2 ^ 5 + bbit b6 * 2 ^ 6 + bbit b7 * 2 ^ 7 + bbit b8 * 2 ^ 8 + bbit b9 * 2 ^ 9) / 2 ^ 9 % 2 = bbit b9 := by omega
        rw [hm]; cases b9 <;> decide
    have h0 := htest (H.adj (a 0) (a 1)) (H.adj (a 0) (a 2)) (H.adj (a 0) (a 3)) (H.adj (a 0) (a 4))
      (H.adj (a 1) (a 2)) (H.adj (a 1) (a 3)) (H.adj (a 1) (a 4))
      (H.adj (a 2) (a 3)) (H.adj (a 2) (a 4)) (H.adj (a 3) (a 4))
    intro i j
    fin_cases i <;> fin_cases j
    · exact (Tournament.ofBitmask 5 m10).irrefl 0 |>.trans (H.irrefl _).symm
    · exact h0 ⟨0, by decide⟩
    · exact h0 ⟨1, by decide⟩
    · exact h0 ⟨2, by decide⟩
    · exact h0 ⟨3, by decide⟩
    · rw [H.total (a 1) (a 0) (ha_inj.ne (by decide))]; exact congrArg Bool.not (h0 ⟨0, by decide⟩)
    · exact (Tournament.ofBitmask 5 m10).irrefl 1 |>.trans (H.irrefl _).symm
    · exact h0 ⟨4, by decide⟩
    · exact h0 ⟨5, by decide⟩
    · exact h0 ⟨6, by decide⟩
    · rw [H.total (a 2) (a 0) (ha_inj.ne (by decide))]; exact congrArg Bool.not (h0 ⟨1, by decide⟩)
    · rw [H.total (a 2) (a 1) (ha_inj.ne (by decide))]; exact congrArg Bool.not (h0 ⟨4, by decide⟩)
    · exact (Tournament.ofBitmask 5 m10).irrefl 2 |>.trans (H.irrefl _).symm
    · exact h0 ⟨7, by decide⟩
    · exact h0 ⟨8, by decide⟩
    · rw [H.total (a 3) (a 0) (ha_inj.ne (by decide))]; exact congrArg Bool.not (h0 ⟨2, by decide⟩)
    · rw [H.total (a 3) (a 1) (ha_inj.ne (by decide))]; exact congrArg Bool.not (h0 ⟨5, by decide⟩)
    · rw [H.total (a 3) (a 2) (ha_inj.ne (by decide))]; exact congrArg Bool.not (h0 ⟨7, by decide⟩)
    · exact (Tournament.ofBitmask 5 m10).irrefl 3 |>.trans (H.irrefl _).symm
    · exact h0 ⟨9, by decide⟩
    · rw [H.total (a 4) (a 0) (ha_inj.ne (by decide))]; exact congrArg Bool.not (h0 ⟨3, by decide⟩)
    · rw [H.total (a 4) (a 1) (ha_inj.ne (by decide))]; exact congrArg Bool.not (h0 ⟨6, by decide⟩)
    · rw [H.total (a 4) (a 2) (ha_inj.ne (by decide))]; exact congrArg Bool.not (h0 ⟨8, by decide⟩)
    · rw [H.total (a 4) (a 3) (ha_inj.ne (by decide))]; exact congrArg Bool.not (h0 ⟨9, by decide⟩)
    · exact (Tournament.ofBitmask 5 m10).irrefl 4 |>.trans (H.irrefl _).symm
  let F (x : Nat) : Bool :=
    if x == 0 then false
    else
      let pp := x - 1
      let y0 := s6.getD (1 + (pp &&& 7)) 0
      let y1 := s6.getD (1 + ((pp >>> 3) &&& 7)) 0
      let y2 := s6.getD (1 + ((pp >>> 6) &&& 7)) 0
      let y3 := s6.getD (1 + ((pp >>> 9) &&& 7)) 0
      let y4 := s6.getD (1 + ((pp >>> 12) &&& 7)) 0
      let sig := bbit (H.adj v0 y0) + (bbit (H.adj v0 y1) <<< 1) + (bbit (H.adj v0 y2) <<< 2) +
                 (bbit (H.adj v0 y3) <<< 3) + (bbit (H.adj v0 y4) <<< 4)
      sig == 5 || sig == 11
  have hm10_def :
      (let a0 := s6.getD 1 0; let a1 := s6.getD 2 0; let a2 := s6.getD 3 0
       let a3 := s6.getD 4 0; let a4 := s6.getD 5 0
       bbit (H.adj a0 a1) + (bbit (H.adj a0 a2) <<< 1) + (bbit (H.adj a0 a3) <<< 2) + (bbit (H.adj a0 a4) <<< 3) +
       (bbit (H.adj a1 a2) <<< 4) + (bbit (H.adj a1 a3) <<< 5) + (bbit (H.adj a1 a4) <<< 6) +
       (bbit (H.adj a2 a3) <<< 7) + (bbit (H.adj a2 a4) <<< 8) + (bbit (H.adj a3 a4) <<< 9)) = m10 := rfl
  have hdef : isT6Drop H drop = F (t11MaskTable.getD m10 0) :=
    congrArg (fun k => F (t11MaskTable.getD k 0)) hm10_def
  rw [hdef]
  generalize hent_eq : t11MaskTable.getD m10 0 = ent
  have hent_emb : ent ≠ 0 →
      let pp := ent - 1
      let y : Fin 5 → Fin 7 := fun k => s6.getD (1 + ((pp >>> (3 * k.val)) &&& 7)) 0
      Tournament.IsEmb T11 H y ∧ Finset.univ.image y = Finset.univ.image a := by
    intro hne
    have hsnd := t11MaskTable_sound' ⟨m10, hm10_lt⟩ (hent_eq.symm ▸ hne)
    dsimp only [checkPackedIso] at hsnd
    rw [hent_eq] at hsnd
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq, decide_eq_true_eq] at hsnd
    rcases hsnd with ⟨⟨hbd, hinj⟩, hadj⟩
    let pp := ent - 1
    let p : Fin 5 → Fin 5 := fun k => ⟨(pp >>> (3 * k.val)) &&& 7, hbd k⟩
    have hp_inj : Function.Injective p := fun i j hij => by
      by_contra hne'
      have h1 := hinj i j
      simp [bne, hne'] at h1
      exact h1 (congrArg Fin.val hij)
    let y : Fin 5 → Fin 7 := fun k => a (p k)
    have hy_eq : ∀ k : Fin 5, y k = s6.getD (1 + ((pp >>> (3 * k.val)) &&& 7)) 0 := fun _ => rfl
    refine ⟨⟨ha_inj.comp hp_inj, fun i j => ?_⟩, ?_⟩
    · rw [hadj i j, hmask_adj]
    · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hp_surj := (Finite.injective_iff_bijective.mp hp_inj).2
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨p k, rfl⟩
      · rintro ⟨j, rfl⟩; rcases hp_surj j with ⟨k, rfl⟩; exact ⟨k, rfl⟩
  dsimp only [F]
  constructor
  · intro htrue
    by_cases h0 : ent = 0
    · simp [h0] at htrue
    · simp only [beq_iff_eq, h0, ↓reduceIte, Bool.or_eq_true] at htrue
      rcases hent_emb h0 with ⟨hy_emb, hy_img⟩
      let pp := ent - 1
      let y : Fin 5 → Fin 7 := fun k => s6.getD (1 + ((pp >>> (3 * k.val)) &&& 7)) 0
      have hv0_ne : ∀ k : Fin 5, y k ≠ v0 := by
        intro k
        have hk : y k ∈ Finset.univ.image a := by rw [← hy_img]; exact Finset.mem_image_of_mem y (Finset.mem_univ k)
        rcases Finset.mem_image.mp hk with ⟨j, _, hj⟩
        rw [← hj]; exact hv0_ne_a j
      have hind := t6_of_sig5_or_11 H v0 y hy_emb hv0_ne htrue
      rw [hy_img, himg_s6] at hind
      exact hind
  · intro hind
    rcases hind with ⟨f, hf_emb, hf_img⟩
    have hv0_mem : v0 ∈ Finset.univ.image f := by
      rw [hf_img, ← himg_s6]; exact Finset.mem_insert_self v0 _
    rcases Finset.mem_image.mp hv0_mem with ⟨w, _, hfw⟩
    have hdw := t6DelEmb_props w
    let g : Fin 5 → Fin 7 := fun k => f (t6DelEmb w k)
    have hg_inj : Function.Injective g := hf_emb.1.comp (fun i j hij => by
      by_contra hne; exact hdw.1 i j hne hij)
    have hg_emb : Tournament.IsEmb T11 H g := ⟨hg_inj, fun i j => by rw [hdw.2.2.1 i j, hf_emb.2]⟩
    have hg_img : Finset.univ.image g = Finset.univ.image a := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        have hx1 : g k ∈ insert v0 (Finset.univ.image a) := by
          rw [himg_s6, ← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)
        rcases Finset.mem_insert.mp hx1 with hEq | hMem
        · exfalso; exact hdw.2.1 k (hf_emb.1 (hEq.trans hfw.symm))
        · exact hMem
      · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_image_of_injective _ hg_inj]
    -- Show `ent ≠ 0` via `t11MaskTable_complete'`
    have hmem_a : ∀ i : Fin 5, ∃ j : Fin 5, g j = a i := by
      intro i
      have hi : a i ∈ Finset.univ.image g := by rw [hg_img]; exact Finset.mem_image_of_mem a (Finset.mem_univ i)
      rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩; exact ⟨j, hj⟩
    choose e he using hmem_a
    have he_inj : Function.Injective e := fun i j hij => ha_inj (by rw [← he i, ← he j, hij])
    let perm : Equiv.Perm (Fin 5) := Equiv.ofBijective e (Finite.injective_iff_bijective.mp he_inj)
    have hm10_eq : m10 = encodeT11Perm' perm := by
      have hadj_p : ∀ i j : Fin 5, (T11.induced perm perm.injective).adj i j = H.adj (a i) (a j) := fun i j => by
        show T11.adj (e i) (e j) = H.adj (a i) (a j)
        rw [hg_emb.2 (e i) (e j), he i, he j]
      unfold encodeT11Perm'
      simp only [m10, bbit, hadj_p]
    have hne : ent ≠ 0 := by
      rw [← hent_eq, hm10_eq]; exact t11MaskTable_complete' perm
    simp only [beq_iff_eq, hne, ↓reduceIte, Bool.or_eq_true]
    rcases hent_emb hne with ⟨hy_emb, hy_img⟩
    let pp := ent - 1
    let y : Fin 5 → Fin 7 := fun k => s6.getD (1 + ((pp >>> (3 * k.val)) &&& 7)) 0
    have hy_eq_g : y = g := emb_T11_unique H hy_emb hg_emb (hy_img.trans hg_img.symm)
    have hy0 : y 0 = g 0 := congrFun hy_eq_g 0
    have hy1 : y 1 = g 1 := congrFun hy_eq_g 1
    have hy2 : y 2 = g 2 := congrFun hy_eq_g 2
    have hy3 : y 3 = g 3 := congrFun hy_eq_g 3
    have hy4 : y 4 = g 4 := congrFun hy_eq_g 4
    have hsig_eq : ∀ k : Fin 5, H.adj v0 (g k) = T6P7.adj w (t6DelEmb w k) := fun k => by
      rw [← hfw]; exact (hf_emb.2 w (t6DelEmb w k)).symm
    change (bbit (H.adj v0 (y 0)) + (bbit (H.adj v0 (y 1)) <<< 1) + (bbit (H.adj v0 (y 2)) <<< 2) +
            (bbit (H.adj v0 (y 3)) <<< 3) + (bbit (H.adj v0 (y 4)) <<< 4)) = 5 ∨ _
    rw [hy0, hy1, hy2, hy3, hy4, hsig_eq 0, hsig_eq 1, hsig_eq 2, hsig_eq 3, hsig_eq 4]
    exact hdw.2.2.2



end Paley7T6Inducibility.FlagCert
