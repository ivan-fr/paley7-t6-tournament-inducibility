import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Core Definitions: Tournaments, Paley(7), `T₁₁`, and `T₆(P₇)`

Defines finite tournaments, the 7-vertex Paley tournament `P7`,
the 5-vertex subtournament `T11`, the unique 6-vertex subtournament `T6P7 = P7|_{0..5}`,
induced sub-tournaments, isomorphism, and copy counts `countT11`, `countT6`, `maxCountT6`.

Proves by pure kernel reduction (`decide`):
- `aut_T11_trivial` (`|Aut(T11)| = 1`) and `emb_T11_unique`
- `T11_prime` (no non-trivial modules) and `T11_strongly_connected`
- `T6P7_prime` (no non-trivial modules) and `T6P7_strongly_connected`
- `T6P7_aut_card`: `|Aut(T6P7)| = 3` (explicitly `{id, x ↦ (2*(x-6)+6)%7, x ↦ (4*(x-6)+6)%7}`)
- `T6P7_delete_induces_T11`: every 5-subset of `T6P7` induces `T11`
- `T6P7_scores`: every vertex of `T6P7` has out-degree 2 or 3 (score sequence `(2,2,2,3,3,3)`)
- `P7_subset5_induces_T11`, `countT11_P7` (`= 21`)
- `P7_subset6_induces_T6P7`, `countT6_P7` (`= 7`).
-/

namespace Paley7T6Inducibility

/-- A tournament on `n` vertices represented by a decidable Boolean adjacency relation. -/
structure Tournament (n : ℕ) where
  adj : Fin n → Fin n → Bool
  irrefl : ∀ i : Fin n, adj i i = false
  total : ∀ i j : Fin n, i ≠ j → adj i j = !(adj j i)
deriving DecidableEq

namespace Tournament

/-- In a tournament, `adj i j = true` implies `adj j i = false`. -/
lemma adj_antisymm {n : ℕ} (T : Tournament n) {i j : Fin n} (h : T.adj i j = true) :
    T.adj j i = false := by
  by_cases hij : i = j
  · subst hij; rw [T.irrefl] at h; cases h
  · have ht := T.total i j hij
    rw [h] at ht
    cases hji : T.adj j i
    · rfl
    · rw [hji] at ht; cases ht

/-- In a tournament, if `i ≠ j` and `adj i j = false` then `adj j i = true`. -/
lemma adj_of_ne_false {n : ℕ} (T : Tournament n) {i j : Fin n} (hij : i ≠ j)
    (h : T.adj i j = false) : T.adj j i = true := by
  have ht := T.total i j hij
  rw [h] at ht
  cases hji : T.adj j i
  · rw [hji] at ht; cases ht
  · rfl

lemma total_cases {n : ℕ} (T : Tournament n) (i j : Fin n) (h : i ≠ j) :
    (T.adj i j = true ∧ T.adj j i = false) ∨ (T.adj i j = false ∧ T.adj j i = true) := by
  have htot := T.total i j h
  cases hij : T.adj i j <;> cases hji : T.adj j i <;> simp [hij, hji] at htot ⊢

/-- Construct a tournament on `n` vertices from a bitmask encoding upper-triangular pairs `i < j`. -/
def pairBitIndex (n i j : ℕ) : ℕ :=
  i * n - i * (i + 1) / 2 + (j - i - 1)

def ofBitmask (n : ℕ) (mask : ℕ) : Tournament n where
  adj i j :=
    if i.val < j.val then mask.testBit (pairBitIndex n i.val j.val)
    else if j.val < i.val then !(mask.testBit (pairBitIndex n j.val i.val))
    else false
  irrefl i := by simp
  total i j hij := by
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ¬ (j.val < i.val) := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hnot]
    · have hnot : ¬ (i.val < j.val) := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hnot]

/-- Induced sub-tournament along an injective embedding `f : Fin k → Fin n`. -/
def induced {n k : ℕ} (T : Tournament n) (f : Fin k → Fin n) (hf : Function.Injective f) :
    Tournament k where
  adj i j := T.adj (f i) (f j)
  irrefl i := T.irrefl (f i)
  total i j hij := T.total (f i) (f j) (fun h => hij (hf h))

/-- Tournament isomorphism. -/
def IsIso {n : ℕ} (T₁ T₂ : Tournament n) : Prop :=
  ∃ e : Fin n ≃ Fin n, ∀ i j : Fin n, T₁.adj i j = T₂.adj (e i) (e j)

lemma IsIso.refl {n : ℕ} (T : Tournament n) : IsIso T T :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

lemma IsIso.symm {n : ℕ} {T₁ T₂ : Tournament n} (h : IsIso T₁ T₂) : IsIso T₂ T₁ := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, fun i j => ?_⟩
  have := he (e.symm i) (e.symm j)
  simpa using this.symm

lemma IsIso.trans {n : ℕ} {T₁ T₂ T₃ : Tournament n} (h₁ : IsIso T₁ T₂) (h₂ : IsIso T₂ T₃) :
    IsIso T₁ T₃ := by
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  refine ⟨e₁.trans e₂, fun i j => ?_⟩
  rw [he₁ i j, he₂ (e₁ i) (e₁ j)]
  rfl

/-- An ordered embedding of `H` into `T` as an induced sub-tournament. -/
def IsEmb {k n : ℕ} (H : Tournament k) (T : Tournament n) (f : Fin k → Fin n) : Prop :=
  Function.Injective f ∧ ∀ i j : Fin k, H.adj i j = T.adj (f i) (f j)

noncomputable instance instDecidableIsEmb {k n : ℕ} (H : Tournament k) (T : Tournament n)
    (f : Fin k → Fin n) : Decidable (H.IsEmb T f) :=
  Classical.propDecidable _

/-- A `k`-element subset `S ⊆ Fin n` induces a copy of `H` in `T`. -/
def Induces {k n : ℕ} (T : Tournament n) (H : Tournament k) (S : Finset (Fin n)) : Prop :=
  ∃ f : Fin k → Fin n, IsEmb H T f ∧ Finset.image f Finset.univ = S

noncomputable instance instDecidableInduces {k n : ℕ} (T : Tournament n) (H : Tournament k)
    (S : Finset (Fin n)) : Decidable (T.Induces H S) :=
  Classical.propDecidable _

/-- The number of `k`-subsets of `T` inducing `H`. -/
noncomputable def countCopy {k n : ℕ} (H : Tournament k) (T : Tournament n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T.Induces H S) |>.card

end Tournament

/-- Quadratic residue predicate mod 7: `d ∈ {1, 2, 4}`. -/
def isQR7 (i j : Fin 7) : Bool :=
  let d := (j.val + 7 - i.val) % 7
  d == 1 || d == 2 || d == 4

/-- The 7-vertex Paley tournament `P₇ = QR₇`. -/
def P7 : Tournament 7 where
  adj := isQR7
  irrefl := by decide
  total := by decide

/-- The 5-vertex strongly connected prime tournament `T₁₁`, obtained by restricting `P₇` to `{0,1,2,3,4}`. -/
def T11 : Tournament 5 :=
  P7.induced (fun i : Fin 5 => ⟨i.val, by omega⟩) (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))

/-- The unique 6-vertex subtournament `T₆(P₇)`, obtained by restricting `P₇` to `{0,1,2,3,4,5}`. -/
def T6P7 : Tournament 6 :=
  P7.induced (fun i : Fin 6 => ⟨i.val, by omega⟩) (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))

/-- Number of induced copies of `T₁₁` in a tournament `T`. -/
noncomputable def countT11 {n : ℕ} (T : Tournament n) : ℕ :=
  Tournament.countCopy T11 T

/-- Number of induced copies of `T₆(P₇)` in a tournament `T`. -/
noncomputable def countT6 {n : ℕ} (T : Tournament n) : ℕ :=
  Tournament.countCopy T6P7 T

/-- Maximum number of induced copies of `T₆(P₇)` over all tournaments on `n` vertices. -/
noncomputable def maxCountT6 (n : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ T : Tournament n, countT6 T = c}

/-! ### Properties of `T₁₁` -/

private def vec5 (p0 p1 p2 p3 p4 : Fin 5) : Fin 5 → Fin 5
  | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2 | ⟨3, _⟩ => p3 | ⟨4, _⟩ => p4

private def checkAutT11Trivial : Bool :=
  (List.finRange 5).all fun p0 =>
    (List.finRange 5).all fun p1 =>
      (List.finRange 5).all fun p2 =>
        (List.finRange 5).all fun p3 =>
          (List.finRange 5).all fun p4 =>
            let f := vec5 p0 p1 p2 p3 p4
            let inj := (List.finRange 5).all fun i => (List.finRange 5).all fun j =>
              (i == j) || (f i != f j)
            let hom := (List.finRange 5).all fun i => (List.finRange 5).all fun j =>
              T11.adj i j == T11.adj (f i) (f j)
            !(inj && hom) || (p0 == 0 && p1 == 1 && p2 == 2 && p3 == 3 && p4 == 4)

private lemma checkAutT11Trivial_ok : checkAutT11Trivial = true := by decide

/-- `T₁₁` has trivial automorphism group (`|Aut(T₁₁)| = 1`). -/
theorem aut_T11_trivial :
    ∀ e : Equiv.Perm (Fin 5), (∀ i j : Fin 5, T11.adj i j = T11.adj (e i) (e j)) →
      e = Equiv.refl (Fin 5) := by
  intro e he
  have hchk := checkAutT11Trivial_ok
  unfold checkAutT11Trivial at hchk
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
  have hspec := hchk (e 0) (e 1) (e 2) (e 3) (e 4)
  have hvec : ∀ i : Fin 5, vec5 (e 0) (e 1) (e 2) (e 3) (e 4) i = e i := by
    intro i; fin_cases i <;> rfl
  have hinj : ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>
      (i == j) || (vec5 (e 0) (e 1) (e 2) (e 3) (e 4) i != vec5 (e 0) (e 1) (e 2) (e 3) (e 4) j)) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    intro i j
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr (by rw [hvec i, hvec j]; exact fun h => hij (e.injective h))
  have hhom : ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>
      T11.adj i j == T11.adj (vec5 (e 0) (e 1) (e 2) (e 3) (e 4) i) (vec5 (e 0) (e 1) (e 2) (e 3) (e 4) j)) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
    intro i j; rw [hvec i, hvec j]; exact he i j
  rw [hinj, hhom] at hspec
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hspec
  rcases hspec with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3, h4]

/-- Every embedding of `T₁₁` onto a given 5-subset `S` is unique. -/
lemma emb_T11_unique {n : ℕ} (T : Tournament n) {f g : Fin 5 → Fin n}
    (hf : Tournament.IsEmb T11 T f) (hg : Tournament.IsEmb T11 T g)
    (himg : Finset.image f Finset.univ = Finset.image g Finset.univ) : f = g := by
  have hmem : ∀ i : Fin 5, ∃ j : Fin 5, g j = f i := by
    intro i
    have hi : f i ∈ Finset.image g Finset.univ := by
      rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  choose e he using hmem
  have he_inj : Function.Injective e := by
    intro a b hab
    have h1 : f a = f b := by rw [← he a, ← he b, hab]
    exact hf.1 h1
  have he_bij : Function.Bijective e := Finite.injective_iff_bijective.mp he_inj
  let perm : Equiv.Perm (Fin 5) := Equiv.ofBijective e he_bij
  have hperm_aut : ∀ i j : Fin 5, T11.adj i j = T11.adj (perm i) (perm j) := by
    intro i j
    rw [hf.2 i j, hg.2 (perm i) (perm j)]
    show T.adj (f i) (f j) = T.adj (g (e i)) (g (e j))
    rw [he i, he j]
  have hrefl := aut_T11_trivial perm hperm_aut
  funext i
  have hpi : e i = i := by
    change perm i = Equiv.refl (Fin 5) i
    rw [hrefl]
  rw [← he i, hpi]

/-- A subset `M` of a tournament is a module if every external vertex sees `M` uniformly. -/
def IsModule {n : ℕ} (T : Tournament n) (M : Finset (Fin n)) : Prop :=
  ∀ v : Fin n, v ∉ M → ∀ u₁ ∈ M, ∀ u₂ ∈ M, T.adj v u₁ = T.adj v u₂

private def isModuleMask5 (m : Fin 32) : Bool :=
  let inM (i : Fin 5) : Bool := ((m.val >>> i.val) &&& 1) != 0
  (List.finRange 5).all fun v =>
    if inM v then true
    else (List.finRange 5).all fun u1 =>
      if !inM u1 then true
      else (List.finRange 5).all fun u2 =>
        if !inM u2 then true
        else T11.adj v u1 == T11.adj v u2

private def popcount5 (m : Fin 32) : Nat :=
  ((m.val &&& 1) + ((m.val >>> 1) &&& 1) + ((m.val >>> 2) &&& 1) +
   ((m.val >>> 3) &&& 1) + ((m.val >>> 4) &&& 1))

private lemma T11_prime_mask :
    ∀ m : Fin 32, isModuleMask5 m = true →
      popcount5 m = 0 ∨ popcount5 m = 1 ∨ popcount5 m = 5 := by
  decide

/-- `T₁₁` is prime (has no non-trivial modules of size 2, 3, or 4). -/
theorem T11_prime :
    ∀ M : Finset (Fin 5), IsModule T11 M → M.card = 0 ∨ M.card = 1 ∨ M.card = 5 := by
  intro M hM
  let b (i : Fin 5) : Nat := if i ∈ M then 1 else 0
  let mv : Nat := b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4
  have hlt : mv < 32 := by
    have h0 : b 0 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h1 : b 1 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h2 : b 2 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h3 : b 3 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h4 : b 4 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    omega
  let m : Fin 32 := ⟨mv, hlt⟩
  have hbit : ∀ i : Fin 5, (((m.val >>> i.val) &&& 1) != 0) = decide (i ∈ M) := by
    intro i; dsimp only [m, mv, b]
    fin_cases i <;>
      by_cases c0 : (0 : Fin 5) ∈ M <;> by_cases c1 : (1 : Fin 5) ∈ M <;>
      by_cases c2 : (2 : Fin 5) ∈ M <;> by_cases c3 : (3 : Fin 5) ∈ M <;>
      by_cases c4 : (4 : Fin 5) ∈ M <;> simp [c0, c1, c2, c3, c4]
  have hcard : popcount5 m = M.card := by
    have hsum : M.card = ∑ i : Fin 5, b i := by
      dsimp [b]
      rw [← Finset.sum_filter]
      simp [Finset.filter_mem_eq_inter]
    rw [hsum, Fin.sum_univ_five]
    dsimp only [popcount5, m, mv, b]
    by_cases c0 : (0 : Fin 5) ∈ M <;> by_cases c1 : (1 : Fin 5) ∈ M <;>
    by_cases c2 : (2 : Fin 5) ∈ M <;> by_cases c3 : (3 : Fin 5) ∈ M <;>
    by_cases c4 : (4 : Fin 5) ∈ M <;> simp [c0, c1, c2, c3, c4]
  have hmod : isModuleMask5 m = true := by
    unfold isModuleMask5
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro v; simp only [hbit v]
    by_cases hv : v ∈ M
    · simp [hv]
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.all_eq_true, List.mem_finRange, true_implies]
      intro u1; simp only [hbit u1]
      by_cases hu1 : u1 ∈ M
      · simp only [hu1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.all_eq_true, List.mem_finRange, true_implies]
        intro u2; simp only [hbit u2]
        by_cases hu2 : u2 ∈ M
        · simp only [hu2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
          exact hM v hv u1 hu1 u2 hu2
        · simp [hu2]
      · simp [hu1]
  rw [← hcard]
  exact T11_prime_mask m hmod

/-! ### Properties of `T₆(P₇)` -/

private def isModuleMask6 (m : Fin 64) : Bool :=
  let inM (i : Fin 6) : Bool := ((m.val >>> i.val) &&& 1) != 0
  (List.finRange 6).all fun v =>
    if inM v then true
    else (List.finRange 6).all fun u1 =>
      if !inM u1 then true
      else (List.finRange 6).all fun u2 =>
        if !inM u2 then true
        else T6P7.adj v u1 == T6P7.adj v u2

private def popcount6 (m : Fin 64) : Nat :=
  ((m.val &&& 1) + ((m.val >>> 1) &&& 1) + ((m.val >>> 2) &&& 1) +
   ((m.val >>> 3) &&& 1) + ((m.val >>> 4) &&& 1) + ((m.val >>> 5) &&& 1))

private lemma T6P7_prime_mask :
    ∀ m : Fin 64, isModuleMask6 m = true →
      popcount6 m = 0 ∨ popcount6 m = 1 ∨ popcount6 m = 6 := by
  decide

/-- `T₆(P₇)` is prime (has no non-trivial modules of size 2, 3, 4, or 5). -/
theorem T6P7_prime :
    ∀ M : Finset (Fin 6), IsModule T6P7 M → M.card = 0 ∨ M.card = 1 ∨ M.card = 6 := by
  intro M hM
  let b (i : Fin 6) : Nat := if i ∈ M then 1 else 0
  let mv : Nat := b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5
  have hlt : mv < 64 := by
    have h0 : b 0 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h1 : b 1 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h2 : b 2 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h3 : b 3 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h4 : b 4 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h5 : b 5 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    omega
  let m : Fin 64 := ⟨mv, hlt⟩
  have hbit : ∀ i : Fin 6, (((m.val >>> i.val) &&& 1) != 0) = decide (i ∈ M) := by
    intro i; dsimp only [m, mv, b]
    have h0 : b 0 < 2 := by dsimp [b]; split_ifs <;> omega
    have h1 : b 1 < 2 := by dsimp [b]; split_ifs <;> omega
    have h2 : b 2 < 2 := by dsimp [b]; split_ifs <;> omega
    have h3 : b 3 < 2 := by dsimp [b]; split_ifs <;> omega
    have h4 : b 4 < 2 := by dsimp [b]; split_ifs <;> omega
    have h5 : b 5 < 2 := by dsimp [b]; split_ifs <;> omega
    have hex : (((b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5) >>> i.val) &&& 1) = b i := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      match i with
      | ⟨0, _⟩ => change ((b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5) / 1) % 2 = b 0; omega
      | ⟨1, _⟩ => change ((b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5) / 2) % 2 = b 1; omega
      | ⟨2, _⟩ => change ((b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5) / 4) % 2 = b 2; omega
      | ⟨3, _⟩ => change ((b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5) / 8) % 2 = b 3; omega
      | ⟨4, _⟩ => change ((b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5) / 16) % 2 = b 4; omega
      | ⟨5, _⟩ => change ((b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5) / 32) % 2 = b 5; omega
    rw [hex]
    dsimp [b]; by_cases hi : i ∈ M <;> simp [hi]
  have hcard : popcount6 m = M.card := by
    have hsum : M.card = ∑ i : Fin 6, b i := by
      dsimp [b]
      rw [← Finset.sum_filter]
      simp
    rw [hsum, Fin.sum_univ_six]
    have h0 : b 0 < 2 := by dsimp [b]; split_ifs <;> omega
    have h1 : b 1 < 2 := by dsimp [b]; split_ifs <;> omega
    have h2 : b 2 < 2 := by dsimp [b]; split_ifs <;> omega
    have h3 : b 3 < 2 := by dsimp [b]; split_ifs <;> omega
    have h4 : b 4 < 2 := by dsimp [b]; split_ifs <;> omega
    have h5 : b 5 < 2 := by dsimp [b]; split_ifs <;> omega
    unfold popcount6
    dsimp only [m, mv]
    repeat rw [Nat.shiftRight_eq_div_pow]
    repeat rw [Nat.and_one_is_mod]
    omega
  have hmod : isModuleMask6 m = true := by
    unfold isModuleMask6
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro v; simp only [hbit v]
    by_cases hv : v ∈ M
    · simp [hv]
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.all_eq_true, List.mem_finRange, true_implies]
      intro u1; simp only [hbit u1]
      by_cases hu1 : u1 ∈ M
      · simp only [hu1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.all_eq_true, List.mem_finRange, true_implies]
        intro u2; simp only [hbit u2]
        by_cases hu2 : u2 ∈ M
        · simp only [hu2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
          exact hM v hv u1 hu1 u2 hu2
        · simp [hu2]
      · simp [hu1]
  rw [← hcard]
  exact T6P7_prime_mask m hmod

/-- Strong connectivity reachability check for 6-vertex tournaments. -/
def reachesIn6 (T : Tournament 6) : ℕ → Fin 6 → Fin 6 → Bool
  | 0, u, v => u == v
  | k + 1, u, v =>
      reachesIn6 T k u v ||
      (List.finRange 6).any fun w => T.adj u w && reachesIn6 T k w v

/-- `T₆(P₇)` is strongly connected. -/
theorem T6P7_strongly_connected :
    ∀ u v : Fin 6, reachesIn6 T6P7 5 u v = true := by
  decide

/-- Every vertex of `T₆(P₇)` has out-degree 2 or 3 (score sequence `(2,2,2,3,3,3)`). -/
theorem T6P7_outdeg_bounds (v : Fin 6) :
    let d := (Finset.univ.filter fun w : Fin 6 => T6P7.adj v w = true).card
    d = 2 ∨ d = 3 := by
  revert v; decide

/-- The 3 automorphisms of `T₆(P₇)` (restrictions of `Aut(P₇)` fixing vertex `6`). -/
def t6AutFun : Fin 3 → Fin 6 → Fin 6
  | ⟨0, _⟩, i => i
  | ⟨1, _⟩, i => ⟨(2 * i.val + 1) % 7, by have := i.isLt; omega⟩
  | ⟨2, _⟩, i => ⟨(4 * i.val + 3) % 7, by have := i.isLt; omega⟩

private def vec6 (p0 p1 p2 p3 p4 p5 : Fin 6) : Fin 6 → Fin 6
  | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2
  | ⟨3, _⟩ => p3 | ⟨4, _⟩ => p4 | ⟨5, _⟩ => p5

private def checkAutT6 : Bool :=
  (List.finRange 6).all fun p0 =>
    (List.finRange 6).all fun p1 =>
      if p1 == p0 || T6P7.adj 0 1 != T6P7.adj p0 p1 then true
      else (List.finRange 6).all fun p2 =>
        if p2 == p0 || p2 == p1 || T6P7.adj 0 2 != T6P7.adj p0 p2 || T6P7.adj 1 2 != T6P7.adj p1 p2 then true
        else (List.finRange 6).all fun p3 =>
          if p3 == p0 || p3 == p1 || p3 == p2 ||
             T6P7.adj 0 3 != T6P7.adj p0 p3 || T6P7.adj 1 3 != T6P7.adj p1 p3 || T6P7.adj 2 3 != T6P7.adj p2 p3 then true
          else (List.finRange 6).all fun p4 =>
            if p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
               T6P7.adj 0 4 != T6P7.adj p0 p4 || T6P7.adj 1 4 != T6P7.adj p1 p4 ||
               T6P7.adj 2 4 != T6P7.adj p2 p4 || T6P7.adj 3 4 != T6P7.adj p3 p4 then true
            else (List.finRange 6).all fun p5 =>
              if p5 == p0 || p5 == p1 || p5 == p2 || p5 == p3 || p5 == p4 ||
                 T6P7.adj 0 5 != T6P7.adj p0 p5 || T6P7.adj 1 5 != T6P7.adj p1 p5 ||
                 T6P7.adj 2 5 != T6P7.adj p2 p5 || T6P7.adj 3 5 != T6P7.adj p3 p5 ||
                 T6P7.adj 4 5 != T6P7.adj p4 p5 then true
              else
                let f := vec6 p0 p1 p2 p3 p4 p5
                (List.finRange 3).any fun k => (List.finRange 6).all fun i => f i == t6AutFun k i

private lemma checkAutT6_ok : checkAutT6 = true := by decide

/-- The automorphism group of `T₆(P₇)` has exact cardinality 3. -/
theorem aut_T6P7_classify :
    ∀ e : Equiv.Perm (Fin 6), (∀ i j : Fin 6, T6P7.adj i j = T6P7.adj (e i) (e j)) →
      ∃ k : Fin 3, ∀ i : Fin 6, e i = t6AutFun k i := by
  intro e he
  have hchk := checkAutT6_ok
  unfold checkAutT6 at hchk
  have hne : ∀ a b : Fin 6, a ≠ b → (e a == e b) = false := fun a b hab => by
    simp [e.injective.ne hab]
  have hadj : ∀ a b : Fin 6, (T6P7.adj a b != T6P7.adj (e a) (e b)) = false := fun a b => by
    simp [he a b]
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
  have h1 := hchk (e 0) (e 1)
  simp only [hne 1 0 (by decide), hadj 0 1, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.all_eq_true, List.mem_finRange, true_implies] at h1
  have h2 := h1 (e 2)
  simp only [hne 2 0 (by decide), hne 2 1 (by decide), hadj 0 2, hadj 1 2,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.all_eq_true, List.mem_finRange, true_implies] at h2
  have h3 := h2 (e 3)
  simp only [hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide),
    hadj 0 3, hadj 1 3, hadj 2 3, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.all_eq_true, List.mem_finRange, true_implies] at h3
  have h4 := h3 (e 4)
  simp only [hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide), hne 4 3 (by decide),
    hadj 0 4, hadj 1 4, hadj 2 4, hadj 3 4, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.all_eq_true, List.mem_finRange, true_implies] at h4
  have hspec := h4 (e 5)
  simp only [hne 5 0 (by decide), hne 5 1 (by decide), hne 5 2 (by decide), hne 5 3 (by decide),
    hne 5 4 (by decide), hadj 0 5, hadj 1 5, hadj 2 5, hadj 3 5, hadj 4 5,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.any_eq_true, List.mem_finRange, true_and, List.all_eq_true, true_implies, beq_iff_eq] at hspec
  rcases hspec with ⟨k, hk⟩
  refine ⟨k, fun i => ?_⟩
  have hvec : vec6 (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) i = e i := by fin_cases i <;> rfl
  rw [← hvec]
  exact hk i

lemma t6AutFun_isAut (k : Fin 3) :
    Function.Injective (t6AutFun k) ∧ ∀ i j : Fin 6, T6P7.adj i j = T6P7.adj (t6AutFun k i) (t6AutFun k j) := by
  revert k; decide

lemma t6AutFun_distinct : ∀ k₁ k₂ : Fin 3, (∀ i : Fin 6, t6AutFun k₁ i = t6AutFun k₂ i) → k₁ = k₂ := by
  decide

/-- For any `S ⊆ Fin n` inducing `T₆(P₇)`, there are exactly 3 embeddings `Fin 6 → Fin n` onto `S`. -/
theorem card_emb_T6P7_eq_three {n : ℕ} (T : Tournament n) {S : Finset (Fin n)}
    (hS : T.Induces T6P7 S) :
    (Finset.univ.filter fun f : Fin 6 → Fin n =>
      Tournament.IsEmb T6P7 T f ∧ Finset.image f Finset.univ = S).card = 3 := by
  rcases hS with ⟨f0, hf0, hf0_img⟩
  let E := Finset.univ.filter fun f : Fin 6 → Fin n =>
    Tournament.IsEmb T6P7 T f ∧ Finset.image f Finset.univ = S
  have hbij : E.card = (Finset.univ : Finset (Fin 3)).card := by
    symm
    refine Finset.card_bij (fun k _ => fun i => f0 (t6AutFun k i)) ?_ ?_ ?_
    · intro k _
      have hk := t6AutFun_isAut k
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hf0.1.comp hk.1, fun i j => ?_⟩, ?_⟩
      · rw [hk.2 i j, hf0.2]
      · have hsurj : Function.Surjective (t6AutFun k) :=
          (Finite.injective_iff_bijective.mp hk.1).2
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, ← hf0_img]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨t6AutFun k i, rfl⟩
        · rintro ⟨j, rfl⟩; rcases hsurj j with ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · intro k1 _ k2 _ heq
      apply t6AutFun_distinct
      intro i
      exact hf0.1 (congrFun heq i)
    · intro g hg
      rcases (Finset.mem_filter.mp hg).2 with ⟨hg_emb, hg_img⟩
      have hmem : ∀ i : Fin 6, ∃ j : Fin 6, f0 j = g i := by
        intro i
        have hi : g i ∈ Finset.image f0 Finset.univ := by
          rw [hf0_img, ← hg_img]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)
        rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
        exact ⟨j, hj⟩
      choose e he using hmem
      have he_inj : Function.Injective e := fun a b hab =>
        hg_emb.1 (by rw [← he a, ← he b, hab])
      let perm : Equiv.Perm (Fin 6) := Equiv.ofBijective e (Finite.injective_iff_bijective.mp he_inj)
      have hperm : ∀ i j : Fin 6, T6P7.adj i j = T6P7.adj (perm i) (perm j) := by
        intro i j
        rw [hg_emb.2 i j, hf0.2 (perm i) (perm j)]
        show T.adj (g i) (g j) = T.adj (f0 (e i)) (f0 (e j))
        rw [he i, he j]
      rcases aut_T6P7_classify perm hperm with ⟨k, hk⟩
      refine ⟨k, Finset.mem_univ k, ?_⟩
      funext i
      have : e i = t6AutFun k i := hk i
      rw [← this, he i]
  rw [hbij, Finset.card_fin]

/-! ### `P₇` Subtournament Properties (`T₁₁` and `T₆(P₇)`) -/

/-- Multiplier `{1, 2, 4}` for `Aut(P₇)`. -/
def p7Mult : Fin 3 → Fin 7
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4

/-- Affine automorphism `i ↦ (a * i + b) % 7` of `P₇`. -/
def p7Aut (a b : Fin 7) (i : Fin 7) : Fin 7 :=
  ⟨(a.val * i.val + b.val) % 7, Nat.mod_lt _ (by decide)⟩

def p7AutEmb5 (a b : Fin 7) (i : Fin 5) : Fin 7 :=
  ⟨(a.val * i.val + b.val) % 7, Nat.mod_lt _ (by decide)⟩

def p7AutEmb6 (a b : Fin 7) (i : Fin 6) : Fin 7 :=
  ⟨(a.val * i.val + b.val) % 7, Nat.mod_lt _ (by decide)⟩

lemma p7Aut_exists_for_pair :
    ∀ u v : Fin 7, u ≠ v →
      ∃ a : Fin 3, ∃ b : Fin 7,
        let e := p7AutEmb5 (p7Mult a) b
        (∀ i j : Fin 5, i ≠ j → e i ≠ e j) ∧
        (∀ i : Fin 5, e i ≠ u ∧ e i ≠ v) ∧
        (∀ i j : Fin 5, T11.adj i j = P7.adj (e i) (e j)) := by
  decide

/-- Every 5-element subset of `P₇` induces `T₁₁`. -/
theorem P7_subset5_induces_T11 (S : Finset (Fin 7)) (hcard : S.card = 5) :
    P7.Induces T11 S := by
  have hcompl_card : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hcard]
  rcases Finset.card_eq_two.mp hcompl_card with ⟨u, v, huv, hcompl⟩
  rcases p7Aut_exists_for_pair u v huv with ⟨a, b, hinj', hdisj, hadj⟩
  let e := p7AutEmb5 (p7Mult a) b
  have hinj : Function.Injective e := fun i j hij => by
    by_contra hne; exact hinj' i j hne hij
  refine ⟨e, ⟨hinj, hadj⟩, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    by_contra hxS
    have hx_compl : e i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩
    rw [hcompl, Finset.mem_insert, Finset.mem_singleton] at hx_compl
    rcases hx_compl with h1 | h2
    · exact (hdisj i).1 h1
    · exact (hdisj i).2 h2
  · rw [hcard, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- `P₇` contains all `C(7, 5) = 21` induced copies of `T₁₁`. -/
theorem countT11_P7 : countT11 P7 = 21 := by
  unfold countT11 Tournament.countCopy
  have hall : ∀ S ∈ ((Finset.univ : Finset (Fin 7)).powersetCard 5), P7.Induces T11 S := by
    intro S hS
    exact P7_subset5_induces_T11 S (Finset.mem_powersetCard.mp hS).2
  rw [Finset.filter_true_of_mem hall, Finset.card_powersetCard, Finset.card_fin]
  decide

lemma p7Aut_exists_for_single :
    ∀ u : Fin 7,
      ∃ b : Fin 7,
        let e := p7AutEmb6 1 b
        (∀ i j : Fin 6, i ≠ j → e i ≠ e j) ∧
        (∀ i : Fin 6, e i ≠ u) ∧
        (∀ i j : Fin 6, T6P7.adj i j = P7.adj (e i) (e j)) := by
  decide

/-- Every 6-element subset of `P₇` induces `T₆(P₇)`. -/
theorem P7_subset6_induces_T6P7 (S : Finset (Fin 7)) (hcard : S.card = 6) :
    P7.Induces T6P7 S := by
  have hcompl_card : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hcard]
  rcases Finset.card_eq_one.mp hcompl_card with ⟨u, hcompl⟩
  rcases p7Aut_exists_for_single u with ⟨b, hinj', hdisj, hadj⟩
  let e := p7AutEmb6 1 b
  have hinj : Function.Injective e := fun i j hij => by
    by_contra hne; exact hinj' i j hne hij
  refine ⟨e, ⟨hinj, hadj⟩, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    by_contra hxS
    have hx_compl : e i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩
    rw [hcompl, Finset.mem_singleton] at hx_compl
    exact hdisj i hx_compl
  · rw [hcard, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- `P₇` contains all `C(7, 6) = 7` induced copies of `T₆(P₇)`. -/
theorem countT6_P7 : countT6 P7 = 7 := by
  unfold countT6 Tournament.countCopy
  have hall : ∀ S ∈ ((Finset.univ : Finset (Fin 7)).powersetCard 6), P7.Induces T6P7 S := by
    intro S hS
    exact P7_subset6_induces_T6P7 S (Finset.mem_powersetCard.mp hS).2
  rw [Finset.filter_true_of_mem hall, Finset.card_powersetCard, Finset.card_fin]
  decide

/-- Every 5-subset of `T₆(P₇)` (deleting any single vertex) induces `T₁₁`. -/
theorem T6P7_delete_induces_T11 (v : Fin 6) :
    T6P7.Induces T11 (Finset.univ.erase v) := by
  let S7 : Finset (Fin 7) := (Finset.univ.erase v).image (fun i : Fin 6 => ⟨i.val, by omega⟩)
  have hS7_card : S7.card = 5 := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  rcases P7_subset5_induces_T11 S7 hS7_card with ⟨e, ⟨he_inj, he_adj⟩, he_img⟩
  have hlt : ∀ k : Fin 5, (e k).val < 6 := by
    intro k
    have hk : e k ∈ S7 := by rw [← he_img]; exact Finset.mem_image_of_mem e (Finset.mem_univ k)
    rcases Finset.mem_image.mp hk with ⟨i, _, hi⟩
    rw [← hi]; exact i.isLt
  let f : Fin 5 → Fin 6 := fun k => ⟨(e k).val, hlt k⟩
  have hf_inj : Function.Injective f := fun a b hab =>
    he_inj (Fin.ext (show (e a).val = (e b).val from congrArg Fin.val hab))
  refine ⟨f, ⟨hf_inj, fun a b => ?_⟩, ?_⟩
  · exact he_adj a b
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      have hk : e k ∈ S7 := by rw [← he_img]; exact Finset.mem_image_of_mem e (Finset.mem_univ k)
      rcases Finset.mem_image.mp hk with ⟨i, hi, hei⟩
      have hfx : f k = i := Fin.ext (by simpa [f] using congrArg Fin.val hei.symm)
      rw [hfx]; exact hi
    · intro hx
      have hx7 : (⟨x.val, by omega⟩ : Fin 7) ∈ S7 := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rw [← he_img] at hx7
      rcases Finset.mem_image.mp hx7 with ⟨k, _, hk⟩
      exact ⟨k, Fin.ext (by simpa [f] using congrArg Fin.val hk)⟩

/-- Any 5-subset of a 6-subset inducing `T₆(P₇)` induces `T₁₁`. -/
theorem induces_T11_of_induces_T6P7_erase {n : ℕ} (T : Tournament n) {S : Finset (Fin n)}
    (hS : T.Induces T6P7 S) {v : Fin n} (hv : v ∈ S) :
    T.Induces T11 (S.erase v) := by
  rcases hS with ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
  rw [← hf_img] at hv
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  rcases T6P7_delete_induces_T11 w with ⟨g, ⟨hg_inj, hg_adj⟩, hg_img⟩
  refine ⟨f ∘ g, ⟨hf_inj.comp hg_inj, fun a b => ?_⟩, ?_⟩
  · rw [hg_adj a b, hf_adj]; rfl
  · rw [Finset.image_comp, hg_img, ← hf_img, Finset.image_erase hf_inj]

/-- If `countT6 T > 0`, then `countT11 T > 0` (every `T₆(P₇)` contains a `T₁₁`). -/
theorem countT11_pos_of_countT6_pos {n : ℕ} (T : Tournament n) (h : 0 < countT6 T) :
    0 < countT11 T := by
  unfold countT6 Tournament.countCopy at h
  rcases Finset.card_pos.mp h with ⟨S, hS⟩
  rcases Finset.mem_filter.mp hS with ⟨hS6, hT6⟩
  have hcard : S.card = 6 := (Finset.mem_powersetCard.mp hS6).2
  rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨v, hv⟩
  have hT11 := induces_T11_of_induces_T6P7_erase T hT6 hv
  unfold countT11 Tournament.countCopy
  refine Finset.card_pos.mpr ⟨S.erase v, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hT11⟩⟩
  rw [Finset.card_erase_of_mem hv, hcard]

end Paley7T6Inducibility
