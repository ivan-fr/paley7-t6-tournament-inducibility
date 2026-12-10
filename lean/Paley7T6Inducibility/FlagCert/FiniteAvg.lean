import Paley7T6Inducibility.Defs
import Paley7T6Inducibility.Classify7
import Paley7T6Inducibility.FlagCert.Params
import Paley7T6Inducibility.FlagCert.CanonBridge
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-!
# Finite-`n` Averaging of the Order-7 Flag-Algebra Stability Certificate

Establishes `exists_stable_T11_seed` via pure finite double-counting over
ordered embeddings `Fin 7 ↪ Fin n` (zero Szemerédi Regularity Lemma, zero
graphons, zero compactness):

For every `n ≥ N₀_flag` (`N₀_flag = 10^15`) and every tournament `T : Tournament n`
with `20 * countT11 T ≥ 3 * Nat.choose n 5`, there exists a 7-partition
`P : PartitionStats T` (induced by a `T₁₁`-seed `y : Fin 5 ↪ Fin n`) satisfying
  `8 * P.epsB + 50 * P.epsE + 140 * P.bal ≤ 1 / 30`.
-/

namespace Paley7T6Inducibility.FlagCert

open scoped Classical

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; by_cases hp : p x; exact Or.inl ⟨hx, hp⟩; exact Or.inr ⟨hx, hp⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Explicit finite threshold for the order-7 flag-algebra averaging lemma. -/
def N0_flag : ℕ := 10 ^ 15

/-- Every integer entry of every SOS vector across all 3 active blocks has magnitude `≤ 10^7`. -/
def allVecsBounded : Bool :=
  let chkVec (v : Array Int) : Bool := v.all fun x => decide (-10000000 ≤ x ∧ x ≤ 10000000)
  let chkBlk (b : Array (Array Int)) : Bool := b.all chkVec
  chkBlk blkVecs0 && chkBlk blkVecs1 && chkBlk blkVecs2

lemma allVecsBounded_ok : allVecsBounded = true := by decide +kernel

/-- Total number of SOS vectors across the 3 active blocks is 24 (`4 + 8 + 12 = 24`). -/
lemma total_rank_eq :
    blkVecs0.size + blkVecs1.size + blkVecs2.size = 24 := by
  decide

/-- Quantitative stability data of a 7-partition `V₀ ⊔ ... ⊔ V₆ ⊔ B` of a tournament `T` on `n` vertices. -/
structure PartitionStats {n : ℕ} (T : Tournament n) where
  part : Fin n → Option (Fin 7)

namespace PartitionStats

/-- Good part fiber `V i = {v | part v = some i}`. -/
def goodFiber {n : ℕ} {T : Tournament n} (P : PartitionStats T) (i : Fin 7) : Finset (Fin n) :=
  Finset.univ.filter (fun v => P.part v = some i)

/-- Bad vertex set `B = {v | part v = none}`. -/
def badSet {n : ℕ} {T : Tournament n} (P : PartitionStats T) : Finset (Fin n) :=
  Finset.univ.filter (fun v => P.part v = none)

/-- Weight of part `i`: `w_i = |V_i| / n`. -/
noncomputable def w {n : ℕ} {T : Tournament n} (P : PartitionStats T) (i : Fin 7) : ℚ :=
  ((P.goodFiber i).card : ℚ) / (n : ℚ)

/-- Fraction of bad vertices `ε_B = |B| / n`. -/
noncomputable def epsB {n : ℕ} {T : Tournament n} (P : PartitionStats T) : ℚ :=
  ((P.badSet).card : ℚ) / (n : ℚ)

/-- Number of ordered bad crossing pairs `(u, v)` in `(V \ B) × (V \ B)`. -/
noncomputable def badCrossOrdered {n : ℕ} {T : Tournament n} (P : PartitionStats T) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
    match P.part uv.1, P.part uv.2 with
    | some i, some j => i ≠ j ∧ T.adj uv.1 uv.2 ≠ P7.adj i j
    | _, _ => false).card

/-- Normalized bad crossing arc density `ε_E = badCrossOrdered / n²` (equals `2 * E_bad / n²`). -/
noncomputable def epsE {n : ℕ} {T : Tournament n} (P : PartitionStats T) : ℚ :=
  (P.badCrossOrdered : ℚ) / ((n : ℚ) ^ 2)

/-- Balance defect `bal = ∑_{i : Fin 7} (w_i - 1/7)²`. -/
noncomputable def bal {n : ℕ} {T : Tournament n} (P : PartitionStats T) : ℚ :=
  ∑ i : Fin 7, (P.w i - 1 / 7) ^ 2

lemma sum_w_add_epsB {n : ℕ} (hn : 0 < n) {T : Tournament n} (P : PartitionStats T) :
    (∑ i : Fin 7, P.w i) + P.epsB = 1 := by
  unfold w epsB goodFiber badSet
  rw [← Finset.sum_div, ← add_div]
  have hcard : (∑ i : Fin 7, (Finset.univ.filter (fun v : Fin n => P.part v = some i)).card) +
      (Finset.univ.filter (fun v : Fin n => P.part v = none)).card = n := by
    have hdisj : ∀ i j : Fin 7, i ≠ j →
        Disjoint (Finset.univ.filter (fun v : Fin n => P.part v = some i))
                 (Finset.univ.filter (fun v : Fin n => P.part v = some j)) := by
      intro i j hij; rw [Finset.disjoint_left]; intro v h1 h2
      have := ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      exact hij (Option.some.inj this)
    rw [← Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij)]
    have hdisjB : Disjoint (Finset.univ.biUnion fun i : Fin 7 => Finset.univ.filter (fun v : Fin n => P.part v = some i))
        (Finset.univ.filter (fun v : Fin n => P.part v = none)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hi⟩
      have := ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp h2).2)
      cases this
    rw [← Finset.card_union_of_disjoint hdisjB]
    have huniv : (Finset.univ.biUnion fun i : Fin 7 => Finset.univ.filter (fun v : Fin n => P.part v = some i)) ∪
        (Finset.univ.filter (fun v : Fin n => P.part v = none)) = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      cases h : P.part v with
      | none => exact Or.inr rfl
      | some i => exact Or.inl ⟨i, rfl⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [← Nat.cast_sum, ← Nat.cast_add, hcard, div_self hn']

end PartitionStats

/-- Given a `T₁₁`-embedding `y : Fin 5 ↪ Fin n` into `T`, define the induced 7-partition
`seedPartition T y` on `Fin n` (putting `y k ↦ some k` and every `v ∉ im(y)` via `sigToPart`). -/
def seedPartition {n : ℕ} (T : Tournament n) (y : Fin 5 ↪ Fin n) : PartitionStats T where
  part v :=
    if v = y 0 then some 0
    else if v = y 1 then some 1
    else if v = y 2 then some 2
    else if v = y 3 then some 3
    else if v = y 4 then some 4
    else
      let sig : Nat :=
        bbit (T.adj v (y 0)) + (bbit (T.adj v (y 1)) <<< 1) + (bbit (T.adj v (y 2)) <<< 2) +
        (bbit (T.adj v (y 3)) <<< 3) + (bbit (T.adj v (y 4)) <<< 4)
      let p := sigToPart.getD sig 7
      if hp : p < 7 then some ⟨p, hp⟩ else none

/-- Generic finite SOS overlap lemma:
for ANY `(t, s)` with `t + 2*s = 7`, any filter `P` on `φ : Fin t ↪ Fin n`, and any
function `val : (Fin t ↪ Fin n) → (Fin s ↪ Fin n) → Int` bounded by `|val φ g| ≤ M`,
summing `val (f|_t) (f|_{s₁}) * val (f|_t) (f|_{s₂})` over all `f : Fin 7 ↪ Fin n`
satisfies the exact non-negative square + overlap correction lower bound! -/
lemma sum_emb7_sos_ge {n t s : ℕ} (hts : t + 2 * s = 7) (M : ℕ)
    (P : (Fin t ↪ Fin n) → Bool)
    (val : (Fin t ↪ Fin n) → (Fin s ↪ Fin n) → Int)
    (hbound : ∀ φ g, -(M : Int) ≤ val φ g ∧ val φ g ≤ (M : Int)) :
    (∑ f : Fin 7 ↪ Fin n,
      let φ : Fin t ↪ Fin n := ⟨fun i => f ⟨i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega)⟩
      let g₁ : Fin s ↪ Fin n := ⟨fun i => f ⟨t + i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega)⟩
      let g₂ : Fin s ↪ Fin n := ⟨fun i => f ⟨t + s + i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega)⟩
      if P φ then val φ g₁ * val φ g₂ else 0) ≥
    -((M : Int) ^ 2) * ((n.descFactorial t : Int) * ((n - t).descFactorial s : Int) ^ 2 - (n.descFactorial 7 : Int)) := by
  -- Biject `f : Fin 7 ↪ Fin n` with triples `(φ : Fin t ↪ Fin n, g₁ : Fin s ↪ (V \ im φ), g₂ : Fin s ↪ (V \ im φ))` with disjoint images!
  let splitF (f : Fin 7 ↪ Fin n) : (Fin t ↪ Fin n) × (Fin s ↪ Fin n) × (Fin s ↪ Fin n) :=
    (⟨fun i => f ⟨i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega)⟩,
     ⟨fun i => f ⟨t + i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega)⟩,
     ⟨fun i => f ⟨t + s + i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega)⟩)
  -- Group by `φ : Fin t ↪ Fin n`
  let GoodG (φ : Fin t ↪ Fin n) : Finset (Fin s ↪ Fin n) :=
    Finset.univ.filter fun g => Disjoint (Finset.univ.image φ) (Finset.univ.image g)
  let DisjPairs (φ : Fin t ↪ Fin n) : Finset ((Fin s ↪ Fin n) × (Fin s ↪ Fin n)) :=
    (GoodG φ ×ˢ GoodG φ).filter fun p => Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)
  have hcard_GoodG : ∀ φ : Fin t ↪ Fin n, (GoodG φ).card = (n - t).descFactorial s := by
    intro φ
    have hcard_rem : Fintype.card {x : Fin n // x ∉ Finset.univ.image φ} = n - t := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_image_of_injective _ φ.injective, Finset.card_fin]
    have heq : (GoodG φ).card = Fintype.card (Fin s ↪ {x : Fin n // x ∉ Finset.univ.image φ}) := by
      refine Finset.card_bij
        (fun g hg => ⟨fun i => ⟨g i, Finset.disjoint_right.mp (Finset.mem_filter.mp hg).2 (Finset.mem_image_of_mem g (Finset.mem_univ i))⟩,
          fun a b h => g.injective (congrArg Subtype.val h)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun g₁ _ g₂ _ h => by apply Function.Embedding.ext; intro i; exact congrArg (fun e : Fin s ↪ _ => (e i).val) h)
        (fun e _ => ⟨⟨fun i => (e i).val, fun a b h => e.injective (Subtype.ext h)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mpr fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (e i).property⟩,
          by ext i; rfl⟩)
    rw [heq, Fintype.card_embedding_eq, Fintype.card_fin, hcard_rem]
  -- Biject `{f : Fin 7 ↪ Fin n | (splitF f).1 = φ}` with `DisjPairs φ`!
  have hfib_sum : ∀ φ : Fin t ↪ Fin n,
      (∑ f ∈ Finset.univ.filter (fun f : Fin 7 ↪ Fin n => (splitF f).1 = φ),
        if P (splitF f).1 then val (splitF f).1 (splitF f).2.1 * val (splitF f).1 (splitF f).2.2 else 0) =
      if P φ then ∑ p ∈ DisjPairs φ, val φ p.1 * val φ p.2 else 0 := by
    intro φ
    have hbij :
        (∑ f ∈ Finset.univ.filter (fun f : Fin 7 ↪ Fin n => (splitF f).1 = φ),
          if P φ then val φ (splitF f).2.1 * val φ (splitF f).2.2 else 0) =
        ∑ p ∈ DisjPairs φ, if P φ then val φ p.1 * val φ p.2 else 0 := by
      refine Finset.sum_bij (fun f _ => ((splitF f).2.1, (splitF f).2.2)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro f hf
        have hφ := (Finset.mem_filter.mp hf).2
        rw [← hφ]
        simp only [DisjPairs, GoodG, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨⟨Finset.disjoint_left.mpr fun x hx1 hx2 => ?_, Finset.disjoint_left.mpr fun x hx1 hx2 => ?_⟩,
                Finset.disjoint_left.mpr fun x hx1 hx2 => ?_⟩
        · rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨b, _, hba⟩
          have := congrArg Fin.val (f.injective hba); dsimp at this; omega
        · rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨b, _, hba⟩
          have := congrArg Fin.val (f.injective hba); dsimp at this; omega
        · rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨b, _, hba⟩
          have := congrArg Fin.val (f.injective hba); dsimp at this; omega
      · intro f₁ hf₁ f₂ hf₂ heq
        have h1 := (Finset.mem_filter.mp hf₁).2
        have h2 := (Finset.mem_filter.mp hf₂).2
        rcases Prod.mk.inj heq with ⟨hg1, hg2⟩
        apply Function.Embedding.ext; intro i
        by_cases hi1 : i.val < t
        · exact congrArg (fun e : Fin t ↪ Fin n => e ⟨i.val, hi1⟩) (h1.trans h2.symm)
        · by_cases hi2 : i.val < t + s
          · have h : f₁ ⟨t + (i.val - t), by omega⟩ = f₂ ⟨t + (i.val - t), by omega⟩ :=
              congrArg (fun e : Fin s ↪ Fin n => e ⟨i.val - t, by omega⟩) hg1
            rwa [show (⟨t + (i.val - t), by omega⟩ : Fin 7) = i from Fin.ext (by dsimp; omega)] at h
          · have h : f₁ ⟨t + s + (i.val - (t + s)), by omega⟩ = f₂ ⟨t + s + (i.val - (t + s)), by omega⟩ :=
              congrArg (fun e : Fin s ↪ Fin n => e ⟨i.val - (t + s), by omega⟩) hg2
            rwa [show (⟨t + s + (i.val - (t + s)), by omega⟩ : Fin 7) = i from Fin.ext (by dsimp; omega)] at h
      · intro ⟨g₁, g₂⟩ hp
        simp only [DisjPairs, GoodG, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨hd1, hd2⟩, hd12⟩
        let fn : Fin 7 → Fin n := fun i =>
          if h1 : i.val < t then φ ⟨i.val, h1⟩
          else if h2 : i.val < t + s then g₁ ⟨i.val - t, by omega⟩
          else g₂ ⟨i.val - (t + s), by omega⟩
        have hfn_inj : Function.Injective fn := by
          intro a b hab
          by_cases ha1 : a.val < t <;> by_cases hb1 : b.val < t
          · simp only [fn, ha1, hb1, ↓reduceDIte] at hab
            exact Fin.ext (congrArg (fun x : Fin t => x.val) (φ.injective hab))
          · simp only [fn, ha1, hb1, ↓reduceDIte] at hab
            split_ifs at hab with hb2
            · exact absurd (Finset.mem_image_of_mem g₁ (Finset.mem_univ _))
                (Finset.disjoint_left.mp hd1 (hab ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _)))
            · exact absurd (Finset.mem_image_of_mem g₂ (Finset.mem_univ _))
                (Finset.disjoint_left.mp hd2 (hab ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _)))
          · simp only [fn, ha1, hb1, ↓reduceDIte] at hab
            split_ifs at hab with ha2
            · exact absurd (Finset.mem_image_of_mem g₁ (Finset.mem_univ _))
                (Finset.disjoint_left.mp hd1 (hab.symm ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _)))
            · exact absurd (Finset.mem_image_of_mem g₂ (Finset.mem_univ _))
                (Finset.disjoint_left.mp hd2 (hab.symm ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _)))
          · simp only [fn, ha1, hb1, ↓reduceDIte] at hab
            by_cases ha2 : a.val < t + s <;> by_cases hb2 : b.val < t + s
            · simp only [ha2, hb2, ↓reduceDIte] at hab
              have := congrArg Fin.val (g₁.injective hab); dsimp at this; exact Fin.ext (by omega)
            · simp only [ha2, hb2, ↓reduceDIte] at hab
              exact absurd (Finset.mem_image_of_mem g₂ (Finset.mem_univ _))
                (Finset.disjoint_left.mp hd12 (hab ▸ Finset.mem_image_of_mem g₁ (Finset.mem_univ _)))
            · simp only [ha2, hb2, ↓reduceDIte] at hab
              exact absurd (Finset.mem_image_of_mem g₂ (Finset.mem_univ _))
                (Finset.disjoint_left.mp hd12 (hab.symm ▸ Finset.mem_image_of_mem g₁ (Finset.mem_univ _)))
            · simp only [ha2, hb2, ↓reduceDIte] at hab
              have := congrArg Fin.val (g₂.injective hab); dsimp at this; exact Fin.ext (by omega)
        refine ⟨⟨fn, hfn_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ext i; simp [splitF, fn, i.isLt]⟩, ?_⟩
        ext i
        · simp [splitF, fn, show ¬ (t + i.val < t) by omega, show t + i.val < t + s by omega]
        · simp [splitF, fn, show ¬ (t + s + i.val < t) by omega, show ¬ (t + s + i.val < t + s) by omega]
    have hcongr :
        (∑ f ∈ Finset.univ.filter (fun f : Fin 7 ↪ Fin n => (splitF f).1 = φ),
          if P (splitF f).1 then val (splitF f).1 (splitF f).2.1 * val (splitF f).1 (splitF f).2.2 else 0) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin 7 ↪ Fin n => (splitF f).1 = φ),
          if P φ then val φ (splitF f).2.1 * val φ (splitF f).2.2 else 0 :=
      Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]
    rw [hcongr, hbij]
    by_cases hP : P φ <;> simp [hP]
  -- Now bound each `φ` fiber by `(∑ g ∈ GoodG φ, val φ g)^2 - M^2 * (|GoodG φ|^2 - |DisjPairs φ|)`!
  have hfib_lb : ∀ φ : Fin t ↪ Fin n,
      (if P φ then ∑ p ∈ DisjPairs φ, val φ p.1 * val φ p.2 else 0) ≥
        -((M : Int) ^ 2) * (((GoodG φ).card : Int) ^ 2 - ((DisjPairs φ).card : Int)) := by
    intro φ
    have hsub : DisjPairs φ ⊆ GoodG φ ×ˢ GoodG φ := Finset.filter_subset _ _
    have hcard_le : (DisjPairs φ).card ≤ (GoodG φ).card ^ 2 := by
      calc (DisjPairs φ).card ≤ (GoodG φ ×ˢ GoodG φ).card := Finset.card_le_card hsub
        _ = (GoodG φ).card ^ 2 := by rw [Finset.card_product, sq]
    by_cases hP : P φ
    · simp only [hP, ↓reduceIte]
      have hsq : (∑ p ∈ GoodG φ ×ˢ GoodG φ, val φ p.1 * val φ p.2) = (∑ g ∈ GoodG φ, val φ g) ^ 2 := by
        rw [Finset.sum_product, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g₁ _ => ?_
        simpa using (Finset.mul_sum (GoodG φ) (val φ) (val φ g₁)).symm
      have hdecomp :
          (∑ p ∈ GoodG φ ×ˢ GoodG φ, val φ p.1 * val φ p.2) =
          (∑ p ∈ DisjPairs φ, val φ p.1 * val φ p.2) +
          (∑ p ∈ (GoodG φ ×ˢ GoodG φ) \ DisjPairs φ, val φ p.1 * val φ p.2) :=
        (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
      have hover :
          (∑ p ∈ (GoodG φ ×ˢ GoodG φ) \ DisjPairs φ, val φ p.1 * val φ p.2) ≤
          ((GoodG φ ×ˢ GoodG φ) \ DisjPairs φ).card * (M : Int) ^ 2 := by
        calc (∑ p ∈ (GoodG φ ×ˢ GoodG φ) \ DisjPairs φ, val φ p.1 * val φ p.2)
            ≤ ∑ _p ∈ (GoodG φ ×ˢ GoodG φ) \ DisjPairs φ, (M : Int) ^ 2 := by
                apply Finset.sum_le_sum; intro p _
                have h1 := hbound φ p.1; have h2 := hbound φ p.2
                nlinarith
          _ = ((GoodG φ ×ˢ GoodG φ) \ DisjPairs φ).card * (M : Int) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_sdiff : (((GoodG φ ×ˢ GoodG φ) \ DisjPairs φ).card : Int) =
          ((GoodG φ).card : Int) ^ 2 - ((DisjPairs φ).card : Int) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_product, ← sq, Nat.cast_sub hcard_le, Nat.cast_pow]
      have hsq0 : 0 ≤ (∑ g ∈ GoodG φ, val φ g) ^ 2 := sq_nonneg _
      nlinarith
    · simp only [hP, Bool.false_eq_true, ↓reduceIte]
      have hnn : (0 : Int) ≤ ((GoodG φ).card : Int) ^ 2 - ((DisjPairs φ).card : Int) := by
        have : ((DisjPairs φ).card : Int) ≤ ((GoodG φ).card : Int) ^ 2 := by exact_mod_cast hcard_le
        linarith
      nlinarith [sq_nonneg (M : Int)]
  -- Sum over all `φ : Fin t ↪ Fin n`!
  have hsum_all :
      (∑ f : Fin 7 ↪ Fin n,
        if P (splitF f).1 then val (splitF f).1 (splitF f).2.1 * val (splitF f).1 (splitF f).2.2 else 0) =
      ∑ φ : Fin t ↪ Fin n, if P φ then ∑ p ∈ DisjPairs φ, val φ p.1 * val φ p.2 else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin 7 ↪ Fin n => (splitF f).1) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun φ _ => hfib_sum φ
  have hsum_card_disj : (∑ φ : Fin t ↪ Fin n, (DisjPairs φ).card) = n.descFactorial 7 := by
    have h1 : ∀ φ : Fin t ↪ Fin n,
        (Finset.univ.filter (fun f : Fin 7 ↪ Fin n => (splitF f).1 = φ)).card = (DisjPairs φ).card := by
      intro φ
      have h := hfib_sum φ
      -- Reuse exact bijection cardinality by counting 1s
      refine Finset.card_bij (fun f _ => ((splitF f).2.1, (splitF f).2.2)) ?_ ?_ ?_
      · intro f hf
        have hφ := (Finset.mem_filter.mp hf).2; rw [← hφ]
        simp only [DisjPairs, GoodG, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨⟨Finset.disjoint_left.mpr fun x hx1 hx2 => ?_, Finset.disjoint_left.mpr fun x hx1 hx2 => ?_⟩,
                Finset.disjoint_left.mpr fun x hx1 hx2 => ?_⟩
        · rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp hx2 with ⟨b, _, hba⟩
          have := congrArg Fin.val (f.injective hba); dsimp at this; omega
        · rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp hx2 with ⟨b, _, hba⟩
          have := congrArg Fin.val (f.injective hba); dsimp at this; omega
        · rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp hx2 with ⟨b, _, hba⟩
          have := congrArg Fin.val (f.injective hba); dsimp at this; omega
      · intro f₁ hf₁ f₂ hf₂ heq
        have h1 := (Finset.mem_filter.mp hf₁).2; have h2 := (Finset.mem_filter.mp hf₂).2
        rcases Prod.mk.inj heq with ⟨hg1, hg2⟩; apply Function.Embedding.ext; intro i
        by_cases hi1 : i.val < t
        · exact congrArg (fun e : Fin t ↪ Fin n => e ⟨i.val, hi1⟩) (h1.trans h2.symm)
        · by_cases hi2 : i.val < t + s
          · have h : f₁ ⟨t + (i.val - t), by omega⟩ = f₂ ⟨t + (i.val - t), by omega⟩ :=
              congrArg (fun e : Fin s ↪ Fin n => e ⟨i.val - t, by omega⟩) hg1
            rwa [show (⟨t + (i.val - t), by omega⟩ : Fin 7) = i from Fin.ext (by dsimp; omega)] at h
          · have h : f₁ ⟨t + s + (i.val - (t + s)), by omega⟩ = f₂ ⟨t + s + (i.val - (t + s)), by omega⟩ :=
              congrArg (fun e : Fin s ↪ Fin n => e ⟨i.val - (t + s), by omega⟩) hg2
            rwa [show (⟨t + s + (i.val - (t + s)), by omega⟩ : Fin 7) = i from Fin.ext (by dsimp; omega)] at h
      · intro ⟨g₁, g₂⟩ hp
        simp only [DisjPairs, GoodG, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨hd1, hd2⟩, hd12⟩
        let fn : Fin 7 → Fin n := fun i =>
          if h1 : i.val < t then φ ⟨i.val, h1⟩
          else if h2 : i.val < t + s then g₁ ⟨i.val - t, by omega⟩
          else g₂ ⟨i.val - (t + s), by omega⟩
        have hfn_inj : Function.Injective fn := by
          intro a b hab
          by_cases ha1 : a.val < t <;> by_cases hb1 : b.val < t
          · simp only [fn, ha1, hb1, ↓reduceDIte] at hab; exact Fin.ext (congrArg (fun x : Fin t => x.val) (φ.injective hab))
          · simp only [fn, ha1, hb1, ↓reduceDIte] at hab; split_ifs at hab with hb2
            · exact absurd (Finset.mem_image_of_mem g₁ (Finset.mem_univ _)) (Finset.disjoint_left.mp hd1 (hab ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _)))
            · exact absurd (Finset.mem_image_of_mem g₂ (Finset.mem_univ _)) (Finset.disjoint_left.mp hd2 (hab ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _)))
          · simp only [fn, ha1, hb1, ↓reduceDIte] at hab; split_ifs at hab with ha2
            · exact absurd (Finset.mem_image_of_mem g₁ (Finset.mem_univ _)) (Finset.disjoint_left.mp hd1 (hab.symm ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _)))
            · exact absurd (Finset.mem_image_of_mem g₂ (Finset.mem_univ _)) (Finset.disjoint_left.mp hd2 (hab.symm ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _)))
          · simp only [fn, ha1, hb1, ↓reduceDIte] at hab; by_cases ha2 : a.val < t + s <;> by_cases hb2 : b.val < t + s
            · simp only [ha2, hb2, ↓reduceDIte] at hab; have := congrArg Fin.val (g₁.injective hab); dsimp at this; exact Fin.ext (by omega)
            · simp only [ha2, hb2, ↓reduceDIte] at hab; exact absurd (Finset.mem_image_of_mem g₂ (Finset.mem_univ _)) (Finset.disjoint_left.mp hd12 (hab ▸ Finset.mem_image_of_mem g₁ (Finset.mem_univ _)))
            · simp only [ha2, hb2, ↓reduceDIte] at hab; exact absurd (Finset.mem_image_of_mem g₂ (Finset.mem_univ _)) (Finset.disjoint_left.mp hd12 (hab.symm ▸ Finset.mem_image_of_mem g₁ (Finset.mem_univ _)))
            · simp only [ha2, hb2, ↓reduceDIte] at hab; have := congrArg Fin.val (g₂.injective hab); dsimp at this; exact Fin.ext (by omega)
        refine ⟨⟨fn, hfn_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ext i; simp [splitF, fn, i.isLt]⟩, ?_⟩
        ext i
        · simp [splitF, fn, show ¬ (t + i.val < t) by omega, show t + i.val < t + s by omega]
        · simp [splitF, fn, show ¬ (t + s + i.val < t) by omega, show ¬ (t + s + i.val < t + s) by omega]
    calc (∑ φ : Fin t ↪ Fin n, (DisjPairs φ).card)
        = ∑ φ : Fin t ↪ Fin n, (Finset.univ.filter (fun f : Fin 7 ↪ Fin n => (splitF f).1 = φ)).card :=
            Finset.sum_congr rfl fun φ _ => (h1 φ).symm
      _ = (Finset.univ : Finset (Fin 7 ↪ Fin n)).card :=
            Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _) |>.symm
      _ = n.descFactorial 7 := by rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [hsum_all]
  calc (∑ φ : Fin t ↪ Fin n, if P φ then ∑ p ∈ DisjPairs φ, val φ p.1 * val φ p.2 else 0)
      ≥ ∑ φ : Fin t ↪ Fin n, -((M : Int) ^ 2) * (((GoodG φ).card : Int) ^ 2 - ((DisjPairs φ).card : Int)) :=
          Finset.sum_le_sum fun φ _ => hfib_lb φ
    _ = -((M : Int) ^ 2) * ((∑ φ : Fin t ↪ Fin n, ((GoodG φ).card : Int) ^ 2) - ∑ φ : Fin t ↪ Fin n, ((DisjPairs φ).card : Int)) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = -((M : Int) ^ 2) * ((n.descFactorial t : Int) * ((n - t).descFactorial s : Int) ^ 2 - (n.descFactorial 7 : Int)) := by
          congr 1; congr 1
          · simp only [hcard_GoodG, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul]
          · exact_mod_cast hsum_card_disj

/-- Overlap upper bound for all three block shapes `(t, s) ∈ {(1,3), (3,2), (5,1)}`. -/
lemma descFact_overlap_le (n t s : ℕ) (hn : 7 ≤ n)
    (hts : (t = 1 ∧ s = 3) ∨ (t = 3 ∧ s = 2) ∨ (t = 5 ∧ s = 1)) :
    ((n.descFactorial t : Int) * ((n - t).descFactorial s : Int) ^ 2 - (n.descFactorial 7 : Int)) ≤
      9 * (n : Int) ^ 6 := by
  have hsub : ∀ k : ℕ, k ≤ n → ((n - k : ℕ) : Int) = (n : Int) - (k : Int) := fun k hk => by omega
  have h7 : (n.descFactorial 7 : Int) =
      (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) *
      ((n : Int) - 4) * ((n : Int) - 5) * ((n : Int) - 6) := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, Nat.descFactorial_succ,
        show (6 : ℕ) = 5 + 1 from rfl, Nat.descFactorial_succ,
        show (5 : ℕ) = 4 + 1 from rfl, Nat.descFactorial_succ,
        show (4 : ℕ) = 3 + 1 from rfl, Nat.descFactorial_succ,
        show (3 : ℕ) = 2 + 1 from rfl, Nat.descFactorial_succ,
        show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ,
        show (1 : ℕ) = 0 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_zero]
    push_cast
    rw [hsub 0 (by omega), hsub 1 (by omega), hsub 2 (by omega), hsub 3 (by omega),
        hsub 4 (by omega), hsub 5 (by omega), hsub 6 (by omega)]; ring
  rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : (n.descFactorial 1 : Int) = (n : Int) := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_zero]
      simp
    have h2 : ((n - 1).descFactorial 3 : Int) = ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.descFactorial_succ,
          show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ,
          show (1 : ℕ) = 0 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_zero]
      push_cast
      rw [show ((n - 1 - 2 : ℕ) : Int) = (n : Int) - 3 by omega,
          show ((n - 1 - 1 : ℕ) : Int) = (n : Int) - 2 by omega,
          show ((n - 1 - 0 : ℕ) : Int) = (n : Int) - 1 by omega]; ring
    rw [h1, h2, h7]
    have hn' : (7 : Int) ≤ (n : Int) := by exact_mod_cast hn
    have hfactor : (n : Int) * (((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3)) ^ 2 -
        (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) *
        ((n : Int) - 4) * ((n : Int) - 5) * ((n : Int) - 6) =
        ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3)) *
        (9 * (n : Int) ^ 2 - 63 * (n : Int) + 114) := by ring
    have ha : (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) ≤ (n : Int) ^ 4 := by
      calc (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3)
          ≤ (n : Int) * (n : Int) * (n : Int) * (n : Int) := by
              gcongr <;> omega
        _ = (n : Int) ^ 4 := by ring
    have hnn : 0 ≤ (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) := by
      have : (0 : Int) ≤ (n : Int) - 3 := by omega
      have : (0 : Int) ≤ (n : Int) - 2 := by omega
      have : (0 : Int) ≤ (n : Int) - 1 := by omega
      positivity
    have hb1 : 0 ≤ 9 * (n : Int) ^ 2 - 63 * (n : Int) + 114 := by nlinarith
    have hb2 : 9 * (n : Int) ^ 2 - 63 * (n : Int) + 114 ≤ 9 * (n : Int) ^ 2 := by nlinarith
    rw [hfactor]
    calc _ ≤ (n : Int) ^ 4 * (9 * (n : Int) ^ 2) := mul_le_mul ha hb2 hb1 (by positivity)
      _ = 9 * (n : Int) ^ 6 := by ring
  · have h3 : (n.descFactorial 3 : Int) = (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.descFactorial_succ,
          show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ,
          show (1 : ℕ) = 0 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_zero]
      push_cast
      rw [hsub 0 (by omega), hsub 1 (by omega), hsub 2 (by omega)]; ring
    have h2 : ((n - 3).descFactorial 2 : Int) = ((n : Int) - 3) * ((n : Int) - 4) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ,
          show (1 : ℕ) = 0 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_zero]
      push_cast
      rw [show ((n - 3 - 1 : ℕ) : Int) = (n : Int) - 4 by omega,
          show ((n - 3 - 0 : ℕ) : Int) = (n : Int) - 3 by omega]; ring
    rw [h3, h2, h7]
    have hn' : (7 : Int) ≤ (n : Int) := by exact_mod_cast hn
    have hfactor : (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * (((n : Int) - 3) * ((n : Int) - 4)) ^ 2 -
        (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) *
        ((n : Int) - 4) * ((n : Int) - 5) * ((n : Int) - 6) =
        ((n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * ((n : Int) - 4)) *
        (4 * (n : Int) - 18) := by ring
    have ha : (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * ((n : Int) - 4) ≤ (n : Int) ^ 5 := by
      calc _ ≤ (n : Int) * (n : Int) * (n : Int) * (n : Int) * (n : Int) := by gcongr <;> omega
        _ = (n : Int) ^ 5 := by ring
    rw [hfactor]
    calc _ ≤ (n : Int) ^ 5 * (9 * (n : Int)) := mul_le_mul ha (by omega) (by omega) (by positivity)
      _ = 9 * (n : Int) ^ 6 := by ring
  · have h5 : (n.descFactorial 5 : Int) =
        (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * ((n : Int) - 4) := by
      rw [show (5 : ℕ) = 4 + 1 from rfl, Nat.descFactorial_succ,
          show (4 : ℕ) = 3 + 1 from rfl, Nat.descFactorial_succ,
          show (3 : ℕ) = 2 + 1 from rfl, Nat.descFactorial_succ,
          show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ,
          show (1 : ℕ) = 0 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_zero]
      push_cast
      rw [hsub 0 (by omega), hsub 1 (by omega), hsub 2 (by omega), hsub 3 (by omega), hsub 4 (by omega)]; ring
    have h1 : ((n - 5).descFactorial 1 : Int) = (n : Int) - 5 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_zero]
      push_cast; rw [show ((n - 5 - 0 : ℕ) : Int) = (n : Int) - 5 by omega]; ring
    rw [h5, h1, h7]
    have hn' : (7 : Int) ≤ (n : Int) := by exact_mod_cast hn
    have hfactor : (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * ((n : Int) - 4) * ((n : Int) - 5) ^ 2 -
        (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) *
        ((n : Int) - 4) * ((n : Int) - 5) * ((n : Int) - 6) =
        (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * ((n : Int) - 4) * ((n : Int) - 5) := by ring
    have ha : (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) * ((n : Int) - 4) * ((n : Int) - 5) ≤ (n : Int) ^ 6 := by
      calc _ ≤ (n : Int) * (n : Int) * (n : Int) * (n : Int) * (n : Int) * (n : Int) := by gcongr <;> omega
        _ = (n : Int) ^ 6 := by ring
    rw [hfactor]; nlinarith [show (0 : Int) ≤ (n : Int) ^ 6 by positivity]

/-- Extracting entry magnitude bound `|v.getD idx 0| ≤ 10^8` from `allVecsBounded_ok`. -/
lemma array_getD_bound (v : Array Int)
    (hv : v.all (fun x => decide (-100000000 ≤ x ∧ x ≤ 100000000)) = true) (idx : Nat) :
    -(100000000 : Int) ≤ v.getD idx 0 ∧ v.getD idx 0 ≤ 100000000 := by
  by_cases hlt : idx < v.size
  · have hget : v.getD idx 0 = v[idx] := by simp [Array.getD, hlt]
    rw [hget]
    rw [Array.all_eq_true] at hv
    have := hv idx hlt
    simpa only [decide_eq_true_eq] using this
  · have hget : v.getD idx 0 = 0 := by simp [Array.getD, hlt]
    rw [hget]; omega

/-- Global finite SOS lower bound over all `f : Fin 7 ↪ Fin n`:
every one of the 24 SOS vectors contributes `≥ -9 * 10^14 * n^6`. -/
lemma sum_emb7_allSOS_ge {n : ℕ} (hn : 7 ≤ n) (T : Tournament n) :
    (∑ f : Fin 7 ↪ Fin n, canonAllSOS (T.induced f f.injective)) ≥
      -(24 : Int) * 9 * (10000000 : Int) ^ 2 * (n : Int) ^ 6 := by
  have hall := allVecsBounded_ok
  unfold allVecsBounded at hall
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨hb0, hb1⟩, hb2⟩
  have hbound_vec : ∀ (b : Array (Array Int)),
      b.all (fun v => v.all (fun x => decide (-10000000 ≤ x ∧ x ≤ 10000000))) = true →
      ∀ (r : Fin b.size) (idx : Nat),
        -(10000000 : Int) ≤ (b[r]).getD idx 0 ∧ (b[r]).getD idx 0 ≤ 10000000 := by
    intro b hb r idx
    rw [Array.all_eq_true] at hb
    exact array_getD_bound (b[r]) (hb r.val r.isLt) idx
  have hblk0 : (∑ f : Fin 7 ↪ Fin n, canonBlk0 (T.induced f f.injective)) ≥
      -(blkVecs0.size : Int) * 9 * (10000000 : Int) ^ 2 * (n : Int) ^ 6 := by
    unfold canonBlk0
    rw [Finset.sum_comm]
    have hterm : ∀ r : Fin blkVecs0.size,
        (∑ f : Fin 7 ↪ Fin n, canonBlk0Val (T.induced f f.injective) (blkVecs0[r])) ≥
        -(9 : Int) * (10000000 : Int) ^ 2 * (n : Int) ^ 6 := by
      intro r
      let val : (Fin 1 ↪ Fin n) → (Fin 3 ↪ Fin n) → Int := fun φ g =>
        let m := bbit (T.adj (φ 0) (g 0)) + (bbit (T.adj (φ 0) (g 1)) <<< 1) +
                 (bbit (T.adj (φ 0) (g 2)) <<< 2) + (bbit (T.adj (g 0) (g 1)) <<< 3) +
                 (bbit (T.adj (g 0) (g 2)) <<< 4) + (bbit (T.adj (g 1) (g 2)) <<< 5)
        (blkVecs0[r]).getD (blk0Cls.getD m 0) 0
      have h1 := sum_emb7_sos_ge (n := n) (t := 1) (s := 3) (by omega) 10000000 (fun _ => true) val
        (fun φ g => hbound_vec blkVecs0 hb0 r _)
      have h2 := descFact_overlap_le n 1 3 hn (Or.inl ⟨rfl, rfl⟩)
      have heq : (∑ f : Fin 7 ↪ Fin n, canonBlk0Val (T.induced f f.injective) (blkVecs0[r])) =
          (∑ f : Fin 7 ↪ Fin n,
            let φ : Fin 1 ↪ Fin n := ⟨fun i => f ⟨i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega)⟩
            let g₁ : Fin 3 ↪ Fin n := ⟨fun i => f ⟨1 + i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega)⟩
            let g₂ : Fin 3 ↪ Fin n := ⟨fun i => f ⟨1 + 3 + i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega)⟩
            if true then val φ g₁ * val φ g₂ else 0) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [↓reduceIte, canonBlk0Val, val, Tournament.induced]
        rfl
      rw [heq]; have hc : ((10000000 : ℕ) : Int) = 10000000 := rfl; rw [hc] at h1; nlinarith [sq_nonneg (10000000 : Int)]
    calc (∑ r : Fin blkVecs0.size, ∑ f : Fin 7 ↪ Fin n, canonBlk0Val (T.induced f f.injective) (blkVecs0[r]))
        ≥ ∑ _r : Fin blkVecs0.size, (-(9 : Int) * (10000000 : Int) ^ 2 * (n : Int) ^ 6) :=
            Finset.sum_le_sum fun r _ => hterm r
      _ = -(blkVecs0.size : Int) * 9 * (10000000 : Int) ^ 2 * (n : Int) ^ 6 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hblk35 : ∀ (sigmaMask : Nat) (cls : Array Nat) (vecs : Array (Array Int)),
      vecs.all (fun v => v.all (fun x => decide (-10000000 ≤ x ∧ x ≤ 10000000))) = true →
      (∑ f : Fin 7 ↪ Fin n, canonBlk35 (T.induced f f.injective) sigmaMask cls vecs) ≥
        -(vecs.size : Int) * 9 * (10000000 : Int) ^ 2 * (n : Int) ^ 6 := by
    intro sigmaMask cls vecs hvecs
    have hsplit : (∑ f : Fin 7 ↪ Fin n, canonBlk35 (T.induced f f.injective) sigmaMask cls vecs) =
        ∑ r : Fin vecs.size, ∑ f : Fin 7 ↪ Fin n,
          if isSigma3 (T.induced f f.injective) sigmaMask then
            canonBlk35Val (T.induced f f.injective) cls (vecs[r])
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      unfold canonBlk35; split_ifs <;> simp
    rw [hsplit]
    have hterm : ∀ r : Fin vecs.size,
        (∑ f : Fin 7 ↪ Fin n,
          if isSigma3 (T.induced f f.injective) sigmaMask then
            canonBlk35Val (T.induced f f.injective) cls (vecs[r])
          else 0) ≥
        -(9 : Int) * (10000000 : Int) ^ 2 * (n : Int) ^ 6 := by
      intro r
      let P : (Fin 3 ↪ Fin n) → Bool := fun φ =>
        let sa := Tournament.ofBitmask 3 sigmaMask
        (T.adj (φ 0) (φ 1) == sa.adj 0 1) && (T.adj (φ 0) (φ 2) == sa.adj 0 2) &&
        (T.adj (φ 1) (φ 2) == sa.adj 1 2)
      let val : (Fin 3 ↪ Fin n) → (Fin 2 ↪ Fin n) → Int := fun φ g =>
        let e := bbit (T.adj (φ 0) (g 0)) + (bbit (T.adj (φ 1) (g 0)) <<< 1) +
                 (bbit (T.adj (φ 2) (g 0)) <<< 2) + (bbit (T.adj (φ 0) (g 1)) <<< 3) +
                 (bbit (T.adj (φ 1) (g 1)) <<< 4) + (bbit (T.adj (φ 2) (g 1)) <<< 5) +
                 (bbit (T.adj (g 0) (g 1)) <<< 6)
        (vecs[r]).getD (cls.getD e 0) 0
      have h1 := sum_emb7_sos_ge (n := n) (t := 3) (s := 2) (by omega) 10000000 P val
        (fun φ g => hbound_vec vecs hvecs r _)
      have h2 := descFact_overlap_le n 3 2 hn (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have heq : (∑ f : Fin 7 ↪ Fin n,
            if isSigma3 (T.induced f f.injective) sigmaMask then
              canonBlk35Val (T.induced f f.injective) cls (vecs[r])
            else 0) =
          (∑ f : Fin 7 ↪ Fin n,
            let φ : Fin 3 ↪ Fin n := ⟨fun i => f ⟨i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega)⟩
            let g₁ : Fin 2 ↪ Fin n := ⟨fun i => f ⟨3 + i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega)⟩
            let g₂ : Fin 2 ↪ Fin n := ⟨fun i => f ⟨3 + 2 + i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega)⟩
            if P φ then val φ g₁ * val φ g₂ else 0) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [isSigma3, canonBlk35Val, P, val, Tournament.induced]
        rfl
      rw [heq]; have hc : ((10000000 : ℕ) : Int) = 10000000 := rfl; rw [hc] at h1; nlinarith [sq_nonneg (10000000 : Int)]
    calc (∑ r : Fin vecs.size, ∑ f : Fin 7 ↪ Fin n,
            if isSigma3 (T.induced f f.injective) sigmaMask then
              canonBlk35Val (T.induced f f.injective) cls (vecs[r])
            else 0)
        ≥ ∑ _r : Fin vecs.size, (-(9 : Int) * (10000000 : Int) ^ 2 * (n : Int) ^ 6) :=
            Finset.sum_le_sum fun r _ => hterm r
      _ = -(vecs.size : Int) * 9 * (10000000 : Int) ^ 2 * (n : Int) ^ 6 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have h1 := hblk35 blk1SigmaMask blk1Cls blkVecs1 hb1
  have h2 := hblk35 blk2SigmaMask blk2Cls blkVecs2 hb2
  have hrank : (blkVecs0.size : Int) + (blkVecs1.size : Int) + (blkVecs2.size : Int) = 24 := by
    exact_mod_cast total_rank_eq
  unfold canonAllSOS
  simp only [Finset.sum_add_distrib]
  linarith [show -(blkVecs0.size : Int) * 9 * (10000000 : Int) ^ 2 * (n : Int) ^ 6 +
      -(blkVecs1.size : Int) * 9 * (10000000 : Int) ^ 2 * (n : Int) ^ 6 +
      -(blkVecs2.size : Int) * 9 * (10000000 : Int) ^ 2 * (n : Int) ^ 6 =
      -(24 : Int) * 9 * (10000000 : Int) ^ 2 * (n : Int) ^ 6 by
        calc _ = -((blkVecs0.size : Int) + (blkVecs1.size : Int) + (blkVecs2.size : Int)) *
                    9 * (10000000 : Int) ^ 2 * (n : Int) ^ 6 := by ring
          _ = _ := by rw [hrank]]

/-- Bijection between `T₁₁`-embeddings `y : Fin 5 ↪ Fin n` and `T₁₁`-inducing 5-subsets of `Fin n`. -/
lemma card_t11_embs_eq_countT11 {n : ℕ} (T : Tournament n) :
    (Finset.univ.filter fun y : Fin 5 ↪ Fin n =>
      ∀ a b : Fin 5, T.adj (y a) (y b) = T11.adj a b).card = countT11 T := by
  unfold countT11 Tournament.countCopy
  refine Finset.card_bij (fun y _ => Finset.univ.image y) ?_ ?_ ?_
  · intro y hy
    have hadj := (Finset.mem_filter.mp hy).2
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ y.injective, Finset.card_fin]⟩,
      ⟨y, ⟨y.injective, fun a b => (hadj a b).symm⟩, rfl⟩⟩
  · intro y₁ hy₁ y₂ hy₂ himg
    have h1 := (Finset.mem_filter.mp hy₁).2
    have h2 := (Finset.mem_filter.mp hy₂).2
    have hfun := emb_T11_unique T ⟨y₁.injective, fun a b => (h1 a b).symm⟩
      ⟨y₂.injective, fun a b => (h2 a b).symm⟩ himg
    exact Function.Embedding.ext (congrFun hfun)
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨_, ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩⟩
    exact ⟨⟨f, hf_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b => (hf_adj a b).symm⟩, hf_img⟩

/-- Pair stability weight expressed directly in terms of a partition `P : PartitionStats T`. -/
def pairPhiOfPart {n : ℕ} (T : Tournament n) (P : PartitionStats T) (u v : Fin n) : Int :=
  let gu : Int := if P.part u |>.isSome then 1 else 0
  let gv : Int := if P.part v |>.isSome then 1 else 0
  let bv : Int := (1 - gu) + (1 - gv)
  let ba : Int :=
    match P.part u, P.part v with
    | some pu, some pv => if pu ≠ pv ∧ T.adj u v ≠ P7.adj pu pv then 1 else 0
    | _, _ => 0
  let same : Int :=
    match P.part u, P.part v with
    | some pu, some pv => if pu = pv then 1 else 0
    | _, _ => 0
  let bal : Int := 14 * same - 2 * (gu + gv) + 2
  140 * bv + 1680 * ba + 200 * bal

private lemma canonPairPhi_helper (pu pv : ℕ) (e56 : Bool) :
    (let gu : Int := if pu < 7 then 1 else 0
     let gv : Int := if pv < 7 then 1 else 0
     let bv : Int := (1 - gu) + (1 - gv)
     let ba : Int :=
       if hp : pu < 7 ∧ pv < 7 then
         if pu ≠ pv ∧ e56 ≠ P7.adj ⟨pu, hp.1⟩ ⟨pv, hp.2⟩ then 1 else 0
       else 0
     let same : Int := if pu < 7 ∧ pu = pv then 1 else 0
     let bal : Int := 14 * same - 2 * (gu + gv) + 2
     140 * bv + 1680 * ba + 200 * bal) =
    (let opu : Option (Fin 7) := if hp : pu < 7 then some ⟨pu, hp⟩ else none
     let opv : Option (Fin 7) := if hp : pv < 7 then some ⟨pv, hp⟩ else none
     let gu : Int := if opu.isSome then 1 else 0
     let gv : Int := if opv.isSome then 1 else 0
     let bv : Int := (1 - gu) + (1 - gv)
     let ba : Int :=
       match opu, opv with
       | some a, some b => if a ≠ b ∧ e56 ≠ P7.adj a b then 1 else 0
       | _, _ => 0
     let same : Int :=
       match opu, opv with
       | some a, some b => if a = b then 1 else 0
       | _, _ => 0
     let bal : Int := 14 * same - 2 * (gu + gv) + 2
     140 * bv + 1680 * ba + 200 * bal) := by
  by_cases hu : pu < 7 <;> by_cases hv : pv < 7
  · simp [hu, hv, Fin.ext_iff]
  · have hne : pu ≠ pv := by omega
    simp [hu, hv, hne]
  · simp [hu, hv]
  · simp [hu, hv]

/-- For any `f : Fin 7 ↪ Fin n`, `canonPairPhi (T.induced f)` coincides with `pairPhiOfPart`
applied to `seedPartition T (f|_5)` at `(f 5, f 6)`. -/
lemma canonPairPhi_eq_pairPhiOfPart {n : ℕ} (T : Tournament n) (f : Fin 7 ↪ Fin n) :
    let y : Fin 5 ↪ Fin n :=
      ⟨fun i => f ⟨i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega)⟩
    canonPairPhi (T.induced f f.injective) = pairPhiOfPart T (seedPartition T y) (f 5) (f 6) := by
  intro y
  have hne5 : ∀ k : Fin 5, f 5 ≠ y k := fun k hk => by
    have := congrArg Fin.val (f.injective hk); dsimp at this; omega
  have hne6 : ∀ k : Fin 5, f 6 ≠ y k := fun k hk => by
    have := congrArg Fin.val (f.injective hk); dsimp at this; omega
  have hpart5 : (seedPartition T y).part (f 5) =
      let su := bbit (T.adj (f 5) (f 0)) + (bbit (T.adj (f 5) (f 1)) <<< 1) +
                (bbit (T.adj (f 5) (f 2)) <<< 2) + (bbit (T.adj (f 5) (f 3)) <<< 3) +
                (bbit (T.adj (f 5) (f 4)) <<< 4)
      let p := sigToPart.getD su 7
      if hp : p < 7 then some ⟨p, hp⟩ else none := by
    simp only [seedPartition, hne5 0, hne5 1, hne5 2, hne5 3, hne5 4, ↓reduceIte]
    rfl
  have hpart6 : (seedPartition T y).part (f 6) =
      let sv := bbit (T.adj (f 6) (f 0)) + (bbit (T.adj (f 6) (f 1)) <<< 1) +
                (bbit (T.adj (f 6) (f 2)) <<< 2) + (bbit (T.adj (f 6) (f 3)) <<< 3) +
                (bbit (T.adj (f 6) (f 4)) <<< 4)
      let p := sigToPart.getD sv 7
      if hp : p < 7 then some ⟨p, hp⟩ else none := by
    simp only [seedPartition, hne6 0, hne6 1, hne6 2, hne6 3, hne6 4, ↓reduceIte]
    rfl
  unfold canonPairPhi pairPhiOfPart
  rw [hpart5, hpart6]
  exact canonPairPhi_helper _ _ _

set_option maxHeartbeats 1600000 in
/-- Exact lower bound relating the pair-sum of `pairPhiOfPart` over `u ≠ v ∉ im(y)` to
`14 * (n - 5) * (n - 6) * (20 * P.epsB + 120 * P.epsE + 200 * P.bal) - 30000 * n`. -/
lemma sum_pairPhiOfPart_ge {n : ℕ} (hn : 7 ≤ n) (T : Tournament n) (y : Fin 5 ↪ Fin n) :
    let P := seedPartition T y
    let Rem : Finset (Fin n) := Finset.univ.filter (fun v => v ∉ Finset.univ.image y)
    let DisjUV : Finset (Fin n × Fin n) := (Rem ×ˢ Rem).filter (fun p => p.1 ≠ p.2)
    (∑ p ∈ DisjUV, (pairPhiOfPart T P p.1 p.2 : ℚ)) ≥
      14 * ((n - 5 : ℕ) : ℚ) * ((n - 6 : ℕ) : ℚ) * (20 * P.epsB + 120 * P.epsE + 200 * P.bal) -
        30000 * (n : ℚ) := by
  intro P Rem DisjUV
  have hImCard : (Finset.univ.image y).card = 5 := by
    rw [Finset.card_image_of_injective _ y.injective, Finset.card_fin]
  have hRemCard : Rem.card = n - 5 := by
    have hdisj : Disjoint Rem (Finset.univ.image y) := by
      rw [Finset.disjoint_left]; intro v hv; exact (Finset.mem_filter.mp hv).2
    have hunion : Rem ∪ Finset.univ.image y = Finset.univ := by
      ext v; simp only [Rem, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _ |>.symm
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hImCard] at this
    omega
  have hDisjCard : DisjUV.card = (n - 5) * (n - 6) := by
    have hdiag : ((Rem ×ˢ Rem).filter (fun p => p.1 = p.2)).card = Rem.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p₁ hp₁ p₂ hp₂ h1
        have he1 := (Finset.mem_filter.mp hp₁).2; have he2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h1 (he1.symm.trans (h1.trans he2))
      · intro u hu; exact ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩
    have hsum := card_filter_add_not (Rem ×ˢ Rem) (fun p : Fin n × Fin n => p.1 = p.2)
    rw [Finset.card_product, hdiag, hRemCard] at hsum
    have hDisjEq : DisjUV = (Rem ×ˢ Rem).filter (fun p : Fin n × Fin n => ¬ p.1 = p.2) := rfl
    rw [hDisjEq]
    have h1 : (n - 5) * (n - 5) = (n - 5) + (n - 5) * (n - 6) := by
      have : n - 5 = (n - 6) + 1 := by omega
      rw [this]; ring
    omega
  -- `P.badSet ⊆ Rem` since every `y k` is mapped to `some k`
  have hBadSubRem : P.badSet ⊆ Rem := by
    intro v hv
    have hvnone : P.part v = none := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
    have hsome : (P.part (y k)).isSome = true := by
      fin_cases k <;> simp [P, seedPartition] <;> split_ifs <;> simp
    rw [hvnone] at hsome; simp at hsome
  -- Helper: sum of `f u` over `(u, v) ∈ DisjUV` equals `(n - 6) * ∑ u ∈ Rem, f u`
  have hsum_fst : ∀ (f : Fin n → Int),
      (∑ p ∈ DisjUV, f p.1) = ((n - 6 : ℕ) : Int) * ∑ u ∈ Rem, f u := by
    intro f
    have hfib : (∑ p ∈ DisjUV, f p.1) = ∑ u ∈ Rem, ∑ p ∈ DisjUV.filter (fun p => p.1 = u), f p.1 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
            (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hconst : (∑ p ∈ DisjUV.filter (fun p => p.1 = u), f p.1) =
        ((DisjUV.filter (fun p => p.1 = u)).card : Int) * f u := by
      calc _ = ∑ _p ∈ DisjUV.filter (fun p => p.1 = u), f u :=
              Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
        _ = _ := by simp [Finset.sum_const]
    have hcard_u : (DisjUV.filter (fun p => p.1 = u)).card = n - 6 := by
      have hbij : (DisjUV.filter (fun p => p.1 = u)).card = (Rem.erase u).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpD, rfl⟩
          rcases Finset.mem_filter.mp hpD with ⟨hpR, hne⟩
          exact Finset.mem_erase.mpr ⟨Ne.symm hne, (Finset.mem_product.mp hpR).2⟩
        · intro p₁ hp₁ p₂ hp₂ h2
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
        · intro v hv
          rcases Finset.mem_erase.mp hv with ⟨hvu, hvR⟩
          exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hvR⟩, Ne.symm hvu⟩, rfl⟩, rfl⟩
      rw [hbij, Finset.card_erase_of_mem hu, hRemCard]; omega
    rw [hconst, hcard_u]
  have hsum_snd : ∀ (f : Fin n → Int),
      (∑ p ∈ DisjUV, f p.2) = ((n - 6 : ℕ) : Int) * ∑ v ∈ Rem, f v := by
    intro f
    have hswap : (∑ p ∈ DisjUV, f p.2) = ∑ p ∈ DisjUV, f p.1 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpR, hne⟩
        rcases Finset.mem_product.mp hpR with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, Ne.symm hne⟩
      · intro p₁ _ p₂ _ h; rcases Prod.mk.inj h with ⟨h2, h1⟩; exact Prod.ext h1 h2
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpR, hne⟩
        rcases Finset.mem_product.mp hpR with ⟨h1, h2⟩
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, Ne.symm hne⟩, rfl⟩
      · intro _ _; rfl
    rw [hswap, hsum_fst]
  -- Split `pairPhiOfPart` into its 3 integer sums: bv, ba, bal
  let gInd (v : Fin n) : Int := if (P.part v).isSome then 1 else 0
  let baInd (p : Fin n × Fin n) : Int :=
    match P.part p.1, P.part p.2 with
    | some pu, some pv => if pu ≠ pv ∧ T.adj p.1 p.2 ≠ P7.adj pu pv then 1 else 0
    | _, _ => 0
  let sameInd (p : Fin n × Fin n) : Int :=
    match P.part p.1, P.part p.2 with
    | some pu, some pv => if pu = pv then 1 else 0
    | _, _ => 0
  have hsplit : (∑ p ∈ DisjUV, pairPhiOfPart T P p.1 p.2) =
      140 * (∑ p ∈ DisjUV, ((1 - gInd p.1) + (1 - gInd p.2))) +
      1680 * (∑ p ∈ DisjUV, baInd p) +
      200 * (14 * (∑ p ∈ DisjUV, sameInd p) - 2 * (∑ p ∈ DisjUV, (gInd p.1 + gInd p.2)) + 2 * (DisjUV.card : Int)) := by
    unfold pairPhiOfPart
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  -- 1. Evaluate `bv` sum: `∑ (1 - gInd p.1) + (1 - gInd p.2) = 2 * (n - 6) * |P.badSet|`
  have hsum_bad_rem : (∑ u ∈ Rem, (1 - gInd u)) = (P.badSet.card : Int) := by
    have h1 : ∀ u : Fin n, 1 - gInd u = if P.part u = none then 1 else 0 := by
      intro u; cases h : P.part u <;> simp [gInd, h]
    simp_rw [h1]
    rw [Finset.sum_boole]
    congr 2
    ext u; simp only [PartitionStats.badSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hBadSubRem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), h⟩⟩
  have hbv_eq : (∑ p ∈ DisjUV, ((1 - gInd p.1) + (1 - gInd p.2))) =
      2 * ((n - 6 : ℕ) : Int) * (P.badSet.card : Int) := by
    rw [Finset.sum_add_distrib, hsum_fst (fun u => 1 - gInd u), hsum_snd (fun u => 1 - gInd u), hsum_bad_rem]; ring
  -- 2. Bound `ba` sum: `∑ baInd p ≥ P.badCrossOrdered - 10 * n`
  have hba_ge : (∑ p ∈ DisjUV, baInd p) ≥ (P.badCrossOrdered : Int) - 10 * (n : Int) := by
    let BadAll : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
      match P.part uv.1, P.part uv.2 with
      | some i, some j => i ≠ j ∧ T.adj uv.1 uv.2 ≠ P7.adj i j
      | _, _ => false
    have hba_card : (∑ p ∈ DisjUV, baInd p) = ((DisjUV.filter fun p => p ∈ BadAll).card : Int) := by
      have h1 : ∀ p, baInd p = if p ∈ BadAll then 1 else 0 := by
        intro p; simp only [baInd, BadAll, Finset.mem_filter, Finset.mem_univ, true_and]
        cases P.part p.1 <;> cases P.part p.2 <;> simp
      simp_rw [h1]; rw [Finset.sum_boole]
    rw [hba_card]
    -- Every `p ∈ BadAll` has `p.1 ≠ p.2`, so `BadAll \ DisjUV ⊆ (im y × univ) ∪ (univ × im y)`
    have hsub : BadAll \ (DisjUV.filter fun p => p ∈ BadAll) ⊆
        ((Finset.univ.image y) ×ˢ (Finset.univ : Finset (Fin n))) ∪
        ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ.image y)) := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpB, hpNot⟩
      have hpNotD : p ∉ DisjUV := fun hD => hpNot (Finset.mem_filter.mpr ⟨hD, hpB⟩)
      have hne : p.1 ≠ p.2 := by
        have hb := (Finset.mem_filter.mp hpB).2
        cases h1 : P.part p.1 <;> cases h2 : P.part p.2 <;> simp [h1, h2] at hb
        intro heq; rw [heq, h2] at h1; exact hb.1 (Option.some.inj h1.symm)
      by_contra hnot
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, true_and, not_or] at hnot
      exact hpNotD (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot.2⟩⟩, hne⟩)
    have hcard_diff : (BadAll \ (DisjUV.filter fun p => p ∈ BadAll)).card ≤ 10 * n := by
      calc _ ≤ (((Finset.univ.image y) ×ˢ (Finset.univ : Finset (Fin n))) ∪
                ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ.image y))).card := Finset.card_le_card hsub
        _ ≤ ((Finset.univ.image y) ×ˢ (Finset.univ : Finset (Fin n))).card +
            ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ.image y)).card := Finset.card_union_le _ _
        _ = 5 * n + n * 5 := by simp [Finset.card_product, hImCard]
        _ = 10 * n := by ring
    have hsub2 : DisjUV.filter (fun p => p ∈ BadAll) ⊆ BadAll := fun p hp => (Finset.mem_filter.mp hp).2
    have hsplitB := Finset.card_sdiff_add_card_eq_card hsub2
    show ((DisjUV.filter fun p => p ∈ BadAll).card : Int) ≥ (BadAll.card : Int) - 10 * (n : Int)
    omega
  -- 3. Bound `bal` sum: `14 * ∑ sameInd - 2 * ∑ (gInd p.1 + gInd p.2) + 2 * |DisjUV| ≥ 14 * ∑_i |V_i|^2 - 2*n^2 + 4*n*|B| - 66*n`
  let gi (i : Fin 7) : ℕ := (P.goodFiber i).card
  let gi' (i : Fin 7) : ℕ := ((P.goodFiber i) ∩ Rem).card
  have hgi'_ge : ∀ i : Fin 7, gi i ≤ gi' i + 1 := by
    intro i
    have hsub : P.goodFiber i \ (P.goodFiber i ∩ Rem) ⊆
        (Finset.univ.image y).filter (fun v => P.part v = some i) := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvg, hvn⟩
      have hvi : P.part v = some i := (Finset.mem_filter.mp hvg).2
      have hvy : v ∈ Finset.univ.image y := by
        by_contra hny
        exact hvn (Finset.mem_inter.mpr ⟨hvg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hny⟩⟩)
      exact Finset.mem_filter.mpr ⟨hvy, hvi⟩
    have hcard_le1 : ((Finset.univ.image y).filter (fun v => P.part v = some i)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      rcases Finset.mem_image.mp (Finset.mem_filter.mp ha).1 with ⟨ka, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hb).1 with ⟨kb, _, rfl⟩
      have hpa := (Finset.mem_filter.mp ha).2
      have hpb := (Finset.mem_filter.mp hb).2
      have hpart_y : ∀ k : Fin 5, P.part (y k) = some ⟨k.val, by omega⟩ := by
        intro k
        fin_cases k <;> simp [P, seedPartition, y.injective.ne]
      rw [hpart_y ka] at hpa; rw [hpart_y kb] at hpb
      have hval : ka.val = kb.val := by
        have h1 := congrArg Fin.val (Option.some.inj hpa)
        have h2 := congrArg Fin.val (Option.some.inj hpb)
        dsimp at h1 h2; omega
      rw [Fin.ext hval]
    have hle : (P.goodFiber i \ (P.goodFiber i ∩ Rem)).card ≤ 1 :=
      le_trans (Finset.card_le_card hsub) hcard_le1
    have hsp := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := P.goodFiber i) (s₂ := Rem))
    show (P.goodFiber i).card ≤ (P.goodFiber i ∩ Rem).card + 1
    omega
  have hgi'_le : ∀ i : Fin 7, gi' i ≤ gi i := fun i => Finset.card_le_card Finset.inter_subset_left
  have hsum_gi : (∑ i : Fin 7, gi i) + P.badSet.card = n := by
    have h := P.sum_w_add_epsB (by omega)
    unfold PartitionStats.w PartitionStats.epsB at h
    rw [← Finset.sum_div, ← add_div] at h
    have hn0 : (n : ℚ) ≠ 0 := by positivity
    rw [div_eq_one_iff_eq hn0] at h
    exact_mod_cast h
  have hsum_gi' : (∑ i : Fin 7, gi' i) + P.badSet.card = n - 5 := by
    have hdisj : ∀ i j : Fin 7, i ≠ j → Disjoint (P.goodFiber i ∩ Rem) (P.goodFiber j ∩ Rem) := by
      intro i j hij; rw [Finset.disjoint_left]; intro v h1 h2
      have hv1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
      have hv2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
      exact hij (Option.some.inj (hv1.symm.trans hv2))
    have hdisjB : Disjoint (Finset.univ.biUnion fun i : Fin 7 => P.goodFiber i ∩ Rem) P.badSet := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hi⟩
      have hv1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
      have hv2 := (Finset.mem_filter.mp h2).2
      rw [hv1] at hv2; cases hv2
    have hunion : (Finset.univ.biUnion fun i : Fin 7 => P.goodFiber i ∩ Rem) ∪ P.badSet = Rem := by
      ext v; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
        PartitionStats.goodFiber, PartitionStats.badSet, Finset.mem_filter]
      constructor
      · rintro (⟨_, _, hvR⟩ | hnone); exact hvR; exact hBadSubRem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩)
      · intro hvR
        cases h : P.part v with
        | none => exact Or.inr rfl
        | some i => exact Or.inl ⟨i, rfl, hvR⟩
    have hc := Finset.card_union_of_disjoint hdisjB
    rw [hunion, hRemCard, Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij)] at hc
    exact hc.symm
  have hsum_same : (∑ p ∈ DisjUV, sameInd p) = ∑ i : Fin 7, ((gi' i : Int) ^ 2 - (gi' i : Int)) := by
    have h1 : ∀ p ∈ DisjUV, sameInd p = ∑ i : Fin 7, if p.1 ∈ P.goodFiber i ∩ Rem ∧ p.2 ∈ P.goodFiber i ∩ Rem then 1 else 0 := by
      intro p hp
      have hpR := (Finset.mem_filter.mp hp).1
      rcases Finset.mem_product.mp hpR with ⟨h1R, h2R⟩
      simp only [sameInd, PartitionStats.goodFiber, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, h1R, h2R, and_true]
      cases h1 : P.part p.1 with
      | none => simp
      | some pu =>
        cases h2 : P.part p.2 with
        | none => simp
        | some pv =>
          by_cases heq : pu = pv
          · subst heq; simp [Finset.sum_ite_eq']
          · simp only [heq, ↓reduceIte]
            symm; apply Finset.sum_eq_zero; intro i _
            split_ifs with hi
            · exact absurd (Option.some.inj (hi.1.trans hi.2.symm)) heq
            · rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_boole]
    let Ai := P.goodFiber i ∩ Rem
    have hcard_i : (DisjUV.filter fun p => p.1 ∈ Ai ∧ p.2 ∈ Ai).card = Ai.card * Ai.card - Ai.card := by
      have heq : DisjUV.filter (fun p => p.1 ∈ Ai ∧ p.2 ∈ Ai) =
          (Ai ×ˢ Ai).filter (fun p => p.1 ≠ p.2) := by
        ext p; simp only [DisjUV, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨_, _⟩, hne⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, hne⟩
        · rintro ⟨⟨h1, h2⟩, hne⟩
          exact ⟨⟨⟨(Finset.mem_inter.mp h1).2, (Finset.mem_inter.mp h2).2⟩, hne⟩, h1, h2⟩
      rw [heq]
      have hdiag : ((Ai ×ˢ Ai).filter (fun p => p.1 = p.2)).card = Ai.card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro p₁ hp₁ p₂ hp₂ h1
          exact Prod.ext h1 ((Finset.mem_filter.mp hp₁).2.symm.trans (h1.trans (Finset.mem_filter.mp hp₂).2))
        · intro u hu; exact ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩
      have hsp := card_filter_add_not (Ai ×ˢ Ai) (fun p : Fin n × Fin n => p.1 = p.2)
      rw [Finset.card_product, hdiag] at hsp
      have : (Ai ×ˢ Ai).filter (fun p => p.1 ≠ p.2) = (Ai ×ˢ Ai).filter (fun p => ¬ p.1 = p.2) := rfl
      rw [this]; omega
    rw [hcard_i]
    have hle : Ai.card ≤ Ai.card * Ai.card := Nat.le_mul_self _
    have hcast : ((Ai.card * Ai.card - Ai.card : ℕ) : Int) = (Ai.card : Int) ^ 2 - (Ai.card : Int) := by
      rw [Nat.cast_sub hle, Nat.cast_mul, sq]
    exact hcast
  have hsum_g_rem : (∑ u ∈ Rem, gInd u) = ((n - 5 - P.badSet.card : ℕ) : Int) := by
    have hadd : (∑ u ∈ Rem, gInd u) + (∑ u ∈ Rem, (1 - gInd u)) = (Rem.card : Int) := by
      rw [← Finset.sum_add_distrib]; simp
    rw [hsum_bad_rem, hRemCard] at hadd
    have hble : P.badSet.card ≤ n - 5 := by omega
    omega
  have hsum_g_disj : (∑ p ∈ DisjUV, (gInd p.1 + gInd p.2)) =
      2 * ((n - 6 : ℕ) : Int) * ((n - 5 - P.badSet.card : ℕ) : Int) := by
    rw [Finset.sum_add_distrib, hsum_fst, hsum_snd, hsum_g_rem]; ring
  have hbal_ge :
      14 * (∑ p ∈ DisjUV, sameInd p) - 2 * (∑ p ∈ DisjUV, (gInd p.1 + gInd p.2)) + 2 * (DisjUV.card : Int) ≥
        14 * (∑ i : Fin 7, (gi i : Int) ^ 2) - 2 * (n : Int) ^ 2 + 4 * (n : Int) * (P.badSet.card : Int) - 66 * (n : Int) := by
    rw [hsum_same, hsum_g_disj, hDisjCard]
    have hsq_diff : ∑ i : Fin 7, (gi' i : Int) ^ 2 ≥ (∑ i : Fin 7, (gi i : Int) ^ 2) - 2 * (n : Int) := by
      have hpt : ∀ i : Fin 7, (gi' i : Int) ^ 2 ≥ (gi i : Int) ^ 2 - 2 * (gi i : Int) := by
        intro i
        have h1 : (gi i : Int) ≤ (gi' i : Int) + 1 := by exact_mod_cast hgi'_ge i
        nlinarith [sq_nonneg ((gi i : Int) - (gi' i : Int) - 1)]
      calc ∑ i : Fin 7, (gi' i : Int) ^ 2
          ≥ ∑ i : Fin 7, ((gi i : Int) ^ 2 - 2 * (gi i : Int)) := Finset.sum_le_sum fun i _ => hpt i
        _ = (∑ i : Fin 7, (gi i : Int) ^ 2) - 2 * ∑ i : Fin 7, (gi i : Int) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ ≥ (∑ i : Fin 7, (gi i : Int) ^ 2) - 2 * (n : Int) := by
              have hle : (∑ i : Fin 7, (gi i : Int)) ≤ (n : Int) := by exact_mod_cast (show ∑ i : Fin 7, gi i ≤ n by omega)
              linarith
    have hgi'_sum_le : (∑ i : Fin 7, (gi' i : Int)) ≤ (n : Int) := by
      exact_mod_cast (show ∑ i : Fin 7, gi' i ≤ n by omega)
    have hB_le : (P.badSet.card : Int) ≤ (n : Int) := by
      exact_mod_cast (show P.badSet.card ≤ n by omega)
    have hsub5 : ((n - 5 : ℕ) : Int) = (n : Int) - 5 := by omega
    have hsub6 : ((n - 6 : ℕ) : Int) = (n : Int) - 6 := by omega
    have hsub5B : ((n - 5 - P.badSet.card : ℕ) : Int) = (n : Int) - 5 - (P.badSet.card : Int) := by omega
    rw [Finset.sum_sub_distrib, hsub5B]
    have hcastD : (((n - 5) * (n - 6) : ℕ) : Int) = ((n : Int) - 5) * ((n : Int) - 6) := by
      rw [Nat.cast_mul, hsub5, hsub6]
    rw [hcastD, hsub6]
    have hn' : (7 : Int) ≤ (n : Int) := by exact_mod_cast hn
    nlinarith
  -- Relate `14 * ∑_i |V_i|^2 - 2*n^2 + 4*n*|B|` to `14 * n^2 * P.bal` in `ℚ`!
  have hbal_id : (14 * (∑ i : Fin 7, (gi i : ℚ) ^ 2) - 2 * (n : ℚ) ^ 2 + 4 * (n : ℚ) * (P.badSet.card : ℚ)) =
      14 * (n : ℚ) ^ 2 * P.bal := by
    have hn0 : (n : ℚ) ≠ 0 := by positivity
    have hsum_w := P.sum_w_add_epsB (by omega)
    unfold PartitionStats.epsB PartitionStats.w at hsum_w
    unfold PartitionStats.bal PartitionStats.w
    have hexp : ∑ i : Fin 7, (((gi i : ℚ) / (n : ℚ)) - 1 / 7) ^ 2 =
        (∑ i : Fin 7, ((gi i : ℚ) ^ 2 / (n : ℚ) ^ 2)) - (2 / 7) * (∑ i : Fin 7, (gi i : ℚ) / (n : ℚ)) + 1 / 7 := by
      have h1 : ∀ i : Fin 7, (((gi i : ℚ) / (n : ℚ)) - 1 / 7) ^ 2 =
          ((gi i : ℚ) ^ 2 / (n : ℚ) ^ 2) - (2 / 7) * ((gi i : ℚ) / (n : ℚ)) + 1 / 49 := by intro i; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      norm_num
    change _ = 14 * (n : ℚ) ^ 2 * ∑ i : Fin 7, (((gi i : ℚ) / (n : ℚ)) - 1 / 7) ^ 2
    rw [hexp, ← Finset.sum_div]
    have hsw : ∑ i : Fin 7, (gi i : ℚ) / (n : ℚ) = 1 - (P.badSet.card : ℚ) / (n : ℚ) := by
      change ∑ i : Fin 7, ((P.goodFiber i).card : ℚ) / (n : ℚ) = _
      linarith
    rw [hsw]
    field_simp [hn0]
    ring
  -- Assemble all 3 inequalities in `ℚ`!
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  have h56_le : ((n - 5 : ℕ) : ℚ) * ((n - 6 : ℕ) : ℚ) ≤ (n : ℚ) ^ 2 := by
    have h1 : ((n - 5 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast Nat.sub_le n 5
    have h2 : ((n - 6 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast Nat.sub_le n 6
    nlinarith
  have h5_le : ((n - 5 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast Nat.sub_le n 5
  have hbv_q : (∑ p ∈ DisjUV, ((1 - gInd p.1) + (1 - gInd p.2)) : ℚ) ≥
      2 * ((n - 5 : ℕ) : ℚ) * ((n - 6 : ℕ) : ℚ) * P.epsB := by
    have h1 : (∑ p ∈ DisjUV, ((1 - gInd p.1) + (1 - gInd p.2)) : ℚ) =
        2 * ((n - 6 : ℕ) : ℚ) * (P.badSet.card : ℚ) := by exact_mod_cast hbv_eq
    rw [h1]
    unfold PartitionStats.epsB
    have h6nn : (0 : ℚ) ≤ ((n - 6 : ℕ) : ℚ) := Nat.cast_nonneg _
    have hBnn : (0 : ℚ) ≤ (P.badSet.card : ℚ) := Nat.cast_nonneg _
    have hmul : ((n - 5 : ℕ) : ℚ) / (n : ℚ) ≤ 1 := (div_le_one hn_pos).mpr h5_le
    calc 2 * ((n - 6 : ℕ) : ℚ) * (P.badSet.card : ℚ)
        = 2 * ((n - 6 : ℕ) : ℚ) * (P.badSet.card : ℚ) * 1 := by ring
      _ ≥ 2 * ((n - 6 : ℕ) : ℚ) * (P.badSet.card : ℚ) * (((n - 5 : ℕ) : ℚ) / (n : ℚ)) := by
            gcongr
      _ = 2 * ((n - 5 : ℕ) : ℚ) * ((n - 6 : ℕ) : ℚ) * ((P.badSet.card : ℚ) / (n : ℚ)) := by ring
  have hba_q : (∑ p ∈ DisjUV, (baInd p : ℚ)) ≥
      ((n - 5 : ℕ) : ℚ) * ((n - 6 : ℕ) : ℚ) * P.epsE - 10 * (n : ℚ) := by
    have h1 : (∑ p ∈ DisjUV, (baInd p : ℚ)) ≥ (P.badCrossOrdered : ℚ) - 10 * (n : ℚ) := by exact_mod_cast hba_ge
    unfold PartitionStats.epsE
    have henn : (0 : ℚ) ≤ (P.badCrossOrdered : ℚ) / (n : ℚ) ^ 2 := by positivity
    have h2 : ((n - 5 : ℕ) : ℚ) * ((n - 6 : ℕ) : ℚ) * ((P.badCrossOrdered : ℚ) / (n : ℚ) ^ 2) ≤
        (P.badCrossOrdered : ℚ) := by
      have hn2 : (n : ℚ) ^ 2 ≠ 0 := by positivity
      calc _ ≤ (n : ℚ) ^ 2 * ((P.badCrossOrdered : ℚ) / (n : ℚ) ^ 2) := by nlinarith
        _ = (P.badCrossOrdered : ℚ) := by field_simp [hn2]
    linarith
  have hbal_q : (14 * (∑ p ∈ DisjUV, (sameInd p : ℚ)) - 2 * (∑ p ∈ DisjUV, ((gInd p.1 : ℚ) + (gInd p.2 : ℚ))) + 2 * (DisjUV.card : ℚ)) ≥
      14 * ((n - 5 : ℕ) : ℚ) * ((n - 6 : ℕ) : ℚ) * P.bal - 66 * (n : ℚ) := by
    have h1 : (14 * (∑ p ∈ DisjUV, (sameInd p : ℚ)) - 2 * (∑ p ∈ DisjUV, ((gInd p.1 : ℚ) + (gInd p.2 : ℚ))) + 2 * (DisjUV.card : ℚ)) ≥
        14 * (∑ i : Fin 7, (gi i : ℚ) ^ 2) - 2 * (n : ℚ) ^ 2 + 4 * (n : ℚ) * (P.badSet.card : ℚ) - 66 * (n : ℚ) := by
      exact_mod_cast hbal_ge
    rw [hbal_id] at h1
    have hbal_nn : 0 ≤ P.bal := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  have hsplit_q : (∑ p ∈ DisjUV, (pairPhiOfPart T P p.1 p.2 : ℚ)) =
      140 * (∑ p ∈ DisjUV, ((1 - gInd p.1) + (1 - gInd p.2)) : ℚ) +
      1680 * (∑ p ∈ DisjUV, (baInd p : ℚ)) +
      200 * (14 * (∑ p ∈ DisjUV, (sameInd p : ℚ)) - 2 * (∑ p ∈ DisjUV, ((gInd p.1 : ℚ) + (gInd p.2 : ℚ))) + 2 * (DisjUV.card : ℚ)) := by
    exact_mod_cast hsplit
  rw [hsplit_q]
  linarith

/-- Bijection counting `T₆(P₇)`-embeddings `y : Fin 6 ↪ Fin n`: exactly `3 * countT6 T`. -/
lemma card_t6_embs_eq_three_countT6 {n : ℕ} (T : Tournament n) :
    (Finset.univ.filter fun y : Fin 6 ↪ Fin n =>
      ∀ a b : Fin 6, T.adj (y a) (y b) = T6P7.adj a b).card = 3 * countT6 T := by
  let E6 := Finset.univ.filter fun y : Fin 6 ↪ Fin n =>
    ∀ a b : Fin 6, T.adj (y a) (y b) = T6P7.adj a b
  let C6 := ((Finset.univ : Finset (Fin n)).powersetCard 6).filter (fun S => T.Induces T6P7 S)
  have hmaps : ∀ y ∈ E6, Finset.univ.image y ∈ C6 := by
    intro y hy
    have hadj := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      ⟨y, ⟨y.injective, fun a b => (hadj a b).symm⟩, rfl⟩⟩
    rw [Finset.card_image_of_injective _ y.injective, Finset.card_fin]
  have hfib : E6.card = ∑ S ∈ C6, (E6.filter (fun y => Finset.univ.image y = S)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext y; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hy; exact ⟨Finset.univ.image y, hmaps y hy, hy, rfl⟩
      · rintro ⟨_, _, hy, _⟩; exact hy
    · intro S₁ _ S₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]; intro y h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcard3 : ∀ S ∈ C6, (E6.filter (fun y => Finset.univ.image y = S)).card = 3 := by
    intro S hS
    have hSind : T.Induces T6P7 S := (Finset.mem_filter.mp hS).2
    rw [← card_emb_T6P7_eq_three T hSind]
    refine Finset.card_bij (fun y _ => (y : Fin 6 → Fin n)) ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyE, himg⟩
      have hadj := (Finset.mem_filter.mp hyE).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y.injective, fun a b => (hadj a b).symm⟩, himg⟩
    · intro y₁ _ y₂ _ h; exact Function.Embedding.ext (congrFun h)
    · intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨⟨hf_inj, hf_adj⟩, hf_img⟩
      refine ⟨⟨f, hf_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b => (hf_adj a b).symm⟩, hf_img⟩, rfl⟩
  change E6.card = 3 * C6.card
  rw [hfib, Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]

set_option maxHeartbeats 1600000 in
/-- **Main Order-7 Flag-Algebra Stability Theorem for `T₆(P₇)` (Pure Finite Averaging)**:
For every `n ≥ N0_flag` (`10^15`) and every tournament `T : Tournament n` with
`2801 * countT6 T ≥ 120 * Nat.choose n 6`, there exists a 7-partition `P : PartitionStats T`
satisfying `20 * P.epsB + 120 * P.epsE + 200 * P.bal ≤ 1 / 40`. -/
theorem exists_stable_T11_seed {n : ℕ} (hn : N0_flag ≤ n) (T : Tournament n)
    (hdens : 120 * Nat.choose n 6 ≤ 2801 * countT6 T) :
    ∃ P : PartitionStats T, 20 * P.epsB + 120 * P.epsE + 200 * P.bal ≤ 1 / 40 := by
  have hn7 : 7 ≤ n := le_trans (by unfold N0_flag; norm_num) hn
  -- Step 1: Global upper bound `84 * ∑ f : Fin 7 ↪ Fin n, canonTerm (T|_f) ≤ certBoundNum * n^{(7)}`
  have hsum_upper : 84 * (∑ f : Fin 7 ↪ Fin n, canonTerm (T.induced f f.injective)) ≤
      certBoundNum * (n.descFactorial 7 : Int) := by
    have h5040 : (5040 : Int) * (∑ f : Fin 7 ↪ Fin n, canonTerm (T.induced f f.injective)) ≤
        (60 * certBoundNum) * (n.descFactorial 7 : Int) := by
      have hdouble :
          (∑ f : Fin 7 ↪ Fin n, ∑ e : Equiv.Perm (Fin 7),
            canonTerm ((T.induced f f.injective).induced e e.injective)) =
          (5040 : Int) * (∑ f : Fin 7 ↪ Fin n, canonTerm (T.induced f f.injective)) := by
        rw [Finset.sum_comm]
        have hperm_eq : ∀ e : Equiv.Perm (Fin 7),
            (∑ f : Fin 7 ↪ Fin n, canonTerm ((T.induced f f.injective).induced e e.injective)) =
            (∑ f : Fin 7 ↪ Fin n, canonTerm (T.induced f f.injective)) := by
          intro e
          let Φ : (Fin 7 ↪ Fin n) ≃ (Fin 7 ↪ Fin n) :=
            { toFun := fun f => e.toEmbedding.trans f
              invFun := fun f => e.symm.toEmbedding.trans f
              left_inv := fun f => by ext i; simp
              right_inv := fun f => by ext i; simp }
          refine Fintype.sum_equiv Φ _ _ fun f => ?_
          exact congrArg canonTerm (by cases T; rfl)
        simp_rw [hperm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        norm_num
      rw [← hdouble]
      calc (∑ f : Fin 7 ↪ Fin n, ∑ e : Equiv.Perm (Fin 7),
              canonTerm ((T.induced f f.injective).induced e e.injective))
          ≤ ∑ _f : Fin 7 ↪ Fin n, (60 * certBoundNum) :=
              Finset.sum_le_sum fun f _ => all_tourn7_canon_bound (T.induced f f.injective)
        _ = (60 * certBoundNum) * (n.descFactorial 7 : Int) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
              simp only [nsmul_eq_mul]; ring
    linarith
  -- Step 2: By contradiction, suppose EVERY `T₁₁`-seed partition violates `≤ 1/40`.
  by_contra hcontra
  push_neg at hcontra
  -- Fiber by `split5` for Term 1 (stability - (1/40)*d_{T11})
  let split5 (f : Fin 7 ↪ Fin n) : Fin 5 ↪ Fin n :=
    ⟨fun i => f ⟨i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega)⟩
  let T11Embs : Finset (Fin 5 ↪ Fin n) :=
    Finset.univ.filter fun y : Fin 5 ↪ Fin n => ∀ a b : Fin 5, T.adj (y a) (y b) = T11.adj a b
  have hT11Card : T11Embs.card = countT11 T := card_t11_embs_eq_countT11 T
  have hisCanon_iff : ∀ f : Fin 7 ↪ Fin n, isCanonT11 (T.induced f f.injective) = true ↔ split5 f ∈ T11Embs := by
    intro f; rw [isCanonT11_iff]; simp [T11Embs, split5, Tournament.induced]; rfl
  have hfib_bij : ∀ (y : Fin 5 ↪ Fin n) (F : (Fin 7 ↪ Fin n) → Int) (G : Fin n × Fin n → Int),
      (∀ f : Fin 7 ↪ Fin n, split5 f = y → F f = G (f 5, f 6)) →
      let Rem : Finset (Fin n) := Finset.univ.filter (fun v => v ∉ Finset.univ.image y)
      let DisjUV : Finset (Fin n × Fin n) := (Rem ×ˢ Rem).filter (fun p => p.1 ≠ p.2)
      (∑ f ∈ Finset.univ.filter (fun f : Fin 7 ↪ Fin n => split5 f = y), F f) = ∑ p ∈ DisjUV, G p := by
    intro y F G hFG Rem DisjUV
    refine Finset.sum_bij (fun f _ => (f 5, f 6)) ?_ ?_ ?_ ?_
    · intro f hf
      have hy := (Finset.mem_filter.mp hf).2
      have hne5 : f 5 ∉ Finset.univ.image y := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
        rw [← hy] at hk; have := congrArg Fin.val (f.injective hk); dsimp [split5] at this; omega
      have hne6 : f 6 ∉ Finset.univ.image y := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
        rw [← hy] at hk; have := congrArg Fin.val (f.injective hk); dsimp [split5] at this; omega
      have h56 : f 5 ≠ f 6 := fun h => by have := congrArg Fin.val (f.injective h); dsimp at this; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne5⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne6⟩⟩, h56⟩
    · intro f₁ hf₁ f₂ hf₂ heq
      have h1 := (Finset.mem_filter.mp hf₁).2; have h2 := (Finset.mem_filter.mp hf₂).2
      rcases Prod.mk.inj heq with ⟨h5, h6⟩
      apply Function.Embedding.ext; intro i
      by_cases hi5 : i.val < 5
      · exact congrArg (fun e : Fin 5 ↪ Fin n => e ⟨i.val, hi5⟩) (h1.trans h2.symm)
      · by_cases hi5' : i.val = 5
        · have : i = 5 := Fin.ext hi5'; subst this; exact h5
        · have : i = 6 := Fin.ext (by omega); subst this; exact h6
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpR, hne⟩
      rcases Finset.mem_product.mp hpR with ⟨h1R, h2R⟩
      have h1not := (Finset.mem_filter.mp h1R).2
      have h2not := (Finset.mem_filter.mp h2R).2
      let fn : Fin 7 → Fin n := fun i =>
        if h : i.val < 5 then y ⟨i.val, h⟩ else if i.val = 5 then p.1 else p.2
      have hfn_inj : Function.Injective fn := by
        intro a b hab
        by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5
        · simp only [fn, ha, hb, ↓reduceDIte] at hab; exact Fin.ext (congrArg (fun x : Fin 5 => x.val) (y.injective hab))
        · simp only [fn, ha, hb, ↓reduceDIte] at hab; split_ifs at hab
          · exact absurd (hab ▸ Finset.mem_image_of_mem y (Finset.mem_univ _)) h1not
          · exact absurd (hab ▸ Finset.mem_image_of_mem y (Finset.mem_univ _)) h2not
        · simp only [fn, ha, hb, ↓reduceDIte] at hab; split_ifs at hab
          · exact absurd (hab.symm ▸ Finset.mem_image_of_mem y (Finset.mem_univ _)) h1not
          · exact absurd (hab.symm ▸ Finset.mem_image_of_mem y (Finset.mem_univ _)) h2not
        · simp only [fn, ha, hb, ↓reduceDIte] at hab
          by_cases ha5 : a.val = 5 <;> by_cases hb5 : b.val = 5
          · exact Fin.ext (by omega)
          · simp only [ha5, hb5, ↓reduceIte] at hab; exact absurd hab hne
          · simp only [ha5, hb5, ↓reduceIte] at hab; exact absurd hab.symm hne
          · exact Fin.ext (by omega)
      refine ⟨⟨fn, hfn_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ext i; simp [split5, fn, i.isLt]⟩, ?_⟩
      ext <;> simp [fn]
    · intro f hf; exact hFG f (Finset.mem_filter.mp hf).2
  -- Evaluate Term 2: `isCanonT6` count `= 3 * countT6 T * (n - 6)`
  have hcount_t6 : (∑ f : Fin 7 ↪ Fin n, if isCanonT6 (T.induced f f.injective) then (1 : Int) else 0) =
      3 * (countT6 T : Int) * ((n - 6 : ℕ) : Int) := by
    let split6 (f : Fin 7 ↪ Fin n) : Fin 6 ↪ Fin n :=
      ⟨fun i => f ⟨i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega)⟩
    let T6Embs : Finset (Fin 6 ↪ Fin n) :=
      Finset.univ.filter fun y : Fin 6 ↪ Fin n => ∀ a b : Fin 6, T.adj (y a) (y b) = T6P7.adj a b
    have hT6Card : T6Embs.card = 3 * countT6 T := card_t6_embs_eq_three_countT6 T
    have hisT6 : ∀ f : Fin 7 ↪ Fin n, isCanonT6 (T.induced f f.injective) = true ↔ split6 f ∈ T6Embs := by
      intro f; rw [isCanonT6_iff]; simp [T6Embs, split6, Tournament.induced]; rfl
    rw [← Finset.sum_fiberwise_of_maps_to (g := split6) (fun _ _ => Finset.mem_univ _)]
    have hfib6 : ∀ y : Fin 6 ↪ Fin n,
        (∑ f ∈ Finset.univ.filter (fun f : Fin 7 ↪ Fin n => split6 f = y),
          if isCanonT6 (T.induced f f.injective) then (1 : Int) else 0) =
        if y ∈ T6Embs then ((n - 6 : ℕ) : Int) else 0 := by
      intro y
      let Rem6 := Finset.univ.filter (fun v : Fin n => v ∉ Finset.univ.image y)
      have hRem6 : Rem6.card = n - 6 := by
        have hdisj : Disjoint Rem6 (Finset.univ.image y) := by
          rw [Finset.disjoint_left]; intro v hv; exact (Finset.mem_filter.mp hv).2
        have hunion : Rem6 ∪ Finset.univ.image y = Finset.univ := by
          ext v; simp only [Rem6, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact em _ |>.symm
        have hc := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ y.injective, Finset.card_fin] at hc; omega
      have hbij6 : (Finset.univ.filter (fun f : Fin 7 ↪ Fin n => split6 f = y)).card = Rem6.card := by
        refine Finset.card_bij (fun f _ => f 6) ?_ ?_ ?_
        · intro f hf
          have hy := (Finset.mem_filter.mp hf).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
          rw [← hy] at hk; have := congrArg Fin.val (f.injective hk); dsimp [split6] at this; omega
        · intro f₁ hf₁ f₂ hf₂ h6
          have h1 := (Finset.mem_filter.mp hf₁).2; have h2 := (Finset.mem_filter.mp hf₂).2
          apply Function.Embedding.ext; intro i
          by_cases hi6 : i.val < 6
          · exact congrArg (fun e : Fin 6 ↪ Fin n => e ⟨i.val, hi6⟩) (h1.trans h2.symm)
          · have : i = 6 := Fin.ext (by have := i.isLt; omega); subst this; exact h6
        · intro v hv
          have hvnot := (Finset.mem_filter.mp hv).2
          let fn : Fin 7 → Fin n := fun i => if h : i.val < 6 then y ⟨i.val, h⟩ else v
          have hfn_inj : Function.Injective fn := by
            intro a b hab
            by_cases ha : a.val < 6 <;> by_cases hb : b.val < 6
            · simp only [fn, ha, hb, ↓reduceDIte] at hab; exact Fin.ext (congrArg (fun x : Fin 6 => x.val) (y.injective hab))
            · simp only [fn, ha, hb, ↓reduceDIte] at hab; exact absurd (hab ▸ Finset.mem_image_of_mem y (Finset.mem_univ _)) hvnot
            · simp only [fn, ha, hb, ↓reduceDIte] at hab; exact absurd (hab.symm ▸ Finset.mem_image_of_mem y (Finset.mem_univ _)) hvnot
            · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
          exact ⟨⟨fn, hfn_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ext i; simp [split6, fn, i.isLt]⟩, by simp [fn]⟩
      have hpt : ∀ f ∈ Finset.univ.filter (fun f : Fin 7 ↪ Fin n => split6 f = y),
          (if isCanonT6 (T.induced f f.injective) then (1 : Int) else 0) = if y ∈ T6Embs then 1 else 0 := by
        intro f hf
        have hiff := hisT6 f; rw [(Finset.mem_filter.mp hf).2] at hiff
        by_cases hy : y ∈ T6Embs
        · simp [hy, hiff.mpr hy]
        · have hfalse : isCanonT6 (T.induced f f.injective) = false :=
            Bool.eq_false_iff.mpr fun ht => hy (hiff.mp ht)
          simp [hy, hfalse]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, hbij6, hRem6, nsmul_eq_mul]
      split_ifs <;> simp
    simp_rw [hfib6, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hT6Card, nsmul_eq_mul]
    push_cast; ring
  -- Term 2 (T6 density penalty) is `≥ 0`!
  have hterm2_nn : (∑ f : Fin 7 ↪ Fin n,
      ((if isCanonT6 (T.induced f f.injective) then (16800 * 2801 : Int) else 0) - 8400)) ≥ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    have hmul : (∑ f : Fin 7 ↪ Fin n, if isCanonT6 (T.induced f f.injective) then (16800 * 2801 : Int) else 0) =
        (16800 * 2801 : Int) * (∑ f : Fin 7 ↪ Fin n, if isCanonT6 (T.induced f f.injective) then (1 : Int) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
    rw [hmul, hcount_t6]
    have hdf7 : n.descFactorial 7 = n.descFactorial 6 * (n - 6) := by
      rw [show (7 : ℕ) = 6 + 1 from rfl, Nat.descFactorial_succ]
    have hdf6 : n.descFactorial 6 = 720 * Nat.choose n 6 := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 6
      simpa [Nat.factorial] using h
    have hdens_int : (120 * Nat.choose n 6 : Int) ≤ (2801 * countT6 T : Int) := by exact_mod_cast hdens
    have hnonneg : (0 : Int) ≤ ((n - 6 : ℕ) : Int) := by positivity
    rw [hdf7, hdf6]
    push_cast
    have hfac : (16800 * 2801 : Int) * (3 * (countT6 T : Int) * ((n - 6 : ℕ) : Int)) -
        (720 * (Nat.choose n 6 : Int) * ((n - 6 : ℕ) : Int)) * 8400 =
        50400 * ((n - 6 : ℕ) : Int) * (2801 * (countT6 T : Int) - 120 * (Nat.choose n 6 : Int)) := by ring
    rw [hfac]
    have hdiff : (0 : Int) ≤ 2801 * (countT6 T : Int) - 120 * (Nat.choose n 6 : Int) := by linarith
    positivity
  -- Term 1 (`3600 * canonPairPhi - 1260` on `isCanonT11`): strictly greater than `-3600 * 30000 * n^6`!
  have hterm1_gt : (∑ f : Fin 7 ↪ Fin n,
      (if isCanonT11 (T.induced f f.injective) then 3600 * (canonPairPhi (T.induced f f.injective) : ℚ) - 1260 else 0)) ≥
      -(countT11 T : ℚ) * (3600 * 30000 * (n : ℚ)) := by
    have hcast : (∑ f : Fin 7 ↪ Fin n,
        (if isCanonT11 (T.induced f f.injective) then 3600 * (canonPairPhi (T.induced f f.injective) : ℚ) - 1260 else 0)) =
        ∑ y : Fin 5 ↪ Fin n, ∑ f ∈ Finset.univ.filter (fun f : Fin 7 ↪ Fin n => split5 f = y),
          (if isCanonT11 (T.induced f f.injective) then 3600 * (canonPairPhi (T.induced f f.injective) : ℚ) - 1260 else 0) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := split5) (fun _ _ => Finset.mem_univ _)]
    rw [hcast]
    have hfib_ge : ∀ y ∈ T11Embs,
        (∑ f ∈ Finset.univ.filter (fun f : Fin 7 ↪ Fin n => split5 f = y),
          (if isCanonT11 (T.induced f f.injective) then 3600 * (canonPairPhi (T.induced f f.injective) : ℚ) - 1260 else 0)) ≥
        -(3600 * 30000 * (n : ℚ)) := by
      intro y hy
      have heq_int := hfib_bij y
        (fun f => if isCanonT11 (T.induced f f.injective) then 3600 * canonPairPhi (T.induced f f.injective) - 1260 else 0)
        (fun p => 3600 * pairPhiOfPart T (seedPartition T y) p.1 p.2 - 1260)
        (fun f hf => by
          have ht : isCanonT11 (T.induced f f.injective) = true := (hisCanon_iff f).mpr (hf.symm ▸ hy)
          simp only [ht, ↓reduceIte]
          have hc := canonPairPhi_eq_pairPhiOfPart T f
          change canonPairPhi (T.induced f f.injective) = pairPhiOfPart T (seedPartition T (split5 f)) (f 5) (f 6) at hc
          rw [hf] at hc; rw [hc])
      have heq_q :
          (∑ f ∈ Finset.univ.filter (fun f : Fin 7 ↪ Fin n => split5 f = y),
            (if isCanonT11 (T.induced f f.injective) then 3600 * (canonPairPhi (T.induced f f.injective) : ℚ) - 1260 else 0)) =
          (∑ p ∈ (Finset.univ.filter (fun v : Fin n => v ∉ Finset.univ.image y) ×ˢ
                  Finset.univ.filter (fun v : Fin n => v ∉ Finset.univ.image y)).filter (fun p => p.1 ≠ p.2),
            (3600 * (pairPhiOfPart T (seedPartition T y) p.1 p.2 : ℚ) - 1260)) := by
        exact_mod_cast heq_int
      rw [heq_q, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hcard_disj :
          ((Finset.univ.filter (fun v : Fin n => v ∉ Finset.univ.image y) ×ˢ
            Finset.univ.filter (fun v : Fin n => v ∉ Finset.univ.image y)).filter (fun p => p.1 ≠ p.2)).card =
          (n - 5) * (n - 6) := by
        let Rem := Finset.univ.filter (fun v : Fin n => v ∉ Finset.univ.image y)
        have hRem : Rem.card = n - 5 := by
          have hdisj : Disjoint Rem (Finset.univ.image y) := by
            rw [Finset.disjoint_left]; intro v hv; exact (Finset.mem_filter.mp hv).2
          have hunion : Rem ∪ Finset.univ.image y = Finset.univ := by
            ext v; simp only [Rem, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact em _ |>.symm
          have hc := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ y.injective, Finset.card_fin] at hc; omega
        have hdiag : ((Rem ×ˢ Rem).filter (fun p => p.1 = p.2)).card = Rem.card := by
          refine Finset.card_bij (fun p _ => p.1) (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
            (fun p₁ hp₁ p₂ hp₂ h1 => Prod.ext h1 ((Finset.mem_filter.mp hp₁).2.symm.trans (h1.trans (Finset.mem_filter.mp hp₂).2)))
            (fun u hu => ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩)
        have hsp := card_filter_add_not (Rem ×ˢ Rem) (fun p : Fin n × Fin n => p.1 = p.2)
        rw [Finset.card_product, hdiag, hRem] at hsp
        have : (n - 5) * (n - 5) = (n - 5) + (n - 5) * (n - 6) := by
          have : n - 5 = (n - 6) + 1 := by omega
          rw [this]; ring
        have hEq : (Rem ×ˢ Rem).filter (fun p => p.1 ≠ p.2) = (Rem ×ˢ Rem).filter (fun p => ¬ p.1 = p.2) := rfl
        rw [hEq]; omega
      rw [hcard_disj, Nat.cast_mul]
      have hge := sum_pairPhiOfPart_ge hn7 T y
      have hlt := hcontra (seedPartition T y)
      have hpos : (0 : ℚ) ≤ ((n - 5 : ℕ) : ℚ) * ((n - 6 : ℕ) : ℚ) := by positivity
      -- Notice `3600 * (14 / 40) = 1260`!
      nlinarith
    have hfib_zero : ∀ y ∉ T11Embs,
        (∑ f ∈ Finset.univ.filter (fun f : Fin 7 ↪ Fin n => split5 f = y),
          (if isCanonT11 (T.induced f f.injective) then 3600 * (canonPairPhi (T.induced f f.injective) : ℚ) - 1260 else 0)) = 0 := by
      intro y hy
      refine Finset.sum_eq_zero fun f hf => ?_
      have hfalse : isCanonT11 (T.induced f f.injective) = false :=
        Bool.eq_false_iff.mpr fun ht => hy ((Finset.mem_filter.mp hf).2 ▸ (hisCanon_iff f).mp ht)
      simp [hfalse]
    calc (∑ y : Fin 5 ↪ Fin n, ∑ f ∈ Finset.univ.filter (fun f : Fin 7 ↪ Fin n => split5 f = y),
            (if isCanonT11 (T.induced f f.injective) then 3600 * (canonPairPhi (T.induced f f.injective) : ℚ) - 1260 else 0))
        = ∑ y ∈ T11Embs, ∑ f ∈ Finset.univ.filter (fun f : Fin 7 ↪ Fin n => split5 f = y),
            (if isCanonT11 (T.induced f f.injective) then 3600 * (canonPairPhi (T.induced f f.injective) : ℚ) - 1260 else 0) := by
            rw [← Finset.sum_subset (Finset.subset_univ T11Embs) (fun y _ hy => hfib_zero y hy)]
      _ ≥ ∑ _y ∈ T11Embs, (-(3600 * 30000 * (n : ℚ))) :=
            Finset.sum_le_sum fun y hy => hfib_ge y hy
      _ = -(countT11 T : ℚ) * (3600 * 30000 * (n : ℚ)) := by
            rw [Finset.sum_const, hT11Card, nsmul_eq_mul]; ring
  -- Step 3: Combine all 3 terms in `ℚ` and contradict `certBoundNum = -30288041280 < 0`!
  have hterm_split : (∑ f : Fin 7 ↪ Fin n, (canonTerm (T.induced f f.injective) : ℚ)) =
      ((certScale : ℚ) ^ 2) *
        (∑ f : Fin 7 ↪ Fin n, if isCanonT11 (T.induced f f.injective) then 3600 * (canonPairPhi (T.induced f f.injective) : ℚ) - 1260 else 0) +
      ((certScale : ℚ) ^ 2) *
        (∑ f : Fin 7 ↪ Fin n, ((if isCanonT6 (T.induced f f.injective) then (16800 * 2801 : ℚ) else 0) - 8400)) +
      420 * (∑ f : Fin 7 ↪ Fin n, (canonAllSOS (T.induced f f.injective) : ℚ)) := by
    unfold canonTerm
    push_cast
    have hpt : ∀ f : Fin 7 ↪ Fin n,
        ((if isCanonT11 (T.induced f f.injective) then
            (3600 * (canonPairPhi (T.induced f f.injective) : ℚ) - 1260) * ((certScale : ℚ) * (certScale : ℚ))
          else 0) +
         (((if isCanonT6 (T.induced f f.injective) then (16800 * 2801 : ℚ) else 0) - 8400) * ((certScale : ℚ) * (certScale : ℚ))) +
         420 * (canonAllSOS (T.induced f f.injective) : ℚ)) =
        ((certScale : ℚ) ^ 2) *
          (if isCanonT11 (T.induced f f.injective) then 3600 * (canonPairPhi (T.induced f f.injective) : ℚ) - 1260 else 0) +
        ((certScale : ℚ) ^ 2) *
          ((if isCanonT6 (T.induced f f.injective) then (16800 * 2801 : ℚ) else 0) - 8400) +
        420 * (canonAllSOS (T.induced f f.injective) : ℚ) := by
      intro f; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hupper_q : 84 * (∑ f : Fin 7 ↪ Fin n, (canonTerm (T.induced f f.injective) : ℚ)) ≤
      (certBoundNum : ℚ) * (n.descFactorial 7 : ℚ) := by exact_mod_cast hsum_upper
  have ht2_q : (0 : ℚ) ≤ ∑ f : Fin 7 ↪ Fin n,
      ((if isCanonT6 (T.induced f f.injective) then (16800 * 2801 : ℚ) else 0) - 8400) := by
    exact_mod_cast hterm2_nn
  have hsos_q : (∑ f : Fin 7 ↪ Fin n, (canonAllSOS (T.induced f f.injective) : ℚ)) ≥
      -(24 : ℚ) * 9 * (10000000 : ℚ) ^ 2 * (n : ℚ) ^ 6 := by
    exact_mod_cast sum_emb7_allSOS_ge hn7 T
  have hcount_ub : (countT11 T : ℚ) ≤ (n : ℚ) ^ 5 := by
    have hle : countT11 T ≤ n ^ 5 := by
      unfold countT11 Tournament.countCopy
      calc _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard 5).card := Finset.card_filter_le _ _
        _ = Nat.choose n 5 := by rw [Finset.card_powersetCard, Finset.card_fin]
        _ ≤ n ^ 5 := by
            have := Nat.descFactorial_eq_factorial_mul_choose n 5
            have hle1 : n.descFactorial 5 ≤ n ^ 5 := Nat.descFactorial_le_pow n 5
            have hpos : 1 ≤ Nat.factorial 5 := by decide
            nlinarith
    exact_mod_cast hle
  have hdf7_lb : (n : ℚ) ^ 7 / 2 ≤ (n.descFactorial 7 : ℚ) := by
    have hsub : ∀ k : ℕ, k ≤ n → ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := fun k hk => by
      have : ((n - k : ℕ) : Int) = (n : Int) - (k : Int) := by omega
      exact_mod_cast this
    have h7 : (n.descFactorial 7 : ℚ) =
        (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) *
        ((n : ℚ) - 4) * ((n : ℚ) - 5) * ((n : ℚ) - 6) := by
      rw [show (7 : ℕ) = 6 + 1 from rfl, Nat.descFactorial_succ,
          show (6 : ℕ) = 5 + 1 from rfl, Nat.descFactorial_succ,
          show (5 : ℕ) = 4 + 1 from rfl, Nat.descFactorial_succ,
          show (4 : ℕ) = 3 + 1 from rfl, Nat.descFactorial_succ,
          show (3 : ℕ) = 2 + 1 from rfl, Nat.descFactorial_succ,
          show (2 : ℕ) = 1 + 1 from rfl, Nat.descFactorial_succ,
          show (1 : ℕ) = 0 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_zero]
      push_cast
      rw [hsub 0 (by omega), hsub 1 (by omega), hsub 2 (by omega), hsub 3 (by omega),
          hsub 4 (by omega), hsub 5 (by omega), hsub 6 (by omega)]; ring
    rw [h7]
    have hn_big : (1000000000000000 : ℚ) ≤ (n : ℚ) := by
      have hn' : (1000000000000000 : ℕ) ≤ n := by unfold N0_flag at hn; norm_num at hn; exact hn
      exact_mod_cast hn'
    have h6_ge : (n : ℚ) - 6 ≥ (9 / 10 : ℚ) * (n : ℚ) := by linarith
    have hpos : (0 : ℚ) ≤ (n : ℚ) - 6 := by linarith
    have hprod : (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) *
        ((n : ℚ) - 4) * ((n : ℚ) - 5) * ((n : ℚ) - 6) ≥
        (n : ℚ) * ((9 / 10 : ℚ) * (n : ℚ)) ^ 6 := by
      have ha1 : (9 / 10 : ℚ) * (n : ℚ) ≤ (n : ℚ) - 1 := by linarith
      have ha2 : (9 / 10 : ℚ) * (n : ℚ) ≤ (n : ℚ) - 2 := by linarith
      have ha3 : (9 / 10 : ℚ) * (n : ℚ) ≤ (n : ℚ) - 3 := by linarith
      have ha4 : (9 / 10 : ℚ) * (n : ℚ) ≤ (n : ℚ) - 4 := by linarith
      have ha5 : (9 / 10 : ℚ) * (n : ℚ) ≤ (n : ℚ) - 5 := by linarith
      have h0 : (0 : ℚ) ≤ (9 / 10 : ℚ) * (n : ℚ) := by linarith
      have hp1 : (0 : ℚ) ≤ (n : ℚ) - 1 := by linarith
      have hp2 : (0 : ℚ) ≤ (n : ℚ) - 2 := by linarith
      have hp3 : (0 : ℚ) ≤ (n : ℚ) - 3 := by linarith
      have hp4 : (0 : ℚ) ≤ (n : ℚ) - 4 := by linarith
      have hp5 : (0 : ℚ) ≤ (n : ℚ) - 5 := by linarith
      calc (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) *
            ((n : ℚ) - 4) * ((n : ℚ) - 5) * ((n : ℚ) - 6)
          ≥ (n : ℚ) * ((9 / 10 : ℚ) * (n : ℚ)) * ((9 / 10 : ℚ) * (n : ℚ)) *
            ((9 / 10 : ℚ) * (n : ℚ)) * ((9 / 10 : ℚ) * (n : ℚ)) *
            ((9 / 10 : ℚ) * (n : ℚ)) * ((9 / 10 : ℚ) * (n : ℚ)) := by
              gcongr <;> solve | positivity | linarith
        _ = (n : ℚ) * ((9 / 10 : ℚ) * (n : ℚ)) ^ 6 := by ring
    have h96 : ((9 / 10 : ℚ) ^ 6) ≥ 1 / 2 := by norm_num
    have hn7_nn : (0 : ℚ) ≤ (n : ℚ) ^ 7 := by positivity
    nlinarith [show (n : ℚ) * ((9 / 10 : ℚ) * (n : ℚ)) ^ 6 = ((9 / 10 : ℚ) ^ 6) * (n : ℚ) ^ 7 by ring]
  have hn_big : (1000000000000000 : ℚ) ≤ (n : ℚ) := by
    have hn' : (1000000000000000 : ℕ) ≤ n := by unfold N0_flag at hn; norm_num at hn; exact hn
    exact_mod_cast hn'
  have hn6_pos : (0 : ℚ) < (n : ℚ) ^ 6 := by positivity
  have herr_t1 : (countT11 T : ℚ) * (3600 * 30000 * (n : ℚ)) ≤ 3600 * 30000 * (n : ℚ) ^ 6 := by
    have hn_nn : (0 : ℚ) ≤ (n : ℚ) := by positivity
    nlinarith [show (n : ℚ) ^ 5 * (n : ℚ) = (n : ℚ) ^ 6 by ring]
  have hn7_ge : (1000000000000000 : ℚ) * (n : ℚ) ^ 6 ≤ (n : ℚ) ^ 7 := by
    nlinarith [show (n : ℚ) ^ 7 = (n : ℚ) * (n : ℚ) ^ 6 by ring]
  have hscale : (certScale : ℚ) = 50000 := by unfold certScale; norm_num
  have hbnum : (certBoundNum : ℚ) = -30288041280 := by unfold certBoundNum; norm_num
  rw [hterm_split, hscale] at hupper_q
  rw [hbnum] at hupper_q
  linarith

end Paley7T6Inducibility.FlagCert
