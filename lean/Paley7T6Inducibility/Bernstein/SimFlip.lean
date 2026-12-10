import Paley7T6Inducibility.Defs
import Paley7T6Inducibility.LowerBound
import Paley7T6Inducibility.Bernstein.VertexDeg
import Mathlib.Tactic

/-!
# Stage B Simultaneous-Flip Closure for `T₆(P₇)`

Proves `simFlip_countT6_strict_increase`:
Given a total 7-partition `part : Fin n → Fin 7` (`B = ∅`) of `T : Tournament n` with:
- `(badEdges T part).card > 0`,
- balance defect `∑ (w_r - 1/7)^2 ≤ (1/80)^2`,
- bad crossing density `2 * (badEdges T part).card / n^2 ≤ 1/2000`,
- max per-vertex bad crossing degree `(badNeighOf T part u).card ≤ (1/60) * n`,
simultaneously flipping all bad crossing arcs to match `P₇` (`cleanBlowupOf T part`)
**strictly increases** `countT6`!

Proof ingredients (ZERO `O(1/n)` error, ZERO floats, ZERO 24×24 grid):
1. `k = 1` exact single-bad-arc loss:
   - ALL `5/5` rainbow 6-subsets containing a single bad crossing arc fail to induce `T₆(P₇)`
     (`simFlip_single_bad_arc_rainbow_all_lost`), yielding gain `≥ 5 * w_min^4 * E_bad * n^4`
     minus rainbow-overlap loss `≤ ((3/2) * w_max^2 * ea + 8 * w_max^3 * dmax) * E_bad * n^4`.
   - ZERO non-rainbow 6-subsets containing a single bad crossing arc induce `T₆(P₇)`
     (`simFlip_single_bad_arc_nonrainbow_zero`), proved in 20 lines from `T11_prime` and `T6P7_outdeg_bounds`.
2. `k ≥ 2` exact graph dichotomy on 6 vertices (`sixVert_ge2_edges_dichotomy`):
   Every 6-vertex graph with `≥ 2` edges contains either 2 disjoint edges (`≤ (1/8)*ea*E_bad*n^4`),
   a 3-star `K_{1,3}` (`≤ (1/6)*dmax^2*E_bad*n^4`), an exact `P₃` (`≤ 2*w_max^3*dmax*E_bad*n^4`),
   or an exact `K₃` (`≤ 4*w_max^3*dmax*E_bad*n^4`), with `P₃`/`K₃` weights certified by `decide +kernel`.
3. Numerical closure: `0.001002 < 0.001444` (30.6% margin)!
-/

namespace Paley7T6Inducibility.Bernstein

open scoped Classical

/-! ### 1. Clean Blow-Up, Bad Crossing Edges, and Neighborhoods -/

/-- Simultaneously flip ALL bad crossing arcs of `T` relative to `part : Fin n → Fin 7`
to match `P₇`, preserving all intra-part arcs verbatim. -/
def cleanBlowupOf {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) : Tournament n where
  adj u v := if part u = part v then T.adj u v else P7.adj (part u) (part v)
  irrefl u := by simp [T.irrefl]
  total u v huv := by
    by_cases hp : part u = part v
    · rw [if_pos hp, if_pos hp.symm]; exact T.total u v huv
    · rw [if_neg hp, if_neg (Ne.symm hp)]; exact P7.total (part u) (part v) hp

lemma cleanBlowupOf_isClean {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) :
    IsCleanP7Blowup (cleanBlowupOf T part) part := by
  intro u v huv; simp [cleanBlowupOf, huv]

/-- Unordered bad crossing edges `(u, v)` (`u.val < v.val`) of `T` relative to `part`. -/
def badEdges {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
    uv.1.val < uv.2.val ∧ part uv.1 ≠ part uv.2 ∧ T.adj uv.1 uv.2 ≠ P7.adj (part uv.1) (part uv.2)

/-- Bad crossing neighbors of vertex `u` relative to `part`. -/
def badNeighOf {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) (u : Fin n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun w =>
    part u ≠ part w ∧ T.adj u w ≠ P7.adj (part u) (part w)

lemma flip_ne_adj {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) {u v : Fin n}
    (hp : part u ≠ part v) (h : T.adj u v ≠ P7.adj (part u) (part v)) :
    T.adj v u ≠ P7.adj (part v) (part u) := by
  have huv : u ≠ v := fun heq => hp (by rw [heq])
  rw [T.total v u (Ne.symm huv), P7.total (part v) (part u) (Ne.symm hp)]
  intro heq
  cases h1 : T.adj u v <;> cases h2 : P7.adj (part u) (part v) <;> simp [h1, h2] at heq h

lemma sum_card_badNeighOf_eq {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) :
    (∑ u : Fin n, (badNeighOf T part u).card) = 2 * (badEdges T part).card := by
  let AllBad := (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
    part uv.1 ≠ part uv.2 ∧ T.adj uv.1 uv.2 ≠ P7.adj (part uv.1) (part uv.2)
  have hsum : ∑ u : Fin n, (badNeighOf T part u).card = AllBad.card := by
    simp only [badNeighOf, AllBad, Finset.card_filter]
    exact (Fintype.sum_prod_type (fun uv : Fin n × Fin n =>
      if part uv.1 ≠ part uv.2 ∧ T.adj uv.1 uv.2 ≠ P7.adj (part uv.1) (part uv.2) then 1 else 0)).symm
  rw [hsum]
  let GtBad := AllBad.filter fun uv => uv.2.val < uv.1.val
  have hgt_eq : GtBad.card = (badEdges T part).card := by
    refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
    · intro uv huv; rcases Finset.mem_filter.mp huv with ⟨hB, hlt⟩
      rcases (Finset.mem_filter.mp hB).2 with ⟨hp, hadj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, Ne.symm hp, flip_ne_adj T part hp hadj⟩
    · intro p1 _ p2 _ h; rcases Prod.mk.inj h with ⟨h2, h1⟩; exact Prod.ext h1 h2
    · intro uv huv; rcases (Finset.mem_filter.mp huv).2 with ⟨hlt, hp, hadj⟩
      exact ⟨(uv.2, uv.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hp, flip_ne_adj T part hp hadj⟩, hlt⟩, rfl⟩
  have hdisj : Disjoint (badEdges T part) GtBad := by
    rw [Finset.disjoint_left]; intro uv h1 h2
    have a1 := (Finset.mem_filter.mp h1).2.1; have a2 := (Finset.mem_filter.mp h2).2; omega
  have hunion : badEdges T part ∪ GtBad = AllBad := by
    ext uv; simp only [badEdges, GtBad, AllBad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, hp, ha⟩ | ⟨⟨hp, ha⟩, _⟩) <;> exact ⟨hp, ha⟩
    · rintro ⟨hp, ha⟩
      have hne : uv.1.val ≠ uv.2.val := fun h => hp (by rw [Fin.ext h])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hlt, hp, ha⟩
      · exact Or.inr ⟨⟨hp, ha⟩, hgt⟩
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, hgt_eq] at hc; omega

lemma card_badEdges_incident_eq {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) (u : Fin n) :
    ((badEdges T part).filter (fun e => e.1 = u ∨ e.2 = u)).card = (badNeighOf T part u).card := by
  refine Finset.card_bij (fun e _ => if e.1 = u then e.2 else e.1) ?_ ?_ ?_
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heB, hor⟩
    rcases (Finset.mem_filter.mp heB).2 with ⟨hlt, hp, hadj⟩
    rcases hor with rfl | rfl
    · simp only [↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hadj⟩
    · have hne : e.1 ≠ e.2 := fun h => by rw [h] at hlt; omega
      simp only [hne, ↓reduceIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hp, flip_ne_adj T part hp hadj⟩
  · intro e1 he1 e2 he2 heq
    rcases Finset.mem_filter.mp he1 with ⟨he1B, hor1⟩
    rcases Finset.mem_filter.mp he2 with ⟨he2B, hor2⟩
    have hlt1 := (Finset.mem_filter.mp he1B).2.1
    have hlt2 := (Finset.mem_filter.mp he2B).2.1
    rcases hor1 with h1 | h1 <;> rcases hor2 with h2 | h2
    · simp only [h1, h2, ↓reduceIte] at heq; exact Prod.ext (h1.trans h2.symm) heq
    · have hne2 : e2.1 ≠ u := fun h => by rw [h, ← h2] at hlt2; omega
      simp only [h1, hne2, ↓reduceIte] at heq; rw [h1, heq] at hlt1; rw [h2] at hlt2; omega
    · have hne1 : e1.1 ≠ u := fun h => by rw [h, ← h1] at hlt1; omega
      simp only [hne1, h2, ↓reduceIte] at heq; rw [h2, ← heq] at hlt2; rw [h1] at hlt1; omega
    · have hne1 : e1.1 ≠ u := fun h => by rw [h, ← h1] at hlt1; omega
      have hne2 : e2.1 ≠ u := fun h => by rw [h, ← h2] at hlt2; omega
      simp only [hne1, hne2, ↓reduceIte] at heq; exact Prod.ext heq (h1.trans h2.symm)
  · intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨hp, hadj⟩
    have hne : u.val ≠ w.val := fun h => hp (by rw [Fin.ext h])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hp, hadj⟩, Or.inl rfl⟩, by simp⟩
    · have hwu : w ≠ u := fun h => by rw [h] at hgt; omega
      exact ⟨(w, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, Ne.symm hp, flip_ne_adj T part hp hadj⟩, Or.inr rfl⟩, by simp [hwu]⟩

/-! ### 2. Pure-Kernel `S₆` Backtracking Checker for `T₆(P₇)` Compatibility -/

/-- Incremental `S₆` backtracking check: given `parts : Fin 6 → Fin 7` and a symmetric predicate
`isFlip : Fin 6 → Fin 6 → Bool`, checks whether there exists a bijection `π : Fin 6 → Fin 6`
compatible with `T₆(P₇)` on all crossing arcs (`parts i ≠ parts j`), with pairs satisfying
`isFlip i j = true` flipped relative to `P₇`. -/
private def checkT6Compat (parts : Fin 6 → Fin 7) (isFlip : Fin 6 → Fin 6 → Bool) : Bool :=
  let okPair (i j : Fin 6) (pi pj : Fin 6) : Bool :=
    if parts i == parts j then true
    else
      let want := if isFlip i j then !(P7.adj (parts i) (parts j)) else P7.adj (parts i) (parts j)
      T6P7.adj pi pj == want
  (List.finRange 6).any fun a0 =>
  (List.finRange 6).any fun a1 =>
    a1 != a0 && okPair 0 1 a0 a1 &&
    (List.finRange 6).any fun a2 =>
      a2 != a0 && a2 != a1 && okPair 0 2 a0 a2 && okPair 1 2 a1 a2 &&
      (List.finRange 6).any fun a3 =>
        a3 != a0 && a3 != a1 && a3 != a2 &&
        okPair 0 3 a0 a3 && okPair 1 3 a1 a3 && okPair 2 3 a2 a3 &&
        (List.finRange 6).any fun a4 =>
          a4 != a0 && a4 != a1 && a4 != a2 && a4 != a3 &&
          okPair 0 4 a0 a4 && okPair 1 4 a1 a4 && okPair 2 4 a2 a4 && okPair 3 4 a3 a4 &&
          (List.finRange 6).any fun a5 =>
            a5 != a0 && a5 != a1 && a5 != a2 && a5 != a3 && a5 != a4 &&
            okPair 0 5 a0 a5 && okPair 1 5 a1 a5 && okPair 2 5 a2 a5 &&
            okPair 3 5 a3 a5 && okPair 4 5 a4 a5

/-- Soundness of `checkT6Compat`: if a valid injective `π : Fin 6 → Fin 6` exists, `checkT6Compat` returns `true`. -/
private lemma checkT6Compat_of_emb (parts : Fin 6 → Fin 7) (isFlip : Fin 6 → Fin 6 → Bool)
    (π : Fin 6 → Fin 6) (hπ_inj : Function.Injective π)
    (hcross : ∀ i j : Fin 6, i.val < j.val → parts i ≠ parts j →
      T6P7.adj (π i) (π j) = (if isFlip i j then !(P7.adj (parts i) (parts j)) else P7.adj (parts i) (parts j))) :
    checkT6Compat parts isFlip = true := by
  unfold checkT6Compat
  have hok : ∀ i j : Fin 6, i.val < j.val →
      (if parts i == parts j then true
       else T6P7.adj (π i) (π j) == (if isFlip i j then !(P7.adj (parts i) (parts j)) else P7.adj (parts i) (parts j))) = true := by
    intro i j hij
    by_cases hp : parts i = parts j
    · simp [hp]
    · have hb : (parts i == parts j) = false := beq_false_of_ne hp
      simp only [hb, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
      exact hcross i j hij hp
  have hne : ∀ a b : Fin 6, a ≠ b → (π a != π b) = true := fun a b hab =>
    bne_iff_ne.mpr (fun h => hab (hπ_inj h))
  rw [List.any_eq_true]; refine ⟨π 0, List.mem_finRange _, ?_⟩
  rw [List.any_eq_true]; refine ⟨π 1, List.mem_finRange _, ?_⟩
  simp only [Bool.and_eq_true, hne 1 0 (by decide), hok 0 1 (by decide), true_and]
  rw [List.any_eq_true]; refine ⟨π 2, List.mem_finRange _, ?_⟩
  simp only [Bool.and_eq_true, hne 2 0 (by decide), hne 2 1 (by decide),
    hok 0 2 (by decide), hok 1 2 (by decide), true_and]
  rw [List.any_eq_true]; refine ⟨π 3, List.mem_finRange _, ?_⟩
  simp only [Bool.and_eq_true, hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide),
    hok 0 3 (by decide), hok 1 3 (by decide), hok 2 3 (by decide), true_and]
  rw [List.any_eq_true]; refine ⟨π 4, List.mem_finRange _, ?_⟩
  simp only [Bool.and_eq_true, hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide), hne 4 3 (by decide),
    hok 0 4 (by decide), hok 1 4 (by decide), hok 2 4 (by decide), hok 3 4 (by decide), true_and]
  rw [List.any_eq_true]; refine ⟨π 5, List.mem_finRange _, ?_⟩
  simp only [Bool.and_eq_true, hne 5 0 (by decide), hne 5 1 (by decide), hne 5 2 (by decide),
    hne 5 3 (by decide), hne 5 4 (by decide),
    hok 0 5 (by decide), hok 1 5 (by decide), hok 2 5 (by decide), hok 3 5 (by decide), hok 4 5 (by decide), and_self]

/-! ### 3. Exact `k = 1` Single-Bad-Arc Theorems -/

/-- Enumeration of the 6 parts `Fin 7 \ {miss}` starting with `0, 1` (for `miss ∉ {0, 1}`). -/
private def ptsOfMiss (miss : Fin 7) : Fin 6 → Fin 7 :=
  match miss with
  | 2 => ![0, 1, 3, 4, 5, 6]
  | 3 => ![0, 1, 2, 4, 5, 6]
  | 4 => ![0, 1, 2, 3, 5, 6]
  | 5 => ![0, 1, 2, 3, 4, 6]
  | _ => ![0, 1, 2, 3, 4, 5]

private lemma ptsOfMiss_ne (miss : Fin 7) (h0 : miss ≠ 0) (h1 : miss ≠ 1) (i : Fin 6) :
    ptsOfMiss miss i ≠ miss := by
  revert miss h0 h1 i; decide

private lemma ptsOfMiss_inj (miss : Fin 7) (h0 : miss ≠ 0) (h1 : miss ≠ 1) :
    Function.Injective (ptsOfMiss miss) := by
  revert miss h0 h1; decide

private lemma ptsOfMiss_0 (miss : Fin 7) (h0 : miss ≠ 0) (h1 : miss ≠ 1) :
    ptsOfMiss miss 0 = 0 := by
  revert miss h0 h1; decide

private lemma ptsOfMiss_1 (miss : Fin 7) (h0 : miss ≠ 0) (h1 : miss ≠ 1) :
    ptsOfMiss miss 1 = 1 := by
  revert miss h0 h1; decide

/-- Pure-kernel check: all 5 rainbow 6-subsets containing `(0, 1)` flipped fail `T₆(P₇)`. -/
private lemma ptsOfMiss_false (miss : Fin 7) (h0 : miss ≠ 0) (h1 : miss ≠ 1) :
    checkT6Compat (ptsOfMiss miss) (fun i j => i == 0 && j == 1) = false := by
  revert miss h0 h1; decide +kernel

/-- **Single-Bad-Arc Rainbow Loss**: A rainbow 6-subset `S` with EXACTLY ONE bad crossing edge
NEVER induces `T₆(P₇)`! -/
theorem simFlip_single_bad_arc_rainbow_all_lost {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7)
    {S : Finset (Fin n)} (hScard : S.card = 6) (hrain : Set.InjOn part S)
    {u w : Fin n} (huS : u ∈ S) (hwS : w ∈ S) (hp_ne : part u ≠ part w)
    (hbad : T.adj u w ≠ P7.adj (part u) (part w))
    (honly : ∀ x ∈ S, ∀ y ∈ S, part x ≠ part y → ¬ ({x, y} = ({u, w} : Finset (Fin n))) →
      T.adj x y = P7.adj (part x) (part y)) :
    ¬ T.Induces T6P7 S := by
  intro hind
  -- Orient `(u, w)` so `P7.adj (part a) (part b) = true` and `T.adj a b = false`!
  have horient : ∃ a b : Fin n, ({a, b} : Finset (Fin n)) = {u, w} ∧ a ∈ S ∧ b ∈ S ∧
      P7.adj (part a) (part b) = true ∧ T.adj a b = false := by
    by_cases h : P7.adj (part u) (part w) = true
    · exact ⟨u, w, rfl, huS, hwS, h, by cases h1 : T.adj u w <;> simp [h1, h] at hbad ⊢⟩
    · have hwu : P7.adj (part w) (part u) = true := by
        have ht := P7.total (part u) (part w) hp_ne
        cases h1 : P7.adj (part u) (part w) <;> cases h2 : P7.adj (part w) (part u) <;> simp [h1, h2] at h ht ⊢
      have huv : u ≠ w := fun e => hp_ne (by rw [e])
      have hbad_wu : T.adj w u = false := by
        have ht := T.total u w huv
        cases h1 : T.adj u w <;> cases h2 : T.adj w u <;> simp [h1, h2, h] at hbad ht ⊢
      exact ⟨w, u, by ext z; simp [or_comm], hwS, huS, hwu, hbad_wu⟩
  rcases horient with ⟨a, b, hab_set, haS, hbS, hP7_ab, hT_ab⟩
  rcases p7_arc_transitive hP7_ab with ⟨σ, hσ_adj, hσ0, hσ1⟩
  let part' : Fin n → Fin 7 := fun z => σ.symm (part z)
  have hpa0 : part' a = 0 := by simp [part', ← hσ0]
  have hpb1 : part' b = 1 := by simp [part', ← hσ1]
  have hσ_symm : ∀ x y : Fin 7, P7.adj (σ.symm x) (σ.symm y) = P7.adj x y := fun x y => by
    have h := hσ_adj (σ.symm x) (σ.symm y); simp at h; exact h.symm
  have hrain' : Set.InjOn part' S := fun x hx y hy hxy => hrain hx hy (σ.symm.injective hxy)
  have himg_card : (S.image part').card = 6 := by rw [Finset.card_image_of_injOn hrain', hScard]
  have hcomp_card : (Finset.univ \ S.image part').card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, himg_card]
  rcases Finset.card_eq_one.mp hcomp_card with ⟨miss, hmiss⟩
  have hmiss_not : miss ∉ S.image part' := by
    have hm : miss ∈ Finset.univ \ S.image part' := by rw [hmiss]; simp
    exact (Finset.mem_sdiff.mp hm).2
  have hmiss_ne0 : miss ≠ 0 := fun h => hmiss_not (h ▸ hpa0 ▸ Finset.mem_image_of_mem part' haS)
  have hmiss_ne1 : miss ≠ 1 := fun h => hmiss_not (h ▸ hpb1 ▸ Finset.mem_image_of_mem part' hbS)
  have hS_img_eq : S.image part' = Finset.univ.erase miss := by
    ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hk hkm; exact hmiss_not (hkm ▸ hk)
    · intro hkm; by_contra hkn
      have : k ∈ Finset.univ \ S.image part' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkn⟩
      rw [hmiss] at this; exact hkm (Finset.mem_singleton.mp this)
  -- Enumerate the 6 parts as `pts : Fin 6 → Fin 7` starting with `0, 1`!
  let pts : Fin 6 → Fin 7 := ptsOfMiss miss
  have hpts_mem : ∀ i : Fin 6, pts i ∈ S.image part' := fun i => by
    rw [hS_img_eq]
    exact Finset.mem_erase.mpr ⟨ptsOfMiss_ne miss hmiss_ne0 hmiss_ne1 i, Finset.mem_univ _⟩
  have hpts_inj : Function.Injective pts := ptsOfMiss_inj miss hmiss_ne0 hmiss_ne1
  have hpts0 : pts 0 = 0 := ptsOfMiss_0 miss hmiss_ne0 hmiss_ne1
  have hpts1 : pts 1 = 1 := ptsOfMiss_1 miss hmiss_ne0 hmiss_ne1
  -- Pull back `pts i` to unique `v6 i ∈ S`!
  have hex : ∀ i : Fin 6, ∃ z ∈ S, part' z = pts i := fun i => Finset.mem_image.mp (hpts_mem i)
  let v6 : Fin 6 → Fin n := fun i => (hex i).choose
  have hv6_mem : ∀ i : Fin 6, v6 i ∈ S := fun i => (hex i).choose_spec.1
  have hv6_p : ∀ i : Fin 6, part' (v6 i) = pts i := fun i => (hex i).choose_spec.2
  have hv6_inj : Function.Injective v6 := fun i j hij => hpts_inj (by rw [← hv6_p i, ← hv6_p j, hij])
  have hv6_0 : v6 0 = a := hrain' (hv6_mem 0) haS (by rw [hv6_p 0, hpts0, hpa0])
  have hv6_1 : v6 1 = b := hrain' (hv6_mem 1) hbS (by rw [hv6_p 1, hpts1, hpb1])
  rcases hind with ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
  have hexπ : ∀ i : Fin 6, ∃ k : Fin 6, f k = v6 i := fun i => by
    have hm : v6 i ∈ Finset.univ.image f := by rw [hf_img]; exact hv6_mem i
    rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩; exact ⟨k, hk⟩
  let π : Fin 6 → Fin 6 := fun i => (hexπ i).choose
  have hπ_spec : ∀ i : Fin 6, f (π i) = v6 i := fun i => (hexπ i).choose_spec
  have hπ_inj : Function.Injective π := fun i j hij => hv6_inj (by rw [← hπ_spec i, ← hπ_spec j, hij])
  have hcompat : checkT6Compat pts (fun i j => i == 0 && j == 1) = true := by
    refine checkT6Compat_of_emb pts (fun i j => i == 0 && j == 1) π hπ_inj ?_
    intro i j hij hne_pts
    rw [hf_adj, hπ_spec i, hπ_spec j]
    by_cases h01 : i = 0 ∧ j = 1
    · rcases h01 with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hv6_0, hv6_1, hpts0, hpts1, hT_ab]
      exact (by decide : false = !(P7.adj 0 1))
    · have hb : (i == 0 && j == 1) = false := by
        cases hi : (i == 0) <;> cases hj : (j == 1) <;> simp at hi hj ⊢
        exact h01 ⟨hi, hj⟩
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hpart_ne : part (v6 i) ≠ part (v6 j) := fun h => hne_pts (by rw [← hv6_p i, ← hv6_p j]; simp [part', h])
      have hnot_uw : ¬ ({v6 i, v6 j} = ({u, w} : Finset (Fin n))) := by
        rw [← hab_set]; intro hset
        have hi_ab : v6 i ∈ ({a, b} : Finset (Fin n)) := by rw [← hset]; simp
        have hj_ab : v6 j ∈ ({a, b} : Finset (Fin n)) := by rw [← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi_ab hj_ab
        rcases hi_ab with h1 | h1 <;> rcases hj_ab with h2 | h2
        · exact hpart_ne (by rw [h1, h2])
        · exact h01 ⟨hv6_inj (h1.trans hv6_0.symm), hv6_inj (h2.trans hv6_1.symm)⟩
        · have hi1 : i = 1 := hv6_inj (h1.trans hv6_1.symm)
          have hj0 : j = 0 := hv6_inj (h2.trans hv6_0.symm)
          rw [hi1, hj0] at hij; simp at hij
        · exact hpart_ne (by rw [h1, h2])
      rw [honly (v6 i) (hv6_mem i) (v6 j) (hv6_mem j) hpart_ne hnot_uw, ← hv6_p i, ← hv6_p j]
      exact (hσ_symm (part (v6 i)) (part (v6 j))).symm
  -- Contradicts `ptsOfMiss_false`!
  rw [ptsOfMiss_false miss hmiss_ne0 hmiss_ne1] at hcompat
  exact Bool.false_ne_true hcompat

/-- **Single-Bad-Arc Non-Rainbow Zero**: A non-rainbow 6-subset `S` with EXACTLY ONE bad crossing
edge NEVER induces `T₆(P₇)`! (Pure 25-line proof from `T11_prime` and `T6P7_outdeg_bounds`!) -/
theorem simFlip_single_bad_arc_nonrainbow_zero {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7)
    {S : Finset (Fin n)} (hScard : S.card = 6) (hnotrain : ¬ Set.InjOn part S)
    {u w : Fin n} (huS : u ∈ S) (hwS : w ∈ S) (hp_ne : part u ≠ part w)
    (hbad : T.adj u w ≠ P7.adj (part u) (part w))
    (honly : ∀ x ∈ S, ∀ y ∈ S, part x ≠ part y → ¬ ({x, y} = ({u, w} : Finset (Fin n))) →
      T.adj x y = P7.adj (part x) (part y)) :
    ¬ T.Induces T6P7 S := by
  intro hind
  have huw : u ≠ w := fun h => hp_ne (by rw [h])
  -- Helper: any clean 5-subset `S \ {z}` (`z ∈ {u, w}`) induces `T₁₁`, hence by `clean5_T6_dichotomy` is either monochromatic or rainbow!
  have hdich : ∀ z ∈ S, (∀ x ∈ S.erase z, ∀ y ∈ S.erase z, part x ≠ part y → T.adj x y = P7.adj (part x) (part y)) →
      (∃ r : Fin 7, ∀ x ∈ S.erase z, part x = r) ∨ Set.InjOn part (S.erase z) := by
    intro z hzS hcl
    have hcard5 : (S.erase z).card = 5 := by rw [Finset.card_erase_of_mem hzS, hScard]
    have hT6' : T.Induces T6P7 (insert z (S.erase z)) := by rwa [Finset.insert_erase hzS]
    have hres := clean5_T6_dichotomy T (fun v => some (part v)) z (Finset.notMem_erase z S) hcard5
      (fun _ _ => rfl) (fun x hx y hy px py hpx hpy hne => by
        have hx' := Option.some.inj hpx; have hy' := Option.some.inj hpy
        subst hx'; subst hy'; exact hcl x hx y hy hne) hT6'
    rcases hres with ⟨r, hr⟩ | hr
    · left; exact ⟨r, fun x hx => Option.some.inj (hr x hx)⟩
    · right; intro x hx y hy hpeq
      by_contra hxy; exact hr x hx y hy hxy (congrArg some hpeq)
  have hcl_u : ∀ x ∈ S.erase u, ∀ y ∈ S.erase u, part x ≠ part y → T.adj x y = P7.adj (part x) (part y) := by
    intro x hx y hy hne
    refine honly x (Finset.erase_subset u S hx) y (Finset.erase_subset u S hy) hne ?_
    intro hset
    have hu_in : u ∈ ({x, y} : Finset (Fin n)) := by rw [hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
    rcases hu_in with rfl | rfl
    · exact (Finset.mem_erase.mp hx).1 rfl
    · exact (Finset.mem_erase.mp hy).1 rfl
  have hcl_w : ∀ x ∈ S.erase w, ∀ y ∈ S.erase w, part x ≠ part y → T.adj x y = P7.adj (part x) (part y) := by
    intro x hx y hy hne
    refine honly x (Finset.erase_subset w S hx) y (Finset.erase_subset w S hy) hne ?_
    intro hset
    have hw_in : w ∈ ({x, y} : Finset (Fin n)) := by rw [hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with rfl | rfl
    · exact (Finset.mem_erase.mp hx).1 rfl
    · exact (Finset.mem_erase.mp hy).1 rfl
  -- Case split on `S.erase u`: monochromatic vs rainbow!
  rcases hdich u huS hcl_u with ⟨r, hr⟩ | hrain_u
  · -- `S.erase u` is monochromatic in part `r = part w`!
    have hrew : part w = r := hr w (Finset.mem_erase.mpr ⟨Ne.symm huw, hwS⟩)
    -- Then `u` has 4 arcs to `S.erase u |>.erase w` matching `P7.adj (part u) r`, and 1 flipped arc to `w`!
    -- Hence `outdeg_S(u)` is `1` (if `P7.adj (part u) r = false`) or `4` (if `P7.adj (part u) r = true`),
    -- contradicting `T6P7_outdeg_bounds ∈ {2, 3}`!
    rcases hind with ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
    have humem : u ∈ Finset.univ.image f := by rw [hf_img]; exact huS
    rcases Finset.mem_image.mp humem with ⟨iu, _, hiu⟩
    let OutU := (S.erase u).filter (fun x => T.adj u x = true)
    have hOut_eq : OutU.card = (Finset.univ.filter (fun j : Fin 6 => T6P7.adj iu j = true)).card := by
      refine Finset.card_bij (fun x hx => (Finset.mem_image.mp (by
        rw [hf_img]; exact Finset.erase_subset u S (Finset.mem_filter.mp hx).1)).choose) ?_ ?_ ?_
      · intro x hx
        have hxS := Finset.erase_subset u S (Finset.mem_filter.mp hx).1
        have hxadj := (Finset.mem_filter.mp hx).2
        have hspec := (Finset.mem_image.mp (by rw [hf_img]; exact hxS)).choose_spec.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hf_adj iu _, hiu, hspec]; exact hxadj
      · intro x1 hx1 x2 hx2 heq
        have h1 := (Finset.mem_image.mp (by rw [hf_img]; exact Finset.erase_subset u S (Finset.mem_filter.mp hx1).1)).choose_spec.2
        have h2 := (Finset.mem_image.mp (by rw [hf_img]; exact Finset.erase_subset u S (Finset.mem_filter.mp hx2).1)).choose_spec.2
        rw [← h1, ← h2, heq]
      · intro j hj
        have hjadj := (Finset.mem_filter.mp hj).2
        have hjne : j ≠ iu := fun h => by rw [h, T6P7.irrefl] at hjadj; simp at hjadj
        have hfjS : f j ∈ S := by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ j)
        have hfjne : f j ≠ u := fun h => hjne (hf_inj (h.trans hiu.symm))
        have hfjadj : T.adj u (f j) = true := by rw [← hiu, ← hf_adj iu j]; exact hjadj
        refine ⟨f j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hfjne, hfjS⟩, hfjadj⟩, ?_⟩
        exact hf_inj ((Finset.mem_image.mp (by rw [hf_img]; exact hfjS)).choose_spec.2)
    have hbd := T6P7_outdeg_bounds iu
    rw [← hOut_eq] at hbd
    have hother_adj : ∀ x ∈ (S.erase u).erase w, T.adj u x = P7.adj (part u) (part w) := by
      intro x hx
      have hxu : x ∈ S.erase u := Finset.erase_subset w _ hx
      have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
      have hpx : part x = part w := (hr x hxu).trans hrew.symm
      rw [← hpx]
      refine honly u huS x (Finset.erase_subset u S hxu) (by rw [hpx]; exact hp_ne) ?_
      intro hset
      have hw_in : w ∈ ({u, x} : Finset (Fin n)) := by rw [hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with h1 | h2
      · exact huw h1.symm
      · exact hxw h2.symm
    have hcard4 : ((S.erase u).erase w).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huw, hwS⟩),
          Finset.card_erase_of_mem huS, hScard]
    cases hP : P7.adj (part u) (part w)
    · have hTw : T.adj u w = true := by cases h1 : T.adj u w <;> simp [h1, hP] at hbad ⊢
      have hOut_set : OutU = {w} := by
        ext x; simp only [OutU, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxu, hxadj⟩
          by_contra hxw
          have := hother_adj x (Finset.mem_erase.mpr ⟨hxw, hxu⟩)
          rw [hP] at this; rw [this] at hxadj; simp at hxadj
        · rintro rfl; exact ⟨Finset.mem_erase.mpr ⟨Ne.symm huw, hwS⟩, hTw⟩
      rw [hOut_set, Finset.card_singleton] at hbd; omega
    · have hTw : T.adj u w = false := by cases h1 : T.adj u w <;> simp [h1, hP] at hbad ⊢
      have hOut_set : OutU = (S.erase u).erase w := by
        ext x; simp only [OutU, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hxu, hxS⟩, hxadj⟩
          refine ⟨fun hxw => ?_, hxu, hxS⟩
          rw [hxw, hTw] at hxadj; simp at hxadj
        · rintro ⟨hxw, hxu, hxS⟩
          refine ⟨⟨hxu, hxS⟩, ?_⟩
          have := hother_adj x (Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr ⟨hxu, hxS⟩⟩)
          rwa [hP] at this
      rw [hOut_set, hcard4] at hbd; omega
  · -- `S.erase u` IS rainbow! Since `S` is NOT rainbow, `u` shares its part with some `u' ∈ S.erase u`!
    have hex_dup : ∃ u' ∈ S.erase u, part u' = part u := by
      by_contra hno; push_neg at hno
      apply hnotrain
      intro x hx y hy hpeq
      by_cases hxu : x = u
      · subst hxu
        by_cases hyu : y = x
        · exact hyu.symm
        · exact absurd hpeq.symm (hno y (Finset.mem_erase.mpr ⟨hyu, hy⟩))
      · by_cases hyu : y = u
        · subst hyu; exact absurd hpeq (hno x (Finset.mem_erase.mpr ⟨hxu, hx⟩))
        · exact hrain_u (Finset.mem_erase.mpr ⟨hxu, hx⟩) (Finset.mem_erase.mpr ⟨hyu, hy⟩) hpeq
    rcases hex_dup with ⟨u', hu'mem, hu'p⟩
    have hu'ne_u : u' ≠ u := (Finset.mem_erase.mp hu'mem).1
    have hu'ne_w : u' ≠ w := fun h => hp_ne (by rw [← hu'p, h])
    -- Now apply `hdich w` to `S.erase w`! Since `{u, u'} ⊆ S.erase w` have the same part, `S.erase w` is NOT rainbow!
    rcases hdich w hwS hcl_w with ⟨r, hr⟩ | hrain_w
    · -- `S.erase w` is monochromatic (5 vertices in part `r`), so `(S.erase u).erase w` has 4 vertices in part `r`,
      -- contradicting `hrain_u`!
      have hcard4 : ((S.erase u).erase w).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huw, hwS⟩),
            Finset.card_erase_of_mem huS, hScard]
      have h2 : 1 < ((S.erase u).erase w).card := by omega
      rcases Finset.one_lt_card.mp h2 with ⟨a, ha, b, hb, hab⟩
      have ha_u := Finset.erase_subset w _ ha
      have hb_u := Finset.erase_subset w _ hb
      have ha_w : a ∈ S.erase w := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, Finset.erase_subset u S ha_u⟩
      have hb_w : b ∈ S.erase w := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, Finset.erase_subset u S hb_u⟩
      exact hab (hrain_u ha_u hb_u ((hr a ha_w).trans (hr b hb_w).symm))
    · exact hu'ne_u (hrain_w (Finset.mem_erase.mpr ⟨hu'ne_w, Finset.erase_subset u S hu'mem⟩)
        (Finset.mem_erase.mpr ⟨huw, huS⟩) hu'p)

/-! ### 4. Pure-Kernel `P₃` (`≤ 2`) and `K₃` (`≤ 4`) Multiset Weights -/

private def sortedTriples7SF : List (Fin 7 × Fin 7 × Fin 7) :=
  (List.finRange 7).flatMap fun p1 =>
    ((List.finRange 7).filter (fun p2 => p1.val ≤ p2.val)).flatMap fun p2 =>
      ((List.finRange 7).filter (fun p3 => p2.val ≤ p3.val)).map fun p3 => (p1, p2, p3)

private lemma sortedTriples7SF_nodup : sortedTriples7SF.Nodup := by
  decide +kernel

private def sum3Weight (pred : Fin 7 → Fin 7 → Fin 7 → Bool) : Nat :=
  ((List.finRange 7).flatMap fun p1 =>
    ((List.finRange 7).filter (fun p2 => p1.val ≤ p2.val)).flatMap fun p2 =>
      ((List.finRange 7).filter (fun p3 => p2.val ≤ p3.val)).map fun p3 =>
        if pred p1 p2 p3 then multisetWeight6 p1 p2 p3 else 0).sum

/-- Exact `P₃` Case A weight (center in part `0`, bad neighbors in parts `1` and `pw ≠ 0`): `≤ 12 / 6 = 2`! -/
private theorem p3_caseA_weight_ok :
    ((List.finRange 7).filter (fun pw => pw != 0)).all (fun pw =>
      decide (sum3Weight (fun p1 p2 p3 =>
        checkT6Compat ![0, 1, pw, p1, p2, p3]
          (fun i j => (i == 0 && j == 1) || (i == 0 && j == 2))) ≤ 12)) = true := by
  decide +kernel

/-- Exact `P₃` Case B weight (center in part `1`, bad neighbors in parts `0` and `pw ≠ 1`): `≤ 12 / 6 = 2`! -/
private theorem p3_caseB_weight_ok :
    ((List.finRange 7).filter (fun pw => pw != 1)).all (fun pw =>
      decide (sum3Weight (fun p1 p2 p3 =>
        checkT6Compat ![0, 1, pw, p1, p2, p3]
          (fun i j => (i == 0 && j == 1) || (i == 1 && j == 2))) ≤ 12)) = true := by
  decide +kernel

/-- Exact `K₃` weight (bad triangle on parts `0, 1, pw` with `pw ∉ {0, 1}`): `≤ 24 / 6 = 4`! -/
private theorem k3_weight_ok :
    ((List.finRange 7).filter (fun pw => pw != 0 && pw != 1)).all (fun pw =>
      decide (sum3Weight (fun p1 p2 p3 =>
        checkT6Compat ![0, 1, pw, p1, p2, p3]
          (fun i j => (i == 0 && j == 1) || (i == 0 && j == 2) || (i == 1 && j == 2))) ≤ 24)) = true := by
  decide +kernel

/-- Generic helper converting a `sum3Weight pred ≤ W` bound into a `6 * card ≤ W * M^3` bound
on 3-subsets `T3` disjoint from `{a, b, c}` completing a `T₆(P₇)` 6-subset `{a, b, c} ∪ T3`
whose ONLY bad crossing arcs among the 6 vertices are specified by `isFlip` on `{0, 1, 2}`! -/
private lemma card_triple_completions_le {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) (M : ℕ)
    (hM : ∀ r : Fin 7, (Finset.univ.filter (fun z : Fin n => part z = r)).card ≤ M)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP7_ab : P7.adj (part a) (part b) = true)
    (isFlip : Fin 6 → Fin 6 → Bool) (W : ℕ)
    (hflip_gt3 : ∀ i j : Fin 6, i.val < j.val → 3 ≤ j.val → isFlip i j = false)
    (hflip_spec : ∀ σ : Equiv.Perm (Fin 7), σ 0 = part a → σ 1 = part b →
      sum3Weight (fun p1 p2 p3 =>
        checkT6Compat ![0, 1, σ.symm (part c), p1, p2, p3] isFlip) ≤ W)
    {F : Finset (Finset (Fin n))}
    (hF : ∀ T3 ∈ F, T3.card = 3 ∧ a ∉ T3 ∧ b ∉ T3 ∧ c ∉ T3 ∧
      T.Induces T6P7 (insert a (insert b (insert c T3))) ∧
      (∀ x ∈ insert a (insert b (insert c T3)), ∀ y ∈ insert a (insert b (insert c T3)),
        part x ≠ part y →
        let idx (z : Fin n) : Option (Fin 3) :=
          if z = a then some 0 else if z = b then some 1 else if z = c then some 2 else none
        let wantFlip : Bool :=
          match idx x, idx y with
          | some i, some j => isFlip ⟨min i.val j.val, by omega⟩ ⟨max i.val j.val, by omega⟩
          | _, _ => false
        T.adj x y = if wantFlip then !(P7.adj (part x) (part y)) else P7.adj (part x) (part y))) :
    6 * F.card ≤ W * M ^ 3 := by
  rcases p7_arc_transitive hP7_ab with ⟨σ, hσ_adj, hσ0, hσ1⟩
  let part' : Fin n → Fin 7 := fun z => σ.symm (part z)
  have hM' : ∀ r : Fin 7, (Finset.univ.filter (fun z : Fin n => part' z = r)).card ≤ M := fun r => by
    have heq : Finset.univ.filter (fun z : Fin n => part' z = r) =
        Finset.univ.filter (fun z : Fin n => part z = σ r) := by
      ext z; simp [part', Equiv.symm_apply_eq]
    rw [heq]; exact hM (σ r)
  have hpa0 : part' a = 0 := by simp [part', ← hσ0]
  have hpb1 : part' b = 1 := by simp [part', ← hσ1]
  have hσ_symm : ∀ x y : Fin 7, P7.adj (σ.symm x) (σ.symm y) = P7.adj x y := fun x y => by
    have h := hσ_adj (σ.symm x) (σ.symm y); simp at h; exact h.symm
  let pred : Fin 7 → Fin 7 → Fin 7 → Bool := fun p1 p2 p3 =>
    checkT6Compat ![0, 1, part' c, p1, p2, p3] isFlip
  let Bucket (t : Fin 7 × Fin 7 × Fin 7) : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 3).filter fun T3 =>
      ∃ x1 x2 x3 : Fin n, T3 = {x1, x2, x3} ∧ part' x1 = t.1 ∧ part' x2 = t.2.1 ∧ part' x3 = t.2.2
  have hsub : F ⊆ (sortedTriples7SF.filter (fun t => pred t.1 t.2.1 t.2.2)).toFinset.biUnion Bucket := by
    intro T3 hT3
    rcases hF T3 hT3 with ⟨hTcard, hanot, hbnot, hcnot, hind, hclean⟩
    rcases exists_sorted_triple_parts part' hTcard with ⟨x1, x2, x3, hTeq, h12, h23⟩
    have hx_dist : x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 := by
      rw [hTeq] at hTcard
      refine ⟨?_, ?_, ?_⟩
      · intro h; subst h
        have : ({x1, x1, x3} : Finset (Fin n)).card ≤ 2 := by
          calc _ = ({x1, x3} : Finset (Fin n)).card := by congr 1; ext z; simp
            _ ≤ 2 := Finset.card_le_two
        omega
      · intro h; subst h
        have : ({x1, x2, x1} : Finset (Fin n)).card ≤ 2 := by
          calc _ = ({x1, x2} : Finset (Fin n)).card := by congr 1; ext z; simp; tauto
            _ ≤ 2 := Finset.card_le_two
        omega
      · intro h; subst h
        have : ({x1, x2, x2} : Finset (Fin n)).card ≤ 2 := by
          calc _ = ({x1, x2} : Finset (Fin n)).card := by congr 1; ext z; simp
            _ ≤ 2 := Finset.card_le_two
        omega
    let v6 : Fin 6 → Fin n := ![a, b, c, x1, x2, x3]
    have hv6_mem : ∀ i : Fin 6, v6 i ∈ insert a (insert b (insert c T3)) := fun i => by
      fin_cases i <;> simp [v6, hTeq]
    have hv6_inj : Function.Injective v6 := by
      intro i j hij
      have hx1 : x1 ∈ T3 := by rw [hTeq]; simp
      have hx2 : x2 ∈ T3 := by rw [hTeq]; simp
      have hx3 : x3 ∈ T3 := by rw [hTeq]; simp
      fin_cases i <;> fin_cases j <;> simp [v6] at hij ⊢
      · exact absurd hij hab
      · exact absurd hij hac
      · exact absurd (hij ▸ hx1) hanot
      · exact absurd (hij ▸ hx2) hanot
      · exact absurd (hij ▸ hx3) hanot
      · exact absurd hij.symm hab
      · exact absurd hij hbc
      · exact absurd (hij ▸ hx1) hbnot
      · exact absurd (hij ▸ hx2) hbnot
      · exact absurd (hij ▸ hx3) hbnot
      · exact absurd hij.symm hac
      · exact absurd hij.symm hbc
      · exact absurd (hij ▸ hx1) hcnot
      · exact absurd (hij ▸ hx2) hcnot
      · exact absurd (hij ▸ hx3) hcnot
      · exact absurd (hij.symm ▸ hx1) hanot
      · exact absurd (hij.symm ▸ hx1) hbnot
      · exact absurd (hij.symm ▸ hx1) hcnot
      · exact absurd hij hx_dist.1
      · exact absurd hij hx_dist.2.1
      · exact absurd (hij.symm ▸ hx2) hanot
      · exact absurd (hij.symm ▸ hx2) hbnot
      · exact absurd (hij.symm ▸ hx2) hcnot
      · exact absurd hij.symm hx_dist.1
      · exact absurd hij hx_dist.2.2
      · exact absurd (hij.symm ▸ hx3) hanot
      · exact absurd (hij.symm ▸ hx3) hbnot
      · exact absurd (hij.symm ▸ hx3) hcnot
      · exact absurd hij.symm hx_dist.2.1
      · exact absurd hij.symm hx_dist.2.2
    rcases hind with ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
    have hexπ : ∀ i : Fin 6, ∃ k : Fin 6, f k = v6 i := fun i => by
      have hm : v6 i ∈ Finset.univ.image f := by rw [hf_img]; exact hv6_mem i
      rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩; exact ⟨k, hk⟩
    let π : Fin 6 → Fin 6 := fun i => (hexπ i).choose
    have hπ_spec : ∀ i : Fin 6, f (π i) = v6 i := fun i => (hexπ i).choose_spec
    have hπ_inj : Function.Injective π := fun i j hij => hv6_inj (by rw [← hπ_spec i, ← hπ_spec j, hij])
    have hcompat : pred (part' x1) (part' x2) (part' x3) = true := by
      refine checkT6Compat_of_emb ![0, 1, part' c, part' x1, part' x2, part' x3] isFlip π hπ_inj ?_
      intro i j hij hne_p
      have hp_eq : ∀ k : Fin 6, part' (v6 k) = (![0, 1, part' c, part' x1, part' x2, part' x3] : Fin 6 → Fin 7) k := fun k => by
        fin_cases k <;> simp [v6, hpa0, hpb1]
      have hpart_ne : part (v6 i) ≠ part (v6 j) := fun h => hne_p (by rw [← hp_eq i, ← hp_eq j]; simp [part', h])
      rw [hf_adj, hπ_spec i, hπ_spec j]
      have hcl := hclean (v6 i) (hv6_mem i) (v6 j) (hv6_mem j) hpart_ne
      have hidx : ∀ k : Fin 6,
          (if v6 k = a then some (0 : Fin 3) else if v6 k = b then some 1 else if v6 k = c then some 2 else none) =
          if hk : k.val < 3 then some ⟨k.val, hk⟩ else none := by
        intro k
        have h0 : v6 0 = a := rfl; have h1 : v6 1 = b := rfl; have h2 : v6 2 = c := rfl
        have hk0 : v6 k = a ↔ k = 0 := ⟨fun h => hv6_inj (h.trans h0.symm), fun h => h ▸ h0⟩
        have hk1 : v6 k = b ↔ k = 1 := ⟨fun h => hv6_inj (h.trans h1.symm), fun h => h ▸ h1⟩
        have hk2 : v6 k = c ↔ k = 2 := ⟨fun h => hv6_inj (h.trans h2.symm), fun h => h ▸ h2⟩
        simp only [hk0, hk1, hk2]
        fin_cases k <;> rfl
      have hwf : (match (if v6 i = a then some (0 : Fin 3) else if v6 i = b then some 1 else if v6 i = c then some 2 else none),
                        (if v6 j = a then some (0 : Fin 3) else if v6 j = b then some 1 else if v6 j = c then some 2 else none) with
                  | some a', some b' => isFlip ⟨min a'.val b'.val, by omega⟩ ⟨max a'.val b'.val, by omega⟩
                  | _, _ => false) = isFlip i j := by
        rw [hidx i, hidx j]
        by_cases hj3 : j.val < 3
        · have hi3 : i.val < 3 := by omega
          simp only [hi3, hj3, ↓reduceDIte]
          have hmin : (⟨min i.val j.val, by omega⟩ : Fin 6) = i := Fin.ext (Nat.min_eq_left (le_of_lt hij))
          have hmax : (⟨max i.val j.val, by omega⟩ : Fin 6) = j := Fin.ext (Nat.max_eq_right (le_of_lt hij))
          rw [hmin, hmax]
        · simp only [hj3, ↓reduceDIte]
          split_ifs
          · exact (hflip_gt3 i j hij (by omega)).symm
          · exact (hflip_gt3 i j hij (by omega)).symm
      dsimp only at hcl
      rw [hwf] at hcl
      rw [hcl, ← hp_eq i, ← hp_eq j, hσ_symm]
    refine Finset.mem_biUnion.mpr ⟨(part' x1, part' x2, part' x3), ?_, ?_⟩
    · rw [List.mem_toFinset, List.mem_filter]
      refine ⟨?_, hcompat⟩
      simp only [sortedTriples7SF, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨part' x1, part' x2, h12, part' x3, h23, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, x1, x2, x3, hTeq, rfl, rfl, rfl⟩
  have hcard_le : 6 * F.card ≤
      ∑ t ∈ (sortedTriples7SF.filter (fun t => pred t.1 t.2.1 t.2.2)).toFinset, multisetWeight6 t.1 t.2.1 t.2.2 * M ^ 3 := by
    calc 6 * F.card
        ≤ 6 * ((sortedTriples7SF.filter (fun t => pred t.1 t.2.1 t.2.2)).toFinset.biUnion Bucket).card :=
          Nat.mul_le_mul_left 6 (Finset.card_le_card hsub)
      _ ≤ 6 * ∑ t ∈ (sortedTriples7SF.filter (fun t => pred t.1 t.2.1 t.2.2)).toFinset, (Bucket t).card :=
          Nat.mul_le_mul_left 6 Finset.card_biUnion_le
      _ = ∑ t ∈ (sortedTriples7SF.filter (fun t => pred t.1 t.2.1 t.2.2)).toFinset, 6 * (Bucket t).card := by rw [Finset.mul_sum]
      _ ≤ ∑ t ∈ (sortedTriples7SF.filter (fun t => pred t.1 t.2.1 t.2.2)).toFinset, multisetWeight6 t.1 t.2.1 t.2.2 * M ^ 3 := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [List.mem_toFinset, List.mem_filter] at ht
          have htT := ht.1
          simp only [sortedTriples7SF, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq] at htT
          rcases htT with ⟨p1, p2, h12, p3, h23, rfl⟩
          exact card_triples_of_sorted_parts_le part' M hM' p1 p2 p3 h12 h23
  rw [← Finset.sum_mul] at hcard_le
  have hsum_eq : (∑ t ∈ (sortedTriples7SF.filter (fun t => pred t.1 t.2.1 t.2.2)).toFinset, multisetWeight6 t.1 t.2.1 t.2.2) =
      sum3Weight pred := by
    rw [List.sum_toFinset _ (sortedTriples7SF_nodup.filter _)]
    have hfilt : ∀ (l : List (Fin 7 × Fin 7 × Fin 7)),
        ((l.filter (fun t => pred t.1 t.2.1 t.2.2)).map (fun t => multisetWeight6 t.1 t.2.1 t.2.2)).sum =
        (l.map (fun t => if pred t.1 t.2.1 t.2.2 then multisetWeight6 t.1 t.2.1 t.2.2 else 0)).sum := by
      intro l; induction l with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases h : pred hd.1 hd.2.1 hd.2.2 <;> simp [h, ih]
    rw [hfilt sortedTriples7SF]
    simp only [sortedTriples7SF, sum3Weight, List.map_flatMap, List.map_map, Function.comp_def]
  rw [hsum_eq] at hcard_le
  exact le_trans hcard_le (Nat.mul_le_mul_right (M ^ 3) (hflip_spec σ hσ0 hσ1))

/-! ### 5. `k ≥ 2` Graph Dichotomy on 6 Vertices -/

/-- Any set `E_S` of `≥ 2` unordered edges (`e.1 < e.2`) satisfies one of four cases:
(1) contains two vertex-disjoint edges,
(2) contains a 3-star (`∃ u, deg(u) ≥ 3`),
(3) is an exact `P₃` (`|E_S| = 2`, two edges sharing a vertex `u`), or
(4) is an exact `K₃` (`|E_S| = 3`, a triangle `{u, v, w}`). -/
lemma graph_ge2_edges_dichotomy {n : ℕ} (ES : Finset (Fin n × Fin n))
    (hElt : ∀ e ∈ ES, e.1.val < e.2.val) (hcard : 2 ≤ ES.card) :
    (∃ e1 ∈ ES, ∃ e2 ∈ ES, e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2) ∨
    (∃ u : Fin n, 3 ≤ (ES.filter (fun e => e.1 = u ∨ e.2 = u)).card) ∨
    (∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (∃ e1 ∈ ES, ({e1.1, e1.2} : Finset (Fin n)) = {u, v}) ∧
      (∃ e2 ∈ ES, ({e2.1, e2.2} : Finset (Fin n)) = {u, w}) ∧
      ∀ e ∈ ES, ({e.1, e.2} : Finset (Fin n)) = {u, v} ∨ ({e.1, e.2} : Finset (Fin n)) = {u, w}) ∨
    (∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (∃ e1 ∈ ES, ({e1.1, e1.2} : Finset (Fin n)) = {u, v}) ∧
      (∃ e2 ∈ ES, ({e2.1, e2.2} : Finset (Fin n)) = {u, w}) ∧
      (∃ e3 ∈ ES, ({e3.1, e3.2} : Finset (Fin n)) = {v, w}) ∧
      ∀ e ∈ ES, ({e.1, e.2} : Finset (Fin n)) = {u, v} ∨ ({e.1, e.2} : Finset (Fin n)) = {u, w} ∨ ({e.1, e.2} : Finset (Fin n)) = {v, w}) := by
  by_cases hdisj : ∃ e1 ∈ ES, ∃ e2 ∈ ES, e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2
  · exact Or.inl hdisj
  by_cases hstar : ∃ u : Fin n, 3 ≤ (ES.filter (fun e => e.1 = u ∨ e.2 = u)).card
  · exact Or.inr (Or.inl hstar)
  push_neg at hstar
  -- Every two edges share a vertex, and every vertex has degree ≤ 2!
  have hlt1 : 1 < ES.card := by omega
  rcases Finset.one_lt_card.mp hlt1 with ⟨e1, he1, e2, he2, hne12⟩
  have h1lt := hElt e1 he1; have h2lt := hElt e2 he2
  -- Extract shared vertex `u` and distinct other endpoints `v, w`!
  have hshare : ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      ({e1.1, e1.2} : Finset (Fin n)) = {u, v} ∧ ({e2.1, e2.2} : Finset (Fin n)) = {u, w} := by
    have hor : e1.1 = e2.1 ∨ e1.1 = e2.2 ∨ e1.2 = e2.1 ∨ e1.2 = e2.2 := by
      by_contra h; push_neg at h; exact hdisj ⟨e1, he1, e2, he2, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    have h1ne : e1.1 ≠ e1.2 := fun h => by rw [h] at h1lt; omega
    have h2ne : e2.1 ≠ e2.2 := fun h => by rw [h] at h2lt; omega
    rcases hor with h | h | h | h
    · refine ⟨e1.1, e1.2, e2.2, h1ne, h ▸ h2ne, fun hvw => hne12 (Prod.ext h hvw), rfl, by rw [h]⟩
    · refine ⟨e1.1, e1.2, e2.1, h1ne, fun heq => h2ne (heq.symm.trans h), fun hvw => by rw [h, hvw] at h1lt; omega, rfl, by rw [h, Finset.pair_comm]⟩
    · refine ⟨e1.2, e1.1, e2.2, Ne.symm h1ne, h ▸ h2ne, fun hvw => by rw [← hvw, ← h] at h2lt; omega, Finset.pair_comm _ _, by rw [h]⟩
    · refine ⟨e1.2, e1.1, e2.1, Ne.symm h1ne, fun heq => h2ne (heq.symm.trans h), fun hvw => hne12 (Prod.ext hvw h), Finset.pair_comm _ _, by rw [h, Finset.pair_comm]⟩
  rcases hshare with ⟨u, v, w, huv, huw, hvw, he1_set, he2_set⟩
  -- Helper: two edges in `ES` with the same unordered pair are equal (since `e.1 < e.2`)!
  have heq_of_pair : ∀ x ∈ ES, ∀ y ∈ ES, ({x.1, x.2} : Finset (Fin n)) = {y.1, y.2} → x = y := by
    intro x hx y hy hp
    have hxlt := hElt x hx; have hylt := hElt y hy
    have h1 : x.1 ∈ ({y.1, y.2} : Finset (Fin n)) := by rw [← hp]; simp
    have h2 : x.2 ∈ ({y.1, y.2} : Finset (Fin n)) := by rw [← hp]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2] at hxlt; omega
    · exact Prod.ext h1 h2
    · rw [h1, h2] at hxlt; omega
    · rw [h1, h2] at hxlt; omega
  have hmem_pair : ∀ e : Fin n × Fin n, ∀ a : Fin n, (e.1 = a ∨ e.2 = a) ↔ a ∈ ({e.1, e.2} : Finset (Fin n)) := by
    intro e a; simp [eq_comm]
  by_cases hother : ∃ e3 ∈ ES, e3 ≠ e1 ∧ e3 ≠ e2
  · rcases hother with ⟨e3, he3, h31, h32⟩
    have h3lt := hElt e3 he3
    -- `e3` cannot contain `u` (else `deg(u) ≥ 3`!)
    have hu_not3 : u ∉ ({e3.1, e3.2} : Finset (Fin n)) := by
      intro hu3
      have hsub3 : ({e1, e2, e3} : Finset (Fin n × Fin n)) ⊆ ES.filter (fun e => e.1 = u ∨ e.2 = u) := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with h | h | h
        · rw [h]; exact Finset.mem_filter.mpr ⟨he1, (hmem_pair e1 u).mpr (by rw [he1_set]; simp)⟩
        · rw [h]; exact Finset.mem_filter.mpr ⟨he2, (hmem_pair e2 u).mpr (by rw [he2_set]; simp)⟩
        · rw [h]; exact Finset.mem_filter.mpr ⟨he3, (hmem_pair e3 u).mpr hu3⟩
      have hc3 : ({e1, e2, e3} : Finset (Fin n × Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne12, h31.symm]), Finset.card_pair h32.symm]
      have hle := Finset.card_le_card hsub3
      rw [hc3] at hle; have := hstar u; omega
    -- `e3` must intersect `e1 = {u, v}` and `e2 = {u, w}`, so `v ∈ e3` and `w ∈ e3`, hence `e3 = {v, w}`!
    have hv3 : v ∈ ({e3.1, e3.2} : Finset (Fin n)) := by
      have hor : e1.1 = e3.1 ∨ e1.1 = e3.2 ∨ e1.2 = e3.1 ∨ e1.2 = e3.2 := by
        by_contra h; push_neg at h; exact hdisj ⟨e1, he1, e3, he3, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
      have h1in : e1.1 ∈ ({u, v} : Finset (Fin n)) := by rw [← he1_set]; simp
      have h2in : e1.2 ∈ ({u, v} : Finset (Fin n)) := by rw [← he1_set]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1in h2in ⊢
      rcases hor with h | h | h | h
      · rcases h1in with hu | hv
        · exact absurd (by rw [← hu, h]; simp) hu_not3
        · left; exact hv.symm.trans h
      · rcases h1in with hu | hv
        · exact absurd (by rw [← hu, h]; simp) hu_not3
        · right; exact hv.symm.trans h
      · rcases h2in with hu | hv
        · exact absurd (by rw [← hu, h]; simp) hu_not3
        · left; exact hv.symm.trans h
      · rcases h2in with hu | hv
        · exact absurd (by rw [← hu, h]; simp) hu_not3
        · right; exact hv.symm.trans h
    have hw3 : w ∈ ({e3.1, e3.2} : Finset (Fin n)) := by
      have hor : e2.1 = e3.1 ∨ e2.1 = e3.2 ∨ e2.2 = e3.1 ∨ e2.2 = e3.2 := by
        by_contra h; push_neg at h; exact hdisj ⟨e2, he2, e3, he3, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
      have h1in : e2.1 ∈ ({u, w} : Finset (Fin n)) := by rw [← he2_set]; simp
      have h2in : e2.2 ∈ ({u, w} : Finset (Fin n)) := by rw [← he2_set]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1in h2in ⊢
      rcases hor with h | h | h | h
      · rcases h1in with hu | hw
        · exact absurd (by rw [← hu, h]; simp) hu_not3
        · left; exact hw.symm.trans h
      · rcases h1in with hu | hw
        · exact absurd (by rw [← hu, h]; simp) hu_not3
        · right; exact hw.symm.trans h
      · rcases h2in with hu | hw
        · exact absurd (by rw [← hu, h]; simp) hu_not3
        · left; exact hw.symm.trans h
      · rcases h2in with hu | hw
        · exact absurd (by rw [← hu, h]; simp) hu_not3
        · right; exact hw.symm.trans h
    have he3_set : ({e3.1, e3.2} : Finset (Fin n)) = {v, w} := by
      have h3ne : e3.1 ≠ e3.2 := fun h => by rw [h] at h3lt; omega
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      · rw [Finset.card_pair h3ne, Finset.card_pair hvw]
    right; right; right
    refine ⟨u, v, w, huv, huw, hvw, ⟨e1, he1, he1_set⟩, ⟨e2, he2, he2_set⟩, ⟨e3, he3, he3_set⟩, fun e he => ?_⟩
    by_cases h1 : e = e1; · left; rw [h1, he1_set]
    by_cases h2 : e = e2; · right; left; rw [h2, he2_set]
    by_cases h3 : e = e3; · right; right; rw [h3, he3_set]
    exfalso
    have hor : e1.1 = e.1 ∨ e1.1 = e.2 ∨ e1.2 = e.1 ∨ e1.2 = e.2 := by
      by_contra h; push_neg at h; exact hdisj ⟨e1, he1, e, he, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    have huv_in : u ∈ ({e.1, e.2} : Finset (Fin n)) ∨ v ∈ ({e.1, e.2} : Finset (Fin n)) := by
      have h1in : e1.1 ∈ ({u, v} : Finset (Fin n)) := by rw [← he1_set]; simp
      have h2in : e1.2 ∈ ({u, v} : Finset (Fin n)) := by rw [← he1_set]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1in h2in ⊢
      rcases hor with h | h | h | h
      · rcases h1in with a | a <;> [left; right] <;> [left; left] <;> exact a.symm.trans h
      · rcases h1in with a | a <;> [left; right] <;> [right; right] <;> exact a.symm.trans h
      · rcases h2in with a | a <;> [left; right] <;> [left; left] <;> exact a.symm.trans h
      · rcases h2in with a | a <;> [left; right] <;> [right; right] <;> exact a.symm.trans h
    rcases huv_in with hu_e | hv_e
    · have hsub3 : ({e1, e2, e} : Finset (Fin n × Fin n)) ⊆ ES.filter (fun x => x.1 = u ∨ x.2 = u) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h]; exact Finset.mem_filter.mpr ⟨he1, (hmem_pair e1 u).mpr (by rw [he1_set]; simp)⟩
        · rw [h]; exact Finset.mem_filter.mpr ⟨he2, (hmem_pair e2 u).mpr (by rw [he2_set]; simp)⟩
        · rw [h]; exact Finset.mem_filter.mpr ⟨he, (hmem_pair e u).mpr hu_e⟩
      have hc3 : ({e1, e2, e} : Finset (Fin n × Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne12, Ne.symm h1]), Finset.card_pair (Ne.symm h2)]
      have hle := Finset.card_le_card hsub3; rw [hc3] at hle; have := hstar u; omega
    · have hsub3 : ({e1, e3, e} : Finset (Fin n × Fin n)) ⊆ ES.filter (fun x => x.1 = v ∨ x.2 = v) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h]; exact Finset.mem_filter.mpr ⟨he1, (hmem_pair e1 v).mpr (by rw [he1_set]; simp)⟩
        · rw [h]; exact Finset.mem_filter.mpr ⟨he3, (hmem_pair e3 v).mpr (by rw [he3_set]; simp)⟩
        · rw [h]; exact Finset.mem_filter.mpr ⟨he, (hmem_pair e v).mpr hv_e⟩
      have hc3 : ({e1, e3, e} : Finset (Fin n × Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm h31, Ne.symm h1]), Finset.card_pair (Ne.symm h3)]
      have hle := Finset.card_le_card hsub3; rw [hc3] at hle; have := hstar v; omega
  · push_neg at hother
    right; right; left
    refine ⟨u, v, w, huv, huw, hvw, ⟨e1, he1, he1_set⟩, ⟨e2, he2, he2_set⟩, fun e he => ?_⟩
    by_cases h1 : e = e1
    · left; rw [h1, he1_set]
    · right; rw [hother e he h1, he2_set]

/-! ### 6. Main Stage-B Simultaneous-Flip Closure Theorem -/

set_option maxHeartbeats 1600000 in
/-- **Stage-B Simultaneous-Flip Strict Increase Theorem**:
If `part : Fin n → Fin 7` has at least one bad crossing arc (`(badEdges T part).card > 0`),
part balance `∑ (w_i - 1/7)^2 ≤ (1/80)^2`, bad density `2 * |badEdges| / n^2 ≤ 1/2000`,
and max per-vertex bad degree `≤ (1/60) * n`, then simultaneously flipping all bad crossing
arcs strictly increases `countT6`! -/
theorem simFlip_countT6_strict_increase {n : ℕ} (hn : 1 ≤ n) (T : Tournament n)
    (part : Fin n → Fin 7)
    (hEpos : 0 < (badEdges T part).card)
    (hbal : ∑ r : Fin 7, (((partFiber part r).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ (1 / 80 : ℝ) ^ 2)
    (hea : (2 * (badEdges T part).card : ℝ) ≤ (1 / 2000 : ℝ) * (n : ℝ) ^ 2)
    (hdmax : ∀ u : Fin n, ((badNeighOf T part u).card : ℝ) ≤ (1 / 60 : ℝ) * (n : ℝ)) :
    countT6 T < countT6 (cleanBlowupOf T part) := by
  classical
  let C := cleanBlowupOf T part
  let E := badEdges T part
  let P6 := (Finset.univ : Finset (Fin n)).powersetCard 6
  let V (r : Fin 7) : Finset (Fin n) := partFiber part r
  let E_in (S : Finset (Fin n)) : Finset (Fin n × Fin n) := E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hE_posR : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hEpos
  have hw_bounds : ∀ r : Fin 7,
      (73 / 560 : ℝ) * (n : ℝ) ≤ ((V r).card : ℝ) ∧ ((V r).card : ℝ) ≤ (87 / 560 : ℝ) * (n : ℝ) := by
    intro r
    have hsq : (((V r).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
      le_trans (Finset.single_le_sum (fun i _ => sq_nonneg (((partFiber part i).card : ℝ) / (n : ℝ) - 1 / 7)) (Finset.mem_univ r)) hbal
    have habs : - (1 / 80 : ℝ) ≤ ((V r).card : ℝ) / (n : ℝ) - 1 / 7 ∧
        ((V r).card : ℝ) / (n : ℝ) - 1 / 7 ≤ (1 / 80 : ℝ) := by
      constructor <;> nlinarith [sq_nonneg (((V r).card : ℝ) / (n : ℝ) - 1 / 7 + 1 / 80),
                                 sq_nonneg (((V r).card : ℝ) / (n : ℝ) - 1 / 7 - 1 / 80)]
    have hmul : (((V r).card : ℝ) / (n : ℝ)) * (n : ℝ) = ((V r).card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hn_pos)
    constructor <;> nlinarith
  let M : ℕ := (Finset.univ : Finset (Fin 7)).sup (fun r => (V r).card)
  have hM_ge : ∀ r : Fin 7, (V r).card ≤ M := fun r => Finset.le_sup (f := fun r => (V r).card) (Finset.mem_univ r)
  have hM_leR : (M : ℝ) ≤ (87 / 560 : ℝ) * (n : ℝ) := by
    have hne : (Finset.univ : Finset (Fin 7)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    rcases Finset.exists_mem_eq_sup Finset.univ hne (fun r => (V r).card) with ⟨r, _, hr⟩
    dsimp only [M]; rw [hr]; exact (hw_bounds r).2
  let Dmax : ℕ := (Finset.univ : Finset (Fin n)).sup (fun u => (badNeighOf T part u).card)
  have hDmax_ge : ∀ u : Fin n, (badNeighOf T part u).card ≤ Dmax := fun u =>
    Finset.le_sup (f := fun u => (badNeighOf T part u).card) (Finset.mem_univ u)
  have hDmax_leR : (Dmax : ℝ) ≤ (1 / 60 : ℝ) * (n : ℝ) := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    rcases Finset.exists_mem_eq_sup Finset.univ hne (fun u => (badNeighOf T part u).card) with ⟨u, _, hu⟩
    dsimp only [Dmax]; rw [hu]; exact hdmax u
  let A_C := P6.filter fun S => C.Induces T6P7 S
  let A_T := P6.filter fun S => T.Induces T6P7 S
  have hk0_eq : (A_C.filter fun S => (E_in S).card = 0) = (A_T.filter fun S => (E_in S).card = 0) := by
    ext S; simp only [A_C, A_T, Finset.mem_filter]
    have hcleanS : (E_in S).card = 0 → ∀ x ∈ S, ∀ y ∈ S, C.adj x y = T.adj x y := by
      intro h0 x hx y hy
      by_cases hp : part x = part y
      · simp [C, cleanBlowupOf, hp]
      · simp only [C, cleanBlowupOf, hp, ↓reduceIte]
        by_contra hne
        have hxy : x ≠ y := fun h => hp (by rw [h])
        rcases lt_or_gt_of_ne (fun h => hxy (Fin.ext h)) with hlt | hlt
        · have hm : (x, y) ∈ E_in S := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hp, Ne.symm hne⟩, hx, hy⟩
          exact absurd (Finset.card_pos.mpr ⟨(x, y), hm⟩) (by omega)
        · have hm : (y, x) ∈ E_in S := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, Ne.symm hp, flip_ne_adj T part hp (Ne.symm hne)⟩, hy, hx⟩
          exact absurd (Finset.card_pos.mpr ⟨(y, x), hm⟩) (by omega)
    constructor <;> rintro ⟨⟨hSP, ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩⟩, h0⟩
    · refine ⟨⟨hSP, ⟨f, ⟨hf_inj, fun a b => ?_⟩, hf_img⟩⟩, h0⟩
      rw [hf_adj a b, hcleanS h0 (f a) (by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ a))
        (f b) (by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ b))]
    · refine ⟨⟨hSP, ⟨f, ⟨hf_inj, fun a b => ?_⟩, hf_img⟩⟩, h0⟩
      rw [hf_adj a b, ← hcleanS h0 (f a) (by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ a))
        (f b) (by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ b))]
  have hk1_T_zero : (A_T.filter fun S => (E_in S).card = 1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS h1
    rcases Finset.mem_filter.mp hS with ⟨hSP, hind⟩
    have hScard : S.card = 6 := (Finset.mem_powersetCard.mp hSP).2
    rcases Finset.card_eq_one.mp h1 with ⟨e, he_eq⟩
    have he_mem : e ∈ E_in S := by rw [he_eq]; exact Finset.mem_singleton_self e
    rcases Finset.mem_filter.mp he_mem with ⟨heE, he1S, he2S⟩
    rcases (Finset.mem_filter.mp heE).2 with ⟨hlt, hp_ne, hbad⟩
    have honly : ∀ x ∈ S, ∀ y ∈ S, part x ≠ part y → ¬ ({x, y} = ({e.1, e.2} : Finset (Fin n))) →
        T.adj x y = P7.adj (part x) (part y) := by
      intro x hx y hy hpxy hnot
      by_contra hne
      have hxy : x ≠ y := fun h => hpxy (by rw [h])
      rcases lt_or_gt_of_ne (fun h => hxy (Fin.ext h)) with hlt' | hlt'
      · have hm : (x, y) ∈ E_in S := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hpxy, hne⟩, hx, hy⟩
        rw [he_eq, Finset.mem_singleton] at hm
        have h1 : x = e.1 := congrArg Prod.fst hm
        have h2 : y = e.2 := congrArg Prod.snd hm
        exact hnot (by rw [h1, h2])
      · have hm : (y, x) ∈ E_in S := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', Ne.symm hpxy, flip_ne_adj T part hpxy hne⟩, hy, hx⟩
        rw [he_eq, Finset.mem_singleton] at hm
        have h1 : y = e.1 := congrArg Prod.fst hm
        have h2 : x = e.2 := congrArg Prod.snd hm
        exact hnot (by rw [Finset.pair_comm, h1, h2])
    by_cases hrain : Set.InjOn part S
    · exact simFlip_single_bad_arc_rainbow_all_lost T part hScard hrain he1S he2S hp_ne hbad honly hind
    · exact simFlip_single_bad_arc_nonrainbow_zero T part hScard hrain he1S he2S hp_ne hbad honly hind
  let Gain1 := A_C.filter fun S => (E_in S).card = 1
  let Loss2 := A_T.filter fun S => 2 ≤ (E_in S).card
  suffices hstrict : Loss2.card < Gain1.card by
    have hAC_card : A_C.card = countT6 C := by
      unfold countT6 Tournament.countCopy; congr 1
    have hAT_card : A_T.card = countT6 T := by
      unfold countT6 Tournament.countCopy; congr 1
    have hC_ge : (A_C.filter fun S => (E_in S).card = 0).card + Gain1.card ≤ countT6 C := by
      have hdisj : Disjoint (A_C.filter fun S => (E_in S).card = 0) Gain1 := by
        rw [Finset.disjoint_left]; intro S h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
      have hsub : (A_C.filter fun S => (E_in S).card = 0) ∪ Gain1 ⊆ A_C :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← hAC_card, ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    have hT_eq : countT6 T = (A_T.filter fun S => (E_in S).card = 0).card + Loss2.card := by
      have hdisj02 : Disjoint (A_T.filter fun S => (E_in S).card = 0) Loss2 := by
        rw [Finset.disjoint_left]; intro S h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
      have hunion : (A_T.filter fun S => (E_in S).card = 0) ∪ Loss2 = A_T := by
        ext S; simp only [Finset.mem_union, Finset.mem_filter, Loss2]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases h0 : (E_in S).card = 0
          · exact Or.inl ⟨h, h0⟩
          · by_cases h1 : (E_in S).card = 1
            · exfalso
              have hm : S ∈ A_T.filter (fun S => (E_in S).card = 1) := Finset.mem_filter.mpr ⟨h, h1⟩
              have hpos := Finset.card_pos.mpr ⟨S, hm⟩
              omega
            · exact Or.inr ⟨h, by omega⟩
      calc countT6 T = A_T.card := hAT_card.symm
        _ = ((A_T.filter fun S => (E_in S).card = 0) ∪ Loss2).card := by rw [hunion]
        _ = (A_T.filter fun S => (E_in S).card = 0).card + Loss2.card := Finset.card_union_of_disjoint hdisj02
    rw [hT_eq, ← hk0_eq]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hstrict _) hC_ge
  have hGain1_lb :
      (Gain1.card : ℝ) ≥
        (E.card : ℝ) * (5 * ((73 / 560 : ℝ) * (n : ℝ)) ^ 4 -
          (3 * (E.card : ℝ) * (M : ℝ) ^ 2 + 8 * (Dmax : ℝ) * (M : ℝ) ^ 3)) := by
    let Rain1 (e : Fin n × Fin n) : Finset (Finset (Fin n)) :=
      P6.filter fun S => Set.InjOn part S ∧ E_in S = {e}
    have hdisj_R1 : ∀ e1 ∈ E, ∀ e2 ∈ E, e1 ≠ e2 → Disjoint (Rain1 e1) (Rain1 e2) := by
      intro e1 _ e2 _ hne; show Disjoint _ _; rw [Finset.disjoint_left]; intro S h1 h2
      have a1 := (Finset.mem_filter.mp h1).2.2; have a2 := (Finset.mem_filter.mp h2).2.2
      exact hne (Finset.singleton_injective (a1.symm.trans a2))
    have hsub_G1 : E.biUnion Rain1 ⊆ Gain1 := by
      intro S hS
      rcases Finset.mem_biUnion.mp hS with ⟨e, _, hSe⟩
      rcases Finset.mem_filter.mp hSe with ⟨hSP, hrain, heq⟩
      have hScard : S.card = 6 := (Finset.mem_powersetCard.mp hSP).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hSP, ?_⟩, by rw [heq, Finset.card_singleton]⟩
      have himg_card : (S.image part).card = 6 := by rw [Finset.card_image_of_injOn hrain, hScard]
      rcases P7_subset6_induces_T6P7 (S.image part) himg_card with ⟨g, ⟨hg_inj, hg_adj⟩, hg_img⟩
      have hex : ∀ i : Fin 6, ∃ u ∈ S, part u = g i := fun i =>
        Finset.mem_image.mp (by rw [← hg_img]; exact Finset.mem_image_of_mem g (Finset.mem_univ i))
      let f : Fin 6 → Fin n := fun i => (hex i).choose
      have hf_mem : ∀ i : Fin 6, f i ∈ S := fun i => (hex i).choose_spec.1
      have hf_p : ∀ i : Fin 6, part (f i) = g i := fun i => (hex i).choose_spec.2
      have hf_inj : Function.Injective f := fun a b hab => hg_inj (by rw [← hf_p a, ← hf_p b, hab])
      refine ⟨f, ⟨hf_inj, fun a b => ?_⟩, ?_⟩
      · by_cases hab : a = b
        · subst hab; simp [T6P7.irrefl, C.irrefl]
        · have hpne : part (f a) ≠ part (f b) := by rw [hf_p a, hf_p b]; exact fun h => hab (hg_inj h)
          rw [hg_adj a b, ← hf_p a, ← hf_p b]; simp [C, cleanBlowupOf, hpne]
      · refine Finset.eq_of_subset_of_card_le
          (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hf_mem i)
          (by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, hScard])
    have hcard_sum : ∑ e ∈ E, (Rain1 e).card ≤ Gain1.card := by
      rw [← Finset.card_biUnion (fun e1 he1 e2 he2 hne => hdisj_R1 e1 he1 e2 he2 hne)]
      exact Finset.card_le_card hsub_G1
    have heach : ∀ e ∈ E,
        ((Rain1 e).card : ℝ) ≥
          5 * ((73 / 560 : ℝ) * (n : ℝ)) ^ 4 -
            (3 * (E.card : ℝ) * (M : ℝ) ^ 2 + 8 * (Dmax : ℝ) * (M : ℝ) ^ 3) := by
      intro e heE
      rcases (Finset.mem_filter.mp heE).2 with ⟨hlt, hp_ne, hbad⟩
      let p1 := part e.1; let p2 := part e.2
      let RainAll : Finset (Finset (Fin n)) := P6.filter fun (S : Finset (Fin n)) => Set.InjOn part (S : Set (Fin n)) ∧ e.1 ∈ S ∧ e.2 ∈ S
      let RainOver := RainAll.filter fun S => ∃ e' ∈ E, e' ≠ e ∧ e'.1 ∈ S ∧ e'.2 ∈ S
      have hR1_eq : Rain1 e = RainAll \ RainOver := by
        ext S; simp only [Rain1, RainAll, RainOver, Finset.mem_sdiff, Finset.mem_filter]
        constructor
        · rintro ⟨hSP, hrain, heq⟩
          have hem : e ∈ E_in S := by rw [heq]; simp
          rcases Finset.mem_filter.mp hem with ⟨_, h1, h2⟩
          refine ⟨⟨hSP, hrain, h1, h2⟩, fun ⟨_, e', he', hne, h1', h2'⟩ => ?_⟩
          have hm' : e' ∈ E_in S := Finset.mem_filter.mpr ⟨he', h1', h2'⟩
          rw [heq, Finset.mem_singleton] at hm'; exact hne hm'
        · rintro ⟨⟨hSP, hrain, h1, h2⟩, hno⟩
          refine ⟨hSP, hrain, ?_⟩
          ext e'; simp only [E_in, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨he', h1', h2'⟩
            by_contra hne; exact hno ⟨⟨hSP, hrain, h1, h2⟩, e', he', hne, h1', h2'⟩
          · rintro rfl; exact ⟨heE, h1, h2⟩
      let Rem5 := (Finset.univ.erase p1).erase p2
      have hRem5_card : Rem5.card = 5 := by
        have hp2m : p2 ∈ Finset.univ.erase p1 := Finset.mem_erase.mpr ⟨Ne.symm hp_ne, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hp2m, Finset.card_erase_of_mem (Finset.mem_univ p1), Finset.card_univ, Fintype.card_fin]
      have hRainAll_ge : (RainAll.card : ℝ) ≥ 5 * ((73 / 560 : ℝ) * (n : ℝ)) ^ 4 := by
        let Piece (y : Fin 7) : Finset (Finset (Fin n)) :=
          ((Rem5.erase y).pi V).image fun g => insert e.1 (insert e.2 ((Rem5.erase y).attach.image fun k => g k.1 k.2))
        have hsub_RA : Rem5.biUnion Piece ⊆ RainAll := by
          intro S hS
          rcases Finset.mem_biUnion.mp hS with ⟨y, hyR, hSy⟩
          rcases Finset.mem_image.mp hSy with ⟨g, hg, rfl⟩
          have hgV : ∀ k (hk : k ∈ Rem5.erase y), g k hk ∈ V k := fun k hk => Finset.mem_pi.mp hg k hk
          have hK4_card : (Rem5.erase y).card = 4 := by rw [Finset.card_erase_of_mem hyR, hRem5_card]
          have hg_inj : Function.Injective (fun k : Rem5.erase y => g k.1 k.2) := by
            intro a b hab; by_contra hne
            have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
            have ha := (Finset.mem_filter.mp (hgV a.1 a.2)).2
            have hb := (Finset.mem_filter.mp (hgV b.1 b.2)).2
            dsimp only at hab
            exact hne' (ha.symm.trans (by rw [hab]; exact hb))
          have he12 : e.1 ≠ e.2 := fun h => hp_ne (by rw [h])
          have h1not : e.1 ∉ (Rem5.erase y).attach.image (fun k => g k.1 k.2) := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
            have hp : part (g k.1 k.2) = k.1 := (Finset.mem_filter.mp (hgV k.1 k.2)).2
            rw [hk] at hp
            exact (Finset.mem_erase.mp (Finset.erase_subset p2 _ (Finset.erase_subset y _ k.2))).1 hp.symm
          have h2not : e.2 ∉ (Rem5.erase y).attach.image (fun k => g k.1 k.2) := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
            have hp : part (g k.1 k.2) = k.1 := (Finset.mem_filter.mp (hgV k.1 k.2)).2
            rw [hk] at hp
            exact (Finset.mem_erase.mp (Finset.erase_subset y _ k.2)).1 hp.symm
          have hcard6 : (insert e.1 (insert e.2 ((Rem5.erase y).attach.image fun k => g k.1 k.2))).card = 6 := by
            rw [Finset.card_insert_of_notMem (by simp [he12, h1not]),
                Finset.card_insert_of_notMem h2not,
                Finset.card_image_of_injective _ hg_inj, Finset.card_attach, hK4_card]
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard6⟩, ?_, by simp, by simp⟩
          intro a ha b hb hpeq
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and] at ha hb
          rcases ha with rfl | rfl | ⟨ka, rfl⟩ <;> rcases hb with rfl | rfl | ⟨kb, rfl⟩
          · rfl
          · exact absurd hpeq hp_ne
          · have hk := (Finset.mem_filter.mp (hgV kb.1 kb.2)).2
            exact absurd (hpeq.trans hk).symm (Finset.mem_erase.mp (Finset.erase_subset p2 _ (Finset.erase_subset y _ kb.2))).1
          · exact absurd hpeq.symm hp_ne
          · rfl
          · have hk := (Finset.mem_filter.mp (hgV kb.1 kb.2)).2
            exact absurd (hpeq.trans hk).symm (Finset.mem_erase.mp (Finset.erase_subset y _ kb.2)).1
          · have hk := (Finset.mem_filter.mp (hgV ka.1 ka.2)).2
            exact absurd (hk.symm.trans hpeq) (Finset.mem_erase.mp (Finset.erase_subset p2 _ (Finset.erase_subset y _ ka.2))).1
          · have hk := (Finset.mem_filter.mp (hgV ka.1 ka.2)).2
            exact absurd (hk.symm.trans hpeq) (Finset.mem_erase.mp (Finset.erase_subset y _ ka.2)).1
          · have ha' := (Finset.mem_filter.mp (hgV ka.1 ka.2)).2
            have hb' := (Finset.mem_filter.mp (hgV kb.1 kb.2)).2
            have hkeq : ka = kb := Subtype.ext (ha'.symm.trans (hpeq.trans hb'))
            rw [hkeq]
        have hdisj_P : ∀ y1 ∈ Rem5, ∀ y2 ∈ Rem5, y1 ≠ y2 → Disjoint (Piece y1) (Piece y2) := by
          intro y1 hy1 y2 hy2 hne; show Disjoint _ _; rw [Finset.disjoint_left]; intro S h1 h2
          rcases Finset.mem_image.mp h1 with ⟨g1, hg1, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨g2, hg2, heq⟩
          have hy1_in : y1 ∈ Rem5.erase y2 := Finset.mem_erase.mpr ⟨hne, hy1⟩
          have hz_mem : g2 y1 hy1_in ∈ insert e.1 (insert e.2 ((Rem5.erase y1).attach.image fun k => g1 k.1 k.2)) := by
            rw [← heq]; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and]
            right; right; exact ⟨⟨y1, hy1_in⟩, rfl⟩
          have hpy1 : part (g2 y1 hy1_in) = y1 := (Finset.mem_filter.mp (Finset.mem_pi.mp hg2 y1 hy1_in)).2
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and] at hz_mem
          rcases hz_mem with h | h | ⟨k, hk⟩
          · rw [h] at hpy1; exact (Finset.mem_erase.mp (Finset.erase_subset p2 _ hy1)).1 hpy1.symm
          · rw [h] at hpy1; exact (Finset.mem_erase.mp hy1).1 hpy1.symm
          · have hpk : part (g1 k.1 k.2) = k.1 := (Finset.mem_filter.mp (Finset.mem_pi.mp hg1 k.1 k.2)).2
            rw [hk, hpy1] at hpk; exact (Finset.mem_erase.mp k.2).1 hpk.symm
        have hPiece_card : ∀ y ∈ Rem5, ((Piece y).card : ℝ) ≥ ((73 / 560 : ℝ) * (n : ℝ)) ^ 4 := by
          intro y hyR
          have hinj_img : Set.InjOn (fun g : ∀ k ∈ Rem5.erase y, Fin n =>
              insert e.1 (insert e.2 ((Rem5.erase y).attach.image fun k => g k.1 k.2))) ((Rem5.erase y).pi V) := by
            intro g1 hg1 g2 hg2 heq
            funext k hk
            have h1V : g1 k hk ∈ V k := Finset.mem_pi.mp hg1 k hk
            have hm : g1 k hk ∈ insert e.1 (insert e.2 ((Rem5.erase y).attach.image fun j => g2 j.1 j.2)) := by
              dsimp only at heq
              rw [← heq]; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and]
              right; right; exact ⟨⟨k, hk⟩, rfl⟩
            have hpk : part (g1 k hk) = k := (Finset.mem_filter.mp h1V).2
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and] at hm
            rcases hm with h | h | ⟨j, hj⟩
            · rw [h] at hpk; exact absurd hpk.symm (Finset.mem_erase.mp (Finset.erase_subset p2 _ (Finset.erase_subset y _ hk))).1
            · rw [h] at hpk; exact absurd hpk.symm (Finset.mem_erase.mp (Finset.erase_subset y _ hk)).1
            · have hpj : part (g2 j.1 j.2) = j.1 := (Finset.mem_filter.mp (Finset.mem_pi.mp hg2 j.1 j.2)).2
              rw [hj, hpk] at hpj
              have hjk : j = ⟨k, hk⟩ := Subtype.ext hpj.symm
              rw [← hj, hjk]
          have hc : (Piece y).card = ∏ k ∈ Rem5.erase y, (V k).card := by
            rw [Finset.card_image_of_injOn hinj_img, Finset.card_pi]
          rw [hc, Nat.cast_prod]
          have hK4 : (Rem5.erase y).card = 4 := by rw [Finset.card_erase_of_mem hyR, hRem5_card]
          calc ∏ k ∈ Rem5.erase y, ((V k).card : ℝ)
              ≥ ∏ _k ∈ Rem5.erase y, ((73 / 560 : ℝ) * (n : ℝ)) :=
                prod_le_prod_real (Rem5.erase y) _ _ (fun _ _ => by positivity) (fun k _ => (hw_bounds k).1)
            _ = ((73 / 560 : ℝ) * (n : ℝ)) ^ 4 := by rw [Finset.prod_const, hK4]
        have hle_R : (∑ y ∈ Rem5, ((Piece y).card : ℝ)) ≤ (RainAll.card : ℝ) := by
          have hc := Finset.card_le_card hsub_RA
          rw [Finset.card_biUnion (fun y1 hy1 y2 hy2 hne => hdisj_P y1 hy1 y2 hy2 hne)] at hc
          exact_mod_cast hc
        calc (RainAll.card : ℝ)
            ≥ ∑ y ∈ Rem5, ((Piece y).card : ℝ) := hle_R
          _ ≥ ∑ _y ∈ Rem5, ((73 / 560 : ℝ) * (n : ℝ)) ^ 4 := Finset.sum_le_sum hPiece_card
          _ = 5 * ((73 / 560 : ℝ) * (n : ℝ)) ^ 4 := by rw [Finset.sum_const, hRem5_card, nsmul_eq_mul]; norm_num
      have hRainOver_le : RainOver.card ≤ 3 * E.card * M ^ 2 + 8 * Dmax * M ^ 3 := by
        let RO_disj := RainOver.filter fun S =>
          ∃ e' ∈ E, e'.1 ∈ S ∧ e'.2 ∈ S ∧ e'.1 ≠ e.1 ∧ e'.1 ≠ e.2 ∧ e'.2 ≠ e.1 ∧ e'.2 ≠ e.2
        let RO_inc := RainOver.filter fun S =>
          ∃ w : Fin n, w ∈ S ∧ (w ∈ badNeighOf T part e.1 ∨ w ∈ badNeighOf T part e.2) ∧ w ≠ e.1 ∧ w ≠ e.2
        have hcov : RainOver ⊆ RO_disj ∪ RO_inc := by
          intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hRA, e', he', hne, h1', h2'⟩
          by_cases hsh : e'.1 = e.1 ∨ e'.1 = e.2 ∨ e'.2 = e.1 ∨ e'.2 = e.2
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, ?_⟩)
            rcases (Finset.mem_filter.mp he').2 with ⟨hlt', hp', hbad'⟩
            have he'ne : e'.1 ≠ e'.2 := fun h => by rw [h] at hlt'; omega
            rcases hsh with h | h | h | h
            · have h2ne2 : e'.2 ≠ e.2 := fun h2 => hne (Prod.ext h h2)
              exact ⟨e'.2, h2', Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hp', h ▸ hbad'⟩), h ▸ Ne.symm he'ne, h2ne2⟩
            · have h2ne1 : e'.2 ≠ e.1 := fun h2 => by rw [h, h2] at hlt'; omega
              exact ⟨e'.2, h2', Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hp', h ▸ hbad'⟩), h2ne1, h ▸ Ne.symm he'ne⟩
            · have h1ne2 : e'.1 ≠ e.2 := fun h1 => by rw [h, h1] at hlt'; omega
              exact ⟨e'.1, h1', Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ Ne.symm hp', h ▸ flip_ne_adj T part hp' hbad'⟩), h ▸ he'ne, h1ne2⟩
            · have h1ne1 : e'.1 ≠ e.1 := fun h1 => hne (Prod.ext h1 h)
              exact ⟨e'.1, h1', Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ Ne.symm hp', h ▸ flip_ne_adj T part hp' hbad'⟩), h1ne1, h ▸ he'ne⟩
          · push_neg at hsh
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS, e', he', h1', h2', hsh⟩)
        have hROd_le : RO_disj.card ≤ 3 * E.card * M ^ 2 := by
          let E' := E.filter fun e' => part e'.1 ≠ p1 ∧ part e'.1 ≠ p2 ∧ part e'.2 ≠ p1 ∧ part e'.2 ≠ p2
          let K2set (e' : Fin n × Fin n) := ((Rem5.erase (part e'.1)).erase (part e'.2)).powersetCard 2
          have hsubD : RO_disj ⊆ E'.biUnion fun e' => (K2set e').biUnion fun K2 =>
              (K2.pi V).image fun g => insert e.1 (insert e.2 (insert e'.1 (insert e'.2 (K2.attach.image fun k => g k.1 k.2)))) := by
            intro S hS
            rcases Finset.mem_filter.mp hS with ⟨hRO, e', he', h1', h2', hd1, hd2, hd3, hd4⟩
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp hRO).1 with ⟨hSP, hrain, h1S, h2S⟩
            have hScard : S.card = 6 := (Finset.mem_powersetCard.mp hSP).2
            have he'p11 : part e'.1 ≠ p1 := fun h => hd1 (hrain h1' h1S h)
            have he'p12 : part e'.1 ≠ p2 := fun h => hd2 (hrain h1' h2S h)
            have he'p21 : part e'.2 ≠ p1 := fun h => hd3 (hrain h2' h1S h)
            have he'p22 : part e'.2 ≠ p2 := fun h => hd4 (hrain h2' h2S h)
            have he'E' : e' ∈ E' := Finset.mem_filter.mpr ⟨he', he'p11, he'p12, he'p21, he'p22⟩
            let U4 : Finset (Fin n) := {e.1, e.2, e'.1, e'.2}
            have hU4_sub : U4 ⊆ S := by
              intro z hz; simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl <;> assumption
            have he12 : e.1 ≠ e.2 := fun h => hp_ne (by rw [h])
            have he'12 : e'.1 ≠ e'.2 := fun h => by have := (Finset.mem_filter.mp he').2.1; rw [h] at this; omega
            have hU4_card : U4.card = 4 := by
              simp only [U4]
              rw [Finset.card_insert_of_notMem (by simp [he12, Ne.symm hd1, Ne.symm hd3]),
                  Finset.card_insert_of_notMem (by simp [Ne.symm hd2, Ne.symm hd4]),
                  Finset.card_pair he'12]
            let R2 := S \ U4
            have hR2_card : R2.card = 2 := by rw [Finset.card_sdiff_of_subset hU4_sub, hScard, hU4_card]
            let K2 := R2.image part
            have hK2_card : K2.card = 2 := by
              rw [Finset.card_image_of_injOn (hrain.mono Finset.sdiff_subset), hR2_card]
            have hK2_mem : K2 ∈ K2set e' := by
              refine Finset.mem_powersetCard.mpr ⟨fun k hk => ?_, hK2_card⟩
              rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
              rcases Finset.mem_sdiff.mp hz with ⟨hzS, hzNot⟩
              have hne1 : z ≠ e.1 := fun h => hzNot (by simp [U4, h])
              have hne2 : z ≠ e.2 := fun h => hzNot (by simp [U4, h])
              have hne3 : z ≠ e'.1 := fun h => hzNot (by simp [U4, h])
              have hne4 : z ≠ e'.2 := fun h => hzNot (by simp [U4, h])
              exact Finset.mem_erase.mpr ⟨fun h => hne4 (hrain hzS h2' h),
                Finset.mem_erase.mpr ⟨fun h => hne3 (hrain hzS h1' h),
                  Finset.mem_erase.mpr ⟨fun h => hne2 (hrain hzS h2S h),
                    Finset.mem_erase.mpr ⟨fun h => hne1 (hrain hzS h1S h), Finset.mem_univ _⟩⟩⟩⟩
            have hex : ∀ k ∈ K2, ∃ z ∈ R2, part z = k := fun k hk => Finset.mem_image.mp hk
            let g : ∀ k ∈ K2, Fin n := fun k hk => (hex k hk).choose
            have hg_R2 : ∀ k (hk : k ∈ K2), g k hk ∈ R2 := fun k hk => (hex k hk).choose_spec.1
            have hg_p : ∀ k (hk : k ∈ K2), part (g k hk) = k := fun k hk => (hex k hk).choose_spec.2
            have hg_V : ∀ k (hk : k ∈ K2), g k hk ∈ V k := fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_p k hk⟩
            have hrec : insert e.1 (insert e.2 (insert e'.1 (insert e'.2 (K2.attach.image fun k => g k.1 k.2)))) = S := by
              ext z; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and]
              constructor
              · rintro (rfl | rfl | rfl | rfl | ⟨k, rfl⟩)
                · exact h1S
                · exact h2S
                · exact h1'
                · exact h2'
                · exact (Finset.mem_sdiff.mp (hg_R2 k.1 k.2)).1
              · intro hzS
                by_cases hzu : z ∈ U4
                · simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hzu; tauto
                · right; right; right; right
                  have hzR2 : z ∈ R2 := Finset.mem_sdiff.mpr ⟨hzS, hzu⟩
                  have hpK2 : part z ∈ K2 := Finset.mem_image_of_mem part hzR2
                  refine ⟨⟨part z, hpK2⟩, ?_⟩
                  exact hrain (Finset.mem_sdiff.mp (hg_R2 (part z) hpK2)).1 hzS (hg_p (part z) hpK2)
            exact Finset.mem_biUnion.mpr ⟨e', he'E', Finset.mem_biUnion.mpr
              ⟨K2, hK2_mem, Finset.mem_image.mpr ⟨g, Finset.mem_pi.mpr hg_V, hrec⟩⟩⟩
          have hK2_c : ∀ e' ∈ E', (K2set e').card = 3 := by
            intro e' he'E'
            rcases Finset.mem_filter.mp he'E' with ⟨he', h11, h12, h21, h22⟩
            have hp'ne : part e'.1 ≠ part e'.2 := (Finset.mem_filter.mp he').2.2.1
            have hm1 : part e'.1 ∈ Rem5 := Finset.mem_erase.mpr ⟨h12, Finset.mem_erase.mpr ⟨h11, Finset.mem_univ _⟩⟩
            have hm2 : part e'.2 ∈ Rem5.erase (part e'.1) :=
              Finset.mem_erase.mpr ⟨Ne.symm hp'ne, Finset.mem_erase.mpr ⟨h22, Finset.mem_erase.mpr ⟨h21, Finset.mem_univ _⟩⟩⟩
            rw [Finset.card_powersetCard, Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1, hRem5_card]; decide
          calc RO_disj.card
              ≤ (E'.biUnion fun e' => (K2set e').biUnion fun K2 =>
                  (K2.pi V).image fun g => insert e.1 (insert e.2 (insert e'.1 (insert e'.2 (K2.attach.image fun k => g k.1 k.2))))).card :=
                Finset.card_le_card hsubD
            _ ≤ ∑ e' ∈ E', ∑ K2 ∈ K2set e', (K2.pi V).card := by
                refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => ?_)
                exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
            _ ≤ ∑ e' ∈ E', ∑ _K2 ∈ K2set e', M ^ 2 := by
                refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun K2 hK2 => ?_
                rw [Finset.card_pi]
                have hc2 : K2.card = 2 := (Finset.mem_powersetCard.mp hK2).2
                calc ∏ k ∈ K2, (V k).card ≤ ∏ _k ∈ K2, M := prod_le_prod_nat K2 _ _ fun k _ => hM_ge k
                  _ = M ^ 2 := by rw [Finset.prod_const, hc2]
            _ = ∑ e' ∈ E', (K2set e').card * M ^ 2 := by simp [Finset.sum_const]
            _ = E'.card * (3 * M ^ 2) := by
                rw [Finset.sum_congr rfl fun e' he' => by rw [hK2_c e' he'], Finset.sum_const, smul_eq_mul]
            _ ≤ E.card * (3 * M ^ 2) := Nat.mul_le_mul_right _ (Finset.card_filter_le E _)
            _ = 3 * E.card * M ^ 2 := by ring
        have hROi_le : RO_inc.card ≤ 8 * Dmax * M ^ 3 := by
          let Wset := (badNeighOf T part e.1 ∪ badNeighOf T part e.2).filter fun w => part w ≠ p1 ∧ part w ≠ p2
          let K3set (w : Fin n) := (Rem5.erase (part w)).powersetCard 3
          have hsubI : RO_inc ⊆ Wset.biUnion fun w => (K3set w).biUnion fun K3 =>
              (K3.pi V).image fun g => insert e.1 (insert e.2 (insert w (K3.attach.image fun k => g k.1 k.2))) := by
            intro S hS
            rcases Finset.mem_filter.mp hS with ⟨hRO, w, hwS, hwN, hw1, hw2⟩
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp hRO).1 with ⟨hSP, hrain, h1S, h2S⟩
            have hScard : S.card = 6 := (Finset.mem_powersetCard.mp hSP).2
            have hwp1 : part w ≠ p1 := fun h => hw1 (hrain hwS h1S h)
            have hwp2 : part w ≠ p2 := fun h => hw2 (hrain hwS h2S h)
            have hwW : w ∈ Wset := Finset.mem_filter.mpr ⟨Finset.mem_union.mpr hwN, hwp1, hwp2⟩
            let U3 : Finset (Fin n) := {e.1, e.2, w}
            have hU3_sub : U3 ⊆ S := by
              intro z hz; simp only [U3, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            have he12 : e.1 ≠ e.2 := fun h => hp_ne (by rw [h])
            have hU3_card : U3.card = 3 := by
              simp only [U3]
              rw [Finset.card_insert_of_notMem (by simp [he12, Ne.symm hw1]), Finset.card_pair (Ne.symm hw2)]
            let R3 := S \ U3
            have hR3_card : R3.card = 3 := by rw [Finset.card_sdiff_of_subset hU3_sub, hScard, hU3_card]
            let K3 := R3.image part
            have hK3_card : K3.card = 3 := by
              rw [Finset.card_image_of_injOn (hrain.mono Finset.sdiff_subset), hR3_card]
            have hK3_mem : K3 ∈ K3set w := by
              refine Finset.mem_powersetCard.mpr ⟨fun k hk => ?_, hK3_card⟩
              rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
              rcases Finset.mem_sdiff.mp hz with ⟨hzS, hzNot⟩
              have hne1 : z ≠ e.1 := fun h => hzNot (by simp [U3, h])
              have hne2 : z ≠ e.2 := fun h => hzNot (by simp [U3, h])
              have hnew : z ≠ w := fun h => hzNot (by simp [U3, h])
              exact Finset.mem_erase.mpr ⟨fun h => hnew (hrain hzS hwS h),
                Finset.mem_erase.mpr ⟨fun h => hne2 (hrain hzS h2S h),
                  Finset.mem_erase.mpr ⟨fun h => hne1 (hrain hzS h1S h), Finset.mem_univ _⟩⟩⟩
            have hex : ∀ k ∈ K3, ∃ z ∈ R3, part z = k := fun k hk => Finset.mem_image.mp hk
            let g : ∀ k ∈ K3, Fin n := fun k hk => (hex k hk).choose
            have hg_R3 : ∀ k (hk : k ∈ K3), g k hk ∈ R3 := fun k hk => (hex k hk).choose_spec.1
            have hg_p : ∀ k (hk : k ∈ K3), part (g k hk) = k := fun k hk => (hex k hk).choose_spec.2
            have hg_V : ∀ k (hk : k ∈ K3), g k hk ∈ V k := fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_p k hk⟩
            have hrec : insert e.1 (insert e.2 (insert w (K3.attach.image fun k => g k.1 k.2))) = S := by
              ext z; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and]
              constructor
              · rintro (rfl | rfl | rfl | ⟨k, rfl⟩)
                · exact h1S
                · exact h2S
                · exact hwS
                · exact (Finset.mem_sdiff.mp (hg_R3 k.1 k.2)).1
              · intro hzS
                by_cases hzu : z ∈ U3
                · simp only [U3, Finset.mem_insert, Finset.mem_singleton] at hzu; tauto
                · right; right; right
                  have hzR3 : z ∈ R3 := Finset.mem_sdiff.mpr ⟨hzS, hzu⟩
                  have hpK3 : part z ∈ K3 := Finset.mem_image_of_mem part hzR3
                  refine ⟨⟨part z, hpK3⟩, ?_⟩
                  exact hrain (Finset.mem_sdiff.mp (hg_R3 (part z) hpK3)).1 hzS (hg_p (part z) hpK3)
            exact Finset.mem_biUnion.mpr ⟨w, hwW, Finset.mem_biUnion.mpr
              ⟨K3, hK3_mem, Finset.mem_image.mpr ⟨g, Finset.mem_pi.mpr hg_V, hrec⟩⟩⟩
          have hK3_c : ∀ w ∈ Wset, (K3set w).card = 4 := by
            intro w hwW
            rcases (Finset.mem_filter.mp hwW).2 with ⟨h1, h2⟩
            have hm : part w ∈ Rem5 := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩
            rw [Finset.card_powersetCard, Finset.card_erase_of_mem hm, hRem5_card]; decide
          have hW_card : Wset.card ≤ 2 * Dmax := by
            calc Wset.card ≤ (badNeighOf T part e.1 ∪ badNeighOf T part e.2).card := Finset.card_filter_le _ _
              _ ≤ (badNeighOf T part e.1).card + (badNeighOf T part e.2).card := Finset.card_union_le _ _
              _ ≤ Dmax + Dmax := Nat.add_le_add (hDmax_ge e.1) (hDmax_ge e.2)
              _ = 2 * Dmax := by ring
          calc RO_inc.card
              ≤ (Wset.biUnion fun w => (K3set w).biUnion fun K3 =>
                  (K3.pi V).image fun g => insert e.1 (insert e.2 (insert w (K3.attach.image fun k => g k.1 k.2)))).card :=
                Finset.card_le_card hsubI
            _ ≤ ∑ w ∈ Wset, ∑ K3 ∈ K3set w, (K3.pi V).card := by
                refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => ?_)
                exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
            _ ≤ ∑ w ∈ Wset, ∑ _K3 ∈ K3set w, M ^ 3 := by
                refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun K3 hK3 => ?_
                rw [Finset.card_pi]
                have hc3 : K3.card = 3 := (Finset.mem_powersetCard.mp hK3).2
                calc ∏ k ∈ K3, (V k).card ≤ ∏ _k ∈ K3, M := prod_le_prod_nat K3 _ _ fun k _ => hM_ge k
                  _ = M ^ 3 := by rw [Finset.prod_const, hc3]
            _ = ∑ w ∈ Wset, (K3set w).card * M ^ 3 := by simp [Finset.sum_const]
            _ = Wset.card * (4 * M ^ 3) := by
                rw [Finset.sum_congr rfl fun w hw => by rw [hK3_c w hw], Finset.sum_const, smul_eq_mul]
            _ ≤ (2 * Dmax) * (4 * M ^ 3) := Nat.mul_le_mul_right _ hW_card
            _ = 8 * Dmax * M ^ 3 := by ring
        exact le_trans (Finset.card_le_card hcov) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hROd_le hROi_le))
      have hsub_O : RainOver ⊆ RainAll := Finset.filter_subset _ _
      have hcard_diff := Finset.card_sdiff_add_card_eq_card hsub_O
      rw [← hR1_eq] at hcard_diff
      have hdiffR : ((Rain1 e).card : ℝ) + (RainOver.card : ℝ) = (RainAll.card : ℝ) := by exact_mod_cast hcard_diff
      have hO_R : (RainOver.card : ℝ) ≤ 3 * (E.card : ℝ) * (M : ℝ) ^ 2 + 8 * (Dmax : ℝ) * (M : ℝ) ^ 3 := by
        exact_mod_cast hRainOver_le
      linarith
    have hsumR : (∑ e ∈ E, ((Rain1 e).card : ℝ)) ≤ (Gain1.card : ℝ) := by exact_mod_cast hcard_sum
    calc (Gain1.card : ℝ)
        ≥ ∑ e ∈ E, ((Rain1 e).card : ℝ) := hsumR
      _ ≥ ∑ _e ∈ E, (5 * ((73 / 560 : ℝ) * (n : ℝ)) ^ 4 -
            (3 * (E.card : ℝ) * (M : ℝ) ^ 2 + 8 * (Dmax : ℝ) * (M : ℝ) ^ 3)) := Finset.sum_le_sum heach
      _ = (E.card : ℝ) * (5 * ((73 / 560 : ℝ) * (n : ℝ)) ^ 4 -
            (3 * (E.card : ℝ) * (M : ℝ) ^ 2 + 8 * (Dmax : ℝ) * (M : ℝ) ^ 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  let L_disj := Loss2.filter fun S =>
    ∃ e1 ∈ E_in S, ∃ e2 ∈ E_in S, e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2
  let L_star := Loss2.filter fun S =>
    ∃ u : Fin n, 3 ≤ ((E_in S).filter (fun e => e.1 = u ∨ e.2 = u)).card
  let L_p3 := Loss2.filter fun S =>
    ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (∃ e1 ∈ E_in S, ({e1.1, e1.2} : Finset (Fin n)) = {u, v}) ∧
      (∃ e2 ∈ E_in S, ({e2.1, e2.2} : Finset (Fin n)) = {u, w}) ∧
      ∀ e ∈ E_in S, ({e.1, e.2} : Finset (Fin n)) = {u, v} ∨ ({e.1, e.2} : Finset (Fin n)) = {u, w}
  let L_k3 := Loss2.filter fun S =>
    ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (∃ e1 ∈ E_in S, ({e1.1, e1.2} : Finset (Fin n)) = {u, v}) ∧
      (∃ e2 ∈ E_in S, ({e2.1, e2.2} : Finset (Fin n)) = {u, w}) ∧
      (∃ e3 ∈ E_in S, ({e3.1, e3.2} : Finset (Fin n)) = {v, w}) ∧
      ∀ e ∈ E_in S, ({e.1, e.2} : Finset (Fin n)) = {u, v} ∨ ({e.1, e.2} : Finset (Fin n)) = {u, w} ∨ ({e.1, e.2} : Finset (Fin n)) = {v, w}
  have hL_cover : Loss2 ⊆ L_disj ∪ L_star ∪ L_p3 ∪ L_k3 := by
    intro S hS
    have hge2 : 2 ≤ (E_in S).card := (Finset.mem_filter.mp hS).2
    have hEltS : ∀ e ∈ E_in S, e.1.val < e.2.val := fun e he =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
    rcases graph_ge2_edges_dichotomy (E_in S) hEltS hge2 with h1 | h2 | h3 | h4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS, h1⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, h2⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, h3⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, h4⟩)
  have hLd_le : 4 * L_disj.card ≤ E.card ^ 2 * n ^ 2 := by
    let Pairs := E.powersetCard 2
    have hsub : L_disj ⊆ Pairs.biUnion fun P =>
        ((Finset.univ : Finset (Fin n)).powersetCard 2).image fun R =>
          P.biUnion (fun e => ({e.1, e.2} : Finset (Fin n))) ∪ R := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSL, e1, he1, e2, he2, hd1, hd2, hd3, hd4⟩
      have hScard : S.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hSL).1).1).2
      rcases Finset.mem_filter.mp he1 with ⟨he1E, h11, h12⟩
      rcases Finset.mem_filter.mp he2 with ⟨he2E, h21, h22⟩
      have hne12 : e1 ≠ e2 := fun h => hd1 (by rw [h])
      have he1_ne : e1.1 ≠ e1.2 := fun h => by have := (Finset.mem_filter.mp he1E).2.1; rw [h] at this; omega
      have he2_ne : e2.1 ≠ e2.2 := fun h => by have := (Finset.mem_filter.mp he2E).2.1; rw [h] at this; omega
      let U4 : Finset (Fin n) := {e1.1, e1.2, e2.1, e2.2}
      have hU4_sub : U4 ⊆ S := by
        intro z hz; simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hU4_card : U4.card = 4 := by
        simp only [U4]
        rw [Finset.card_insert_of_notMem (by simp [he1_ne, hd1, hd2]),
            Finset.card_insert_of_notMem (by simp [hd3, hd4]), Finset.card_pair he2_ne]
      have hR_card : (S \ U4).card = 2 := by rw [Finset.card_sdiff_of_subset hU4_sub, hScard, hU4_card]
      have hbi : ({e1, e2} : Finset (Fin n × Fin n)).biUnion (fun e => ({e.1, e.2} : Finset (Fin n))) = U4 := by
        ext z; simp [U4]; tauto
      exact Finset.mem_biUnion.mpr ⟨{e1, e2},
        Finset.mem_powersetCard.mpr ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption, Finset.card_pair hne12⟩,
        Finset.mem_image.mpr ⟨S \ U4, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hR_card⟩,
          by rw [hbi, Finset.union_sdiff_of_subset hU4_sub]⟩⟩
    have hc : L_disj.card ≤ Nat.choose E.card 2 * Nat.choose n 2 := by
      calc L_disj.card
          ≤ ∑ P ∈ Pairs, (((Finset.univ : Finset (Fin n)).powersetCard 2).image fun R =>
              P.biUnion (fun e => ({e.1, e.2} : Finset (Fin n))) ∪ R).card :=
            le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        _ ≤ ∑ _P ∈ Pairs, ((Finset.univ : Finset (Fin n)).powersetCard 2).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = Nat.choose E.card 2 * Nat.choose n 2 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_fin]
    have hch2 : ∀ m : ℕ, 2 * Nat.choose m 2 ≤ m ^ 2 := fun m => by
      have h := Nat.descFactorial_eq_factorial_mul_choose m 2
      have hle := Nat.descFactorial_le_pow m 2
      have hf : Nat.factorial 2 = 2 := by decide
      rw [hf] at h; nlinarith
    calc 4 * L_disj.card ≤ (2 * Nat.choose E.card 2) * (2 * Nat.choose n 2) := by nlinarith
      _ ≤ E.card ^ 2 * n ^ 2 := Nat.mul_le_mul (hch2 E.card) (hch2 n)
  have hLs_le : 12 * L_star.card ≤ 2 * E.card * Dmax ^ 2 * n ^ 2 := by
    have hsub : L_star ⊆ (Finset.univ : Finset (Fin n)).biUnion fun u =>
        ((badNeighOf T part u).powersetCard 3).biUnion fun W3 =>
          ((Finset.univ : Finset (Fin n)).powersetCard 2).image fun R2 => insert u (W3 ∪ R2) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSL, u, hu3⟩
      have hScard : S.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hSL).1).1).2
      let W_all := (badNeighOf T part u).filter (fun w => w ∈ S)
      have hW_ge3 : 3 ≤ W_all.card := by
        refine le_trans hu3 ?_
        refine Finset.card_le_card_of_injOn (fun e : Fin n × Fin n => if e.1 = u then e.2 else e.1) ?_ ?_
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heS, hor⟩
          rcases Finset.mem_filter.mp heS with ⟨heE, h1S, h2S⟩
          rcases (Finset.mem_filter.mp heE).2 with ⟨hlt, hp, hbad⟩
          rcases hor with rfl | rfl
          · simp only [↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hbad⟩, h2S⟩
          · have hne : e.1 ≠ e.2 := fun h => by rw [h] at hlt; omega
            simp only [hne, ↓reduceIte]
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hp, flip_ne_adj T part hp hbad⟩, h1S⟩
        · intro e1 he1 e2 he2 heq
          rcases Finset.mem_filter.mp he1 with ⟨he1S, hor1⟩
          rcases Finset.mem_filter.mp he2 with ⟨he2S, hor2⟩
          have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he1S).1).2.1
          have hlt2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he2S).1).2.1
          rcases hor1 with h1 | h1 <;> rcases hor2 with h2 | h2
          · simp only [h1, h2, ↓reduceIte] at heq; exact Prod.ext (h1.trans h2.symm) heq
          · have hne2 : e2.1 ≠ u := fun h => by rw [h, ← h2] at hlt2; omega
            simp only [h1, hne2, ↓reduceIte] at heq; rw [h1, heq] at hlt1; rw [h2] at hlt2; omega
          · have hne1 : e1.1 ≠ u := fun h => by rw [h, ← h1] at hlt1; omega
            simp only [hne1, h2, ↓reduceIte] at heq; rw [h2, ← heq] at hlt2; rw [h1] at hlt1; omega
          · have hne1 : e1.1 ≠ u := fun h => by rw [h, ← h1] at hlt1; omega
            have hne2 : e2.1 ≠ u := fun h => by rw [h, ← h2] at hlt2; omega
            simp only [hne1, hne2, ↓reduceIte] at heq; exact Prod.ext heq (h1.trans h2.symm)
      rcases Finset.exists_subset_card_eq hW_ge3 with ⟨W3, hW3_sub, hW3_card⟩
      have huS : u ∈ S := by
        have hpos : 0 < ((E_in S).filter (fun e => e.1 = u ∨ e.2 = u)).card := by omega
        rcases Finset.card_pos.mp hpos with ⟨e, he⟩
        rcases Finset.mem_filter.mp he with ⟨heS, rfl | rfl⟩
        · exact (Finset.mem_filter.mp heS).2.1
        · exact (Finset.mem_filter.mp heS).2.2
      have hunotW : u ∉ W3 := fun hm => (Finset.mem_filter.mp (Finset.mem_filter.mp (hW3_sub hm)).1).2.1 rfl
      have hU4_sub : insert u W3 ⊆ S := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzW
        · exact huS
        · exact (Finset.mem_filter.mp (hW3_sub hzW)).2
      have hU4_card : (insert u W3).card = 4 := by rw [Finset.card_insert_of_notMem hunotW, hW3_card]
      have hR2_card : (S \ insert u W3).card = 2 := by rw [Finset.card_sdiff_of_subset hU4_sub, hScard, hU4_card]
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨W3, Finset.mem_powersetCard.mpr ⟨fun z hz => (Finset.mem_filter.mp (hW3_sub hz)).1, hW3_card⟩,
         Finset.mem_image.mpr ⟨S \ insert u W3, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hR2_card⟩, ?_⟩⟩⟩
      have heq := Finset.union_sdiff_of_subset hU4_sub
      rw [← Finset.insert_union]; exact heq
    have hc : L_star.card ≤ (∑ u : Fin n, Nat.choose (badNeighOf T part u).card 3) * Nat.choose n 2 := by
      rw [Finset.sum_mul]
      calc L_star.card
          ≤ ∑ u : Fin n, ∑ W3 ∈ (badNeighOf T part u).powersetCard 3,
              (((Finset.univ : Finset (Fin n)).powersetCard 2).image fun R2 => insert u (W3 ∪ R2)).card := by
            refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
        _ ≤ ∑ u : Fin n, ∑ _W3 ∈ (badNeighOf T part u).powersetCard 3, ((Finset.univ : Finset (Fin n)).powersetCard 2).card :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ u : Fin n, Nat.choose (badNeighOf T part u).card 3 * Nat.choose n 2 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_fin]
    have hsum_ch3 : 6 * ∑ u : Fin n, Nat.choose (badNeighOf T part u).card 3 ≤ 2 * E.card * Dmax ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ u : Fin n, 6 * Nat.choose (badNeighOf T part u).card 3
          ≤ ∑ u : Fin n, (badNeighOf T part u).card * (badNeighOf T part u).card ^ 2 := by
            refine Finset.sum_le_sum fun u _ => ?_
            have h := Nat.descFactorial_eq_factorial_mul_choose (badNeighOf T part u).card 3
            have hle := Nat.descFactorial_le_pow (badNeighOf T part u).card 3
            have hf : Nat.factorial 3 = 6 := by decide
            rw [hf] at h; nlinarith [show (badNeighOf T part u).card ^ 3 = (badNeighOf T part u).card * (badNeighOf T part u).card ^ 2 by ring]
        _ ≤ ∑ u : Fin n, (badNeighOf T part u).card * Dmax ^ 2 :=
            Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hDmax_ge u) 2)
        _ = (∑ u : Fin n, (badNeighOf T part u).card) * Dmax ^ 2 := by rw [← Finset.sum_mul]
        _ = 2 * E.card * Dmax ^ 2 := by rw [sum_card_badNeighOf_eq]
    have hch2n : 2 * Nat.choose n 2 ≤ n ^ 2 := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 2
      have hle := Nat.descFactorial_le_pow n 2
      have hf : Nat.factorial 2 = 2 := by decide
      rw [hf] at h; nlinarith
    calc 12 * L_star.card
        ≤ (6 * ∑ u : Fin n, Nat.choose (badNeighOf T part u).card 3) * (2 * Nat.choose n 2) := by nlinarith
      _ ≤ (2 * E.card * Dmax ^ 2) * n ^ 2 := Nat.mul_le_mul hsum_ch3 hch2n
      _ = 2 * E.card * Dmax ^ 2 * n ^ 2 := by ring
  have hLp3_le : L_p3.card ≤ 4 * E.card * Dmax * M ^ 3 := by
    let orient (e : Fin n × Fin n) : Fin n × Fin n :=
      if P7.adj (part e.1) (part e.2) then (e.1, e.2) else (e.2, e.1)
    let SliceP3 (e : Fin n × Fin n) (side : Bool) (c : Fin n) : Finset (Finset (Fin n)) :=
      let ab := orient e
      L_p3.filter fun S =>
        ab.1 ∈ S ∧ ab.2 ∈ S ∧ c ∈ S ∧
        (let center := if side then ab.2 else ab.1
         let other := if side then ab.1 else ab.2
         ∀ e' ∈ E_in S, ({e'.1, e'.2} : Finset (Fin n)) = {center, other} ∨ ({e'.1, e'.2} : Finset (Fin n)) = {center, c})
    have hcover_p3 : L_p3 ⊆ E.biUnion fun e =>
        let ab := orient e
        (badNeighOf T part ab.1).biUnion (fun c => SliceP3 e false c) ∪
        (badNeighOf T part ab.2).biUnion (fun c => SliceP3 e true c) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨_, u, v, w, huv, huw, hvw, ⟨e1, he1, he1_s⟩, ⟨e2, he2, he2_s⟩, hall⟩
      have he1E : e1 ∈ E := (Finset.mem_filter.mp he1).1
      have he2E : e2 ∈ E := (Finset.mem_filter.mp he2).1
      have h1S : e1.1 ∈ S ∧ e1.2 ∈ S := (Finset.mem_filter.mp he1).2
      have h2S : e2.1 ∈ S ∧ e2.2 ∈ S := (Finset.mem_filter.mp he2).2
      let ab := orient e1
      have hab_set : ({ab.1, ab.2} : Finset (Fin n)) = {u, v} := by
        dsimp [ab, orient]; split_ifs
        · exact he1_s
        · rw [Finset.pair_comm]; exact he1_s
      have hab_S : ab.1 ∈ S ∧ ab.2 ∈ S := by
        dsimp [ab, orient]; split_ifs <;> [exact h1S; exact ⟨h1S.2, h1S.1⟩]
      have hwS : w ∈ S := by
        have hm : w ∈ ({e2.1, e2.2} : Finset (Fin n)) := by rw [he2_s]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> [exact h2S.1; exact h2S.2]
      have huw_bad : w ∈ badNeighOf T part u := by
        rcases (Finset.mem_filter.mp he2E).2 with ⟨hlt2, hp2, hbad2⟩
        have h1in : e2.1 ∈ ({u, w} : Finset (Fin n)) := by rw [← he2_s]; simp
        have h2in : e2.2 ∈ ({u, w} : Finset (Fin n)) := by rw [← he2_s]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1in h2in
        rcases h1in with h1 | h1 <;> rcases h2in with h2 | h2
        · rw [h1, h2] at hlt2; omega
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ h2 ▸ hp2, h1 ▸ h2 ▸ hbad2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ h2 ▸ Ne.symm hp2, h1 ▸ h2 ▸ flip_ne_adj T part hp2 hbad2⟩
        · rw [h1, h2] at hlt2; omega
      have hu_in_ab : u = ab.1 ∨ u = ab.2 := by
        have hm : u ∈ ({ab.1, ab.2} : Finset (Fin n)) := by rw [hab_set]; simp
        simpa using hm
      refine Finset.mem_biUnion.mpr ⟨e1, he1E, ?_⟩
      rcases hu_in_ab with hu1 | hu2
      · have hv2 : v = ab.2 := by
          have hm : v ∈ ({ab.1, ab.2} : Finset (Fin n)) := by rw [hab_set]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.resolve_left (fun h => huv (hu1.trans h.symm))
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, hu1 ▸ huw_bad, ?_⟩)
        refine Finset.mem_filter.mpr ⟨hS, hab_S.1, hab_S.2, hwS, fun e' he' => ?_⟩
        dsimp only [ab] at hu1 hv2
        simpa only [Bool.false_eq_true, ↓reduceIte, ← hu1, ← hv2] using hall e' he'
      · have hv1 : v = ab.1 := by
          have hm : v ∈ ({ab.1, ab.2} : Finset (Fin n)) := by rw [hab_set]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.resolve_right (fun h => huv (hu2.trans h.symm))
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hu2 ▸ huw_bad, ?_⟩)
        refine Finset.mem_filter.mpr ⟨hS, hab_S.1, hab_S.2, hwS, fun e' he' => ?_⟩
        dsimp only [ab] at hu2 hv1
        simpa only [↓reduceIte, ← hu2, ← hv1] using hall e' he'
    have hSlice_le : ∀ e ∈ E, ∀ side : Bool, ∀ c ∈ badNeighOf T part (if side then (orient e).2 else (orient e).1),
        (SliceP3 e side c).card ≤ 2 * M ^ 3 := by
      intro e heE side c hcN
      let ab := orient e
      let a := ab.1; let b := ab.2
      rcases (Finset.mem_filter.mp heE).2 with ⟨hlt, hp_ne, hbad⟩
      have hP7_ab : P7.adj (part a) (part b) = true := by
        dsimp [a, b, ab, orient]; split_ifs with h
        · exact h
        · have ht := P7.total (part e.1) (part e.2) hp_ne
          cases h1 : P7.adj (part e.1) (part e.2) <;> cases h2 : P7.adj (part e.2) (part e.1) <;> simp [h1, h2] at h ht ⊢
      have hab_ne : a ≠ b := fun h => by rw [h, P7.irrefl] at hP7_ab; simp at hP7_ab
      have hT_ab : T.adj a b ≠ P7.adj (part a) (part b) := by
        dsimp [a, b, ab, orient]; split_ifs
        · exact hbad
        · exact flip_ne_adj T part hp_ne hbad
      by_cases hca : c = a
      · by_cases hs : side = true
        · subst hs; subst hca
          have hempty : SliceP3 e true a = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro S hS
            rcases Finset.mem_filter.mp hS with ⟨hSL, _, _, _, h2⟩
            have hge2 : 2 ≤ (E_in S).card := (Finset.mem_filter.mp (Finset.mem_filter.mp hSL).1).2
            rcases Finset.one_lt_card.mp (by omega : 1 < (E_in S).card) with ⟨x1, hx1, x2, hx2, hne⟩
            have hp1 := h2 x1 hx1; have hp2 := h2 x2 hx2
            dsimp only [a, b, ab] at hp1 hp2
            simp only [↓reduceIte, or_self] at hp1 hp2
            have heq : ({x1.1, x1.2} : Finset (Fin n)) = {x2.1, x2.2} := hp1.trans hp2.symm
            have h1lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2.1
            have h2lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2.1
            have m1 : x1.1 ∈ ({x2.1, x2.2} : Finset (Fin n)) := by rw [← heq]; simp
            have m2 : x1.2 ∈ ({x2.1, x2.2} : Finset (Fin n)) := by rw [← heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
            rcases m1 with h11 | h12 <;> rcases m2 with h21 | h22
            · rw [h11, h21] at h1lt; omega
            · exact hne (Prod.ext h11 h22)
            · rw [h12, h21] at h1lt; omega
            · rw [h12, h22] at h1lt; omega
          rw [hempty, Finset.card_empty]; exact Nat.zero_le _
        · exfalso
          have hs' : side = false := by cases side <;> simp at hs ⊢
          simp only [hs', Bool.false_eq_true, ↓reduceIte] at hcN
          dsimp only [a, ab] at hca
          exact (Finset.mem_filter.mp hcN).2.1 (by rw [hca])
      · by_cases hcb : c = b
        · by_cases hs : side = false
          · subst hs; subst hcb
            have hempty : SliceP3 e false b = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro S hS
              rcases Finset.mem_filter.mp hS with ⟨hSL, _, _, _, h2⟩
              have hge2 : 2 ≤ (E_in S).card := (Finset.mem_filter.mp (Finset.mem_filter.mp hSL).1).2
              rcases Finset.one_lt_card.mp (by omega : 1 < (E_in S).card) with ⟨x1, hx1, x2, hx2, hne⟩
              have hp1 := h2 x1 hx1; have hp2 := h2 x2 hx2
              dsimp only [a, b, ab] at hp1 hp2
              simp only [Bool.false_eq_true, ↓reduceIte, or_self] at hp1 hp2
              have heq : ({x1.1, x1.2} : Finset (Fin n)) = {x2.1, x2.2} := hp1.trans hp2.symm
              have h1lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1).1).2.1
              have h2lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2.1
              have m1 : x1.1 ∈ ({x2.1, x2.2} : Finset (Fin n)) := by rw [← heq]; simp
              have m2 : x1.2 ∈ ({x2.1, x2.2} : Finset (Fin n)) := by rw [← heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
              rcases m1 with h11 | h12 <;> rcases m2 with h21 | h22
              · rw [h11, h21] at h1lt; omega
              · exact hne (Prod.ext h11 h22)
              · rw [h12, h21] at h1lt; omega
              · rw [h12, h22] at h1lt; omega
            rw [hempty, Finset.card_empty]; exact Nat.zero_le _
          · exfalso
            have hs' : side = true := by cases side <;> simp at hs ⊢
            simp only [hs', ↓reduceIte] at hcN
            dsimp only [b, ab] at hcb
            exact (Finset.mem_filter.mp hcN).2.1 (by rw [hcb])
        · let F := (SliceP3 e side c).image fun S => ((S.erase a).erase b).erase c
          have hcard_eq : (SliceP3 e side c).card = F.card := by
            symm; refine Finset.card_image_of_injOn fun S1 hS1 S2 hS2 heq => ?_
            rcases Finset.mem_filter.mp hS1 with ⟨_, ha1, hb1, hc1, _⟩
            rcases Finset.mem_filter.mp hS2 with ⟨_, ha2, hb2, hc2, _⟩
            have hrec : ∀ S : Finset (Fin n), a ∈ S → b ∈ S → c ∈ S →
                insert a (insert b (insert c (((S.erase a).erase b).erase c))) = S := fun S ha hb hc => by
              have hcm : c ∈ (S.erase a).erase b := Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, hc⟩⟩
              have hbm : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab_ne, hb⟩
              rw [Finset.insert_erase hcm, Finset.insert_erase hbm, Finset.insert_erase ha]
            rw [← hrec S1 ha1 hb1 hc1, ← hrec S2 ha2 hb2 hc2, heq]
          rw [hcard_eq]
          let isFlip : Fin 6 → Fin 6 → Bool :=
            if side then (fun i j => (i == 0 && j == 1) || (i == 1 && j == 2))
            else (fun i j => (i == 0 && j == 1) || (i == 0 && j == 2))
          have h6le : 6 * F.card ≤ 12 * M ^ 3 := by
            refine card_triple_completions_le T part M hM_ge hab_ne (Ne.symm hca) (Ne.symm hcb) hP7_ab isFlip 12 ?_ ?_ ?_
            · intro i j hij hj3; dsimp [isFlip]; split_ifs <;>
              · have hj1 : (j == 1) = false := beq_false_of_ne (fun h => by rw [h] at hj3; simp at hj3)
                have hj2 : (j == 2) = false := beq_false_of_ne (fun h => by rw [h] at hj3; simp at hj3)
                simp [hj1, hj2]
            · intro σ hσ0 hσ1
              cases side
              · simp only [isFlip, Bool.false_eq_true, ↓reduceIte] at hcN ⊢
                have hpc_ne : σ.symm (part c) ≠ 0 := fun h =>
                  (Finset.mem_filter.mp hcN).2.1 (by rw [← hσ0, ← h, σ.apply_symm_apply])
                have hmem : σ.symm (part c) ∈ (List.finRange 7).filter (fun pw => pw != 0) := by
                  rw [List.mem_filter]; exact ⟨List.mem_finRange _, bne_iff_ne.mpr hpc_ne⟩
                have hok := List.all_eq_true.mp p3_caseA_weight_ok (σ.symm (part c)) hmem
                simpa only [decide_eq_true_eq] using hok
              · simp only [isFlip, ↓reduceIte] at hcN ⊢
                have hpc_ne : σ.symm (part c) ≠ 1 := fun h =>
                  (Finset.mem_filter.mp hcN).2.1 (by rw [← hσ1, ← h, σ.apply_symm_apply])
                have hmem : σ.symm (part c) ∈ (List.finRange 7).filter (fun pw => pw != 1) := by
                  rw [List.mem_filter]; exact ⟨List.mem_finRange _, bne_iff_ne.mpr hpc_ne⟩
                have hok := List.all_eq_true.mp p3_caseB_weight_ok (σ.symm (part c)) hmem
                simpa only [decide_eq_true_eq] using hok
            · intro T3 hT3
              rcases Finset.mem_image.mp hT3 with ⟨S, hS, rfl⟩
              rcases Finset.mem_filter.mp hS with ⟨hSL, haS, hbS, hcS, honly⟩
              have hScard : S.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hSL).1).1).1).2
              have hind : T.Induces T6P7 S := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hSL).1).1).2
              have hcm : c ∈ (S.erase a).erase b := Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, hcS⟩⟩
              have hbm : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab_ne, hbS⟩
              have hrec : insert a (insert b (insert c (((S.erase a).erase b).erase c))) = S := by
                rw [Finset.insert_erase hcm, Finset.insert_erase hbm, Finset.insert_erase haS]
              have hT3_card : (((S.erase a).erase b).erase c).card = 3 := by
                rw [Finset.card_erase_of_mem hcm, Finset.card_erase_of_mem hbm, Finset.card_erase_of_mem haS, hScard]
              refine ⟨hT3_card, fun h => (Finset.mem_erase.mp (Finset.erase_subset b _ (Finset.erase_subset c _ h))).1 rfl,
                fun h => (Finset.mem_erase.mp (Finset.erase_subset c _ h)).1 rfl,
                Finset.notMem_erase c _, hrec.symm ▸ hind, fun x hx y hy hpxy => ?_⟩
              rw [hrec] at hx hy
              have hne_bool : ∀ u1 u2 : Bool, u1 ≠ u2 → u1 = !u2 := fun u1 u2 h => by cases u1 <;> cases u2 <;> simp at h ⊢
              have hcenter_c : T.adj (if side then b else a) c ≠ P7.adj (part (if side then b else a)) (part c) :=
                (Finset.mem_filter.mp hcN).2.2
              have hpair_clean : ∀ u1 ∈ S, ∀ u2 ∈ S, part u1 ≠ part u2 →
                  ({u1, u2} : Finset (Fin n)) ≠ {if side then b else a, if side then a else b} →
                  ({u1, u2} : Finset (Fin n)) ≠ {if side then b else a, c} →
                  T.adj u1 u2 = P7.adj (part u1) (part u2) := by
                intro u1 hu1 u2 hu2 hp12 hnot1 hnot2
                by_contra hne
                have hu12 : u1 ≠ u2 := fun h => hp12 (by rw [h])
                rcases lt_or_gt_of_ne (fun h => hu12 (Fin.ext h)) with hlt' | hlt'
                · have hm : (u1, u2) ∈ E_in S := Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hp12, hne⟩, hu1, hu2⟩
                  rcases honly (u1, u2) hm with h | h <;> contradiction
                · have hm : (u2, u1) ∈ E_in S := Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', Ne.symm hp12, flip_ne_adj T part hp12 hne⟩, hu2, hu1⟩
                  rcases honly (u2, u1) hm with h | h
                  · exact hnot1 (Finset.pair_comm u1 u2 ▸ h)
                  · exact hnot2 (Finset.pair_comm u1 u2 ▸ h)
              dsimp only
              by_cases hx_a : x = a
              · subst x
                by_cases hy_b : y = b
                · subst y; simp only [hab_ne.symm, ↓reduceIte, isFlip]
                  cases side <;> simp [hne_bool _ _ hT_ab]
                · by_cases hy_c : y = c
                  · subst y
                    cases side
                    · simp only [Bool.false_eq_true, ↓reduceIte, hca, hcb, isFlip] at hcenter_c ⊢
                      simp [hne_bool _ _ hcenter_c]
                    · simp only [↓reduceIte, hca, hcb, isFlip]
                      have hne1 : ({a, c} : Finset (Fin n)) ≠ {b, a} := fun h => by
                        have : b ∈ ({a, c} : Finset (Fin n)) := by rw [h]; simp
                        simp [hab_ne.symm, Ne.symm hcb] at this
                      have hne2 : ({a, c} : Finset (Fin n)) ≠ {b, c} := fun h => by
                        have : b ∈ ({a, c} : Finset (Fin n)) := by rw [h]; simp
                        simp [hab_ne.symm, Ne.symm hcb] at this
                      simpa using hpair_clean a hx c hy hpxy hne1 hne2
                  · simp only [hab_ne.symm, hy_b, hy_c, ↓reduceIte]
                    have hy_a : y ≠ a := fun h => hpxy (by rw [h])
                    simp only [hy_a, ↓reduceIte]
                    refine hpair_clean a hx y hy hpxy ?_ ?_
                    · intro h; have hm : y ∈ ({if side then b else a, if side then a else b} : Finset (Fin n)) := by rw [← h]; simp
                      cases side <;> simp [hy_a, hy_b] at hm
                    · intro h; have hm : y ∈ ({if side then b else a, c} : Finset (Fin n)) := by rw [← h]; simp
                      cases side <;> simp [hy_a, hy_b, hy_c] at hm
              · by_cases hx_b : x = b
                · subst x
                  by_cases hy_a : y = a
                  · subst y; simp only [hab_ne.symm, ↓reduceIte, isFlip]
                    cases side <;> simp [hne_bool _ _ (flip_ne_adj T part (fun h => by rw [h, P7.irrefl] at hP7_ab; simp at hP7_ab) hT_ab)]
                  · by_cases hy_c : y = c
                    · subst y
                      cases side
                      · simp only [Bool.false_eq_true, ↓reduceIte, hab_ne.symm, hca, hcb, isFlip]
                        have hne1 : ({b, c} : Finset (Fin n)) ≠ {a, b} := fun h => by
                          have : a ∈ ({b, c} : Finset (Fin n)) := by rw [h]; simp
                          simp [hab_ne, Ne.symm hca] at this
                        have hne2 : ({b, c} : Finset (Fin n)) ≠ {a, c} := fun h => by
                          have : a ∈ ({b, c} : Finset (Fin n)) := by rw [h]; simp
                          simp [hab_ne, Ne.symm hca] at this
                        simpa using hpair_clean b hx c hy hpxy hne1 hne2
                      · simp only [↓reduceIte, hab_ne.symm, hca, hcb, isFlip] at hcenter_c ⊢
                        simp [hne_bool _ _ hcenter_c]
                    · have hy_b : y ≠ b := fun h => hpxy (by rw [h])
                      simp only [hab_ne.symm, hy_a, hy_b, hy_c, ↓reduceIte]
                      refine hpair_clean b hx y hy hpxy ?_ ?_
                      · intro h; have hm : y ∈ ({if side then b else a, if side then a else b} : Finset (Fin n)) := by rw [← h]; simp
                        cases side <;> simp [hy_a, hy_b] at hm
                      · intro h; have hm : y ∈ ({if side then b else a, c} : Finset (Fin n)) := by rw [← h]; simp
                        cases side <;> simp [hy_a, hy_b, hy_c] at hm
                · by_cases hx_c : x = c
                  · subst x
                    by_cases hy_a : y = a
                    · subst y
                      cases side
                      · simp only [Bool.false_eq_true, ↓reduceIte, hca, hcb, isFlip] at hcenter_c ⊢
                        have hpca : part a ≠ part c := (Finset.mem_filter.mp hcN).2.1
                        simp [hne_bool _ _ (flip_ne_adj T part hpca hcenter_c)]
                      · simp only [↓reduceIte, hca, hcb, isFlip]
                        have hne1 : ({c, a} : Finset (Fin n)) ≠ {b, a} := fun h => by
                          have : b ∈ ({c, a} : Finset (Fin n)) := by rw [h]; simp
                          simp [hab_ne.symm, Ne.symm hcb] at this
                        have hne2 : ({c, a} : Finset (Fin n)) ≠ {b, c} := fun h => by
                          have : b ∈ ({c, a} : Finset (Fin n)) := by rw [h]; simp
                          simp [hab_ne.symm, Ne.symm hcb] at this
                        simpa using hpair_clean c hx a hy hpxy hne1 hne2
                    · by_cases hy_b : y = b
                      · subst y
                        cases side
                        · simp only [Bool.false_eq_true, ↓reduceIte, hab_ne.symm, hca, hcb, isFlip]
                          have hne1 : ({c, b} : Finset (Fin n)) ≠ {a, b} := fun h => by
                            have : a ∈ ({c, b} : Finset (Fin n)) := by rw [h]; simp
                            simp [hab_ne, Ne.symm hca] at this
                          have hne2 : ({c, b} : Finset (Fin n)) ≠ {a, c} := fun h => by
                            have : a ∈ ({c, b} : Finset (Fin n)) := by rw [h]; simp
                            simp [hab_ne, Ne.symm hca] at this
                          simpa using hpair_clean c hx b hy hpxy hne1 hne2
                        · simp only [↓reduceIte, hab_ne.symm, hca, hcb, isFlip] at hcenter_c ⊢
                          have hpcb : part b ≠ part c := (Finset.mem_filter.mp hcN).2.1
                          simp [hne_bool _ _ (flip_ne_adj T part hpcb hcenter_c)]
                      · have hy_c : y ≠ c := fun h => hpxy (by rw [h])
                        simp only [hca, hcb, hy_a, hy_b, hy_c, ↓reduceIte]
                        refine hpair_clean c hx y hy hpxy ?_ ?_
                        · intro h; have hm : y ∈ ({if side then b else a, if side then a else b} : Finset (Fin n)) := by rw [← h]; simp
                          cases side <;> simp [hy_a, hy_b] at hm
                        · intro h; have hm : y ∈ ({if side then b else a, c} : Finset (Fin n)) := by rw [← h]; simp
                          cases side <;> simp [hy_a, hy_b, hy_c] at hm
                  · simp only [hx_a, hx_b, hx_c, ↓reduceIte]
                    refine hpair_clean x hx y hy hpxy ?_ ?_
                    · intro h; have hm : x ∈ ({if side then b else a, if side then a else b} : Finset (Fin n)) := by rw [← h]; simp
                      cases side <;> simp [hx_a, hx_b] at hm
                    · intro h; have hm : x ∈ ({if side then b else a, c} : Finset (Fin n)) := by rw [← h]; simp
                      cases side <;> simp [hx_a, hx_b, hx_c] at hm
          omega
    calc L_p3.card
        ≤ ∑ e ∈ E, ((badNeighOf T part (orient e).1).biUnion (fun c => SliceP3 e false c) ∪
            (badNeighOf T part (orient e).2).biUnion (fun c => SliceP3 e true c)).card :=
          le_trans (Finset.card_le_card hcover_p3) Finset.card_biUnion_le
      _ ≤ ∑ e ∈ E, ((∑ c ∈ badNeighOf T part (orient e).1, (SliceP3 e false c).card) +
            (∑ c ∈ badNeighOf T part (orient e).2, (SliceP3 e true c).card)) :=
          Finset.sum_le_sum fun _ _ => le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
      _ ≤ ∑ e ∈ E, ((∑ _c ∈ badNeighOf T part (orient e).1, 2 * M ^ 3) +
            (∑ _c ∈ badNeighOf T part (orient e).2, 2 * M ^ 3)) :=
          Finset.sum_le_sum fun e he => Nat.add_le_add
            (Finset.sum_le_sum fun c hc => hSlice_le e he false c (by simpa using hc))
            (Finset.sum_le_sum fun c hc => hSlice_le e he true c (by simpa using hc))
      _ ≤ ∑ _e ∈ E, (Dmax * (2 * M ^ 3) + Dmax * (2 * M ^ 3)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          simp only [Finset.sum_const, smul_eq_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_right _ (hDmax_ge _)) (Nat.mul_le_mul_right _ (hDmax_ge _))
      _ = 4 * E.card * Dmax * M ^ 3 := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hLk3_le : L_k3.card ≤ 4 * E.card * Dmax * M ^ 3 := by
    let orient (e : Fin n × Fin n) : Fin n × Fin n :=
      if P7.adj (part e.1) (part e.2) then (e.1, e.2) else (e.2, e.1)
    let SliceK3 (e : Fin n × Fin n) (c : Fin n) : Finset (Finset (Fin n)) :=
      let ab := orient e
      L_k3.filter fun S =>
        ab.1 ∈ S ∧ ab.2 ∈ S ∧ c ∈ S ∧
        ∀ e' ∈ E_in S, ({e'.1, e'.2} : Finset (Fin n)) = {ab.1, ab.2} ∨
          ({e'.1, e'.2} : Finset (Fin n)) = {ab.1, c} ∨ ({e'.1, e'.2} : Finset (Fin n)) = {ab.2, c}
    have hcover_k3 : L_k3 ⊆ E.biUnion fun e =>
        ((badNeighOf T part (orient e).1) ∩ (badNeighOf T part (orient e).2)).biUnion fun c => SliceK3 e c := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨_, u, v, w, huv, huw, hvw, ⟨e1, he1, he1_s⟩, ⟨e2, he2, he2_s⟩, ⟨e3, he3, he3_s⟩, hall⟩
      have he1E : e1 ∈ E := (Finset.mem_filter.mp he1).1
      let ab := orient e1
      have hab_set : ({ab.1, ab.2} : Finset (Fin n)) = {u, v} := by
        dsimp [ab, orient]; split_ifs
        · exact he1_s
        · rw [Finset.pair_comm]; exact he1_s
      have hab_S : ab.1 ∈ S ∧ ab.2 ∈ S := by
        have h1S := (Finset.mem_filter.mp he1).2
        dsimp [ab, orient]; split_ifs <;> [exact h1S; exact ⟨h1S.2, h1S.1⟩]
      have hwS : w ∈ S := by
        have h2S := (Finset.mem_filter.mp he2).2
        have hm : w ∈ ({e2.1, e2.2} : Finset (Fin n)) := by rw [he2_s]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> [exact h2S.1; exact h2S.2]
      have hbad_pair : ∀ x y : Fin n, (∃ ex ∈ E, ({ex.1, ex.2} : Finset (Fin n)) = {x, y}) → y ∈ badNeighOf T part x := by
        intro x y ⟨ex, hexE, hex_s⟩
        rcases (Finset.mem_filter.mp hexE).2 with ⟨hltx, hpx, hbadx⟩
        have h1in : ex.1 ∈ ({x, y} : Finset (Fin n)) := by rw [← hex_s]; simp
        have h2in : ex.2 ∈ ({x, y} : Finset (Fin n)) := by rw [← hex_s]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1in h2in
        rcases h1in with h1 | h1 <;> rcases h2in with h2 | h2
        · rw [h1, h2] at hltx; omega
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ h2 ▸ hpx, h1 ▸ h2 ▸ hbadx⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ h2 ▸ Ne.symm hpx, h1 ▸ h2 ▸ flip_ne_adj T part hpx hbadx⟩
        · rw [h1, h2] at hltx; omega
      have huw_bad := hbad_pair u w ⟨e2, (Finset.mem_filter.mp he2).1, he2_s⟩
      have hvw_bad := hbad_pair v w ⟨e3, (Finset.mem_filter.mp he3).1, he3_s⟩
      have hab_uv : (ab.1 = u ∧ ab.2 = v) ∨ (ab.1 = v ∧ ab.2 = u) := by
        have h1m : ab.1 ∈ ({u, v} : Finset (Fin n)) := by rw [← hab_set]; simp
        have h2m : ab.2 ∈ ({u, v} : Finset (Fin n)) := by rw [← hab_set]; simp
        have hab_ne : ab.1 ≠ ab.2 := by
          have hp := (Finset.mem_filter.mp he1E).2.2.1
          dsimp [ab, orient]; split_ifs <;> intro h <;> simp only at h
          · exact hp (by rw [h])
          · exact hp (by rw [h])
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
        rcases h1m with h1 | h1 <;> rcases h2m with h2 | h2
        · exact absurd (h1.trans h2.symm) hab_ne
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) hab_ne
      refine Finset.mem_biUnion.mpr ⟨e1, he1E, Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩⟩
      · rcases hab_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_inter.mpr ⟨h1 ▸ huw_bad, h2 ▸ hvw_bad⟩
        · exact Finset.mem_inter.mpr ⟨h1 ▸ hvw_bad, h2 ▸ huw_bad⟩
      · refine Finset.mem_filter.mpr ⟨hS, hab_S.1, hab_S.2, hwS, fun e' he' => ?_⟩
        rcases hab_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hall e' he'
        · rw [h1, h2]
          rcases hall e' he' with h | h | h
          · left; rw [Finset.pair_comm v u]; exact h
          · right; right; exact h
          · right; left; exact h
    have hSliceK3_le : ∀ e ∈ E, ∀ c ∈ (badNeighOf T part (orient e).1) ∩ (badNeighOf T part (orient e).2),
        (SliceK3 e c).card ≤ 4 * M ^ 3 := by
      intro e heE c hcI
      rcases Finset.mem_inter.mp hcI with ⟨hc1, hc2⟩
      let ab := orient e
      let a := ab.1; let b := ab.2
      rcases (Finset.mem_filter.mp heE).2 with ⟨hlt, hp_ne, hbad⟩
      have hP7_ab : P7.adj (part a) (part b) = true := by
        dsimp [a, b, ab, orient]; split_ifs with h
        · exact h
        · have ht := P7.total (part e.1) (part e.2) hp_ne
          cases h1 : P7.adj (part e.1) (part e.2) <;> cases h2 : P7.adj (part e.2) (part e.1) <;> simp [h1, h2] at h ht ⊢
      have hab_ne : a ≠ b := fun h => by rw [h, P7.irrefl] at hP7_ab; simp at hP7_ab
      have hT_ab : T.adj a b ≠ P7.adj (part a) (part b) := by
        dsimp [a, b, ab, orient]; split_ifs <;> [exact hbad; exact flip_ne_adj T part hp_ne hbad]
      have hpa_c : part a ≠ part c := (Finset.mem_filter.mp hc1).2.1
      have hpb_c : part b ≠ part c := (Finset.mem_filter.mp hc2).2.1
      have hT_ac : T.adj a c ≠ P7.adj (part a) (part c) := (Finset.mem_filter.mp hc1).2.2
      have hT_bc : T.adj b c ≠ P7.adj (part b) (part c) := (Finset.mem_filter.mp hc2).2.2
      have hac_ne : a ≠ c := fun h => hpa_c (by rw [h])
      have hbc_ne : b ≠ c := fun h => hpb_c (by rw [h])
      let F := (SliceK3 e c).image fun S => ((S.erase a).erase b).erase c
      have hcard_eq : (SliceK3 e c).card = F.card := by
        symm; refine Finset.card_image_of_injOn fun S1 hS1 S2 hS2 heq => ?_
        rcases Finset.mem_filter.mp hS1 with ⟨_, ha1, hb1, hc1', _⟩
        rcases Finset.mem_filter.mp hS2 with ⟨_, ha2, hb2, hc2', _⟩
        have hrec : ∀ S : Finset (Fin n), a ∈ S → b ∈ S → c ∈ S →
            insert a (insert b (insert c (((S.erase a).erase b).erase c))) = S := fun S ha hb hc => by
          have hcm : c ∈ (S.erase a).erase b := Finset.mem_erase.mpr ⟨Ne.symm hbc_ne, Finset.mem_erase.mpr ⟨Ne.symm hac_ne, hc⟩⟩
          have hbm : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab_ne, hb⟩
          rw [Finset.insert_erase hcm, Finset.insert_erase hbm, Finset.insert_erase ha]
        rw [← hrec S1 ha1 hb1 hc1', ← hrec S2 ha2 hb2 hc2', heq]
      rw [hcard_eq]
      let isFlip : Fin 6 → Fin 6 → Bool := fun i j => (i == 0 && j == 1) || (i == 0 && j == 2) || (i == 1 && j == 2)
      have h6le : 6 * F.card ≤ 24 * M ^ 3 := by
        refine card_triple_completions_le T part M hM_ge hab_ne hac_ne hbc_ne hP7_ab isFlip 24 ?_ ?_ ?_
        · intro i j hij hj3; dsimp [isFlip]
          have hj1 : (j == 1) = false := beq_false_of_ne (fun h => by rw [h] at hj3; simp at hj3)
          have hj2 : (j == 2) = false := beq_false_of_ne (fun h => by rw [h] at hj3; simp at hj3)
          simp [hj1, hj2]
        · intro σ hσ0 hσ1
          have hne0 : σ.symm (part c) ≠ 0 := fun h => hpa_c (by rw [← hσ0, ← h, σ.apply_symm_apply])
          have hne1 : σ.symm (part c) ≠ 1 := fun h => hpb_c (by rw [← hσ1, ← h, σ.apply_symm_apply])
          have hmem : σ.symm (part c) ∈ (List.finRange 7).filter (fun pw => pw != 0 && pw != 1) := by
            rw [List.mem_filter]; exact ⟨List.mem_finRange _, by simp [hne0, hne1]⟩
          have hok := List.all_eq_true.mp k3_weight_ok (σ.symm (part c)) hmem
          simpa only [decide_eq_true_eq] using hok
        · intro T3 hT3
          rcases Finset.mem_image.mp hT3 with ⟨S, hS, rfl⟩
          rcases Finset.mem_filter.mp hS with ⟨hSL, haS, hbS, hcS, honly⟩
          have hScard : S.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hSL).1).1).1).2
          have hind : T.Induces T6P7 S := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hSL).1).1).2
          have hcm : c ∈ (S.erase a).erase b := Finset.mem_erase.mpr ⟨Ne.symm hbc_ne, Finset.mem_erase.mpr ⟨Ne.symm hac_ne, hcS⟩⟩
          have hbm : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab_ne, hbS⟩
          have hrec : insert a (insert b (insert c (((S.erase a).erase b).erase c))) = S := by
            rw [Finset.insert_erase hcm, Finset.insert_erase hbm, Finset.insert_erase haS]
          have hT3_card : (((S.erase a).erase b).erase c).card = 3 := by
            rw [Finset.card_erase_of_mem hcm, Finset.card_erase_of_mem hbm, Finset.card_erase_of_mem haS, hScard]
          refine ⟨hT3_card, fun h => (Finset.mem_erase.mp (Finset.erase_subset b _ (Finset.erase_subset c _ h))).1 rfl,
            fun h => (Finset.mem_erase.mp (Finset.erase_subset c _ h)).1 rfl,
            Finset.notMem_erase c _, hrec.symm ▸ hind, fun x hx y hy hpxy => ?_⟩
          rw [hrec] at hx hy
          have hne_bool : ∀ u1 u2 : Bool, u1 ≠ u2 → u1 = !u2 := fun u1 u2 h => by cases u1 <;> cases u2 <;> simp at h ⊢
          have hpair_clean : ∀ u1 ∈ S, ∀ u2 ∈ S, part u1 ≠ part u2 →
              ({u1, u2} : Finset (Fin n)) ≠ {a, b} → ({u1, u2} : Finset (Fin n)) ≠ {a, c} → ({u1, u2} : Finset (Fin n)) ≠ {b, c} →
              T.adj u1 u2 = P7.adj (part u1) (part u2) := by
            intro u1 hu1 u2 hu2 hp12 h1 h2 h3
            by_contra hne
            have hu12 : u1 ≠ u2 := fun h => hp12 (by rw [h])
            rcases lt_or_gt_of_ne (fun h => hu12 (Fin.ext h)) with hlt' | hlt'
            · have hm : (u1, u2) ∈ E_in S := Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hp12, hne⟩, hu1, hu2⟩
              rcases honly (u1, u2) hm with h | h | h <;> contradiction
            · have hm : (u2, u1) ∈ E_in S := Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', Ne.symm hp12, flip_ne_adj T part hp12 hne⟩, hu2, hu1⟩
              rcases honly (u2, u1) hm with h | h | h
              · exact h1 (Finset.pair_comm u1 u2 ▸ h)
              · exact h2 (Finset.pair_comm u1 u2 ▸ h)
              · exact h3 (Finset.pair_comm u1 u2 ▸ h)
          dsimp only
          have hpa_b : part a ≠ part b := fun h => by rw [h, P7.irrefl] at hP7_ab; simp at hP7_ab
          by_cases hx_a : x = a
          · subst x
            by_cases hy_b : y = b
            · subst y; simp [hab_ne.symm, isFlip, hne_bool _ _ hT_ab]
            · by_cases hy_c : y = c
              · subst y; simp [hac_ne.symm, hbc_ne.symm, isFlip, hne_bool _ _ hT_ac]
              · have hy_a : y ≠ a := fun h => hpxy (by rw [h])
                simp only [hy_a, hy_b, hy_c, ↓reduceIte]
                exact hpair_clean a hx y hy hpxy
                  (fun h => by have hm : y ∈ ({a, b} : Finset (Fin n)) := (by rw [← h]; simp); simp [hy_a, hy_b] at hm)
                  (fun h => by have hm : y ∈ ({a, c} : Finset (Fin n)) := (by rw [← h]; simp); simp [hy_a, hy_c] at hm)
                  (fun h => by have hm : y ∈ ({b, c} : Finset (Fin n)) := (by rw [← h]; simp); simp [hy_b, hy_c] at hm)
          · by_cases hx_b : x = b
            · subst x
              by_cases hy_a : y = a
              · subst y; simp [hab_ne.symm, isFlip, hne_bool _ _ (flip_ne_adj T part hpa_b hT_ab)]
              · by_cases hy_c : y = c
                · subst y; simp [hab_ne.symm, hac_ne.symm, hbc_ne.symm, isFlip, hne_bool _ _ hT_bc]
                · have hy_b : y ≠ b := fun h => hpxy (by rw [h])
                  simp only [hab_ne.symm, hy_a, hy_b, hy_c, ↓reduceIte]
                  exact hpair_clean b hx y hy hpxy
                    (fun h => by have hm : y ∈ ({a, b} : Finset (Fin n)) := (by rw [← h]; simp); simp [hy_a, hy_b] at hm)
                    (fun h => by have hm : y ∈ ({a, c} : Finset (Fin n)) := (by rw [← h]; simp); simp [hy_a, hy_c] at hm)
                    (fun h => by have hm : y ∈ ({b, c} : Finset (Fin n)) := (by rw [← h]; simp); simp [hy_b, hy_c] at hm)
            · by_cases hx_c : x = c
              · subst x
                by_cases hy_a : y = a
                · subst y; simp [hac_ne.symm, hbc_ne.symm, isFlip, hne_bool _ _ (flip_ne_adj T part hpa_c hT_ac)]
                · by_cases hy_b : y = b
                  · subst y; simp [hab_ne.symm, hac_ne.symm, hbc_ne.symm, isFlip, hne_bool _ _ (flip_ne_adj T part hpb_c hT_bc)]
                  · have hy_c : y ≠ c := fun h => hpxy (by rw [h])
                    simp only [hac_ne.symm, hbc_ne.symm, hy_a, hy_b, hy_c, ↓reduceIte]
                    exact hpair_clean c hx y hy hpxy
                      (fun h => by have hm : y ∈ ({a, b} : Finset (Fin n)) := (by rw [← h]; simp); simp [hy_a, hy_b] at hm)
                      (fun h => by have hm : y ∈ ({a, c} : Finset (Fin n)) := (by rw [← h]; simp); simp [hy_a, hy_c] at hm)
                      (fun h => by have hm : y ∈ ({b, c} : Finset (Fin n)) := (by rw [← h]; simp); simp [hy_b, hy_c] at hm)
              · simp only [hx_a, hx_b, hx_c, ↓reduceIte]
                exact hpair_clean x hx y hy hpxy
                  (fun h => by have hm : x ∈ ({a, b} : Finset (Fin n)) := (by rw [← h]; simp); simp [hx_a, hx_b] at hm)
                  (fun h => by have hm : x ∈ ({a, c} : Finset (Fin n)) := (by rw [← h]; simp); simp [hx_a, hx_c] at hm)
                  (fun h => by have hm : x ∈ ({b, c} : Finset (Fin n)) := (by rw [← h]; simp); simp [hx_b, hx_c] at hm)
      omega
    calc L_k3.card
        ≤ ∑ e ∈ E, ∑ c ∈ (badNeighOf T part (orient e).1) ∩ (badNeighOf T part (orient e).2), (SliceK3 e c).card :=
          le_trans (Finset.card_le_card hcover_k3) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
      _ ≤ ∑ e ∈ E, ∑ _c ∈ (badNeighOf T part (orient e).1) ∩ (badNeighOf T part (orient e).2), 4 * M ^ 3 :=
          Finset.sum_le_sum fun e he => Finset.sum_le_sum fun c hc => hSliceK3_le e he c hc
      _ ≤ ∑ _e ∈ E, Dmax * (4 * M ^ 3) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card Finset.inter_subset_left) (hDmax_ge _))
      _ = 4 * E.card * Dmax * M ^ 3 := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hLoss2_le_nat : Loss2.card ≤ L_disj.card + L_star.card + L_p3.card + L_k3.card := by
    have h1 := Finset.card_le_card hL_cover
    have h2 := Finset.card_union_le (L_disj ∪ L_star ∪ L_p3) L_k3
    have h3 := Finset.card_union_le (L_disj ∪ L_star) L_p3
    have h4 := Finset.card_union_le L_disj L_star
    omega
  have hLoss2_R : (Loss2.card : ℝ) ≤
      (1 / 4 : ℝ) * (E.card : ℝ) ^ 2 * (n : ℝ) ^ 2 +
      (1 / 6 : ℝ) * (E.card : ℝ) * (Dmax : ℝ) ^ 2 * (n : ℝ) ^ 2 +
      8 * (E.card : ℝ) * (Dmax : ℝ) * (M : ℝ) ^ 3 := by
    have hL : (Loss2.card : ℝ) ≤ (L_disj.card : ℝ) + (L_star.card : ℝ) + (L_p3.card : ℝ) + (L_k3.card : ℝ) := by
      exact_mod_cast hLoss2_le_nat
    have hdR : 4 * (L_disj.card : ℝ) ≤ (E.card : ℝ) ^ 2 * (n : ℝ) ^ 2 := by exact_mod_cast hLd_le
    have hsR : 12 * (L_star.card : ℝ) ≤ 2 * (E.card : ℝ) * (Dmax : ℝ) ^ 2 * (n : ℝ) ^ 2 := by exact_mod_cast hLs_le
    have hpR : (L_p3.card : ℝ) ≤ 4 * (E.card : ℝ) * (Dmax : ℝ) * (M : ℝ) ^ 3 := by exact_mod_cast hLp3_le
    have hkR : (L_k3.card : ℝ) ≤ 4 * (E.card : ℝ) * (Dmax : ℝ) * (M : ℝ) ^ 3 := by exact_mod_cast hLk3_le
    linarith
  have hE_ub : (E.card : ℝ) ≤ (1 / 4000 : ℝ) * (n : ℝ) ^ 2 := by linarith
  have hM2_ub : (M : ℝ) ^ 2 ≤ ((87 / 560 : ℝ) * (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg M) hM_leR 2
  have hM3_ub : (M : ℝ) ^ 3 ≤ ((87 / 560 : ℝ) * (n : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg M) hM_leR 3
  have hD2_ub : (Dmax : ℝ) ^ 2 ≤ ((1 / 60 : ℝ) * (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg Dmax) hDmax_leR 2
  have hEM2 : 3 * (E.card : ℝ) * (M : ℝ) ^ 2 ≤ 3 * ((1 / 4000 : ℝ) * (n : ℝ) ^ 2) * ((87 / 560 : ℝ) * (n : ℝ)) ^ 2 := by
    gcongr
  have hDM3 : (Dmax : ℝ) * (M : ℝ) ^ 3 ≤ ((1 / 60 : ℝ) * (n : ℝ)) * ((87 / 560 : ℝ) * (n : ℝ)) ^ 3 := by
    gcongr
  have hLoss2_ub : (Loss2.card : ℝ) ≤
      (E.card : ℝ) * (((1 / 4 : ℝ) * (1 / 4000 : ℝ) + (1 / 6 : ℝ) * (1 / 60 : ℝ) ^ 2 +
        8 * (1 / 60 : ℝ) * (87 / 560 : ℝ) ^ 3) * (n : ℝ) ^ 4) := by
    have h1 : (1 / 4 : ℝ) * (E.card : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤
        (E.card : ℝ) * ((1 / 4 : ℝ) * (1 / 4000 : ℝ) * (n : ℝ) ^ 4) := by
      have hmul : (E.card : ℝ) * (E.card : ℝ) ≤ (E.card : ℝ) * ((1 / 4000 : ℝ) * (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hE_ub (le_of_lt hE_posR)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (pow_nonneg (le_of_lt hn_pos) 2)
      linarith [show (E.card : ℝ) ^ 2 = (E.card : ℝ) * (E.card : ℝ) from sq _,
                show (E.card : ℝ) * ((1 / 4000 : ℝ) * (n : ℝ) ^ 2) * (n : ℝ) ^ 2 =
                  (E.card : ℝ) * ((1 / 4000 : ℝ) * (n : ℝ) ^ 4) by ring]
    have h2 : (1 / 6 : ℝ) * (E.card : ℝ) * (Dmax : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤
        (E.card : ℝ) * ((1 / 6 : ℝ) * (1 / 60 : ℝ) ^ 2 * (n : ℝ) ^ 4) := by
      have : (1 / 6 : ℝ) * (Dmax : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ (1 / 6 : ℝ) * (1 / 60 : ℝ) ^ 2 * (n : ℝ) ^ 4 := by
        nlinarith [pow_nonneg (le_of_lt hn_pos) 2]
      nlinarith
    have h3 : 8 * (E.card : ℝ) * (Dmax : ℝ) * (M : ℝ) ^ 3 ≤
        (E.card : ℝ) * (8 * (1 / 60 : ℝ) * (87 / 560 : ℝ) ^ 3 * (n : ℝ) ^ 4) := by
      have : 8 * ((Dmax : ℝ) * (M : ℝ) ^ 3) ≤ 8 * (1 / 60 : ℝ) * (87 / 560 : ℝ) ^ 3 * (n : ℝ) ^ 4 := by
        linarith [show ((1 / 60 : ℝ) * (n : ℝ)) * ((87 / 560 : ℝ) * (n : ℝ)) ^ 3 =
          (1 / 60 : ℝ) * (87 / 560 : ℝ) ^ 3 * (n : ℝ) ^ 4 by ring]
      nlinarith
    linarith
  have hGain1_lb2 : (Gain1.card : ℝ) ≥
      (E.card : ℝ) * ((5 * (73 / 560 : ℝ) ^ 4 -
        3 * (1 / 4000 : ℝ) * (87 / 560 : ℝ) ^ 2 -
        8 * (1 / 60 : ℝ) * (87 / 560 : ℝ) ^ 3) * (n : ℝ) ^ 4) := by
    have h1 : 3 * (E.card : ℝ) * (M : ℝ) ^ 2 + 8 * (Dmax : ℝ) * (M : ℝ) ^ 3 ≤
        (3 * (1 / 4000 : ℝ) * (87 / 560 : ℝ) ^ 2 + 8 * (1 / 60 : ℝ) * (87 / 560 : ℝ) ^ 3) * (n : ℝ) ^ 4 := by
      linarith [show 3 * ((1 / 4000 : ℝ) * (n : ℝ) ^ 2) * ((87 / 560 : ℝ) * (n : ℝ)) ^ 2 =
          3 * (1 / 4000 : ℝ) * (87 / 560 : ℝ) ^ 2 * (n : ℝ) ^ 4 by ring,
        show ((1 / 60 : ℝ) * (n : ℝ)) * ((87 / 560 : ℝ) * (n : ℝ)) ^ 3 =
          (1 / 60 : ℝ) * (87 / 560 : ℝ) ^ 3 * (n : ℝ) ^ 4 by ring]
    have h2 : 5 * ((73 / 560 : ℝ) * (n : ℝ)) ^ 4 = 5 * (73 / 560 : ℝ) ^ 4 * (n : ℝ) ^ 4 := by ring
    nlinarith
  have hnum :
      (1 / 4 : ℝ) * (1 / 4000 : ℝ) + (1 / 6 : ℝ) * (1 / 60 : ℝ) ^ 2 +
        8 * (1 / 60 : ℝ) * (87 / 560 : ℝ) ^ 3 <
      5 * (73 / 560 : ℝ) ^ 4 -
        3 * (1 / 4000 : ℝ) * (87 / 560 : ℝ) ^ 2 -
        8 * (1 / 60 : ℝ) * (87 / 560 : ℝ) ^ 3 := by norm_num
  have hEn4_pos : (0 : ℝ) < (E.card : ℝ) * (n : ℝ) ^ 4 := mul_pos hE_posR (pow_pos hn_pos 4)
  have hstrictR : (Loss2.card : ℝ) < (Gain1.card : ℝ) := by nlinarith
  exact_mod_cast hstrictR

end Paley7T6Inducibility.Bernstein
