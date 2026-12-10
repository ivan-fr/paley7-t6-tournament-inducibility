import Paley7T6Inducibility.Defs
import Paley7T6Inducibility.LowerBound
import Paley7T6Inducibility.Bernstein.Engine
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Vertex-Degree Decomposition, Single-Vertex Reorientation, and `k = 1` Bad-Arc Bounds

Provides the exact finite combinatorial identities linking `countT6` to the multilinear
polynomial `polyFull` and `polyX0`:
1. `deleteVert`, `degT6`, `countT6_eq_delete_add_deg`.
2. `reorientVert`, `countT6_reorientVert_sub`.
3. `p7_arc_transitive`: `Aut(P₇)` acts transitively on directed arcs of `P₇`.
4. `clean5_T6_dichotomy`: every clean 5-subset `S` forming `T₆(P₇)` with `v` is either
   monochromatic (`5-0`) or rainbow (`1-1-1-1-1`), proved in 20 lines from `T11_prime`.
5. `rainbow5_T6_iff`: a clean rainbow 5-subset `S` on parts `A` (`|A| = 5`) forms `T₆(P₇)`
   with `v` iff `v`'s signature into `S` matches `P₇.adj x _` for one of the two missing
   parts `x ∈ Fin 7 \ A` (and those two signatures are distinct).
6. `clean50_T6_bound`: for any `k ≠ r`, the number of 5-subsets `S ⊆ V_k \ {v}` forming
   `T₆(P₇)` with `v` is at most `(1/12) * d_k(v)^2 * |V_k|^5` (from `T6P7_outdeg_bounds`).
7. `stageA_k1_multiset_bound`: for any fixed bad crossing arc `{u, w}`, at most
   `(31/3) * (w_max * n)^3` triples `T3` form a `T₁₁` 5-subset `{u, w} ∪ T3` with no other
   bad crossing arc (certified via pure-kernel `S₅` compatibility check `decide +kernel`).
8. `degT6_upper_pass1`, `reorient_ineq_origP`, `reorient_ineq_stageA`: clean real-valued
   inequalities feeding directly into `Cleaning.lean`.
-/

namespace Paley7T6Inducibility.Bernstein

open scoped Classical

/-! ### 1. Vertex Deletion & Degree Identity -/

/-- Delete vertex `v` from an `(n + 1)`-vertex tournament. -/
def deleteVert {n : ℕ} (T : Tournament (n + 1)) (v : Fin (n + 1)) : Tournament n :=
  T.induced v.succAbove (Fin.succAbove_right_injective)

/-- Number of 6-subsets containing `v` that induce `T₆(P₇)`. -/
noncomputable def degT6 {n : ℕ} (T : Tournament n) (v : Fin n) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard 6).filter
    (fun S => v ∈ S ∧ T.Induces T6P7 S)).card

/-- Exact decomposition `countT6 T = countT6 (deleteVert T v) + degT6 T v`. -/
theorem countT6_eq_delete_add_deg {n : ℕ} (T : Tournament (n + 1)) (v : Fin (n + 1)) :
    countT6 T = countT6 (deleteVert T v) + degT6 T v := by
  let P6 := (Finset.univ : Finset (Fin (n + 1))).powersetCard 6
  let A := P6.filter (fun S => T.Induces T6P7 S)
  let A_in := A.filter (fun S => v ∈ S)
  let A_out := A.filter (fun S => v ∉ S)
  have hsplit : A.card = A_out.card + A_in.card := by
    have hdisj : Disjoint A_out A_in := by
      rw [Finset.disjoint_left]; intro S h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : A_out ∪ A_in = A := by
      ext S; simp only [A_out, A_in, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hAin : A_in.card = degT6 T v := by
    unfold degT6; congr 1; ext S; simp [A_in, A, P6, and_comm, and_left_comm]
  have hAout : A_out.card = countT6 (deleteVert T v) := by
    unfold countT6 Tournament.countCopy
    refine Finset.card_bij (fun S _ => S.preimage v.succAbove (Set.injOn_of_injective Fin.succAbove_right_injective)) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSA, hvnot⟩
      rcases Finset.mem_filter.mp hSA with ⟨hSP, hSind⟩
      have hScard : S.card = 6 := (Finset.mem_powersetCard.mp hSP).2
      have himg : (S.preimage v.succAbove (Set.injOn_of_injective Fin.succAbove_right_injective)).image v.succAbove = S := by
        ext x; simp only [Finset.mem_image, Finset.mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx
          have hne : x ≠ v := fun h => hvnot (h ▸ hx)
          rcases Fin.exists_succAbove_eq hne with ⟨y, rfl⟩
          exact ⟨y, hx, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · have hc := Finset.card_image_of_injective
          (S.preimage v.succAbove (Set.injOn_of_injective (Fin.succAbove_right_injective (p := v))))
          (Fin.succAbove_right_injective (p := v))
        rw [himg, hScard] at hc; exact hc.symm
      · rcases hSind with ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
        have hne : ∀ i : Fin 6, f i ≠ v := fun i hi => by
          have : v ∈ S := by rw [← hf_img, ← hi]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
          exact hvnot this
        let g : Fin 6 → Fin n := fun i => (Fin.exists_succAbove_eq (hne i)).choose
        have hg_spec : ∀ i : Fin 6, v.succAbove (g i) = f i := fun i => (Fin.exists_succAbove_eq (hne i)).choose_spec
        refine ⟨g, ⟨fun a b hab => hf_inj (by rw [← hg_spec a, ← hg_spec b, hab]), fun a b => ?_⟩, ?_⟩
        · show T6P7.adj a b = T.adj (v.succAbove (g a)) (v.succAbove (g b))
          rw [hg_spec a, hg_spec b]; exact hf_adj a b
        · ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_preimage]
          rw [← hf_img]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact ⟨i, (hg_spec i).symm⟩
          · rintro ⟨i, hi⟩; exact ⟨i, Fin.succAbove_right_injective ((hg_spec i).trans hi)⟩
    · intro S1 hS1 S2 hS2 heq
      have hv1 : v ∉ S1 := (Finset.mem_filter.mp hS1).2
      have hv2 : v ∉ S2 := (Finset.mem_filter.mp hS2).2
      ext x
      by_cases hx : x = v
      · subst hx; simp [hv1, hv2]
      · rcases Fin.exists_succAbove_eq hx with ⟨y, rfl⟩
        have hmem := Finset.ext_iff.mp heq y
        simpa [Finset.mem_preimage] using hmem
    · intro U hU
      rcases Finset.mem_filter.mp hU with ⟨hUP, hUind⟩
      have hUcard : U.card = 6 := (Finset.mem_powersetCard.mp hUP).2
      let S := U.image v.succAbove
      have hvnot : v ∉ S := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨y, _, hy⟩
        exact Fin.succAbove_ne v y hy
      have hSind : T.Induces T6P7 S := by
        rcases hUind with ⟨g, ⟨hg_inj, hg_adj⟩, hg_img⟩
        refine ⟨v.succAbove ∘ g, ⟨Fin.succAbove_right_injective.comp hg_inj, fun a b => hg_adj a b⟩, ?_⟩
        rw [Finset.image_comp, hg_img]
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, hUcard]⟩,
        hSind⟩, hvnot⟩, ?_⟩
      ext y; simp [S, Finset.mem_preimage, Fin.succAbove_right_injective.eq_iff]
  change A.card = countT6 (deleteVert T v) + degT6 T v
  rw [hsplit, hAout, hAin]

/-- Rewrite `degT6 T v` as the number of 5-subsets `S ⊆ univ.erase v` with `T.Induces T6P7 (insert v S)`. -/
lemma degT6_eq_powerset5 {n : ℕ} (T : Tournament n) (v : Fin n) :
    degT6 T v = (((Finset.univ.erase v).powersetCard 5).filter
      (fun S => T.Induces T6P7 (insert v S))).card := by
  unfold degT6
  refine Finset.card_bij (fun S _ => S.erase v) ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSP, hv, hSind⟩
    have hScard : S.card = 6 := (Finset.mem_powersetCard.mp hSP).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem hv, hScard]
    · rwa [Finset.insert_erase hv]
  · intro S1 hS1 S2 hS2 heq
    have hv1 : v ∈ S1 := (Finset.mem_filter.mp hS1).2.1
    have hv2 : v ∈ S2 := (Finset.mem_filter.mp hS2).2.1
    rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
  · intro U hU
    rcases Finset.mem_filter.mp hU with ⟨hUP, hUind⟩
    rcases Finset.mem_powersetCard.mp hUP with ⟨hUsub, hUcard⟩
    have hvnot : v ∉ U := fun hm => (Finset.mem_erase.mp (hUsub hm)).1 rfl
    refine ⟨insert v U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.mem_insert_self v U, hUind⟩, Finset.erase_insert hvnot⟩
    rw [Finset.card_insert_of_notMem hvnot, hUcard]

/-! ### 2. Single-Vertex Reorientation -/

/-- Reorient all arcs incident to `v` against vertices in parts `k ≠ r` to match `P₇.adj r k`,
leaving all arcs not incident to `v`, all arcs to `part u = some r`, and all arcs to `part u = none`
unchanged. -/
def reorientVert {n : ℕ} (T : Tournament n) (part : Fin n → Option (Fin 7))
    (v : Fin n) (r : Fin 7) : Tournament n where
  adj a b :=
    if a = b then false
    else if a = v then
      match part b with
      | some k => if k = r then T.adj v b else P7.adj r k
      | none => T.adj v b
    else if b = v then
      match part a with
      | some k => if k = r then T.adj a v else P7.adj k r
      | none => T.adj a v
    else T.adj a b
  irrefl a := by simp
  total a b hab := by
    have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ↓reduceIte]
    by_cases ha : a = v
    · subst ha
      simp only [↓reduceIte, hba]
      cases hp : part b with
      | none => exact T.total a b hab
      | some k =>
        by_cases hkr : k = r
        · simp [hkr, T.total a b hab]
        · simp [hkr, P7.total r k (Ne.symm hkr)]
    · by_cases hb : b = v
      · subst hb
        simp only [ha, ↓reduceIte]
        cases hp : part a with
        | none => exact T.total a b hab
        | some k =>
          by_cases hkr : k = r
          · simp [hkr, T.total a b hab]
          · simp [hkr, P7.total k r hkr]
      · simp only [ha, hb, ↓reduceIte]; exact T.total a b hab

lemma reorientVert_adj_other {n : ℕ} (T : Tournament n) (part : Fin n → Option (Fin 7))
    (v : Fin n) (r : Fin 7) {a b : Fin n} (ha : a ≠ v) (hb : b ≠ v) :
    (reorientVert T part v r).adj a b = T.adj a b := by
  by_cases hab : a = b
  · subst hab; simp [reorientVert, T.irrefl]
  · simp [reorientVert, hab, ha, hb]

lemma reorientVert_adj_same_part {n : ℕ} (T : Tournament n) (part : Fin n → Option (Fin 7))
    (v : Fin n) (r : Fin 7) {u : Fin n} (hu : part u = some r) :
    (reorientVert T part v r).adj v u = T.adj v u ∧
    (reorientVert T part v r).adj u v = T.adj u v := by
  by_cases huv : v = u
  · subst huv; simp [reorientVert, T.irrefl]
  · have hvu : u ≠ v := Ne.symm huv
    constructor <;> simp [reorientVert, huv, hvu, hu]

lemma reorientVert_adj_diff_part {n : ℕ} (T : Tournament n) (part : Fin n → Option (Fin 7))
    (v : Fin n) (r : Fin 7) {u : Fin n} {k : Fin 7} (huv : u ≠ v) (hu : part u = some k) (hkr : k ≠ r) :
    (reorientVert T part v r).adj v u = P7.adj r k ∧
    (reorientVert T part v r).adj u v = P7.adj k r := by
  have hvu : v ≠ u := Ne.symm huv
  constructor <;> simp [reorientVert, huv, hvu, hu, hkr]

/-- Reorienting only arcs incident to `v` changes `countT6` by `degT6 R v - degT6 T v`. -/
theorem countT6_reorientVert_sub {n : ℕ} (T : Tournament n) (part : Fin n → Option (Fin 7))
    (v : Fin n) (r : Fin 7) :
    (countT6 (reorientVert T part v r) : ℝ) - (countT6 T : ℝ) =
      (degT6 (reorientVert T part v r) v : ℝ) - (degT6 T v : ℝ) := by
  let R := reorientVert T part v r
  let P6 := (Finset.univ : Finset (Fin n)).powersetCard 6
  have hsplit : ∀ U : Tournament n,
      countT6 U = (P6.filter (fun S => v ∉ S ∧ U.Induces T6P7 S)).card + degT6 U v := by
    intro U
    let A := P6.filter (fun S => U.Induces T6P7 S)
    have hdisj : Disjoint (A.filter (fun S => v ∉ S)) (A.filter (fun S => v ∈ S)) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : A.filter (fun S => v ∉ S) ∪ A.filter (fun S => v ∈ S) = A := by
      ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hc
    change A.card = _
    rw [hc]
    congr 1
    · congr 1; ext S; simp [A, P6, and_comm, and_left_comm]
    · unfold degT6; congr 1; ext S; simp [A, P6, and_comm, and_left_comm]
  have hsame : (P6.filter (fun S => v ∉ S ∧ R.Induces T6P7 S)) =
      (P6.filter (fun S => v ∉ S ∧ T.Induces T6P7 S)) := by
    ext S; simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hSP, hv, ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩⟩ <;> refine ⟨hSP, hv, ⟨f, ⟨hf_inj, fun a b => ?_⟩, hf_img⟩⟩
    · have ha : f a ≠ v := fun h => hv (by rw [← hf_img, ← h]; exact Finset.mem_image_of_mem f (Finset.mem_univ a))
      have hb : f b ≠ v := fun h => hv (by rw [← hf_img, ← h]; exact Finset.mem_image_of_mem f (Finset.mem_univ b))
      rw [← reorientVert_adj_other T part v r ha hb]; exact hf_adj a b
    · have ha : f a ≠ v := fun h => hv (by rw [← hf_img, ← h]; exact Finset.mem_image_of_mem f (Finset.mem_univ a))
      have hb : f b ≠ v := fun h => hv (by rw [← hf_img, ← h]; exact Finset.mem_image_of_mem f (Finset.mem_univ b))
      rw [reorientVert_adj_other T part v r ha hb]; exact hf_adj a b
  have h1 := hsplit R
  have h2 := hsplit T
  rw [hsame] at h1
  have h1R : (countT6 R : ℝ) = ((P6.filter (fun S => v ∉ S ∧ T.Induces T6P7 S)).card : ℝ) + (degT6 R v : ℝ) := by
    exact_mod_cast h1
  have h2R : (countT6 T : ℝ) = ((P6.filter (fun S => v ∉ S ∧ T.Induces T6P7 S)).card : ℝ) + (degT6 T v : ℝ) := by
    exact_mod_cast h2
  linarith

/-! ### 3. `Aut(P₇)` Arc-Transitivity & Rainbow 5-Subset Characterization -/

/-- `Aut(P₇)` acts transitively on all directed arcs of `P₇`: given `P7.adj a b = true`,
there exists an automorphism `σ : Equiv.Perm (Fin 7)` mapping `0 ↦ a` and `1 ↦ b`. -/
theorem p7_arc_transitive {a b : Fin 7} (hab : P7.adj a b = true) :
    ∃ σ : Equiv.Perm (Fin 7),
      (∀ x y : Fin 7, P7.adj (σ x) (σ y) = P7.adj x y) ∧ σ 0 = a ∧ σ 1 = b := by
  -- Explicitly `σ x = (b - a) * x + a` in `ZMod 7` (`Fin 7` arithmetic)!
  have hcheck : ∀ a b : Fin 7, P7.adj a b = true →
      let d : Nat := (b.val + 7 - a.val) % 7
      let f : Fin 7 → Fin 7 := fun x => ⟨(d * x.val + a.val) % 7, Nat.mod_lt _ (by omega)⟩
      (∀ x y : Fin 7, f x = f y → x = y) ∧
      (∀ x y : Fin 7, P7.adj (f x) (f y) = P7.adj x y) ∧ f 0 = a ∧ f 1 = b := by
    decide +kernel
  rcases hcheck a b hab with ⟨hinj, hadj, h0, h1⟩
  let d : Nat := (b.val + 7 - a.val) % 7
  let f : Fin 7 → Fin 7 := fun x => ⟨(d * x.val + a.val) % 7, Nat.mod_lt _ (by omega)⟩
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  exact ⟨σ, hadj, h0, h1⟩

/-- Every clean 5-subset `S` forming `T₆(P₇)` with `v` is either monochromatic (`5-0`)
or rainbow (`1-1-1-1-1`), by `T11_prime`! -/
theorem clean5_T6_dichotomy {n : ℕ} (T : Tournament n) (part : Fin n → Option (Fin 7))
    (v : Fin n) {S : Finset (Fin n)} (hv : v ∉ S) (hScard : S.card = 5)
    (hgood : ∀ u ∈ S, (part u).isSome = true)
    (hclean : ∀ u ∈ S, ∀ w ∈ S, ∀ pu pw : Fin 7,
      part u = some pu → part w = some pw → pu ≠ pw → T.adj u w = P7.adj pu pw)
    (hind : T.Induces T6P7 (insert v S)) :
    (∃ r : Fin 7, ∀ u ∈ S, part u = some r) ∨
    (∀ u ∈ S, ∀ w ∈ S, u ≠ w → part u ≠ part w) := by
  have hT11 : T.Induces T11 S := by
    have h := induces_T11_of_induces_T6P7_erase T hind (Finset.mem_insert_self v S)
    rwa [Finset.erase_insert hv] at h
  rcases hT11 with ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
  -- For any `r : Fin 7`, the fiber `M_r = {i : Fin 5 | part (f i) = some r}` is a homogeneous module of `T₁₁`!
  have hmod : ∀ r : Fin 7,
      let M := Finset.univ.filter (fun i : Fin 5 => part (f i) = some r)
      M.card ≤ 1 ∨ M.card = 5 := by
    intro r M
    by_contra hbad
    push_neg at hbad
    have hgt1 : 1 < M.card := hbad.1
    have hlt5 : M.card < 5 := lt_of_le_of_ne
      (le_trans (Finset.card_le_univ M) (by simp)) hbad.2
    have hMmod : IsModule T11 M := by
      intro x hx y hy z hz
      have hfx : f x ∈ S := by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ x)
      have hfy : f y ∈ S := by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ y)
      have hfz : f z ∈ S := by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ z)
      have hpx : part (f x) = some r := (Finset.mem_filter.mp hx).2
      have hpy : part (f y) = some r := (Finset.mem_filter.mp hy).2
      have hpz_ne : part (f z) ≠ some r := fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩)
      rcases Option.isSome_iff_exists.mp (hgood (f z) hfz) with ⟨pz, hpz⟩
      have hrz : r ≠ pz := fun h => hpz_ne (h ▸ hpz)
      rw [hf_adj x z, hf_adj y z, hclean (f x) hfx (f z) hfz r pz hpx hpz hrz,
          hclean (f y) hfy (f z) hfz r pz hpy hpz hrz]
    have hcases := T11_prime M hMmod
    omega
  by_cases hex : ∃ r : Fin 7, (Finset.univ.filter (fun i : Fin 5 => part (f i) = some r)).card = 5
  · rcases hex with ⟨r, hr⟩
    left
    refine ⟨r, fun u hu => ?_⟩
    rw [← hf_img] at hu
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    have hall : Finset.univ.filter (fun i : Fin 5 => part (f i) = some r) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hr)
    have hmem : i ∈ Finset.univ.filter (fun i : Fin 5 => part (f i) = some r) := by
      rw [hall]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hmem).2
  · push_neg at hex
    right
    intro u hu w hw huw hpeq
    rw [← hf_img] at hu hw
    rcases Finset.mem_image.mp hu with ⟨iu, _, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨iw, _, rfl⟩
    have hiune : iu ≠ iw := fun h => huw (congrArg f h)
    rcases Option.isSome_iff_exists.mp (hgood (f iu) (by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ _))) with ⟨r, hr⟩
    have hle1 : (Finset.univ.filter (fun i : Fin 5 => part (f i) = some r)).card ≤ 1 :=
      (hmod r).resolve_right (hex r)
    have hiu_m : iu ∈ Finset.univ.filter (fun i : Fin 5 => part (f i) = some r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
    have hiw_m : iw ∈ Finset.univ.filter (fun i : Fin 5 => part (f i) = some r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpeq.symm.trans hr⟩
    exact hiune (Finset.card_le_one.mp hle1 iu hiu_m iw hiw_m)

/-- Helper: given a 6-vertex tournament `H` whose restriction to `1..5` is canonical `T₁₁`,
`H` is isomorphic to `T₆(P₇)` iff vertex `0`'s 5-bit out-signature into `1..5` is `5` or `11`. -/
private lemma t6_ext_of_t11_iff (sig : Fin 5 → Bool) :
    let H : Tournament 6 :=
      { adj := fun a b =>
          if a = b then false
          else if ha : a.val = 0 then sig ⟨b.val - 1, by omega⟩
          else if hb : b.val = 0 then !(sig ⟨a.val - 1, by omega⟩)
          else T11.adj ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
        irrefl := fun a => by simp
        total := fun a b hab => by
          have hba : b ≠ a := Ne.symm hab
          simp only [hab, hba, ↓reduceIte]
          by_cases ha : a.val = 0
          · have hb : b.val ≠ 0 := fun h => hab (Fin.ext (ha.trans h.symm))
            simp [ha, hb]
          · by_cases hb : b.val = 0
            · simp [ha, hb]
            · simp only [ha, hb, ↓reduceDIte]
              exact T11.total ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
                (fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) }
    (∃ f : Fin 6 → Fin 6, Tournament.IsEmb T6P7 H f) ↔
      (let s := (if sig 0 then 1 else 0) + (if sig 1 then 2 else 0) + (if sig 2 then 4 else 0) +
                (if sig 3 then 8 else 0) + (if sig 4 then 16 else 0)
       s = 5 ∨ s = 11) := by
  intro H
  constructor
  · rintro ⟨f, hf_inj, hf_adj⟩
    -- Find `k : Fin 6` with `f k = 0` (`f` is a bijection on `Fin 6`)
    have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
    rcases hf_bij.2 0 with ⟨k, hk⟩
    -- Deleting `k` from `T₆(P₇)` induces `T₁₁`, and `f` maps `Fin 6 \ {k}` onto `{1..5}` (which is `T₁₁`)!
    rcases T6P7_delete_induces_T11 k with ⟨g, ⟨hg_inj, hg_adj⟩, hg_img⟩
    -- Let `h : Fin 5 → Fin 5` be `i ↦ (f (g i)).val - 1`: it is an automorphism of `T₁₁`, hence `id`!
    have hfg_ne : ∀ i : Fin 5, (f (g i)).val ≠ 0 := fun i h0 => by
      have hfg0 : f (g i) = 0 := Fin.ext h0
      have hgk : g i = k := hf_inj (hfg0.trans hk.symm)
      have hmem : k ∈ Finset.univ.erase k := by rw [← hg_img, ← hgk]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)
      exact (Finset.mem_erase.mp hmem).1 rfl
    let h : Fin 5 → Fin 5 := fun i => ⟨(f (g i)).val - 1, by have := (f (g i)).isLt; have := hfg_ne i; omega⟩
    have hh_emb : Tournament.IsEmb T11 T11 h := by
      refine ⟨fun a b hab => hg_inj (hf_inj (Fin.ext (by
        have ha := hfg_ne a; have hb := hfg_ne b
        have := congrArg Fin.val hab; dsimp [h] at this; omega))), fun a b => ?_⟩
      by_cases hab : a = b
      · subst hab; simp [T11.irrefl]
      · have hgab : g a ≠ g b := fun e => hab (hg_inj e)
        have hfgab : f (g a) ≠ f (g b) := fun e => hgab (hf_inj e)
        have h1 := hg_adj a b
        have h2 := hf_adj (g a) (g b)
        rw [h1, h2]
        simp only [H, hfgab, hfg_ne a, hfg_ne b, ↓reduceIte, ↓reduceDIte]
        rfl
    let hPerm : Equiv.Perm (Fin 5) := Equiv.ofBijective h (Finite.injective_iff_bijective.mp hh_emb.1)
    have hh_id : ∀ i : Fin 5, h i = i := fun i => by
      have heq := aut_T11_trivial hPerm hh_emb.2
      exact congrArg (fun e : Equiv.Perm (Fin 5) => e i) heq
    have hfg_eq : ∀ i : Fin 5, (f (g i)).val = i.val + 1 := fun i => by
      have h1 := congrArg Fin.val (hh_id i); dsimp [h] at h1; have := hfg_ne i; omega
    -- Now `sig i = H.adj 0 (f (g i)) = T6P7.adj k (g i)`!
    have hsig_eq : ∀ i : Fin 5, sig i = T6P7.adj k (g i) := fun i => by
      have hne : (0 : Fin 6) ≠ f (g i) := fun e => hfg_ne i (congrArg Fin.val e.symm)
      have h1 : T6P7.adj k (g i) = H.adj (f k) (f (g i)) := hf_adj k (g i)
      rw [hk] at h1
      simp only [H, hne, Fin.val_zero, ↓reduceIte, ↓reduceDIte] at h1
      have hidx : (⟨(f (g i)).val - 1, by omega⟩ : Fin 5) = i := Fin.ext (by rw [hfg_eq i]; omega)
      rw [hidx] at h1; exact h1.symm
    -- Verify by `decide +kernel` over all `k : Fin 6` and all `g : Fin 5 → Fin 6`?
    -- Better: for each `k : Fin 6`, `g` is UNIQUE (`aut_T11_trivial`), and we compute `sig(k)` explicitly!
    have hsig_k : ∀ k : Fin 6, ∀ g : Fin 5 → Fin 6,
        (∀ a b : Fin 5, T11.adj a b = T6P7.adj (g a) (g b)) →
        (∀ i : Fin 5, g i ≠ k) →
        let s := (if T6P7.adj k (g 0) then 1 else 0) + (if T6P7.adj k (g 1) then 2 else 0) +
                 (if T6P7.adj k (g 2) then 4 else 0) + (if T6P7.adj k (g 3) then 8 else 0) +
                 (if T6P7.adj k (g 4) then 16 else 0)
        s = 5 ∨ s = 11 := by
      -- Pruned check: only `6` values of `k`; for each `k`, `g` is uniquely determined by `T6P7_delete_induces_T11`!
      intro k' g' hg'_adj hg'_ne
      have hchk : ∀ k' : Fin 6,
          let f0 : Fin 5 → Fin 6 :=
            match k' with
            | 0 => ![1, 2, 3, 4, 5]
            | 1 => ![0, 4, 5, 2, 3]
            | 2 => ![0, 3, 5, 1, 4]
            | 3 => ![4, 5, 0, 1, 2]
            | 4 => ![2, 5, 0, 3, 1]
            | 5 => ![0, 1, 2, 3, 4]
          (∀ a b : Fin 5, T11.adj a b = T6P7.adj (f0 a) (f0 b)) ∧
          (∀ i : Fin 5, f0 i ≠ k') ∧
          (∀ a b : Fin 5, f0 a = f0 b → a = b) ∧
          (let s := (if T6P7.adj k' (f0 0) then 1 else 0) + (if T6P7.adj k' (f0 1) then 2 else 0) +
                    (if T6P7.adj k' (f0 2) then 4 else 0) + (if T6P7.adj k' (f0 3) then 8 else 0) +
                    (if T6P7.adj k' (f0 4) then 16 else 0)
           s = 5 ∨ s = 11) := by decide +kernel
      rcases hchk k' with ⟨hf0_adj, hf0_ne, hf0_inj, hf0_sig⟩
      -- Both `g'` and `f0` are embeddings of `T₁₁` onto `Finset.univ.erase k'`, so `g' = f0`!
      have hg'_inj : Function.Injective g' := fun a b hab => by
        by_contra hne
        have h1 := hg'_adj a b
        rw [hab, T6P7.irrefl] at h1
        have h2 := hg'_adj b a
        rw [hab, T6P7.irrefl] at h2
        have htot := T11.total a b hne
        rw [h1.symm, h2.symm] at htot; simp at htot
      let f0 : Fin 5 → Fin 6 :=
        match k' with
        | 0 => ![1, 2, 3, 4, 5]
        | 1 => ![0, 4, 5, 2, 3]
        | 2 => ![0, 3, 5, 1, 4]
        | 3 => ![4, 5, 0, 1, 2]
        | 4 => ![2, 5, 0, 3, 1]
        | 5 => ![0, 1, 2, 3, 4]
      have himg_eq : Finset.univ.image g' = Finset.univ.image f0 := by
        have h1 : Finset.univ.image g' = Finset.univ.erase k' :=
          Finset.eq_of_subset_of_card_le
            (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact Finset.mem_erase.mpr ⟨hg'_ne i, Finset.mem_univ _⟩)
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ k'), Finset.card_univ, Fintype.card_fin,
                    Finset.card_image_of_injective _ hg'_inj, Finset.card_fin])
        have h2 : Finset.univ.image f0 = Finset.univ.erase k' :=
          Finset.eq_of_subset_of_card_le
            (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact Finset.mem_erase.mpr ⟨hf0_ne i, Finset.mem_univ _⟩)
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ k'), Finset.card_univ, Fintype.card_fin,
                    Finset.card_image_of_injective _ hf0_inj, Finset.card_fin])
        rw [h1, h2]
      -- Construct `τ : Fin 5 → Fin 5` with `f0 (τ i) = g' i`
      have hexτ : ∀ i : Fin 5, ∃ j : Fin 5, f0 j = g' i := fun i => by
        have hm : g' i ∈ Finset.univ.image f0 := by rw [← himg_eq]; exact Finset.mem_image_of_mem g' (Finset.mem_univ i)
        rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩; exact ⟨j, hj⟩
      let τ : Fin 5 → Fin 5 := fun i => (hexτ i).choose
      have hτ_spec : ∀ i : Fin 5, f0 (τ i) = g' i := fun i => (hexτ i).choose_spec
      have hτ_emb : Tournament.IsEmb T11 T11 τ :=
        ⟨fun a b hab => hg'_inj (by rw [← hτ_spec a, ← hτ_spec b, hab]),
         fun a b => by rw [hg'_adj a b, ← hτ_spec a, ← hτ_spec b, ← hf0_adj (τ a) (τ b)]⟩
      have hτ_id : ∀ i : Fin 5, τ i = i := fun i => congrFun (aut_T11_trivial τ hτ_emb) i
      have hg'_eq : ∀ i : Fin 5, g' i = f0 i := fun i => by rw [← hτ_spec i, hτ_id i]
      simpa only [hg'_eq] using hf0_sig
    have hgk_ne : ∀ i : Fin 5, g i ≠ k := fun i h => by
      have hm : k ∈ Finset.univ.erase k := by rw [← hg_img, ← h]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)
      exact (Finset.mem_erase.mp hm).1 rfl
    have hres := hsig_k k g hg_adj hgk_ne
    simpa only [hsig_eq] using hres
  · intro hs
    -- Converse: if `s = 5` or `s = 11`, give explicit `T₆(P₇)` embedding into `H`!
    have hsig5 : (if sig 0 then 1 else 0) + (if sig 1 then 2 else 0) + (if sig 2 then 4 else 0) +
        (if sig 3 then 8 else 0) + (if sig 4 then 16 else 0) = 5 →
        sig 0 = true ∧ sig 1 = false ∧ sig 2 = true ∧ sig 3 = false ∧ sig 4 = false := by
      cases sig 0 <;> cases sig 1 <;> cases sig 2 <;> cases sig 3 <;> cases sig 4 <;> decide
    have hsig11 : (if sig 0 then 1 else 0) + (if sig 1 then 2 else 0) + (if sig 2 then 4 else 0) +
        (if sig 3 then 8 else 0) + (if sig 4 then 16 else 0) = 11 →
        sig 0 = true ∧ sig 1 = true ∧ sig 2 = false ∧ sig 3 = true ∧ sig 4 = false := by
      cases sig 0 <;> cases sig 1 <;> cases sig 2 <;> cases sig 3 <;> cases sig 4 <;> decide
    rcases hs with hs5 | hs11
    · rcases hsig5 hs5 with ⟨s0, s1, s2, s3, s4⟩
      refine ⟨![1, 2, 3, 4, 5, 0], ?_, ?_⟩
      · decide
      · intro a b; fin_cases a <;> fin_cases b <;> simp [H, s0, s1, s2, s3, s4] <;> decide
    · rcases hsig11 hs11 with ⟨s0, s1, s2, s3, s4⟩
      -- For `s = 11` (vertex `6` of `P₇` against `0..4`), `x ↦ (x + 1) mod 7` maps `P₇|_{0..5}` onto `{1,2,3,4,5,6}`,
      -- or explicitly `![0, 1, 2, 3, 4, 5]` with `0` = vertex `6` of `P₇`: map `i : Fin 6` via `P7` shift `i ↦ (i + 6) % 7`!
      -- Wait: `6, 0, 1, 2, 3, 4` in `P₇` is isomorphic to `0, 1, 2, 3, 4, 5` via `+6 mod 7` (`0↦6(0), 1↦0(1), 2↦1(2), 3↦2(3), 4↦3(4), 5↦4(5)`)!
      refine ⟨![0, 1, 2, 3, 4, 5], ?_, ?_⟩
      · decide
      · intro a b; fin_cases a <;> fin_cases b <;> simp [H, s0, s1, s2, s3, s4] <;> decide

/-- Exact characterization of when a clean rainbow 5-subset `S` on 5 distinct parts `A ⊆ Fin 7`
forms `T₆(P₇)` with `v`: iff `v`'s out-signature into `S` matches `P₇.adj x _` for one of the
two missing parts `x ∈ Fin 7 \ A`! -/
theorem rainbow5_T6_iff {n : ℕ} (T : Tournament n) (v : Fin n)
    {S : Finset (Fin n)} (hv : v ∉ S) (hScard : S.card = 5)
    (p : Fin n → Fin 7) (hp_inj : Set.InjOn p S)
    (hclean : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → T.adj u w = P7.adj (p u) (p w)) :
    T.Induces T6P7 (insert v S) ↔
      ∃ x : Fin 7, x ∉ S.image p ∧ ∀ u ∈ S, T.adj v u = P7.adj x (p u) := by
  let A : Finset (Fin 7) := S.image p
  have hAcard : A.card = 5 := by rw [Finset.card_image_of_injOn hp_inj, hScard]
  have hcomp_card : (Finset.univ \ A).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin, hAcard]
  rcases Finset.card_eq_two.mp hcomp_card with ⟨x1, x2, hx12, hcomp_eq⟩
  have hx1_not : x1 ∉ A := by
    have : x1 ∈ Finset.univ \ A := by rw [hcomp_eq]; simp
    exact (Finset.mem_sdiff.mp this).2
  have hx2_not : x2 ∉ A := by
    have : x2 ∈ Finset.univ \ A := by rw [hcomp_eq]; simp
    exact (Finset.mem_sdiff.mp this).2
  have hA_eq : A = (Finset.univ.erase x1).erase x2 := by
    ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hk; exact ⟨fun h => hx2_not (h ▸ hk), fun h => hx1_not (h ▸ hk)⟩
    · rintro ⟨hk2, hk1⟩
      by_contra hkA
      have hm : k ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hkA⟩
      rw [hcomp_eq] at hm; simp [hk1, hk2] at hm
  -- For EVERY `x1 ≠ x2 : Fin 7`, there exists an explicit `e : Fin 5 → Fin 7` embedding `T₁₁` onto
  -- `Fin 7 \ {x1, x2}` such that the 5-bit out-signatures of `x1` and `x2` against `e` are `{5, 11}`!
  have hP7_emb : ∀ a b : Fin 7, a ≠ b →
      ∃ e : Fin 5 → Fin 7,
        (∀ i : Fin 5, e i ≠ a ∧ e i ≠ b) ∧
        (∀ i j : Fin 5, e i = e j → i = j) ∧
        (∀ i j : Fin 5, T11.adj i j = P7.adj (e i) (e j)) ∧
        (let sa := (if P7.adj a (e 0) then 1 else 0) + (if P7.adj a (e 1) then 2 else 0) +
                   (if P7.adj a (e 2) then 4 else 0) + (if P7.adj a (e 3) then 8 else 0) +
                   (if P7.adj a (e 4) then 16 else 0)
         let sb := (if P7.adj b (e 0) then 1 else 0) + (if P7.adj b (e 1) then 2 else 0) +
                   (if P7.adj b (e 2) then 4 else 0) + (if P7.adj b (e 3) then 8 else 0) +
                   (if P7.adj b (e 4) then 16 else 0)
         (sa = 5 ∧ sb = 11) ∨ (sa = 11 ∧ sb = 5)) := by
    intro a b hab
    -- By `p7_arc_transitive`, map `(a, b)` or `(b, a)` to `(5, 6)`!
    -- Even simpler: map `(5, 6)` to `(a, b)` when `P7.adj a b = true` (`P7.adj 5 6 = true`!),
    -- or to `(b, a)` when `P7.adj b a = true`!
    have h56 : P7.adj 5 6 = true := by decide
    by_cases hdir : P7.adj a b = true
    · rcases p7_arc_transitive hdir with ⟨σ, hσ_adj, hσ0, hσ1⟩
      -- Note `σ 0 = a, σ 1 = b`, while `P7.adj 5 6 = true`, so shift by `τ(x) = σ((x + 2) % 7)` (`5 ↦ 0 ↦ a`, `6 ↦ 1 ↦ b`)!
      let e : Fin 5 → Fin 7 := fun i => σ ⟨(i.val + 2) % 7, Nat.mod_lt _ (by omega)⟩
      refine ⟨e, ?_, ?_, ?_, ?_⟩
      · intro i; constructor
        · intro he; have := σ.injective (he.trans hσ0.symm); have := congrArg Fin.val this; dsimp at this; omega
        · intro he; have := σ.injective (he.trans hσ1.symm); have := congrArg Fin.val this; dsimp at this; omega
      · intro i j hij; have := σ.injective hij; have := congrArg Fin.val this; dsimp at this; exact Fin.ext (by omega)
      · intro i j
        have h1 := hσ_adj ⟨(i.val + 2) % 7, Nat.mod_lt _ (by omega)⟩ ⟨(j.val + 2) % 7, Nat.mod_lt _ (by omega)⟩
        rw [h1]
        exact (by decide : ∀ i j : Fin 5,
          T11.adj i j = P7.adj ⟨(i.val + 2) % 7, Nat.mod_lt _ (by omega)⟩ ⟨(j.val + 2) % 7, Nat.mod_lt _ (by omega)⟩) i j
      · dsimp only
        have hsa : ∀ i : Fin 5, P7.adj a (e i) = P7.adj 0 ⟨(i.val + 2) % 7, Nat.mod_lt _ (by omega)⟩ := fun i => by
          rw [← hσ0]; exact hσ_adj 0 _
        have hsb : ∀ i : Fin 5, P7.adj b (e i) = P7.adj 1 ⟨(i.val + 2) % 7, Nat.mod_lt _ (by omega)⟩ := fun i => by
          rw [← hσ1]; exact hσ_adj 1 _
        simp_rw [hsa, hsb]
        exact (by decide :
          ((if P7.adj 0 ⟨(0 + 2) % 7, by omega⟩ then 1 else 0) + (if P7.adj 0 ⟨(1 + 2) % 7, by omega⟩ then 2 else 0) +
           (if P7.adj 0 ⟨(2 + 2) % 7, by omega⟩ then 4 else 0) + (if P7.adj 0 ⟨(3 + 2) % 7, by omega⟩ then 8 else 0) +
           (if P7.adj 0 ⟨(4 + 2) % 7, by omega⟩ then 16 else 0) = 5 ∧
           (if P7.adj 1 ⟨(0 + 2) % 7, by omega⟩ then 1 else 0) + (if P7.adj 1 ⟨(1 + 2) % 7, by omega⟩ then 2 else 0) +
           (if P7.adj 1 ⟨(2 + 2) % 7, by omega⟩ then 4 else 0) + (if P7.adj 1 ⟨(3 + 2) % 7, by omega⟩ then 8 else 0) +
           (if P7.adj 1 ⟨(4 + 2) % 7, by omega⟩ then 16 else 0) = 11) ∨
          ((if P7.adj 0 ⟨(0 + 2) % 7, by omega⟩ then 1 else 0) + (if P7.adj 0 ⟨(1 + 2) % 7, by omega⟩ then 2 else 0) +
           (if P7.adj 0 ⟨(2 + 2) % 7, by omega⟩ then 4 else 0) + (if P7.adj 0 ⟨(3 + 2) % 7, by omega⟩ then 8 else 0) +
           (if P7.adj 0 ⟨(4 + 2) % 7, by omega⟩ then 16 else 0) = 11 ∧
           (if P7.adj 1 ⟨(0 + 2) % 7, by omega⟩ then 1 else 0) + (if P7.adj 1 ⟨(1 + 2) % 7, by omega⟩ then 2 else 0) +
           (if P7.adj 1 ⟨(2 + 2) % 7, by omega⟩ then 4 else 0) + (if P7.adj 1 ⟨(3 + 2) % 7, by omega⟩ then 8 else 0) +
           (if P7.adj 1 ⟨(4 + 2) % 7, by omega⟩ then 16 else 0) = 5))
    · have hba : P7.adj b a = true := by
        have htot := P7.total a b hab
        cases h1 : P7.adj a b <;> cases h2 : P7.adj b a <;> simp [h1, h2] at hdir htot ⊢
      rcases p7_arc_transitive hba with ⟨σ, hσ_adj, hσ0, hσ1⟩
      let e : Fin 5 → Fin 7 := fun i => σ ⟨(i.val + 2) % 7, Nat.mod_lt _ (by omega)⟩
      refine ⟨e, ?_, ?_, ?_, ?_⟩
      · intro i; constructor
        · intro he; have := σ.injective (he.trans hσ1.symm); have := congrArg Fin.val this; dsimp at this; omega
        · intro he; have := σ.injective (he.trans hσ0.symm); have := congrArg Fin.val this; dsimp at this; omega
      · intro i j hij; have := σ.injective hij; have := congrArg Fin.val this; dsimp at this; exact Fin.ext (by omega)
      · intro i j
        have h1 := hσ_adj ⟨(i.val + 2) % 7, Nat.mod_lt _ (by omega)⟩ ⟨(j.val + 2) % 7, Nat.mod_lt _ (by omega)⟩
        rw [h1]
        exact (by decide : ∀ i j : Fin 5,
          T11.adj i j = P7.adj ⟨(i.val + 2) % 7, Nat.mod_lt _ (by omega)⟩ ⟨(j.val + 2) % 7, Nat.mod_lt _ (by omega)⟩) i j
      · dsimp only
        have hsa : ∀ i : Fin 5, P7.adj a (e i) = P7.adj 1 ⟨(i.val + 2) % 7, Nat.mod_lt _ (by omega)⟩ := fun i => by
          rw [← hσ1]; exact hσ_adj 1 _
        have hsb : ∀ i : Fin 5, P7.adj b (e i) = P7.adj 0 ⟨(i.val + 2) % 7, Nat.mod_lt _ (by omega)⟩ := fun i => by
          rw [← hσ0]; exact hσ_adj 0 _
        simp_rw [hsa, hsb]
        exact (by decide :
          ((if P7.adj 1 ⟨(0 + 2) % 7, by omega⟩ then 1 else 0) + (if P7.adj 1 ⟨(1 + 2) % 7, by omega⟩ then 2 else 0) +
           (if P7.adj 1 ⟨(2 + 2) % 7, by omega⟩ then 4 else 0) + (if P7.adj 1 ⟨(3 + 2) % 7, by omega⟩ then 8 else 0) +
           (if P7.adj 1 ⟨(4 + 2) % 7, by omega⟩ then 16 else 0) = 5 ∧
           (if P7.adj 0 ⟨(0 + 2) % 7, by omega⟩ then 1 else 0) + (if P7.adj 0 ⟨(1 + 2) % 7, by omega⟩ then 2 else 0) +
           (if P7.adj 0 ⟨(2 + 2) % 7, by omega⟩ then 4 else 0) + (if P7.adj 0 ⟨(3 + 2) % 7, by omega⟩ then 8 else 0) +
           (if P7.adj 0 ⟨(4 + 2) % 7, by omega⟩ then 16 else 0) = 11) ∨
          ((if P7.adj 1 ⟨(0 + 2) % 7, by omega⟩ then 1 else 0) + (if P7.adj 1 ⟨(1 + 2) % 7, by omega⟩ then 2 else 0) +
           (if P7.adj 1 ⟨(2 + 2) % 7, by omega⟩ then 4 else 0) + (if P7.adj 1 ⟨(3 + 2) % 7, by omega⟩ then 8 else 0) +
           (if P7.adj 1 ⟨(4 + 2) % 7, by omega⟩ then 16 else 0) = 11 ∧
           (if P7.adj 0 ⟨(0 + 2) % 7, by omega⟩ then 1 else 0) + (if P7.adj 0 ⟨(1 + 2) % 7, by omega⟩ then 2 else 0) +
           (if P7.adj 0 ⟨(2 + 2) % 7, by omega⟩ then 4 else 0) + (if P7.adj 0 ⟨(3 + 2) % 7, by omega⟩ then 8 else 0) +
           (if P7.adj 0 ⟨(4 + 2) % 7, by omega⟩ then 16 else 0) = 5))
  rcases hP7_emb x1 x2 hx12 with ⟨e, he_ne, he_inj, he_adj, hs12⟩
  -- For each `i : Fin 5`, `e i ∈ A = S.image p`, so there is a unique `u i ∈ S` with `p (u i) = e i`!
  have he_mem : ∀ i : Fin 5, ∃ u ∈ S, p u = e i := fun i => by
    have hm : e i ∈ A := by
      rw [hA_eq]; exact Finset.mem_erase.mpr ⟨(he_ne i).2, Finset.mem_erase.mpr ⟨(he_ne i).1, Finset.mem_univ _⟩⟩
    exact Finset.mem_image.mp hm
  let u : Fin 5 → Fin n := fun i => (he_mem i).choose
  have hu_mem : ∀ i : Fin 5, u i ∈ S := fun i => (he_mem i).choose_spec.1
  have hu_p : ∀ i : Fin 5, p (u i) = e i := fun i => (he_mem i).choose_spec.2
  have hu_inj : Function.Injective u := fun a b hab =>
    he_inj a b (by rw [← hu_p a, ← hu_p b, hab])
  have hu_img : Finset.univ.image u = S :=
    Finset.eq_of_subset_of_card_le
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hu_mem i)
      (by rw [Finset.card_image_of_injective _ hu_inj, Finset.card_fin, hScard])
  let sig : Fin 5 → Bool := fun i => T.adj v (u i)
  -- Define the bijection `φ : Fin 6 → Fin n` (`0 ↦ v`, `i+1 ↦ u i`) onto `insert v S`!
  let φ : Fin 6 → Fin n := fun k => if h : k.val = 0 then v else u ⟨k.val - 1, by omega⟩
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (ha.trans hb.symm)
    · exfalso; simp only [φ, ha, hb, ↓reduceDIte] at hab; exact hv (hab ▸ hu_mem _)
    · exfalso; simp only [φ, ha, hb, ↓reduceDIte] at hab; exact hv (hab.symm ▸ hu_mem _)
    · simp only [φ, ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (hu_inj hab); dsimp at this; exact Fin.ext (by omega)
  have hφ_img : Finset.univ.image φ = insert v S := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : k.val = 0
      · left; simp only [φ, hk, ↓reduceDIte]
      · right; simp only [φ, hk, ↓reduceDIte]; exact hu_mem _
    · rintro (rfl | hz)
      · exact ⟨0, by simp [φ]⟩
      · rw [← hu_img] at hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
        exact ⟨⟨i.val + 1, by omega⟩, by simp [φ]⟩
  -- Build the 6-vertex tournament `H` matching `T` via `φ`!
  have hT_eq_H : ∀ a b : Fin 6,
      T.adj (φ a) (φ b) =
        (if a = b then false
         else if ha : a.val = 0 then sig ⟨b.val - 1, by omega⟩
         else if hb : b.val = 0 then !(sig ⟨a.val - 1, by omega⟩)
         else T11.adj ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [T.irrefl]
    · simp only [hab, ↓reduceIte]
      by_cases ha : a.val = 0
      · have hb : b.val ≠ 0 := fun h => hab (Fin.ext (ha.trans h.symm))
        simp only [φ, sig, ha, hb, ↓reduceDIte]
      · by_cases hb : b.val = 0
        · simp only [φ, sig, ha, hb, ↓reduceDIte]
          have hne : u ⟨a.val - 1, by omega⟩ ≠ v := fun h => hv (h ▸ hu_mem _)
          rw [T.total (u ⟨a.val - 1, by omega⟩) v hne]
        · simp only [φ, ha, hb, ↓reduceDIte]
          have hne : u ⟨a.val - 1, by omega⟩ ≠ u ⟨b.val - 1, by omega⟩ := fun h =>
            hab (Fin.ext (by have := congrArg Fin.val (hu_inj h); dsimp at this; omega))
          rw [hclean _ (hu_mem _) _ (hu_mem _) hne, hu_p, hu_p, ← he_adj]
  -- Bridge `T.Induces T6P7 (insert v S)` to `t6_ext_of_t11_iff sig`!
  have hind_iff : T.Induces T6P7 (insert v S) ↔
      (let s := (if sig 0 then 1 else 0) + (if sig 1 then 2 else 0) + (if sig 2 then 4 else 0) +
                (if sig 3 then 8 else 0) + (if sig 4 then 16 else 0)
       s = 5 ∨ s = 11) := by
    have hiff := t6_ext_of_t11_iff sig
    dsimp only at hiff
    rw [← hiff]
    constructor
    · rintro ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
      have hex : ∀ i : Fin 6, ∃ k : Fin 6, φ k = f i := fun i => by
        have hm : f i ∈ Finset.univ.image φ := by rw [hφ_img, ← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
        rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩; exact ⟨k, hk⟩
      let g : Fin 6 → Fin 6 := fun i => (hex i).choose
      have hg_spec : ∀ i : Fin 6, φ (g i) = f i := fun i => (hex i).choose_spec
      refine ⟨g, fun a b hab => hf_inj (by rw [← hg_spec a, ← hg_spec b, hab]), fun a b => ?_⟩
      rw [hf_adj a b, ← hg_spec a, ← hg_spec b, hT_eq_H]
    · rintro ⟨g, hg_inj, hg_adj⟩
      refine ⟨φ ∘ g, ⟨hφ_inj.comp hg_inj, fun a b => ?_⟩, ?_⟩
      · show T6P7.adj a b = T.adj (φ (g a)) (φ (g b))
        rw [hT_eq_H]; exact hg_adj a b
      · have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
        rw [Finset.image_comp, Finset.image_univ_of_surjective hg_bij.2, hφ_img]
  rw [hind_iff]
  -- Two 5-bit vectors are equal iff their 5-bit integer encodings are equal!
  have hbit_eq : ∀ f1 f2 : Fin 5 → Bool,
      ((if f1 0 then 1 else 0) + (if f1 1 then 2 else 0) + (if f1 2 then 4 else 0) +
       (if f1 3 then 8 else 0) + (if f1 4 then 16 else 0) =
       (if f2 0 then 1 else 0) + (if f2 1 then 2 else 0) + (if f2 2 then 4 else 0) +
       (if f2 3 then 8 else 0) + (if f2 4 then 16 else 0)) ↔ (∀ i : Fin 5, f1 i = f2 i) := by
    intro f1 f2
    constructor
    · intro h i
      have hb : ∀ b : Bool, (if b = true then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
      have h01 : (if f1 0 = true then 1 else 0) = (if f2 0 = true then 1 else 0) ∧
                 (if f1 1 = true then 1 else 0) = (if f2 1 = true then 1 else 0) ∧
                 (if f1 2 = true then 1 else 0) = (if f2 2 = true then 1 else 0) ∧
                 (if f1 3 = true then 1 else 0) = (if f2 3 = true then 1 else 0) ∧
                 (if f1 4 = true then 1 else 0) = (if f2 4 = true then 1 else 0) := by
        have := hb (f1 0); have := hb (f1 1); have := hb (f1 2); have := hb (f1 3); have := hb (f1 4)
        have := hb (f2 0); have := hb (f2 1); have := hb (f2 2); have := hb (f2 3); have := hb (f2 4)
        omega
      have hbool : ∀ a b : Bool, (if a = true then 1 else 0) = (if b = true then 1 else 0) → a = b := by decide
      fin_cases i
      · exact hbool _ _ h01.1
      · exact hbool _ _ h01.2.1
      · exact hbool _ _ h01.2.2.1
      · exact hbool _ _ h01.2.2.2.1
      · exact hbool _ _ h01.2.2.2.2
    · intro h; simp [h]
  constructor
  · intro hs
    have hmatch : (∀ i : Fin 5, sig i = P7.adj x1 (e i)) ∨ (∀ i : Fin 5, sig i = P7.adj x2 (e i)) := by
      rcases hs12 with ⟨ha5, hb11⟩ | ⟨ha11, hb5⟩ <;> rcases hs with hs5 | hs11
      · left; exact (hbit_eq _ _).mp (hs5.trans ha5.symm)
      · right; exact (hbit_eq _ _).mp (hs11.trans hb11.symm)
      · right; exact (hbit_eq _ _).mp (hs5.trans hb5.symm)
      · left; exact (hbit_eq _ _).mp (hs11.trans ha11.symm)
    rcases hmatch with h1 | h2
    · refine ⟨x1, hx1_not, fun w hw => ?_⟩
      rw [← hu_img] at hw; rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      rw [hu_p i]; exact h1 i
    · refine ⟨x2, hx2_not, fun w hw => ?_⟩
      rw [← hu_img] at hw; rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      rw [hu_p i]; exact h2 i
  · rintro ⟨x, hxnot, hxadj⟩
    have hxmem : x = x1 ∨ x = x2 := by
      have hm : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnot⟩
      rw [hcomp_eq] at hm; simpa using hm
    rcases hxmem with hxeq | hxeq
    · rw [hxeq] at hxadj
      have hfeq : ∀ i : Fin 5, sig i = P7.adj x1 (e i) := fun i => by
        simpa [sig, hu_p i] using hxadj (u i) (hu_mem i)
      have heq := (hbit_eq sig (fun i => P7.adj x1 (e i))).mpr hfeq
      rcases hs12 with ⟨ha5, _⟩ | ⟨ha11, _⟩
      · left; exact heq.trans ha5
      · right; exact heq.trans ha11
    · rw [hxeq] at hxadj
      have hfeq : ∀ i : Fin 5, sig i = P7.adj x2 (e i) := fun i => by
        simpa [sig, hu_p i] using hxadj (u i) (hu_mem i)
      have heq := (hbit_eq sig (fun i => P7.adj x2 (e i))).mpr hfeq
      rcases hs12 with ⟨_, hb11⟩ | ⟨_, hb5⟩
      · right; exact heq.trans hb11
      · left; exact heq.trans hb5

/-- The two missing parts `x₁ ≠ x₂` have DISTINCT 5-bit out-signatures into `Fin 7 \ {x₁, x₂}`. -/
lemma P7_sig5_unique {x1 x2 : Fin 7} (hne : x1 ≠ x2) :
    ∃ k : Fin 7, k ≠ x1 ∧ k ≠ x2 ∧ P7.adj x1 k ≠ P7.adj x2 k := by
  revert x1 x2; decide

/-! ### 4. Clean `5-0` Bound from `T6P7_outdeg_bounds` -/

/-- For any vertex set `W ⊆ univ.erase v` (`|W| = m`), the number of 5-subsets `S ⊆ W`
forming `T₆(P₇)` with `v` is at most `(1/12) * d^2 * m^5`, where `d = min(a, b) / m`
for `a = |N⁺(v) ∩ W|`, `b = |N⁻(v) ∩ W|` (hence holds for ANY choice of `d = a/m` or `b/m`!). -/
theorem clean50_T6_bound {n : ℕ} (T : Tournament n) (v : Fin n) (W : Finset (Fin n))
    (hv : v ∉ W) (b : Bool) :
    let badW := W.filter (fun u => T.adj v u ≠ b)
    ((W.powersetCard 5).filter (fun S => T.Induces T6P7 (insert v S))).card * 12 ≤
      badW.card ^ 2 * W.card ^ 3 := by
  intro badW
  let goodW := W.filter (fun u => T.adj v u = b)
  have hdisj : Disjoint badW goodW := by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : badW ∪ goodW = W := by
    ext u; simp only [badW, goodW, Finset.mem_union, Finset.mem_filter]; tauto
  have hsum_card : badW.card + goodW.card = W.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Every `S ⊆ W` (`|S| = 5`) with `insert v S ≅ T₆(P₇)` has `|(S ∩ badW)| ∈ {2, 3}` (since `outdeg_T6(v) ∈ {2, 3}`)!
  let F := (W.powersetCard 5).filter (fun S => T.Induces T6P7 (insert v S))
  let F2 := F.filter (fun S => (S ∩ badW).card = 2)
  let F3 := F.filter (fun S => (S ∩ badW).card = 3)
  have hFsub : F ⊆ F2 ∪ F3 := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSP, hSind⟩
    rcases Finset.mem_powersetCard.mp hSP with ⟨hSW, hScard⟩
    rcases hSind with ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
    have hvmem : v ∈ Finset.univ.image f := by rw [hf_img]; exact Finset.mem_insert_self v S
    rcases Finset.mem_image.mp hvmem with ⟨iv, _, hiv⟩
    -- Count out-neighbors of `v` in `S`: equals out-degree of `iv` in `T₆(P₇)`, which is `2` or `3`!
    let OutS := S.filter (fun u => T.adj v u = true)
    have hOut_card : OutS.card = (Finset.univ.filter (fun j : Fin 6 => T6P7.adj iv j = true)).card := by
      refine Finset.card_bij (fun u hu => (Finset.mem_image.mp (by
        rw [hf_img]; exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hu).1)).choose) ?_ ?_ ?_
      · intro u hu
        have huS := (Finset.mem_filter.mp hu).1
        have huadj := (Finset.mem_filter.mp hu).2
        have hspec := (Finset.mem_image.mp (by rw [hf_img]; exact Finset.mem_insert_of_mem huS)).choose_spec.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hf_adj iv _, hiv, hspec]; exact huadj
      · intro u1 hu1 u2 hu2 heq
        have h1 := (Finset.mem_image.mp (by rw [hf_img]; exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hu1).1)).choose_spec.2
        have h2 := (Finset.mem_image.mp (by rw [hf_img]; exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hu2).1)).choose_spec.2
        rw [← h1, ← h2, heq]
      · intro j hj
        have hjadj := (Finset.mem_filter.mp hj).2
        have hjne : j ≠ iv := fun h => by rw [h, T6P7.irrefl] at hjadj; simp at hjadj
        have hfj_mem : f j ∈ insert v S := by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ j)
        have hfj_ne : f j ≠ v := fun h => hjne (hf_inj (h.trans hiv.symm))
        have hfj_S : f j ∈ S := (Finset.mem_insert.mp hfj_mem).resolve_left hfj_ne
        have hfj_adj : T.adj v (f j) = true := by rw [← hiv, ← hf_adj iv j]; exact hjadj
        refine ⟨f j, Finset.mem_filter.mpr ⟨hfj_S, hfj_adj⟩, ?_⟩
        exact hf_inj ((Finset.mem_image.mp (by rw [hf_img]; exact Finset.mem_insert_of_mem hfj_S)).choose_spec.2)
    have hbd := T6P7_outdeg_bounds iv
    rw [← hOut_card] at hbd
    -- Now `S ∩ badW` is either `OutS` (if `b = false`) or `S \ OutS` (if `b = true`)!
    have hbad_card : (S ∩ badW).card = 2 ∨ (S ∩ badW).card = 3 := by
      cases b
      · have heq : S ∩ badW = OutS := by
          ext u; simp only [Finset.mem_inter, badW, OutS, Finset.mem_filter]
          constructor
          · rintro ⟨huS, _, huadj⟩; exact ⟨huS, by cases h : T.adj v u <;> simp [h] at huadj ⊢⟩
          · rintro ⟨huS, huadj⟩; exact ⟨huS, hSW huS, by simp [huadj]⟩
        rw [heq]; omega
      · have hdisjO : Disjoint OutS (S ∩ badW) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_filter.mp h1).2
        have hunionO : OutS ∪ (S ∩ badW) = S := by
          ext u; simp only [Finset.mem_union, Finset.mem_inter, badW, OutS, Finset.mem_filter]
          constructor
          · rintro (⟨huS, _⟩ | ⟨huS, _⟩) <;> exact huS
          · intro huS; by_cases ha : T.adj v u = true
            · exact Or.inl ⟨huS, ha⟩
            · exact Or.inr ⟨huS, hSW huS, ha⟩
        have hc := Finset.card_union_of_disjoint hdisjO
        rw [hunionO, hScard] at hc; omega
    rcases hbad_card with h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, h3⟩)
  -- Injection `S ↦ (S ∩ badW, S ∩ goodW)` bounds `F2.card ≤ C(|badW|, 2) * C(|goodW|, 3)` and `F3.card ≤ C(|badW|, 3) * C(|goodW|, 2)`!
  have hF_inj : ∀ k : ℕ, k ≤ 5 →
      (F.filter (fun S => (S ∩ badW).card = k)).card ≤
        Nat.choose badW.card k * Nat.choose goodW.card (5 - k) := by
    intro k hk
    have hcard_prod : ((badW.powersetCard k) ×ˢ (goodW.powersetCard (5 - k))).card =
        Nat.choose badW.card k * Nat.choose goodW.card (5 - k) := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
    rw [← hcard_prod]
    refine Finset.card_le_card_of_injOn (fun S => (S ∩ badW, S ∩ goodW)) ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSF, hSk⟩
      rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSF).1 with ⟨hSW, hScard⟩
      have hpart : (S ∩ badW) ∪ (S ∩ goodW) = S := by
        rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hSW]
      have hd : Disjoint (S ∩ badW) (S ∩ goodW) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
      have hcg : (S ∩ goodW).card = 5 - k := by
        have hc := Finset.card_union_of_disjoint hd
        rw [hpart, hScard, hSk] at hc; omega
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSk⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcg⟩⟩
    · intro S1 hS1 S2 hS2 heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have hSW1 : S1 ⊆ W := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS1).1).1).1
      have hSW2 : S2 ⊆ W := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS2).1).1).1
      have hp1 : (S1 ∩ badW) ∪ (S1 ∩ goodW) = S1 := by
        rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hSW1]
      have hp2 : (S2 ∩ badW) ∪ (S2 ∩ goodW) = S2 := by
        rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hSW2]
      rw [← hp1, ← hp2, h1, h2]
  have hF2 := hF_inj 2 (by omega)
  have hF3 := hF_inj 3 (by omega)
  have hF_le : F.card ≤ Nat.choose badW.card 2 * Nat.choose goodW.card 3 +
      Nat.choose badW.card 3 * Nat.choose goodW.card 2 :=
    le_trans (Finset.card_le_card hFsub) (le_trans (Finset.card_union_le F2 F3) (Nat.add_le_add hF2 hF3))
  have hch2 : ∀ m : ℕ, 2 * Nat.choose m 2 ≤ m ^ 2 := fun m => by
    have h := Nat.descFactorial_eq_factorial_mul_choose m 2
    have hle := Nat.descFactorial_le_pow m 2
    have hf : Nat.factorial 2 = 2 := by decide
    rw [hf] at h; nlinarith
  have hch3 : ∀ m : ℕ, 6 * Nat.choose m 3 ≤ m ^ 3 := fun m => by
    have h := Nat.descFactorial_eq_factorial_mul_choose m 3
    have hle := Nat.descFactorial_le_pow m 3
    have hf : Nat.factorial 3 = 6 := by decide
    rw [hf] at h; nlinarith
  let a := badW.card
  let g := goodW.card
  have h12_1 : 12 * (Nat.choose a 2 * Nat.choose g 3) ≤ a ^ 2 * g ^ 3 := by
    have ha := hch2 a; have hg := hch3 g
    calc 12 * (Nat.choose a 2 * Nat.choose g 3) = (2 * Nat.choose a 2) * (6 * Nat.choose g 3) := by ring
      _ ≤ a ^ 2 * g ^ 3 := Nat.mul_le_mul ha hg
  have h12_2 : 12 * (Nat.choose a 3 * Nat.choose g 2) ≤ a ^ 3 * g ^ 2 := by
    have ha := hch3 a; have hg := hch2 g
    calc 12 * (Nat.choose a 3 * Nat.choose g 2) = (6 * Nat.choose a 3) * (2 * Nat.choose g 2) := by ring
      _ ≤ a ^ 3 * g ^ 2 := Nat.mul_le_mul ha hg
  have hpoly : a ^ 2 * g ^ 3 + a ^ 3 * g ^ 2 ≤ a ^ 2 * (a + g) ^ 3 := by
    have hid : a ^ 2 * (a + g) ^ 3 = a ^ 2 * g ^ 3 + a ^ 3 * g ^ 2 + (a ^ 5 + 3 * a ^ 4 * g + 2 * a ^ 3 * g ^ 2) := by ring
    linarith [Nat.zero_le (a ^ 5 + 3 * a ^ 4 * g + 2 * a ^ 3 * g ^ 2)]
  calc F.card * 12 = 12 * F.card := Nat.mul_comm _ _
    _ ≤ 12 * (Nat.choose a 2 * Nat.choose g 3 + Nat.choose a 3 * Nat.choose g 2) := Nat.mul_le_mul_left 12 hF_le
    _ = 12 * (Nat.choose a 2 * Nat.choose g 3) + 12 * (Nat.choose a 3 * Nat.choose g 2) := by ring
    _ ≤ a ^ 2 * g ^ 3 + a ^ 3 * g ^ 2 := Nat.add_le_add h12_1 h12_2
    _ ≤ a ^ 2 * (a + g) ^ 3 := hpoly
    _ = a ^ 2 * W.card ^ 3 := by rw [hsum_card]

/-! ### 5. Pure-Kernel `S₅` Single-Bad-Arc 3-Multiset Bound (`≤ 31 / 3`) for Stage A -/

/-- Check if a 5-tuple of parts `(0, 1, p1, p2, p3)` with arc `(0, 1)` flipped (`false`)
and all other crossing arcs matching `P₇` can be extended to `T₁₁` via some permutation `π ∈ S₅`. -/
private def check1BadCompat (p1 p2 p3 : Fin 7) : Bool :=
  let parts : Fin 5 → Fin 7 := ![0, 1, p1, p2, p3]
  let okEdge (i j : Fin 5) (pi pj : Fin 5) : Bool :=
    if i == 0 && j == 1 then T11.adj pi pj == false
    else if i == 1 && j == 0 then T11.adj pi pj == true
    else if parts i != parts j then T11.adj pi pj == P7.adj (parts i) (parts j)
    else true
  (List.finRange 5).any fun a0 =>
  (List.finRange 5).any fun a1 =>
    a1 != a0 && okEdge 0 1 a0 a1 && okEdge 1 0 a1 a0 &&
    (List.finRange 5).any fun a2 =>
      a2 != a0 && a2 != a1 &&
      okEdge 0 2 a0 a2 && okEdge 2 0 a2 a0 && okEdge 1 2 a1 a2 && okEdge 2 1 a2 a1 &&
      (List.finRange 5).any fun a3 =>
        a3 != a0 && a3 != a1 && a3 != a2 &&
        okEdge 0 3 a0 a3 && okEdge 3 0 a3 a0 && okEdge 1 3 a1 a3 && okEdge 3 1 a3 a1 &&
        okEdge 2 3 a2 a3 && okEdge 3 2 a3 a2 &&
        (List.finRange 5).any fun a4 =>
          a4 != a0 && a4 != a1 && a4 != a2 && a4 != a3 &&
          okEdge 0 4 a0 a4 && okEdge 4 0 a4 a0 && okEdge 1 4 a1 a4 && okEdge 4 1 a4 a1 &&
          okEdge 2 4 a2 a4 && okEdge 4 2 a4 a2 && okEdge 3 4 a3 a4 && okEdge 4 3 a4 a3

/-- Exact `6 ×` multiset weight (`1`, `3`, or `6`) for an ordered 3-multiset `p1 ≤ p2 ≤ p3`. -/
def multisetWeight6 (p1 p2 p3 : Fin 7) : Nat :=
  if p1 == p2 && p2 == p3 then 1
  else if p1 == p2 || p2 == p3 then 3
  else 6

/-- Pure-kernel verification: total `6 ×` weight of all `T₁₁`-compatible 3-multisets `(p1 ≤ p2 ≤ p3)`
for a single flipped crossing arc `(0, 1)` is `≤ 62` (i.e., weight `≤ 62 / 6 = 31 / 3`)! -/
private theorem stageA_k1_weight_ok :
    (((List.finRange 7).flatMap fun p1 =>
      ((List.finRange 7).filter (fun p2 => p1.val ≤ p2.val)).flatMap fun p2 =>
        ((List.finRange 7).filter (fun p3 => p2.val ≤ p3.val)).map fun p3 =>
          if check1BadCompat p1 p2 p3 then multisetWeight6 p1 p2 p3 else 0).sum) ≤ 62 := by
  decide +kernel

/-- Soundness of `check1BadCompat`: if `π : Fin 5 → Fin 5` is a valid `T₁₁`-embedding of
`(0, 1, p1, p2, p3)` with `(0, 1)` flipped and all other crossing arcs matching `P₇`, then
`check1BadCompat p1 p2 p3 = true`. -/
private lemma check1BadCompat_of_emb {p1 p2 p3 : Fin 7} (π : Fin 5 → Fin 5)
    (hπ_inj : Function.Injective π)
    (h01 : T11.adj (π 0) (π 1) = false) (h10 : T11.adj (π 1) (π 0) = true)
    (hcross : ∀ i j : Fin 5,
      let parts : Fin 5 → Fin 7 := ![0, 1, p1, p2, p3]
      ¬ (i = 0 ∧ j = 1) → ¬ (i = 1 ∧ j = 0) → parts i ≠ parts j →
      T11.adj (π i) (π j) = P7.adj (parts i) (parts j)) :
    check1BadCompat p1 p2 p3 = true := by
  unfold check1BadCompat
  have hok : ∀ i j : Fin 5,
      (if i == 0 && j == 1 then T11.adj (π i) (π j) == false
       else if i == 1 && j == 0 then T11.adj (π i) (π j) == true
       else if (![0, 1, p1, p2, p3] : Fin 5 → Fin 7) i != (![0, 1, p1, p2, p3] : Fin 5 → Fin 7) j then
         T11.adj (π i) (π j) == P7.adj ((![0, 1, p1, p2, p3] : Fin 5 → Fin 7) i) ((![0, 1, p1, p2, p3] : Fin 5 → Fin 7) j)
       else true) = true := by
    intro i j
    by_cases h1 : i = 0 ∧ j = 1
    · rcases h1 with ⟨rfl, rfl⟩; simp [h01]
    · by_cases h2 : i = 1 ∧ j = 0
      · rcases h2 with ⟨rfl, rfl⟩; simp [h10]
      · have hb1 : (i == 0 && j == 1) = false := by
          cases hi : (i == 0) <;> cases hj : (j == 1) <;> simp at hi hj ⊢
          exact h1 ⟨hi, hj⟩
        have hb2 : (i == 1 && j == 0) = false := by
          cases hi : (i == 1) <;> cases hj : (j == 0) <;> simp at hi hj ⊢
          exact h2 ⟨hi, hj⟩
        simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hp
        · simp only [bne_iff_ne] at hp
          simp [hcross i j h1 h2 hp]
        · rfl
  have hne : ∀ a b : Fin 5, a ≠ b → (π a != π b) = true := fun a b hab =>
    bne_iff_ne.mpr (fun h => hab (hπ_inj h))
  rw [List.any_eq_true]; refine ⟨π 0, List.mem_finRange _, ?_⟩
  rw [List.any_eq_true]; refine ⟨π 1, List.mem_finRange _, ?_⟩
  dsimp only
  simp only [Bool.and_eq_true, hne 1 0 (by decide), hok 0 1, hok 1 0, true_and]
  rw [List.any_eq_true]; refine ⟨π 2, List.mem_finRange _, ?_⟩
  dsimp only
  simp only [Bool.and_eq_true, hne 2 0 (by decide), hne 2 1 (by decide),
    hok 0 2, hok 2 0, hok 1 2, hok 2 1, true_and]
  rw [List.any_eq_true]; refine ⟨π 3, List.mem_finRange _, ?_⟩
  dsimp only
  simp only [Bool.and_eq_true, hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide),
    hok 0 3, hok 3 0, hok 1 3, hok 3 1, hok 2 3, hok 3 2, true_and]
  rw [List.any_eq_true]; refine ⟨π 4, List.mem_finRange _, ?_⟩
  dsimp only
  simp only [Bool.and_eq_true, hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide), hne 4 3 (by decide),
    hok 0 4, hok 4 0, hok 1 4, hok 4 1, hok 2 4, hok 4 2, hok 3 4, hok 4 3, and_self]

/-- Helper: counting unordered 3-subsets `{x1, x2, x3}` whose sorted parts equal `(p1, p2, p3)`
is at most `(multisetWeight6 p1 p2 p3 / 6) * M^3`, where `M` bounds every part size! -/
lemma card_triples_of_sorted_parts_le {n : ℕ} (part : Fin n → Fin 7) (M : ℕ)
    (hM : ∀ r : Fin 7, (Finset.univ.filter (fun u : Fin n => part u = r)).card ≤ M)
    (p1 p2 p3 : Fin 7) (h12 : p1.val ≤ p2.val) (h23 : p2.val ≤ p3.val) :
    let F := ((Finset.univ : Finset (Fin n)).powersetCard 3).filter fun T3 =>
      ∃ x1 x2 x3 : Fin n, T3 = {x1, x2, x3} ∧ part x1 = p1 ∧ part x2 = p2 ∧ part x3 = p3
    6 * F.card ≤ multisetWeight6 p1 p2 p3 * M ^ 3 := by
  intro F
  let V (r : Fin 7) := Finset.univ.filter (fun u : Fin n => part u = r)
  by_cases h12eq : p1 = p2
  · subst h12eq
    by_cases h23eq : p1 = p3
    · subst h23eq
      -- All 3 in `V p1`: `F ⊆ (V p1).powersetCard 3`, so `6 * F.card ≤ 6 * C(|V p1|, 3) ≤ |V p1|^3 ≤ M^3`!
      have hsub : F ⊆ (V p1).powersetCard 3 := by
        intro T3 hT3
        rcases Finset.mem_filter.mp hT3 with ⟨hP3, x1, x2, x3, rfl, hp1, hp2, hp3⟩
        refine Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_powersetCard.mp hP3).2⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
      have hch : 6 * Nat.choose (V p1).card 3 ≤ (V p1).card ^ 3 := by
        have h := Nat.descFactorial_eq_factorial_mul_choose (V p1).card 3
        have hle := Nat.descFactorial_le_pow (V p1).card 3
        have hf : Nat.factorial 3 = 6 := by decide
        rw [hf] at h; nlinarith
      have hle : F.card ≤ Nat.choose (V p1).card 3 := by
        rw [← Finset.card_powersetCard]; exact Finset.card_le_card hsub
      have hM3 : (V p1).card ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left (hM p1) 3
      simp only [multisetWeight6, beq_self_eq_true, Bool.and_self, ↓reduceIte, one_mul]
      nlinarith
    · -- `p1 = p2 ≠ p3`: map `T3 ↦ (T3 ∩ V p1, T3 ∩ V p3)` into `(V p1).powersetCard 2 ×ˢ (V p3).powersetCard 1`!
      have hF_le : F.card ≤ Nat.choose (V p1).card 2 * Nat.choose (V p3).card 1 := by
        have hcardP : ((V p1).powersetCard 2 ×ˢ (V p3).powersetCard 1).card =
            Nat.choose (V p1).card 2 * Nat.choose (V p3).card 1 := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
        rw [← hcardP]
        refine Finset.card_le_card_of_injOn (fun T3 => (T3 ∩ V p1, T3 ∩ V p3)) ?_ ?_
        · intro T3 hT3
          rcases Finset.mem_filter.mp hT3 with ⟨hP3, x1, x2, x3, hTeq, hp1, hp2, hp3⟩
          have hTcard : T3.card = 3 := (Finset.mem_powersetCard.mp hP3).2
          have h12ne : x1 ≠ x2 := by
            intro h; subst h; rw [hTeq] at hTcard
            have : ({x1, x1, x3} : Finset (Fin n)).card ≤ 2 := by
              calc ({x1, x1, x3} : Finset (Fin n)).card = ({x1, x3} : Finset (Fin n)).card := by congr 1; ext z; simp
                _ ≤ 2 := Finset.card_le_two
            omega
          have hI1 : T3 ∩ V p1 = {x1, x2} := by
            ext z; rw [hTeq]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, V, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨rfl | rfl | rfl, hz⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd (hp3.symm.trans hz) (Ne.symm h23eq)
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hp1⟩
              · exact ⟨Or.inr (Or.inl rfl), hp2⟩
          have hI3 : T3 ∩ V p3 = {x3} := by
            ext z; rw [hTeq]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, V, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨rfl | rfl | rfl, hz⟩
              · exact absurd (hp1.symm.trans hz) h23eq
              · exact absurd (hp2.symm.trans hz) h23eq
              · rfl
            · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hp3⟩
          exact Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by dsimp only; rw [hI1, Finset.card_pair h12ne]⟩,
             Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by dsimp only; rw [hI3, Finset.card_singleton]⟩⟩
        · intro T1 hT1 T2 hT2 heq
          rcases Prod.mk.inj heq with ⟨h1, h3⟩
          have hunion : ∀ T3 ∈ F, T3 = (T3 ∩ V p1) ∪ (T3 ∩ V p3) := by
            intro T3 hT3
            rcases Finset.mem_filter.mp hT3 with ⟨_, x1, x2, x3, rfl, hp1, hp2, hp3⟩
            ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, V, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact Or.inl ⟨Or.inl rfl, hp1⟩
              · exact Or.inl ⟨Or.inr (Or.inl rfl), hp2⟩
              · exact Or.inr ⟨Or.inr (Or.inr rfl), hp3⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          rw [hunion T1 hT1, hunion T2 hT2, h1, h3]
      have hch2 : 2 * Nat.choose (V p1).card 2 ≤ (V p1).card ^ 2 := by
        have h := Nat.descFactorial_eq_factorial_mul_choose (V p1).card 2
        have hle := Nat.descFactorial_le_pow (V p1).card 2
        have hf : Nat.factorial 2 = 2 := by decide
        rw [hf] at h; nlinarith
      have hch1 : Nat.choose (V p3).card 1 = (V p3).card := Nat.choose_one_right _
      have hb : (p1 == p3) = false := beq_false_of_ne h23eq
      simp only [multisetWeight6, beq_self_eq_true, hb, Bool.and_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
      have hM1 : (V p1).card ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (hM p1) 2
      have hM3 : (V p3).card ≤ M := hM p3
      have hmul : (V p1).card ^ 2 * (V p3).card ≤ M ^ 3 := by
        calc (V p1).card ^ 2 * (V p3).card ≤ M ^ 2 * M := Nat.mul_le_mul hM1 hM3
          _ = M ^ 3 := by ring
      rw [hch1] at hF_le
      nlinarith
  · by_cases h23eq : p2 = p3
    · subst h23eq
      -- `p1 ≠ p2 = p3`: symmetric to the above!
      have hF_le : F.card ≤ Nat.choose (V p1).card 1 * Nat.choose (V p2).card 2 := by
        have hcardP : ((V p1).powersetCard 1 ×ˢ (V p2).powersetCard 2).card =
            Nat.choose (V p1).card 1 * Nat.choose (V p2).card 2 := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
        rw [← hcardP]
        refine Finset.card_le_card_of_injOn (fun T3 => (T3 ∩ V p1, T3 ∩ V p2)) ?_ ?_
        · intro T3 hT3
          rcases Finset.mem_filter.mp hT3 with ⟨hP3, x1, x2, x3, hTeq, hp1, hp2, hp3⟩
          have hTcard : T3.card = 3 := (Finset.mem_powersetCard.mp hP3).2
          have h23ne : x2 ≠ x3 := by
            intro h; subst h; rw [hTeq] at hTcard
            have : ({x1, x2, x2} : Finset (Fin n)).card ≤ 2 := by
              calc ({x1, x2, x2} : Finset (Fin n)).card = ({x1, x2} : Finset (Fin n)).card := by congr 1; ext z; simp
                _ ≤ 2 := Finset.card_le_two
            omega
          have hI1 : T3 ∩ V p1 = {x1} := by
            ext z; rw [hTeq]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, V, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨rfl | rfl | rfl, hz⟩
              · rfl
              · exact absurd (hp2.symm.trans hz) (Ne.symm h12eq)
              · exact absurd (hp3.symm.trans hz) (Ne.symm h12eq)
            · rintro rfl; exact ⟨Or.inl rfl, hp1⟩
          have hI2 : T3 ∩ V p2 = {x2, x3} := by
            ext z; rw [hTeq]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, V, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨rfl | rfl | rfl, hz⟩
              · exact absurd (hp1.symm.trans hz) h12eq
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hp2⟩
              · exact ⟨Or.inr (Or.inr rfl), hp3⟩
          exact Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by dsimp only; rw [hI1, Finset.card_singleton]⟩,
             Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by dsimp only; rw [hI2, Finset.card_pair h23ne]⟩⟩
        · intro T1 hT1 T2 hT2 heq
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          have hunion : ∀ T3 ∈ F, T3 = (T3 ∩ V p1) ∪ (T3 ∩ V p2) := by
            intro T3 hT3
            rcases Finset.mem_filter.mp hT3 with ⟨_, x1, x2, x3, rfl, hp1, hp2, hp3⟩
            ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, V, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact Or.inl ⟨Or.inl rfl, hp1⟩
              · exact Or.inr ⟨Or.inr (Or.inl rfl), hp2⟩
              · exact Or.inr ⟨Or.inr (Or.inr rfl), hp3⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          rw [hunion T1 hT1, hunion T2 hT2, h1, h2]
      have hch2 : 2 * Nat.choose (V p2).card 2 ≤ (V p2).card ^ 2 := by
        have h := Nat.descFactorial_eq_factorial_mul_choose (V p2).card 2
        have hle := Nat.descFactorial_le_pow (V p2).card 2
        have hf : Nat.factorial 2 = 2 := by decide
        rw [hf] at h; nlinarith
      have hch1 : Nat.choose (V p1).card 1 = (V p1).card := Nat.choose_one_right _
      have hb : (p1 == p2) = false := beq_false_of_ne h12eq
      simp only [multisetWeight6, beq_self_eq_true, hb, Bool.false_and, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
      have hM1 : (V p1).card ≤ M := hM p1
      have hM2 : (V p2).card ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (hM p2) 2
      have hmul : (V p1).card * (V p2).card ^ 2 ≤ M ^ 3 := by
        calc (V p1).card * (V p2).card ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul hM1 hM2
          _ = M ^ 3 := by ring
      rw [hch1] at hF_le
      nlinarith
    · -- `p1 < p2 < p3` all distinct!
      have h13ne : p1 ≠ p3 := fun h => by
        have : p1.val = p3.val := congrArg Fin.val h
        exact h12eq (Fin.ext (by omega))
      have hF_le : F.card ≤ Nat.choose (V p1).card 1 * Nat.choose (V p2).card 1 * Nat.choose (V p3).card 1 := by
        have hcardP : (((V p1).powersetCard 1 ×ˢ (V p2).powersetCard 1) ×ˢ (V p3).powersetCard 1).card =
            Nat.choose (V p1).card 1 * Nat.choose (V p2).card 1 * Nat.choose (V p3).card 1 := by
          rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard]
        rw [← hcardP]
        refine Finset.card_le_card_of_injOn (fun T3 => ((T3 ∩ V p1, T3 ∩ V p2), T3 ∩ V p3)) ?_ ?_
        · intro T3 hT3
          rcases Finset.mem_filter.mp hT3 with ⟨_, x1, x2, x3, hTeq, hp1, hp2, hp3⟩
          have hI1 : T3 ∩ V p1 = {x1} := by
            ext z; rw [hTeq]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, V, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨rfl | rfl | rfl, hz⟩
              · rfl
              · exact absurd (hp2.symm.trans hz) (Ne.symm h12eq)
              · exact absurd (hp3.symm.trans hz) (Ne.symm h13ne)
            · rintro rfl; exact ⟨Or.inl rfl, hp1⟩
          have hI2 : T3 ∩ V p2 = {x2} := by
            ext z; rw [hTeq]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, V, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨rfl | rfl | rfl, hz⟩
              · exact absurd (hp1.symm.trans hz) h12eq
              · rfl
              · exact absurd (hp3.symm.trans hz) (Ne.symm h23eq)
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hp2⟩
          have hI3 : T3 ∩ V p3 = {x3} := by
            ext z; rw [hTeq]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, V, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨rfl | rfl | rfl, hz⟩
              · exact absurd (hp1.symm.trans hz) h13ne
              · exact absurd (hp2.symm.trans hz) h23eq
              · rfl
            · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hp3⟩
          exact Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by dsimp only; rw [hI1, Finset.card_singleton]⟩,
               Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by dsimp only; rw [hI2, Finset.card_singleton]⟩⟩,
             Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by dsimp only; rw [hI3, Finset.card_singleton]⟩⟩
        · intro T1 hT1 T2 hT2 heq
          rcases Prod.mk.inj heq with ⟨h12', h3⟩
          rcases Prod.mk.inj h12' with ⟨h1, h2⟩
          have hunion : ∀ T3 ∈ F, T3 = (T3 ∩ V p1) ∪ (T3 ∩ V p2) ∪ (T3 ∩ V p3) := by
            intro T3 hT3
            rcases Finset.mem_filter.mp hT3 with ⟨_, x1, x2, x3, rfl, hp1, hp2, hp3⟩
            ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, V, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact Or.inl (Or.inl ⟨Or.inl rfl, hp1⟩)
              · exact Or.inl (Or.inr ⟨Or.inr (Or.inl rfl), hp2⟩)
              · exact Or.inr ⟨Or.inr (Or.inr rfl), hp3⟩
            · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          rw [hunion T1 hT1, hunion T2 hT2, h1, h2, h3]
      have hb12 : (p1 == p2) = false := beq_false_of_ne h12eq
      have hb23 : (p2 == p3) = false := beq_false_of_ne h23eq
      simp only [multisetWeight6, hb12, hb23, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      simp only [Nat.choose_one_right] at hF_le
      have hmul : (V p1).card * (V p2).card * (V p3).card ≤ M ^ 3 := by
        calc (V p1).card * (V p2).card * (V p3).card ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (hM p1) (hM p2)) (hM p3)
          _ = M ^ 3 := by ring
      nlinarith

/-- Helper: any 3-subset `T3` of `Fin n` can be written `{x1, x2, x3}` with `part x1 ≤ part x2 ≤ part x3`. -/
lemma exists_sorted_triple_parts {n : ℕ} (part : Fin n → Fin 7) {T3 : Finset (Fin n)} (hcard : T3.card = 3) :
    ∃ x1 x2 x3 : Fin n, T3 = {x1, x2, x3} ∧ (part x1).val ≤ (part x2).val ∧ (part x2).val ≤ (part x3).val := by
  rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, _, _, _, rfl⟩
  -- Sort `a, b, c` by `(part _).val` using 6 cases
  by_cases hab : (part a).val ≤ (part b).val
  · by_cases hbc : (part b).val ≤ (part c).val
    · exact ⟨a, b, c, rfl, hab, hbc⟩
    · by_cases hac : (part a).val ≤ (part c).val
      · exact ⟨a, c, b, by ext z; simp; tauto, hac, by omega⟩
      · exact ⟨c, a, b, by ext z; simp; tauto, by omega, hab⟩
  · by_cases hac : (part a).val ≤ (part c).val
    · exact ⟨b, a, c, by ext z; simp; tauto, by omega, hac⟩
    · by_cases hbc : (part b).val ≤ (part c).val
      · exact ⟨b, c, a, by ext z; simp; tauto, hbc, by omega⟩
      · exact ⟨c, b, a, by ext z; simp; tauto, by omega, by omega⟩

/-- Top-level opaque sorted 3-triples list so `stageA_k1_multiset_bound` avoids kernel `whnf` blowup. -/
private def sortedTriples7 : List (Fin 7 × Fin 7 × Fin 7) :=
  (List.finRange 7).flatMap fun p1 =>
    ((List.finRange 7).filter (fun p2 => p1.val ≤ p2.val)).flatMap fun p2 =>
      ((List.finRange 7).filter (fun p3 => p2.val ≤ p3.val)).map fun p3 => (p1, p2, p3)

private lemma sortedTriples7_nodup : sortedTriples7.Nodup := by
  unfold sortedTriples7
  refine List.Nodup.flatMap (List.nodup_finRange 7) (fun p1 => ?_) ?_
  · refine List.Nodup.flatMap ((List.nodup_finRange 7).filter _) (fun p2 => ?_) ?_
    · exact ((List.nodup_finRange 7).filter _).map (fun a b h => by injection h with _ h2; injection h2)
    · intro a _ b _ hab z hz1 hz2
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hz1 hz2
      rcases hz1 with ⟨_, _, rfl⟩; rcases hz2 with ⟨_, _, h⟩
      injection h with _ h2; injection h2 with h2'; exact hab h2'.symm
  · intro a _ b _ hab z hz1 hz2
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hz1 hz2
    rcases hz1 with ⟨_, _, _, _, rfl⟩; rcases hz2 with ⟨_, _, _, _, h⟩
    injection h with h1 _; exact hab h1.symm

private def compatTriples7 : Finset (Fin 7 × Fin 7 × Fin 7) :=
  (sortedTriples7.filter (fun t => check1BadCompat t.1 t.2.1 t.2.2)).toFinset

private lemma mem_compatTriples7_iff (t : Fin 7 × Fin 7 × Fin 7) :
    t ∈ compatTriples7 ↔
      t.1.val ≤ t.2.1.val ∧ t.2.1.val ≤ t.2.2.val ∧ check1BadCompat t.1 t.2.1 t.2.2 = true := by
  unfold compatTriples7
  rw [List.mem_toFinset, List.mem_filter]
  simp only [sortedTriples7, List.mem_flatMap, List.mem_filter, List.mem_map,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p1, p2, h12, p3, h23, rfl⟩, hc⟩; exact ⟨h12, h23, hc⟩
  · rintro ⟨h12, h23, hc⟩; exact ⟨⟨t.1, t.2.1, h12, t.2.2, h23, rfl⟩, hc⟩

private lemma sum_compatTriples7_le :
    (∑ t ∈ compatTriples7, multisetWeight6 t.1 t.2.1 t.2.2) ≤ 62 := by
  unfold compatTriples7
  rw [List.sum_toFinset _ (sortedTriples7_nodup.filter _)]
  have hfilt : ∀ (l : List (Fin 7 × Fin 7 × Fin 7)),
      ((l.filter (fun t => check1BadCompat t.1 t.2.1 t.2.2)).map (fun t => multisetWeight6 t.1 t.2.1 t.2.2)).sum =
      (l.map (fun t => if check1BadCompat t.1 t.2.1 t.2.2 then multisetWeight6 t.1 t.2.1 t.2.2 else 0)).sum := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases h : check1BadCompat a.1 a.2.1 a.2.2 <;> simp [h, ih]
  rw [hfilt sortedTriples7]
  simp only [sortedTriples7, List.map_flatMap, List.map_map, Function.comp_def]
  exact stageA_k1_weight_ok

/-- **Stage-A `k = 1` Bad-Arc Bound**: For any fixed bad crossing arc `(u, w)` (`part u ≠ part w`,
`T.adj u w ≠ P7.adj (part u) (part w)`), the number of 3-subsets `T3` disjoint from `{u, w}` such
that `{u, w} ∪ T3` induces `T₁₁` and `{u, w}` is the ONLY bad crossing arc inside `{u, w} ∪ T3`
is at most `(31 / 3) * M^3` (i.e., `6 * card ≤ 62 * M^3`), where `M` bounds every part size! -/
theorem stageA_k1_multiset_bound {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) (M : ℕ)
    (hM : ∀ r : Fin 7, (Finset.univ.filter (fun z : Fin n => part z = r)).card ≤ M)
    {u w : Fin n} (hp_ne : part u ≠ part w) (hbad : T.adj u w ≠ P7.adj (part u) (part w)) :
    let Good3 := ((Finset.univ : Finset (Fin n)).powersetCard 3).filter fun T3 =>
      u ∉ T3 ∧ w ∉ T3 ∧
      T.Induces T11 (insert u (insert w T3)) ∧
      (∀ x ∈ insert u (insert w T3), ∀ y ∈ insert u (insert w T3),
        part x ≠ part y → ¬ ({x, y} = ({u, w} : Finset (Fin n))) → T.adj x y = P7.adj (part x) (part y))
    6 * Good3.card ≤ 62 * M ^ 3 := by
  intro Good3
  -- Orient `(u, w)` so `P7.adj (part a) (part b) = true` and `T.adj a b = false`!
  have horient : ∃ a b : Fin n, ({a, b} : Finset (Fin n)) = {u, w} ∧
      P7.adj (part a) (part b) = true ∧ T.adj a b = false := by
    by_cases h : P7.adj (part u) (part w) = true
    · refine ⟨u, w, rfl, h, ?_⟩
      cases h1 : T.adj u w <;> simp [h1, h] at hbad ⊢
    · have hwu : P7.adj (part w) (part u) = true := by
        have ht := P7.total (part u) (part w) hp_ne
        cases h1 : P7.adj (part u) (part w) <;> cases h2 : P7.adj (part w) (part u) <;> simp [h1, h2] at h ht ⊢
      have huv : u ≠ w := fun e => hp_ne (by rw [e])
      have hbad_wu : T.adj w u = false := by
        have ht := T.total u w huv
        cases h1 : T.adj u w <;> cases h2 : T.adj w u <;> simp [h1, h2, h] at hbad ht ⊢
      exact ⟨w, u, by ext z; simp [or_comm], hwu, hbad_wu⟩
  rcases horient with ⟨a, b, hab_set, hP7_ab, hT_ab⟩
  have hab_ne : a ≠ b := fun e => by
    rw [e, P7.irrefl] at hP7_ab; simp at hP7_ab
  have hT_ba : T.adj b a = true := by
    have ht := T.total a b hab_ne; rw [hT_ab] at ht; simpa using ht
  -- Apply `p7_arc_transitive` to map `(part a, part b)` to `(0, 1)`!
  rcases p7_arc_transitive hP7_ab with ⟨σ, hσ_adj, hσ0, hσ1⟩
  let part' : Fin n → Fin 7 := fun z => σ.symm (part z)
  have hM' : ∀ r : Fin 7, (Finset.univ.filter (fun z : Fin n => part' z = r)).card ≤ M := fun r => by
    have heq : Finset.univ.filter (fun z : Fin n => part' z = r) =
        Finset.univ.filter (fun z : Fin n => part z = σ r) := by
      ext z; simp [part', Equiv.symm_apply_eq]
    rw [heq]; exact hM (σ r)
  have hpa0 : part' a = 0 := by simp [part', ← hσ0]
  have hpb1 : part' b = 1 := by simp [part', ← hσ1]
  have hσ_symm_adj : ∀ x y : Fin 7, P7.adj (σ.symm x) (σ.symm y) = P7.adj x y := fun x y => by
    have h := hσ_adj (σ.symm x) (σ.symm y); simp at h; exact h.symm
  let Bucket (t : Fin 7 × Fin 7 × Fin 7) : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 3).filter fun T3 =>
      ∃ x1 x2 x3 : Fin n, T3 = {x1, x2, x3} ∧ part' x1 = t.1 ∧ part' x2 = t.2.1 ∧ part' x3 = t.2.2
  have hsub : Good3 ⊆ compatTriples7.biUnion Bucket := by
    intro T3 hT3
    rcases Finset.mem_filter.mp hT3 with ⟨hP3, hunot, hwnot, hT11, hclean⟩
    have hTcard : T3.card = 3 := (Finset.mem_powersetCard.mp hP3).2
    rcases exists_sorted_triple_parts part' hTcard with ⟨x1, x2, x3, hTeq, h12, h23⟩
    have hins_eq : insert u (insert w T3) = insert a (insert b T3) := by
      ext z
      have hmem : (z = u ∨ z = w) ↔ (z = a ∨ z = b) := by
        have := Finset.ext_iff.mp hab_set z; simpa [or_comm] using this.symm
      simp only [Finset.mem_insert]; tauto
    rw [hins_eq] at hT11
    rcases hT11 with ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
    have hanot : a ∉ T3 := fun hm => by
      have : a ∈ ({u, w} : Finset (Fin n)) := by rw [← hab_set]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
    have hbnot : b ∉ T3 := fun hm => by
      have : b ∈ ({u, w} : Finset (Fin n)) := by rw [← hab_set]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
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
    let v5 : Fin 5 → Fin n := ![a, b, x1, x2, x3]
    have hv5_mem : ∀ i : Fin 5, v5 i ∈ insert a (insert b T3) := fun i => by
      fin_cases i <;> simp [v5, hTeq]
    have hv5_inj : Function.Injective v5 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [v5] at hij ⊢
      · exact absurd hij hab_ne
      · exact absurd (hij ▸ show x1 ∈ T3 by rw [hTeq]; simp) hanot
      · exact absurd (hij ▸ show x2 ∈ T3 by rw [hTeq]; simp) hanot
      · exact absurd (hij ▸ show x3 ∈ T3 by rw [hTeq]; simp) hanot
      · exact absurd hij.symm hab_ne
      · exact absurd (hij ▸ show x1 ∈ T3 by rw [hTeq]; simp) hbnot
      · exact absurd (hij ▸ show x2 ∈ T3 by rw [hTeq]; simp) hbnot
      · exact absurd (hij ▸ show x3 ∈ T3 by rw [hTeq]; simp) hbnot
      · exact absurd (hij.symm ▸ show x1 ∈ T3 by rw [hTeq]; simp) hanot
      · exact absurd (hij.symm ▸ show x1 ∈ T3 by rw [hTeq]; simp) hbnot
      · exact absurd hij hx_dist.1
      · exact absurd hij hx_dist.2.1
      · exact absurd (hij.symm ▸ show x2 ∈ T3 by rw [hTeq]; simp) hanot
      · exact absurd (hij.symm ▸ show x2 ∈ T3 by rw [hTeq]; simp) hbnot
      · exact absurd hij.symm hx_dist.1
      · exact absurd hij hx_dist.2.2
      · exact absurd (hij.symm ▸ show x3 ∈ T3 by rw [hTeq]; simp) hanot
      · exact absurd (hij.symm ▸ show x3 ∈ T3 by rw [hTeq]; simp) hbnot
      · exact absurd hij.symm hx_dist.2.1
      · exact absurd hij.symm hx_dist.2.2
    have hexπ : ∀ i : Fin 5, ∃ k : Fin 5, f k = v5 i := fun i => by
      have hm : v5 i ∈ Finset.univ.image f := by rw [hf_img]; exact hv5_mem i
      rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩; exact ⟨k, hk⟩
    let π : Fin 5 → Fin 5 := fun i => (hexπ i).choose
    have hπ_spec : ∀ i : Fin 5, f (π i) = v5 i := fun i => (hexπ i).choose_spec
    have hπ_inj : Function.Injective π := fun i j hij =>
      hv5_inj (by rw [← hπ_spec i, ← hπ_spec j, hij])
    have hcompat : check1BadCompat (part' x1) (part' x2) (part' x3) = true := by
      refine check1BadCompat_of_emb π hπ_inj ?_ ?_ ?_
      · rw [hf_adj, hπ_spec 0, hπ_spec 1]; exact hT_ab
      · rw [hf_adj, hπ_spec 1, hπ_spec 0]; exact hT_ba
      · intro i j h01 h10 hne_p
        rw [hf_adj, hπ_spec i, hπ_spec j]
        have hp_eq : ∀ k : Fin 5, part' (v5 k) = (![0, 1, part' x1, part' x2, part' x3] : Fin 5 → Fin 7) k := fun k => by
          fin_cases k <;> simp [v5, hpa0, hpb1]
        have hpart_ne : part (v5 i) ≠ part (v5 j) := fun heq =>
          hne_p (by rw [← hp_eq i, ← hp_eq j]; simp [part', heq])
        have hnot_uw : ¬ ({v5 i, v5 j} = ({u, w} : Finset (Fin n))) := by
          rw [← hab_set]; intro hset
          have hi_ab : v5 i ∈ ({a, b} : Finset (Fin n)) := by rw [← hset]; simp
          have hj_ab : v5 j ∈ ({a, b} : Finset (Fin n)) := by rw [← hset]; simp
          have hi01 : i = 0 ∨ i = 1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi_ab
            rcases hi_ab with h | h
            · left; exact hv5_inj h
            · right; exact hv5_inj h
          have hj01 : j = 0 ∨ j = 1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj_ab
            rcases hj_ab with h | h
            · left; exact hv5_inj h
            · right; exact hv5_inj h
          have hij_ne : i ≠ j := fun e => hpart_ne (by rw [e])
          rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl
          · exact hij_ne rfl
          · exact h01 ⟨rfl, rfl⟩
          · exact h10 ⟨rfl, rfl⟩
          · exact hij_ne rfl
        have hm_i : v5 i ∈ insert u (insert w T3) := by rw [hins_eq]; exact hv5_mem i
        have hm_j : v5 j ∈ insert u (insert w T3) := by rw [hins_eq]; exact hv5_mem j
        rw [hclean (v5 i) hm_i (v5 j) hm_j hpart_ne hnot_uw, ← hp_eq i, ← hp_eq j]
        exact (hσ_symm_adj (part (v5 i)) (part (v5 j))).symm
    refine Finset.mem_biUnion.mpr ⟨(part' x1, part' x2, part' x3), ?_, ?_⟩
    · exact (mem_compatTriples7_iff _).mpr ⟨h12, h23, hcompat⟩
    · exact Finset.mem_filter.mpr ⟨hP3, x1, x2, x3, hTeq, rfl, rfl, rfl⟩
  have hcard_le : 6 * Good3.card ≤
      ∑ t ∈ compatTriples7, multisetWeight6 t.1 t.2.1 t.2.2 * M ^ 3 := by
    calc 6 * Good3.card
        ≤ 6 * (compatTriples7.biUnion Bucket).card :=
          Nat.mul_le_mul_left 6 (Finset.card_le_card hsub)
      _ ≤ 6 * ∑ t ∈ compatTriples7, (Bucket t).card :=
          Nat.mul_le_mul_left 6 Finset.card_biUnion_le
      _ = ∑ t ∈ compatTriples7, 6 * (Bucket t).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ t ∈ compatTriples7, multisetWeight6 t.1 t.2.1 t.2.2 * M ^ 3 := by
          refine Finset.sum_le_sum fun t ht => ?_
          rcases (mem_compatTriples7_iff t).mp ht with ⟨h12, h23, _⟩
          exact card_triples_of_sorted_parts_le part' M hM' t.1 t.2.1 t.2.2 h12 h23
  rw [← Finset.sum_mul] at hcard_le
  exact le_trans hcard_le (Nat.mul_le_mul_right (M ^ 3) sum_compatTriples7_le)

/-! ### 6. AM-GM & Weierstrass Product Bounds for 5 Distinct Parts -/

/-- AM-GM upper bound for the product of 5 distinct normalized part weights:
if `∑ (w_i - 1/7)^2 ≤ D^2` and `∑ w_i ≤ 1` (`w_i ≥ 0`), then for any `x ≠ y : Fin 7`,
`7^5 * ∏_{k ∉ {x, y}} w_k ≤ (1 + (14/5) * D)^5`. -/
lemma prod5_distinct_ub {w : Fin 7 → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hw_nn : ∀ i : Fin 7, 0 ≤ w i)
    (hsum : ∑ i : Fin 7, w i ≤ 1)
    (hbal : ∑ i : Fin 7, (w i - 1 / 7) ^ 2 ≤ D ^ 2)
    {x y : Fin 7} (hxy : y ≠ x) :
    (7 : ℝ) ^ 5 * ∏ k ∈ (Finset.univ.erase x).erase y, w k ≤ (1 + (14 / 5 : ℝ) * D) ^ 5 := by
  have hdev : ∀ i : Fin 7, 1 / 7 - D ≤ w i := fun i => by
    have hsq : (w i - 1 / 7) ^ 2 ≤ D ^ 2 :=
      le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (w j - 1 / 7)) (Finset.mem_univ i)) hbal
    nlinarith [sq_nonneg (w i - 1 / 7 + D)]
  have hsum5 : ∑ k ∈ (Finset.univ.erase x).erase y, w k ≤ 5 / 7 + 2 * D := by
    have hx_mem : x ∈ (Finset.univ : Finset (Fin 7)) := Finset.mem_univ x
    have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ y⟩
    have hsp1 := Finset.add_sum_erase Finset.univ w hx_mem
    have hsp2 := Finset.add_sum_erase (Finset.univ.erase x) w hy_mem
    have hx := hdev x
    have hy := hdev y
    linarith
  -- Apply AM-GM: for 5 nonnegative reals `a₁..a₅`, `∏ a_k ≤ (∑ a_k / 5)^5`!
  -- Specifically use `Real.geom_mean_le_arith_mean_weighted` OR prove directly in 5 lines using `x ≤ (x/s) ...`:
  -- Wait: even simpler, `a^5` via `Real.geom_mean_le_arith_mean_weighted` with weights `1/5`!
  let S := (Finset.univ.erase x).erase y
  have hScard : S.card = 5 := by
    have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ y⟩
    rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin]
  -- Elementary 5-variable AM-GM: `∏_{k ∈ S} u_k ≤ ((∑_{k ∈ S} u_k) / 5)^5`
  -- Wait: `Finset.prod_le_pow_card`? No, that needs max. Use `Real.geom_mean_le_arith_mean_weighted`!
  have hamgm : ∏ k ∈ S, (7 * w k) ≤ ((∑ k ∈ S, (7 * w k)) / 5) ^ 5 := by
    have hwg : ∑ _k ∈ S, (1 / 5 : ℝ) = 1 := by rw [Finset.sum_const, hScard]; norm_num
    have h := Real.geom_mean_le_arith_mean_weighted S (fun _ => (1 / 5 : ℝ)) (fun k => 7 * w k)
      (fun _ _ => by norm_num) hwg (fun k _ => by linarith [hw_nn k])
    have hlhs : (∏ k ∈ S, (7 * w k) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = ∏ k ∈ S, (7 * w k) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hw_nn k])]
      norm_num
    have hrhs : ∑ k ∈ S, (1 / 5 : ℝ) * (7 * w k) = (∑ k ∈ S, (7 * w k)) / 5 := by
      rw [← Finset.mul_sum]; ring
    rw [hrhs] at h
    have hnn : 0 ≤ ∏ k ∈ S, (7 * w k) ^ (1 / 5 : ℝ) :=
      Finset.prod_nonneg fun k _ => Real.rpow_nonneg (by linarith [hw_nn k]) _
    have hpow := pow_le_pow_left₀ hnn h 5
    rwa [hlhs] at hpow
  have hprod_eq : (7 : ℝ) ^ 5 * ∏ k ∈ S, w k = ∏ k ∈ S, (7 * w k) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hScard]
  have hsum7 : (∑ k ∈ S, (7 * w k)) / 5 ≤ 1 + (14 / 5 : ℝ) * D := by
    rw [← Finset.mul_sum]; linarith
  have hsum7_nn : 0 ≤ (∑ k ∈ S, (7 * w k)) / 5 := by
    have : 0 ≤ ∑ k ∈ S, (7 * w k) := Finset.sum_nonneg fun k _ => by linarith [hw_nn k]
    linarith
  rw [hprod_eq]
  exact le_trans hamgm (pow_le_pow_left₀ hsum7_nn hsum7 5)

/-- Weierstrass lower bound for the product of 5 distinct normalized part weights:
if `∑ (w_i - 1/7)^2 ≤ D^2` and `w_i ≥ 0`, then for any `x ≠ y : Fin 7`,
`7^5 * ∏_{k ∉ {x, y}} w_k ≥ 1 - (63/4) * D`. -/
lemma prod5_distinct_lb {w : Fin 7 → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hw_nn : ∀ i : Fin 7, 0 ≤ w i)
    (hbal : ∑ i : Fin 7, (w i - 1 / 7) ^ 2 ≤ D ^ 2)
    {x y : Fin 7} (hxy : y ≠ x) :
    1 - (63 / 4 : ℝ) * D ≤ (7 : ℝ) ^ 5 * ∏ k ∈ (Finset.univ.erase x).erase y, w k := by
  let S := (Finset.univ.erase x).erase y
  have hScard : S.card = 5 := by
    have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ y⟩
    rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin]
  -- Weierstrass inequality: for `a_k ∈ [0, 1]`, `1 - ∑ (1 - a_k) ≤ ∏ a_k`!
  have hweier : ∀ (T : Finset (Fin 7)) (a : Fin 7 → ℝ),
      (∀ k ∈ T, 0 ≤ a k ∧ a k ≤ 1) → 1 - ∑ k ∈ T, (1 - a k) ≤ ∏ k ∈ T, a k := by
    intro T a ha
    induction T using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      have hak := ha k (Finset.mem_insert_self k s)
      have hs := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      rw [Finset.sum_insert hk, Finset.prod_insert hk]
      have h1 : 0 ≤ (1 - a k) * ∑ j ∈ s, (1 - a j) :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun j hj => by linarith [(ha j (Finset.mem_insert_of_mem hj)).2])
      nlinarith
  let a (k : Fin 7) : ℝ := min (7 * w k) 1
  have ha_bounds : ∀ k ∈ S, 0 ≤ a k ∧ a k ≤ 1 := fun k _ =>
    ⟨le_min (by linarith [hw_nn k]) (by norm_num), min_le_right _ _⟩
  have ha_le : ∀ k ∈ S, a k ≤ 7 * w k := fun k _ => min_le_left _ _
  have hprod_ge : ∏ k ∈ S, a k ≤ ∏ k ∈ S, (7 * w k) := by
    have hgen : ∀ s : Finset (Fin 7), (∀ k ∈ s, 0 ≤ a k ∧ a k ≤ 7 * w k) →
        ∏ k ∈ s, a k ≤ ∏ k ∈ s, (7 * w k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert k s hk ih =>
        intro hs
        rw [Finset.prod_insert hk, Finset.prod_insert hk]
        have hka := hs k (Finset.mem_insert_self k s)
        have hih := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
        have hnn : 0 ≤ ∏ j ∈ s, a j := Finset.prod_nonneg fun j hj => (hs j (Finset.mem_insert_of_mem hj)).1
        exact mul_le_mul hka.2 hih hnn (le_trans hka.1 hka.2)
    exact hgen S fun k hk => ⟨(ha_bounds k hk).1, ha_le k hk⟩
  have h1sub : ∀ k ∈ S, 1 - a k ≤ |1 - 7 * w k| := fun k _ => by
    dsimp [a]
    by_cases h : 7 * w k ≤ 1
    · rw [min_eq_left h, abs_of_nonneg (by linarith)]
    · rw [min_eq_right (le_of_not_ge h)]; simp [abs_nonneg]
  -- Cauchy-Schwarz: `(∑_{k ∈ S} |1 - 7*w_k|)^2 ≤ 5 * ∑_{k ∈ S} (1 - 7*w_k)^2 ≤ 5 * 49 * D^2 ≤ ((63/4)*D)^2`!
  have hsum_abs_sq : (∑ k ∈ S, |1 - 7 * w k|) ^ 2 ≤ ((63 / 4 : ℝ) * D) ^ 2 := by
    have hcs : (∑ k ∈ S, |1 - 7 * w k|) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, |1 - 7 * w k| ^ 2 := by
      have h0 : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (|1 - 7 * w i| - |1 - 7 * w j|) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hid : ∑ i ∈ S, ∑ j ∈ S, (|1 - 7 * w i| - |1 - 7 * w j|) ^ 2 =
          2 * ((S.card : ℝ) * ∑ i ∈ S, |1 - 7 * w i| ^ 2 - (∑ i ∈ S, |1 - 7 * w i|) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_mul, sq]
        ring
      linarith
    rw [hScard] at hcs
    have hsq_eq : ∑ k ∈ S, |1 - 7 * w k| ^ 2 = 49 * ∑ k ∈ S, (w k - 1 / 7) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sq_abs]; ring
    have hsub_bal : ∑ k ∈ S, (w k - 1 / 7) ^ 2 ≤ D ^ 2 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)) hbal
    -- `5 * 49 = 245 ≤ 3969 / 16 = 248.0625 = (63/4)^2`!
    nlinarith [sq_nonneg D]
  have hsum_abs_le : ∑ k ∈ S, |1 - 7 * w k| ≤ (63 / 4 : ℝ) * D := by
    have hnn1 : 0 ≤ ∑ k ∈ S, |1 - 7 * w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnn2 : 0 ≤ (63 / 4 : ℝ) * D := by linarith
    nlinarith [sq_nonneg ((∑ k ∈ S, |1 - 7 * w k|) - (63 / 4 : ℝ) * D)]
  have hprod_eq : (7 : ℝ) ^ 5 * ∏ k ∈ S, w k = ∏ k ∈ S, (7 * w k) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hScard]
  rw [hprod_eq]
  have h1 := hweier S a ha_bounds
  have h2 : ∑ k ∈ S, (1 - a k) ≤ ∑ k ∈ S, |1 - 7 * w k| := Finset.sum_le_sum h1sub
  linarith

/-- Helper: `∏ f ≤ ∏ g` on `ℝ` for nonnegative `f ≤ g`. -/
lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hnn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga hih hnn (le_trans hfa hfga)

/-- Helper: `∏ f ≤ ∏ g` on `ℕ` for `f ≤ g`. -/
lemma prod_le_prod_nat {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih fun i hi => hfg i (Finset.mem_insert_of_mem hi))

/-! ### 7. Rainbow 5-Subset Counting & High-Level Pass-1 / Reorientation Bounds -/

/-- Out-fraction of vertex `v` into fiber `V k`. -/
noncomputable def pOutOf {n : ℕ} (T : Tournament n) (V : Fin 7 → Finset (Fin n))
    (v : Fin n) (k : Fin 7) : ℝ :=
  (((V k).filter (fun u => T.adj v u = true)).card : ℝ) / ((V k).card : ℝ)

lemma pOutOf_bounds {n : ℕ} (T : Tournament n) (V : Fin 7 → Finset (Fin n))
    (v : Fin n) (k : Fin 7) :
    0 ≤ pOutOf T V v k ∧ pOutOf T V v k ≤ 1 := by
  unfold pOutOf
  constructor
  · positivity
  · by_cases h0 : (V k).card = 0
    · simp [h0]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
      exact_mod_cast Finset.card_filter_le (V k) _

lemma card_filter_eq_bitFacR {n : ℕ} (T : Tournament n) (V : Fin 7 → Finset (Fin n))
    (v : Fin n) (k : Fin 7) (hpos : 0 < (V k).card) (b : Bool) :
    (((V k).filter (fun u => T.adj v u = b)).card : ℝ) =
      bitFacR (pOutOf T V v) k b * ((V k).card : ℝ) := by
  have hposR : (0 : ℝ) < ((V k).card : ℝ) := Nat.cast_pos.mpr hpos
  cases b
  · have hdisj : Disjoint ((V k).filter (fun u => T.adj v u = true))
        ((V k).filter (fun u => T.adj v u = false)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
      rw [a1] at a2; simp at a2
    have hunion : (V k).filter (fun u => T.adj v u = true) ∪
        (V k).filter (fun u => T.adj v u = false) = V k := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; cases ha : T.adj v u
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl ⟨h, rfl⟩
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hc
    have hcR : (((V k).filter (fun u => T.adj v u = true)).card : ℝ) +
        (((V k).filter (fun u => T.adj v u = false)).card : ℝ) = ((V k).card : ℝ) := by
      exact_mod_cast hc.symm
    simp only [bitFacR, Bool.false_eq_true, ↓reduceIte, pOutOf]
    field_simp [ne_of_gt hposR]; linarith
  · simp only [bitFacR, ↓reduceIte, pOutOf]
    field_simp [ne_of_gt hposR]

/-- Number of 5-subsets picking 1 vertex from each `F k` (`k ∈ S`, `|S| = 5`, pairwise disjoint)
equals `∏ k ∈ S, (F k).card`. -/
lemma card_rainbow_finset {n : ℕ} {S : Finset (Fin 7)} (hScard : S.card = 5)
    (F : Fin 7 → Finset (Fin n))
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (F a) (F b)) :
    (((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun U =>
      ∀ k ∈ S, (U ∩ F k).card = 1).card = ∏ k ∈ S, (F k).card := by
  -- Bijection with `Fintype.piFinset (fun k : S => F k)` (`Finset.pi S F`)!
  let Pi := S.pi F
  have hPi_card : Pi.card = ∏ k ∈ S, (F k).card := Finset.card_pi S F
  rw [← hPi_card]
  symm
  refine Finset.card_bij (fun (g : ∀ k ∈ S, Fin n) _ => S.attach.image (fun k => g k.1 k.2)) ?_ ?_ ?_
  · intro g hg
    have hg_mem : ∀ k (hk : k ∈ S), g k hk ∈ F k := fun k hk => Finset.mem_pi.mp hg k hk
    have hg_inj : Function.Injective (fun k : S => g k.1 k.2) := by
      intro a b hab
      dsimp only at hab
      by_contra hne
      have hne1 : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.mp (hdisj a.1 a.2 b.1 b.2 hne1) (hg_mem a.1 a.2) (hab ▸ hg_mem b.1 b.2)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach, hScard]
    · intro k hk
      have hI : (S.attach.image (fun j => g j.1 j.2)) ∩ F k = {g k hk} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, rfl⟩, hz⟩
          by_cases hjk : j.1 = k
          · subst hjk; rfl
          · exact absurd hz (Finset.disjoint_left.mp (hdisj j.1 j.2 k hk hjk) (hg_mem j.1 j.2))
        · rintro rfl; exact ⟨⟨⟨k, hk⟩, rfl⟩, hg_mem k hk⟩
      rw [hI, Finset.card_singleton]
  · intro g1 hg1 g2 hg2 heq
    funext k hk
    have h1 : g1 k hk ∈ F k := Finset.mem_pi.mp hg1 k hk
    have h2 : g2 k hk ∈ F k := Finset.mem_pi.mp hg2 k hk
    have hm : g1 k hk ∈ S.attach.image (fun j => g2 j.1 j.2) := by
      rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_attach S ⟨k, hk⟩)
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    by_cases hjk : j.1 = k
    · subst hjk; exact hj.symm
    · exact absurd (hj ▸ h1) (Finset.disjoint_left.mp (hdisj j.1 j.2 k hk hjk) (Finset.mem_pi.mp hg2 j.1 j.2))
  · intro U hU
    rcases Finset.mem_filter.mp hU with ⟨hUP, hU1⟩
    have hUcard : U.card = 5 := (Finset.mem_powersetCard.mp hUP).2
    have hex : ∀ k ∈ S, ∃ z, U ∩ F k = {z} := fun k hk => Finset.card_eq_one.mp (hU1 k hk)
    let g : ∀ k ∈ S, Fin n := fun k hk => (hex k hk).choose
    have hg_eq : ∀ k (hk : k ∈ S), U ∩ F k = {g k hk} := fun k hk => (hex k hk).choose_spec
    have hg_inU : ∀ k (hk : k ∈ S), g k hk ∈ U := fun k hk =>
      (Finset.mem_inter.mp (by rw [hg_eq k hk]; exact Finset.mem_singleton_self _)).1
    have hg_inF : ∀ k (hk : k ∈ S), g k hk ∈ F k := fun k hk =>
      (Finset.mem_inter.mp (by rw [hg_eq k hk]; exact Finset.mem_singleton_self _)).2
    have hg_inj : Function.Injective (fun k : S => g k.1 k.2) := by
      intro a b hab
      dsimp only at hab
      by_contra hne
      have hne1 : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
      exact Finset.disjoint_left.mp (hdisj a.1 a.2 b.1 b.2 hne1) (hg_inF a.1 a.2) (hab ▸ hg_inF b.1 b.2)
    refine ⟨g, Finset.mem_pi.mpr hg_inF, ?_⟩
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz; rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩; exact hg_inU j.1 j.2
    · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach, hScard, hUcard]

/-- Disjoint product perturbation by erasing one vertex `v`:
if `V` are pairwise disjoint and `S.card = 5`, then
`∏ k ∈ S, |V k| ≤ (∏ k ∈ S, |V k \ {v}|) + (if ∀ k ∈ S, v ∉ V k then 0 else n^4)`. -/
lemma prod_erase_vert_ge {n : ℕ} {S : Finset (Fin 7)} (hScard : S.card = 5)
    (V : Fin 7 → Finset (Fin n)) (v : Fin n)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (V a) (V b)) :
    ∏ k ∈ S, (V k).card ≤
      (∏ k ∈ S, ((V k).erase v).card) + (if ∀ k ∈ S, v ∉ V k then 0 else n ^ 4) := by
  by_cases hall : ∀ k ∈ S, v ∉ V k
  · rw [if_pos hall, add_zero]
    have heq : ∀ k ∈ S, ((V k).erase v).card = (V k).card := fun k hk => by
      rw [Finset.erase_eq_of_notMem (hall k hk)]
    rw [Finset.prod_congr rfl heq]
  · rw [if_neg hall]
    push Not at hall
    rcases hall with ⟨k0, hk0, hv0⟩
    have hother : ∀ k ∈ S.erase k0, ((V k).erase v).card = (V k).card := fun k hk => by
      have hne : k ≠ k0 := (Finset.mem_erase.mp hk).1
      have hnot : v ∉ V k := fun hm => Finset.disjoint_left.mp (hdisj k (Finset.mem_erase.mp hk).2 k0 hk0 hne) hm hv0
      rw [Finset.erase_eq_of_notMem hnot]
    rw [← Finset.mul_prod_erase S _ hk0, ← Finset.mul_prod_erase S (fun k => ((V k).erase v).card) hk0]
    rw [Finset.prod_congr rfl hother, Finset.card_erase_of_mem hv0]
    have hpos : 1 ≤ (V k0).card := Finset.card_pos.mpr ⟨v, hv0⟩
    have hsplit : (V k0).card * ∏ k ∈ S.erase k0, (V k).card =
        ((V k0).card - 1) * ∏ k ∈ S.erase k0, (V k).card + ∏ k ∈ S.erase k0, (V k).card := by
      cases h : (V k0).card with
      | zero => omega
      | succ m => simp [Nat.succ_mul, add_comm]
    rw [hsplit]
    refine Nat.add_le_add_left ?_ _
    have h4 : (S.erase k0).card = 4 := by rw [Finset.card_erase_of_mem hk0, hScard]
    calc ∏ k ∈ S.erase k0, (V k).card
        ≤ ∏ _k ∈ S.erase k0, n := Finset.prod_le_prod' fun k _ => le_trans (Finset.card_le_univ _) (by simp)
      _ = n ^ 4 := by rw [Finset.prod_const, h4]

/-- Counting 5-subsets of `univ` that intersect `B`: at most `|B| * C(n, 4)` (so `24 * card ≤ |B| * n^4`). -/
lemma card_5subsets_touching_set {n : ℕ} (B : Finset (Fin n)) :
    24 * (((Finset.univ : Finset (Fin n)).powersetCard 5).filter (fun S => (S ∩ B).Nonempty)).card ≤
      B.card * n ^ 4 := by
  let F := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter (fun S => (S ∩ B).Nonempty)
  have hsub : F ⊆ B.biUnion fun b =>
      ((Finset.univ : Finset (Fin n)).powersetCard 4).image (fun U => insert b U) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSP, b, hb⟩
    rcases Finset.mem_inter.mp hb with ⟨hbS, hbB⟩
    have hScard : S.card = 5 := (Finset.mem_powersetCard.mp hSP).2
    refine Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_image.mpr ⟨S.erase b, ?_, Finset.insert_erase hbS⟩⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hbS, hScard]⟩
  have hcard_le : F.card ≤ B.card * Nat.choose n 4 := by
    calc F.card ≤ (B.biUnion fun b => ((Finset.univ : Finset (Fin n)).powersetCard 4).image (fun U => insert b U)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ b ∈ B, (((Finset.univ : Finset (Fin n)).powersetCard 4).image (fun U => insert b U)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ B, ((Finset.univ : Finset (Fin n)).powersetCard 4).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = B.card * Nat.choose n 4 := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_fin]
  have hch4 : 24 * Nat.choose n 4 ≤ n ^ 4 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 4
    have hle := Nat.descFactorial_le_pow n 4
    have hf : Nat.factorial 4 = 24 := by decide
    rw [hf] at h; nlinarith
  calc 24 * F.card ≤ 24 * (B.card * Nat.choose n 4) := Nat.mul_le_mul_left 24 hcard_le
    _ = B.card * (24 * Nat.choose n 4) := by ring
    _ ≤ B.card * n ^ 4 := Nat.mul_le_mul_left B.card hch4

/-- Counting 5-subsets of `univ` containing at least one unordered bad edge from `E`:
`6 * card ≤ E.card * n^3` (hence `12 * card ≤ (2 * E.card) * n^3`). -/
lemma card_5subsets_containing_edge {n : ℕ} (E : Finset (Fin n × Fin n)) :
    6 * (((Finset.univ : Finset (Fin n)).powersetCard 5).filter
      (fun S => ∃ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2)).card ≤ E.card * n ^ 3 := by
  let F := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter
    (fun S => ∃ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2)
  have hsub : F ⊆ E.biUnion fun e =>
      ((Finset.univ : Finset (Fin n)).powersetCard 3).image (fun U => insert e.1 (insert e.2 U)) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSP, e, heE, h1S, h2S, hne⟩
    have hScard : S.card = 5 := (Finset.mem_powersetCard.mp hSP).2
    let U := (S.erase e.1).erase e.2
    have h2in : e.2 ∈ S.erase e.1 := Finset.mem_erase.mpr ⟨Ne.symm hne, h2S⟩
    have hUcard : U.card = 3 := by
      rw [Finset.card_erase_of_mem h2in, Finset.card_erase_of_mem h1S, hScard]
    have hrec : insert e.1 (insert e.2 U) = S := by
      rw [Finset.insert_erase h2in, Finset.insert_erase h1S]
    exact Finset.mem_biUnion.mpr ⟨e, heE, Finset.mem_image.mpr
      ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUcard⟩, hrec⟩⟩
  have hcard_le : F.card ≤ E.card * Nat.choose n 3 := by
    calc F.card ≤ (E.biUnion fun e => ((Finset.univ : Finset (Fin n)).powersetCard 3).image (fun U => insert e.1 (insert e.2 U))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ e ∈ E, (((Finset.univ : Finset (Fin n)).powersetCard 3).image (fun U => insert e.1 (insert e.2 U))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ E, ((Finset.univ : Finset (Fin n)).powersetCard 3).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = E.card * Nat.choose n 3 := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_fin]
  have hch3 : 6 * Nat.choose n 3 ≤ n ^ 3 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    have hle := Nat.descFactorial_le_pow n 3
    have hf : Nat.factorial 3 = 6 := by decide
    rw [hf] at h; nlinarith
  calc 6 * F.card ≤ 6 * (E.card * Nat.choose n 3) := Nat.mul_le_mul_left 6 hcard_le
    _ = E.card * (6 * Nat.choose n 3) := by ring
    _ ≤ E.card * n ^ 3 := Nat.mul_le_mul_left E.card hch3

/-- Counting rainbow 5-subsets missing part `r` that contain at least one unordered bad crossing edge
from `E` (`part e.1 ≠ part e.2`): at most `4 * E.card * M^3` (so `≤ 2 * ea * w_max^3 * n^5`),
where `M` bounds every part fiber size! -/
lemma card_dirty_rainbow5_missing_le {n : ℕ} (part : Fin n → Option (Fin 7))
    (M : ℕ) (hM : ∀ k : Fin 7, (Finset.univ.filter (fun u : Fin n => part u = some k)).card ≤ M)
    (E : Finset (Fin n × Fin n))
    (hE : ∀ e ∈ E, ∃ p1 p2 : Fin 7, part e.1 = some p1 ∧ part e.2 = some p2 ∧ p1 ≠ p2)
    (r : Fin 7) :
    let V (k : Fin 7) := Finset.univ.filter (fun u : Fin n => part u = some k)
    let Dr := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S =>
      (∃ y : Fin 7, y ≠ r ∧ ∀ k ∈ (Finset.univ.erase r).erase y, (S ∩ V k).card = 1) ∧
      (∃ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S)
    Dr.card ≤ 4 * E.card * M ^ 3 := by
  intro V Dr
  let E' := E.filter fun e => part e.1 ≠ some r ∧ part e.2 ≠ some r
  let CandK3 (e : Fin n × Fin n) : Finset (Finset (Fin 7)) :=
    ((Finset.univ.erase r).filter (fun k => part e.1 ≠ some k ∧ part e.2 ≠ some k)).powersetCard 3
  have hsub : Dr ⊆ E'.biUnion fun e =>
      ((CandK3 e).biUnion fun K3 =>
        (K3.pi V).image fun g => insert e.1 (insert e.2 (K3.attach.image fun k => g k.1 k.2))) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSP, ⟨y, hyr, hrain⟩, e, heE, h1S, h2S⟩
    rcases hE e heE with ⟨p1, p2, hp1, hp2, hp12⟩
    have hScard : S.card = 5 := (Finset.mem_powersetCard.mp hSP).2
    let A := (Finset.univ.erase r).erase y
    have hAcard : A.card = 5 := by
      have hy : y ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hyr, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    have hS_in_A : ∀ u ∈ S, ∃ k ∈ A, u ∈ V k := by
      have hunion : A.biUnion (fun k => S ∩ V k) = S := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro z hz; rcases Finset.mem_biUnion.mp hz with ⟨k, _, hk⟩; exact (Finset.mem_inter.mp hk).1
        · rw [Finset.card_biUnion]
          · rw [Finset.sum_congr rfl fun k hk => hrain k hk, Finset.sum_const, smul_eq_mul, mul_one, hAcard, hScard]
          · intro a _ b _ hab; show Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
            have ha := (Finset.mem_filter.mp (Finset.mem_inter.mp hz1).2).2
            have hb := (Finset.mem_filter.mp (Finset.mem_inter.mp hz2).2).2
            exact hab (Option.some.inj (ha.symm.trans hb))
      intro u hu
      rw [← hunion] at hu
      rcases Finset.mem_biUnion.mp hu with ⟨k, hk, hzk⟩
      exact ⟨k, hk, (Finset.mem_inter.mp hzk).2⟩
    have hp1A : p1 ∈ A := by
      rcases hS_in_A e.1 h1S with ⟨k, hkA, hkV⟩
      have hkeq : k = p1 := Option.some.inj ((Finset.mem_filter.mp hkV).2.symm.trans hp1)
      exact hkeq ▸ hkA
    have hp2A : p2 ∈ A := by
      rcases hS_in_A e.2 h2S with ⟨k, hkA, hkV⟩
      have hkeq : k = p2 := Option.some.inj ((Finset.mem_filter.mp hkV).2.symm.trans hp2)
      exact hkeq ▸ hkA
    have heE' : e ∈ E' := by
      refine Finset.mem_filter.mpr ⟨heE, ?_, ?_⟩
      · rw [hp1]; intro h; exact (Finset.mem_erase.mp (Finset.erase_subset y _ hp1A)).1 (Option.some.inj h)
      · rw [hp2]; intro h; exact (Finset.mem_erase.mp (Finset.erase_subset y _ hp2A)).1 (Option.some.inj h)
    let K3 := (A.erase p1).erase p2
    have hp2_in : p2 ∈ A.erase p1 := Finset.mem_erase.mpr ⟨Ne.symm hp12, hp2A⟩
    have hK3_card : K3.card = 3 := by
      rw [Finset.card_erase_of_mem hp2_in, Finset.card_erase_of_mem hp1A, hAcard]
    have hK3_mem : K3 ∈ CandK3 e := by
      refine Finset.mem_powersetCard.mpr ⟨fun k hk => ?_, hK3_card⟩
      have hk2 := Finset.mem_erase.mp hk
      have hk1 := Finset.mem_erase.mp hk2.2
      refine Finset.mem_filter.mpr ⟨Finset.erase_subset y _ hk1.2, ?_, ?_⟩
      · rw [hp1]; intro h; exact hk1.1 (Option.some.inj h.symm)
      · rw [hp2]; intro h; exact hk2.1 (Option.some.inj h.symm)
    have hex : ∀ k ∈ K3, ∃ z, S ∩ V k = {z} := fun k hk =>
      Finset.card_eq_one.mp (hrain k (Finset.erase_subset p1 A (Finset.erase_subset p2 _ hk)))
    let g : ∀ k ∈ K3, Fin n := fun k hk => (hex k hk).choose
    have hg_eq : ∀ k (hk : k ∈ K3), S ∩ V k = {g k hk} := fun k hk => (hex k hk).choose_spec
    have hg_inV : ∀ k (hk : k ∈ K3), g k hk ∈ V k := fun k hk =>
      (Finset.mem_inter.mp (by rw [hg_eq k hk]; exact Finset.mem_singleton_self _)).2
    have hg_inS : ∀ k (hk : k ∈ K3), g k hk ∈ S := fun k hk =>
      (Finset.mem_inter.mp (by rw [hg_eq k hk]; exact Finset.mem_singleton_self _)).1
    have hrec : insert e.1 (insert e.2 (K3.attach.image fun k => g k.1 k.2)) = S := by
      ext z; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro (rfl | rfl | ⟨k, rfl⟩)
        · exact h1S
        · exact h2S
        · exact hg_inS k.1 k.2
      · intro hzS
        rcases hS_in_A z hzS with ⟨k, hkA, hkV⟩
        by_cases hk1 : k = p1
        · subst hk1
          have hcard1 := hrain k hkA
          have h1 : z ∈ S ∩ V k := Finset.mem_inter.mpr ⟨hzS, hkV⟩
          have h2 : e.1 ∈ S ∩ V k := Finset.mem_inter.mpr ⟨h1S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩⟩
          exact Or.inl (Finset.card_le_one.mp (le_of_eq hcard1) z h1 e.1 h2)
        · by_cases hk2 : k = p2
          · subst hk2
            have hcard1 := hrain k hkA
            have h1 : z ∈ S ∩ V k := Finset.mem_inter.mpr ⟨hzS, hkV⟩
            have h2 : e.2 ∈ S ∩ V k := Finset.mem_inter.mpr ⟨h2S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩⟩
            exact Or.inr (Or.inl (Finset.card_le_one.mp (le_of_eq hcard1) z h1 e.2 h2))
          · have hkK3 : k ∈ K3 := Finset.mem_erase.mpr ⟨hk2, Finset.mem_erase.mpr ⟨hk1, hkA⟩⟩
            have hm : z ∈ S ∩ V k := Finset.mem_inter.mpr ⟨hzS, hkV⟩
            rw [hg_eq k hkK3, Finset.mem_singleton] at hm
            exact Or.inr (Or.inr ⟨⟨k, hkK3⟩, hm.symm⟩)
    exact Finset.mem_biUnion.mpr ⟨e, heE', Finset.mem_biUnion.mpr
      ⟨K3, hK3_mem, Finset.mem_image.mpr ⟨g, Finset.mem_pi.mpr hg_inV, hrec⟩⟩⟩
  have hCand_card : ∀ e ∈ E', (CandK3 e).card = 4 := by
    intro e heE'
    rcases Finset.mem_filter.mp heE' with ⟨heE, h1r, h2r⟩
    rcases hE e heE with ⟨p1, p2, hp1, hp2, hp12⟩
    have hp1r : p1 ≠ r := fun h => h1r (by rw [hp1, h])
    have hp2r : p2 ≠ r := fun h => h2r (by rw [hp2, h])
    have hset : (Finset.univ.erase r).filter (fun k => part e.1 ≠ some k ∧ part e.2 ≠ some k) =
        ((Finset.univ.erase r).erase p1).erase p2 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, hp1, hp2, ne_eq, Option.some.injEq]
      tauto
    dsimp only [CandK3]
    rw [hset, Finset.card_powersetCard]
    have hp1m : p1 ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hp1r, Finset.mem_univ _⟩
    have hp2m : p2 ∈ (Finset.univ.erase r).erase p1 := Finset.mem_erase.mpr ⟨Ne.symm hp12, Finset.mem_erase.mpr ⟨hp2r, Finset.mem_univ _⟩⟩
    rw [Finset.card_erase_of_mem hp2m, Finset.card_erase_of_mem hp1m, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin]
    decide
  calc Dr.card
      ≤ (E'.biUnion fun e => (CandK3 e).biUnion fun K3 =>
          (K3.pi V).image fun g => insert e.1 (insert e.2 (K3.attach.image fun k => g k.1 k.2))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ e ∈ E', ((CandK3 e).biUnion fun K3 =>
          (K3.pi V).image fun g => insert e.1 (insert e.2 (K3.attach.image fun k => g k.1 k.2))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ e ∈ E', ∑ K3 ∈ CandK3 e, ((K3.pi V).image fun g => insert e.1 (insert e.2 (K3.attach.image fun k => g k.1 k.2))).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    _ ≤ ∑ e ∈ E', ∑ K3 ∈ CandK3 e, (K3.pi V).card :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ ∑ e ∈ E', ∑ _K3 ∈ CandK3 e, M ^ 3 := by
        refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun K3 hK3 => ?_
        rw [Finset.card_pi]
        have hK3c : K3.card = 3 := (Finset.mem_powersetCard.mp hK3).2
        calc ∏ k ∈ K3, (V k).card ≤ ∏ _k ∈ K3, M := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun k _ => hM k)
          _ = M ^ 3 := by rw [Finset.prod_const, hK3c]
    _ = ∑ e ∈ E', (CandK3 e).card * M ^ 3 := by simp [Finset.sum_const]
    _ = ∑ _e ∈ E', 4 * M ^ 3 := Finset.sum_congr rfl fun e he => by rw [hCand_card e he]
    _ = E'.card * (4 * M ^ 3) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ E.card * (4 * M ^ 3) := Nat.mul_le_mul_right _ (Finset.card_filter_le E _)
    _ = 4 * E.card * M ^ 3 := by ring

/-- Counting 5-subsets of `univ` containing at least 2 distinct unordered edges from `E`
(where every edge has `e.1 < e.2` and every vertex has at most `Dmax` incident edges in `E`):
`4 * card ≤ 2 * E.card^2 * n + 2 * E.card * Dmax * n^2`
(i.e., `card ≤ (1/2) * E^2 * n + (1/2) * E * Dmax * n^2 = (1/8)*ea^2*n^5 + (1/4)*ea*dmax*n^5`!). -/
lemma card_5subsets_ge2_edges_le {n : ℕ} (E : Finset (Fin n × Fin n)) (Dmax : ℕ)
    (hElt : ∀ e ∈ E, e.1.val < e.2.val)
    (hdeg : ∀ u : Fin n, (E.filter (fun e => e.1 = u ∨ e.2 = u)).card ≤ Dmax) :
    let F := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S =>
      ∃ e1 ∈ E, ∃ e2 ∈ E, e1 ≠ e2 ∧ e1.1 ∈ S ∧ e1.2 ∈ S ∧ e2.1 ∈ S ∧ e2.2 ∈ S
    4 * F.card ≤ 2 * E.card ^ 2 * n + 2 * E.card * Dmax * n ^ 2 := by
  intro F
  -- Split `F` into `F_disj` (contains 2 vertex-disjoint edges in `E`) and `F_path` (contains 2 edges in `E` sharing a vertex)!
  let F_disj := F.filter fun S =>
    ∃ e1 ∈ E, ∃ e2 ∈ E, e1.1 ∈ S ∧ e1.2 ∈ S ∧ e2.1 ∈ S ∧ e2.2 ∈ S ∧
      e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2
  let F_path := F.filter fun S =>
    ∃ u : Fin n, ∃ e1 ∈ E, ∃ e2 ∈ E, e1 ≠ e2 ∧
      (e1.1 = u ∨ e1.2 = u) ∧ (e2.1 = u ∨ e2.2 = u) ∧
      e1.1 ∈ S ∧ e1.2 ∈ S ∧ e2.1 ∈ S ∧ e2.2 ∈ S
  have hcover : F ⊆ F_disj ∪ F_path := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨_, e1, he1, e2, he2, hne, h11, h12, h21, h22⟩
    by_cases hsh : e1.1 = e2.1 ∨ e1.1 = e2.2 ∨ e1.2 = e2.1 ∨ e1.2 = e2.2
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, ?_⟩)
      rcases hsh with h | h | h | h
      · exact ⟨e1.1, e1, he1, e2, he2, hne, Or.inl rfl, Or.inl h.symm, h11, h12, h21, h22⟩
      · exact ⟨e1.1, e1, he1, e2, he2, hne, Or.inl rfl, Or.inr h.symm, h11, h12, h21, h22⟩
      · exact ⟨e1.2, e1, he1, e2, he2, hne, Or.inr rfl, Or.inl h.symm, h11, h12, h21, h22⟩
      · exact ⟨e1.2, e1, he1, e2, he2, hne, Or.inr rfl, Or.inr h.symm, h11, h12, h21, h22⟩
    · push_neg at hsh
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS, e1, he1, e2, he2, h11, h12, h21, h22, hsh⟩)
  -- Bound `2 * F_disj.card ≤ E.card^2 * n`: unordered pair `{e1, e2}` (`≤ C(|E|, 2) ≤ E^2/2`) × 1 vertex (`n`)!
  have hdisj_le : 2 * F_disj.card ≤ E.card ^ 2 * n := by
    let Pairs := E.powersetCard 2
    have hsubD : F_disj ⊆ Pairs.biUnion fun P =>
        (Finset.univ : Finset (Fin n)).image fun z =>
          P.biUnion (fun e => ({e.1, e.2} : Finset (Fin n))) ∪ {z} := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSF, e1, he1, e2, he2, h11, h12, h21, h22, hd1, hd2, hd3, hd4⟩
      have hScard : S.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSF).1).2
      have hne12 : e1 ≠ e2 := fun h => hd1 (by rw [h])
      have he1_ne : e1.1 ≠ e1.2 := fun h => by have := hElt e1 he1; rw [h] at this; omega
      have he2_ne : e2.1 ≠ e2.2 := fun h => by have := hElt e2 he2; rw [h] at this; omega
      let U4 : Finset (Fin n) := {e1.1, e1.2, e2.1, e2.2}
      have hU4_sub : U4 ⊆ S := by
        intro z hz; simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hU4_card : U4.card = 4 := by
        simp only [U4]
        rw [Finset.card_insert_of_notMem (by simp [he1_ne, hd1, hd2]),
            Finset.card_insert_of_notMem (by simp [hd3, hd4]),
            Finset.card_pair he2_ne]
      have hdiff_card : (S \ U4).card = 1 := by
        rw [Finset.card_sdiff_of_subset hU4_sub, hScard, hU4_card]
      rcases Finset.card_eq_one.mp hdiff_card with ⟨z, hz⟩
      have hPmem : ({e1, e2} : Finset (Fin n × Fin n)) ∈ Pairs :=
        Finset.mem_powersetCard.mpr ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption, Finset.card_pair hne12⟩
      refine Finset.mem_biUnion.mpr ⟨{e1, e2}, hPmem, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, ?_⟩⟩
      have hbi : ({e1, e2} : Finset (Fin n × Fin n)).biUnion (fun e => ({e.1, e.2} : Finset (Fin n))) = U4 := by
        ext x; simp [U4]; tauto
      rw [hbi, ← hz, Finset.union_sdiff_of_subset hU4_sub]
    have hcardD : F_disj.card ≤ Nat.choose E.card 2 * n := by
      calc F_disj.card
          ≤ (Pairs.biUnion fun P => (Finset.univ : Finset (Fin n)).image fun z =>
              P.biUnion (fun e => ({e.1, e.2} : Finset (Fin n))) ∪ {z}).card := Finset.card_le_card hsubD
        _ ≤ ∑ P ∈ Pairs, ((Finset.univ : Finset (Fin n)).image fun z =>
              P.biUnion (fun e => ({e.1, e.2} : Finset (Fin n))) ∪ {z}).card := Finset.card_biUnion_le
        _ ≤ ∑ _P ∈ Pairs, (Finset.univ : Finset (Fin n)).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = Pairs.card * n := by rw [Finset.sum_const, smul_eq_mul, Finset.card_fin]
        _ = Nat.choose E.card 2 * n := by rw [Finset.card_powersetCard]
    have hch2 : 2 * Nat.choose E.card 2 ≤ E.card ^ 2 := by
      have h := Nat.descFactorial_eq_factorial_mul_choose E.card 2
      have hle := Nat.descFactorial_le_pow E.card 2
      have hf : Nat.factorial 2 = 2 := by decide
      rw [hf] at h; nlinarith
    calc 2 * F_disj.card ≤ 2 * (Nat.choose E.card 2 * n) := Nat.mul_le_mul_left 2 hcardD
      _ = (2 * Nat.choose E.card 2) * n := by ring
      _ ≤ E.card ^ 2 * n := Nat.mul_le_mul_right n hch2
  -- Bound `4 * F_path.card ≤ 2 * E.card * Dmax * n^2`:
  -- Pick center `u`, unordered pair `{e1, e2}` incident to `u` (`C(deg(u), 2)` choices), and 2 remaining vertices (`C(n, 2)` choices)!
  have hpath_le : 4 * F_path.card ≤ 2 * E.card * Dmax * n ^ 2 := by
    let Inc (u : Fin n) := E.filter (fun e => e.1 = u ∨ e.2 = u)
    have hsubP : F_path ⊆ (Finset.univ : Finset (Fin n)).biUnion fun u =>
        ((Inc u).powersetCard 2).biUnion fun P =>
          ((Finset.univ : Finset (Fin n)).powersetCard 2).image fun R =>
            P.biUnion (fun e => ({e.1, e.2} : Finset (Fin n))) ∪ R := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSF, u, e1, he1, e2, he2, hne, hu1, hu2, h11, h12, h21, h22⟩
      have hScard : S.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSF).1).2
      have he1I : e1 ∈ Inc u := Finset.mem_filter.mpr ⟨he1, hu1⟩
      have he2I : e2 ∈ Inc u := Finset.mem_filter.mpr ⟨he2, hu2⟩
      let U3 := ({e1, e2} : Finset (Fin n × Fin n)).biUnion (fun e => ({e.1, e.2} : Finset (Fin n)))
      have hU3_sub : U3 ⊆ S := by
        intro z hz
        simp only [U3, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with ⟨e, rfl | rfl, rfl | rfl⟩ <;> assumption
      -- Since `e1 ≠ e2`, both share `u`, and each has `e.1 < e.2`, `U3` has size 3!
      have hU3_card : U3.card = 3 := by
        have h1lt := hElt e1 he1; have h2lt := hElt e2 he2
        let o1 := if e1.1 = u then e1.2 else e1.1
        let o2 := if e2.1 = u then e2.2 else e2.1
        have he1_set : ({e1.1, e1.2} : Finset (Fin n)) = {u, o1} := by
          dsimp [o1]; rcases hu1 with h | h
          · simp [h]
          · have hne' : e1.1 ≠ u := fun h' => by rw [h', ← h] at h1lt; omega
            simp [hne', h, Finset.pair_comm]
        have he2_set : ({e2.1, e2.2} : Finset (Fin n)) = {u, o2} := by
          dsimp [o2]; rcases hu2 with h | h
          · simp [h]
          · have hne' : e2.1 ≠ u := fun h' => by rw [h', ← h] at h2lt; omega
            simp [hne', h, Finset.pair_comm]
        have he1_mem : ∀ x, (x = e1.1 ∨ x = e1.2) ↔ (x = u ∨ x = o1) := fun x => by
          simpa using Finset.ext_iff.mp he1_set x
        have he2_mem : ∀ x, (x = e2.1 ∨ x = e2.2) ↔ (x = u ∨ x = o2) := fun x => by
          simpa using Finset.ext_iff.mp he2_set x
        have hU3_eq : U3 = {u, o1, o2} := by
          ext z; simp only [U3, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨e, rfl | rfl, hz⟩
            · rw [he1_mem] at hz; tauto
            · rw [he2_mem] at hz; tauto
          · rintro (rfl | rfl | rfl)
            · exact ⟨e1, Or.inl rfl, (he1_mem u).mpr (Or.inl rfl)⟩
            · exact ⟨e1, Or.inl rfl, (he1_mem o1).mpr (Or.inr rfl)⟩
            · exact ⟨e2, Or.inr rfl, (he2_mem o2).mpr (Or.inr rfl)⟩
        have huo1 : u ≠ o1 := by
          dsimp [o1]; rcases hu1 with h | h
          · simp [h]; intro heq; rw [h, ← heq] at h1lt; omega
          · have hne' : e1.1 ≠ u := fun h' => by rw [h', ← h] at h1lt; omega
            simp [hne']; exact Ne.symm hne'
        have huo2 : u ≠ o2 := by
          dsimp [o2]; rcases hu2 with h | h
          · simp [h]; intro heq; rw [h, ← heq] at h2lt; omega
          · have hne' : e2.1 ≠ u := fun h' => by rw [h', ← h] at h2lt; omega
            simp [hne']; exact Ne.symm hne'
        have ho12 : o1 ≠ o2 := by
          intro ho
          have hpair : ({e1.1, e1.2} : Finset (Fin n)) = {e2.1, e2.2} := by rw [he1_set, he2_set, ho]
          have h1m : e1.1 ∈ ({e2.1, e2.2} : Finset (Fin n)) := by rw [← hpair]; simp
          have h2m : e1.2 ∈ ({e2.1, e2.2} : Finset (Fin n)) := by rw [← hpair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
          rcases h1m with h1a | h1b <;> rcases h2m with h2a | h2b
          · rw [h1a, h2a] at h1lt; omega
          · exact hne (Prod.ext h1a h2b)
          · rw [h1b, h2a] at h1lt; omega
          · rw [h1b, h2b] at h1lt; omega
        rw [hU3_eq, Finset.card_insert_of_notMem (by simp [huo1, huo2]), Finset.card_pair ho12]
      have hR_card : (S \ U3).card = 2 := by rw [Finset.card_sdiff_of_subset hU3_sub, hScard, hU3_card]
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨{e1, e2}, Finset.mem_powersetCard.mpr ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption, Finset.card_pair hne⟩,
         Finset.mem_image.mpr ⟨S \ U3, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hR_card⟩,
           Finset.union_sdiff_of_subset hU3_sub⟩⟩⟩
    have hcardP : F_path.card ≤ (∑ u : Fin n, Nat.choose (Inc u).card 2) * Nat.choose n 2 := by
      rw [Finset.sum_mul]
      calc F_path.card
          ≤ ((Finset.univ : Finset (Fin n)).biUnion fun u =>
              ((Inc u).powersetCard 2).biUnion fun P =>
                ((Finset.univ : Finset (Fin n)).powersetCard 2).image fun R =>
                  P.biUnion (fun e => ({e.1, e.2} : Finset (Fin n))) ∪ R).card := Finset.card_le_card hsubP
        _ ≤ ∑ u : Fin n, (((Inc u).powersetCard 2).biUnion fun P =>
              ((Finset.univ : Finset (Fin n)).powersetCard 2).image fun R =>
                P.biUnion (fun e => ({e.1, e.2} : Finset (Fin n))) ∪ R).card := Finset.card_biUnion_le
        _ ≤ ∑ u : Fin n, ∑ P ∈ (Inc u).powersetCard 2,
              (((Finset.univ : Finset (Fin n)).powersetCard 2).image fun R =>
                P.biUnion (fun e => ({e.1, e.2} : Finset (Fin n))) ∪ R).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ u : Fin n, ∑ _P ∈ (Inc u).powersetCard 2, ((Finset.univ : Finset (Fin n)).powersetCard 2).card :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ u : Fin n, Nat.choose (Inc u).card 2 * Nat.choose n 2 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_fin]
    have hsum_deg : ∑ u : Fin n, (Inc u).card = 2 * E.card := by
      simp only [Inc, Finset.card_filter]
      rw [Finset.sum_comm]
      have heach : ∀ e ∈ E, (∑ u : Fin n, if e.1 = u ∨ e.2 = u then 1 else 0) = 2 := by
        intro e he
        have hne : e.1 ≠ e.2 := fun h => by have := hElt e he; rw [h] at this; omega
        rw [← Finset.card_filter]
        have hset : Finset.univ.filter (fun u : Fin n => e.1 = u ∨ e.2 = u) = {e.1, e.2} := by
          ext u; simp [eq_comm]
        rw [hset, Finset.card_pair hne]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_ch2 : 2 * ∑ u : Fin n, Nat.choose (Inc u).card 2 ≤ 2 * E.card * Dmax := by
      rw [Finset.mul_sum]
      calc ∑ u : Fin n, 2 * Nat.choose (Inc u).card 2
          ≤ ∑ u : Fin n, (Inc u).card * (Inc u).card := by
            refine Finset.sum_le_sum fun u _ => ?_
            have h := Nat.descFactorial_eq_factorial_mul_choose (Inc u).card 2
            have hle := Nat.descFactorial_le_pow (Inc u).card 2
            have hf : Nat.factorial 2 = 2 := by decide
            rw [hf] at h; rw [sq] at hle; nlinarith
        _ ≤ ∑ u : Fin n, (Inc u).card * Dmax := Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ (hdeg u)
        _ = (∑ u : Fin n, (Inc u).card) * Dmax := by rw [← Finset.sum_mul]
        _ = 2 * E.card * Dmax := by rw [hsum_deg]
    have hch2n : 2 * Nat.choose n 2 ≤ n ^ 2 := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 2
      have hle := Nat.descFactorial_le_pow n 2
      have hf : Nat.factorial 2 = 2 := by decide
      rw [hf] at h; nlinarith
    calc 4 * F_path.card
        ≤ 4 * ((∑ u : Fin n, Nat.choose (Inc u).card 2) * Nat.choose n 2) := Nat.mul_le_mul_left 4 hcardP
      _ = (2 * ∑ u : Fin n, Nat.choose (Inc u).card 2) * (2 * Nat.choose n 2) := by ring
      _ ≤ (2 * E.card * Dmax) * n ^ 2 := Nat.mul_le_mul hsum_ch2 hch2n
      _ = 2 * E.card * Dmax * n ^ 2 := by ring
  have hF_le : F.card ≤ F_disj.card + F_path.card :=
    le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
  linarith

end Paley7T6Inducibility.Bernstein

