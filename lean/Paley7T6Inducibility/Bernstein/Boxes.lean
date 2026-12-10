import Paley7T6Inducibility.Bernstein.Engine

/-!
# Pure-Kernel Box Certificates for `T₆(P₇)` Cleaning (Pass-1 + Stage-A Cubes)

Verifies all 11 axis-aligned corner-maximum box certificates in exact integer arithmetic
via `decide +kernel`:
- 5 Pass-1 non-`P₇` half-cube orbit representatives (`mask ∈ {0, 1, 3, 7, 13}`, `polyFull ≤ 7/2`),
- 6 corner-0 cube-slope certificates (`cubeSlopeObj (6/5) (4/5) (1/6) slope ≤ 0`) covering
  Original-`P` (`[0, 1/2]`) and the 6-step Stage-A contraction down to `dmax ≤ 1/60`.
-/

namespace Paley7T6Inducibility.Bernstein

/-- Lower endpoint `A_j ∈ {0, 1}` (scale `K = 2`) for half-cube mask `m : Nat`. -/
def halfCubeA (m : Nat) : Fin 7 → Int :=
  fun j => if ((m >>> j.val) &&& 1) != 0 then 1 else 0

/-- Upper endpoint `B_j = A_j + 1 ∈ {1, 2}` (scale `K = 2`) for half-cube mask `m : Nat`. -/
def halfCubeB (m : Nat) : Fin 7 → Int :=
  fun j => halfCubeA m j + 1

private theorem pass1_rep0_ok : checkPass1Box 2 (halfCubeA 0) (halfCubeB 0) 7 2 = true := by decide +kernel
private theorem pass1_rep1_ok : checkPass1Box 2 (halfCubeA 1) (halfCubeB 1) 7 2 = true := by decide +kernel
private theorem pass1_rep3_ok : checkPass1Box 2 (halfCubeA 3) (halfCubeB 3) 7 2 = true := by decide +kernel
private theorem pass1_rep7_ok : checkPass1Box 2 (halfCubeA 7) (halfCubeB 7) 7 2 = true := by decide +kernel
private theorem pass1_rep13_ok : checkPass1Box 2 (halfCubeA 13) (halfCubeB 13) 7 2 = true := by decide +kernel

/-- Pass-1 bound `polyFull p ≤ 7/2` on any of the 5 non-`P₇` half-cube orbit representatives. -/
theorem pass1_rep_bound {m : Nat} (hm : m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 7 ∨ m = 13)
    (p : Fin 7 → ℝ)
    (hp : ∀ j : Fin 7, (halfCubeA m j : ℝ) / 2 ≤ p j ∧ p j ≤ (halfCubeB m j : ℝ) / 2) :
    polyFull p ≤ 7 / 2 := by
  have hok : checkPass1Box 2 (halfCubeA m) (halfCubeB m) 7 2 = true := by
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact pass1_rep0_ok
    · exact pass1_rep1_ok
    · exact pass1_rep3_ok
    · exact pass1_rep7_ok
    · exact pass1_rep13_ok
  simpa using pass1Box_sound (by omega : (0 : Int) < 2) (halfCubeA m) (halfCubeB m)
    (by omega : (0 : Int) < 2) hok p (by simpa using hp)

/-! ### Corner-0 Cube-Slope Certificates (`c_ub = 6/5`, `c_lb = 4/5`, `c50 = 1/6`) -/

private theorem cube_half_ok   : checkCubeSlopeBox 2 1 1 1 = true := by decide +kernel
private theorem cube_13_25_ok  : checkCubeSlopeBox 25 13 19 20 = true := by decide +kernel
private theorem cube_9_20_ok   : checkCubeSlopeBox 20 9 23 20 = true := by decide +kernel
private theorem cube_1_3_ok    : checkCubeSlopeBox 3 1 8 5 = true := by decide +kernel
private theorem cube_1_4_ok    : checkCubeSlopeBox 4 1 2 1 = true := by decide +kernel
private theorem cube_3_20_ok   : checkCubeSlopeBox 20 3 27 10 = true := by decide +kernel

theorem cubeSlope_half (q : Fin 7 → ℝ) (hq0 : 0 ≤ q 0 ∧ q 0 ≤ 1)
    (hqk : ∀ k : Fin 7, k ≠ 0 → 0 ≤ q k ∧ q k ≤ 1 / 2) :
    cubeSlopeObj (6 / 5) (4 / 5) (1 / 6) 1 q ≤ 0 := by
  simpa using cubeSlopeBox_sound (by omega : (0 : Int) < 2) (by omega : (0 : Int) < 1)
    cube_half_ok q hq0 (by simpa using hqk)

theorem cubeSlope_13_25 (q : Fin 7 → ℝ) (hq0 : 0 ≤ q 0 ∧ q 0 ≤ 1)
    (hqk : ∀ k : Fin 7, k ≠ 0 → 0 ≤ q k ∧ q k ≤ 13 / 25) :
    cubeSlopeObj (6 / 5) (4 / 5) (1 / 6) (19 / 20) q ≤ 0 := by
  simpa using cubeSlopeBox_sound (by omega : (0 : Int) < 25) (by omega : (0 : Int) < 20)
    cube_13_25_ok q hq0 (by simpa using hqk)

theorem cubeSlope_9_20 (q : Fin 7 → ℝ) (hq0 : 0 ≤ q 0 ∧ q 0 ≤ 1)
    (hqk : ∀ k : Fin 7, k ≠ 0 → 0 ≤ q k ∧ q k ≤ 9 / 20) :
    cubeSlopeObj (6 / 5) (4 / 5) (1 / 6) (23 / 20) q ≤ 0 := by
  simpa using cubeSlopeBox_sound (by omega : (0 : Int) < 20) (by omega : (0 : Int) < 20)
    cube_9_20_ok q hq0 (by simpa using hqk)

theorem cubeSlope_1_3 (q : Fin 7 → ℝ) (hq0 : 0 ≤ q 0 ∧ q 0 ≤ 1)
    (hqk : ∀ k : Fin 7, k ≠ 0 → 0 ≤ q k ∧ q k ≤ 1 / 3) :
    cubeSlopeObj (6 / 5) (4 / 5) (1 / 6) (8 / 5) q ≤ 0 := by
  simpa using cubeSlopeBox_sound (by omega : (0 : Int) < 3) (by omega : (0 : Int) < 5)
    cube_1_3_ok q hq0 (by simpa using hqk)

theorem cubeSlope_1_4 (q : Fin 7 → ℝ) (hq0 : 0 ≤ q 0 ∧ q 0 ≤ 1)
    (hqk : ∀ k : Fin 7, k ≠ 0 → 0 ≤ q k ∧ q k ≤ 1 / 4) :
    cubeSlopeObj (6 / 5) (4 / 5) (1 / 6) 2 q ≤ 0 := by
  simpa using cubeSlopeBox_sound (by omega : (0 : Int) < 4) (by omega : (0 : Int) < 1)
    cube_1_4_ok q hq0 (by simpa using hqk)

theorem cubeSlope_3_20 (q : Fin 7 → ℝ) (hq0 : 0 ≤ q 0 ∧ q 0 ≤ 1)
    (hqk : ∀ k : Fin 7, k ≠ 0 → 0 ≤ q k ∧ q k ≤ 3 / 20) :
    cubeSlopeObj (6 / 5) (4 / 5) (1 / 6) (27 / 10) q ≤ 0 := by
  simpa using cubeSlopeBox_sound (by omega : (0 : Int) < 20) (by omega : (0 : Int) < 10)
    cube_3_20_ok q hq0 (by simpa using hqk)

end Paley7T6Inducibility.Bernstein
