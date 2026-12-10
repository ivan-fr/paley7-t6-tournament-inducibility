import Paley7T6Inducibility.FlagCert.CanonBridgeCore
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

/-!
# Canonical Position Bridge Final Assembly

Combines the 12 pure-kernel order-7 host shards (`Shard01`..`Shard12`) with the
`S₇`-averaging identity `sum_perm_canonTerm_eq` to obtain `all_tourn7_canon_bound`.
-/

namespace Paley7T6Inducibility.FlagCert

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

/-- **Universal Order-7 Certificate Theorem**:
EVERY 7-vertex tournament `H` satisfies `∑ e : Equiv.Perm (Fin 7), canonTerm (H.induced e) ≤ 60 * certBoundNum`. -/
theorem all_tourn7_canon_bound (H : Tournament 7) :
    (∑ e : Equiv.Perm (Fin 7), canonTerm (H.induced e e.injective)) ≤ 60 * certBoundNum := by
  rcases exists_iso_host7 H with ⟨hi, hiso⟩
  rw [sum_perm_canonTerm_iso hiso, sum_perm_canonTerm_eq (host7 hi)]
  linarith [host7_cert_all hi]

end Paley7T6Inducibility.FlagCert
