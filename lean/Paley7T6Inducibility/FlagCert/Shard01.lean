import Paley7T6Inducibility.FlagCert.Params

namespace Paley7T6Inducibility.FlagCert

/-- Pure-kernel per-host verification of hosts `0..37` (38 hosts). -/
private lemma h_0 : checkHostOne 0 = true := checkHostOne_of_mask (m := 0) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_1 : checkHostOne 1 = true := checkHostOne_of_mask (m := 524288) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_2 : checkHostOne 2 = true := checkHostOne_of_mask (m := 65536) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_3 : checkHostOne 3 = true := checkHostOne_of_mask (m := 1114112) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_4 : checkHostOne 4 = true := checkHostOne_of_mask (m := 81920) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_5 : checkHostOne 5 = true := checkHostOne_of_mask (m := 1056768) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_6 : checkHostOne 6 = true := checkHostOne_of_mask (m := 155648) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_7 : checkHostOne 7 = true := checkHostOne_of_mask (m := 4096) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_8 : checkHostOne 8 = true := checkHostOne_of_mask (m := 266240) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_9 : checkHostOne 9 = true := checkHostOne_of_mask (m := 1314816) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_10 : checkHostOne 10 = true := checkHostOne_of_mask (m := 428032) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_11 : checkHostOne 11 = true := checkHostOne_of_mask (m := 624640) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_12 : checkHostOne 12 = true := checkHostOne_of_mask (m := 66560) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_13 : checkHostOne 13 = true := checkHostOne_of_mask (m := 267264) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_14 : checkHostOne 14 = true := checkHostOne_of_mask (m := 1049088) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_15 : checkHostOne 15 = true := checkHostOne_of_mask (m := 4608) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_16 : checkHostOne 16 = true := checkHostOne_of_mask (m := 1053184) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_17 : checkHostOne 17 = true := checkHostOne_of_mask (m := 5632) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_18 : checkHostOne 18 = true := checkHostOne_of_mask (m := 262400) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_19 : checkHostOne 19 = true := checkHostOne_of_mask (m := 1310976) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_20 : checkHostOne 20 = true := checkHostOne_of_mask (m := 278784) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_21 : checkHostOne 21 = true := checkHostOne_of_mask (m := 532736) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_22 : checkHostOne 22 = true := checkHostOne_of_mask (m := 1319168) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_23 : checkHostOne 23 = true := checkHostOne_of_mask (m := 790784) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_24 : checkHostOne 24 = true := checkHostOne_of_mask (m := 541440) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_25 : checkHostOne 25 = true := checkHostOne_of_mask (m := 8960) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_26 : checkHostOne 26 = true := checkHostOne_of_mask (m := 1839872) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_27 : checkHostOne 27 = true := checkHostOne_of_mask (m := 128) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_28 : checkHostOne 28 = true := checkHostOne_of_mask (m := 524416) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_29 : checkHostOne 29 = true := checkHostOne_of_mask (m := 1114240) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_30 : checkHostOne 30 = true := checkHostOne_of_mask (m := 32896) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_31 : checkHostOne 31 = true := checkHostOne_of_mask (m := 295040) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_32 : checkHostOne 32 = true := checkHostOne_of_mask (m := 1343616) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_33 : checkHostOne 33 = true := checkHostOne_of_mask (m := 426112) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_34 : checkHostOne 34 = true := checkHostOne_of_mask (m := 622720) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_35 : checkHostOne 35 = true := checkHostOne_of_mask (m := 1511552) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_36 : checkHostOne 36 = true := checkHostOne_of_mask (m := 1937536) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_37 : checkHostOne 37 = true := checkHostOne_of_mask (m := 755840) (by decide) (by decide +kernel) (by decide +kernel)

theorem shard01_ok : checkHostRange 0 38 = true := by
  apply checkHostRange_of_ones
  intro off
  fin_cases off
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14
  · exact h_15
  · exact h_16
  · exact h_17
  · exact h_18
  · exact h_19
  · exact h_20
  · exact h_21
  · exact h_22
  · exact h_23
  · exact h_24
  · exact h_25
  · exact h_26
  · exact h_27
  · exact h_28
  · exact h_29
  · exact h_30
  · exact h_31
  · exact h_32
  · exact h_33
  · exact h_34
  · exact h_35
  · exact h_36
  · exact h_37

end Paley7T6Inducibility.FlagCert
