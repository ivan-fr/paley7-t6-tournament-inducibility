import Paley7T6Inducibility.FlagCert.Params

namespace Paley7T6Inducibility.FlagCert

/-- Pure-kernel per-host verification of hosts `38..75` (38 hosts). -/
private lemma h_38 : checkHostOne 38 = true := checkHostOne_of_mask (m := 42112) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_39 : checkHostOne 39 = true := checkHostOne_of_mask (m := 566400) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_40 : checkHostOne 40 = true := checkHostOne_of_mask (m := 1352832) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_41 : checkHostOne 41 = true := checkHostOne_of_mask (m := 1090176) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_42 : checkHostOne 42 = true := checkHostOne_of_mask (m := 282688) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_43 : checkHostOne 43 = true := checkHostOne_of_mask (m := 536640) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_44 : checkHostOne 44 = true := checkHostOne_of_mask (m := 313408) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_45 : checkHostOne 45 = true := checkHostOne_of_mask (m := 43072) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_46 : checkHostOne 46 = true := checkHostOne_of_mask (m := 1091648) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_47 : checkHostOne 47 = true := checkHostOne_of_mask (m := 567360) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_48 : checkHostOne 48 = true := checkHostOne_of_mask (m := 399424) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_49 : checkHostOne 49 = true := checkHostOne_of_mask (m := 71744) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_50 : checkHostOne 50 = true := checkHostOne_of_mask (m := 1120320) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_51 : checkHostOne 51 = true := checkHostOne_of_mask (m := 596032) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_52 : checkHostOne 52 = true := checkHostOne_of_mask (m := 1513536) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_53 : checkHostOne 53 = true := checkHostOne_of_mask (m := 825408) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_54 : checkHostOne 54 = true := checkHostOne_of_mask (m := 44096) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_55 : checkHostOne 55 = true := checkHostOne_of_mask (m := 1874496) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_56 : checkHostOne 56 = true := checkHostOne_of_mask (m := 65568) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_57 : checkHostOne 57 = true := checkHostOne_of_mask (m := 266272) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_58 : checkHostOne 58 = true := checkHostOne_of_mask (m := 4640) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_59 : checkHostOne 59 = true := checkHostOne_of_mask (m := 262432) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_60 : checkHostOne 60 = true := checkHostOne_of_mask (m := 8992) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_61 : checkHostOne 61 = true := checkHostOne_of_mask (m := 295072) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_62 : checkHostOne 62 = true := checkHostOne_of_mask (m := 43104) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_63 : checkHostOne 63 = true := checkHostOne_of_mask (m := 71776) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_64 : checkHostOne 64 = true := checkHostOne_of_mask (m := 1048592) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_65 : checkHostOne 65 = true := checkHostOne_of_mask (m := 4112) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_66 : checkHostOne 66 = true := checkHostOne_of_mask (m := 1052688) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_67 : checkHostOne 67 = true := checkHostOne_of_mask (m := 5136) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_68 : checkHostOne 68 = true := checkHostOne_of_mask (m := 1053200) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_69 : checkHostOne 69 = true := checkHostOne_of_mask (m := 1054224) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_70 : checkHostOne 70 = true := checkHostOne_of_mask (m := 1048720) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_71 : checkHostOne 71 = true := checkHostOne_of_mask (m := 32912) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_72 : checkHostOne 72 = true := checkHostOne_of_mask (m := 1081488) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_73 : checkHostOne 73 = true := checkHostOne_of_mask (m := 50320) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_74 : checkHostOne 74 = true := checkHostOne_of_mask (m := 1090704) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_75 : checkHostOne 75 = true := checkHostOne_of_mask (m := 1098384) (by decide) (by decide +kernel) (by decide +kernel)

theorem shard02_ok : checkHostRange 38 38 = true := by
  apply checkHostRange_of_ones
  intro off
  fin_cases off
  · exact h_38
  · exact h_39
  · exact h_40
  · exact h_41
  · exact h_42
  · exact h_43
  · exact h_44
  · exact h_45
  · exact h_46
  · exact h_47
  · exact h_48
  · exact h_49
  · exact h_50
  · exact h_51
  · exact h_52
  · exact h_53
  · exact h_54
  · exact h_55
  · exact h_56
  · exact h_57
  · exact h_58
  · exact h_59
  · exact h_60
  · exact h_61
  · exact h_62
  · exact h_63
  · exact h_64
  · exact h_65
  · exact h_66
  · exact h_67
  · exact h_68
  · exact h_69
  · exact h_70
  · exact h_71
  · exact h_72
  · exact h_73
  · exact h_74
  · exact h_75

end Paley7T6Inducibility.FlagCert
