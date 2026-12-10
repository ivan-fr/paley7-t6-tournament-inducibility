import Paley7T6Inducibility.FlagCert.Params

namespace Paley7T6Inducibility.FlagCert

/-- Pure-kernel per-host verification of hosts `76..113` (38 hosts). -/
private lemma h_76 : checkHostOne 76 = true := checkHostOne_of_mask (m := 51280) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_77 : checkHostOne 77 = true := checkHostOne_of_mask (m := 1091664) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_78 : checkHostOne 78 = true := checkHostOne_of_mask (m := 137296) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_79 : checkHostOne 79 = true := checkHostOne_of_mask (m := 1120336) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_80 : checkHostOne 80 = true := checkHostOne_of_mask (m := 1053232) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_81 : checkHostOne 81 = true := checkHostOne_of_mask (m := 32944) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_82 : checkHostOne 82 = true := checkHostOne_of_mask (m := 1091696) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_83 : checkHostOne 83 = true := checkHostOne_of_mask (m := 1120368) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_84 : checkHostOne 84 = true := checkHostOne_of_mask (m := 262152) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_85 : checkHostOne 85 = true := checkHostOne_of_mask (m := 1310728) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_86 : checkHostOne 86 = true := checkHostOne_of_mask (m := 278536) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_87 : checkHostOne 87 = true := checkHostOne_of_mask (m := 532488) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_88 : checkHostOne 88 = true := checkHostOne_of_mask (m := 1318920) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_89 : checkHostOne 89 = true := checkHostOne_of_mask (m := 790536) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_90 : checkHostOne 90 = true := checkHostOne_of_mask (m := 263176) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_91 : checkHostOne 91 = true := checkHostOne_of_mask (m := 524808) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_92 : checkHostOne 92 = true := checkHostOne_of_mask (m := 1311240) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_93 : checkHostOne 93 = true := checkHostOne_of_mask (m := 541192) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_94 : checkHostOne 94 = true := checkHostOne_of_mask (m := 1327624) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_95 : checkHostOne 95 = true := checkHostOne_of_mask (m := 1581576) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_96 : checkHostOne 96 = true := checkHostOne_of_mask (m := 1839624) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_97 : checkHostOne 97 = true := checkHostOne_of_mask (m := 786696) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_98 : checkHostOne 98 = true := checkHostOne_of_mask (m := 1843464) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_99 : checkHostOne 99 = true := checkHostOne_of_mask (m := 136) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_100 : checkHostOne 100 = true := checkHostOne_of_mask (m := 262280) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_101 : checkHostOne 101 = true := checkHostOne_of_mask (m := 1310856) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_102 : checkHostOne 102 = true := checkHostOne_of_mask (m := 393352) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_103 : checkHostOne 103 = true := checkHostOne_of_mask (m := 589960) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_104 : checkHostOne 104 = true := checkHostOne_of_mask (m := 1376392) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_105 : checkHostOne 105 = true := checkHostOne_of_mask (m := 819336) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_106 : checkHostOne 106 = true := checkHostOne_of_mask (m := 1335368) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_107 : checkHostOne 107 = true := checkHostOne_of_mask (m := 1847368) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_108 : checkHostOne 108 = true := checkHostOne_of_mask (m := 665672) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_109 : checkHostOne 109 = true := checkHostOne_of_mask (m := 1452104) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_110 : checkHostOne 110 = true := checkHostOne_of_mask (m := 1648712) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_111 : checkHostOne 111 = true := checkHostOne_of_mask (m := 1878088) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_112 : checkHostOne 112 = true := checkHostOne_of_mask (m := 1906760) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_113 : checkHostOne 113 = true := checkHostOne_of_mask (m := 262312) (by decide) (by decide +kernel) (by decide +kernel)

theorem shard03_ok : checkHostRange 76 38 = true := by
  apply checkHostRange_of_ones
  intro off
  fin_cases off
  · exact h_76
  · exact h_77
  · exact h_78
  · exact h_79
  · exact h_80
  · exact h_81
  · exact h_82
  · exact h_83
  · exact h_84
  · exact h_85
  · exact h_86
  · exact h_87
  · exact h_88
  · exact h_89
  · exact h_90
  · exact h_91
  · exact h_92
  · exact h_93
  · exact h_94
  · exact h_95
  · exact h_96
  · exact h_97
  · exact h_98
  · exact h_99
  · exact h_100
  · exact h_101
  · exact h_102
  · exact h_103
  · exact h_104
  · exact h_105
  · exact h_106
  · exact h_107
  · exact h_108
  · exact h_109
  · exact h_110
  · exact h_111
  · exact h_112
  · exact h_113

end Paley7T6Inducibility.FlagCert
