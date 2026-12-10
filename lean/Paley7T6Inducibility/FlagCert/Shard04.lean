import Paley7T6Inducibility.FlagCert.Params

namespace Paley7T6Inducibility.FlagCert

/-- Pure-kernel per-host verification of hosts `114..151` (38 hosts). -/
private lemma h_114 : checkHostOne 114 = true := checkHostOne_of_mask (m := 65704) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_115 : checkHostOne 115 = true := checkHostOne_of_mask (m := 525336) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_116 : checkHostOne 116 = true := checkHostOne_of_mask (m := 1835288) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_117 : checkHostOne 117 = true := checkHostOne_of_mask (m := 152) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_118 : checkHostOne 118 = true := checkHostOne_of_mask (m := 1048728) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_119 : checkHostOne 119 = true := checkHostOne_of_mask (m := 524440) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_120 : checkHostOne 120 = true := checkHostOne_of_mask (m := 131224) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_121 : checkHostOne 121 = true := checkHostOne_of_mask (m := 655512) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_122 : checkHostOne 122 = true := checkHostOne_of_mask (m := 1114264) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_123 : checkHostOne 123 = true := checkHostOne_of_mask (m := 1867928) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_124 : checkHostOne 124 = true := checkHostOne_of_mask (m := 17976) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_125 : checkHostOne 125 = true := checkHostOne_of_mask (m := 529976) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_126 : checkHostOne 126 = true := checkHostOne_of_mask (m := 566456) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_127 : checkHostOne 127 = true := checkHostOne_of_mask (m := 1114116) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_128 : checkHostOne 128 = true := checkHostOne_of_mask (m := 32772) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_129 : checkHostOne 129 = true := checkHostOne_of_mask (m := 294916) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_130 : checkHostOne 130 = true := checkHostOne_of_mask (m := 1343492) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_131 : checkHostOne 131 = true := checkHostOne_of_mask (m := 425988) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_132 : checkHostOne 132 = true := checkHostOne_of_mask (m := 622596) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_133 : checkHostOne 133 = true := checkHostOne_of_mask (m := 1511428) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_134 : checkHostOne 134 = true := checkHostOne_of_mask (m := 1937412) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_135 : checkHostOne 135 = true := checkHostOne_of_mask (m := 755716) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_136 : checkHostOne 136 = true := checkHostOne_of_mask (m := 295940) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_137 : checkHostOne 137 = true := checkHostOne_of_mask (m := 33284) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_138 : checkHostOne 138 = true := checkHostOne_of_mask (m := 1081860) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_139 : checkHostOne 139 = true := checkHostOne_of_mask (m := 393476) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_140 : checkHostOne 140 = true := checkHostOne_of_mask (m := 65796) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_141 : checkHostOne 141 = true := checkHostOne_of_mask (m := 1114372) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_142 : checkHostOne 142 = true := checkHostOne_of_mask (m := 590084) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_143 : checkHostOne 143 = true := checkHostOne_of_mask (m := 1376516) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_144 : checkHostOne 144 = true := checkHostOne_of_mask (m := 1507588) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_145 : checkHostOne 145 = true := checkHostOne_of_mask (m := 295172) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_146 : checkHostOne 146 = true := checkHostOne_of_mask (m := 1343748) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_147 : checkHostOne 147 = true := checkHostOne_of_mask (m := 819460) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_148 : checkHostOne 148 = true := checkHostOne_of_mask (m := 1933572) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_149 : checkHostOne 149 = true := checkHostOne_of_mask (m := 426116) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_150 : checkHostOne 150 = true := checkHostOne_of_mask (m := 98436) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_151 : checkHostOne 151 = true := checkHostOne_of_mask (m := 1147012) (by decide) (by decide +kernel) (by decide +kernel)

theorem shard04_ok : checkHostRange 114 38 = true := by
  apply checkHostRange_of_ones
  intro off
  fin_cases off
  · exact h_114
  · exact h_115
  · exact h_116
  · exact h_117
  · exact h_118
  · exact h_119
  · exact h_120
  · exact h_121
  · exact h_122
  · exact h_123
  · exact h_124
  · exact h_125
  · exact h_126
  · exact h_127
  · exact h_128
  · exact h_129
  · exact h_130
  · exact h_131
  · exact h_132
  · exact h_133
  · exact h_134
  · exact h_135
  · exact h_136
  · exact h_137
  · exact h_138
  · exact h_139
  · exact h_140
  · exact h_141
  · exact h_142
  · exact h_143
  · exact h_144
  · exact h_145
  · exact h_146
  · exact h_147
  · exact h_148
  · exact h_149
  · exact h_150
  · exact h_151

end Paley7T6Inducibility.FlagCert
