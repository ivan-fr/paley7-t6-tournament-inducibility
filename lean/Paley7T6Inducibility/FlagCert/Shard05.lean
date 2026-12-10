import Paley7T6Inducibility.FlagCert.Params

namespace Paley7T6Inducibility.FlagCert

/-- Pure-kernel per-host verification of hosts `152..189` (38 hosts). -/
private lemma h_152 : checkHostOne 152 = true := checkHostOne_of_mask (m := 622724) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_153 : checkHostOne 153 = true := checkHostOne_of_mask (m := 753796) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_154 : checkHostOne 154 = true := checkHostOne_of_mask (m := 33316) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_155 : checkHostOne 155 = true := checkHostOne_of_mask (m := 65828) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_156 : checkHostOne 156 = true := checkHostOne_of_mask (m := 98468) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_157 : checkHostOne 157 = true := checkHostOne_of_mask (m := 33812) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_158 : checkHostOne 158 = true := checkHostOne_of_mask (m := 1081876) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_159 : checkHostOne 159 = true := checkHostOne_of_mask (m := 131348) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_160 : checkHostOne 160 = true := checkHostOne_of_mask (m := 1114388) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_161 : checkHostOne 161 = true := checkHostOne_of_mask (m := 1868052) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_162 : checkHostOne 162 = true := checkHostOne_of_mask (m := 163988) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_163 : checkHostOne 163 = true := checkHostOne_of_mask (m := 1147028) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_164 : checkHostOne 164 = true := checkHostOne_of_mask (m := 1106004) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_165 : checkHostOne 165 = true := checkHostOne_of_mask (m := 577620) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_166 : checkHostOne 166 = true := checkHostOne_of_mask (m := 1364052) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_167 : checkHostOne 167 = true := checkHostOne_of_mask (m := 1618004) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_168 : checkHostOne 168 = true := checkHostOne_of_mask (m := 66572) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_169 : checkHostOne 169 = true := checkHostOne_of_mask (m := 131596) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_170 : checkHostOne 170 = true := checkHostOne_of_mask (m := 655884) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_171 : checkHostOne 171 = true := checkHostOne_of_mask (m := 1442316) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_172 : checkHostOne 172 = true := checkHostOne_of_mask (m := 66060) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_173 : checkHostOne 173 = true := checkHostOne_of_mask (m := 1114636) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_174 : checkHostOne 174 = true := checkHostOne_of_mask (m := 1868300) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_175 : checkHostOne 175 = true := checkHostOne_of_mask (m := 268) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_176 : checkHostOne 176 = true := checkHostOne_of_mask (m := 1900812) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_177 : checkHostOne 177 = true := checkHostOne_of_mask (m := 196748) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_178 : checkHostOne 178 = true := checkHostOne_of_mask (m := 1507468) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_179 : checkHostOne 179 = true := checkHostOne_of_mask (m := 426124) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_180 : checkHostOne 180 = true := checkHostOne_of_mask (m := 622732) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_181 : checkHostOne 181 = true := checkHostOne_of_mask (m := 360588) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_182 : checkHostOne 182 = true := checkHostOne_of_mask (m := 1409164) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_183 : checkHostOne 183 = true := checkHostOne_of_mask (m := 1933452) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_184 : checkHostOne 184 = true := checkHostOne_of_mask (m := 90188) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_185 : checkHostOne 185 = true := checkHostOne_of_mask (m := 1138764) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_186 : checkHostOne 186 = true := checkHostOne_of_mask (m := 378956) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_187 : checkHostOne 187 = true := checkHostOne_of_mask (m := 2) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_188 : checkHostOne 188 = true := checkHostOne_of_mask (m := 524290) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_189 : checkHostOne 189 = true := checkHostOne_of_mask (m := 65538) (by decide) (by decide +kernel) (by decide +kernel)

theorem shard05_ok : checkHostRange 152 38 = true := by
  apply checkHostRange_of_ones
  intro off
  fin_cases off
  · exact h_152
  · exact h_153
  · exact h_154
  · exact h_155
  · exact h_156
  · exact h_157
  · exact h_158
  · exact h_159
  · exact h_160
  · exact h_161
  · exact h_162
  · exact h_163
  · exact h_164
  · exact h_165
  · exact h_166
  · exact h_167
  · exact h_168
  · exact h_169
  · exact h_170
  · exact h_171
  · exact h_172
  · exact h_173
  · exact h_174
  · exact h_175
  · exact h_176
  · exact h_177
  · exact h_178
  · exact h_179
  · exact h_180
  · exact h_181
  · exact h_182
  · exact h_183
  · exact h_184
  · exact h_185
  · exact h_186
  · exact h_187
  · exact h_188
  · exact h_189

end Paley7T6Inducibility.FlagCert
