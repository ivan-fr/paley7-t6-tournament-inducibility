import Paley7T6Inducibility.FlagCert.Params

namespace Paley7T6Inducibility.FlagCert

/-- Pure-kernel per-host verification of hosts `190..227` (38 hosts). -/
private lemma h_190 : checkHostOne 190 = true := checkHostOne_of_mask (m := 1114114) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_191 : checkHostOne 191 = true := checkHostOne_of_mask (m := 81922) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_192 : checkHostOne 192 = true := checkHostOne_of_mask (m := 1056770) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_193 : checkHostOne 193 = true := checkHostOne_of_mask (m := 266242) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_194 : checkHostOne 194 = true := checkHostOne_of_mask (m := 1314818) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_195 : checkHostOne 195 = true := checkHostOne_of_mask (m := 282626) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_196 : checkHostOne 196 = true := checkHostOne_of_mask (m := 536578) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_197 : checkHostOne 197 = true := checkHostOne_of_mask (m := 2050) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_198 : checkHostOne 198 = true := checkHostOne_of_mask (m := 526338) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_199 : checkHostOne 199 = true := checkHostOne_of_mask (m := 1116162) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_200 : checkHostOne 200 = true := checkHostOne_of_mask (m := 34818) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_201 : checkHostOne 201 = true := checkHostOne_of_mask (m := 296962) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_202 : checkHostOne 202 = true := checkHostOne_of_mask (m := 1345538) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_203 : checkHostOne 203 = true := checkHostOne_of_mask (m := 428034) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_204 : checkHostOne 204 = true := checkHostOne_of_mask (m := 624642) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_205 : checkHostOne 205 = true := checkHostOne_of_mask (m := 313346) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_206 : checkHostOne 206 = true := checkHostOne_of_mask (m := 43010) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_207 : checkHostOne 207 = true := checkHostOne_of_mask (m := 1091586) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_208 : checkHostOne 208 = true := checkHostOne_of_mask (m := 567298) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_209 : checkHostOne 209 = true := checkHostOne_of_mask (m := 399362) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_210 : checkHostOne 210 = true := checkHostOne_of_mask (m := 71682) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_211 : checkHostOne 211 = true := checkHostOne_of_mask (m := 1120258) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_212 : checkHostOne 212 = true := checkHostOne_of_mask (m := 595970) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_213 : checkHostOne 213 = true := checkHostOne_of_mask (m := 1513474) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_214 : checkHostOne 214 = true := checkHostOne_of_mask (m := 825346) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_215 : checkHostOne 215 = true := checkHostOne_of_mask (m := 44034) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_216 : checkHostOne 216 = true := checkHostOne_of_mask (m := 72706) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_217 : checkHostOne 217 = true := checkHostOne_of_mask (m := 51714) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_218 : checkHostOne 218 = true := checkHostOne_of_mask (m := 1092098) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_219 : checkHostOne 219 = true := checkHostOne_of_mask (m := 137730) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_220 : checkHostOne 220 = true := checkHostOne_of_mask (m := 1120770) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_221 : checkHostOne 221 = true := checkHostOne_of_mask (m := 1335554) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_222 : checkHostOne 222 = true := checkHostOne_of_mask (m := 1847554) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_223 : checkHostOne 223 = true := checkHostOne_of_mask (m := 665858) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_224 : checkHostOne 224 = true := checkHostOne_of_mask (m := 1452290) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_225 : checkHostOne 225 = true := checkHostOne_of_mask (m := 1648898) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_226 : checkHostOne 226 = true := checkHostOne_of_mask (m := 1878274) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_227 : checkHostOne 227 = true := checkHostOne_of_mask (m := 1906946) (by decide) (by decide +kernel) (by decide +kernel)

theorem shard06_ok : checkHostRange 190 38 = true := by
  apply checkHostRange_of_ones
  intro off
  fin_cases off
  · exact h_190
  · exact h_191
  · exact h_192
  · exact h_193
  · exact h_194
  · exact h_195
  · exact h_196
  · exact h_197
  · exact h_198
  · exact h_199
  · exact h_200
  · exact h_201
  · exact h_202
  · exact h_203
  · exact h_204
  · exact h_205
  · exact h_206
  · exact h_207
  · exact h_208
  · exact h_209
  · exact h_210
  · exact h_211
  · exact h_212
  · exact h_213
  · exact h_214
  · exact h_215
  · exact h_216
  · exact h_217
  · exact h_218
  · exact h_219
  · exact h_220
  · exact h_221
  · exact h_222
  · exact h_223
  · exact h_224
  · exact h_225
  · exact h_226
  · exact h_227

end Paley7T6Inducibility.FlagCert
