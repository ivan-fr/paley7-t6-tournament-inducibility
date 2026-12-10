import Paley7T6Inducibility.FlagCert.Params

namespace Paley7T6Inducibility.FlagCert

/-- Pure-kernel per-host verification of hosts `228..265` (38 hosts). -/
private lemma h_228 : checkHostOne 228 = true := checkHostOne_of_mask (m := 57474) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_229 : checkHostOne 229 = true := checkHostOne_of_mask (m := 86146) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_230 : checkHostOne 230 = true := checkHostOne_of_mask (m := 315522) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_231 : checkHostOne 231 = true := checkHostOne_of_mask (m := 143490) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_232 : checkHostOne 232 = true := checkHostOne_of_mask (m := 667778) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_233 : checkHostOne 233 = true := checkHostOne_of_mask (m := 1126530) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_234 : checkHostOne 234 = true := checkHostOne_of_mask (m := 569474) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_235 : checkHostOne 235 = true := checkHostOne_of_mask (m := 307330) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_236 : checkHostOne 236 = true := checkHostOne_of_mask (m := 1355906) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_237 : checkHostOne 237 = true := checkHostOne_of_mask (m := 1880194) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_238 : checkHostOne 238 = true := checkHostOne_of_mask (m := 116866) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_239 : checkHostOne 239 = true := checkHostOne_of_mask (m := 174210) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_240 : checkHostOne 240 = true := checkHostOne_of_mask (m := 1157250) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_241 : checkHostOne 241 = true := checkHostOne_of_mask (m := 202882) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_242 : checkHostOne 242 = true := checkHostOne_of_mask (m := 1513602) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_243 : checkHostOne 243 = true := checkHostOne_of_mask (m := 432258) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_244 : checkHostOne 244 = true := checkHostOne_of_mask (m := 628866) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_245 : checkHostOne 245 = true := checkHostOne_of_mask (m := 366722) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_246 : checkHostOne 246 = true := checkHostOne_of_mask (m := 1415298) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_247 : checkHostOne 247 = true := checkHostOne_of_mask (m := 1939586) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_248 : checkHostOne 248 = true := checkHostOne_of_mask (m := 553026) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_249 : checkHostOne 249 = true := checkHostOne_of_mask (m := 59458) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_250 : checkHostOne 250 = true := checkHostOne_of_mask (m := 88130) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_251 : checkHostOne 251 = true := checkHostOne_of_mask (m := 145474) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_252 : checkHostOne 252 = true := checkHostOne_of_mask (m := 669762) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_253 : checkHostOne 253 = true := checkHostOne_of_mask (m := 79938) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_254 : checkHostOne 254 = true := checkHostOne_of_mask (m := 1128514) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_255 : checkHostOne 255 = true := checkHostOne_of_mask (m := 1882178) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_256 : checkHostOne 256 = true := checkHostOne_of_mask (m := 528930) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_257 : checkHostOne 257 = true := checkHostOne_of_mask (m := 1315362) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_258 : checkHostOne 258 = true := checkHostOne_of_mask (m := 35362) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_259 : checkHostOne 259 = true := checkHostOne_of_mask (m := 1092130) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_260 : checkHostOne 260 = true := checkHostOne_of_mask (m := 1120802) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_261 : checkHostOne 261 = true := checkHostOne_of_mask (m := 264482) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_262 : checkHostOne 262 = true := checkHostOne_of_mask (m := 307362) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_263 : checkHostOne 263 = true := checkHostOne_of_mask (m := 366754) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_264 : checkHostOne 264 = true := checkHostOne_of_mask (m := 79970) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_265 : checkHostOne 265 = true := checkHostOne_of_mask (m := 1092626) (by decide) (by decide +kernel) (by decide +kernel)

theorem shard07_ok : checkHostRange 228 38 = true := by
  apply checkHostRange_of_ones
  intro off
  fin_cases off
  · exact h_228
  · exact h_229
  · exact h_230
  · exact h_231
  · exact h_232
  · exact h_233
  · exact h_234
  · exact h_235
  · exact h_236
  · exact h_237
  · exact h_238
  · exact h_239
  · exact h_240
  · exact h_241
  · exact h_242
  · exact h_243
  · exact h_244
  · exact h_245
  · exact h_246
  · exact h_247
  · exact h_248
  · exact h_249
  · exact h_250
  · exact h_251
  · exact h_252
  · exact h_253
  · exact h_254
  · exact h_255
  · exact h_256
  · exact h_257
  · exact h_258
  · exact h_259
  · exact h_260
  · exact h_261
  · exact h_262
  · exact h_263
  · exact h_264
  · exact h_265

end Paley7T6Inducibility.FlagCert
