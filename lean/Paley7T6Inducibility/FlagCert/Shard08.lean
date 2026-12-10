import Paley7T6Inducibility.FlagCert.Params

namespace Paley7T6Inducibility.FlagCert

/-- Pure-kernel per-host verification of hosts `266..303` (38 hosts). -/
private lemma h_266 : checkHostOne 266 = true := checkHostOne_of_mask (m := 1121298) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_267 : checkHostOne 267 = true := checkHostOne_of_mask (m := 1083922) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_268 : checkHostOne 268 = true := checkHostOne_of_mask (m := 1100306) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_269 : checkHostOne 269 = true := checkHostOne_of_mask (m := 1186322) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_270 : checkHostOne 270 = true := checkHostOne_of_mask (m := 2322) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_271 : checkHostOne 271 = true := checkHostOne_of_mask (m := 1050898) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_272 : checkHostOne 272 = true := checkHostOne_of_mask (m := 526610) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_273 : checkHostOne 273 = true := checkHostOne_of_mask (m := 657682) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_274 : checkHostOne 274 = true := checkHostOne_of_mask (m := 67858) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_275 : checkHostOne 275 = true := checkHostOne_of_mask (m := 297234) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_276 : checkHostOne 276 = true := checkHostOne_of_mask (m := 1870098) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_277 : checkHostOne 277 = true := checkHostOne_of_mask (m := 1106066) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_278 : checkHostOne 278 = true := checkHostOne_of_mask (m := 151698) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_279 : checkHostOne 279 = true := checkHostOne_of_mask (m := 1134738) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_280 : checkHostOne 280 = true := checkHostOne_of_mask (m := 577682) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_281 : checkHostOne 281 = true := checkHostOne_of_mask (m := 1364114) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_282 : checkHostOne 282 = true := checkHostOne_of_mask (m := 1192082) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_283 : checkHostOne 283 = true := checkHostOne_of_mask (m := 1618066) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_284 : checkHostOne 284 = true := checkHostOne_of_mask (m := 182418) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_285 : checkHostOne 285 = true := checkHostOne_of_mask (m := 1165458) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_286 : checkHostOne 286 = true := checkHostOne_of_mask (m := 1222802) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_287 : checkHostOne 287 = true := checkHostOne_of_mask (m := 1108050) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_288 : checkHostOne 288 = true := checkHostOne_of_mask (m := 153682) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_289 : checkHostOne 289 = true := checkHostOne_of_mask (m := 1136722) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_290 : checkHostOne 290 = true := checkHostOne_of_mask (m := 1194066) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_291 : checkHostOne 291 = true := checkHostOne_of_mask (m := 526858) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_292 : checkHostOne 292 = true := checkHostOne_of_mask (m := 657930) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_293 : checkHostOne 293 = true := checkHostOne_of_mask (m := 1870346) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_294 : checkHostOne 294 = true := checkHostOne_of_mask (m := 264458) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_295 : checkHostOne 295 = true := checkHostOne_of_mask (m := 1313034) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_296 : checkHostOne 296 = true := checkHostOne_of_mask (m := 788746) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_297 : checkHostOne 297 = true := checkHostOne_of_mask (m := 1902858) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_298 : checkHostOne 298 = true := checkHostOne_of_mask (m := 1138826) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_299 : checkHostOne 299 = true := checkHostOne_of_mask (m := 308230) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_300 : checkHostOne 300 = true := checkHostOne_of_mask (m := 1106438) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_301 : checkHostOne 301 = true := checkHostOne_of_mask (m := 152070) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_302 : checkHostOne 302 = true := checkHostOne_of_mask (m := 1135110) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_303 : checkHostOne 303 = true := checkHostOne_of_mask (m := 578054) (by decide) (by decide +kernel) (by decide +kernel)

theorem shard08_ok : checkHostRange 266 38 = true := by
  apply checkHostRange_of_ones
  intro off
  fin_cases off
  · exact h_266
  · exact h_267
  · exact h_268
  · exact h_269
  · exact h_270
  · exact h_271
  · exact h_272
  · exact h_273
  · exact h_274
  · exact h_275
  · exact h_276
  · exact h_277
  · exact h_278
  · exact h_279
  · exact h_280
  · exact h_281
  · exact h_282
  · exact h_283
  · exact h_284
  · exact h_285
  · exact h_286
  · exact h_287
  · exact h_288
  · exact h_289
  · exact h_290
  · exact h_291
  · exact h_292
  · exact h_293
  · exact h_294
  · exact h_295
  · exact h_296
  · exact h_297
  · exact h_298
  · exact h_299
  · exact h_300
  · exact h_301
  · exact h_302
  · exact h_303

end Paley7T6Inducibility.FlagCert
