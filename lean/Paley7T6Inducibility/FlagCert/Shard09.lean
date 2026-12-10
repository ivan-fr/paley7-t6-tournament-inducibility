import Paley7T6Inducibility.FlagCert.Params

namespace Paley7T6Inducibility.FlagCert

/-- Pure-kernel per-host verification of hosts `304..341` (38 hosts). -/
private lemma h_304 : checkHostOne 304 = true := checkHostOne_of_mask (m := 1364486) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_305 : checkHostOne 305 = true := checkHostOne_of_mask (m := 1192454) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_306 : checkHostOne 306 = true := checkHostOne_of_mask (m := 1618438) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_307 : checkHostOne 307 = true := checkHostOne_of_mask (m := 90374) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_308 : checkHostOne 308 = true := checkHostOne_of_mask (m := 1138950) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_309 : checkHostOne 309 = true := checkHostOne_of_mask (m := 319750) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_310 : checkHostOne 310 = true := checkHostOne_of_mask (m := 348422) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_311 : checkHostOne 311 = true := checkHostOne_of_mask (m := 1396998) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_312 : checkHostOne 312 = true := checkHostOne_of_mask (m := 1650950) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_313 : checkHostOne 313 = true := checkHostOne_of_mask (m := 1388806) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_314 : checkHostOne 314 = true := checkHostOne_of_mask (m := 379142) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_315 : checkHostOne 315 = true := checkHostOne_of_mask (m := 1427718) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_316 : checkHostOne 316 = true := checkHostOne_of_mask (m := 231558) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_317 : checkHostOne 317 = true := checkHostOne_of_mask (m := 755846) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_318 : checkHostOne 318 = true := checkHostOne_of_mask (m := 1142854) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_319 : checkHostOne 319 = true := checkHostOne_of_mask (m := 323654) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_320 : checkHostOne 320 = true := checkHostOne_of_mask (m := 1372230) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_321 : checkHostOne 321 = true := checkHostOne_of_mask (m := 1173574) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_322 : checkHostOne 322 = true := checkHostOne_of_mask (m := 383046) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_323 : checkHostOne 323 = true := checkHostOne_of_mask (m := 1431622) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_324 : checkHostOne 324 = true := checkHostOne_of_mask (m := 1259590) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_325 : checkHostOne 325 = true := checkHostOne_of_mask (m := 440390) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_326 : checkHostOne 326 = true := checkHostOne_of_mask (m := 1488966) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_327 : checkHostOne 327 = true := checkHostOne_of_mask (m := 636998) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_328 : checkHostOne 328 = true := checkHostOne_of_mask (m := 1685574) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_329 : checkHostOne 329 = true := checkHostOne_of_mask (m := 5633) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_330 : checkHostOne 330 = true := checkHostOne_of_mask (m := 263425) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_331 : checkHostOne 331 = true := checkHostOne_of_mask (m := 525057) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_332 : checkHostOne 332 = true := checkHostOne_of_mask (m := 541441) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_333 : checkHostOne 333 = true := checkHostOne_of_mask (m := 1839873) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_334 : checkHostOne 334 = true := checkHostOne_of_mask (m := 296065) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_335 : checkHostOne 335 = true := checkHostOne_of_mask (m := 33409) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_336 : checkHostOne 336 = true := checkHostOne_of_mask (m := 1081985) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_337 : checkHostOne 337 = true := checkHostOne_of_mask (m := 1091201) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_338 : checkHostOne 338 = true := checkHostOne_of_mask (m := 393601) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_339 : checkHostOne 339 = true := checkHostOne_of_mask (m := 65921) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_340 : checkHostOne 340 = true := checkHostOne_of_mask (m := 1114497) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_341 : checkHostOne 341 = true := checkHostOne_of_mask (m := 590209) (by decide) (by decide +kernel) (by decide +kernel)

theorem shard09_ok : checkHostRange 304 38 = true := by
  apply checkHostRange_of_ones
  intro off
  fin_cases off
  · exact h_304
  · exact h_305
  · exact h_306
  · exact h_307
  · exact h_308
  · exact h_309
  · exact h_310
  · exact h_311
  · exact h_312
  · exact h_313
  · exact h_314
  · exact h_315
  · exact h_316
  · exact h_317
  · exact h_318
  · exact h_319
  · exact h_320
  · exact h_321
  · exact h_322
  · exact h_323
  · exact h_324
  · exact h_325
  · exact h_326
  · exact h_327
  · exact h_328
  · exact h_329
  · exact h_330
  · exact h_331
  · exact h_332
  · exact h_333
  · exact h_334
  · exact h_335
  · exact h_336
  · exact h_337
  · exact h_338
  · exact h_339
  · exact h_340
  · exact h_341

end Paley7T6Inducibility.FlagCert
