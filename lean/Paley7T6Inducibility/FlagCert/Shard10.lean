import Paley7T6Inducibility.FlagCert.Params

namespace Paley7T6Inducibility.FlagCert

/-- Pure-kernel per-host verification of hosts `342..379` (38 hosts). -/
private lemma h_342 : checkHostOne 342 = true := checkHostOne_of_mask (m := 1376641) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_343 : checkHostOne 343 = true := checkHostOne_of_mask (m := 1507713) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_344 : checkHostOne 344 = true := checkHostOne_of_mask (m := 819585) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_345 : checkHostOne 345 = true := checkHostOne_of_mask (m := 82817) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_346 : checkHostOne 346 = true := checkHostOne_of_mask (m := 267329) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_347 : checkHostOne 347 = true := checkHostOne_of_mask (m := 298049) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_348 : checkHostOne 348 = true := checkHostOne_of_mask (m := 44097) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_349 : checkHostOne 349 = true := checkHostOne_of_mask (m := 72769) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_350 : checkHostOne 350 = true := checkHostOne_of_mask (m := 528961) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_351 : checkHostOne 351 = true := checkHostOne_of_mask (m := 1051201) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_352 : checkHostOne 352 = true := checkHostOne_of_mask (m := 35393) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_353 : checkHostOne 353 = true := checkHostOne_of_mask (m := 1083969) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_354 : checkHostOne 354 = true := checkHostOne_of_mask (m := 51777) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_355 : checkHostOne 355 = true := checkHostOne_of_mask (m := 1092161) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_356 : checkHostOne 356 = true := checkHostOne_of_mask (m := 137793) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_357 : checkHostOne 357 = true := checkHostOne_of_mask (m := 1120833) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_358 : checkHostOne 358 = true := checkHostOne_of_mask (m := 1093185) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_359 : checkHostOne 359 = true := checkHostOne_of_mask (m := 278849) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_360 : checkHostOne 360 = true := checkHostOne_of_mask (m := 532801) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_361 : checkHostOne 361 = true := checkHostOne_of_mask (m := 1335617) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_362 : checkHostOne 362 = true := checkHostOne_of_mask (m := 790849) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_363 : checkHostOne 363 = true := checkHostOne_of_mask (m := 1847617) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_364 : checkHostOne 364 = true := checkHostOne_of_mask (m := 2369) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_365 : checkHostOne 365 = true := checkHostOne_of_mask (m := 264513) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_366 : checkHostOne 366 = true := checkHostOne_of_mask (m := 1313089) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_367 : checkHostOne 367 = true := checkHostOne_of_mask (m := 395585) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_368 : checkHostOne 368 = true := checkHostOne_of_mask (m := 67905) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_369 : checkHostOne 369 = true := checkHostOne_of_mask (m := 1116481) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_370 : checkHostOne 370 = true := checkHostOne_of_mask (m := 592193) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_371 : checkHostOne 371 = true := checkHostOne_of_mask (m := 1378625) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_372 : checkHostOne 372 = true := checkHostOne_of_mask (m := 821569) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_373 : checkHostOne 373 = true := checkHostOne_of_mask (m := 665921) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_374 : checkHostOne 374 = true := checkHostOne_of_mask (m := 1452353) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_375 : checkHostOne 375 = true := checkHostOne_of_mask (m := 1648961) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_376 : checkHostOne 376 = true := checkHostOne_of_mask (m := 1878337) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_377 : checkHostOne 377 = true := checkHostOne_of_mask (m := 1907009) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_378 : checkHostOne 378 = true := checkHostOne_of_mask (m := 1125697) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_379 : checkHostOne 379 = true := checkHostOne_of_mask (m := 1133377) (by decide) (by decide +kernel) (by decide +kernel)

theorem shard10_ok : checkHostRange 342 38 = true := by
  apply checkHostRange_of_ones
  intro off
  fin_cases off
  · exact h_342
  · exact h_343
  · exact h_344
  · exact h_345
  · exact h_346
  · exact h_347
  · exact h_348
  · exact h_349
  · exact h_350
  · exact h_351
  · exact h_352
  · exact h_353
  · exact h_354
  · exact h_355
  · exact h_356
  · exact h_357
  · exact h_358
  · exact h_359
  · exact h_360
  · exact h_361
  · exact h_362
  · exact h_363
  · exact h_364
  · exact h_365
  · exact h_366
  · exact h_367
  · exact h_368
  · exact h_369
  · exact h_370
  · exact h_371
  · exact h_372
  · exact h_373
  · exact h_374
  · exact h_375
  · exact h_376
  · exact h_377
  · exact h_378
  · exact h_379

end Paley7T6Inducibility.FlagCert
