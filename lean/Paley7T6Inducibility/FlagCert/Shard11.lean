import Paley7T6Inducibility.FlagCert.Params

namespace Paley7T6Inducibility.FlagCert

/-- Pure-kernel per-host verification of hosts `380..417` (38 hosts). -/
private lemma h_380 : checkHostOne 380 = true := checkHostOne_of_mask (m := 1190721) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_381 : checkHostOne 381 = true := checkHostOne_of_mask (m := 311489) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_382 : checkHostOne 382 = true := checkHostOne_of_mask (m := 1056961) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_383 : checkHostOne 383 = true := checkHostOne_of_mask (m := 41153) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_384 : checkHostOne 384 = true := checkHostOne_of_mask (m := 1089729) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_385 : checkHostOne 385 = true := checkHostOne_of_mask (m := 57537) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_386 : checkHostOne 386 = true := checkHostOne_of_mask (m := 4289) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_387 : checkHostOne 387 = true := checkHostOne_of_mask (m := 266433) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_388 : checkHostOne 388 = true := checkHostOne_of_mask (m := 1315009) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_389 : checkHostOne 389 = true := checkHostOne_of_mask (m := 397505) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_390 : checkHostOne 390 = true := checkHostOne_of_mask (m := 69825) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_391 : checkHostOne 391 = true := checkHostOne_of_mask (m := 1118401) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_392 : checkHostOne 392 = true := checkHostOne_of_mask (m := 594113) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_393 : checkHostOne 393 = true := checkHostOne_of_mask (m := 1380545) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_394 : checkHostOne 394 = true := checkHostOne_of_mask (m := 1511617) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_395 : checkHostOne 395 = true := checkHostOne_of_mask (m := 823489) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_396 : checkHostOne 396 = true := checkHostOne_of_mask (m := 1937601) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_397 : checkHostOne 397 = true := checkHostOne_of_mask (m := 86209) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_398 : checkHostOne 398 = true := checkHostOne_of_mask (m := 315585) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_399 : checkHostOne 399 = true := checkHostOne_of_mask (m := 667841) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_400 : checkHostOne 400 = true := checkHostOne_of_mask (m := 1126593) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_401 : checkHostOne 401 = true := checkHostOne_of_mask (m := 569537) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_402 : checkHostOne 402 = true := checkHostOne_of_mask (m := 307393) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_403 : checkHostOne 403 = true := checkHostOne_of_mask (m := 1355969) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_404 : checkHostOne 404 = true := checkHostOne_of_mask (m := 1880257) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_405 : checkHostOne 405 = true := checkHostOne_of_mask (m := 428225) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_406 : checkHostOne 406 = true := checkHostOne_of_mask (m := 100545) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_407 : checkHostOne 407 = true := checkHostOne_of_mask (m := 1149121) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_408 : checkHostOne 408 = true := checkHostOne_of_mask (m := 624833) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_409 : checkHostOne 409 = true := checkHostOne_of_mask (m := 755905) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_410 : checkHostOne 410 = true := checkHostOne_of_mask (m := 116929) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_411 : checkHostOne 411 = true := checkHostOne_of_mask (m := 1127617) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_412 : checkHostOne 412 = true := checkHostOne_of_mask (m := 308417) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_413 : checkHostOne 413 = true := checkHostOne_of_mask (m := 1106625) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_414 : checkHostOne 414 = true := checkHostOne_of_mask (m := 1135297) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_415 : checkHostOne 415 = true := checkHostOne_of_mask (m := 1192641) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_416 : checkHostOne 416 = true := checkHostOne_of_mask (m := 90561) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_417 : checkHostOne 417 = true := checkHostOne_of_mask (m := 1139137) (by decide) (by decide +kernel) (by decide +kernel)

theorem shard11_ok : checkHostRange 380 38 = true := by
  apply checkHostRange_of_ones
  intro off
  fin_cases off
  · exact h_380
  · exact h_381
  · exact h_382
  · exact h_383
  · exact h_384
  · exact h_385
  · exact h_386
  · exact h_387
  · exact h_388
  · exact h_389
  · exact h_390
  · exact h_391
  · exact h_392
  · exact h_393
  · exact h_394
  · exact h_395
  · exact h_396
  · exact h_397
  · exact h_398
  · exact h_399
  · exact h_400
  · exact h_401
  · exact h_402
  · exact h_403
  · exact h_404
  · exact h_405
  · exact h_406
  · exact h_407
  · exact h_408
  · exact h_409
  · exact h_410
  · exact h_411
  · exact h_412
  · exact h_413
  · exact h_414
  · exact h_415
  · exact h_416
  · exact h_417

end Paley7T6Inducibility.FlagCert
