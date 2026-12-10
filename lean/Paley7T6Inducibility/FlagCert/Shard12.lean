import Paley7T6Inducibility.FlagCert.Params

namespace Paley7T6Inducibility.FlagCert

/-- Pure-kernel per-host verification of hosts `418..455` (38 hosts). -/
private lemma h_418 : checkHostOne 418 = true := checkHostOne_of_mask (m := 379329) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_419 : checkHostOne 419 = true := checkHostOne_of_mask (m := 1427905) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_420 : checkHostOne 420 = true := checkHostOne_of_mask (m := 82849) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_421 : checkHostOne 421 = true := checkHostOne_of_mask (m := 35425) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_422 : checkHostOne 422 = true := checkHostOne_of_mask (m := 264545) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_423 : checkHostOne 423 = true := checkHostOne_of_mask (m := 67937) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_424 : checkHostOne 424 = true := checkHostOne_of_mask (m := 69857) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_425 : checkHostOne 425 = true := checkHostOne_of_mask (m := 100577) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_426 : checkHostOne 426 = true := checkHostOne_of_mask (m := 308449) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_427 : checkHostOne 427 = true := checkHostOne_of_mask (m := 90593) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_428 : checkHostOne 428 = true := checkHostOne_of_mask (m := 379361) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_429 : checkHostOne 429 = true := checkHostOne_of_mask (m := 1839441) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_430 : checkHostOne 430 = true := checkHostOne_of_mask (m := 2385) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_431 : checkHostOne 431 = true := checkHostOne_of_mask (m := 1050961) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_432 : checkHostOne 432 = true := checkHostOne_of_mask (m := 133457) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_433 : checkHostOne 433 = true := checkHostOne_of_mask (m := 1116497) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_434 : checkHostOne 434 = true := checkHostOne_of_mask (m := 135377) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_435 : checkHostOne 435 = true := checkHostOne_of_mask (m := 1118417) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_436 : checkHostOne 436 = true := checkHostOne_of_mask (m := 166097) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_437 : checkHostOne 437 = true := checkHostOne_of_mask (m := 1149137) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_438 : checkHostOne 438 = true := checkHostOne_of_mask (m := 198857) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_439 : checkHostOne 439 = true := checkHostOne_of_mask (m := 1509577) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_440 : checkHostOne 440 = true := checkHostOne_of_mask (m := 428233) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_441 : checkHostOne 441 = true := checkHostOne_of_mask (m := 624841) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_442 : checkHostOne 442 = true := checkHostOne_of_mask (m := 362697) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_443 : checkHostOne 443 = true := checkHostOne_of_mask (m := 1411273) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_444 : checkHostOne 444 = true := checkHostOne_of_mask (m := 1935561) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_445 : checkHostOne 445 = true := checkHostOne_of_mask (m := 401155) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_446 : checkHostOne 446 = true := checkHostOne_of_mask (m := 91523) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_447 : checkHostOne 447 = true := checkHostOne_of_mask (m := 406915) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_448 : checkHostOne 448 = true := checkHostOne_of_mask (m := 380291) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_449 : checkHostOne 449 = true := checkHostOne_of_mask (m := 208259) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_450 : checkHostOne 450 = true := checkHostOne_of_mask (m := 437635) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_451 : checkHostOne 451 = true := checkHostOne_of_mask (m := 466307) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_452 : checkHostOne 452 = true := checkHostOne_of_mask (m := 699267) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_453 : checkHostOne 453 = true := checkHostOne_of_mask (m := 727939) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_454 : checkHostOne 454 = true := checkHostOne_of_mask (m := 408899) (by decide) (by decide +kernel) (by decide +kernel)
private lemma h_455 : checkHostOne 455 = true := checkHostOne_of_mask (m := 441539) (by decide) (by decide +kernel) (by decide +kernel)

theorem shard12_ok : checkHostRange 418 38 = true := by
  apply checkHostRange_of_ones
  intro off
  fin_cases off
  · exact h_418
  · exact h_419
  · exact h_420
  · exact h_421
  · exact h_422
  · exact h_423
  · exact h_424
  · exact h_425
  · exact h_426
  · exact h_427
  · exact h_428
  · exact h_429
  · exact h_430
  · exact h_431
  · exact h_432
  · exact h_433
  · exact h_434
  · exact h_435
  · exact h_436
  · exact h_437
  · exact h_438
  · exact h_439
  · exact h_440
  · exact h_441
  · exact h_442
  · exact h_443
  · exact h_444
  · exact h_445
  · exact h_446
  · exact h_447
  · exact h_448
  · exact h_449
  · exact h_450
  · exact h_451
  · exact h_452
  · exact h_453
  · exact h_454
  · exact h_455

end Paley7T6Inducibility.FlagCert
