import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows425To428 : List CheckedRow :=
  readTailRows "cert.txt" from 425 take 4

theorem rows425To428_check : checkRows tailBases 88044 85693 rows425To428 = true := by
  decide +kernel

private noncomputable def rows429To432 : List CheckedRow :=
  readTailRows "cert.txt" from 429 take 4

theorem rows429To432_check : checkRows tailBases 90437 88044 rows429To432 = true := by
  decide +kernel

private noncomputable def rows433To436 : List CheckedRow :=
  readTailRows "cert.txt" from 433 take 4

theorem rows433To436_check : checkRows tailBases 92873 90437 rows433To436 = true := by
  decide +kernel

private noncomputable def rows437To440 : List CheckedRow :=
  readTailRows "cert.txt" from 437 take 4

theorem rows437To440_check : checkRows tailBases 95352 92873 rows437To440 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
