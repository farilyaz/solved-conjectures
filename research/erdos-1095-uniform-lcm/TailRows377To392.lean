import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows377To380 : List CheckedRow :=
  readTailRows "cert.txt" from 377 take 4

theorem rows377To380_check : checkRows tailBases 62542 60673 rows377To380 = true := by
  decide +kernel

private noncomputable def rows381To384 : List CheckedRow :=
  readTailRows "cert.txt" from 381 take 4

theorem rows381To384_check : checkRows tailBases 64449 62542 rows381To384 = true := by
  decide +kernel

private noncomputable def rows385To388 : List CheckedRow :=
  readTailRows "cert.txt" from 385 take 4

theorem rows385To388_check : checkRows tailBases 66395 64449 rows385To388 = true := by
  decide +kernel

private noncomputable def rows389To392 : List CheckedRow :=
  readTailRows "cert.txt" from 389 take 4

theorem rows389To392_check : checkRows tailBases 68379 66395 rows389To392 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
