import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows313To316 : List CheckedRow :=
  readTailRows "cert.txt" from 313 take 4

theorem rows313To316_check : checkRows tailBases 36940 35628 rows313To316 = true := by
  decide +kernel

private noncomputable def rows317To320 : List CheckedRow :=
  readTailRows "cert.txt" from 317 take 4

theorem rows317To320_check : checkRows tailBases 38284 36940 rows317To320 = true := by
  decide +kernel

private noncomputable def rows321To324 : List CheckedRow :=
  readTailRows "cert.txt" from 321 take 4

theorem rows321To324_check : checkRows tailBases 39660 38284 rows321To324 = true := by
  decide +kernel

private noncomputable def rows325To328 : List CheckedRow :=
  readTailRows "cert.txt" from 325 take 4

theorem rows325To328_check : checkRows tailBases 41069 39660 rows325To328 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
