import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows361To364 : List CheckedRow :=
  readTailRows "cert.txt" from 361 take 4

theorem rows361To364_check : checkRows tailBases 55291 53570 rows361To364 = true := by
  decide +kernel

private noncomputable def rows365To368 : List CheckedRow :=
  readTailRows "cert.txt" from 365 take 4

theorem rows365To368_check : checkRows tailBases 57048 55291 rows365To368 = true := by
  decide +kernel

private noncomputable def rows369To372 : List CheckedRow :=
  readTailRows "cert.txt" from 369 take 4

theorem rows369To372_check : checkRows tailBases 58842 57048 rows369To372 = true := by
  decide +kernel

private noncomputable def rows373To376 : List CheckedRow :=
  readTailRows "cert.txt" from 373 take 4

theorem rows373To376_check : checkRows tailBases 60673 58842 rows373To376 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
