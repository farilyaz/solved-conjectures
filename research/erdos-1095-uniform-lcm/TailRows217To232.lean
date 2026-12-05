import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows217To220 : List CheckedRow :=
  readTailRows "cert.txt" from 217 take 4

theorem rows217To220_check : checkRows tailBases 13343 12680 rows217To220 = true := by
  decide +kernel

private noncomputable def rows221To224 : List CheckedRow :=
  readTailRows "cert.txt" from 221 take 4

theorem rows221To224_check : checkRows tailBases 14029 13343 rows221To224 = true := by
  decide +kernel

private noncomputable def rows225To228 : List CheckedRow :=
  readTailRows "cert.txt" from 225 take 4

theorem rows225To228_check : checkRows tailBases 14737 14029 rows225To228 = true := by
  decide +kernel

private noncomputable def rows229To232 : List CheckedRow :=
  readTailRows "cert.txt" from 229 take 4

theorem rows229To232_check : checkRows tailBases 15469 14737 rows229To232 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
