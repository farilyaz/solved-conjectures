import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows345To348 : List CheckedRow :=
  readTailRows "cert.txt" from 345 take 4

theorem rows345To348_check : checkRows tailBases 48622 47043 rows345To348 = true := by
  decide +kernel

private noncomputable def rows349To352 : List CheckedRow :=
  readTailRows "cert.txt" from 349 take 4

theorem rows349To352_check : checkRows tailBases 50236 48622 rows349To352 = true := by
  decide +kernel

private noncomputable def rows353To356 : List CheckedRow :=
  readTailRows "cert.txt" from 353 take 4

theorem rows353To356_check : checkRows tailBases 51885 50236 rows353To356 = true := by
  decide +kernel

private noncomputable def rows357To360 : List CheckedRow :=
  readTailRows "cert.txt" from 357 take 4

theorem rows357To360_check : checkRows tailBases 53570 51885 rows357To360 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
