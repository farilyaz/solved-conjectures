import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows409To412 : List CheckedRow :=
  readTailRows "cert.txt" from 409 take 4

theorem rows409To412_check : checkRows tailBases 78895 76711 rows409To412 = true := by
  decide +kernel

private noncomputable def rows413To416 : List CheckedRow :=
  readTailRows "cert.txt" from 413 take 4

theorem rows413To416_check : checkRows tailBases 81119 78895 rows413To416 = true := by
  decide +kernel

private noncomputable def rows417To420 : List CheckedRow :=
  readTailRows "cert.txt" from 417 take 4

theorem rows417To420_check : checkRows tailBases 83385 81119 rows417To420 = true := by
  decide +kernel

private noncomputable def rows421To424 : List CheckedRow :=
  readTailRows "cert.txt" from 421 take 4

theorem rows421To424_check : checkRows tailBases 85693 83385 rows421To424 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
