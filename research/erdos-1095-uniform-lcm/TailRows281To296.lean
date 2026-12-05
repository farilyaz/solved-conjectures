import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows281To284 : List CheckedRow :=
  readTailRows "cert.txt" from 281 take 4

theorem rows281To284_check : checkRows tailBases 27297 26225 rows281To284 = true := by
  decide +kernel

private noncomputable def rows285To288 : List CheckedRow :=
  readTailRows "cert.txt" from 285 take 4

theorem rows285To288_check : checkRows tailBases 28397 27297 rows285To288 = true := by
  decide +kernel

private noncomputable def rows289To292 : List CheckedRow :=
  readTailRows "cert.txt" from 289 take 4

theorem rows289To292_check : checkRows tailBases 29527 28397 rows289To292 = true := by
  decide +kernel

private noncomputable def rows293To296 : List CheckedRow :=
  readTailRows "cert.txt" from 293 take 4

theorem rows293To296_check : checkRows tailBases 30687 29527 rows293To296 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
