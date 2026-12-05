import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows441To444 : List CheckedRow :=
  readTailRows "cert.txt" from 441 take 4

theorem rows441To444_check : checkRows tailBases 97875 95352 rows441To444 = true := by
  decide +kernel

private noncomputable def rows445To448 : List CheckedRow :=
  readTailRows "cert.txt" from 445 take 4

theorem rows445To448_check : checkRows tailBases 100001 97875 rows445To448 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
