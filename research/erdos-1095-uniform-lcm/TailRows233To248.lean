import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows233To236 : List CheckedRow :=
  readTailRows "cert.txt" from 233 take 4

theorem rows233To236_check : checkRows tailBases 16225 15469 rows233To236 = true := by
  decide +kernel

private noncomputable def rows237To240 : List CheckedRow :=
  readTailRows "cert.txt" from 237 take 4

theorem rows237To240_check : checkRows tailBases 17005 16225 rows237To240 = true := by
  decide +kernel

private noncomputable def rows241To244 : List CheckedRow :=
  readTailRows "cert.txt" from 241 take 4

theorem rows241To244_check : checkRows tailBases 17810 17005 rows241To244 = true := by
  decide +kernel

private noncomputable def rows245To248 : List CheckedRow :=
  readTailRows "cert.txt" from 245 take 4

theorem rows245To248_check : checkRows tailBases 18640 17810 rows245To248 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
