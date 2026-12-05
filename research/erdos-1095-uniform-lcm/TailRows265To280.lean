import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows265To268 : List CheckedRow :=
  readTailRows "cert.txt" from 265 take 4

theorem rows265To268_check : checkRows tailBases 23178 22217 rows265To268 = true := by
  decide +kernel

private noncomputable def rows269To272 : List CheckedRow :=
  readTailRows "cert.txt" from 269 take 4

theorem rows269To272_check : checkRows tailBases 24166 23178 rows269To272 = true := by
  decide +kernel

private noncomputable def rows273To276 : List CheckedRow :=
  readTailRows "cert.txt" from 273 take 4

theorem rows273To276_check : checkRows tailBases 25181 24166 rows273To276 = true := by
  decide +kernel

private noncomputable def rows277To280 : List CheckedRow :=
  readTailRows "cert.txt" from 277 take 4

theorem rows277To280_check : checkRows tailBases 26225 25181 rows277To280 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
