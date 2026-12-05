import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows249To252 : List CheckedRow :=
  readTailRows "cert.txt" from 249 take 4

theorem rows249To252_check : checkRows tailBases 19495 18640 rows249To252 = true := by
  decide +kernel

private noncomputable def rows253To256 : List CheckedRow :=
  readTailRows "cert.txt" from 253 take 4

theorem rows253To256_check : checkRows tailBases 20376 19495 rows253To256 = true := by
  decide +kernel

private noncomputable def rows257To260 : List CheckedRow :=
  readTailRows "cert.txt" from 257 take 4

theorem rows257To260_check : checkRows tailBases 21283 20376 rows257To260 = true := by
  decide +kernel

private noncomputable def rows261To264 : List CheckedRow :=
  readTailRows "cert.txt" from 261 take 4

theorem rows261To264_check : checkRows tailBases 22217 21283 rows261To264 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
