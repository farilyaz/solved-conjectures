import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows297To300 : List CheckedRow :=
  readTailRows "cert.txt" from 297 take 4

theorem rows297To300_check : checkRows tailBases 31876 30687 rows297To300 = true := by
  decide +kernel

private noncomputable def rows301To304 : List CheckedRow :=
  readTailRows "cert.txt" from 301 take 4

theorem rows301To304_check : checkRows tailBases 33096 31876 rows301To304 = true := by
  decide +kernel

private noncomputable def rows305To308 : List CheckedRow :=
  readTailRows "cert.txt" from 305 take 4

theorem rows305To308_check : checkRows tailBases 34348 33096 rows305To308 = true := by
  decide +kernel

private noncomputable def rows309To312 : List CheckedRow :=
  readTailRows "cert.txt" from 309 take 4

theorem rows309To312_check : checkRows tailBases 35628 34348 rows309To312 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
