import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows329To332 : List CheckedRow :=
  readTailRows "cert.txt" from 329 take 4

theorem rows329To332_check : checkRows tailBases 42513 41069 rows329To332 = true := by
  decide +kernel

private noncomputable def rows333To336 : List CheckedRow :=
  readTailRows "cert.txt" from 333 take 4

theorem rows333To336_check : checkRows tailBases 43989 42513 rows333To336 = true := by
  decide +kernel

private noncomputable def rows337To340 : List CheckedRow :=
  readTailRows "cert.txt" from 337 take 4

theorem rows337To340_check : checkRows tailBases 45499 43989 rows337To340 = true := by
  decide +kernel

private noncomputable def rows341To344 : List CheckedRow :=
  readTailRows "cert.txt" from 341 take 4

theorem rows341To344_check : checkRows tailBases 47043 45499 rows341To344 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
