import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows393To396 : List CheckedRow :=
  readTailRows "cert.txt" from 393 take 4

theorem rows393To396_check : checkRows tailBases 70403 68379 rows393To396 = true := by
  decide +kernel

private noncomputable def rows397To400 : List CheckedRow :=
  readTailRows "cert.txt" from 397 take 4

theorem rows397To400_check : checkRows tailBases 72465 70403 rows397To400 = true := by
  decide +kernel

private noncomputable def rows401To404 : List CheckedRow :=
  readTailRows "cert.txt" from 401 take 4

theorem rows401To404_check : checkRows tailBases 74567 72465 rows401To404 = true := by
  decide +kernel

private noncomputable def rows405To408 : List CheckedRow :=
  readTailRows "cert.txt" from 405 take 4

theorem rows405To408_check : checkRows tailBases 76711 74567 rows405To408 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
