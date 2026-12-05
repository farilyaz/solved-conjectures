import TailBaseList

set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private noncomputable def rows201To204 : List CheckedRow :=
  readTailRows "cert.txt" from 201 take 4

theorem rows201To204_check : checkRows tailBases 10824 10248 rows201To204 = true := by
  decide +kernel

private noncomputable def rows205To208 : List CheckedRow :=
  readTailRows "cert.txt" from 205 take 4

theorem rows205To208_check : checkRows tailBases 11421 10824 rows205To208 = true := by
  decide +kernel

private noncomputable def rows209To212 : List CheckedRow :=
  readTailRows "cert.txt" from 209 take 4

theorem rows209To212_check : checkRows tailBases 12040 11421 rows209To212 = true := by
  decide +kernel

private noncomputable def rows213To216 : List CheckedRow :=
  readTailRows "cert.txt" from 213 take 4

theorem rows213To216_check : checkRows tailBases 12680 12040 rows213To216 = true := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
