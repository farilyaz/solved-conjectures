import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows04 : List SievePrimeWindow :=
  readPrimeWindows 850501 to 1100501 inPagesOf 8192

theorem sieveWindows04_checked :
    checkPrimeWindows 1100501 850501 sieveWindows04 = true := by
  decide +kernel

end ErdosSelfridgeInterval
