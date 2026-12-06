import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows15 : List SievePrimeWindow :=
  readPrimeWindows 3600501 to 3850501 inPagesOf 8192

theorem sieveWindows15_checked :
    checkPrimeWindows 3850501 3600501 sieveWindows15 = true := by
  decide +kernel

end ErdosSelfridgeInterval
