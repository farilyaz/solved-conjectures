import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows07 : List SievePrimeWindow :=
  readPrimeWindows 1600501 to 1850501 inPagesOf 8192

theorem sieveWindows07_checked :
    checkPrimeWindows 1850501 1600501 sieveWindows07 = true := by
  decide +kernel

end ErdosSelfridgeInterval
