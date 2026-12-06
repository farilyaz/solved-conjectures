import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows11 : List SievePrimeWindow :=
  readPrimeWindows 2600501 to 2850501 inPagesOf 8192

theorem sieveWindows11_checked :
    checkPrimeWindows 2850501 2600501 sieveWindows11 = true := by
  decide +kernel

end ErdosSelfridgeInterval
