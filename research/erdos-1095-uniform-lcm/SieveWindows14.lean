import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows14 : List SievePrimeWindow :=
  readPrimeWindows 3350501 to 3600501 inPagesOf 8192

theorem sieveWindows14_checked :
    checkPrimeWindows 3600501 3350501 sieveWindows14 = true := by
  decide +kernel

end ErdosSelfridgeInterval
