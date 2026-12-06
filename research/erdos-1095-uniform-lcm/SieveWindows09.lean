import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows09 : List SievePrimeWindow :=
  readPrimeWindows 2100501 to 2350501 inPagesOf 8192

theorem sieveWindows09_checked :
    checkPrimeWindows 2350501 2100501 sieveWindows09 = true := by
  decide +kernel

end ErdosSelfridgeInterval
