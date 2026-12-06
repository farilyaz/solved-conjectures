import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows05 : List SievePrimeWindow :=
  readPrimeWindows 1100501 to 1350501 inPagesOf 8192

theorem sieveWindows05_checked :
    checkPrimeWindows 1350501 1100501 sieveWindows05 = true := by
  decide +kernel

end ErdosSelfridgeInterval
