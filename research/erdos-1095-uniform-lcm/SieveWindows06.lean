import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows06 : List SievePrimeWindow :=
  readPrimeWindows 1350501 to 1600501 inPagesOf 8192

theorem sieveWindows06_checked :
    checkPrimeWindows 1600501 1350501 sieveWindows06 = true := by
  decide +kernel

end ErdosSelfridgeInterval
