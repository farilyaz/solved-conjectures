import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows10 : List SievePrimeWindow :=
  readPrimeWindows 2350501 to 2600501 inPagesOf 8192

theorem sieveWindows10_checked :
    checkPrimeWindows 2600501 2350501 sieveWindows10 = true := by
  decide +kernel

end ErdosSelfridgeInterval
