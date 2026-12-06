import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows12 : List SievePrimeWindow :=
  readPrimeWindows 2850501 to 3100501 inPagesOf 8192

theorem sieveWindows12_checked :
    checkPrimeWindows 3100501 2850501 sieveWindows12 = true := by
  decide +kernel

end ErdosSelfridgeInterval
