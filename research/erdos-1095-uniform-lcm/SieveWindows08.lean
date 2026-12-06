import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows08 : List SievePrimeWindow :=
  readPrimeWindows 1850501 to 2100501 inPagesOf 8192

theorem sieveWindows08_checked :
    checkPrimeWindows 2100501 1850501 sieveWindows08 = true := by
  decide +kernel

end ErdosSelfridgeInterval
