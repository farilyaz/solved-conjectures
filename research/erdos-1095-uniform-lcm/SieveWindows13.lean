import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows13 : List SievePrimeWindow :=
  readPrimeWindows 3100501 to 3350501 inPagesOf 8192

theorem sieveWindows13_checked :
    checkPrimeWindows 3350501 3100501 sieveWindows13 = true := by
  decide +kernel

end ErdosSelfridgeInterval
