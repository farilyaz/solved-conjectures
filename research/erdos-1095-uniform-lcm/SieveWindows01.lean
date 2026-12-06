import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows01 : List SievePrimeWindow :=
  readPrimeWindows 100501 to 350501 inPagesOf 8192

theorem sieveWindows01_checked :
    checkPrimeWindows 350501 100501 sieveWindows01 = true := by
  decide +kernel

end ErdosSelfridgeInterval
