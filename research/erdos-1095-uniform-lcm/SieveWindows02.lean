import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows02 : List SievePrimeWindow :=
  readPrimeWindows 350501 to 600501 inPagesOf 8192

theorem sieveWindows02_checked :
    checkPrimeWindows 600501 350501 sieveWindows02 = true := by
  decide +kernel

end ErdosSelfridgeInterval
