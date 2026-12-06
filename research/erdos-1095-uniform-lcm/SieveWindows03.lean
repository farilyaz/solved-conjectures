import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows03 : List SievePrimeWindow :=
  readPrimeWindows 600501 to 850501 inPagesOf 8192

theorem sieveWindows03_checked :
    checkPrimeWindows 850501 600501 sieveWindows03 = true := by
  decide +kernel

end ErdosSelfridgeInterval
