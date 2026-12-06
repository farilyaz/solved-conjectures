import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072
set_option maxHeartbeats 0

noncomputable def sieveWindows16 : List SievePrimeWindow :=
  readPrimeWindows 3850501 to 4000001 inPagesOf 8192

theorem sieveWindows16_checked :
    checkPrimeWindows 4000001 3850501 sieveWindows16 = true := by
  decide +kernel

end ErdosSelfridgeInterval
