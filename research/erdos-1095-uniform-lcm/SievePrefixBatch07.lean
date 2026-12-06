import FiniteSievePrefixProposal
import SieveWindows07

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch07_checked :
    checkSievePrefixBatch 1600500 1850500 (lastSievePrefix (sieveBatchRows 6))
      (primeWindowValues sieveWindows07) (sieveBatchRows 7) = true := by
  decide +kernel

end ErdosSelfridgeInterval
