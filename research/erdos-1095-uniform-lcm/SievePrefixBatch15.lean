import FiniteSievePrefixProposal
import SieveWindows15

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch15_checked :
    checkSievePrefixBatch 3600500 3850500 (lastSievePrefix (sieveBatchRows 14))
      (primeWindowValues sieveWindows15) (sieveBatchRows 15) = true := by
  decide +kernel

end ErdosSelfridgeInterval
