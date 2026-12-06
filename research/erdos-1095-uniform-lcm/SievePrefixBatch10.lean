import FiniteSievePrefixProposal
import SieveWindows10

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch10_checked :
    checkSievePrefixBatch 2350500 2600500 (lastSievePrefix (sieveBatchRows 9))
      (primeWindowValues sieveWindows10) (sieveBatchRows 10) = true := by
  decide +kernel

end ErdosSelfridgeInterval
