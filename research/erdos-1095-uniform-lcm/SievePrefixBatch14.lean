import FiniteSievePrefixProposal
import SieveWindows14

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch14_checked :
    checkSievePrefixBatch 3350500 3600500 (lastSievePrefix (sieveBatchRows 13))
      (primeWindowValues sieveWindows14) (sieveBatchRows 14) = true := by
  decide +kernel

end ErdosSelfridgeInterval
