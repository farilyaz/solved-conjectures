import FiniteSievePrefixProposal
import SieveWindows06

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch06_checked :
    checkSievePrefixBatch 1350500 1600500 (lastSievePrefix (sieveBatchRows 5))
      (primeWindowValues sieveWindows06) (sieveBatchRows 6) = true := by
  decide +kernel

end ErdosSelfridgeInterval
