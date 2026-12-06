import FiniteSievePrefixProposal
import SieveWindows13

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch13_checked :
    checkSievePrefixBatch 3100500 3350500 (lastSievePrefix (sieveBatchRows 12))
      (primeWindowValues sieveWindows13) (sieveBatchRows 13) = true := by
  decide +kernel

end ErdosSelfridgeInterval
