import FiniteSievePrefixProposal
import SieveWindows09

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch09_checked :
    checkSievePrefixBatch 2100500 2350500 (lastSievePrefix (sieveBatchRows 8))
      (primeWindowValues sieveWindows09) (sieveBatchRows 9) = true := by
  decide +kernel

end ErdosSelfridgeInterval
