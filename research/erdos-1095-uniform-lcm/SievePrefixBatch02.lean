import FiniteSievePrefixProposal
import SieveWindows02

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch02_checked :
    checkSievePrefixBatch 350500 600500 (lastSievePrefix (sieveBatchRows 1))
      (primeWindowValues sieveWindows02) (sieveBatchRows 2) = true := by
  decide +kernel

end ErdosSelfridgeInterval
