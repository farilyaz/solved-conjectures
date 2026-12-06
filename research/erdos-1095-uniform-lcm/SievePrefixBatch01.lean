import FiniteSievePrefixProposal
import SieveWindows01

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch01_checked :
    checkSievePrefixBatch 100500 350500 (lastSievePrefix (sieveBatchRows 0))
      (primeWindowValues sieveWindows01) (sieveBatchRows 1) = true := by
  decide +kernel

end ErdosSelfridgeInterval
