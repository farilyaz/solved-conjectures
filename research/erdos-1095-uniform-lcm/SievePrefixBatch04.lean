import FiniteSievePrefixProposal
import SieveWindows04

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch04_checked :
    checkSievePrefixBatch 850500 1100500 (lastSievePrefix (sieveBatchRows 3))
      (primeWindowValues sieveWindows04) (sieveBatchRows 4) = true := by
  decide +kernel

end ErdosSelfridgeInterval
