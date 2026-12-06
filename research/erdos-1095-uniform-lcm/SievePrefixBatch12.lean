import FiniteSievePrefixProposal
import SieveWindows12

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch12_checked :
    checkSievePrefixBatch 2850500 3100500 (lastSievePrefix (sieveBatchRows 11))
      (primeWindowValues sieveWindows12) (sieveBatchRows 12) = true := by
  decide +kernel

end ErdosSelfridgeInterval
