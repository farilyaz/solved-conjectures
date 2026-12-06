import FiniteSievePrefixProposal
import SieveWindows11

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch11_checked :
    checkSievePrefixBatch 2600500 2850500 (lastSievePrefix (sieveBatchRows 10))
      (primeWindowValues sieveWindows11) (sieveBatchRows 11) = true := by
  decide +kernel

end ErdosSelfridgeInterval
