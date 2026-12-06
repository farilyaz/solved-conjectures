import FiniteSievePrefixProposal
import SieveWindows08

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch08_checked :
    checkSievePrefixBatch 1850500 2100500 (lastSievePrefix (sieveBatchRows 7))
      (primeWindowValues sieveWindows08) (sieveBatchRows 8) = true := by
  decide +kernel

end ErdosSelfridgeInterval
