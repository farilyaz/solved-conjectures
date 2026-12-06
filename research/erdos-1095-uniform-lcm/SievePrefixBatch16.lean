import FiniteSievePrefixProposal
import SieveWindows16

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch16_checked :
    checkSievePrefixBatch 3850500 4000000 (lastSievePrefix (sieveBatchRows 15))
      (primeWindowValues sieveWindows16) (sieveBatchRows 16) = true := by
  decide +kernel

end ErdosSelfridgeInterval
