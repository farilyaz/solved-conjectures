import FiniteSievePrefixProposal
import SieveWindows03

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch03_checked :
    checkSievePrefixBatch 600500 850500 (lastSievePrefix (sieveBatchRows 2))
      (primeWindowValues sieveWindows03) (sieveBatchRows 3) = true := by
  decide +kernel

end ErdosSelfridgeInterval
