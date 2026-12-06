import FiniteSievePrefixProposal
import SieveWindows05

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch05_checked :
    checkSievePrefixBatch 1100500 1350500 (lastSievePrefix (sieveBatchRows 4))
      (primeWindowValues sieveWindows05) (sieveBatchRows 5) = true := by
  decide +kernel

end ErdosSelfridgeInterval
