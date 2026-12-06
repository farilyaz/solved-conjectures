import FiniteSievePrefixProposal
import SievePrimeWindowsData

namespace ErdosSelfridgeInterval

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem prefixBatch00_checked :
    checkSievePrefixBatch 0 100500 SievePrefix.zero
      firstBlockPrimeList (sieveBatchRows 0) = true := by
  decide +kernel

end ErdosSelfridgeInterval
