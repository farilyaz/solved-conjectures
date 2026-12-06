import SievePrimeWindowsData
import SieveWindows01
import SieveWindows02
import SieveWindows03
import SieveWindows04
import SieveWindows05
import SieveWindows06
import SieveWindows07
import SieveWindows08
import SieveWindows09
import SieveWindows10
import SieveWindows11
import SieveWindows12
import SieveWindows13
import SieveWindows14
import SieveWindows15
import SieveWindows16

set_option autoImplicit false

namespace ErdosSelfridgeInterval

/-- The prime candidates for the entire finite sieve. -/
noncomputable def finiteSievePrimeList : List Nat :=
  firstBlockPrimeList ++
    primeWindowValues sieveWindows01 ++
    primeWindowValues sieveWindows02 ++
    primeWindowValues sieveWindows03 ++
    primeWindowValues sieveWindows04 ++
    primeWindowValues sieveWindows05 ++
    primeWindowValues sieveWindows06 ++
    primeWindowValues sieveWindows07 ++
    primeWindowValues sieveWindows08 ++
    primeWindowValues sieveWindows09 ++
    primeWindowValues sieveWindows10 ++
    primeWindowValues sieveWindows11 ++
    primeWindowValues sieveWindows12 ++
    primeWindowValues sieveWindows13 ++
    primeWindowValues sieveWindows14 ++
    primeWindowValues sieveWindows15 ++
    primeWindowValues sieveWindows16

end ErdosSelfridgeInterval
