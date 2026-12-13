import Problems.DiskFive.Semicircle
import Problems.DiskFive.Sharp

/-!
The two fixed goals in Statement.lean. The semicircle proof is imported
from its own lightweight module under the same namespace.
-/
namespace Problems.DiskFive.Solution

theorem Main : Statement.Main :=
  Critical.Main Sharp.SharpFinite

end Problems.DiskFive.Solution
