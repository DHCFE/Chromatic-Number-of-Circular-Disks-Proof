import Problems.DiskFive.Algebraic.Statement
import Problems.DiskFive.Transfer.AlgebraicStatement
import Problems.DiskFive.Extension.Statement
import Problems.DiskFive.Forest.BridgeStatement

namespace Problems.DiskFive.Algebraic.Statement

def SharpAlgebraicBridge : Prop :=
  Transfer.Statement.AlgebraicDiskTransfer → Extension.Statement.ExtendWeak →
    Forest.SamplingBridge → Forest.ForestConclusion →
    Topology.ForestApproximation → (¬ Topology.LimitCovers) → SharpAlgebraic

end Problems.DiskFive.Algebraic.Statement
