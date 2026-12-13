import Problems.DiskFive.CriticalStatement
import Problems.DiskFive.Extension.Statement
import Problems.DiskFive.Forest.BridgeStatement

/-!
Conditional targets for the assembly of the upper bound. None of these
implications alone asserts that its hypotheses have been discharged.
-/
namespace Problems.DiskFive.BridgeStatement

open Problems.DiskFive.CriticalStatement

def FromInputs (C : Prop) : Prop :=
  Transfer.Statement.DiskTransfer → Extension.Statement.ExtendWeak →
    Forest.SamplingBridge → Forest.ForestConclusion →
    Topology.ForestApproximation → (¬ Topology.LimitCovers) → C

def OpenBridge : Prop := FromInputs SharpOpen
def FiniteBridge : Prop := FromInputs SharpFinite
def ThresholdBridge : Prop := FromInputs SharpThreshold
def InfimumBridge : Prop := FromInputs SharpInf
def MainBridge : Prop := FromInputs Statement.Main

end Problems.DiskFive.BridgeStatement
