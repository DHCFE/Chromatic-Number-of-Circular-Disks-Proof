import Problems.DiskFive.Weak
import Problems.DiskFive.Lower.Borel

/-! Exact threshold for Borel colorings obeying unit exclusions almost everywhere. -/
namespace Problems.DiskFive.Weak

theorem WeakThreshold : WeakStatement.WeakThreshold := by
  intro R
  constructor
  · rintro ⟨d,hd⟩
    exact le_of_not_gt fun hr => WeakNoFour R hr d hd
  · exact Lower.WeakSubcritical R

/-- Replay the upper bound, its almost-everywhere measurable version,
and the matching lower bound together. -/
theorem Results :
    WeakStatement.WeakNoFour ∧ WeakStatement.PositiveMass ∧ WeakStatement.WeakThreshold :=
  ⟨WeakNoFour,PositiveMass,WeakThreshold⟩

end Problems.DiskFive.Weak
