import PetersenParity.Forced.Run12
namespace PetersenParity.Forced
theorem run12 : Run L_12 12 10 false 3 30 3 := by
  intro i hi
  interval_cases i
  · exact run12_0
  · exact run12_1
  · exact run12_2
end PetersenParity.Forced
