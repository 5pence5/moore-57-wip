import PetersenParity.Forced.Run16_0
import PetersenParity.Forced.Run16_1
import PetersenParity.Forced.Run16_2
import PetersenParity.Forced.Run16_3
import PetersenParity.Forced.Run16_4
import PetersenParity.Forced.Run16_5
import PetersenParity.Forced.Run16_6
import PetersenParity.Forced.Run16_7
namespace PetersenParity.Forced
theorem run16 : Run L_16 16 10 true 4 30 37 := by
  intro i hi
  interval_cases i
  · exact run16_0
  · exact run16_1
  · exact run16_2
  · exact run16_3
  · exact run16_4
  · exact run16_5
  · exact run16_6
  · exact run16_7
  · exact run16_8
  · exact run16_9
  · exact run16_10
  · exact run16_11
  · exact run16_12
  · exact run16_13
  · exact run16_14
  · exact run16_15
  · exact run16_16
  · exact run16_17
  · exact run16_18
  · exact run16_19
  · exact run16_20
  · exact run16_21
  · exact run16_22
  · exact run16_23
  · exact run16_24
  · exact run16_25
  · exact run16_26
  · exact run16_27
  · exact run16_28
  · exact run16_29
  · exact run16_30
  · exact run16_31
  · exact run16_32
  · exact run16_33
  · exact run16_34
  · exact run16_35
  · exact run16_36
end PetersenParity.Forced
