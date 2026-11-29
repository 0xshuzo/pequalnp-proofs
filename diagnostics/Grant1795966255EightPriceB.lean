import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9753.EightPinPrice
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
def counts : Array Nat := #[0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7]
def stars : Array Nat := #[11, 69, 98, 49, 88, 44, 22]
def weight (c i : Nat) : Nat :=
  let k := (stars[i]?.getD 0) &&& c
  counts[k]?.getD 0 + (if k = stars[i]?.getD 0 then 1 else 0)
def fee (r c : Nat) : Nat :=
  ((List.range 7).map fun i => if r.testBit i then weight c i else 0).sum
def small (r c : Nat) : Bool :=
  let n := counts[r]?.getD 0 + counts[c]?.getD 0
  decide (n ≤ 8 → fee r c ≤ n+2)
theorem row0 : (List.range 128).all (small 0) = true := by decide +kernel
theorem row1 : (List.range 128).all (small 1) = true := by decide +kernel
theorem row2 : (List.range 128).all (small 2) = true := by decide +kernel
theorem row3 : (List.range 128).all (small 3) = true := by decide +kernel
theorem row4 : (List.range 128).all (small 4) = true := by decide +kernel
theorem row5 : (List.range 128).all (small 5) = true := by decide +kernel
theorem row6 : (List.range 128).all (small 6) = true := by decide +kernel
theorem row7 : (List.range 128).all (small 7) = true := by decide +kernel
theorem row8 : (List.range 128).all (small 8) = true := by decide +kernel
theorem row9 : (List.range 128).all (small 9) = true := by decide +kernel
theorem row10 : (List.range 128).all (small 10) = true := by decide +kernel
theorem row11 : (List.range 128).all (small 11) = true := by decide +kernel
theorem row12 : (List.range 128).all (small 12) = true := by decide +kernel
theorem row13 : (List.range 128).all (small 13) = true := by decide +kernel
theorem row14 : (List.range 128).all (small 14) = true := by decide +kernel
theorem row15 : (List.range 128).all (small 15) = true := by decide +kernel
theorem row16 : (List.range 128).all (small 16) = true := by decide +kernel
theorem row17 : (List.range 128).all (small 17) = true := by decide +kernel
theorem row18 : (List.range 128).all (small 18) = true := by decide +kernel
theorem row19 : (List.range 128).all (small 19) = true := by decide +kernel
theorem row20 : (List.range 128).all (small 20) = true := by decide +kernel
theorem row21 : (List.range 128).all (small 21) = true := by decide +kernel
theorem row22 : (List.range 128).all (small 22) = true := by decide +kernel
theorem row23 : (List.range 128).all (small 23) = true := by decide +kernel
theorem row24 : (List.range 128).all (small 24) = true := by decide +kernel
theorem row25 : (List.range 128).all (small 25) = true := by decide +kernel
theorem row26 : (List.range 128).all (small 26) = true := by decide +kernel
theorem row27 : (List.range 128).all (small 27) = true := by decide +kernel
theorem row28 : (List.range 128).all (small 28) = true := by decide +kernel
theorem row29 : (List.range 128).all (small 29) = true := by decide +kernel
theorem row30 : (List.range 128).all (small 30) = true := by decide +kernel
theorem row31 : (List.range 128).all (small 31) = true := by decide +kernel
theorem row32 : (List.range 128).all (small 32) = true := by decide +kernel
theorem row33 : (List.range 128).all (small 33) = true := by decide +kernel
theorem row34 : (List.range 128).all (small 34) = true := by decide +kernel
theorem row35 : (List.range 128).all (small 35) = true := by decide +kernel
theorem row36 : (List.range 128).all (small 36) = true := by decide +kernel
theorem row37 : (List.range 128).all (small 37) = true := by decide +kernel
theorem row38 : (List.range 128).all (small 38) = true := by decide +kernel
theorem row39 : (List.range 128).all (small 39) = true := by decide +kernel
theorem row40 : (List.range 128).all (small 40) = true := by decide +kernel
theorem row41 : (List.range 128).all (small 41) = true := by decide +kernel
theorem row42 : (List.range 128).all (small 42) = true := by decide +kernel
theorem row43 : (List.range 128).all (small 43) = true := by decide +kernel
theorem row44 : (List.range 128).all (small 44) = true := by decide +kernel
theorem row45 : (List.range 128).all (small 45) = true := by decide +kernel
theorem row46 : (List.range 128).all (small 46) = true := by decide +kernel
theorem row47 : (List.range 128).all (small 47) = true := by decide +kernel
theorem row48 : (List.range 128).all (small 48) = true := by decide +kernel
theorem row49 : (List.range 128).all (small 49) = true := by decide +kernel
theorem row50 : (List.range 128).all (small 50) = true := by decide +kernel
theorem row51 : (List.range 128).all (small 51) = true := by decide +kernel
theorem row52 : (List.range 128).all (small 52) = true := by decide +kernel
theorem row53 : (List.range 128).all (small 53) = true := by decide +kernel
theorem row54 : (List.range 128).all (small 54) = true := by decide +kernel
theorem row55 : (List.range 128).all (small 55) = true := by decide +kernel
theorem row56 : (List.range 128).all (small 56) = true := by decide +kernel
theorem row57 : (List.range 128).all (small 57) = true := by decide +kernel
theorem row58 : (List.range 128).all (small 58) = true := by decide +kernel
theorem row59 : (List.range 128).all (small 59) = true := by decide +kernel
theorem row60 : (List.range 128).all (small 60) = true := by decide +kernel
theorem row61 : (List.range 128).all (small 61) = true := by decide +kernel
theorem row62 : (List.range 128).all (small 62) = true := by decide +kernel
theorem row63 : (List.range 128).all (small 63) = true := by decide +kernel
theorem row64 : (List.range 128).all (small 64) = true := by decide +kernel
theorem row65 : (List.range 128).all (small 65) = true := by decide +kernel
theorem row66 : (List.range 128).all (small 66) = true := by decide +kernel
theorem row67 : (List.range 128).all (small 67) = true := by decide +kernel
theorem row68 : (List.range 128).all (small 68) = true := by decide +kernel
theorem row69 : (List.range 128).all (small 69) = true := by decide +kernel
theorem row70 : (List.range 128).all (small 70) = true := by decide +kernel
theorem row71 : (List.range 128).all (small 71) = true := by decide +kernel
theorem row72 : (List.range 128).all (small 72) = true := by decide +kernel
theorem row73 : (List.range 128).all (small 73) = true := by decide +kernel
theorem row74 : (List.range 128).all (small 74) = true := by decide +kernel
theorem row75 : (List.range 128).all (small 75) = true := by decide +kernel
theorem row76 : (List.range 128).all (small 76) = true := by decide +kernel
theorem row77 : (List.range 128).all (small 77) = true := by decide +kernel
theorem row78 : (List.range 128).all (small 78) = true := by decide +kernel
theorem row79 : (List.range 128).all (small 79) = true := by decide +kernel
theorem row80 : (List.range 128).all (small 80) = true := by decide +kernel
theorem row81 : (List.range 128).all (small 81) = true := by decide +kernel
theorem row82 : (List.range 128).all (small 82) = true := by decide +kernel
theorem row83 : (List.range 128).all (small 83) = true := by decide +kernel
theorem row84 : (List.range 128).all (small 84) = true := by decide +kernel
theorem row85 : (List.range 128).all (small 85) = true := by decide +kernel
theorem row86 : (List.range 128).all (small 86) = true := by decide +kernel
theorem row87 : (List.range 128).all (small 87) = true := by decide +kernel
theorem row88 : (List.range 128).all (small 88) = true := by decide +kernel
theorem row89 : (List.range 128).all (small 89) = true := by decide +kernel
theorem row90 : (List.range 128).all (small 90) = true := by decide +kernel
theorem row91 : (List.range 128).all (small 91) = true := by decide +kernel
theorem row92 : (List.range 128).all (small 92) = true := by decide +kernel
theorem row93 : (List.range 128).all (small 93) = true := by decide +kernel
theorem row94 : (List.range 128).all (small 94) = true := by decide +kernel
theorem row95 : (List.range 128).all (small 95) = true := by decide +kernel
theorem row96 : (List.range 128).all (small 96) = true := by decide +kernel
theorem row97 : (List.range 128).all (small 97) = true := by decide +kernel
theorem row98 : (List.range 128).all (small 98) = true := by decide +kernel
theorem row99 : (List.range 128).all (small 99) = true := by decide +kernel
theorem row100 : (List.range 128).all (small 100) = true := by decide +kernel
theorem row101 : (List.range 128).all (small 101) = true := by decide +kernel
theorem row102 : (List.range 128).all (small 102) = true := by decide +kernel
theorem row103 : (List.range 128).all (small 103) = true := by decide +kernel
theorem row104 : (List.range 128).all (small 104) = true := by decide +kernel
theorem row105 : (List.range 128).all (small 105) = true := by decide +kernel
theorem row106 : (List.range 128).all (small 106) = true := by decide +kernel
theorem row107 : (List.range 128).all (small 107) = true := by decide +kernel
theorem row108 : (List.range 128).all (small 108) = true := by decide +kernel
theorem row109 : (List.range 128).all (small 109) = true := by decide +kernel
theorem row110 : (List.range 128).all (small 110) = true := by decide +kernel
theorem row111 : (List.range 128).all (small 111) = true := by decide +kernel
theorem row112 : (List.range 128).all (small 112) = true := by decide +kernel
theorem row113 : (List.range 128).all (small 113) = true := by decide +kernel
theorem row114 : (List.range 128).all (small 114) = true := by decide +kernel
theorem row115 : (List.range 128).all (small 115) = true := by decide +kernel
theorem row116 : (List.range 128).all (small 116) = true := by decide +kernel
theorem row117 : (List.range 128).all (small 117) = true := by decide +kernel
theorem row118 : (List.range 128).all (small 118) = true := by decide +kernel
theorem row119 : (List.range 128).all (small 119) = true := by decide +kernel
theorem row120 : (List.range 128).all (small 120) = true := by decide +kernel
theorem row121 : (List.range 128).all (small 121) = true := by decide +kernel
theorem row122 : (List.range 128).all (small 122) = true := by decide +kernel
theorem row123 : (List.range 128).all (small 123) = true := by decide +kernel
theorem row124 : (List.range 128).all (small 124) = true := by decide +kernel
theorem row125 : (List.range 128).all (small 125) = true := by decide +kernel
theorem row126 : (List.range 128).all (small 126) = true := by decide +kernel
theorem row127 : (List.range 128).all (small 127) = true := by decide +kernel
theorem all (r c : Fin 128) : small r.val c.val = true := by
  have lookup (a : Nat) (h : (List.range 128).all (small a)=true) : small a c.val=true :=
    List.all_eq_true.mp h c.val (List.mem_range.mpr c.isLt)
  fin_cases r
  · exact lookup _ row0
  · exact lookup _ row1
  · exact lookup _ row2
  · exact lookup _ row3
  · exact lookup _ row4
  · exact lookup _ row5
  · exact lookup _ row6
  · exact lookup _ row7
  · exact lookup _ row8
  · exact lookup _ row9
  · exact lookup _ row10
  · exact lookup _ row11
  · exact lookup _ row12
  · exact lookup _ row13
  · exact lookup _ row14
  · exact lookup _ row15
  · exact lookup _ row16
  · exact lookup _ row17
  · exact lookup _ row18
  · exact lookup _ row19
  · exact lookup _ row20
  · exact lookup _ row21
  · exact lookup _ row22
  · exact lookup _ row23
  · exact lookup _ row24
  · exact lookup _ row25
  · exact lookup _ row26
  · exact lookup _ row27
  · exact lookup _ row28
  · exact lookup _ row29
  · exact lookup _ row30
  · exact lookup _ row31
  · exact lookup _ row32
  · exact lookup _ row33
  · exact lookup _ row34
  · exact lookup _ row35
  · exact lookup _ row36
  · exact lookup _ row37
  · exact lookup _ row38
  · exact lookup _ row39
  · exact lookup _ row40
  · exact lookup _ row41
  · exact lookup _ row42
  · exact lookup _ row43
  · exact lookup _ row44
  · exact lookup _ row45
  · exact lookup _ row46
  · exact lookup _ row47
  · exact lookup _ row48
  · exact lookup _ row49
  · exact lookup _ row50
  · exact lookup _ row51
  · exact lookup _ row52
  · exact lookup _ row53
  · exact lookup _ row54
  · exact lookup _ row55
  · exact lookup _ row56
  · exact lookup _ row57
  · exact lookup _ row58
  · exact lookup _ row59
  · exact lookup _ row60
  · exact lookup _ row61
  · exact lookup _ row62
  · exact lookup _ row63
  · exact lookup _ row64
  · exact lookup _ row65
  · exact lookup _ row66
  · exact lookup _ row67
  · exact lookup _ row68
  · exact lookup _ row69
  · exact lookup _ row70
  · exact lookup _ row71
  · exact lookup _ row72
  · exact lookup _ row73
  · exact lookup _ row74
  · exact lookup _ row75
  · exact lookup _ row76
  · exact lookup _ row77
  · exact lookup _ row78
  · exact lookup _ row79
  · exact lookup _ row80
  · exact lookup _ row81
  · exact lookup _ row82
  · exact lookup _ row83
  · exact lookup _ row84
  · exact lookup _ row85
  · exact lookup _ row86
  · exact lookup _ row87
  · exact lookup _ row88
  · exact lookup _ row89
  · exact lookup _ row90
  · exact lookup _ row91
  · exact lookup _ row92
  · exact lookup _ row93
  · exact lookup _ row94
  · exact lookup _ row95
  · exact lookup _ row96
  · exact lookup _ row97
  · exact lookup _ row98
  · exact lookup _ row99
  · exact lookup _ row100
  · exact lookup _ row101
  · exact lookup _ row102
  · exact lookup _ row103
  · exact lookup _ row104
  · exact lookup _ row105
  · exact lookup _ row106
  · exact lookup _ row107
  · exact lookup _ row108
  · exact lookup _ row109
  · exact lookup _ row110
  · exact lookup _ row111
  · exact lookup _ row112
  · exact lookup _ row113
  · exact lookup _ row114
  · exact lookup _ row115
  · exact lookup _ row116
  · exact lookup _ row117
  · exact lookup _ row118
  · exact lookup _ row119
  · exact lookup _ row120
  · exact lookup _ row121
  · exact lookup _ row122
  · exact lookup _ row123
  · exact lookup _ row124
  · exact lookup _ row125
  · exact lookup _ row126
  · exact lookup _ row127
end PEqualNP.Outside.L_meta_9753.EightPinPrice
