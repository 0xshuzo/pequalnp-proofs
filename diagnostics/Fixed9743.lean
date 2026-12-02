import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9743.FixedWiring
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
abbrev Port := Nat × Nat
def edge (edges : List Port) (x : Nat) : Bool :=
  edges.any fun e => x.testBit e.1 && x.testBit e.2
def board : List Port := [(0, 26), (0, 28), (0, 38), (0, 41), (1, 21), (1, 22), (1, 27), (1, 29), (1, 39), (2, 22), (2, 23), (2, 28), (2, 30), (2, 40), (3, 23), (3, 24), (3, 29), (3, 31), (3, 41), (4, 21), (4, 24), (4, 25), (4, 30), (4, 32), (5, 22), (5, 25), (5, 26), (5, 31), (5, 33), (6, 23), (6, 26), (6, 27), (6, 32), (6, 34), (7, 24), (7, 27), (7, 28), (7, 33), (7, 35), (8, 25), (8, 28), (8, 29), (8, 34), (8, 36), (9, 26), (9, 29), (9, 30), (9, 35), (9, 37), (10, 27), (10, 30), (10, 31), (10, 36), (10, 38), (11, 28), (11, 31), (11, 32), (11, 37), (11, 39), (12, 29), (12, 32), (12, 33), (12, 38), (12, 40), (13, 30), (13, 33), (13, 34), (13, 39), (13, 41), (14, 21), (14, 31), (14, 34), (14, 35), (14, 40), (15, 22), (15, 32), (15, 35), (15, 36), (15, 41), (16, 21), (16, 23), (16, 33), (16, 36), (16, 37), (17, 22), (17, 24), (17, 34), (17, 37), (17, 38), (18, 23), (18, 25), (18, 35), (18, 38), (18, 39), (19, 24), (19, 26), (19, 36), (19, 39), (19, 40), (20, 25), (20, 27), (20, 37), (20, 40), (20, 41)]

abbrev Ops := Nat → Bool → Bool → Bool
theorem ternary (f g : Bool → Bool) (a b c : Bool)
    (ha : f a = false) (ha' : g a = false)
    (hb : f b = false) (hb' : g b = true)
    (hc : f c = true) (hc' : g c = true) : False := by
  cases a <;> cases b <;> cases c <;> simp_all

namespace Host0
def inside (ops : Ops) (x : Nat) : Bool :=
  let w131 := ops 131 (x.testBit 23) (x.testBit 29)
  let w132 := ops 132 (x.testBit 41) (x.testBit 31)
  let w133 := ops 133 w132 w131
  let w134 := ops 134 (x.testBit 3) w133
  let w140 := ops 140 (x.testBit 33) (x.testBit 34)
  let w141 := ops 141 (x.testBit 30) (x.testBit 39)
  let w142 := ops 142 (x.testBit 41) w140
  let w143 := ops 143 w142 w141
  let w144 := ops 144 (x.testBit 13) w143
  let w146 := ops 146 w144 w134
  w146
def outside (ops : Ops) (x : Nat) (port : Bool) : Bool :=
  let w42 := ops 42 (x.testBit 24) (x.testBit 22)
  let w43 := ops 43 (x.testBit 38) w42
  let w44 := ops 44 (x.testBit 37) w43
  let w45 := ops 45 w44 (x.testBit 34)
  let w46 := ops 46 (x.testBit 17) w45
  let w47 := ops 47 (x.testBit 35) (x.testBit 24)
  let w48 := ops 48 (x.testBit 27) w47
  let w49 := ops 49 w48 (x.testBit 28)
  let w50 := ops 50 w49 (x.testBit 33)
  let w51 := ops 51 (x.testBit 7) w50
  let w52 := ops 52 (x.testBit 31) (x.testBit 35)
  let w53 := ops 53 (x.testBit 21) (x.testBit 34)
  let w54 := ops 54 w53 (x.testBit 40)
  let w55 := ops 55 w54 w52
  let w56 := ops 56 (x.testBit 14) w55
  let w57 := ops 57 (x.testBit 36) (x.testBit 37)
  let w58 := ops 58 w57 (x.testBit 21)
  let w59 := ops 59 w58 (x.testBit 33)
  let w60 := ops 60 (x.testBit 23) w59
  let w61 := ops 61 (x.testBit 16) w60
  let w62 := ops 62 (x.testBit 39) (x.testBit 29)
  let w63 := ops 63 w62 (x.testBit 22)
  let w64 := ops 64 (x.testBit 27) w63
  let w65 := ops 65 w64 (x.testBit 21)
  let w66 := ops 66 (x.testBit 1) w65
  let w67 := ops 67 (x.testBit 41) (x.testBit 27)
  let w68 := ops 68 (x.testBit 25) w67
  let w69 := ops 69 w68 (x.testBit 37)
  let w70 := ops 70 (x.testBit 40) w69
  let w71 := ops 71 (x.testBit 20) w70
  let w72 := ops 72 (x.testBit 32) (x.testBit 33)
  let w73 := ops 73 (x.testBit 38) (x.testBit 29)
  let w74 := ops 74 w72 w73
  let w75 := ops 75 w74 (x.testBit 40)
  let w76 := ops 76 (x.testBit 12) w75
  let w77 := ops 77 (x.testBit 25) (x.testBit 39)
  let w78 := ops 78 w77 (x.testBit 23)
  let w79 := ops 79 (x.testBit 38) w78
  let w80 := ops 80 w79 (x.testBit 35)
  let w81 := ops 81 (x.testBit 18) w80
  let w82 := ops 82 (x.testBit 38) (x.testBit 31)
  let w83 := ops 83 w82 (x.testBit 30)
  let w84 := ops 84 (x.testBit 27) w83
  let w85 := ops 85 w84 (x.testBit 36)
  let w86 := ops 86 (x.testBit 10) w85
  let w87 := ops 87 (x.testBit 29) (x.testBit 35)
  let w88 := ops 88 (x.testBit 26) w87
  let w89 := ops 89 (x.testBit 30) w88
  let w90 := ops 90 w89 (x.testBit 37)
  let w91 := ops 91 (x.testBit 9) w90
  let w92 := ops 92 (x.testBit 37) (x.testBit 31)
  let w93 := ops 93 (x.testBit 28) (x.testBit 39)
  let w94 := ops 94 (x.testBit 32) w93
  let w95 := ops 95 w94 w92
  let w96 := ops 96 (x.testBit 11) w95
  let w97 := ops 97 (x.testBit 41) (x.testBit 22)
  let w98 := ops 98 w97 (x.testBit 32)
  let w99 := ops 99 (x.testBit 35) (x.testBit 36)
  let w100 := ops 100 w98 w99
  let w101 := ops 101 (x.testBit 15) w100
  let w102 := ops 102 (x.testBit 38) (x.testBit 41)
  let w103 := ops 103 (x.testBit 28) (x.testBit 26)
  let w104 := ops 104 w102 w103
  let w105 := ops 105 (x.testBit 0) w104
  let w106 := ops 106 (x.testBit 31) (x.testBit 25)
  let w107 := ops 107 (x.testBit 33) w106
  let w108 := ops 108 w107 (x.testBit 22)
  let w109 := ops 109 (x.testBit 26) w108
  let w110 := ops 110 (x.testBit 5) w109
  let w111 := ops 111 (x.testBit 30) (x.testBit 28)
  let w112 := ops 112 (x.testBit 22) (x.testBit 40)
  let w113 := ops 113 (x.testBit 23) w111
  let w114 := ops 114 w112 w113
  let w115 := ops 115 (x.testBit 2) w114
  let w116 := ops 116 (x.testBit 32) (x.testBit 21)
  let w117 := ops 117 (x.testBit 25) w116
  let w118 := ops 118 (x.testBit 30) w117
  let w119 := ops 119 (x.testBit 24) w118
  let w120 := ops 120 (x.testBit 4) w119
  let w121 := ops 121 (x.testBit 36) (x.testBit 40)
  let w122 := ops 122 (x.testBit 24) w121
  let w123 := ops 123 (x.testBit 26) (x.testBit 39)
  let w124 := ops 124 w123 w122
  let w125 := ops 125 (x.testBit 19) w124
  let w126 := ops 126 (x.testBit 34) (x.testBit 26)
  let w127 := ops 127 w126 (x.testBit 32)
  let w128 := ops 128 (x.testBit 23) w127
  let w129 := ops 129 (x.testBit 27) w128
  let w130 := ops 130 (x.testBit 6) w129
  let w135 := ops 135 (x.testBit 25) (x.testBit 29)
  let w136 := ops 136 w135 (x.testBit 36)
  let w137 := ops 137 (x.testBit 28) w136
  let w138 := ops 138 (x.testBit 34) w137
  let w139 := ops 139 (x.testBit 8) w138
  let w145 := ops 145 w130 w96
  let w147 := ops 147 w125 w81
  let w148 := ops 148 w66 w46
  let w149 := ops 149 w120 w145
  let w150 := ops 150 w147 w105
  let w151 := ops 151 port w115
  let w152 := ops 152 w61 w76
  let w153 := ops 153 w152 w150
  let w154 := ops 154 w91 w149
  let w155 := ops 155 w56 w154
  let w156 := ops 156 w86 w139
  let w157 := ops 157 w148 w101
  let w158 := ops 158 w110 w151
  let w159 := ops 159 w71 w156
  let w160 := ops 160 w51 w158
  let w161 := ops 161 w157 w160
  let w162 := ops 162 w155 w159
  let w163 := ops 163 w161 w153
  let w164 := ops 164 w163 w162
  w164
def run (ops : Ops) (x : Nat) := outside ops x (inside ops x)

theorem noLabeling (ops : Ops) (ok : ∀ x : Nat, x < 2^42 → run ops x = edge board x) : False := by
  apply ternary (outside ops 1073741824) (outside ops 1090519040) (inside ops 1073741824) (inside ops 1073741832) (inside ops 1073750016)
  · exact ok 1073741824 (by decide)
  · exact ok 1090519040 (by decide)
  · exact ok 1073741832 (by decide)
  · exact ok 1090519048 (by decide)
  · exact ok 1073750016 (by decide)
  · exact ok 1090527232 (by decide)
end Host0

namespace Host4
def inside (ops : Ops) (x : Nat) : Bool :=
  let w131 := ops 131 (x.testBit 24) (x.testBit 23)
  let w132 := ops 132 (x.testBit 41) (x.testBit 31)
  let w133 := ops 133 w132 w131
  let w134 := ops 134 (x.testBit 3) w133
  let w140 := ops 140 (x.testBit 33) (x.testBit 34)
  let w141 := ops 141 (x.testBit 30) (x.testBit 39)
  let w142 := ops 142 (x.testBit 41) w140
  let w143 := ops 143 w142 w141
  let w144 := ops 144 (x.testBit 13) w143
  let w146 := ops 146 w144 w134
  w146
def outside (ops : Ops) (x : Nat) (port : Bool) : Bool :=
  let w42 := ops 42 (x.testBit 24) (x.testBit 22)
  let w43 := ops 43 (x.testBit 38) w42
  let w44 := ops 44 (x.testBit 37) w43
  let w45 := ops 45 w44 (x.testBit 34)
  let w46 := ops 46 (x.testBit 17) w45
  let w47 := ops 47 (x.testBit 35) (x.testBit 24)
  let w48 := ops 48 (x.testBit 27) w47
  let w49 := ops 49 w48 (x.testBit 28)
  let w50 := ops 50 w49 (x.testBit 33)
  let w51 := ops 51 (x.testBit 7) w50
  let w52 := ops 52 (x.testBit 31) (x.testBit 35)
  let w53 := ops 53 (x.testBit 21) (x.testBit 34)
  let w54 := ops 54 w53 (x.testBit 40)
  let w55 := ops 55 w54 w52
  let w56 := ops 56 (x.testBit 14) w55
  let w57 := ops 57 (x.testBit 36) (x.testBit 37)
  let w58 := ops 58 w57 (x.testBit 21)
  let w59 := ops 59 w58 (x.testBit 33)
  let w60 := ops 60 (x.testBit 23) w59
  let w61 := ops 61 (x.testBit 16) w60
  let w62 := ops 62 (x.testBit 39) (x.testBit 29)
  let w63 := ops 63 w62 (x.testBit 22)
  let w64 := ops 64 (x.testBit 27) w63
  let w65 := ops 65 w64 (x.testBit 21)
  let w66 := ops 66 (x.testBit 1) w65
  let w67 := ops 67 (x.testBit 41) (x.testBit 27)
  let w68 := ops 68 (x.testBit 25) w67
  let w69 := ops 69 w68 (x.testBit 37)
  let w70 := ops 70 (x.testBit 40) w69
  let w71 := ops 71 (x.testBit 20) w70
  let w72 := ops 72 (x.testBit 32) (x.testBit 33)
  let w73 := ops 73 (x.testBit 38) (x.testBit 29)
  let w74 := ops 74 w72 w73
  let w75 := ops 75 w74 (x.testBit 40)
  let w76 := ops 76 (x.testBit 12) w75
  let w77 := ops 77 (x.testBit 25) (x.testBit 39)
  let w78 := ops 78 w77 (x.testBit 23)
  let w79 := ops 79 (x.testBit 38) w78
  let w80 := ops 80 w79 (x.testBit 35)
  let w81 := ops 81 (x.testBit 18) w80
  let w82 := ops 82 (x.testBit 38) (x.testBit 31)
  let w83 := ops 83 w82 (x.testBit 30)
  let w84 := ops 84 (x.testBit 27) w83
  let w85 := ops 85 w84 (x.testBit 36)
  let w86 := ops 86 (x.testBit 10) w85
  let w87 := ops 87 (x.testBit 29) (x.testBit 35)
  let w88 := ops 88 (x.testBit 26) w87
  let w89 := ops 89 (x.testBit 30) w88
  let w90 := ops 90 w89 (x.testBit 37)
  let w91 := ops 91 (x.testBit 9) w90
  let w92 := ops 92 (x.testBit 37) (x.testBit 31)
  let w93 := ops 93 (x.testBit 28) (x.testBit 39)
  let w94 := ops 94 (x.testBit 32) w93
  let w95 := ops 95 w94 w92
  let w96 := ops 96 (x.testBit 11) w95
  let w97 := ops 97 (x.testBit 41) (x.testBit 22)
  let w98 := ops 98 w97 (x.testBit 32)
  let w99 := ops 99 (x.testBit 35) (x.testBit 36)
  let w100 := ops 100 w98 w99
  let w101 := ops 101 (x.testBit 15) w100
  let w102 := ops 102 (x.testBit 38) (x.testBit 41)
  let w103 := ops 103 (x.testBit 28) (x.testBit 26)
  let w104 := ops 104 w102 w103
  let w105 := ops 105 (x.testBit 0) w104
  let w106 := ops 106 (x.testBit 31) (x.testBit 25)
  let w107 := ops 107 (x.testBit 33) w106
  let w108 := ops 108 w107 (x.testBit 22)
  let w109 := ops 109 (x.testBit 26) w108
  let w110 := ops 110 (x.testBit 5) w109
  let w111 := ops 111 (x.testBit 30) (x.testBit 28)
  let w112 := ops 112 (x.testBit 22) (x.testBit 40)
  let w113 := ops 113 (x.testBit 23) w111
  let w114 := ops 114 w112 w113
  let w115 := ops 115 (x.testBit 2) w114
  let w116 := ops 116 (x.testBit 32) (x.testBit 21)
  let w117 := ops 117 (x.testBit 25) w116
  let w118 := ops 118 (x.testBit 30) w117
  let w119 := ops 119 (x.testBit 24) w118
  let w120 := ops 120 (x.testBit 4) w119
  let w121 := ops 121 (x.testBit 36) (x.testBit 40)
  let w122 := ops 122 (x.testBit 24) w121
  let w123 := ops 123 (x.testBit 26) (x.testBit 39)
  let w124 := ops 124 w123 w122
  let w125 := ops 125 (x.testBit 19) w124
  let w126 := ops 126 (x.testBit 34) (x.testBit 26)
  let w127 := ops 127 w126 (x.testBit 32)
  let w128 := ops 128 (x.testBit 23) w127
  let w129 := ops 129 (x.testBit 27) w128
  let w130 := ops 130 (x.testBit 6) w129
  let w135 := ops 135 (x.testBit 25) (x.testBit 29)
  let w136 := ops 136 w135 (x.testBit 36)
  let w137 := ops 137 (x.testBit 28) w136
  let w138 := ops 138 (x.testBit 34) w137
  let w139 := ops 139 (x.testBit 8) w138
  let w145 := ops 145 w130 w96
  let w147 := ops 147 w125 w81
  let w148 := ops 148 w66 w46
  let w149 := ops 149 w120 w145
  let w150 := ops 150 w147 w105
  let w151 := ops 151 port w115
  let w152 := ops 152 w61 w76
  let w153 := ops 153 w152 w150
  let w154 := ops 154 w91 w149
  let w155 := ops 155 w56 w154
  let w156 := ops 156 w86 w139
  let w157 := ops 157 w148 w101
  let w158 := ops 158 w110 w151
  let w159 := ops 159 w71 w156
  let w160 := ops 160 w51 w158
  let w161 := ops 161 w157 w160
  let w162 := ops 162 w155 w159
  let w163 := ops 163 w161 w153
  let w164 := ops 164 w163 w162
  w164
def run (ops : Ops) (x : Nat) := outside ops x (inside ops x)

theorem noLabeling (ops : Ops) (ok : ∀ x : Nat, x < 2^42 → run ops x = edge board x) : False := by
  apply ternary (outside ops 1073741824) (outside ops 1610612736) (inside ops 1073741824) (inside ops 1073741832) (inside ops 1073750016)
  · exact ok 1073741824 (by decide)
  · exact ok 1610612736 (by decide)
  · exact ok 1073741832 (by decide)
  · exact ok 1610612744 (by decide)
  · exact ok 1073750016 (by decide)
  · exact ok 1610620928 (by decide)
end Host4

namespace Host6
def inside (ops : Ops) (x : Nat) : Bool :=
  let w131 := ops 131 (x.testBit 24) (x.testBit 29)
  let w132 := ops 132 (x.testBit 41) (x.testBit 23)
  let w133 := ops 133 w132 w131
  let w134 := ops 134 (x.testBit 3) w133
  let w140 := ops 140 (x.testBit 33) (x.testBit 34)
  let w141 := ops 141 (x.testBit 30) (x.testBit 39)
  let w142 := ops 142 (x.testBit 41) w140
  let w143 := ops 143 w142 w141
  let w144 := ops 144 (x.testBit 13) w143
  let w146 := ops 146 w144 w134
  w146
def outside (ops : Ops) (x : Nat) (port : Bool) : Bool :=
  let w42 := ops 42 (x.testBit 24) (x.testBit 22)
  let w43 := ops 43 (x.testBit 38) w42
  let w44 := ops 44 (x.testBit 37) w43
  let w45 := ops 45 w44 (x.testBit 34)
  let w46 := ops 46 (x.testBit 17) w45
  let w47 := ops 47 (x.testBit 35) (x.testBit 24)
  let w48 := ops 48 (x.testBit 27) w47
  let w49 := ops 49 w48 (x.testBit 28)
  let w50 := ops 50 w49 (x.testBit 33)
  let w51 := ops 51 (x.testBit 7) w50
  let w52 := ops 52 (x.testBit 31) (x.testBit 35)
  let w53 := ops 53 (x.testBit 21) (x.testBit 34)
  let w54 := ops 54 w53 (x.testBit 40)
  let w55 := ops 55 w54 w52
  let w56 := ops 56 (x.testBit 14) w55
  let w57 := ops 57 (x.testBit 36) (x.testBit 37)
  let w58 := ops 58 w57 (x.testBit 21)
  let w59 := ops 59 w58 (x.testBit 33)
  let w60 := ops 60 (x.testBit 23) w59
  let w61 := ops 61 (x.testBit 16) w60
  let w62 := ops 62 (x.testBit 39) (x.testBit 29)
  let w63 := ops 63 w62 (x.testBit 22)
  let w64 := ops 64 (x.testBit 27) w63
  let w65 := ops 65 w64 (x.testBit 21)
  let w66 := ops 66 (x.testBit 1) w65
  let w67 := ops 67 (x.testBit 41) (x.testBit 27)
  let w68 := ops 68 (x.testBit 25) w67
  let w69 := ops 69 w68 (x.testBit 37)
  let w70 := ops 70 (x.testBit 40) w69
  let w71 := ops 71 (x.testBit 20) w70
  let w72 := ops 72 (x.testBit 32) (x.testBit 33)
  let w73 := ops 73 (x.testBit 38) (x.testBit 29)
  let w74 := ops 74 w72 w73
  let w75 := ops 75 w74 (x.testBit 40)
  let w76 := ops 76 (x.testBit 12) w75
  let w77 := ops 77 (x.testBit 25) (x.testBit 39)
  let w78 := ops 78 w77 (x.testBit 23)
  let w79 := ops 79 (x.testBit 38) w78
  let w80 := ops 80 w79 (x.testBit 35)
  let w81 := ops 81 (x.testBit 18) w80
  let w82 := ops 82 (x.testBit 38) (x.testBit 31)
  let w83 := ops 83 w82 (x.testBit 30)
  let w84 := ops 84 (x.testBit 27) w83
  let w85 := ops 85 w84 (x.testBit 36)
  let w86 := ops 86 (x.testBit 10) w85
  let w87 := ops 87 (x.testBit 29) (x.testBit 35)
  let w88 := ops 88 (x.testBit 26) w87
  let w89 := ops 89 (x.testBit 30) w88
  let w90 := ops 90 w89 (x.testBit 37)
  let w91 := ops 91 (x.testBit 9) w90
  let w92 := ops 92 (x.testBit 37) (x.testBit 31)
  let w93 := ops 93 (x.testBit 28) (x.testBit 39)
  let w94 := ops 94 (x.testBit 32) w93
  let w95 := ops 95 w94 w92
  let w96 := ops 96 (x.testBit 11) w95
  let w97 := ops 97 (x.testBit 41) (x.testBit 22)
  let w98 := ops 98 w97 (x.testBit 32)
  let w99 := ops 99 (x.testBit 35) (x.testBit 36)
  let w100 := ops 100 w98 w99
  let w101 := ops 101 (x.testBit 15) w100
  let w102 := ops 102 (x.testBit 38) (x.testBit 41)
  let w103 := ops 103 (x.testBit 28) (x.testBit 26)
  let w104 := ops 104 w102 w103
  let w105 := ops 105 (x.testBit 0) w104
  let w106 := ops 106 (x.testBit 31) (x.testBit 25)
  let w107 := ops 107 (x.testBit 33) w106
  let w108 := ops 108 w107 (x.testBit 22)
  let w109 := ops 109 (x.testBit 26) w108
  let w110 := ops 110 (x.testBit 5) w109
  let w111 := ops 111 (x.testBit 30) (x.testBit 28)
  let w112 := ops 112 (x.testBit 22) (x.testBit 40)
  let w113 := ops 113 (x.testBit 23) w111
  let w114 := ops 114 w112 w113
  let w115 := ops 115 (x.testBit 2) w114
  let w116 := ops 116 (x.testBit 32) (x.testBit 21)
  let w117 := ops 117 (x.testBit 25) w116
  let w118 := ops 118 (x.testBit 30) w117
  let w119 := ops 119 (x.testBit 24) w118
  let w120 := ops 120 (x.testBit 4) w119
  let w121 := ops 121 (x.testBit 36) (x.testBit 40)
  let w122 := ops 122 (x.testBit 24) w121
  let w123 := ops 123 (x.testBit 26) (x.testBit 39)
  let w124 := ops 124 w123 w122
  let w125 := ops 125 (x.testBit 19) w124
  let w126 := ops 126 (x.testBit 34) (x.testBit 26)
  let w127 := ops 127 w126 (x.testBit 32)
  let w128 := ops 128 (x.testBit 23) w127
  let w129 := ops 129 (x.testBit 27) w128
  let w130 := ops 130 (x.testBit 6) w129
  let w135 := ops 135 (x.testBit 25) (x.testBit 29)
  let w136 := ops 136 w135 (x.testBit 36)
  let w137 := ops 137 (x.testBit 28) w136
  let w138 := ops 138 (x.testBit 34) w137
  let w139 := ops 139 (x.testBit 8) w138
  let w145 := ops 145 w130 w96
  let w147 := ops 147 w125 w81
  let w148 := ops 148 w66 w46
  let w149 := ops 149 w120 w145
  let w150 := ops 150 w147 w105
  let w151 := ops 151 port w115
  let w152 := ops 152 w61 w76
  let w153 := ops 153 w152 w150
  let w154 := ops 154 w91 w149
  let w155 := ops 155 w56 w154
  let w156 := ops 156 w86 w139
  let w157 := ops 157 w148 w101
  let w158 := ops 158 w110 w151
  let w159 := ops 159 w71 w156
  let w160 := ops 160 w51 w158
  let w161 := ops 161 w157 w160
  let w162 := ops 162 w155 w159
  let w163 := ops 163 w161 w153
  let w164 := ops 164 w163 w162
  w164
def run (ops : Ops) (x : Nat) := outside ops x (inside ops x)

theorem noLabeling (ops : Ops) (ok : ∀ x : Nat, x < 2^42 → run ops x = edge board x) : False := by
  apply ternary (outside ops 1073741824) (outside ops 3221225472) (inside ops 1073741824) (inside ops 1073741832) (inside ops 1073750016)
  · exact ok 1073741824 (by decide)
  · exact ok 3221225472 (by decide)
  · exact ok 1073741832 (by decide)
  · exact ok 3221225480 (by decide)
  · exact ok 1073750016 (by decide)
  · exact ok 3221233664 (by decide)
end Host6
end PEqualNP.Outside.L_meta_9743.FixedWiring
