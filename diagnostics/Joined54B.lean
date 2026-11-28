import PEqualNP.Defs
namespace PEqualNP.Outside.ShadowPricing9829
/-- A response to singleton raw inputs can save at most 2t−n reads on a color
class of n points meeting a line t times. -/
def g (t n : Nat) := 2*t - n
theorem fused (ta tb na nb : Nat) : g (ta+tb) (na+nb) ≤ g ta na + g tb nb := by
  unfold g
  omega
def b (s i : Nat) := if s.testBit i then 1 else 0
def points (s : Nat) : Nat := b s 0 + b s 1 + b s 2 + b s 3 + b s 4 + b s 5 + b s 6 + b s 7 + b s 8 + b s 9 + b s 10 + b s 11 + b s 12
def intersection (s : Nat) : Fin 11 → Nat := ![b s 2 + b s 3 + b s 5 + b s 11,b s 3 + b s 4 + b s 6 + b s 12,b s 0 + b s 4 + b s 5 + b s 7,b s 1 + b s 5 + b s 6 + b s 8,b s 2 + b s 6 + b s 7 + b s 9,b s 3 + b s 7 + b s 8 + b s 10,b s 4 + b s 8 + b s 9 + b s 11,b s 5 + b s 9 + b s 10 + b s 12,b s 0 + b s 6 + b s 10 + b s 11,b s 1 + b s 7 + b s 11 + b s 12,b s 0 + b s 2 + b s 8 + b s 12]
def mass (s : Nat) (n : Nat) : Nat := g (intersection s 0) n + g (intersection s 1) n + g (intersection s 2) n + g (intersection s 3) n + g (intersection s 4) n + g (intersection s 5) n + g (intersection s 6) n + g (intersection s 7) n + g (intersection s 8) n + g (intersection s 9) n + g (intersection s 10) n
def good (s : Nat) : Bool := let n := points s; decide (n ≠ 1 → mass s n ≤ n)
def sh (q : Nat) : Bool := (List.range 32).all (fun t => good (32*q+t))
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000 in
private theorem r0 : sh 0 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r1 : sh 1 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r2 : sh 2 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r3 : sh 3 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r4 : sh 4 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r5 : sh 5 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r6 : sh 6 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r7 : sh 7 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r8 : sh 8 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r9 : sh 9 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r10 : sh 10 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r11 : sh 11 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r12 : sh 12 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r13 : sh 13 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r14 : sh 14 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r15 : sh 15 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r16 : sh 16 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r17 : sh 17 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r18 : sh 18 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r19 : sh 19 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r20 : sh 20 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r21 : sh 21 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r22 : sh 22 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r23 : sh 23 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r24 : sh 24 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r25 : sh 25 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r26 : sh 26 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r27 : sh 27 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r28 : sh 28 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r29 : sh 29 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r30 : sh 30 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r31 : sh 31 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r32 : sh 32 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r33 : sh 33 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r34 : sh 34 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r35 : sh 35 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r36 : sh 36 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r37 : sh 37 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r38 : sh 38 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r39 : sh 39 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r40 : sh 40 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r41 : sh 41 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r42 : sh 42 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r43 : sh 43 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r44 : sh 44 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r45 : sh 45 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r46 : sh 46 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r47 : sh 47 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r48 : sh 48 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r49 : sh 49 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r50 : sh 50 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r51 : sh 51 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r52 : sh 52 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r53 : sh 53 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r54 : sh 54 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r55 : sh 55 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r56 : sh 56 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r57 : sh 57 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r58 : sh 58 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r59 : sh 59 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r60 : sh 60 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r61 : sh 61 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r62 : sh 62 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r63 : sh 63 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r64 : sh 64 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r65 : sh 65 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r66 : sh 66 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r67 : sh 67 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r68 : sh 68 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r69 : sh 69 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r70 : sh 70 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r71 : sh 71 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r72 : sh 72 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r73 : sh 73 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r74 : sh 74 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r75 : sh 75 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r76 : sh 76 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r77 : sh 77 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r78 : sh 78 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r79 : sh 79 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r80 : sh 80 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r81 : sh 81 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r82 : sh 82 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r83 : sh 83 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r84 : sh 84 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r85 : sh 85 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r86 : sh 86 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r87 : sh 87 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r88 : sh 88 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r89 : sh 89 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r90 : sh 90 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r91 : sh 91 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r92 : sh 92 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r93 : sh 93 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r94 : sh 94 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r95 : sh 95 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r96 : sh 96 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r97 : sh 97 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r98 : sh 98 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r99 : sh 99 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r100 : sh 100 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r101 : sh 101 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r102 : sh 102 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r103 : sh 103 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r104 : sh 104 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r105 : sh 105 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r106 : sh 106 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r107 : sh 107 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r108 : sh 108 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r109 : sh 109 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r110 : sh 110 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r111 : sh 111 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r112 : sh 112 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r113 : sh 113 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r114 : sh 114 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r115 : sh 115 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r116 : sh 116 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r117 : sh 117 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r118 : sh 118 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r119 : sh 119 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r120 : sh 120 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r121 : sh 121 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r122 : sh 122 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r123 : sh 123 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r124 : sh 124 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r125 : sh 125 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r126 : sh 126 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r127 : sh 127 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r128 : sh 128 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r129 : sh 129 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r130 : sh 130 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r131 : sh 131 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r132 : sh 132 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r133 : sh 133 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r134 : sh 134 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r135 : sh 135 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r136 : sh 136 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r137 : sh 137 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r138 : sh 138 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r139 : sh 139 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r140 : sh 140 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r141 : sh 141 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r142 : sh 142 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r143 : sh 143 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r144 : sh 144 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r145 : sh 145 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r146 : sh 146 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r147 : sh 147 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r148 : sh 148 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r149 : sh 149 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r150 : sh 150 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r151 : sh 151 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r152 : sh 152 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r153 : sh 153 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r154 : sh 154 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r155 : sh 155 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r156 : sh 156 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r157 : sh 157 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r158 : sh 158 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r159 : sh 159 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r160 : sh 160 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r161 : sh 161 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r162 : sh 162 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r163 : sh 163 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r164 : sh 164 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r165 : sh 165 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r166 : sh 166 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r167 : sh 167 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r168 : sh 168 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r169 : sh 169 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r170 : sh 170 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r171 : sh 171 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r172 : sh 172 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r173 : sh 173 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r174 : sh 174 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r175 : sh 175 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r176 : sh 176 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r177 : sh 177 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r178 : sh 178 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r179 : sh 179 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r180 : sh 180 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r181 : sh 181 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r182 : sh 182 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r183 : sh 183 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r184 : sh 184 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r185 : sh 185 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r186 : sh 186 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r187 : sh 187 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r188 : sh 188 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r189 : sh 189 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r190 : sh 190 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r191 : sh 191 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r192 : sh 192 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r193 : sh 193 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r194 : sh 194 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r195 : sh 195 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r196 : sh 196 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r197 : sh 197 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r198 : sh 198 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r199 : sh 199 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r200 : sh 200 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r201 : sh 201 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r202 : sh 202 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r203 : sh 203 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r204 : sh 204 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r205 : sh 205 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r206 : sh 206 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r207 : sh 207 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r208 : sh 208 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r209 : sh 209 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r210 : sh 210 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r211 : sh 211 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r212 : sh 212 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r213 : sh 213 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r214 : sh 214 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r215 : sh 215 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r216 : sh 216 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r217 : sh 217 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r218 : sh 218 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r219 : sh 219 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r220 : sh 220 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r221 : sh 221 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r222 : sh 222 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r223 : sh 223 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r224 : sh 224 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r225 : sh 225 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r226 : sh 226 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r227 : sh 227 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r228 : sh 228 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r229 : sh 229 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r230 : sh 230 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r231 : sh 231 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r232 : sh 232 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r233 : sh 233 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r234 : sh 234 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r235 : sh 235 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r236 : sh 236 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r237 : sh 237 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r238 : sh 238 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r239 : sh 239 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r240 : sh 240 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r241 : sh 241 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r242 : sh 242 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r243 : sh 243 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r244 : sh 244 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r245 : sh 245 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r246 : sh 246 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r247 : sh 247 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r248 : sh 248 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r249 : sh 249 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r250 : sh 250 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r251 : sh 251 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r252 : sh 252 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r253 : sh 253 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r254 : sh 254 = true := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem r255 : sh 255 = true := by decide +kernel
private theorem chunk0 (q : Fin 32) : sh (0+q.val) = true := by
  fin_cases q
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9
  · exact r10
  · exact r11
  · exact r12
  · exact r13
  · exact r14
  · exact r15
  · exact r16
  · exact r17
  · exact r18
  · exact r19
  · exact r20
  · exact r21
  · exact r22
  · exact r23
  · exact r24
  · exact r25
  · exact r26
  · exact r27
  · exact r28
  · exact r29
  · exact r30
  · exact r31
private theorem chunk1 (q : Fin 32) : sh (32+q.val) = true := by
  fin_cases q
  · exact r32
  · exact r33
  · exact r34
  · exact r35
  · exact r36
  · exact r37
  · exact r38
  · exact r39
  · exact r40
  · exact r41
  · exact r42
  · exact r43
  · exact r44
  · exact r45
  · exact r46
  · exact r47
  · exact r48
  · exact r49
  · exact r50
  · exact r51
  · exact r52
  · exact r53
  · exact r54
  · exact r55
  · exact r56
  · exact r57
  · exact r58
  · exact r59
  · exact r60
  · exact r61
  · exact r62
  · exact r63
private theorem chunk2 (q : Fin 32) : sh (64+q.val) = true := by
  fin_cases q
  · exact r64
  · exact r65
  · exact r66
  · exact r67
  · exact r68
  · exact r69
  · exact r70
  · exact r71
  · exact r72
  · exact r73
  · exact r74
  · exact r75
  · exact r76
  · exact r77
  · exact r78
  · exact r79
  · exact r80
  · exact r81
  · exact r82
  · exact r83
  · exact r84
  · exact r85
  · exact r86
  · exact r87
  · exact r88
  · exact r89
  · exact r90
  · exact r91
  · exact r92
  · exact r93
  · exact r94
  · exact r95
private theorem chunk3 (q : Fin 32) : sh (96+q.val) = true := by
  fin_cases q
  · exact r96
  · exact r97
  · exact r98
  · exact r99
  · exact r100
  · exact r101
  · exact r102
  · exact r103
  · exact r104
  · exact r105
  · exact r106
  · exact r107
  · exact r108
  · exact r109
  · exact r110
  · exact r111
  · exact r112
  · exact r113
  · exact r114
  · exact r115
  · exact r116
  · exact r117
  · exact r118
  · exact r119
  · exact r120
  · exact r121
  · exact r122
  · exact r123
  · exact r124
  · exact r125
  · exact r126
  · exact r127
private theorem chunk4 (q : Fin 32) : sh (128+q.val) = true := by
  fin_cases q
  · exact r128
  · exact r129
  · exact r130
  · exact r131
  · exact r132
  · exact r133
  · exact r134
  · exact r135
  · exact r136
  · exact r137
  · exact r138
  · exact r139
  · exact r140
  · exact r141
  · exact r142
  · exact r143
  · exact r144
  · exact r145
  · exact r146
  · exact r147
  · exact r148
  · exact r149
  · exact r150
  · exact r151
  · exact r152
  · exact r153
  · exact r154
  · exact r155
  · exact r156
  · exact r157
  · exact r158
  · exact r159
private theorem chunk5 (q : Fin 32) : sh (160+q.val) = true := by
  fin_cases q
  · exact r160
  · exact r161
  · exact r162
  · exact r163
  · exact r164
  · exact r165
  · exact r166
  · exact r167
  · exact r168
  · exact r169
  · exact r170
  · exact r171
  · exact r172
  · exact r173
  · exact r174
  · exact r175
  · exact r176
  · exact r177
  · exact r178
  · exact r179
  · exact r180
  · exact r181
  · exact r182
  · exact r183
  · exact r184
  · exact r185
  · exact r186
  · exact r187
  · exact r188
  · exact r189
  · exact r190
  · exact r191
private theorem chunk6 (q : Fin 32) : sh (192+q.val) = true := by
  fin_cases q
  · exact r192
  · exact r193
  · exact r194
  · exact r195
  · exact r196
  · exact r197
  · exact r198
  · exact r199
  · exact r200
  · exact r201
  · exact r202
  · exact r203
  · exact r204
  · exact r205
  · exact r206
  · exact r207
  · exact r208
  · exact r209
  · exact r210
  · exact r211
  · exact r212
  · exact r213
  · exact r214
  · exact r215
  · exact r216
  · exact r217
  · exact r218
  · exact r219
  · exact r220
  · exact r221
  · exact r222
  · exact r223
private theorem chunk7 (q : Fin 32) : sh (224+q.val) = true := by
  fin_cases q
  · exact r224
  · exact r225
  · exact r226
  · exact r227
  · exact r228
  · exact r229
  · exact r230
  · exact r231
  · exact r232
  · exact r233
  · exact r234
  · exact r235
  · exact r236
  · exact r237
  · exact r238
  · exact r239
  · exact r240
  · exact r241
  · exact r242
  · exact r243
  · exact r244
  · exact r245
  · exact r246
  · exact r247
  · exact r248
  · exact r249
  · exact r250
  · exact r251
  · exact r252
  · exact r253
  · exact r254
  · exact r255
theorem check (s : Nat) (h : s < 8192) : points s ≠ 1 → mass s (points s) ≤ points s := by
  let z : Fin 32 := ⟨(s/32)%32,by omega⟩
  have hh : sh (s/32) = true := by
    have qr : (s/32)/32 < 8 := by omega
    by_cases e0 : (s/32)/32 = 0
    · have eq : s/32 = 0 + z.val := by dsimp [z]; omega
      rw [eq]
      exact chunk0 z
    by_cases e1 : (s/32)/32 = 1
    · have eq : s/32 = 32 + z.val := by dsimp [z]; omega
      rw [eq]
      exact chunk1 z
    by_cases e2 : (s/32)/32 = 2
    · have eq : s/32 = 64 + z.val := by dsimp [z]; omega
      rw [eq]
      exact chunk2 z
    by_cases e3 : (s/32)/32 = 3
    · have eq : s/32 = 96 + z.val := by dsimp [z]; omega
      rw [eq]
      exact chunk3 z
    by_cases e4 : (s/32)/32 = 4
    · have eq : s/32 = 128 + z.val := by dsimp [z]; omega
      rw [eq]
      exact chunk4 z
    by_cases e5 : (s/32)/32 = 5
    · have eq : s/32 = 160 + z.val := by dsimp [z]; omega
      rw [eq]
      exact chunk5 z
    by_cases e6 : (s/32)/32 = 6
    · have eq : s/32 = 192 + z.val := by dsimp [z]; omega
      rw [eq]
      exact chunk6 z
    have eq : s/32 = 224+z.val := by dsimp [z]; omega
    rw [eq]
    exact chunk7 z
  have pos : s%32 ∈ List.range 32 := List.mem_range.mpr (by omega)
  have c := List.all_eq_true.mp hh (s%32) pos
  change good (32*(s/32)+s%32) = true at c
  rw [Nat.div_add_mod] at c
  exact of_decide_eq_true c
end PEqualNP.Outside.ShadowPricing9829


namespace PEqualNP.Outside.LocalDecoder9829
open Finset
variable {V : Type} [DecidableEq V]

def rawAt (p : V) : V → Bool := fun j => decide (j=p)
def view (S : Finset V) (x : V → Bool) := fun j => decide (j ∈ S) && x j

theorem blind {p : V} {S : Finset V} (hp : p ∉ S) :
    view S (rawAt p) = (fun _ => false) := by
  funext j
  by_cases eq : j=p
  · subst j
    simp [view,hp]
  · simp [view,rawAt,eq]

/-- The decoder of a line may be arbitrary. Its value on a singleton point
outside its direct readings depends only on the helper messages. -/
theorem predict {Z : Type} (line direct : Finset V) (helper : (V → Bool) → Z)
    (read : (V → Bool) → Z → Bool)
    (correct : ∀ p, read (view direct (rawAt p)) (helper (rawAt p)) = decide (p ∈ line))
    (p : V) (missing : p ∉ direct) :
    read (fun _ => false) (helper (rawAt p)) = decide (p ∈ line) := by
  have h := correct p
  rw [blind missing] at h
  exact h

theorem colorPrice (line direct cell : Finset V) (v : Bool)
    (correct : ∀ p ∈ cell, p ∉ direct → decide (p ∈ line) = v) :
    (cell ∩ line).card ≤ (cell ∩ direct).card +
      (2*(cell ∩ line).card - cell.card) := by
  cases v with
  | false =>
    have sub : cell ∩ line ⊆ cell ∩ direct := by
      intro p hp
      obtain ⟨i,l⟩ := mem_inter.mp hp
      refine mem_inter.mpr ⟨i,?_⟩
      by_contra n
      have h := correct p i n
      simp [l] at h
    have h := card_le_card sub
    omega
  | true =>
    have sub : cell \ line ⊆ cell ∩ direct := by
      intro p hp
      obtain ⟨i,l⟩ := mem_sdiff.mp hp
      refine mem_inter.mpr ⟨i,?_⟩
      by_contra n
      have h := correct p i n
      simp [l] at h
    have h := card_le_card sub
    have eq := card_sdiff_add_card_inter cell line
    omega

theorem zeroPrice (line direct cell : Finset V)
    (correct : ∀ p ∈ cell, p ∉ direct → decide (p ∈ line) = false) :
    (cell ∩ line).card ≤ (cell ∩ direct).card := by
  apply card_le_card
  intro p hp
  obtain ⟨i,l⟩ := mem_inter.mp hp
  refine mem_inter.mpr ⟨i,?_⟩
  by_contra n
  have h := correct p i n
  simp [l] at h

theorem physicalPrice {Z : Type} (line direct cell : Finset V)
    (helper : (V → Bool) → Z) (read : (V → Bool) → Z → Bool) (z : Z)
    (correct : ∀ p, read (view direct (rawAt p)) (helper (rawAt p)) = decide (p ∈ line))
    (stable : ∀ p ∈ cell, helper (rawAt p) = z) :
    (cell ∩ line).card ≤ (cell ∩ direct).card + (2*(cell ∩ line).card-cell.card) := by
  apply colorPrice line direct cell (read (fun _ => false) z)
  intro p hp hn
  have h := predict line direct helper read correct p hn
  rw [stable p hp] at h
  exact h.symm
end PEqualNP.Outside.LocalDecoder9829
namespace PEqualNP.Outside.HelperLedger9829
open Finset
abbrev I := Fin 11
def total (z : I → Nat) := ∑ i, z i
def earn (a b c : Nat) := max (max (a+c-1) (b+c-1)) (a+b+c-2)
def hits (a b : I → Nat) (i : I) : Nat := if 0 < a i ∧ 0 < b i then 1 else 0

theorem chargeOne (z : I → Nat) : total (fun i => z i - 1) ≤ total z - 1 := by
  have aux (T : Finset I) : (∑ i ∈ T, (z i-1)) ≤ (∑ i ∈ T, z i)-1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simp only [sum_insert hj]
      omega
  exact aux univ

theorem monotoneTotal {a b : I → Nat} (h : ∀ i, a i ≤ b i) : total a ≤ total b :=
  Finset.sum_le_sum (fun i _ => h i)
theorem addTotal (a b : I → Nat) : total (fun i => a i+b i) = total a + total b :=
  Finset.sum_add_distrib

private theorem zeroC {a b c : Nat} (hc : c=0) :
    earn a b c ≤ (a-1)+(b-1) := by
  subst c
  unfold earn
  apply max_le
  · apply max_le <;> omega
  · omega
private theorem basic (a b c : Nat) : earn a b c ≤ a+b+c-1 := by
  unfold earn
  apply max_le
  · apply max_le <;> omega
  · omega

theorem noSharedColumn (a b c : I → Nat) (ha : ∀ i, c i = 0) :
    total (fun i => earn (a i) (b i) (c i)) ≤
    total (fun i => a i-1) + total (fun i => b i-1) := by
  rw [← addTotal]
  exact monotoneTotal fun i => zeroC (ha i)

theorem allMass (a b c : I → Nat) :
    total (fun i => earn (a i) (b i) (c i)) ≤ total a + total b + total c - 1 := by
  have x := (monotoneTotal (fun i => basic (a i) (b i) (c i))).trans
    (chargeOne (fun i => a i+b i+c i))
  simpa only [addTotal] using x

theorem pureOne (w a b c : I → Nat) (upper : ∀ i, w i ≤ a i + b i + c i - 1)
    (unitA : ∀ i, a i ≤ 1) : total w ≤ total b + total c := by
  rw [← addTotal]
  apply monotoneTotal
  intro i
  have := upper i
  have := unitA i
  omega

theorem pureTwo (w a b c : I → Nat) (upper : ∀ i, w i ≤ a i + b i + c i - 1)
    (ua : ∀ i, a i ≤ 1) (ub : ∀ i, b i ≤ 1) (pair : total (hits a b) ≤ 1) :
    total w ≤ total c + 1 := by
  have hl : total w ≤ total (fun i => c i + hits a b i) := by
    apply monotoneTotal
    intro i
    have := upper i
    have aa := ua i
    have bb := ub i
    unfold hits
    split <;> omega
  rw [addTotal] at hl
  omega

theorem pureThree (a b c : I → Nat) (ua : ∀ i, a i ≤ 1)
    (ub : ∀ i, b i ≤ 1) (uc : ∀ i, c i ≤ 1)
    (ac : total (hits a c) ≤ 1) (bc : total (hits b c) ≤ 1) :
    total (fun i => earn (a i) (b i) (c i)) ≤ 2 := by
  have he : total (fun i => earn (a i) (b i) (c i)) ≤
      total (fun i => hits a c i + hits b c i) := by
    apply monotoneTotal
    intro i
    have ha := ua i
    have hb := ub i
    have hc := uc i
    simp only [earn,max_le_iff,hits]
    split <;> split <;> omega
  rw [addTotal] at he
  omega

private theorem debit (a : I → Nat) (A : Nat) (mass : A ≠ 1 → total a ≤ A)
    (unitA : A = 1 → ∀ i, a i ≤ 1) : total (fun i => a i-1) ≤ A-1 := by
  by_cases h : A=1
  · have e : (fun i => a i-1) = (fun _ : I => 0) := by
      funext i
      have := unitA h i
      omega
    rw [e]
    simp [total]
  · have := chargeOne a
    have := mass h
    omega

/-- Complete accounting for two independently available common helper bits.
A,B,C are the cardinalities of the three nonzero singleton-response classes.
The cost inequalities express the two individual support floors, combined
support floor, and connected combined floor when one raw point affects both. -/
theorem mixed (a b c : I → Nat) (A B C cost : Nat)
    (ma : A ≠ 1 → total a ≤ A) (mb : B ≠ 1 → total b ≤ B) (mc : C ≠ 1 → total c ≤ C)
    (ua : A = 1 → ∀ i, a i ≤ 1) (ub : B = 1 → ∀ i, b i ≤ 1) (uc : C = 1 → ∀ i, c i ≤ 1)
    (ab : A=1 → B=1 → total (hits a b) ≤ 1)
    (ac : A=1 → C=1 → total (hits a c) ≤ 1)
    (bc : B=1 → C=1 → total (hits b c) ≤ 1)
    (zero : C=0 → ∀ i, c i = 0)
    (left : A+C ≤ cost+1) (right : B+C ≤ cost+1)
    (unionCost : A+B+C ≤ cost+2) (joined : 0<C → A+B+C ≤ cost+1) :
    total (fun i => earn (a i) (b i) (c i)) ≤ cost := by
  let w : I → Nat := fun i => earn (a i) (b i) (c i)
  have up : ∀ i, w i ≤ a i+b i+c i-1 := fun i => basic _ _ _
  change total w ≤ cost
  by_cases cz : C=0
  · have he := noSharedColumn a b c (zero cz)
    have ax := debit a A ma ua
    have bx := debit b B mb ub
    change total w ≤ _ at he
    omega
  have j := joined (by omega)
  by_cases aa : A=1 <;> by_cases bb : B=1 <;> by_cases cc : C=1
  · have he := pureThree a b c (ua aa) (ub bb) (uc cc) (ac aa cc) (bc bb cc)
    change total w ≤ _ at he
    omega
  · have he := pureTwo w a b c up (ua aa) (ub bb) (ab aa bb)
    have := mc cc
    omega
  · have he := pureTwo w a c b (by intro i; have := up i; omega) (ua aa) (uc cc) (ac aa cc)
    have := mb bb
    omega
  · have he := pureOne w a b c up (ua aa)
    have h1 := mb bb
    have h2 := mc cc
    omega
  · have he := pureTwo w b c a (by intro i; have := up i; omega) (ub bb) (uc cc) (bc bb cc)
    have := ma aa
    omega
  · have he := pureOne w b a c (by intro i; have := up i; omega) (ub bb)
    have h1 := ma aa
    have h2 := mc cc
    omega
  · have he := pureOne w c a b (by intro i; have := up i; omega) (uc cc)
    have h1 := ma aa
    have h2 := mb bb
    omega
  · have he := allMass a b c
    change total w ≤ _ at he
    have h1 := ma aa
    have h2 := mb bb
    have h3 := mc cc
    omega
end PEqualNP.Outside.HelperLedger9829

namespace PEqualNP.Outside.Joined9829
open PEqualNP.Outside.ShadowPricing9829 PEqualNP.Outside.HelperLedger9829
def gain (s : Nat) (i : Fin 11) := g (intersection s i) (points s)
theorem totalGain (s : Nat) : total (gain s) = mass s (points s) := by
  simp [total, Fin.sum_univ_succ, gain, mass] <;> ac_rfl

def shape (s : Nat) : Prop := (points s = 0 → s = 0) ∧
    (points s = 1 → ∃ p : Fin 13, s = 2^p.val)
instance (s : Nat) : Decidable (shape s) :=
  inferInstanceAs (Decidable ((points s = 0 → s = 0) ∧ (points s = 1 → ∃ p : Fin 13, s = 2^p.val)))
def group (k : Nat) := (List.range 256).all (fun t => decide (shape (256*k+t)))
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000 in
private theorem p0 : group 0 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p1 : group 1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p2 : group 2 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p3 : group 3 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p4 : group 4 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p5 : group 5 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p6 : group 6 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p7 : group 7 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p8 : group 8 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p9 : group 9 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p10 : group 10 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p11 : group 11 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p12 : group 12 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p13 : group 13 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p14 : group 14 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p15 : group 15 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p16 : group 16 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p17 : group 17 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p18 : group 18 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p19 : group 19 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p20 : group 20 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p21 : group 21 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p22 : group 22 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p23 : group 23 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p24 : group 24 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p25 : group 25 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p26 : group 26 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p27 : group 27 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p28 : group 28 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p29 : group 29 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p30 : group 30 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem p31 : group 31 = true := by decide +kernel
theorem shapeGroup (k : Fin 32) : group k = true := by
  fin_cases k
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8
  · exact p9
  · exact p10
  · exact p11
  · exact p12
  · exact p13
  · exact p14
  · exact p15
  · exact p16
  · exact p17
  · exact p18
  · exact p19
  · exact p20
  · exact p21
  · exact p22
  · exact p23
  · exact p24
  · exact p25
  · exact p26
  · exact p27
  · exact p28
  · exact p29
  · exact p30
  · exact p31

theorem shapeOf (s : Fin 8192) : shape s := by
  let k : Fin 32 := ⟨s.val/256,by omega⟩
  have h : (List.range 256).all (fun t => decide (shape (256*(s.val/256)+t))) = true := shapeGroup k
  have mem : s.val%256 ∈ List.range 256 := List.mem_range.mpr (by omega)
  have r := List.all_eq_true.mp h (s.val%256) mem
  change decide (shape (256*(s.val/256) + s.val%256)) = true at r
  rw [Nat.div_add_mod] at r
  exact of_decide_eq_true r

theorem singleton : ∀ (p : Fin 13) (i : Fin 11), gain (2^p.val) i ≤ 1 := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem common : ∀ (p q : Fin 13), p ≠ q → total (hits (gain (2^p.val)) (gain (2^q.val))) ≤ 1 := by
  decide +kernel
theorem massOne (a : Fin 8192) (ha : points a = 1) : ∀ i, gain a i ≤ 1 := by
  obtain ⟨p,hp⟩ := (shapeOf a).2 ha
  rw [hp]
  exact singleton p
theorem pairOne (a b : Fin 8192) (dist : a = b → a.val=0) (ha : points a = 1) (hb : points b = 1) :
    total (hits (gain a) (gain b)) ≤ 1 := by
  obtain ⟨p,hp⟩ := (shapeOf a).2 ha
  obtain ⟨q,hq⟩ := (shapeOf b).2 hb
  have pq : p ≠ q := by
    rintro rfl
    have eq : a=b := Fin.ext (hp.trans hq.symm)
    have zz := dist eq
    rw [zz] at ha
    have z : points 0 = 0 := by decide +kernel
    omega
  rw [hp,hq]
  exact common p q pq

/-- The three disjoint nonzero classes describe the helper deviations on the
thirteen singleton point assignments. The cost pays for the union of the two
input cones, and for each cone separately. -/
theorem boardPrice (a b c : Fin 8192) (cost : Nat)
    (ab : a=b → a.val=0) (ac : a=c → a.val=0) (bc : b=c → b.val=0)
    (left : points a + points c ≤ cost+1) (right : points b + points c ≤ cost+1)
    (unionCost : points a + points b + points c ≤ cost+2)
    (joined : 0 < points c → points a + points b + points c ≤ cost+1) :
    total (fun i => earn (gain a i) (gain b i) (gain c i)) ≤ cost := by
  apply mixed (gain a) (gain b) (gain c) (points a) (points b) (points c) cost
  · rw [totalGain]
    exact check a a.isLt
  · rw [totalGain]
    exact check b b.isLt
  · rw [totalGain]
    exact check c c.isLt
  · exact massOne a
  · exact massOne b
  · exact massOne c
  · exact pairOne a b ab
  · exact pairOne a c ac
  · exact pairOne b c bc
  · intro cz
    have h := (shapeOf c).1 cz
    rw [h]
    decide +kernel
  · exact left
  · exact right
  · exact unionCost
  · exact joined

theorem fiftyFour (a b c : Fin 8192) (localCost : Fin 11 → Nat) (shared gates : Nat)
    (bank : total (fun i => earn (gain a i) (gain b i) (gain c i)) ≤ shared)
    (leaf : ∀ i, 3 ≤ localCost i + earn (gain a i) (gain b i) (gain c i))
    (layout : 21 + total localCost + shared ≤ gates) : 54 ≤ gates := by
  have h := monotoneTotal leaf
  rw [addTotal] at h
  have k : total (fun _ : Fin 11 => 3) = 33 := by decide +kernel
  rw [k] at h
  omega
end PEqualNP.Outside.Joined9829
