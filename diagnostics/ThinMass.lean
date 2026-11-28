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
