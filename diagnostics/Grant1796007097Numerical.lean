import PEqualNP.Defs
namespace Plane17147.Numerical
def bitCount : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => x%2 + bitCount k (x/2)
def lut : Nat := (((((((((((((((((((0 <<< 56 ||| 0x8776) <<< 56 ||| 0x76657665655476) <<< 56 ||| 0x65655465545443) <<< 56 ||| 0x76656554655454) <<< 56 ||| 0x43655454435443) <<< 56 ||| 0x43327665655465) <<< 56 ||| 0x54544365545443) <<< 56 ||| 0x54434332655454) <<< 56 ||| 0x43544343325443) <<< 56 ||| 0x43324332322176) <<< 56 ||| 0x65655465545443) <<< 56 ||| 0x65545443544343) <<< 56 ||| 0x32655454435443) <<< 56 ||| 0x43325443433243) <<< 56 ||| 0x32322165545443) <<< 56 ||| 0x54434332544343) <<< 56 ||| 0x32433232215443) <<< 56 ||| 0x43324332322143) <<< 56 ||| 0x32322132212110)
def byteCount (x : Nat) := (lut >>> (4*(x%256))) % 16
def blockCount : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x => byteCount x + blockCount k (x/256)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem byte_correct : ∀ x : Fin 256, byteCount x=bitCount 8 x := by decide +kernel

def raw (i : Nat) : Nat := match i with
  | 0 => ((0 <<< 56 ||| 0xffff) <<< 56 ||| 0xffffffffffffff)
  | 1 => (((0 <<< 56 ||| 0x3fff) <<< 56 ||| 0xffffffffff0000) <<< 56 ||| 0x3ffff)
  | 2 => (((0 <<< 56 ||| 0x3fffffffffc000) <<< 56 ||| 0x3fff0000) <<< 56 ||| 0xfffc000f)
  | 3 => ((((0 <<< 56 ||| 0xffffff) <<< 56 ||| 0xc0000000ffc000) <<< 56 ||| 0xfffc00f0000) <<< 56 ||| 0x3fff003c0000)
  | 4 => ((((0 <<< 56 ||| 0x7ffff00001f) <<< 56 ||| 0xc00007ff01c000) <<< 56 ||| 0x3ff003c0000000) <<< 56 ||| 0x1fc00701c400f0)
  | 5 => ((((0 <<< 56 ||| 0x7ff8007f000fe1) <<< 56 ||| 0xc003f80f000003) <<< 56 ||| 0xc0701c4070000f) <<< 56 ||| 0xe000780e000701)
  | 6 => (((((0 <<< 56 ||| 0x7f) <<< 56 ||| 0x80f80f8701f0e0) <<< 56 ||| 0x3c183106007c) <<< 56 ||| 0x380e0018100f0) <<< 56 ||| 0x60c18802481812)
  | 7 => (((((0 <<< 56 ||| 0x183) <<< 56 ||| 0x9f39f380061326) <<< 56 ||| 0x1c0e1c0084184) <<< 56 ||| 0xcc802482123f30) <<< 56 ||| 0x68030106804)
  | 8 => (((((0 <<< 56 ||| 0x2bd) <<< 56 ||| 0xe7021498186c00) <<< 56 ||| 0x464f2052129e80) <<< 56 ||| 0x1403010e044353) <<< 56 ||| 0x8149110001a020)
  | 9 => (((((0 <<< 56 ||| 0x1cc) <<< 56 ||| 0x94068016fa54a) <<< 56 ||| 0x9a0102047127b9) <<< 56 ||| 0x6910003420ddc4) <<< 56 ||| 0xa68000c4800000)
  | 10 => (((((0 <<< 56 ||| 0x316) <<< 56 ||| 0x300fad2aa08099) <<< 56 ||| 0x2f964800a43b4e) <<< 56 ||| 0x800c4800006401) <<< 56 ||| 0xb10225822c100)
  | 11 => (((((0 <<< 56 ||| 0x360) <<< 56 ||| 0xfad48264f35014) <<< 56 ||| 0x3ce804a0002813) <<< 56 ||| 0x2258218808a0e) <<< 56 ||| 0x102a04a1010248)
  | 12 => (((((0 <<< 56 ||| 0x2fb) <<< 56 ||| 0x44a75050dc0a00) <<< 56 ||| 0x31309708c81460) <<< 56 ||| 0x304a102148b0a8) <<< 56 ||| 0x5c344000021480)
  | 13 => (((((0 <<< 56 ||| 0x233) <<< 56 ||| 0xf6bf97fe000000) <<< 56 ||| 0x25fefdfb000000) <<< 56 ||| 0x0) <<< 56 ||| 0x0)
  | 14 => (((((0 <<< 56 ||| 0xe9) <<< 56 ||| 0xcff000005f7f60) <<< 56 ||| 0x0) <<< 56 ||| 0x9bfe) <<< 56 ||| 0xe02fd800000000)
  | 15 => (((((0 <<< 56 ||| 0x9f) <<< 56 ||| 0x37d80000000) <<< 56 ||| 0x17ec) <<< 56 ||| 0x3d8000000075f0) <<< 56 ||| 0xfc0000002f8b0)
  | 16 => (((((0 <<< 56 ||| 0x100) <<< 56 ||| 0x3b000000000000) <<< 56 ||| 0xec36000002b83) <<< 56 ||| 0xc000001e304f07) <<< 56 ||| 0x800000fc01e30d)
  | 17 => (((((0 <<< 56 ||| 0x27c) <<< 56 ||| 0xf9e000) <<< 56 ||| 0x3e3c0000f63e78) <<< 56 ||| 0xfc03d8d0000) <<< 56 ||| 0x0)
  | 18 => (((((0 <<< 56 ||| 0x100) <<< 56 ||| 0x5e000e6001e) <<< 56 ||| 0x39800780e94000) <<< 56 ||| 0xbc00) <<< 56 ||| 0x1e3606f1b40000)
  | 19 => (((((0 <<< 56 ||| 0x200) <<< 56 ||| 0x60060078900811) <<< 56 ||| 0x40000000001802) <<< 56 ||| 0x106f1b4000000b) <<< 56 ||| 0x193877000387e0)
  | 20 => (((((0 <<< 56 ||| 0x40) <<< 56 ||| 0xc00045000000) <<< 56 ||| 0x1020162d000031) <<< 56 ||| 0x23700031e0808c) <<< 56 ||| 0x74800087c016db)
  | 21 => (((((0 <<< 56 ||| 0x2) <<< 56 ||| 0x2800000002a0) <<< 56 ||| 0x110d8008c0044) <<< 56 ||| 0x80087c015b2020) <<< 56 ||| 0x4014e81a3a5d07)
  | 22 => ((((0 <<< 56 ||| 0x80000280005004) <<< 56 ||| 0x4800f002c000) <<< 56 ||| 0x681a38a870210) <<< 56 ||| 0x4b85215d287e)
  | 23 => (((((0 <<< 56 ||| 0x80) <<< 56 ||| 0x50050100c0f02) <<< 56 ||| 0xc001a34e59c480) <<< 56 ||| 0x7c5215e67e0000) <<< 56 ||| 0x0)
  | 24 => (((((0 <<< 56 ||| 0x4) <<< 56 ||| 0xc0b00a4c9) <<< 56 ||| 0xc2070817378000) <<< 56 ||| 0x4041) <<< 56 ||| 0xa3c13b4eec0000)
  | 25 => (((((0 <<< 56 ||| 0x100) <<< 56 ||| 0x1858ab272391ff) <<< 56 ||| 0x8000000000211f) <<< 56 ||| 0xcbb4eec0000000) <<< 56 ||| 0x0)
  | _ => 0
def row (i : Nat) : Nat := match i with
  | 0 => 3211303
  | 1 => 7340103
  | 2 => 6357127
  | 3 => 5310471
  | 4 => 5275731
  | 5 => 4751635
  | 6 => 5769235
  | 7 => 1609747
  | 8 => 2688035
  | 9 => 1640483
  | 10 => 3674147
  | 11 => 6324419
  | 12 => 3182659
  | 13 => 4292995
  | 14 => 2196611
  | 15 => 623875
  | 16 => 4786435
  | 17 => 2659331
  | 18 => 21233693
  | 19 => 23068749
  | 20 => 6553741
  | 21 => 19137549
  | 22 => 22020181
  | 23 => 18088469
  | 24 => 5507093
  | 25 => 19923045
  | 26 => 17891877
  | 27 => 18940965
  | 28 => 2425989
  | 29 => 4524165
  | 30 => 17106437
  | 31 => 1378821
  | 32 => 21496089
  | 33 => 17564697
  | 34 => 4982809
  | 35 => 18890857
  | 36 => 17318185
  | 37 => 19399721
  | 38 => 2641961
  | 39 => 6308041
  | 40 => 20988233
  | 41 => 4475017
  | 42 => 2379913
  | 43 => 4737289
  | 44 => 2888713
  | 45 => 808969
  | 46 => 21004625
  | 47 => 17859153
  | 48 => 17335569
  | 49 => 17073681
  | 50 => 1348113
  | 51 => 824337
  | 52 => 1841169
  | 53 => 17842785
  | 54 => 3166305
  | 55 => 16859937
  | 56 => 17368353
  | 57 => 608545
  | 58 => 1133089
  | 59 => 1595425
  | 60 => 4243905
  | 61 => 2150593
  | 62 => 16827201
  | 63 => 1102401
  | 64 => 115585
  | 65 => 4278657
  | 66 => 362113
  | 67 => 346753
  | 68 => 316033
  | 69 => 2397313
  | 70 => 16877313
  | 71 => 1333761
  | 72 => 6422606
  | 73 => 14680206
  | 74 => 12714254
  | 75 => 10620942
  | 76 => 10551462
  | 77 => 9503270
  | 78 => 11538470
  | 79 => 5376070
  | 80 => 3280966
  | 81 => 12648838
  | 82 => 8585990
  | 83 => 4393222
  | 84 => 1247750
  | 85 => 9572870
  | 86 => 42467386
  | 87 => 46137498
  | 88 => 13107482
  | 89 => 38275098
  | 90 => 44040362
  | 91 => 36176938
  | 92 => 11014186
  | 93 => 39846090
  | 94 => 35783754
  | 95 => 37881930
  | 96 => 4851978
  | 97 => 9048330
  | 98 => 34212874
  | 99 => 2757642
  | 100 => 42992178
  | 101 => 35129394
  | 102 => 9965618
  | 103 => 37781714
  | 104 => 34636370
  | 105 => 38799442
  | 106 => 12616082
  | 107 => 41976466
  | 108 => 8950034
  | 109 => 9474578
  | 110 => 42009250
  | 111 => 35718306
  | 112 => 34671138
  | 113 => 34147362
  | 114 => 35685570
  | 115 => 33719874
  | 116 => 34736706
  | 117 => 1217090
  | 118 => 2266178
  | 119 => 8487810
  | 120 => 33654402
  | 121 => 231170
  | 122 => 8557314
  | 123 => 724226
  | 124 => 693506
  | 125 => 33754626
  | 126 => 12845212
  | 127 => 29360412
  | 128 => 25428508
  | 129 => 21102924
  | 130 => 19006540
  | 131 => 10752140
  | 132 => 25297676
  | 133 => 17171980
  | 134 => 8786444
  | 135 => 2495500
  | 136 => 17834100
  | 137 => 25174324
  | 138 => 26214964
  | 139 => 9449524
  | 140 => 20980052
  | 141 => 5253204
  | 142 => 12591508
  | 143 => 4466836
  | 144 => 8663188
  | 145 => 9703956
  | 146 => 1325076
  | 147 => 18883684
  | 148 => 3158116
  | 149 => 8462756
  | 150 => 2172068
  | 151 => 10498212
  | 152 => 25232164
  | 153 => 16852260
  | 154 => 16917828
  | 155 => 4335940
  | 156 => 2241604
  | 157 => 1194052
  | 158 => 4270468
  | 159 => 339076
  | 160 => 2372740
  | 161 => 16975620
  | 162 => 208132
  | 163 => 462340
  | 164 => 1448452
  | 165 => 408580
  | 166 => 25690424
  | 167 => 58720824
  | 168 => 50857016
  | 169 => 42205848
  | 170 => 38013080
  | 171 => 50595352
  | 172 => 34343960
  | 173 => 35668200
  | 174 => 50348648
  | 175 => 52429928
  | 176 => 41960104
  | 177 => 10506408
  | 178 => 25183016
  | 179 => 8933672
  | 180 => 37767368
  | 181 => 16925512
  | 182 => 4344136
  | 183 => 50464328
  | 184 => 33704520
  | 185 => 33835656
  | 186 => 8671880
  | 187 => 8540936
  | 188 => 678152
  | 189 => 33951240
  | 190 => 416264
  | 191 => 924680
  | 192 => 51380848
  | 193 => 50340976
  | 194 => 34613360
  | 195 => 17311024
  | 196 => 8925488
  | 197 => 34090032
  | 198 => 1587248
  | 199 => 4235728
  | 200 => 33596624
  | 201 => 37759184
  | 202 => 16819536
  | 203 => 50366032
  | 204 => 8434064
  | 205 => 33851024
  | 206 => 8688272
  | 207 => 33827984
  | 208 => 308368
  | 209 => 570640
  | 210 => 801808
  | 211 => 35661024
  | 212 => 33581280
  | 213 => 2126048
  | 214 => 34622048
  | 215 => 1079392
  | 216 => 8471456
  | 217 => 92576
  | 218 => 8417696
  | 219 => 33639072
  | 220 => 33631392
  | 221 => 601376
  | 222 => 555296
  | 223 => 4221376
  | 224 => 61888
  | 225 => 2143424
  | 226 => 16942912
  | 227 => 185152
  | 228 => 177472
  | 229 => 162112
  | 230 => 1202752
  | 231 => 8442752
  | 232 => 33885824
  | 233 => 670976
  | _ => 0
def all (m : Nat) (p : Nat → Bool) := (List.range m).all p
def validPin (j i : Nat) : Bool := (raw j).testBit i == (row i).testBit j
def shapes (a : Nat) : Bool :=
 let k₁ := blockCount 30 (raw a)
 k₁ ≤ 72 && all (25-a) (fun jb =>
  let b := a+1+jb
  let two := raw a ||| raw b
  let k₂ := blockCount 30 two
  (k₂ == 99 || k₂ == 102 || k₂ == 126) && all (25-b) (fun jc =>
   let c := b+1+jc
   let three := two ||| raw c
   129 ≤ blockCount 30 three && all (25-c) (fun jd =>
    let d := c+1+jd
    blockCount 30 (three ||| raw d) ≤ 216)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin0 : all 234 (validPin 0) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin1 : all 234 (validPin 1) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin2 : all 234 (validPin 2) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin3 : all 234 (validPin 3) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin4 : all 234 (validPin 4) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin5 : all 234 (validPin 5) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin6 : all 234 (validPin 6) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin7 : all 234 (validPin 7) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin8 : all 234 (validPin 8) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin9 : all 234 (validPin 9) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin10 : all 234 (validPin 10) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin11 : all 234 (validPin 11) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin12 : all 234 (validPin 12) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin13 : all 234 (validPin 13) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin14 : all 234 (validPin 14) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin15 : all 234 (validPin 15) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin16 : all 234 (validPin 16) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin17 : all 234 (validPin 17) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin18 : all 234 (validPin 18) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin19 : all 234 (validPin 19) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin20 : all 234 (validPin 20) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin21 : all 234 (validPin 21) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin22 : all 234 (validPin 22) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin23 : all 234 (validPin 23) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin24 : all 234 (validPin 24) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pin25 : all 234 (validPin 25) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone0 : shapes 0 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone1 : shapes 1 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone2 : shapes 2 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone3 : shapes 3 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone4 : shapes 4 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone5 : shapes 5 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone6 : shapes 6 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone7 : shapes 7 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone8 : shapes 8 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone9 : shapes 9 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone10 : shapes 10 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone11 : shapes 11 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone12 : shapes 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone13 : shapes 13 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone14 : shapes 14 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone15 : shapes 15 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone16 : shapes 16 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone17 : shapes 17 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone18 : shapes 18 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone19 : shapes 19 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone20 : shapes 20 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone21 : shapes 21 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone22 : shapes 22 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone23 : shapes 23 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone24 : shapes 24 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cone25 : shapes 25 = true := by decide +kernel
end Plane17147.Numerical
