import PEqualNP.Defs
-- Oval catalogue classification extracted from the pinned PEqualNP.Outside.L_meta_77450.
-- Source Git blob 2824069e7588cd9791a874afb4d8cffd03b93091.
namespace PEqualNP.Outside.L_meta_9341.PinnedOvalCatalog
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def matRows : List ℕ := [1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480]

def bit (i j : Fin 21) : Bool := (matRows.getD i.val 0).testBit j.val

def pow2 (b : Nat) : Nat := Nat.shiftLeft 1 b

def ovalRC (h : Nat) : List Nat × List Nat := if h < 168 then if h<84 then if h<42 then if h<21 then if h<10 then if h<5 then if h<2 then if h<1 then ([0,3,4,6,8,10],[1,12,14,16,18,19]) else ([1,4,5,7,9,11],[2,13,15,17,19,20]) else if h<3 then ([0,2,3,4,5,12],[6,13,14,15,16,18]) else if h<4 then ([2,5,6,8,10,12],[0,3,14,16,18,20]) else ([1,3,4,5,6,13],[7,14,15,16,17,19]) else if h<7 then if h<6 then ([0,1,5,8,10,13],[2,3,11,14,16,19]) else ([3,6,7,9,11,13],[0,1,4,15,17,19]) else if h<8 then ([0,1,2,6,12,13],[3,4,10,14,15,16]) else if h<9 then ([2,4,5,6,7,14],[8,15,16,17,18,20]) else ([1,2,6,9,11,14],[3,4,12,15,17,20]) else if h<15 then if h<12 then if h<11 then ([0,3,6,7,12,14],[1,4,9,15,16,18]) else ([4,7,8,10,12,14],[1,2,5,16,18,20]) else if h<13 then ([1,2,3,7,13,14],[4,5,11,15,16,17]) else if h<14 then ([0,9,11,12,13,14],[1,2,3,4,6,15]) else ([3,5,6,7,8,15],[0,9,16,17,18,19]) else if h<18 then if h<16 then ([0,4,5,7,10,15],[2,8,13,16,18,19]) else if h<17 then ([0,1,9,10,11,15],[2,3,4,12,13,19]) else ([2,3,7,10,12,15],[0,4,5,13,16,18]) else if h<19 then ([1,4,7,8,13,15],[2,5,10,16,17,19]) else if h<20 then ([5,8,9,11,13,15],[0,2,3,6,17,19]) else ([2,3,4,8,14,15],[5,6,12,16,17,18]) else if h<31 then if h<26 then if h<23 then if h<22 then ([0,2,6,10,14,15],[3,4,8,12,16,18]) else ([0,5,8,12,14,15],[2,3,6,9,16,18]) else if h<24 then ([1,10,12,13,14,15],[2,3,4,5,7,16]) else if h<25 then ([4,6,7,8,9,16],[1,10,17,18,19,20]) else ([0,3,7,9,10,16],[1,4,11,13,18,19]) else if h<28 then if h<27 then ([1,5,6,8,11,16],[3,9,14,17,19,20]) else ([1,2,10,11,12,16],[3,4,5,13,14,20]) else if h<29 then ([3,4,8,11,13,16],[1,5,6,14,17,19]) else if h<30 then ([0,6,10,11,13,16],[1,3,4,8,14,19]) else ([2,5,8,9,14,16],[3,6,11,17,18,20]) else if h<36 then if h<33 then if h<32 then ([6,9,10,12,14,16],[1,3,4,7,18,20]) else ([3,4,5,9,15,16],[6,7,13,17,18,19]) else if h<34 then ([1,3,7,11,15,16],[4,5,9,13,17,19]) else if h<35 then ([0,2,9,12,15,16],[3,4,6,10,13,18]) else ([1,6,9,13,15,16],[3,4,7,10,17,19]) else if h<39 then if h<37 then ([2,11,13,14,15,16],[3,4,5,6,8,17]) else if h<38 then ([5,7,8,9,10,17],[0,2,11,18,19,20]) else ([0,1,3,6,11,17],[4,9,12,14,15,19]) else if h<40 then ([1,4,8,10,11,17],[2,5,12,14,19,20]) else if h<41 then ([2,6,7,9,12,17],[0,4,10,15,18,20]) else ([0,1,7,9,13,17],[2,4,10,11,15,19]) else if h<63 then if h<52 then if h<47 then if h<44 then if h<43 then ([0,4,5,11,13,17],[2,6,8,14,15,19]) else ([2,3,11,12,13,17],[0,4,5,6,14,15]) else if h<45 then ([0,2,3,9,14,17],[4,6,11,12,15,18]) else if h<46 then ([4,5,9,12,14,17],[2,6,7,15,18,20]) else ([1,7,11,12,14,17],[2,4,5,9,15,20]) else if h<49 then if h<48 then ([0,4,8,9,15,17],[2,6,10,12,18,19]) else ([3,6,9,10,15,17],[0,4,7,12,18,19]) else if h<50 then ([7,10,11,13,15,17],[0,2,4,5,8,19]) else if h<51 then ([0,3,5,8,16,17],[6,9,11,14,18,19]) else ([4,5,6,10,16,17],[7,8,14,18,19,20]) else if h<57 then if h<54 then if h<53 then ([2,4,8,12,16,17],[5,6,10,14,18,20]) else ([1,3,10,13,16,17],[4,5,7,11,14,19]) else if h<55 then ([2,7,10,14,16,17],[4,5,8,11,18,20]) else if h<56 then ([0,6,7,15,16,17],[4,8,9,10,18,19]) else ([3,12,14,15,16,17],[4,5,6,7,9,18]) else if h<60 then if h<58 then ([0,1,3,5,7,18],[9,11,13,15,16,19]) else if h<59 then ([0,3,4,9,11,18],[1,6,12,13,15,19]) else ([6,8,9,10,11,18],[0,1,3,12,19,20]) else if h<61 then ([1,2,4,7,12,18],[5,10,13,15,16,20]) else if h<62 then ([2,5,9,11,12,18],[0,3,6,13,15,20]) else ([0,4,6,7,13,18],[1,8,10,15,16,19]) else if h<73 then if h<68 then if h<65 then if h<64 then ([3,7,8,10,13,18],[0,1,5,11,16,19]) else ([1,2,8,10,14,18],[3,5,11,12,16,20]) else if h<66 then ([1,5,6,12,14,18],[3,7,9,15,16,20]) else if h<67 then ([0,2,5,13,14,18],[3,6,8,11,15,16]) else ([3,4,12,13,14,18],[1,5,6,7,15,16]) else if h<70 then if h<69 then ([0,1,6,8,15,18],[3,9,10,12,16,19]) else ([1,3,4,10,15,18],[5,7,12,13,16,19]) else if h<71 then ([5,6,10,13,15,18],[0,3,7,8,16,19]) else if h<72 then ([2,8,12,13,15,18],[0,3,5,6,10,16]) else ([1,5,9,10,16,18],[3,7,11,13,19,20]) else if h<78 then if h<75 then if h<74 then ([4,7,10,11,16,18],[1,5,8,13,19,20]) else ([0,8,9,13,16,18],[1,3,6,10,11,19]) else if h<76 then ([8,11,12,14,16,18],[1,3,5,6,9,20]) else if h<77 then ([0,5,11,15,16,18],[3,6,8,9,13,19]) else ([1,4,6,9,17,18],[7,10,12,15,19,20]) else if h<81 then if h<79 then ([5,6,7,11,17,18],[0,8,9,15,19,20]) else if h<80 then ([3,5,9,13,17,18],[0,6,7,11,15,19]) else ([2,4,11,14,17,18],[5,6,8,12,15,20]) else if h<82 then ([3,8,11,15,17,18],[0,5,6,9,12,19]) else if h<83 then ([1,7,8,16,17,18],[5,9,10,11,19,20]) else ([4,13,15,16,17,18],[5,6,7,8,10,19]) else if h<126 then if h<105 then if h<94 then if h<89 then if h<86 then if h<85 then ([1,2,4,6,8,19],[10,12,14,16,17,20]) else ([0,1,2,3,10,19],[4,11,12,13,14,16]) else if h<87 then ([1,4,5,10,12,19],[2,7,13,14,16,20]) else if h<88 then ([7,9,10,11,12,19],[0,1,2,4,13,20]) else ([2,3,5,8,13,19],[0,6,11,14,16,17]) else if h<91 then if h<90 then ([0,4,8,12,13,19],[1,2,6,10,14,16]) else ([3,6,10,12,13,19],[0,1,4,7,14,16]) else if h<92 then ([1,5,7,8,14,19],[2,9,11,16,17,20]) else if h<93 then ([4,8,9,11,14,19],[1,2,6,12,17,20]) else ([0,7,10,13,14,19],[1,2,4,8,11,16]) else if h<99 then if h<96 then if h<95 then ([2,3,9,11,15,19],[0,4,6,12,13,17]) else ([0,1,7,12,15,19],[2,4,9,10,13,16]) else if h<97 then ([2,6,7,13,15,19],[0,4,8,10,16,17]) else if h<98 then ([1,3,6,14,15,19],[4,7,9,12,16,17]) else ([4,5,13,14,15,19],[2,6,7,8,16,17]) else if h<102 then if h<100 then ([1,2,7,9,16,19],[4,10,11,13,17,20]) else if h<101 then ([2,4,5,11,16,19],[6,8,13,14,17,20]) else ([0,3,11,12,16,19],[1,4,6,9,13,14]) else if h<103 then ([6,7,11,14,16,19],[1,4,8,9,17,20]) else if h<104 then ([3,9,13,14,16,19],[1,4,6,7,11,17]) else ([2,6,10,11,17,19],[0,4,8,12,14,20]) else if h<115 then if h<110 then if h<107 then if h<106 then ([5,8,11,12,17,19],[0,2,6,9,14,20]) else ([1,9,10,14,17,19],[2,4,7,11,12,20]) else if h<108 then ([9,12,13,15,17,19],[0,2,4,6,7,10]) else if h<109 then ([0,11,14,15,17,19],[2,4,6,8,9,12]) else ([1,6,12,16,17,19],[4,7,9,10,14,20]) else if h<112 then if h<111 then ([0,2,13,16,17,19],[4,6,8,10,11,14]) else ([2,5,7,10,18,19],[0,8,11,13,16,20]) else if h<113 then ([6,7,8,12,18,19],[0,1,9,10,16,20]) else if h<114 then ([0,3,8,14,18,19],[1,6,9,11,12,16]) else ([4,6,10,14,18,19],[1,7,8,12,16,20]) else if h<120 then if h<117 then if h<116 then ([0,2,4,15,18,19],[6,8,10,12,13,16]) else ([3,5,12,15,18,19],[0,6,7,9,13,16]) else if h<118 then ([4,9,12,16,18,19],[1,6,7,10,13,20]) else if h<119 then ([2,8,9,17,18,19],[0,6,10,11,12,20]) else ([5,14,16,17,18,19],[6,7,8,9,11,20]) else if h<123 then if h<121 then ([2,3,5,7,9,20],[0,11,13,15,17,18]) else if h<122 then ([1,2,3,4,11,20],[5,12,13,14,15,17]) else ([0,4,7,9,12,20],[1,2,10,13,15,18]) else if h<124 then ([0,1,5,11,12,20],[2,3,9,13,14,15]) else if h<125 then ([2,5,6,11,13,20],[0,3,8,14,15,17]) else ([8,10,11,12,13,20],[0,1,2,3,5,14]) else if h<147 then if h<136 then if h<131 then if h<128 then if h<127 then ([3,4,6,9,14,20],[1,7,12,15,17,18]) else ([0,8,9,10,14,20],[1,2,3,11,12,18]) else if h<129 then ([1,5,9,13,14,20],[2,3,7,11,15,17]) else if h<130 then ([4,7,11,13,14,20],[1,2,5,8,15,17]) else ([2,6,8,9,15,20],[0,3,10,12,17,18]) else if h<133 then if h<132 then ([5,9,10,12,15,20],[0,2,3,7,13,18]) else ([1,8,11,14,15,20],[2,3,5,9,12,17]) else if h<134 then ([0,2,5,10,16,20],[3,8,11,13,14,18]) else if h<135 then ([0,6,8,12,16,20],[1,3,9,10,14,18]) else ([3,4,10,12,16,20],[1,5,7,13,14,18]) else if h<141 then if h<138 then if h<137 then ([1,2,8,13,16,20],[3,5,10,11,14,17]) else ([3,7,8,14,16,20],[1,5,9,11,17,18]) else if h<139 then ([2,4,7,15,16,20],[5,8,10,13,17,18]) else if h<140 then ([5,6,14,15,16,20],[3,7,8,9,17,18]) else ([0,2,4,6,17,20],[8,10,12,14,15,18]) else if h<144 then if h<142 then ([2,3,8,10,17,20],[0,5,11,12,14,18]) else if h<143 then ([3,5,6,12,17,20],[0,7,9,14,15,18]) else ([1,4,12,13,17,20],[2,5,7,10,14,15]) else if h<145 then ([0,5,7,14,17,20],[2,8,9,11,15,18]) else if h<146 then ([7,8,12,15,17,20],[0,2,5,9,10,18]) else ([4,10,14,15,17,20],[2,5,7,8,12,18]) else if h<157 then if h<152 then if h<149 then if h<148 then ([0,1,2,9,18,20],[3,10,11,12,13,15]) else ([3,7,11,12,18,20],[0,1,5,9,13,15]) else if h<150 then ([6,9,12,13,18,20],[0,1,3,7,10,15]) else if h<151 then ([0,6,11,14,18,20],[1,3,8,9,12,15]) else ([2,10,11,15,18,20],[0,3,5,8,12,13]) else if h<154 then if h<153 then ([10,13,14,16,18,20],[1,3,5,7,8,11]) else ([1,12,15,16,18,20],[3,5,7,9,10,13]) else if h<155 then ([2,7,13,17,18,20],[0,5,8,10,11,15]) else if h<156 then ([1,3,14,17,18,20],[5,7,9,11,12,15]) else ([3,6,8,11,19,20],[0,1,9,12,14,17]) else if h<162 then if h<159 then if h<158 then ([0,4,10,11,19,20],[1,2,8,12,13,14]) else ([7,8,9,13,19,20],[0,1,2,10,11,17]) else if h<160 then ([1,4,9,15,19,20],[2,7,10,12,13,17]) else if h<161 then ([5,7,11,15,19,20],[0,2,8,9,13,17]) else ([1,3,5,16,19,20],[7,9,11,13,14,17]) else if h<165 then if h<163 then ([4,6,13,16,19,20],[1,7,8,10,14,17]) else if h<164 then ([0,1,8,17,19,20],[2,9,10,11,12,14]) else ([5,10,13,17,19,20],[0,2,7,8,11,14]) else if h<166 then ([3,9,10,18,19,20],[0,1,7,11,12,13]) else if h<167 then ([0,7,16,18,19,20],[1,8,9,10,11,13]) else ([6,15,17,18,19,20],[0,7,8,9,10,12]) else ([],[])

def ovalRows (h : Nat) : List Nat := (ovalRC h).1

def ovalCols (h : Nat) : List Nat := (ovalRC h).2

def ovalMask (h : Nat) : Nat := if h < 168 then if h<84 then if h<42 then if h<21 then if h<10 then if h<5 then if h<2 then if h<1 then 0x1aa00400559 else 0x35400800ab2 else if h<3 then 0xbc0800103d else if h<4 then 0x2a801201564 else 0x1781000207a else if h<7 then if h<6 then 0x12901802523 else 0x15002602ac8 else if h<8 then 0x3883003047 else if h<9 then 0x2f0200040f4 else 0x25203004a46 else if h<15 then if h<12 then if h<11 then 0xb0424050c9 else 0x2a004c05590 else if h<13 then 0x710600608e else if h<14 then 0x100bc07a01 else 0x1e0402081e8 else if h<18 then if h<16 then 0x1a4208084b1 else if h<17 then 0x10603808e03 else 0xa40620948c else if h<19 then 0x1608480a192 else if h<20 then 0x14009a0ab20 else 0xe20c00c11c else if h<31 then if h<26 then if h<23 then if h<22 then 0xa22300c445 else 0xa04980d121 else if h<24 then 0x201780f402 else if h<25 then 0x3c0804103d0 else 0x18502410689 else if h<28 then if h<27 then 0x34841010962 else 0x20c07011c06 else if h<29 then 0x1480c412918 else if h<30 then 0x10823412c41 else 0x2c109014324 else if h<36 then if h<33 then if h<32 then 0x28013415640 else 0x1c418018238 else if h<34 then 0x1444601888a else if h<35 then 0x848b019205 else 0x1409301a242 else if h<39 then if h<37 then 0x402f01e804 else if h<38 then 0x38100a207a0 else 0x11a4202084b else if h<40 then 0x30a04820d12 else if h<41 then 0x290822212c4 else 0x11182822283 else if h<63 then if h<52 then if h<47 then if h<44 then if h<43 then 0x11828822831 else 0x180e22380c else if h<45 then 0x930a02420d else if h<46 then 0x29018825230 else 0x21046825882 else if h<49 then if h<48 then 0x18288828311 else 0x18212228648 else if h<50 then 0x10026a2ac80 else if h<51 then 0x18948030129 else 0x38830030470 else if h<57 then if h<54 then if h<53 then 0x2888c031114 else 0x1091603240a else if h<55 then 0x28126034484 else if h<56 then 0x180e20380c1 else 0x805e03d008 else if h<60 then if h<58 then 0x135400400ab else if h<59 then 0x11608440a19 else 0x30201640f40 else if h<61 then 0x23484041096 else if h<62 then 0x21409241a24 else 0x130a04420d1 else if h<73 then if h<68 then if h<65 then if h<64 then 0x12104642588 else 0x22305044506 else if h<66 then 0x23051045062 else if h<67 then 0x3129046025 else 0x301c447018 else if h<70 then if h<69 then 0x122c1048143 else 0x1261404841a else if h<71 then 0x1203124a460 else if h<72 then 0x208d24b104 else 0x30511050622 else if h<78 then if h<75 then if h<74 then 0x30424450c90 else 0x10189452301 else if h<76 then 0x2004d455900 else if h<77 then 0x10469058821 else 0x31290060252 else if h<81 then if h<79 then 0x310602608e0 else if h<80 then 0x11118262228 else 0x2122c064814 else if h<82 then 0x1024c268908 else if h<83 then 0x301c4070182 else 0x100bc07a010 else if h<126 then if h<105 then if h<94 then if h<89 then if h<86 then if h<85 then 0x26a80080156 else 0x2f0208040f else if h<87 then 0x22c10881432 else if h<88 then 0x20402e81e80 else 0x690828212c else if h<91 then if h<90 then 0x2888c83111 else 0x2812683448 else if h<92 then 0x261408841a2 else if h<93 then 0x24208c84b10 else 0x2122c86481 else if h<99 then if h<96 then if h<95 then 0x460a288a0c else 0x24c2889083 else if h<97 then 0x60a228a0c4 else if h<98 then 0x625208c04a else 0x603888e030 else if h<102 then if h<100 then 0x24582090286 else if h<101 then 0x24c28090834 else 0xc4a491809 else if h<103 then 0x240624948c0 else if h<104 then 0x411a496208 else 0x20a222a0c44 else if h<115 then if h<110 then if h<107 then if h<106 then 0x20848aa1920 else 0x203128a4602 else if h<108 then 0x9aaab200 else if h<109 then 0x26a8ac801 else 0x208d20b1042 else if h<112 then if h<111 then 0x9aa0b2005 else 0x225202c04a4 else if h<113 then 0x220c06c11c0 else if h<114 then 0x23484c4109 else 0x222304c4450 else if h<120 then if h<117 then if h<116 then 0x26a80c8015 else 0x24582c9028 else if h<118 then 0x204984d1210 else if h<119 then 0x203882e0304 else 0x201780f4020 else if h<123 then if h<121 then 0xd5003002ac else if h<122 then 0x5e0410081e else 0x9480d01291 else if h<124 then 0x1c41901823 else if h<125 then 0x5821302864 else 0x805f03d00 else if h<147 then if h<136 then if h<131 then if h<128 then if h<127 then 0xd210504258 else 0x8301d04701 else if h<129 then 0x5111906222 else if h<130 then 0x5024d06890 else 0xc281308344 else if h<133 then if h<132 then 0x8411b09620 else 0x424590c902 else if h<134 then 0x8d21110425 else if h<135 then 0x88c1511141 else 0x8c14511418 else if h<141 then if h<138 then if h<137 then 0x4985112106 else 0xc144514188 else if h<139 then 0xc4a4118094 else if h<140 then 0xc07111c060 else 0x9aa0120055 else if h<144 then if h<142 then 0x8b0432050c else if h<143 then 0x9850321068 else 0x1894923012 else if h<145 then 0x91609240a1 else if h<146 then 0x80c4b29180 else 0x823492c410 else if h<157 then if h<152 then if h<149 then if h<148 then 0x1781140207 else 0x1444741888 else if h<150 then 0x1091743240 else if h<151 then 0x1261544841 else 0x625348c04 else if h<154 then if h<153 then 0x135556400 else 0x4d5159002 else if h<155 then 0x11a4362084 else if h<156 then 0x135416400a else 0x4a40780948 else if h<162 then if h<159 then if h<158 then 0xe20d80c11 else 0x4180f82380 else if h<160 then 0x4690988212 else if h<161 then 0x4460b888a0 else 0x4d5019002a else if h<165 then if h<163 then 0x48b0592050 else if h<164 then 0xbc09a0103 else 0x930ba2420 else if h<166 then 0x7107c0608 else if h<167 then 0x5e05d0081 else 0x2f03e8040 else 0

def ovalRMask (h : Nat) : Nat := ovalMask h % 0x200000

def ovalCMask (h : Nat) : Nat := ovalMask h / 0x200000

def zRowMask (i : Nat) : Nat := if i < 21 then if i<10 then if i<5 then if i<2 then if i<1 then 0xdff5e else 0x1bfebc else if i<3 then 0x17fd79 else if i<4 then 0xffaf3 else 0x1ff5e6 else if i<7 then if i<6 then 0x1febcd else 0x1fd79b else if i<8 then 0x1faf37 else if i<9 then 0x1f5e6f else 0x1ebcdf else if i<15 then if i<12 then if i<11 then 0x1d79bf else 0x1af37f else if i<13 then 0x15e6ff else if i<14 then 0xbcdff else 0x179bfe else if i<18 then if i<16 then 0xf37fd else if i<17 then 0x1e6ffa else 0x1cdff5 else if i<19 then 0x19bfeb else if i<20 then 0x137fd7 else 0x6ffaf else 0

def ovalOfCM (cm : Nat) : Nat := (if cm<0x80135 then (if cm<0x23051 then (if cm<0xc071 then (if cm<0x4d50 then (if cm<0x2f02 then (if cm<0x1354 then (if cm<0x9aa then 107 else 152) else (if cm<0x1781 then 108 else (if cm<0x26a8 then 167 else 153))) else (if cm<0x3883 then (if cm<0x3129 then 166 else 151) else (if cm<0x402f then 165 else (if cm<0x4985 then 125 else 164)))) else (if cm<0x848b then (if cm<0x6252 then (if cm<0x5e04 then 110 else 163) else (if cm<0x7106 then 101 else (if cm<0x805e then 157 else 13))) else (if cm<0x9aa0 then (if cm<0x8d21 then 149 else (if cm<0x930a then 154 else 150)) else (if cm<0xa223 then 155 else (if cm<0xbc08 then 148 else 147))))) else (if cm<0x14093 then (if cm<0x10916 then (if cm<0xe20c then (if cm<0xc4a4 then 43 else 143) else (if cm<0x100bc then 123 else (if cm<0x10469 then 23 else 71))) else (if cm<0x122c1 then (if cm<0x11a42 then 93 else 113) else (if cm<0x12614 then 116 else (if cm<0x13540 then 95 else 115)))) else (if cm<0x1c418 then (if cm<0x17810 then (if cm<0x14446 then 90 else 89) else (if cm<0x180e2 then 85 else (if cm<0x18948 then 67 else 66))) else (if cm<0x20c07 then (if cm<0x20178 then 7 else (if cm<0x208d2 then 36 else 103)) else (if cm<0x2122c then 158 else (if cm<0x22305 then 132 else 160)))))) else (if cm<0x4460a then (if cm<0x301c4 then (if cm<0x26a80 then (if cm<0x24582 then (if cm<0x23484 then 94 else 159) else (if cm<0x24c28 then 162 else (if cm<0x25203 then 136 else 156))) else (if cm<0x2888c then (if cm<0x28126 then 161 else 129) else (if cm<0x2c109 then 128 else (if cm<0x2f020 then 124 else 121)))) else (if cm<0x402f0 then (if cm<0x31290 then (if cm<0x30511 then 98 else 96) else (if cm<0x34841 then 97 else (if cm<0x38830 then 88 else 12))) else (if cm<0x4180e then (if cm<0x40625 then 56 else (if cm<0x411a4 then 145 else 146)) else (if cm<0x4208d then 127 else (if cm<0x42458 then 131 else 34))))) else (if cm<0x51118 then (if cm<0x49850 then (if cm<0x460a2 then (if cm<0x45821 then 134 else 141) else (if cm<0x46908 then 135 else (if cm<0x48b04 then 133 else 144))) else (if cm<0x4c281 then (if cm<0x4a406 then 44 else 122) else (if cm<0x4d500 then 142 else (if cm<0x5024c then 140 else 22)))) else (if cm<0x60a22 then (if cm<0x58212 then (if cm<0x52031 then 21 else 17) else (if cm<0x5e040 then 10 else (if cm<0x60388 then 2 else 139))) else (if cm<0x69082 then (if cm<0x61409 then 137 else (if cm<0x62520 then 130 else 138)) else (if cm<0x6a801 then 126 else (if cm<0x71060 then 120 else 20))))))) else (if cm<0x104245 then (if cm<0xa0498 then (if cm<0x8b042 then (if cm<0x8301c then (if cm<0x80c4a then (if cm<0x805e0 then 49 else 83) else (if cm<0x81261 then 74 else (if cm<0x82348 then 81 else 76))) else (if cm<0x848b0 then (if cm<0x8411a then 16 else 29) else (if cm<0x888c1 then 53 else (if cm<0x88c14 then 79 else 41)))) else (if cm<0x91608 then (if cm<0x8d210 then (if cm<0x8c144 then 58 else 42) else (if cm<0x90189 then 38 else (if cm<0x90823 then 70 else 63))) else (if cm<0x98502 then (if cm<0x930a0 then 68 else (if cm<0x9480c then 69 else 5)) else (if cm<0x9aa00 then 62 else (if cm<0xa004d then 57 else 19))))) else (if cm<0xc4a40 then (if cm<0xbc080 then (if cm<0xa4062 then (if cm<0xa2230 then 35 else 33) else (if cm<0xa8013 then 28 else (if cm<0xb0424 then 6 else 18))) else (if cm<0xc1091 then (if cm<0xc0710 then 4 else 55) else (if cm<0xc1444 then 48 else (if cm<0xc2812 then 47 else 25)))) else (if cm<0x10026a then (if cm<0xd5002 then (if cm<0xd2104 then 50 else 15) else (if cm<0xe20c0 then 0 else (if cm<0xf0201 then 32 else 14))) else (if cm<0x101c41 then (if cm<0x100bc0 then 75 else (if cm<0x101894 then 119 else 106)) else (if cm<0x102017 then 118 else (if cm<0x1024c2 then 87 else 117)))))) else (if cm<0x14009a then (if cm<0x112901 then (if cm<0x109160 then (if cm<0x105111 then (if cm<0x104690 then 105 else 109) else (if cm<0x106038 then 104 else (if cm<0x108234 then 27 else 46))) else (if cm<0x110603 then (if cm<0x10a049 then 80 else 61) else (if cm<0x111182 then 112 else (if cm<0x111828 then 114 else 64)))) else (if cm<0x121046 then (if cm<0x118288 then (if cm<0x116084 then 111 else 86) else (if cm<0x11a420 then 65 else (if cm<0x120312 then 60 else 102))) else (if cm<0x129018 then (if cm<0x122c10 then 92 else (if cm<0x126140 then 99 else 100)) else (if cm<0x130a04 then 9 else (if cm<0x135400 then 91 else 84))))) else (if cm<0x18100b then (if cm<0x150026 then (if cm<0x144460 then (if cm<0x140930 then 31 else 54) else (if cm<0x1480c4 then 52 else (if cm<0x148411 then 45 else 40))) else (if cm<0x160848 then (if cm<0x154009 then 11 else 3) else (if cm<0x178100 then 30 else (if cm<0x180e20 then 8 else 82)))) else (if cm<0x189480 then (if cm<0x182888 then (if cm<0x182122 then 59 else 73) else (if cm<0x185024 then 72 else (if cm<0x188301 then 39 else 78))) else (if cm<0x1c0805 then (if cm<0x1a4208 then 77 else (if cm<0x1aa004 then 26 else 1)) else (if cm<0x1c4180 then 37 else (if cm<0x1e0402 then 51 else 24))))))))

def hasRowN (h r : Nat) : Bool := (ovalRMask h / pow2 r) % 2 == 1

def hasColN (h c : Nat) : Bool := (ovalCMask h / pow2 c) % 2 == 1

def hasRow (h : Fin 168) (i : Fin 21) : Bool := hasRowN h.val i.val

def hasCol (h : Fin 168) (j : Fin 21) : Bool := hasColN h.val j.val

def ovalBox (h : Fin 168) : Finset (Fin 21) × Finset (Fin 21) :=
  (Finset.univ.filter (fun i => hasRow h i), Finset.univ.filter (fun j => hasCol h j))

def sumList (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f x + sumList f xs

def all21 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]

def walkBoxRows : List Nat → Nat → List Nat → List Nat → Bool
  | _, 0, rows, cols =>
    if cols.length < 6 then true
    else
      let h := ovalOfCM (sumList pow2 cols)
      (h < 168) && (ovalRows h == rows.reverse) && cols.all (fun c => (ovalCols h).contains c)
  | [], _ + 1, _, _ => true
  | idx :: rs, need + 1, rows, cols =>
    if cols.length < 6 || rs.length < need then true
    else
      walkBoxRows rs (need + 1) rows cols &&
      walkBoxRows rs need (idx :: rows) (cols.filter (fun c => (zRowMask idx / pow2 c) % 2 == 1))

theorem boxWalkOk : walkBoxRows all21 6 [] all21 = true := by decide +kernel

theorem all21_filter_A (A : Finset (Fin 21)) :
    (all21.filter (fun r => decide (∃ hr : r < 21,(⟨r,hr⟩ : Fin 21) ∈ A))).length = A.card ∧
    ∀ i : Fin 21,i.val ∈ all21.filter (fun r => decide (∃ hr : r < 21,(⟨r,hr⟩ : Fin 21) ∈ A)) ↔ i ∈ A := by
  have hnod : all21.Nodup := by decide
  have hall : ∀ i : Fin 21,i.val ∈ all21 := by decide
  let fL := all21.filter (fun r => decide (∃ hr : r < 21,(⟨r,hr⟩ : Fin 21) ∈ A))
  have hmem : ∀ i : Fin 21,i.val ∈ fL ↔ i ∈ A := by
    intro i; simp only [fL,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun ⟨_,_,hi⟩ => hi,fun hi => ⟨hall i,i.isLt,hi⟩⟩
  have hbij : fL.toFinset = A.image Fin.val := by
    ext r; simp only [List.mem_toFinset,Finset.mem_image]
    exact ⟨fun hr => by simp only [fL,List.mem_filter,decide_eq_true_eq] at hr; exact ⟨⟨r,hr.2.1⟩,hr.2.2,rfl⟩,
           fun ⟨i,hi,e⟩ => e ▸ (hmem i).mpr hi⟩
  have hlen : fL.length = fL.toFinset.card := (List.toFinset_card_of_nodup (hnod.filter _)).symm
  rw [hlen,hbij,Finset.card_image_of_injective _ Fin.val_injective]
  exact ⟨rfl,hmem⟩

theorem cols_len_ge_B (B : Finset (Fin 21)) (cols : List Nat) (hnd : cols.Nodup) (hsub : ∀ j ∈ B,j.val ∈ cols) :
    B.card ≤ cols.length := by
  have h1 : B.image Fin.val ⊆ cols.toFinset := fun c hc => by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc; exact List.mem_toFinset.mpr (hsub j hj)
  have h2 := Finset.card_le_card h1
  rw [Finset.card_image_of_injective _ Fin.val_injective,List.toFinset_card_of_nodup hnd] at h2
  exact h2

theorem in_rows : ∀ (h : Fin 168) (i : Fin 21), i.val ∈ ovalRows h.val ↔ hasRow h i = true := by decide +kernel
theorem in_cols : ∀ (h : Fin 168) (i : Fin 21), i.val ∈ ovalCols h.val ↔ hasCol h i = true := by decide +kernel
theorem col_size : ∀ (h : Fin 168), (ovalBox h).2.card = 6 := by decide +kernel
theorem zero_bit : ∀ i j : Fin 21, ((zRowMask i.val / pow2 j.val) % 2 == 1) = (!bit i j) := by decide +kernel

theorem walkBoxRows_sound (A B : Finset (Fin 21)) (hB : B.card = 6)
    (h0 : ∀ i ∈ A,∀ j ∈ B,bit i j = false) :
    ∀ (rs : List Nat) (need : Nat) (rows cols : List Nat),
      walkBoxRows rs need rows cols = true →
      cols.Nodup →
      (∀ j ∈ B,j.val ∈ cols) →
      (rs.filter (fun r => decide (∃ hr : r < 21,(⟨r,hr⟩ : Fin 21) ∈ A))).length = need →
      rows.reverse ++ rs.filter (fun r => decide (∃ hr : r < 21,(⟨r,hr⟩ : Fin 21) ∈ A)) =
        all21.filter (fun r => decide (∃ hr : r < 21,(⟨r,hr⟩ : Fin 21) ∈ A)) →
      ∃ h : Fin 168,A = (ovalBox h).1 ∧ B = (ovalBox h).2
  | rs,0,rows,cols,hw,hnd,hsub,hneed,hcat => by
    have hge : 6 ≤ cols.length := hB ▸ cols_len_ge_B B cols hnd hsub
    have hltF : ¬ (cols.length < 6) := by omega
    simp only [walkBoxRows,hltF,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hw
    obtain ⟨⟨hh,hrows⟩,hcols⟩ := hw
    have hrnil : rs.filter (fun r => decide (∃ hr : r < 21,(⟨r,hr⟩ : Fin 21) ∈ A)) = [] :=
      List.eq_nil_of_length_eq_zero hneed
    rw [hrnil,List.append_nil] at hcat
    let hf : Fin 168 := ⟨ovalOfCM (sumList pow2 cols),hh⟩
    refine ⟨hf,?_,?_⟩
    · ext i; simp only [ovalBox,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [← in_rows hf i,show ovalRows hf.val = rows.reverse from hrows,hcat]
      exact ((all21_filter_A A).2 i).symm
    · apply Finset.eq_of_subset_of_card_le
      · intro j hj
        have hmem : (ovalCols hf.val).contains j.val = true := List.all_eq_true.mp hcols j.val (hsub j hj)
        simp only [ovalBox,Finset.mem_filter,Finset.mem_univ,true_and]
        exact (in_cols hf j).mp (List.contains_iff_mem.mp hmem)
      · rw [hB,col_size hf]
  | [],_ + 1,_,_,_,_,_,hneed,_ => by simp at hneed
  | idx :: rs,need + 1,rows,cols,hw,hnd,hsub,hneed,hcat => by
    have hge : 6 ≤ cols.length := hB ▸ cols_len_ge_B B cols hnd hsub
    by_cases hmemA : ∃ hr : idx < 21,(⟨idx,hr⟩ : Fin 21) ∈ A
    · have hd : decide (∃ hr : idx < 21,(⟨idx,hr⟩ : Fin 21) ∈ A) = true := decide_eq_true hmemA
      simp only [List.filter_cons,hd,↓reduceIte,List.length_cons] at hneed hcat
      have hrs_len : need ≤ rs.length := by
        have := List.length_filter_le (fun r => decide (∃ hr : r < 21,(⟨r,hr⟩ : Fin 21) ∈ A)) rs; omega
      have hcond : (cols.length < 6 || rs.length < need) = false := by
        simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]; omega
      simp only [walkBoxRows,hcond,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at hw
      obtain ⟨hlt,hiA⟩ := hmemA
      apply walkBoxRows_sound A B hB h0 rs need (idx :: rows)
        (cols.filter (fun c => (zRowMask idx / pow2 c) % 2 == 1)) hw.2 (hnd.filter _)
      · intro j hj; rw [List.mem_filter]
        exact ⟨hsub j hj,by simpa [h0 ⟨idx,hlt⟩ hiA j hj] using zero_bit ⟨idx,hlt⟩ j⟩
      · omega
      · simpa [List.reverse_cons,List.append_assoc] using hcat
    · have hd : decide (∃ hr : idx < 21,(⟨idx,hr⟩ : Fin 21) ∈ A) = false := decide_eq_false hmemA
      simp only [List.filter_cons,hd,Bool.false_eq_true,↓reduceIte] at hneed hcat
      have hrs_len : need + 1 ≤ rs.length := by
        have := List.length_filter_le (fun r => decide (∃ hr : r < 21,(⟨r,hr⟩ : Fin 21) ∈ A)) rs; omega
      have hcond : (cols.length < 6 || rs.length < need) = false := by
        simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]; omega
      simp only [walkBoxRows,hcond,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at hw
      exact walkBoxRows_sound A B hB h0 rs (need + 1) rows cols hw.1 hnd hsub hneed hcat

theorem box_is_oval (A B : Finset (Fin 21)) (hA : A.card = 6) (hB : B.card = 6)
    (h0 : ∀ i ∈ A,∀ j ∈ B,bit i j = false) :
    ∃ h : Fin 168,(A,B) = ovalBox h := by
  have hnd : all21.Nodup := by decide
  have hall : ∀ j : Fin 21,j.val ∈ all21 := by decide
  obtain ⟨h,ha,hb⟩ := walkBoxRows_sound A B hB h0 all21 6 [] all21 boxWalkOk hnd
    (fun j _ => hall j) (by rw [(all21_filter_A A).1,hA]) (by simp)
  exact ⟨h,Prod.ext ha hb⟩
end PEqualNP.Outside.L_meta_9341.PinnedOvalCatalog
namespace PEqualNP.Outside.L_meta_9341.PencilOrbit
abbrev O := Fin 168
abbrev V := Fin 21
def ovalRows (k : Nat) : Nat := ((#[1369,2738,4157,5476,8314,9507,10952,12359,16628,19014,20681,21904,24718,31233,33256,33969,36355,38028,41362,43808,49436,50245,53537,62466,66512,67209,67938,72710,76056,76865,82724,87616,98872,100490,102917,107074,124932,133024,133195,134418,135876,139907,141361,145420,147981,152112,153730,164625,165448,175232,196905,197744,200980,205834,214148,229569,249864,262315,264729,266048,266390,268836,270545,271752,279814,282722,286757,290840,295235,295962,304224,307460,329250,330896,336641,350464,362529,393810,395488,401960,411668,428296,459138,499728,524630,525327,529458,532096,532780,536849,537672,541090,543504,550017,559628,561283,565444,573514,581680,590470,591924,595977,608448,614920,658500,661792,673282,700928,706561,725058,729093,787620,790976,803081,803920,819221,823336,856592,918276,999456,1049260,1050654,1053329,1054755,1058916,1064192,1065560,1066753,1073698,1075344,1082180,1087008,1100034,1115173,1118529,1119256,1122566,1130888,1147028,1163360,1179733,1180940,1183848,1191954,1196193,1216896,1229840,1311239,1317000,1323584,1329217,1346564,1401856,1413122,1450116,1458186,1575240,1575953,1581952,1606162,1607840,1638442,1646672,1704195,1713184,1836552,1900673,1998912] : Array Nat)[k]?.getD 0)
def ovalCols (k : Nat) : Nat := ((#[872450,1744900,385088,1392649,770176,608268,688147,115736,1540352,1216536,360978,1376294,231472,32862,983553,860420,536604,335921,721956,655437,462944,332056,328268,65724,1967106,796690,1720840,1073208,671842,540954,1443912,1310874,925888,664112,271448,656536,131448,1837061,578064,1593380,1344529,560148,573764,49265,301136,1343684,1081908,791620,790673,524597,805440,1851776,1328224,542896,1313072,788240,262896,633344,569410,1576971,1156128,1089609,623874,591907,1120296,1147528,100680,98530,595464,602272,590217,66665,1583240,1581346,527434,1049194,533320,1610880,1606401,559297,1085792,528993,1576480,525792,1266688,96272,1138820,1056791,215105,83014,82067,1247748,1183814,67862,143441,75284,197905,201360,197060,1190928,1204544,25170,1180434,133330,1069329,1065541,1054868,1237,4948,1066640,19792,1124609,1115651,72258,1118594,79168,74433,1057986,1055809,1051584,436225,192544,304134,57868,180489,16431,430210,268302,166028,164134,398345,270477,135724,289032,280074,286882,150568,395810,402720,394120,316672,284705,311937,50340,297732,263717,266660,48136,41507,33931,37642,12585,2474,9896,36129,39584,152067,28934,134151,144516,140037,158336,148866,24068,18821,14467,12034,6017] : Array Nat)[k]?.getD 0)
abbrev Box := Finset V × Finset V
def rows : List Nat := [1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480]
def bit (r c : V) := (rows.getD r.val 0).testBit c.val
def mkShore (w : Nat) : Finset V := Finset.univ.filter fun p => w.testBit p.val
def obox (o : O) : Box := (mkShore (ovalRows o.val),mkShore (ovalCols o.val))
def hit (b : Box) (r c : V) := r∈b.1 ∧ c∈b.2
def legal (b : Box) := ∀r c, hit b r c → bit r c=false
def donorId (o : O) := o
set_option maxHeartbeats 0
theorem catalog_eq : ∀o:O,PinnedOvalCatalog.ovalBox o=obox (donorId o) := by decide +kernel
theorem physicalOval (b : Box) (a : b.1.card=6) (c : b.2.card=6) (l : legal b) :
    ∃o:O, b=obox o := by
  obtain ⟨o,eq⟩ := PinnedOvalCatalog.box_is_oval b.1 b.2 a c (fun i hi j hj => l i j ⟨hi,hj⟩)
  exact ⟨donorId o,eq.trans (catalog_eq o)⟩
end PEqualNP.Outside.L_meta_9341.PencilOrbit
