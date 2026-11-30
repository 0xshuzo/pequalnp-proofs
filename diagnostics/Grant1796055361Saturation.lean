import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10009.TrianglePrices
abbrev I := Fin 289
abbrev Cell := Fin 168
def mk (hi mid low : Nat) := (hi*2^64 + mid)*2^64 + low
def paid : Nat := mk 0xcbddc7fc77 0xffffa6fdbeefcbba 0xbefffcdfefffcddf
def table : Array Nat := #[
mk 0x0 0x0 0x6fd80000003f2e,
mk 0x0 0x0 0x4f880005e4af22,
mk 0x0 0x0 0x6f11bc40003f04,
mk 0x0 0x2f 0xcd00000007cbc000,
mk 0x0 0x27 0xc400000005caae52,
mk 0x0 0x2f 0x4800017927c30000,
mk 0x0 0x37 0x246e480000003e0a,
mk 0x0 0x2f 0x55e0c0007c0c000,
mk 0x0 0x27 0x44e080005c0ae02,
mk 0x0 0x1e00000000000027 0x4e013805c02e00,
mk 0x0 0xfcb80 0x3e570000000,
mk 0x0 0x6ca80 0x1a550003915,
mk 0x0 0xdc900 0x3652f230000,
mk 0x0 0x6d600 0x69d0000000392c,
mk 0x0 0xfc200 0xf913e440000000,
mk 0x0 0x6c200 0x6911a440003904,
mk 0x0 0x5a96c 0xc9000000070b4000,
mk 0x0 0x789bc 0x4a0001e130000000,
mk 0x0 0x5892c 0x4800016127030000,
mk 0x0 0x1bee00000 0x32f7,
mk 0x0 0x13e400000 0x45ea2f2,
mk 0x0 0x1b2a00000 0x18b50003295,
mk 0x0 0x3e5d00000 0xf2bc0000000000,
mk 0x0 0x1a4c00000 0x62980000003226,
mk 0x0 0x364500000 0xd28c000e44c000,
mk 0x0 0x3e1800000 0xf233c8c0000000,
mk 0x0 0x1aa600031 0xc600000000003253,
mk 0x0 0x16a500029 0xc5000000064ac000,
mk 0x0 0x12a400021 0xc4000000044aa252,
mk 0x0 0x1e1500039 0x15722c0000000000,
mk 0x0 0x160500029 0x5520c000640c000,
mk 0x0 0x18ea63a80 0x3075,
mk 0x0 0x3c2af0a80 0x3c150000000,
mk 0x0 0x182a60a80 0x18150003015,
mk 0x0 0x3c49f1240 0xf0940000000000,
mk 0x0 0x3c08f0200 0xf013c040000000,
mk 0x0 0xdf9800000000 0xebd8000,
mk 0x0 0x4f8800000000 0x4bca5e2,
mk 0x0 0xde1000000000 0x3562eb10000,
mk 0x0 0x6cc800000000 0x65c8000000352a,
mk 0x0 0xdc8800000000 0xd588000ea48000,
mk 0x0 0x4c8800000000 0x45880004a4a522,
mk 0x0 0x797c0000003a 0xbe00000000000000,
mk 0x0 0x694c00000032 0xa60000000000344b,
mk 0x0 0x59180000002a 0x8c00000006898000,
mk 0x0 0x78340000003a 0x1a0001d0b0000000,
mk 0x0 0x78680000003a 0x3474680000000000,
mk 0x0 0x684800000032 0x246448000000340a,
mk 0x0 0xd590000d7100 0xe2d0000,
mk 0x0 0xf414000f4180 0x3c430000000,
mk 0x0 0xd410000d4100 0x3442e210000,
mk 0x0 0x7154000725b8 0xaa00000000000000,
mk 0x0 0x7014000701b8 0xa0001c030000000,
mk 0x0 0x638d9c600000 0x30e3,
mk 0x0 0xd38b5c400000 0xe1c8000,
mk 0x0 0x43891c400000 0x41ca0e2,
mk 0x0 0xf0abc5400000 0xf0a80000000000,
mk 0x0 0xd08b44400000 0xd088000e048000,
mk 0x0 0x712dc9600038 0x9600000000000000,
mk 0x0 0x610d88600030 0x8600000000003043,
mk 0x0 0x7029c1400038 0x1470280000000000,
mk 0x0 0x3f1e000000000000 0x33af0000000,
mk 0x0 0x1f0a000000000000 0x13a50002e85,
mk 0x0 0x3f04000000000000 0x33a2dd10000,
mk 0x0 0x1e68000000000000 0x4ed00000002e2c,
mk 0x0 0x3e18000000000000 0xce3338c0000000,
mk 0x0 0x1e08000000000000 0x4e113840002e04,
mk 0x0 0x1e85000000000027 0x8900000005c94000,
mk 0x0 0x1e16000000000027 0x1a000138b0000000,
mk 0x0 0x1e04000000000027 0x800013825c10000,
mk 0x0 0x38ef0000000cb7c0 0x0,
mk 0x0 0x18ea00000004b680 0x286d,
mk 0x0 0x38c50000000cb140 0xd0d4000,
mk 0x0 0x380e0000000c8380 0x32070000000,
mk 0x0 0x38690000000c9640 0xc8d40000000000,
mk 0x0 0x1868000000049600 0x48d0000000282c,
mk 0x0 0x18a700000004a5e4 0xab00000000000000,
mk 0x0 0x188500000004a164 0x8900000005094000,
mk 0x0 0x13ca00013ca00000 0x22e5,
mk 0x0 0x331a000331a00000 0x30ad0000000,
mk 0x0 0x130a000130a00000 0x10a50002285,
mk 0x0 0x3259000325900000 0xc2b40000000000,
mk 0x0 0x3218000321800000 0xc23308c0000000,
mk 0x0 0x30cb00030cbc32c0 0x0,
mk 0x0 0x10ca00010ca43280 0x2065,
mk 0x0 0x30490003049c1240 0xc0940000000000,
mk 0x0 0x35c4cb9000000000 0xc9d0000,
mk 0x0 0x3516ca3400000000 0x312b0000000,
mk 0x0 0x3504ca1000000000 0x3122c910000,
mk 0x0 0x14b6497400000022 0xba00000000000000,
mk 0x0 0x1416483400000022 0x1a000110b0000000,
mk 0x0 0x30e6c1d4000c3580 0x0,
mk 0x0 0x30c4c190000c3100 0xc0d0000,
mk 0x0 0x10a64154000425a0 0xaa00000000000000,
mk 0x3fb 0x8000000000000000 0xddf,
mk 0x3f1 0x0 0x1ba8dd2,
mk 0x3d2 0x8000000000000000 0x3750000d95,
mk 0xf8f 0x4000000000000000 0x9d7c0000000000,
mk 0x38b 0x0 0xd580000000d0e,
mk 0xf81 0x4000000000000000 0x9d0c000ba0c000,
mk 0xf86 0x0 0x9d3274c0000000,
mk 0x339 0x8000000000000006 0xe600000000000c5b,
mk 0x731 0x400000000000000e 0xc5000000038ac000,
mk 0x331 0x6 0xc4000000018a8c52,
mk 0x70d 0x400000000000000e 0x351c6c0000000000,
mk 0x701 0x400000000000000e 0x51c0c000380c000,
mk 0x2ba 0x800000000000ee80 0x95d,
mk 0xe92 0x800000000009ca80 0x26550000000,
mk 0x292 0x800000000000ca80 0x2550000915,
mk 0xe8a 0x400000000009c640 0x99540000000000,
mk 0xe82 0x9c200 0x99126440000000,
mk 0xc77 0xc00000025bf00000 0x0,
mk 0x73 0x800000001ae00000 0xd7,
mk 0xc71 0x400000025a500000 0xa1ac000,
mk 0xc56 0x8000000253a00000 0x243d0000000,
mk 0xc07 0x4000000241d00000 0x903c0000000000,
mk 0x435 0xc00000004b700008 0xd700000000000000,
mk 0x431 0x400000004a500008 0xc5000000020ac000,
mk 0xc32 0xc00000024ab92ac0 0x0,
mk 0xc12 0x8000000242a90a80 0x24150000000,
mk 0x4284000430 0x400000004a112848 0xc1000000020a4000,
mk 0x1e9 0x80000f4c00000000 0x5cb,
mk 0xde1 0x9f0800000000 0xab88000,
mk 0x1e1 0xf0800000000 0xb885c2,
mk 0xdc4 0x80009e2400000000 0x25690000000,
mk 0xd8d 0x9c6800000000 0x95680000000000,
mk 0xd81 0x9c0800000000 0x9508000aa08000,
mk 0x52d 0x8000196c0000000a 0xb600000000000000,
mk 0x129 0x8000094c00000002 0xa60000000000044b,
mk 0x50d 0x18680000000a 0x3414680000000000,
mk 0xc65 0x8000932e59600000 0x0,
mk 0xc61 0x930a58400000 0xa188000,
mk 0x425 0x8000112c49600008 0x9600000000000000,
mk 0x36a 0x8daa000000000000 0xccd,
mk 0xb46 0xad1a000000000000 0x232d0000000,
mk 0x342 0x8d0a000000000000 0x3250000c85,
mk 0xb0e 0x6c39000000000000 0x8c740000000000,
mk 0xb06 0x2c18000000000000 0x8c3230c0000000,
mk 0xa2a 0xe8ab00000008a6c0 0x0,
mk 0x22a 0x88aa00000000a680 0x84d,
mk 0xa0a 0x6829000000088640 0x88540000000000,
mk 0x866 0xe19b000219b00000 0x0,
mk 0x846 0xa11a000211a00000 0x202d0000000,
mk 0x822 0xe08b000208b822c0 0x0,
mk 0x2112844 0xa112822611200000 0x20290000000,
mk 0x2fcd000 0x0 0x977c000,
mk 0xfc4000 0x0 0x1768bb2,
mk 0x2f48000 0x0 0x22f29730000,
mk 0x1ea4000 0x0 0x2bc80000001b2a,
mk 0x2e85000 0x0 0x8b8c000964c000,
mk 0xe84000 0x0 0xb880001648b22,
mk 0x1c7f000 0x15 0x7f00000000000000,
mk 0x1c66000 0x15 0x6600000000001a1b,
mk 0xc4d000 0x5 0x4d0000000143c000,
mk 0x1c5a000 0x15 0x5a0000a9b0000000,
mk 0x1c35000 0x15 0x352a6c0000000000,
mk 0x1c24000 0x15 0x242a480000001a0a,
mk 0x2ac9000 0x8d940 0x9274000,
mk 0x3a4a000 0xac980 0x2a530000000,
mk 0x2a48000 0x8c900 0x22529230000,
mk 0x186b000 0x28dd4 0x6b00000000000000,
mk 0x184a000 0x28994 0x4a0000a130000000,
mk 0x15c6000 0xb6600000 0x12b3,
mk 0x25c5000 0x236500000 0x856c000,
mk 0x5c4000 0x36400000 0x5682b2,
mk 0x3495000 0x2a5500000 0xa2ac0000000000,
mk 0x2485000 0x224500000 0x828c000844c000,
mk 0x1457000 0xa3700011 0x5700000000000000,
mk 0x1446000 0xa2600011 0x4600000000001213,
mk 0x1415000 0xa1500011 0x15222c0000000000,
mk 0x33be000 0xa6fc00000000 0x0,
mk 0x13a6000 0x26cc00000000 0x11ab,
mk 0x238c000 0x869800000000 0x8358000,
mk 0x331a000 0xa63400000000 0x286b0000000,
mk 0x32b4000 0xa4e800000000 0xa1e80000000000,
mk 0x12a4000 0x24c800000000 0x21c8000000112a,
mk 0x103e000 0x207c00000010 0x3e00000000000000,
mk 0x32aa000 0xa4d4000a5580 0x0,
mk 0x320a000 0xa414000a4180 0x28430000000,
mk 0x89412a0000 0x24c000025400 0x21c00000001128,
mk 0x3196000 0xa2ae95600000 0x0,
mk 0x1186000 0x228c94600000 0x10a3,
mk 0x3094000 0xa0aa85400000 0xa0a80000000000,
mk 0x2d89000 0x2b45000000000000 0x9554000,
mk 0x2d1a000 0x2b16000000000000 0x22ab0000000,
mk 0x2d08000 0x2b04000000000000 0x22a29510000,
mk 0xc3b000 0xa37000000000005 0x3b00000000000000,
mk 0xc1a000 0xa16000000000005 0x1a000028b0000000,
mk 0x28ab000 0x28670000000895c0 0x0,
mk 0x2889000 0x2845000000089140 0x9054000,
mk 0x82b000 0x8270000000085c4 0x2b00000000000000,
mk 0x21ba000 0x217682f400000000 0x0,
mk 0x211a000 0x2116823400000000 0x202b0000000,
mk 0x20aa000 0x206680d400081580 0x0,
mk 0xb662d9 0x8000000000000000 0x99b,
mk 0x2b45ad1 0x4000000000000000 0x932c000,
mk 0xb442d1 0x0 0x1328992,
mk 0x2a35a8d 0x4000000000000000 0x896c0000000000,
mk 0x2a05a81 0x4000000000000000 0x890c000920c000,
mk 0x87721d 0xc000000000000004 0x7700000000000000,
mk 0x866219 0x8000000000000004 0x660000000000081b,
mk 0x83520d 0x4000000000000004 0x35086c0000000000,
mk 0x2157855 0xc000000213700000 0x0,
mk 0x2145851 0x4000000212500000 0x812c000,
mk 0x57015 0xc000000003700000 0x5700000000000000,
mk 0x23368cd 0x8000866c00000000 0x0,
mk 0x3260c9 0x8000064c00000000 0x18b,
mk 0x223488d 0x846800000000 0x81680000000000,
mk 0x2116845 0x8000822e11600000 0x0,
mk 0xfcb8000000 0x0 0xdfe0000000,
mk 0xbc90000000 0x0 0x9f40001794,
mk 0x7c88000000 0x0 0x5f22f30000,
mk 0xb950000000 0x0 0x27d0000000172c,
mk 0xf830000000 0x0 0x3730dcc0000000,
mk 0xb810000000 0x0 0x27109c40001704,
mk 0x728c000000 0xb 0xc900000002cb4000,
mk 0xf0a8000000 0x1b 0x580000d9a0000000,
mk 0x7088000000 0xb 0x4800005922c30000,
mk 0xcbdc000000 0x37f40 0x0,
mk 0x8bd0000000 0x27e00 0x117c,
mk 0x4b8c000000 0x17940 0x22f4000,
mk 0xc898000000 0x34b00 0xc560000000,
mk 0xc954000000 0x35640 0x31d40000000000,
mk 0x8950000000 0x25600 0x21d0000000112c,
mk 0xc2cc000000 0x32d58 0xe900000000000000,
mk 0x428c000000 0x12948 0xc9000000020b4000,
mk 0x9790000000 0xbe800000 0x12f4,
mk 0xd4b0000000 0xf3800000 0xcbc0000000,
mk 0x9490000000 0xb2800000 0x8b40001294,
mk 0xd134000000 0xe5900000 0x32b40000000000,
mk 0xd030000000 0xe1800000 0x3230c8c0000000,
mk 0xc394000000 0xce933a40 0x0,
mk 0x8390000000 0x8e823a00 0x1074,
mk 0xc114000000 0xc4931240 0x30940000000000,
mk 0xaf40000000 0x2fc000000000 0x15e8,
mk 0x6f08000000 0x1f9000000000 0x2bd0000,
mk 0xec28000000 0x3e3000000000 0xd6a0000000,
mk 0x6c08000000 0x1e1000000000 0x5622b10000,
mk 0xe268000000 0x39700000001a 0xb800000000000000,
mk 0xe028000000 0x38300000001a 0x180000d0a0000000,
mk 0xcb48000000 0x35d000037500 0x0,
mk 0x4b08000000 0x159000017100 0x22d0000,
mk 0xc248000000 0x315000032518 0xa800000000000000,
mk 0x377c000000 0x7fd000000000000 0x0,
mk 0x3750000000 0x7e8000000000000 0x6ec,
mk 0x370c000000 0x7c5000000000000 0xdd4000,
mk 0x3438000000 0x71c000000000000 0x1ae0000000,
mk 0x3174000000 0x679000000000000 0x6f40000000000,
mk 0x3150000000 0x668000000000000 0x6d0000000062c,
mk 0x326c000000 0x6b5000000000003 0xb900000000000000,
mk 0x320c000000 0x685000000000003 0x8900000000c94000,
mk 0x35c000000 0xed000000003740 0x0,
mk 0x1734000000 0x3d900003d900000 0x0,
mk 0x1710000000 0x3c800003c800000 0x2e4,
mk 0x1134000000 0x259000025900000 0x2b40000000000,
mk 0x2768000000 0x5f40bf000000000 0x0,
mk 0x2708000000 0x5c40b9000000000 0x9d0000,
mk 0x2268000000 0x4b4097000000002 0xb800000000000000,
mk 0x2ed00001fa 0x0 0x5dc,
mk 0x6cb00005d6 0x0 0x57c0000000,
mk 0x2c900001d2 0x0 0x1740000594,
mk 0x687400058e 0x4000000000000000 0x15740000000000,
mk 0x6830000586 0x0 0x153054c0000000,
mk 0x62e400053c 0x400000000000000a 0xf100000000000000,
mk 0x4ad40004ba 0x4000000000016e40 0x0,
mk 0xad00000ba 0x6e00 0x15c,
mk 0x485400048a 0x4000000000014640 0x11540000000000,
mk 0x46b4000476 0x400000005b900000 0x0,
mk 0x44b0000456 0x53800000 0x43c0000000,
mk 0x4294000432 0x400000004a912a40 0x0,
mk 0x267400016e 0x45b9000000000000 0x0,
mk 0x265000016a 0x5a8000000000000 0x4cc,
mk 0x207400010e 0x4439000000000000 0x4740000000000,
mk 0x634000066 0x4199000019900000 0x0,
mk 0x1d8c7c9000 0x0 0x774000,
mk 0x9ca9758000 0x0 0x8fa0000000,
mk 0x1c88748000 0x0 0xf20730000,
mk 0x90ed479000 0x11 0x7900000000000000,
mk 0x90a9458000 0x11 0x58000089a0000000,
mk 0x89cd2e9000 0x25d40 0x0,
mk 0x98c2c9000 0x5940 0x274000,
mk 0x80cd069000 0x20d50 0x6900000000000000,
mk 0x8d693b8000 0x26f000000000 0x0,
mk 0x8c29318000 0x263000000000 0x86a0000000,
mk 0x89492a8000 0x24d000025500 0x0,
mk 0x156c5b9000 0x375000000000000 0x0,
mk 0x150c589000 0x345000000000000 0x554000,
mk 0x106c439000 0x235000000000001 0x3900000000000000,
mk 0x5681b8000 0x17402f000000000 0x0]

def bits (i : I) := table[i.val]!
def hit (i : I) (t : Cell) := (bits i).testBit t.val
def comp (i j : I) : Bool := i==j || ((bits i &&& bits j &&& paid)==0)
def cut (ctx : List I) (t : Cell) (choices : List I) : Prop :=
  ∀ i : I, hit i t = true → (∀ j∈ctx,comp i j=true) → i∈choices
instance (ctx : List I) (t : Cell) (choices : List I) : Decidable (cut ctx t choices) := by unfold cut; infer_instance
def Covers (sel : I → Prop) := ∀ t : Cell, ∃ i, sel i ∧ hit i t = true
def DisjointPaid (sel : I → Prop) := ∀ i, sel i → ∀ j, sel j → comp i j=true
def Impossible (ctx : List I) := ∀ sel : I → Prop, Covers sel → DisjointPaid sel → (∀j∈ctx,sel j) → False
theorem splitAt {ctx t choices} (ok : cut ctx t choices) (sons : ∀ i∈choices, Impossible (i::ctx)) :
    Impossible ctx := by
  intro sel cover dis chosen
  obtain ⟨i,si,yes⟩ := cover t
  have mem := ok i yes (fun j hj => dis i si j (chosen j hj))
  apply sons i mem sel cover dis
  intro j hj
  rcases List.mem_cons.mp hj with eq | tail
  · exact eq.symm ▸ si
  · exact chosen j tail
private theorem n0 : Impossible [11] := by
  apply splitAt (ctx:=[11]) (t:=9) (choices:=[]) (by decide +kernel)
  simp
private theorem n1 : Impossible [19] := by
  apply splitAt (ctx:=[19]) (t:=84) (choices:=[]) (by decide +kernel)
  simp
private theorem n2 : Impossible [21] := by
  apply splitAt (ctx:=[21]) (t:=6) (choices:=[]) (by decide +kernel)
  simp
private theorem n3 : Impossible [26] := by
  apply splitAt (ctx:=[26]) (t:=7) (choices:=[]) (by decide +kernel)
  simp
private theorem n4 : Impossible [31] := by
  apply splitAt (ctx:=[31]) (t:=7) (choices:=[]) (by decide +kernel)
  simp
private theorem n5 : Impossible [33] := by
  apply splitAt (ctx:=[33]) (t:=74) (choices:=[]) (by decide +kernel)
  simp
private theorem n6 : Impossible [43] := by
  apply splitAt (ctx:=[43]) (t:=5) (choices:=[]) (by decide +kernel)
  simp
private theorem n7 : Impossible [53] := by
  apply splitAt (ctx:=[53]) (t:=4) (choices:=[]) (by decide +kernel)
  simp
private theorem n8 : Impossible [59] := by
  apply splitAt (ctx:=[59]) (t:=66) (choices:=[]) (by decide +kernel)
  simp
private theorem n9 : Impossible [62] := by
  apply splitAt (ctx:=[62]) (t:=31) (choices:=[]) (by decide +kernel)
  simp
private theorem n10 : Impossible [71] := by
  apply splitAt (ctx:=[71]) (t:=12) (choices:=[]) (by decide +kernel)
  simp
private theorem n11 : Impossible [78] := by
  apply splitAt (ctx:=[78]) (t:=4) (choices:=[]) (by decide +kernel)
  simp
private theorem n12 : Impossible [182, 80] := by
  apply splitAt (ctx:=[182, 80]) (t:=3) (choices:=[]) (by decide +kernel)
  simp
private theorem n13 : Impossible [80] := by
  apply splitAt (ctx:=[80]) (t:=88) (choices:=[182]) (by decide +kernel)
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst i
  exact n12
private theorem n14 : Impossible [84] := by
  apply splitAt (ctx:=[84]) (t:=94) (choices:=[]) (by decide +kernel)
  simp
private theorem n15 : Impossible [94] := by
  apply splitAt (ctx:=[94]) (t:=5) (choices:=[]) (by decide +kernel)
  simp
private theorem n16 : Impossible [96] := by
  apply splitAt (ctx:=[96]) (t:=1) (choices:=[]) (by decide +kernel)
  simp
private theorem n17 : Impossible [101] := by
  apply splitAt (ctx:=[101]) (t:=2) (choices:=[]) (by decide +kernel)
  simp
private theorem n18 : Impossible [106] := by
  apply splitAt (ctx:=[106]) (t:=1) (choices:=[]) (by decide +kernel)
  simp
private theorem n19 : Impossible [108] := by
  apply splitAt (ctx:=[108]) (t:=9) (choices:=[]) (by decide +kernel)
  simp
private theorem n20 : Impossible [112] := by
  apply splitAt (ctx:=[112]) (t:=84) (choices:=[]) (by decide +kernel)
  simp
private theorem n21 : Impossible [121] := by
  apply splitAt (ctx:=[121]) (t:=2) (choices:=[]) (by decide +kernel)
  simp
private theorem n22 : Impossible [128] := by
  apply splitAt (ctx:=[128]) (t:=5) (choices:=[]) (by decide +kernel)
  simp
private theorem n23 : Impossible [133] := by
  apply splitAt (ctx:=[133]) (t:=1) (choices:=[]) (by decide +kernel)
  simp
private theorem n24 : Impossible [28, 135] := by
  apply splitAt (ctx:=[28, 135]) (t:=14) (choices:=[]) (by decide +kernel)
  simp
private theorem n25 : Impossible [135] := by
  apply splitAt (ctx:=[135]) (t:=4) (choices:=[28]) (by decide +kernel)
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst i
  exact n24
private theorem n26 : Impossible [139] := by
  apply splitAt (ctx:=[139]) (t:=12) (choices:=[]) (by decide +kernel)
  simp
private theorem n27 : Impossible [152] := by
  apply splitAt (ctx:=[152]) (t:=13) (choices:=[]) (by decide +kernel)
  simp
private theorem n28 : Impossible [162] := by
  apply splitAt (ctx:=[162]) (t:=6) (choices:=[]) (by decide +kernel)
  simp
private theorem n29 : Impossible [168] := by
  apply splitAt (ctx:=[168]) (t:=94) (choices:=[]) (by decide +kernel)
  simp
private theorem n30 : Impossible [171] := by
  apply splitAt (ctx:=[171]) (t:=100) (choices:=[]) (by decide +kernel)
  simp
private theorem n31 : Impossible [82, 181] := by
  apply splitAt (ctx:=[82, 181]) (t:=9) (choices:=[]) (by decide +kernel)
  simp
private theorem n32 : Impossible [181] := by
  apply splitAt (ctx:=[181]) (t:=88) (choices:=[82]) (by decide +kernel)
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst i
  exact n31
private theorem n33 : Impossible [194] := by
  apply splitAt (ctx:=[194]) (t:=2) (choices:=[]) (by decide +kernel)
  simp
private theorem n34 : Impossible [200] := by
  apply splitAt (ctx:=[200]) (t:=13) (choices:=[]) (by decide +kernel)
  simp
private theorem n35 : Impossible [232, 206] := by
  apply splitAt (ctx:=[232, 206]) (t:=39) (choices:=[]) (by decide +kernel)
  simp
private theorem n36 : Impossible [206] := by
  apply splitAt (ctx:=[206]) (t:=4) (choices:=[232]) (by decide +kernel)
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  subst i
  exact n35
private theorem n37 : Impossible [] := by
  apply splitAt (ctx:=[]) (t:=0) (choices:=[11, 19, 21, 26, 31, 33, 43, 53, 59, 62, 71, 78, 80, 84, 94, 96, 101, 106, 108, 112, 121, 128, 133, 135, 139, 152, 162, 168, 171, 181, 194, 200, 206]) (by decide +kernel)
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n0
  · exact n1
  · exact n2
  · exact n3
  · exact n4
  · exact n5
  · exact n6
  · exact n7
  · exact n8
  · exact n9
  · exact n10
  · exact n11
  · exact n13
  · exact n14
  · exact n15
  · exact n16
  · exact n17
  · exact n18
  · exact n19
  · exact n20
  · exact n21
  · exact n22
  · exact n23
  · exact n25
  · exact n26
  · exact n27
  · exact n28
  · exact n29
  · exact n30
  · exact n32
  · exact n33
  · exact n34
  · exact n36
theorem saturatedImpossible (sel : I → Prop) (cover : Covers sel) (dis : DisjointPaid sel) : False :=
  n37 sel cover dis (by simp)
end PEqualNP.Outside.L_meta_10009.TrianglePrices
