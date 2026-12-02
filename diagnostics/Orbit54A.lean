import PEqualNP.Defs
namespace Geometry17245
set_option maxRecDepth 20000
set_option maxHeartbeats 0
abbrev V := Fin 26
abbrev R := Fin 26
abbrev L := Fin 13
abbrev K := Fin 39
def adj : Array Nat := #[0x416000,0x220a000,0x3104000,0x1882000,0x2c40000,0x1620000,0xb10000,0x588000,0x2c4000,0x162000,0x20b0000,0x1058000,0x82c000,0x20b,0x1105,0x1882,0xc41,0x1620,0xb10,0x588,0x2c4,0x162,0xb1,0x1058,0x82c,0x416]
def G (u v : V) := ((adj[u.val]?).getD 0).testBit v.val = true
instance (u v : V) : Decidable (G u v) := by unfold G; infer_instance
def members (m : Nat) : Finset V := Finset.univ.filter fun x => m.testBit x.val
end Geometry17245
namespace Grant18948.Orbit54
open Geometry17245
abbrev R54 := Fin 54
abbrev A54 := Fin 192
def repWords : Array Nat := #[0x0,0x1,0x3,0x7,0xb,0xf,0x1d,0x1f,0x3f,0x4f,0x5f,0x7f,0xb1,0xb3,0xb7,0xbf,0xcf,0xdf,0xff,0x1df,0x1f3,0x1f7,0x1ff,0x2ff,0x3ff,0x77d,0x77f,0x7ff,0xfff,0x1fff,0x2004,0x2014,0x2034,0x2074,0x20b0,0x20b4,0x20f4,0x2174,0x21f4,0x2574,0x25f4,0x2df4,0x3df4,0x6030,0x6050,0x6070,0x60b0,0x60f0,0x6470,0x64f0,0x6cf0,0xe070,0xe470,0x160b0]
def permWords : Array Nat := #[0x338bdab49ca307b9ac5a928398a418820,0x1b9c5ed5a4e5183dcb52507314831040c,0x1cdce2f6ad2728c1ea4a0e6290620818b,0x2566c6b98530f9ddc33ac46504a90110c,0x1d2b3635cc2987cee7588ca0952022183,0x3369c1b7a45d8ac9e82898930c0a3902b,0x27774acd8d730a61e2328254808860ceb,0x1f3bba566c6b985306504a90110c19d62,0x255a46d38370fcbae20ac6051ca93208c,0x31593f369c1b7a45c930c0a3902b4144c,0x1d8ac9f9b4e0dbd226181472056828989,0x276acaf48bb306bf010284c4988829c6b,0x317b56939460f7372062d4941cc520c41,0x18b525073148310419c5ed5a4e5183dcd,0x16a4a0e6290620818dce2f6ad2728c1ee,0x14941cc520c410316e6e717b56939460f,0x67588ca0952022192b3635cc2987ceee,0xeb119412a4044306e959b1ae614c3e77,0xa839126181626054f7620dbd2569d639,0x46504a90110c19d73bba566c6b98530f,0x14619d20220412ad98ae5d2b3693bc22f,0x4158c0a3952641192ad2369c1b87e5d7,0x126181472056828998ac9f9b4e0dbd22e,0xa90110c19d6232830a61f3bba566c6b9,0x2062d4941cc520c57b56939460f73738,0xc5a928398a418838bdab49ca307b9b9,0x33595b0f9de30a35c9329833aca440440,0x235cc2987ceee959a443067588ca09520,0x2d3836f48bb1593f2b4144c4986051c81,0x24f8b6b8bd3369c1ca390461942962d00,0x238cc1f5a4e4dbd9c41a5073056a11580,0x2f4c3635cce567c1cb3910a0952311980,0x2349c2b27e6eec36c3130815a0ca3a4a0,0x2f48bb1593f369c1aa3902b4144c49860,0x334bda78ac9ed8ba0c4856828ce430940,0x2f58ba54c3e6dcc2ca08ceb1250c29880,0x2f87ba9394736ab6012914941c4c58cc0,0x2f2ad2369c1b87e5c158c0a3952641182,0x147205682898930c17a45d8ac9f9b4e0d,0x8860ceb119412a411ae614c3e7774acd,0x1882a56232883380369df30a6251ab9ed,0x8b60c48398a05243185ab49bb177cb2d,0x14b104e6291894006e946f6ad1f9c426d,0xa22010b51d8930c37a45f3849d6ce2ad,0x1b68d270ac9f9bbb0c20568328e928062,0x3377b7128d670a59c7329054ac6161040,0x3109b5d28ded5a3f273148c4a00352c41,0x217c3dd49ca39b55a5229283898b19801,0x2d3be614c4a3573dac4152b1194419c01,0x31793dd3b4235a3729315403a18b20c41,0x1d795691b4e0dc3f2b181472a4c823041,0x1f89dab2bd22ecc1aa13126220a71ac20,0x2f18524f9d5b8b3b2028c283ad2653082,0x2d383a4f8b6b8bd3261942962d0051c82,0x1d57de936c616c4b2b2814919ccc0a044,0x2f3852cd8d5ee9632b43025480e650c82,0x3156de917ce1275b2042d47624c309444,0x1cd7df10ac672a5b274a14532c6c08044,0x1b77e6d38d654861cb3250551c8160c02,0x2ce8e3307d693936e941cc15a84560083,0x1b3952d7ac5f9861cb50585310e940c02,0x2f38ba4d83eb4b63253982b0250c50c82,0x3148d6ee95a0f9e5aa3ac04430c548861,0x3147ca2e9c1b7ae6c130c0a4312b388a4,0x3149deae7b6128e6ca4ac01620c3388a4,0x3157c9d16c277a5b2730d404b10b09444,0x336762b2852337ddac3a9265a0a201023,0x2d9ae1d27c69385da651d2c5a04509003,0x2d79bdd2c5235865aa315225a18719001,0x1b1ae614c3e7774ac860ceb119412a404,0x330b5eb174a987cda758928614c402823,0x20fcced2ac697761a261925410ea0ac03,0x2b49ca307b9b9c5ec31040c5a928398a4,0x30f9de30a35d9acac808809329833aca4,0x2b994e2dbba14c3ecb1180c1a548204a7,0x2b79b9f4c4a36cc1aa2152b11d8819820,0x3389c1f4bc656ab9a82912c31d6a18820,0x2f9ac2727d22ec59a5131275a14609060,0x319bce2e9360fad2c60ac0943143208a7,0x2edb65f384ab48e1c54990b51c2400d82,0x30e6ddf9b4e3595209415472058300966,0x317a66d383a4f8b6a962d0051c8230ca1,0x295ce2307bad395da441c0c5a8a209923,0x1aecd656c3e778c28a60ceb2910110126,0x2adbd22f9c24eb67040216a3b126184a2,0x1d86da349c2b27e6e15a0ca3a4a018984,0x2f6ad2728c1ee6e7010316a4a0e629062,0x297ce270939b17d6c1624085a862218e5,0x319b55ae945f09d2e752d894002520866,0x2f0b667474a2fc55a55b12811d4401861,0x338ab6f48be7093ac85a8ec4986128880,0x2cec5650a466fbb72361d4932d0510081,0x32dc524f9ba30b56e5029883ad2218486,0x30e83ef4b4a359e5aa415243998b00861,0x28e6c5f984af59e2c34188b50589008e5,0x1aea4ab0c46777db2760d455990910024,0x2986ca0e9c5f6ae6e129d8a40169188c4,0x2d7a4f1983dae8caa96002b50867310a8,0x28e946f99b5f6862ab01c2351189408c5,0x335a62cf83a33936e94298059ca230483,0x335c52ed8ba1393ecb4280c48cc228487,0x2d3c55d4bc65983dab5112c3090519c01,0x299b4e0e93e2dae2e50a58b40147208c3,0x2b3b62f27c5b983a805052c590653a0c2,0x2d4be713849cd8beac4810b50c4431ca1,0x1b6cd70e93e349c2ea3a58b408a120066,0x1cf6da77cc298946a9588ca20ce00b105,0x250cd9af9ddd5a6222321833840452d25,0x2ee959b1ae614c3e6b119412a40443067,0x237c5a4f9d730a39a2328283ac851b120,0x24dbd9d1c660fad2660ad422b0041a507,0x30fada906c67774b2860d49018e50ac44,0x1b775b388c254acde83256a2888060c27,0x1b285b31c3af3ad1e640d822a8805a427,0x1b185ab49bb177cb2b60c48398a052424,0x33395a91addedc41cb185862a4e442840,0x1b175ab2bc313cd1e250d66220a062427,0x3148da79955f0bb9ac32c28228e548860,0x2cd8d730a61f3bba4c19d623282548088,0x1b985af58ba54c3e6b1250c2988050467,0x1b3759f794291ce2a2524cb230e040c25,0x2997daee6ce51862ab5250303087088c5,0x32e959b49de117e2ab628c33a40440825,0x2d9c55b7a45f3849cb51d8930c2511008,0x2f4cda70749f16d7014b168028e411865,0x317adb2d8464f74e8862d2a0048530c47,0x20ec3eedcca33ada854292408d8b100c7,0x272bb695ce2307bacc5a8a209923220e0,0x33584dcdbc656c3e8b2912c1810a30447,0x278cc1ed74655b5e842a12c0056a10ce6,0x297b4f1593db1743206242b414672184a,0x26ec5e35a35f684b2b01c293158312144,0x293766169622dbbeac1a4ab2014241cc1,0x32fb5dcd9ca30c56855a9281818438446,0x2d0be66daca387ba8c5952808d44300e2,0x26fabaf4cca30c59a55a9241198809c60,0x2f8cdaad74a2f84e8a5b128004a410cc7,0x251bdab47e7109b5c352c41398a462500,0x1d1956d7a4f1983dab50867310a84b001,0x211a56d395f0f765a262c6441ca64a801,0x2987dab994e2dbba0c1a548204a7588c0,0x311bb6957ce50cd9c452d070992361440,0x1d69d70d7ca37cc28a2312b08ca838046,0x319bce14b36357ba4c095203994320968,0x2706de91762b27e6c15a0a2624c3028e4,0x1d1c660fad2726dec34a0e60ad422b004,0x1d9acad87cef1851a6530675948808809,0x2f67471983eb49c9a83982b508ac01069,0x28e85e39b55f3961ab41c252298600923,0x2f97c676aba14c49ab1180829d4c09069,0x257c3e369c1d5a65a23200a3958b19121,0x9329833aca44045595b0f9de30a35d9,0x1232b0c15a888380569cb307d6f1c368e,0x120399612894c40c9374738abe14b3657,0x6151d60221862a451addd2b41f3cb714,0x202a0433998b5249183ef49e1d5b3732,0x60289893ad0a3049584e4fa45d8b36f9,0x61218a0531075a4527cdd185ab7cb714,0x315cd2f67ba129c5aa42c0c390c209469,0x332a61f68ba13adda64280c29d6249023,0x2d1a4e1593f37761a26102b4194749403,0x338bc9ee9da11ad1a62a8074316418829,0x2d5cde117ca93761a241d2b628c409403,0x248d68384a4530d1cdaaf9cb0da3a17,0xc1a548204a7588d87dab994e2dbba14,0x2f595a349e70d7c1cb08c4a3a4a441980,0x2f6856396d3137c9cb38c490a8a601188,0x2b8bd3369c1d27c5ac5a00a3904619429,0x1d5ce2d27d23784daa33127590a20a003,0x24fcda98ade6e8c1aa62066288e40ad20,0x2f195b0fa66b09b9a8518223aca44b060,0x333bd9f1c4a8eac1a64092b2b0e41a820,0x2997da58acef08b9ac518682ac8708920,0x2f685279755f1c49ab2b028128e601069,0x298bd62e9c2cf965a459c0a430a618921,0x2b4c5a77cc5ed941cb4858a20ce511900,0x2f495a758e5eec41ab1302a2a0e449860,0x272a5af58bf30c39a25a82c298874a060,0x219a5ed3c564f6c5c90ad0519c861280c,0x213bd2d9c55f2745ac42c25110e61a809,0x230b5693762ef965a45b06241cc502921,0x620818b5250731495a4e5183dcdce2f6,0x1280818b30c47510b99d31783dcdaca36,0x6c4804650507590b27ceb9851cd8df16,0x22fada97ce270939a85a862218e50b120,0x2efac311cd2569b9a839122515660b060,0x292ac3119ddf6cb5c121d835156642440,0x10b03029508e3290d6c4e998b5ee84ab7,0x12b00c48504ac390d67c6b99bb0d84a97,0x12700d022854c598907c735c3a6db5257,0x640044c3a548598b094e347bb2db5f15,0x3359c28f946f6c35c32918959cca40440]
def table : Array Nat := #[0x641060105c105810541050104c104810441040103c103810341030102c102810241020101c101810141010100c1008100410001,0xb1e0ade0a9e00000a5e0a1e09de099e095e0000035e00000000090208c208820842080207c207820742070206c2068200020001,0xe5f0e1f000000000ddf0d9f0d5f0d1f000000000000000003030cc30c8308440c430c030bc30b830b430004000300020002,0xe20000000000000106010200fe0000000000000000003050b060b050f8506850f460f060ec60e850005000300030003,0x12a2000012621222000000000000000011c50cc51185114c11050c050bc510c510850004000500040004,0x13a30fe30000000000000000030713471307128d0c4712c9000910c700070005000500050005,0x162100000000000015e1000015a1000000001547150914c91489144907c9140913c700060006000600070006,0x15e400000000000000000308170a16ce168e108a164a000a000800070007000700070007,0x30b108f10cf168f108b000f000b000800080008000800080008,0x18a518650000000000000000180a0bca17ca178e174a00100009160a000a0009000900090009,0x19e60000000000000000030f1991194f190f18d10011000a000b000a000a000a000a000a,0x3121a521a12169214520012000b000b000b000b000b000b000b,0x154d1b8d088d1b4d1b0d000c1acd000c000c1a8d068d000d000c,0x1d0e0cce1cce1c8e1c4e000d1c0e000d000d1bce000e000d000d,0x1e0f1dcf1d941d4f068f000e1c0f000e000e000f000e000e000e,0x1f1206951ed51e951e52000f0012000f000f000f000f000f000f,0x20e720a7000000000000000020510bd120111fd41f91001000101f5100110010001000100010,0x20a8000000000000000021520c130c122115001300110011001200110011001100110011,0x3161a561ed60017001600120012001200120012001200120012,0x20a9000000000000000021d61d9921961fd6001300130013001600130013001300130013,0x22d50cd522952255001400140014001400142215001500140014,0x235723160f170dd7001500150015001500150016001500150015,0x3181d9a1ed80018001600160016001600160016001600160016,0x1698239814d80017001800170017001700170017001700170017,0x31b0ddb001b0018001800180018001800180018001800180018,0x246a00000000241a23da001900190019011a00190019001900190019001a0019,0x241b109b001a001a001a001b001a001a001a001a001a001a001a,0x115c001c001b001b001b001b001b001b001b001b001b001b001b,0x1d001c001c001c001c001c001c001c001c001c001c001c001c,0x1d001d001d001d001d001d001d001d001d001d001d001d001d,0x275f271f26df0000269f265f261f25df061f0000001e259f255f131f00000f9f251f24df249f001f0000001e00000000,0x1eeb0000292c0000096c28ec28ab0000001f28a02860282200000fa027e027a00020001f0000001f00000000,0x29ad00000000296d28ad0000002014a110a310e300000fa100230021002000200000002000000000,0x11b000000000000028b00000002124a52a2529e50000002500240021002100210000002100000000,0x1cee0000002e00221b630ce32ae300002aa300222a63002200220000002300000000,0x2bef0000000000232ba52b642b2400000fa500230024002300230000002300000000,0x242c662c2629e60000002600240024002400240000002400000000,0x2cb10000002524a610a600270000002500260025002500250000002500000000,0x262d282ce800280000002600260026002600260000002600000000,0x28320000002711a810a800270000002700280027002700270000002700000000,0x282829002900280000002800280028002800280000002800000000,0x29002a002900290000002900290029002900290000002900000000,0x2a002a002a002a0000002a002a002a002a002a0000002a00000000,0x2ded2dad000000002d6e2d6d002b002b000006ad2aad00000000002e002d002b002b0000000000000000,0x2fad00000000000000002f6d00002f2d00002eed002c002c00002ead2e6d000000002e2d002c002d002c0000000000000000,0x22730000000000000033002d002d00002270003000000000002f002d002d002d0000000000000000,0x350000002e002e000006af2aaf00000000002e002f002e002e0000000000000000,0x2f002f00002271003100000000002f002f002f002f0000000000000000,0x340030003000002ff100300000000000310030003000300000000000000000,0x3100310000003200310000000000310031003100310000000000000000,0x3200320000003200320000000000320032003200320000000000000000,0x2d740000000000000033003300330000000000340000000000000033003300330000000000000000,0x34003400340000000000340000000000000034003400340000000000000000,0x350000003500350000000000000000000000350000003500350000000000000000]
def mask (r : R54) := (repWords[r.val]?).getD 0
def rep (r : R54) := members (mask r)
def fn (k : A54) (v : V) : V := Fin.ofNat 26 ((((permWords[k.val]?).getD 0) >>> (5*v.val)) % 32)
def cell (r : R54) (v : V) := (((table[r.val]?).getD 0) >>> (16*v.val)) % 65536
def nxt (r : R54) (v : V) : R54 := Fin.ofNat 54 (cell r v % 64)
def lab (r : R54) (v : V) : A54 := Fin.ofNat 192 (cell r v / 64)
def Auto (f : V → V) := ∀ u v, G (f u) (f v) ↔ G u v
def Good (k : A54) := (∀ u v : V, fn k u = fn k v → u = v) ∧ Auto (fn k)
instance (k : A54) : Decidable (Good k) := by unfold Good Auto; infer_instance
theorem good0 : Good 0 := by decide +kernel
theorem good1 : Good 1 := by decide +kernel
theorem good2 : Good 2 := by decide +kernel
theorem good3 : Good 3 := by decide +kernel
theorem good4 : Good 4 := by decide +kernel
theorem good5 : Good 5 := by decide +kernel
theorem good6 : Good 6 := by decide +kernel
theorem good7 : Good 7 := by decide +kernel
theorem good8 : Good 8 := by decide +kernel
theorem good9 : Good 9 := by decide +kernel
theorem good10 : Good 10 := by decide +kernel
theorem good11 : Good 11 := by decide +kernel
theorem good12 : Good 12 := by decide +kernel
theorem good13 : Good 13 := by decide +kernel
theorem good14 : Good 14 := by decide +kernel
theorem good15 : Good 15 := by decide +kernel
theorem good16 : Good 16 := by decide +kernel
theorem good17 : Good 17 := by decide +kernel
theorem good18 : Good 18 := by decide +kernel
theorem good19 : Good 19 := by decide +kernel
theorem good20 : Good 20 := by decide +kernel
theorem good21 : Good 21 := by decide +kernel
theorem good22 : Good 22 := by decide +kernel
theorem good23 : Good 23 := by decide +kernel
theorem good24 : Good 24 := by decide +kernel
theorem good25 : Good 25 := by decide +kernel
theorem good26 : Good 26 := by decide +kernel
theorem good27 : Good 27 := by decide +kernel
theorem good28 : Good 28 := by decide +kernel
theorem good29 : Good 29 := by decide +kernel
theorem good30 : Good 30 := by decide +kernel
theorem good31 : Good 31 := by decide +kernel
theorem good32 : Good 32 := by decide +kernel
theorem good33 : Good 33 := by decide +kernel
theorem good34 : Good 34 := by decide +kernel
theorem good35 : Good 35 := by decide +kernel
theorem good36 : Good 36 := by decide +kernel
theorem good37 : Good 37 := by decide +kernel
theorem good38 : Good 38 := by decide +kernel
theorem good39 : Good 39 := by decide +kernel
theorem good40 : Good 40 := by decide +kernel
theorem good41 : Good 41 := by decide +kernel
theorem good42 : Good 42 := by decide +kernel
theorem good43 : Good 43 := by decide +kernel
theorem good44 : Good 44 := by decide +kernel
theorem good45 : Good 45 := by decide +kernel
theorem good46 : Good 46 := by decide +kernel
theorem good47 : Good 47 := by decide +kernel
theorem good48 : Good 48 := by decide +kernel
theorem good49 : Good 49 := by decide +kernel
theorem good50 : Good 50 := by decide +kernel
theorem good51 : Good 51 := by decide +kernel
theorem good52 : Good 52 := by decide +kernel
theorem good53 : Good 53 := by decide +kernel
theorem good54 : Good 54 := by decide +kernel
theorem good55 : Good 55 := by decide +kernel
theorem good56 : Good 56 := by decide +kernel
theorem good57 : Good 57 := by decide +kernel
theorem good58 : Good 58 := by decide +kernel
theorem good59 : Good 59 := by decide +kernel
theorem good60 : Good 60 := by decide +kernel
theorem good61 : Good 61 := by decide +kernel
theorem good62 : Good 62 := by decide +kernel
theorem good63 : Good 63 := by decide +kernel
theorem good64 : Good 64 := by decide +kernel
theorem good65 : Good 65 := by decide +kernel
theorem good66 : Good 66 := by decide +kernel
theorem good67 : Good 67 := by decide +kernel
theorem good68 : Good 68 := by decide +kernel
theorem good69 : Good 69 := by decide +kernel
theorem good70 : Good 70 := by decide +kernel
theorem good71 : Good 71 := by decide +kernel
theorem good72 : Good 72 := by decide +kernel
theorem good73 : Good 73 := by decide +kernel
theorem good74 : Good 74 := by decide +kernel
theorem good75 : Good 75 := by decide +kernel
theorem good76 : Good 76 := by decide +kernel
theorem good77 : Good 77 := by decide +kernel
theorem good78 : Good 78 := by decide +kernel
theorem good79 : Good 79 := by decide +kernel
theorem good80 : Good 80 := by decide +kernel
theorem good81 : Good 81 := by decide +kernel
theorem good82 : Good 82 := by decide +kernel
theorem good83 : Good 83 := by decide +kernel
theorem good84 : Good 84 := by decide +kernel
theorem good85 : Good 85 := by decide +kernel
theorem good86 : Good 86 := by decide +kernel
theorem good87 : Good 87 := by decide +kernel
theorem good88 : Good 88 := by decide +kernel
theorem good89 : Good 89 := by decide +kernel
theorem good90 : Good 90 := by decide +kernel
theorem good91 : Good 91 := by decide +kernel
theorem good92 : Good 92 := by decide +kernel
theorem good93 : Good 93 := by decide +kernel
theorem good94 : Good 94 := by decide +kernel
theorem good95 : Good 95 := by decide +kernel
theorem good96 : Good 96 := by decide +kernel
theorem good97 : Good 97 := by decide +kernel
theorem good98 : Good 98 := by decide +kernel
theorem good99 : Good 99 := by decide +kernel
theorem good100 : Good 100 := by decide +kernel
theorem good101 : Good 101 := by decide +kernel
theorem good102 : Good 102 := by decide +kernel
theorem good103 : Good 103 := by decide +kernel
theorem good104 : Good 104 := by decide +kernel
theorem good105 : Good 105 := by decide +kernel
theorem good106 : Good 106 := by decide +kernel
theorem good107 : Good 107 := by decide +kernel
theorem good108 : Good 108 := by decide +kernel
theorem good109 : Good 109 := by decide +kernel
theorem good110 : Good 110 := by decide +kernel
theorem good111 : Good 111 := by decide +kernel
theorem good112 : Good 112 := by decide +kernel
theorem good113 : Good 113 := by decide +kernel
theorem good114 : Good 114 := by decide +kernel
theorem good115 : Good 115 := by decide +kernel
theorem good116 : Good 116 := by decide +kernel
theorem good117 : Good 117 := by decide +kernel
theorem good118 : Good 118 := by decide +kernel
theorem good119 : Good 119 := by decide +kernel
theorem good120 : Good 120 := by decide +kernel
theorem good121 : Good 121 := by decide +kernel
theorem good122 : Good 122 := by decide +kernel
theorem good123 : Good 123 := by decide +kernel
theorem good124 : Good 124 := by decide +kernel
theorem good125 : Good 125 := by decide +kernel
theorem good126 : Good 126 := by decide +kernel
theorem good127 : Good 127 := by decide +kernel
theorem good128 : Good 128 := by decide +kernel
theorem good129 : Good 129 := by decide +kernel
theorem good130 : Good 130 := by decide +kernel
theorem good131 : Good 131 := by decide +kernel
theorem good132 : Good 132 := by decide +kernel
theorem good133 : Good 133 := by decide +kernel
theorem good134 : Good 134 := by decide +kernel
theorem good135 : Good 135 := by decide +kernel
theorem good136 : Good 136 := by decide +kernel
theorem good137 : Good 137 := by decide +kernel
theorem good138 : Good 138 := by decide +kernel
theorem good139 : Good 139 := by decide +kernel
theorem good140 : Good 140 := by decide +kernel
theorem good141 : Good 141 := by decide +kernel
theorem good142 : Good 142 := by decide +kernel
theorem good143 : Good 143 := by decide +kernel
theorem good144 : Good 144 := by decide +kernel
theorem good145 : Good 145 := by decide +kernel
theorem good146 : Good 146 := by decide +kernel
theorem good147 : Good 147 := by decide +kernel
theorem good148 : Good 148 := by decide +kernel
theorem good149 : Good 149 := by decide +kernel
theorem good150 : Good 150 := by decide +kernel
theorem good151 : Good 151 := by decide +kernel
theorem good152 : Good 152 := by decide +kernel
theorem good153 : Good 153 := by decide +kernel
theorem good154 : Good 154 := by decide +kernel
theorem good155 : Good 155 := by decide +kernel
theorem good156 : Good 156 := by decide +kernel
theorem good157 : Good 157 := by decide +kernel
theorem good158 : Good 158 := by decide +kernel
theorem good159 : Good 159 := by decide +kernel
theorem good160 : Good 160 := by decide +kernel
theorem good161 : Good 161 := by decide +kernel
theorem good162 : Good 162 := by decide +kernel
theorem good163 : Good 163 := by decide +kernel
theorem good164 : Good 164 := by decide +kernel
theorem good165 : Good 165 := by decide +kernel
theorem good166 : Good 166 := by decide +kernel
theorem good167 : Good 167 := by decide +kernel
theorem good168 : Good 168 := by decide +kernel
theorem good169 : Good 169 := by decide +kernel
theorem good170 : Good 170 := by decide +kernel
theorem good171 : Good 171 := by decide +kernel
theorem good172 : Good 172 := by decide +kernel
theorem good173 : Good 173 := by decide +kernel
theorem good174 : Good 174 := by decide +kernel
theorem good175 : Good 175 := by decide +kernel
theorem good176 : Good 176 := by decide +kernel
theorem good177 : Good 177 := by decide +kernel
theorem good178 : Good 178 := by decide +kernel
theorem good179 : Good 179 := by decide +kernel
theorem good180 : Good 180 := by decide +kernel
theorem good181 : Good 181 := by decide +kernel
theorem good182 : Good 182 := by decide +kernel
theorem good183 : Good 183 := by decide +kernel
theorem good184 : Good 184 := by decide +kernel
theorem good185 : Good 185 := by decide +kernel
theorem good186 : Good 186 := by decide +kernel
theorem good187 : Good 187 := by decide +kernel
theorem good188 : Good 188 := by decide +kernel
theorem good189 : Good 189 := by decide +kernel
theorem good190 : Good 190 := by decide +kernel
theorem good191 : Good 191 := by decide +kernel
theorem allGood (k : A54) : Good k := by
  fin_cases k
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13
  · exact good14
  · exact good15
  · exact good16
  · exact good17
  · exact good18
  · exact good19
  · exact good20
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good25
  · exact good26
  · exact good27
  · exact good28
  · exact good29
  · exact good30
  · exact good31
  · exact good32
  · exact good33
  · exact good34
  · exact good35
  · exact good36
  · exact good37
  · exact good38
  · exact good39
  · exact good40
  · exact good41
  · exact good42
  · exact good43
  · exact good44
  · exact good45
  · exact good46
  · exact good47
  · exact good48
  · exact good49
  · exact good50
  · exact good51
  · exact good52
  · exact good53
  · exact good54
  · exact good55
  · exact good56
  · exact good57
  · exact good58
  · exact good59
  · exact good60
  · exact good61
  · exact good62
  · exact good63
  · exact good64
  · exact good65
  · exact good66
  · exact good67
  · exact good68
  · exact good69
  · exact good70
  · exact good71
  · exact good72
  · exact good73
  · exact good74
  · exact good75
  · exact good76
  · exact good77
  · exact good78
  · exact good79
  · exact good80
  · exact good81
  · exact good82
  · exact good83
  · exact good84
  · exact good85
  · exact good86
  · exact good87
  · exact good88
  · exact good89
  · exact good90
  · exact good91
  · exact good92
  · exact good93
  · exact good94
  · exact good95
  · exact good96
  · exact good97
  · exact good98
  · exact good99
  · exact good100
  · exact good101
  · exact good102
  · exact good103
  · exact good104
  · exact good105
  · exact good106
  · exact good107
  · exact good108
  · exact good109
  · exact good110
  · exact good111
  · exact good112
  · exact good113
  · exact good114
  · exact good115
  · exact good116
  · exact good117
  · exact good118
  · exact good119
  · exact good120
  · exact good121
  · exact good122
  · exact good123
  · exact good124
  · exact good125
  · exact good126
  · exact good127
  · exact good128
  · exact good129
  · exact good130
  · exact good131
  · exact good132
  · exact good133
  · exact good134
  · exact good135
  · exact good136
  · exact good137
  · exact good138
  · exact good139
  · exact good140
  · exact good141
  · exact good142
  · exact good143
  · exact good144
  · exact good145
  · exact good146
  · exact good147
  · exact good148
  · exact good149
  · exact good150
  · exact good151
  · exact good152
  · exact good153
  · exact good154
  · exact good155
  · exact good156
  · exact good157
  · exact good158
  · exact good159
  · exact good160
  · exact good161
  · exact good162
  · exact good163
  · exact good164
  · exact good165
  · exact good166
  · exact good167
  · exact good168
  · exact good169
  · exact good170
  · exact good171
  · exact good172
  · exact good173
  · exact good174
  · exact good175
  · exact good176
  · exact good177
  · exact good178
  · exact good179
  · exact good180
  · exact good181
  · exact good182
  · exact good183
  · exact good184
  · exact good185
  · exact good186
  · exact good187
  · exact good188
  · exact good189
  · exact good190
  · exact good191
noncomputable def perm54 (k : A54) : V ≃ V :=
  Equiv.ofBijective (fn k) ⟨(allGood k).1,Finite.injective_iff_surjective.mp (allGood k).1⟩
def Step (r : R54) := ∀ x : V, (∀ v : V, (mask r).testBit v.val = true → ¬G x v) →
  ∀ v : V, ((mask r).testBit v.val = true ∨ v = x) ↔
    (mask (nxt r x)).testBit (fn (lab r x) v).val = true
instance (r : R54) : Decidable (Step r) := by unfold Step; infer_instance
theorem step0 : Step 0 := by decide +kernel
theorem step1 : Step 1 := by decide +kernel
theorem step2 : Step 2 := by decide +kernel
theorem step3 : Step 3 := by decide +kernel
theorem step4 : Step 4 := by decide +kernel
theorem step5 : Step 5 := by decide +kernel
theorem step6 : Step 6 := by decide +kernel
theorem step7 : Step 7 := by decide +kernel
theorem step8 : Step 8 := by decide +kernel
theorem step9 : Step 9 := by decide +kernel
theorem step10 : Step 10 := by decide +kernel
theorem step11 : Step 11 := by decide +kernel
theorem step12 : Step 12 := by decide +kernel
theorem step13 : Step 13 := by decide +kernel
theorem step14 : Step 14 := by decide +kernel
theorem step15 : Step 15 := by decide +kernel
theorem step16 : Step 16 := by decide +kernel
theorem step17 : Step 17 := by decide +kernel
theorem step18 : Step 18 := by decide +kernel
theorem step19 : Step 19 := by decide +kernel
theorem step20 : Step 20 := by decide +kernel
theorem step21 : Step 21 := by decide +kernel
theorem step22 : Step 22 := by decide +kernel
theorem step23 : Step 23 := by decide +kernel
theorem step24 : Step 24 := by decide +kernel
theorem step25 : Step 25 := by decide +kernel
theorem step26 : Step 26 := by decide +kernel
theorem step27 : Step 27 := by decide +kernel
theorem step28 : Step 28 := by decide +kernel
theorem step29 : Step 29 := by decide +kernel
theorem step30 : Step 30 := by decide +kernel
theorem step31 : Step 31 := by decide +kernel
theorem step32 : Step 32 := by decide +kernel
theorem step33 : Step 33 := by decide +kernel
theorem step34 : Step 34 := by decide +kernel
theorem step35 : Step 35 := by decide +kernel
theorem step36 : Step 36 := by decide +kernel
theorem step37 : Step 37 := by decide +kernel
theorem step38 : Step 38 := by decide +kernel
theorem step39 : Step 39 := by decide +kernel
theorem step40 : Step 40 := by decide +kernel
theorem step41 : Step 41 := by decide +kernel
theorem step42 : Step 42 := by decide +kernel
theorem step43 : Step 43 := by decide +kernel
theorem step44 : Step 44 := by decide +kernel
theorem step45 : Step 45 := by decide +kernel
theorem step46 : Step 46 := by decide +kernel
theorem step47 : Step 47 := by decide +kernel
theorem step48 : Step 48 := by decide +kernel
theorem step49 : Step 49 := by decide +kernel
theorem step50 : Step 50 := by decide +kernel
theorem step51 : Step 51 := by decide +kernel
theorem step52 : Step 52 := by decide +kernel
theorem step53 : Step 53 := by decide +kernel
theorem allSteps (r : R54) : Step r := by
  fin_cases r
  · exact step0
  · exact step1
  · exact step2
  · exact step3
  · exact step4
  · exact step5
  · exact step6
  · exact step7
  · exact step8
  · exact step9
  · exact step10
  · exact step11
  · exact step12
  · exact step13
  · exact step14
  · exact step15
  · exact step16
  · exact step17
  · exact step18
  · exact step19
  · exact step20
  · exact step21
  · exact step22
  · exact step23
  · exact step24
  · exact step25
  · exact step26
  · exact step27
  · exact step28
  · exact step29
  · exact step30
  · exact step31
  · exact step32
  · exact step33
  · exact step34
  · exact step35
  · exact step36
  · exact step37
  · exact step38
  · exact step39
  · exact step40
  · exact step41
  · exact step42
  · exact step43
  · exact step44
  · exact step45
  · exact step46
  · exact step47
  · exact step48
  · exact step49
  · exact step50
  · exact step51
  · exact step52
  · exact step53
theorem orbit (I : Finset V) (hind : ∀ a ∈ I, ∀ b ∈ I, ¬G a b) :
    ∃ r : R54, ∃ e : V ≃ V, Auto e ∧ I.image e = rep r := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0, Equiv.refl V, fun _ _ => Iff.rfl, ?_⟩
    have hz : rep 0 = ∅ := by decide +kernel
    simp [hz]
  | @insert x I hx ih =>
    obtain ⟨r,e,hg,he⟩ := ih (fun a ha b hb =>
      hind a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
    let y := e x
    have free : ∀ v : V, (mask r).testBit v.val = true → ¬G y v := by
      intro v hv
      have m : v ∈ rep r := by simpa [rep,members] using hv
      rw [← he] at m
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp m
      exact fun ha => hind x (Finset.mem_insert_self _ _) u (Finset.mem_insert_of_mem hu) ((hg x u).mp ha)
    let k := lab r y
    let f := perm54 k
    have eqStep (v : V) : v ∈ insert y (rep r) ↔ f v ∈ rep (nxt r y) := by
      have point := allSteps r y free v
      change v ∈ insert y (rep r) ↔ fn (lab r y) v ∈ rep (nxt r y)
      simpa only [Finset.mem_insert,rep,members,Finset.mem_filter,Finset.mem_univ,true_and,or_comm] using point
    refine ⟨nxt r y, e.trans f, fun u v => ((allGood k).2 (e u) (e v)).trans (hg u v), ?_⟩
    ext v
    constructor
    · intro hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      apply (eqStep (e u)).mp
      rcases Finset.mem_insert.mp hu with eq | mem
      · subst u; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rw [← he]
        exact Finset.mem_image.mpr ⟨u,mem,rfl⟩
    · intro hv
      obtain ⟨b,rfl⟩ := f.surjective v
      have d := (eqStep b).mpr hv
      rcases Finset.mem_insert.mp d with eq | mem
      · subst b
        exact Finset.mem_image.mpr ⟨x,Finset.mem_insert_self _ _,rfl⟩
      · rw [← he] at mem
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp mem
        exact Finset.mem_image.mpr ⟨u,Finset.mem_insert_of_mem hu,rfl⟩

end Grant18948.Orbit54
