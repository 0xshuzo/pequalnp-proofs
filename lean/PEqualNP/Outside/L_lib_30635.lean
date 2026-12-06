import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30635

def baseList : List (List ℕ) :=
  [[1, 9], [2, 11], [3, 13], [4, 15], [5, 16], [6, 17], [7, 19], [8, 21],
   [0, 1], [1, 10], [1, 2], [2, 12], [2, 3], [3, 14], [3, 4], [4, 5],
   [5, 6], [6, 18], [6, 7], [7, 20], [7, 8], [8, 22], [0, 8]]

def baseAdj : Nat :=
  0x101004001000000018000100080000000c000040040000000600000003000000018000040080000000c000010040000000600000402000000030020010000080080000200400001002000008010000020080000080400000202

def baseDom : Nat :=
  0x3ffefe001ffeff006ffe7f0067ff7f007bff3f0079ffbf007eff9f007f7fcf007fbfe7007f9ff7007feff3007fe7fb007ffbf9007ff9fd007ffefc005ffe7f0077ff3f007dff9f007effcf007f7fe7007fdff3007ff7f9007ffdfc

inductive Cert where
  | leaf (mA mB : Nat)
  | split (v mask : Nat) (cIn cOut : Cert)
  | cuts (cs : List (Nat × Nat × Nat × Nat)) (tail : Cert)

def maskRow (dom v keepMask : Nat) : Nat :=
  let row := (dom >>> (v <<< 5)) &&& 0x7fffff
  let drop := row &&& (0x7fffff ^^^ keepMask)
  dom ^^^ (drop <<< (v <<< 5))

def closed (dom mask : Nat) : Nat → Bool
  | 0 => true
  | u + 1 =>
    (match Nat.beq ((mask >>> u) &&& 1) 0 with
     | true => true
     | false =>
       !(Nat.beq ((baseAdj >>> (u <<< 5)) &&& mask) 0) ||
       Nat.beq (((dom >>> (u <<< 5)) &&& 0x7fffff) &&& (0x7fffff ^^^ mask)) 0) &&
    closed dom mask u

def checkLeaf (dom mA mB : Nat) : Bool :=
  Nat.beq (mA &&& mB) 0 &&
  Nat.blt mA 8388608 && Nat.blt mB 8388608 &&
  Nat.beq ((mA >>> 13) &&& 1) 1 && Nat.beq ((mB >>> 19) &&& 1) 1 &&
  closed dom mA 23 && closed dom mB 23

def checkCuts (dom : Nat) : List (Nat × Nat × Nat × Nat) → Option Nat
  | [] => some dom
  | (v, mask, mA, mB) :: rest =>
    match Nat.blt v 23 && checkLeaf (maskRow dom v mask) mA mB with
    | true => checkCuts (maskRow dom v (0x7fffff ^^^ mask)) rest
    | false => none

def verify (dom : Nat) : Cert → Bool
  | Cert.leaf mA mB => checkLeaf dom mA mB
  | Cert.split v mask cIn cOut =>
    Nat.blt v 23 &&
    verify (maskRow dom v mask) cIn &&
    verify (maskRow dom v (0x7fffff ^^^ mask)) cOut
  | Cert.cuts cs tail =>
    match checkCuts dom cs with
    | none => false
    | some dom' => verify dom' tail

def baseCheck : Bool :=
  (List.range 23).all fun u =>
    Nat.ble (baseList.getD u []).length 2 &&
    (List.range 23).all fun w =>
      (!(Nat.beq ((baseAdj >>> ((u <<< 5) + w)) &&& 1) 1) || (baseList.getD u []).contains w) &&
      (Nat.beq w u || (baseList.getD u []).contains w || Nat.beq ((baseDom >>> ((u <<< 5) + w)) &&& 1) 1)

def AdjOk (M : List (List ℕ)) (adj : Nat) : Prop :=
  ∀ u w : ℕ, u < 23 → w < 23 → adj.testBit ((u <<< 5) + w) = true → w ∈ M.getD u []

def DomOk (M : List (List ℕ)) (dom : Nat) : Prop :=
  ∀ u : ℕ, u < 23 → ∃ w : ℕ, w < 23 ∧ dom.testBit ((u <<< 5) + w) = true ∧ w ∈ M.getD u []

def GoalProp (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 19 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

noncomputable def mkWalk (M : List (List ℕ)) (mask : Nat)
    (hstep : ∀ u : ℕ, u < 23 → mask.testBit u = true →
      ∃ w : ℕ, w < 23 ∧ mask.testBit w = true ∧ w ∈ M.getD u [])
    (s : Nat) (hs : s < 23 ∧ mask.testBit s = true) :
    ℕ → { u : ℕ // u < 23 ∧ mask.testBit u = true }
  | 0 => ⟨s, hs⟩
  | i + 1 =>
    let cur := mkWalk M mask hstep s hs i
    ⟨Classical.choose (hstep cur.1 cur.2.1 cur.2.2),
      (Classical.choose_spec (hstep cur.1 cur.2.1 cur.2.2)).1,
      (Classical.choose_spec (hstep cur.1 cur.2.1 cur.2.2)).2.1⟩

def cert : Cert :=
  .cuts [
    (1, 1655120, 6727341, 1655122),
    (3, 1579266, 6317813, 1579274),
    (3, 65600, 6710965, 1644874),
    (3, 8192, 8200, 8380407),
    (4, 26117, 26133, 8362474),
    (4, 6291584, 6317717, 2070890),
    (4, 393216, 6710933, 1677674),
    (5, 1612042, 6383317, 1612074),
    (6, 91669, 91733, 8296874),
    (6, 6291456, 6383189, 2005418),
    (7, 524288, 1489274, 524416),
    (8, 1654864, 6725807, 1655120),
    (8, 32768, 6710957, 1671504),
    (8, 131072, 6645437, 1704256),
    (9, 6815873, 1489274, 6816385),
    (10, 6816385, 1489274, 6817409),
    (11, 1573122, 6301437, 1575170),
    (11, 82000, 6727341, 1657170),
    (11, 32768, 6710957, 1673554),
    (11, 131072, 6645437, 1706306),
    (12, 1575170, 6301437, 1579266),
    (12, 82000, 6727341, 1661266),
    (12, 32768, 6710957, 1677650),
    (12, 131072, 6645437, 1710402),
    (14, 9733, 26117, 8362490),
    (14, 6684832, 6710949, 1677658),
    (14, 32768, 6743717, 1644890),
    (14, 65536, 6776485, 1612122),
    (15, 1579274, 6317813, 1612042),
    (15, 65600, 6710965, 1677642),
    (15, 131072, 6645429, 1743178),
    (16, 26133, 91669, 8296938),
    (16, 6291584, 6383253, 2005354),
    (16, 393216, 6776469, 1612138),
    (17, 1612074, 6383317, 1743146),
    (18, 1743146, 6383317, 2005290),
    (20, 606288, 434607, 1654864),
    (20, 131104, 6612621, 1769584),
    (20, 32768, 6710957, 1671248),
    (20, 262144, 6514365, 1835072),
    (21, 524416, 1489274, 2621568),
    (22, 2621568, 1489274, 6815872),
    (0, 6815872, 1489274, 6815873),
    (1, 131104, 6612621, 1769842),
    (1, 128, 6776381, 1573314),
    (1, 32768, 6710957, 1671506),
    (2, 6817409, 1489274, 6817413),
    (3, 128, 6776373, 1579466),
    (3, 131072, 6645429, 1710410),
    (3, 262144, 6514357, 1841482),
    (7, 1048640, 6776381, 1573056),
    (8, 32, 6612621, 1769840),
    (8, 128, 6776381, 1573312),
    (8, 262144, 6514365, 1835328),
    (8, 2097152, 4718335, 3670272),
    (11, 32, 6612621, 1771890),
    (11, 128, 6776381, 1575362),
    (11, 262144, 6514365, 1837378),
    (12, 32, 6612621, 1775986),
    (12, 128, 6776381, 1579458),
    (12, 262144, 6514365, 1841474),
    (14, 64, 6317765, 1677594),
    (15, 128, 6776373, 1612234),
    (15, 262144, 6514357, 1874250),
    (7, 458800, 6350349, 2031856)
  ] (
    .split 14 2306 (
      .cuts [
        (0, 1544312, 26886, 8360185),
        (7, 32780, 6323971, 2064636),
        (7, 4096, 26886, 2068728),
        (9, 1544312, 26886, 8360697),
        (10, 1544312, 26886, 8361721),
        (11, 8192, 26882, 8361725),
        (12, 8192, 30978, 8357629),
        (15, 8196, 40972, 8347635),
        (15, 16384, 57352, 8331251),
        (16, 8, 73752, 8314851),
        (16, 4096, 94228, 8294379),
        (16, 32768, 106520, 8282083),
        (17, 8212, 139324, 8249283),
        (18, 8212, 401468, 7987139),
        (18, 16384, 417848, 7970755),
        (18, 65536, 467000, 7921603),
        (20, 12, 6323971, 2064508),
        (20, 4096, 26886, 2068600),
        (21, 1544312, 26886, 4165880),
        (22, 1544312, 26886, 8360184),
        (0, 256, 6319870, 1573121),
        (1, 512, 6319357, 1573634),
        (6, 40, 8312, 8380291),
        (6, 4096, 28788, 8359819),
        (6, 32768, 41080, 8347523),
        (6, 131072, 139384, 8249219),
        (6, 262144, 270456, 8118147),
        (7, 16384, 24824, 8363779),
        (8, 4194304, 2125567, 5767424),
        (2, 426016, 1128794, 7243429),
        (9, 8192, 6726313, 1662294),
        (10, 8192, 6727337, 1661270),
        (7, 2, 434350, 7954257)
      ] (
        .split 6 258 (
          .cuts [
            (0, 2048, 90454, 8296617),
            (1, 8192, 24946, 8298125),
            (7, 2048, 26868, 8296203),
            (9, 2048, 90454, 8297129),
            (10, 2048, 8574, 8298113),
            (11, 512, 6317309, 1641218),
            (11, 2097152, 4204285, 3754242),
            (12, 512, 6317309, 1645314),
            (12, 2097152, 4204285, 3758338),
            (15, 512, 6317301, 1678090),
            (15, 2097152, 4220661, 3774730),
            (18, 512, 6382805, 2005802),
            (18, 2097152, 4286165, 4102442),
            (21, 6, 2531502, 5857105),
            (21, 2048, 2533548, 5855057),
            (21, 16384, 2121976, 6266627),
            (22, 6, 6725806, 1656657),
            (22, 2048, 6727852, 1656657),
            (11, 1, 6317820, 1640707),
            (11, 4194304, 2107133, 5851394),
            (12, 1, 6317820, 1644803),
            (12, 4194304, 2107133, 5855490),
            (15, 1, 6317812, 1677579),
            (15, 4194304, 2123509, 5871882),
            (18, 1, 6383316, 2005291),
            (18, 4194304, 2189013, 6199594),
            (2, 86352, 437290, 7951317),
            (9, 4, 6300413, 2088194),
            (9, 256, 402494, 7930817)
          ] (
            .leaf 6316793 2071814)) (
          .cuts [
            (8, 12, 7437907, 950700),
            (8, 4096, 7433815, 954792),
            (12, 1536, 1146704, 7241903),
            (15, 1536, 42508, 8346099),
            (20, 1536, 6322435, 2066044),
            (1, 4104, 1077108, 7245963),
            (2, 2, 1081208, 7241863),
            (8, 2560, 6726827, 1661780),
            (8, 1024, 7436371, 952236),
            (14, 256, 24832, 8363775),
            (16, 256, 74008, 8314595),
            (16, 1048576, 1122584, 7266019),
            (20, 6293507, 8696, 8379907),
            (6, 1048576, 1056888, 7331715),
            (10, 256, 10364, 8296321)
          ] (
            .leaf 6389329 1999278)))) (
      .split 14 4096 (
        .cuts [
          (10, 1540472, 28676, 8357881)
        ] (
          .leaf 6323713 2064894)) (
        .split 14 524288 (
          .cuts [
            (0, 16384, 1489274, 6832257),
            (2, 16384, 1489274, 6833797),
            (3, 16384, 24584, 8364023),
            (6, 32768, 122960, 8265647),
            (7, 16384, 1456506, 540800),
            (10, 16384, 1456506, 6833793),
            (16, 32768, 122896, 8265711),
            (21, 16384, 1456506, 2637952),
            (22, 16384, 1456506, 6832256)
          ] (
            .split 12 1537 (
              .cuts [
                (6, 40, 8312, 8281987),
                (6, 131072, 139384, 8150915),
                (6, 262144, 270456, 7888771),
                (7, 8204, 8444, 7888643),
                (7, 32768, 41208, 7888643),
                (9, 426024, 1145174, 7242409),
                (10, 426024, 1145174, 7243433),
                (15, 8196, 40972, 8347635),
                (15, 16384, 57352, 8331251),
                (16, 8, 73752, 8314851),
                (18, 8212, 401468, 7987139),
                (18, 16384, 417848, 7970755),
                (18, 65536, 467000, 7921603),
                (21, 8316, 2105596, 5857027),
                (21, 32768, 2138360, 5857027),
                (21, 65536, 2171128, 5791491),
                (21, 131072, 2236664, 5857027),
                (21, 262144, 2367736, 5857027),
                (22, 8316, 6299900, 1662723),
                (22, 32768, 6332664, 1662723),
                (22, 65536, 6365432, 1597187),
                (22, 131072, 6430968, 1662723),
                (22, 262144, 6562040, 1662723),
                (0, 426024, 1145174, 7241897),
                (2, 426016, 1128794, 7259813),
                (9, 8192, 6726313, 1662294),
                (10, 8192, 6727337, 1661270),
                (21, 2, 2531502, 5857105),
                (22, 2, 6725806, 1662801),
                (7, 2, 434350, 7954257)
              ] (
                .split 6 258 (
                  .cuts [
                    (0, 1054720, 90454, 8296617),
                    (1, 8193, 90451, 8298156),
                    (7, 2048, 26868, 8296203),
                    (7, 4096, 90454, 2005160),
                    (9, 1054720, 90454, 8297129),
                    (10, 1054720, 8574, 8314497),
                    (15, 2097152, 4220661, 3774730),
                    (18, 2097152, 4286165, 4102442),
                    (21, 2048, 2533548, 5855057),
                    (21, 4096, 2535592, 5850961),
                    (21, 1048576, 8574, 4079744),
                    (22, 2048, 6727852, 1660753),
                    (22, 4096, 6729896, 1656657),
                    (22, 1048576, 8574, 8274048),
                    (0, 65872, 6727342, 1655121),
                    (12, 1, 6301436, 1661187),
                    (12, 512, 6300925, 1661698),
                    (15, 1, 6317812, 1677579),
                    (15, 512, 6317301, 1678090),
                    (15, 4194304, 2123509, 5871882),
                    (18, 1, 6383316, 2005291),
                    (18, 512, 6382805, 2005802),
                    (18, 4194304, 2189013, 6199594),
                    (9, 84, 6300413, 2088194)
                  ] (
                    .leaf 402494 7947201)) (
                  .split 12 1 (
                    .cuts [
                      (15, 1536, 42508, 8346099),
                      (18, 1536, 403004, 7985603),
                      (22, 1536, 6301436, 1661187),
                      (16, 256, 90391, 8296680)
                    ] (
                      .split 15 1 (
                        .cuts [
                          (22, 1048576, 40975, 8339696),
                          (6, 1048576, 1139031, 7248040),
                          (10, 1048832, 6306040, 1623809)
                        ] (
                          .leaf 97873 8290734)) (
                        .cuts [
                          (18, 1, 417847, 7968968),
                          (20, 6297610, 26613, 8361994),
                          (6, 1048576, 1074805, 7248266),
                          (10, 1048832, 14456, 8308609)
                        ] (
                          .leaf 97905 8290702)))) (
                    .cuts [
                      (8, 7680, 6725807, 1662800),
                      (8, 8192, 1146704, 7241903),
                      (15, 4194304, 4235532, 4153075),
                      (16, 6146, 97810, 8290796),
                      (16, 256, 4268316, 4120291),
                      (18, 4194304, 4596028, 3792579),
                      (20, 2104835, 4203004, 4185603),
                      (20, 8192, 1146450, 7242156),
                      (1, 8192, 25074, 8363533),
                      (6, 2048, 26740, 8361867),
                      (6, 4096, 97874, 8290732),
                      (7, 7681, 5251452, 941699),
                      (8, 12, 1057148, 7265923),
                      (10, 6144, 1057150, 7265921),
                      (15, 1, 40975, 8347632),
                      (15, 512, 41486, 8340976),
                      (15, 1024, 41998, 8339952)
                    ] (
                      .leaf 4220661 3774730))))) (
              .split 12 8192 (
                .cuts [
                  (6, 6146, 96338, 8292269),
                  (6, 256, 96594, 8292013),
                  (6, 1048576, 1145170, 7243437),
                  (8, 4194304, 401528, 7881088),
                  (10, 1048832, 401528, 7882625),
                  (11, 6292993, 401528, 7884675),
                  (16, 6146, 96274, 8292333),
                  (16, 256, 96530, 8292077),
                  (1, 6292993, 401528, 7882627),
                  (2, 1048834, 6799097, 1589510),
                  (2, 6144, 401528, 7888775)
                ] (
                  .split 16 8 (
                    .cuts [
                      (0, 426080, 73752, 8307169),
                      (2, 426080, 73752, 8314855),
                      (7, 43018, 436394, 7952213),
                      (8, 5636, 6727851, 1660756),
                      (8, 2048, 6729899, 1658708),
                      (9, 434216, 6726313, 1662294),
                      (9, 2048, 6728361, 1660246),
                      (10, 434216, 6727337, 1661270),
                      (10, 2048, 6729385, 1659222),
                      (10, 4096, 6731433, 1657174),
                      (15, 8196, 40972, 8341489),
                      (15, 1024, 44042, 8344565),
                      (15, 16384, 57352, 8331255),
                      (15, 2097152, 2138376, 6250231),
                      (21, 434222, 2531502, 5850961),
                      (22, 434222, 6725806, 1656657),
                      (22, 3072, 6728874, 1659733),
                      (22, 4096, 6729896, 1658711),
                      (0, 8200, 6725801, 1662806),
                      (0, 2048, 6727849, 1660758),
                      (15, 1, 40975, 8341232),
                      (15, 512, 43530, 8345077)
                    ] (
                      .leaf 4235528 4153079)) (
                    .cuts [
                      (2, 65552, 434280, 7954327),
                      (7, 32768, 6694509, 1687696),
                      (9, 65552, 434280, 7947153),
                      (10, 65552, 434280, 7948177)
                    ] (
                      .split 6 40 (
                        .cuts [
                          (2, 393216, 8312, 8347527),
                          (9, 393216, 8312, 8340353),
                          (10, 393216, 8312, 8341377)
                        ] (
                          .split 6 8 (
                            .cuts [
                              (0, 32800, 73816, 8307105),
                              (2, 32800, 73816, 8314791),
                              (7, 10250, 403642, 7952197),
                              (8, 5636, 6695099, 1660740),
                              (8, 2048, 6697147, 1658692),
                              (9, 8232, 6693561, 1662278),
                              (9, 2048, 6695609, 1660230),
                              (9, 32768, 6726329, 1662278),
                              (10, 8232, 6694585, 1661254),
                              (10, 2048, 6696633, 1659206),
                              (10, 4096, 6698681, 1657158),
                              (10, 32768, 6727353, 1661254),
                              (15, 8196, 40972, 8341489),
                              (15, 1024, 44042, 8344565),
                              (15, 16384, 57352, 8331255),
                              (15, 2097152, 2138376, 6250231),
                              (21, 8238, 2498750, 5883713),
                              (21, 32768, 2531512, 5857095),
                              (22, 8238, 6693054, 1656641),
                              (22, 3072, 6696122, 1659717),
                              (22, 4096, 6697144, 1658695),
                              (22, 32768, 6725816, 1662791),
                              (0, 8200, 6693049, 1662790),
                              (0, 2048, 6695097, 1660742),
                              (15, 1, 40975, 8341232),
                              (15, 512, 43530, 8345077)
                            ] (
                              .leaf 4235528 4153079)) (
                            .cuts [
                              (3, 6292997, 24688, 8331151),
                              (15, 6292997, 24688, 8363919),
                              (2, 96, 57352, 8331255)
                            ] (
                              .leaf 8296 8380311)))) (
                        .cuts [
                          (3, 6292997, 417904, 7937935),
                          (10, 32768, 401512, 7980945),
                          (15, 6292997, 417904, 7970703),
                          (2, 393312, 57352, 8331255)
                        ] (
                          .leaf 6700777 1687830)))))) (
                .cuts [
                  (6, 40, 8312, 8281987),
                  (6, 131072, 139384, 8150915),
                  (6, 262144, 270456, 7888771),
                  (7, 9741, 9981, 7887106),
                  (10, 426024, 1145174, 7243433),
                  (15, 9733, 42509, 8346098),
                  (15, 16384, 57352, 8331251),
                  (16, 8, 73752, 8314851),
                  (21, 426024, 1145174, 3047592),
                  (2, 426016, 1128794, 7259813),
                  (10, 8192, 6727337, 1661270),
                  (21, 8192, 2531496, 5857111),
                  (7, 2, 434350, 7954257)
                ] (
                  .split 15 2097152 (
                    .cuts [
                      (7, 4194304, 4220661, 3774730),
                      (10, 1114448, 440488, 7948113),
                      (16, 2, 73758, 8314849),
                      (16, 256, 74014, 8314593),
                      (16, 1048576, 1122590, 7266017),
                      (6, 6144, 6389329, 1999278)
                    ] (
                      .leaf 1057150 7331457)) (
                    .cuts [
                      (12, 2097152, 4236813, 4151794),
                      (21, 1621, 2107133, 5888258),
                      (21, 2, 2531502, 5857105),
                      (21, 65536, 2171128, 5824259),
                      (21, 1048576, 4235279, 4145392),
                      (6, 2, 90198, 4102312),
                      (6, 256, 90455, 4102312),
                      (6, 1048576, 1139031, 3053736),
                      (10, 1048832, 2111736, 5818113)
                    ] (
                      .leaf 4292177 4096430))))))) (
          .cuts [
            (0, 497784, 1073414, 7313657),
            (1, 8192, 1073410, 7315197),
            (6, 2048, 92244, 8296363),
            (7, 38922, 1074949, 1022202),
            (8, 8196, 1073412, 7315195),
            (8, 1536, 1074948, 7313659),
            (8, 2048, 1075460, 7313147),
            (9, 497784, 1073414, 7314169),
            (10, 497784, 1073414, 7315193),
            (11, 8192, 1075458, 7313149),
            (12, 8192, 1079554, 7309053),
            (12, 2097152, 4220669, 3676418),
            (15, 8196, 40972, 8347635),
            (15, 16384, 57352, 8331251),
            (15, 2097152, 4220661, 3774730),
            (16, 2, 90134, 8296936),
            (16, 8, 73752, 8314851),
            (16, 2048, 92180, 8296427),
            (16, 4096, 94228, 8294379),
            (16, 32768, 106520, 8282083),
            (17, 8212, 139324, 8249283),
            (18, 8212, 401468, 7987139),
            (18, 16384, 417848, 7970755),
            (18, 65536, 467000, 7921603),
            (18, 2097152, 4286165, 4102442),
            (20, 8199, 1073159, 7313912),
            (20, 512, 1073670, 7313912),
            (20, 1024, 1074182, 7313912),
            (20, 2048, 1075204, 7313403),
            (20, 4096, 1077252, 7311355),
            (20, 6291456, 7366149, 1022458),
            (21, 497790, 1074945, 3119358),
            (21, 512, 1074437, 3119866),
            (21, 1024, 1073925, 3120378),
            (21, 16384, 2121976, 6266627),
            (21, 1048576, 4597311, 3752128),
            (6, 2, 90198, 8296872),
            (6, 4096, 28788, 8359819),
            (6, 32768, 41080, 8347523),
            (6, 131072, 139384, 8249219),
            (6, 262144, 270456, 8118147),
            (6, 1048576, 1056888, 7249795),
            (8, 8, 8568, 8314499),
            (8, 4096, 29172, 8293899)
          ] (
            .leaf 2105599 5849344)))))

theorem baseCheck_ok : baseCheck = true := by decide +kernel

theorem cert_ok : verify baseDom cert = true := by decide +kernel

theorem nat_beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem nat_beq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b :=
  ⟨Nat.ne_of_beq_eq_false, fun h => by
    cases hb : Nat.beq a b
    · rfl
    · exact (h (Nat.eq_of_beq_eq_true hb)).elim⟩

theorem bit_one_iff (x k : Nat) : ((x >>> k) &&& 1 = 1) ↔ x.testBit k = true := by
  rw [Nat.testBit, Nat.and_comm 1 (x >>> k), Nat.and_one_is_mod]
  have hlt : (x >>> k) % 2 < 2 := Nat.mod_lt _ (by decide)
  constructor
  · intro h
    simp [h]
  · intro h
    simp only [bne_iff_ne, ne_eq] at h
    omega

theorem testBit_allMask (w : Nat) (hw : w < 23) : (0x7fffff : Nat).testBit w = true := by
  have h : (0x7fffff : Nat) = 2 ^ 23 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hw

theorem closed_spec (dom mask : Nat) :
    ∀ n : Nat, closed dom mask n = true →
      ∀ u < n, mask.testBit u = true →
        ((baseAdj >>> (u <<< 5)) &&& mask) ≠ 0 ∨
        (((dom >>> (u <<< 5)) &&& 0x7fffff) &&& (0x7fffff ^^^ mask)) = 0
  | 0, _, _, hu, _ => by omega
  | n + 1, h, u, hu, hbit => by
    simp only [closed, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
    · exact closed_spec dom mask n h.2 u hlt hbit
    · have h1 : ((mask >>> u) &&& 1) = 1 := (bit_one_iff mask u).mpr hbit
      have hne0 : Nat.beq ((mask >>> u) &&& 1) 0 = false := by
        rw [h1]
        rfl
      rw [hne0] at h
      have h2 := h.1
      simp only [Bool.or_eq_true, Bool.not_eq_true', nat_beq_false_iff, nat_beq_iff] at h2
      exact h2

theorem exists_bit_lt (x : Nat) (hx : x ≠ 0) (hlt : x < 8388608) :
    ∃ w < 23, x.testBit w = true := by
  by_contra hno
  push Not at hno
  apply hx
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.zero_testBit]
  by_cases hw : w < 23
  · exact Bool.eq_false_iff.mpr (hno w hw)
  · apply Nat.testBit_lt_two_pow
    have hpow : 8388608 ≤ 2 ^ w :=
      le_trans (by decide : 8388608 ≤ 2 ^ 23) (Nat.pow_le_pow_right (by decide) (by omega))
    omega

theorem leaf_step (M : List (List ℕ)) (dom mask : Nat)
    (hAdj : AdjOk M baseAdj) (hDom : DomOk M dom)
    (hlt : mask < 8388608) (hcl : closed dom mask 23 = true)
    (u : Nat) (hu : u < 23) (hbit : mask.testBit u = true) :
    ∃ w : ℕ, w < 23 ∧ mask.testBit w = true ∧ w ∈ M.getD u [] := by
  rcases closed_spec dom mask 23 hcl u hu hbit with hbase | hdom
  · have hlt2 : ((baseAdj >>> (u <<< 5)) &&& mask) < 8388608 :=
      lt_of_le_of_lt Nat.and_le_right hlt
    obtain ⟨w, hw, htb⟩ := exists_bit_lt _ hbase hlt2
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at htb
    exact ⟨w, hw, htb.2, hAdj u w hu hw htb.1⟩
  · obtain ⟨w, hw, hdw, hmem⟩ := hDom u hu
    refine ⟨w, hw, ?_, hmem⟩
    cases hmw : mask.testBit w
    · exfalso
      have htb : (((dom >>> (u <<< 5)) &&& 0x7fffff) &&& (0x7fffff ^^^ mask)).testBit w = true := by
        rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor,
            testBit_allMask w hw, hdw, hmw]
        rfl
      rw [hdom, Nat.zero_testBit] at htb
      exact Bool.false_ne_true htb
    · rfl

theorem checkLeaf_sound (M : List (List ℕ)) (hAdj : AdjOk M baseAdj)
    (dom mA mB : Nat) (hDom : DomOk M dom) (h : checkLeaf dom mA mB = true) :
    GoalProp M := by
  simp only [checkLeaf, Bool.and_eq_true, nat_beq_iff, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hdisj, hltA⟩, hltB⟩, h13⟩, h19⟩, hclA⟩, hclB⟩ := h
  have hbit13 : mA.testBit 13 = true := (bit_one_iff mA 13).mp h13
  have hbit19 : mB.testBit 19 = true := (bit_one_iff mB 19).mp h19
  have hstepA := leaf_step M dom mA hAdj hDom hltA hclA
  have hstepB := leaf_step M dom mB hAdj hDom hltB hclB
  let wA := mkWalk M mA hstepA 13 ⟨by decide, hbit13⟩
  let wB := mkWalk M mB hstepB 19 ⟨by decide, hbit19⟩
  refine ⟨fun i => (wA i).1, fun j => (wB j).1, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · exact (Classical.choose_spec (hstepA (wA i).1 (wA i).2.1 (wA i).2.2)).2.2
  · exact (Classical.choose_spec (hstepB (wB i).1 (wB i).2.1 (wB i).2.2)).2.2
  · dsimp only at hij
    have ha : mA.testBit (wA i).1 = true := (wA i).2.2
    have hb : mB.testBit (wA i).1 = true := by
      rw [hij]
      exact (wB j).2.2
    have hab : (mA &&& mB).testBit (wA i).1 = true := by
      rw [Nat.testBit_and, ha, hb]
      rfl
    rw [hdisj, Nat.zero_testBit] at hab
    exact Bool.false_ne_true hab

theorem drop_lt (dom v keepMask : Nat) :
    (((dom >>> (v <<< 5)) &&& 0x7fffff) &&& (0x7fffff ^^^ keepMask)) < 8388608 := by
  have h1 : (((dom >>> (v <<< 5)) &&& 0x7fffff) &&& (0x7fffff ^^^ keepMask)) ≤
      ((dom >>> (v <<< 5)) &&& 0x7fffff) := Nat.and_le_left
  have h2 : ((dom >>> (v <<< 5)) &&& 0x7fffff) ≤ 0x7fffff := Nat.and_le_right
  omega

theorem domOk_maskRow (M : List (List ℕ)) (dom v keepMask : Nat)
    (hDom : DomOk M dom) (hv : v < 23)
    (w : Nat) (hw : w < 23) (hdom_w : dom.testBit ((v <<< 5) + w) = true)
    (hmem_w : w ∈ M.getD v []) (hkeep : keepMask.testBit w = true) :
    DomOk M (maskRow dom v keepMask) := by
  intro u hu
  by_cases huv : u = v
  · subst huv
    refine ⟨w, hw, ?_, hmem_w⟩
    unfold maskRow
    dsimp only
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, hdom_w]
    have hle : (u <<< 5) ≤ (u <<< 5) + w := Nat.le_add_right _ _
    have hsub : (u <<< 5) + w - (u <<< 5) = w := Nat.add_sub_cancel_left _ _
    rw [decide_eq_true hle, hsub, Nat.testBit_and, Nat.testBit_xor,
        testBit_allMask w hw, hkeep]
    simp
  · obtain ⟨z, hz, hdz, hmz⟩ := hDom u hu
    refine ⟨z, hz, ?_, hmz⟩
    unfold maskRow
    dsimp only
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, hdz]
    by_cases hle : (v <<< 5) ≤ (u <<< 5) + z
    · have hge23 : 23 ≤ (u <<< 5) + z - (v <<< 5) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq] at hle ⊢
        omega
      have hpow : 8388608 ≤ 2 ^ ((u <<< 5) + z - (v <<< 5)) :=
        le_trans (by decide : 8388608 ≤ 2 ^ 23) (Nat.pow_le_pow_right (by decide) hge23)
      have hlt : (((dom >>> (v <<< 5)) &&& 0x7fffff) &&& (0x7fffff ^^^ keepMask)) <
          2 ^ ((u <<< 5) + z - (v <<< 5)) := lt_of_lt_of_le (drop_lt dom v keepMask) hpow
      rw [Nat.testBit_lt_two_pow hlt]
      simp
    · rw [decide_eq_false hle]
      rfl

theorem checkCuts_sound (M : List (List ℕ)) (hAdj : AdjOk M baseAdj) :
    ∀ (cs : List (Nat × Nat × Nat × Nat)) (dom dom' : Nat),
      DomOk M dom → checkCuts dom cs = some dom' →
      DomOk M dom' ∨ GoalProp M
  | [], dom, dom', hDom, h => by
    simp only [checkCuts, Option.some.injEq] at h
    subst h
    exact Or.inl hDom
  | (v, mask, mA, mB) :: rest, dom, dom', hDom, h => by
    simp only [checkCuts] at h
    cases hc : (Nat.blt v 23 && checkLeaf (maskRow dom v mask) mA mB)
    · rw [hc] at h
      cases h
    · rw [hc] at h
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨hvlt, hleaf⟩ := hc
      obtain ⟨w, hw, hdom_w, hmem_w⟩ := hDom v hvlt
      cases hmw : mask.testBit w
      · have hk : (0x7fffff ^^^ mask).testBit w = true := by
          rw [Nat.testBit_xor, testBit_allMask w hw, hmw]
          rfl
        exact checkCuts_sound M hAdj rest (maskRow dom v (0x7fffff ^^^ mask)) dom'
          (domOk_maskRow M dom v (0x7fffff ^^^ mask) hDom hvlt w hw hdom_w hmem_w hk) h
      · exact Or.inr (checkLeaf_sound M hAdj (maskRow dom v mask) mA mB
          (domOk_maskRow M dom v mask hDom hvlt w hw hdom_w hmem_w hmw) hleaf)

theorem verify_sound (M : List (List ℕ)) (hAdj : AdjOk M baseAdj) :
    ∀ (c : Cert) (dom : Nat), DomOk M dom → verify dom c = true → GoalProp M
  | Cert.leaf mA mB, dom, hDom, hv =>
    checkLeaf_sound M hAdj dom mA mB hDom hv
  | Cert.split v mask cIn cOut, dom, hDom, hv => by
    simp only [verify, Bool.and_eq_true, Nat.blt_eq] at hv
    obtain ⟨⟨hvlt, hIn⟩, hOut⟩ := hv
    obtain ⟨w, hw, hdom_w, hmem_w⟩ := hDom v hvlt
    cases hmw : mask.testBit w
    · have hk : (0x7fffff ^^^ mask).testBit w = true := by
        rw [Nat.testBit_xor, testBit_allMask w hw, hmw]
        rfl
      exact verify_sound M hAdj cOut (maskRow dom v (0x7fffff ^^^ mask))
        (domOk_maskRow M dom v (0x7fffff ^^^ mask) hDom hvlt w hw hdom_w hmem_w hk) hOut
    · exact verify_sound M hAdj cIn (maskRow dom v mask)
        (domOk_maskRow M dom v mask hDom hvlt w hw hdom_w hmem_w hmw) hIn
  | Cert.cuts cs tail, dom, hDom, hv => by
    simp only [verify] at hv
    cases hcc : checkCuts dom cs with
    | none =>
      rw [hcc] at hv
      exact (Bool.false_ne_true hv).elim
    | some dom' =>
      rw [hcc] at hv
      rcases checkCuts_sound M hAdj cs dom dom' hDom hcc with hDom' | hGoal
      · exact verify_sound M hAdj tail dom' hDom' hv
      · exact hGoal

theorem extra_arc (L K : List ℕ) (hK : K.length ≤ 2) (h3 : 3 ≤ L.toFinset.card) :
    ∃ w ∈ L, w ∉ K := by
  by_contra hno
  push Not at hno
  have hsub : L.toFinset ⊆ K.toFinset := by
    intro x hx
    simp only [List.mem_toFinset] at hx ⊢
    exact hno x hx
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le K
  omega

theorem baseList_len (u : Nat) (hu : u < 23) : (baseList.getD u []).length ≤ 2 := by
  have h := baseCheck_ok
  simp only [baseCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have hu' := (h u hu).1
  simpa [Nat.ble_eq] using hu'

theorem baseAdj_mem (u w : Nat) (hu : u < 23) (hw : w < 23)
    (hbit : baseAdj.testBit ((u <<< 5) + w) = true) : w ∈ baseList.getD u [] := by
  have h := baseCheck_ok
  simp only [baseCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have h2 := ((h u hu).2 w hw).1
  have h1 : ((baseAdj >>> ((u <<< 5) + w)) &&& 1) = 1 := (bit_one_iff _ _).mpr hbit
  simp only [Bool.or_eq_true, Bool.not_eq_true', nat_beq_false_iff] at h2
  rcases h2 with hne | hmem
  · exact (hne h1).elim
  · simpa using hmem

theorem baseDom_mem (u w : Nat) (hu : u < 23) (hw : w < 23)
    (hne : w ≠ u) (hnb : w ∉ baseList.getD u []) :
    baseDom.testBit ((u <<< 5) + w) = true := by
  have h := baseCheck_ok
  simp only [baseCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have h2 := ((h u hu).2 w hw).2
  simp only [Bool.or_eq_true, nat_beq_iff] at h2
  rcases h2 with (heq | hmem) | hbit
  · exact (hne heq).elim
  · exact (hnb (by simpa using hmem)).elim
  · exact (bit_one_iff _ _).mp hbit

end PEqualNP.Outside.L_lib_30635

theorem PEqualNP.Outside.L_lib_30635 : (
  let N : List (List ℕ) := [[1, 9], [2, 11], [3, 13], [4, 15], [5, 16], [6, 17], [7, 19], [8, 21], [0, 1], [1, 10], [1, 2], [2, 12], [2, 3], [3, 14], [3, 4], [4, 5], [5, 6], [6, 18], [6, 7], [7, 20], [7, 8], [8, 22], [0, 8]]
  ∀ M : List (List ℕ), M.length = 23 →
    (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 19 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  intro M _hlen hM
  have hAdj0 : PEqualNP.Outside.L_lib_30635.AdjOk M PEqualNP.Outside.L_lib_30635.baseAdj := by
    intro u w hu hw hbit
    exact (hM u hu).1 w (PEqualNP.Outside.L_lib_30635.baseAdj_mem u w hu hw hbit)
  have hDom0 : PEqualNP.Outside.L_lib_30635.DomOk M PEqualNP.Outside.L_lib_30635.baseDom := by
    intro u hu
    obtain ⟨w, hwmem, hwnot⟩ :=
      PEqualNP.Outside.L_lib_30635.extra_arc (M.getD u [])
        (PEqualNP.Outside.L_lib_30635.baseList.getD u [])
        (PEqualNP.Outside.L_lib_30635.baseList_len u hu) (hM u hu).2.2
    have hwb := (hM u hu).2.1 w hwmem
    exact ⟨w, hwb.1, PEqualNP.Outside.L_lib_30635.baseDom_mem u w hu hwb.1 hwb.2 hwnot, hwmem⟩
  exact PEqualNP.Outside.L_lib_30635.verify_sound M hAdj0
    PEqualNP.Outside.L_lib_30635.cert PEqualNP.Outside.L_lib_30635.baseDom hDom0
    PEqualNP.Outside.L_lib_30635.cert_ok
