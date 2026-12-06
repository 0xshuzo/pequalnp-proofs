import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_27728

def clList : List (List Nat) := [[1, 2, 4], [7, 2, 4], [7, 2, 5], [6, 2, 5], [9, 10, 0], [8, 11, 6], [8, 10, 12], [13, 14, 16], [9, 11, 18], [19, 14, 16], [21, 22, 14], [20, 23, 17], [20, 22, 24], [25, 26, 28], [21, 23, 30], [31, 26, 28], [33, 34, 26], [32, 35, 29], [32, 34, 36], [37, 38, 40], [33, 35, 42], [43, 38, 40], [45, 46, 38], [44, 47, 41], [49, 50, 41], [48, 51, 38], [44, 46, 52], [53, 54, 56], [45, 47, 58], [59, 54, 56], [48, 50, 7], [6, 55, 56], [48, 50, 60], [61, 54, 57]]
def occList : List (List (Nat × Nat)) := [[(0, 0), (4, 2)], [(0, 1), (1, 1), (2, 1), (3, 1)], [(0, 2), (1, 2), (2, 2), (3, 2)], [(1, 0), (2, 0), (3, 0), (5, 2), (30, 2), (31, 0)], [(4, 0), (5, 0), (6, 0), (8, 0)], [(4, 1), (5, 1), (6, 1), (8, 1)], [(6, 2), (7, 0)], [(7, 1), (9, 1), (10, 2)], [(7, 2), (9, 2), (11, 2)], [(8, 2), (9, 0)], [(10, 0), (11, 0), (12, 0), (14, 0)], [(10, 1), (11, 1), (12, 1), (14, 1)], [(12, 2), (13, 0)], [(13, 1), (15, 1), (16, 2)], [(13, 2), (15, 2), (17, 2)], [(14, 2), (15, 0)], [(16, 0), (17, 0), (18, 0), (20, 0)], [(16, 1), (17, 1), (18, 1), (20, 1)], [(18, 2), (19, 0)], [(19, 1), (21, 1), (22, 2), (25, 2)], [(19, 2), (21, 2), (23, 2), (24, 2)], [(20, 2), (21, 0)], [(22, 0), (23, 0), (26, 0), (28, 0)], [(22, 1), (23, 1), (26, 1), (28, 1)], [(24, 0), (25, 0), (30, 0), (32, 0)], [(24, 1), (25, 1), (30, 1), (32, 1)], [(26, 2), (27, 0)], [(27, 1), (29, 1), (31, 1), (33, 1)], [(27, 2), (29, 2), (31, 2), (33, 2)], [(28, 2), (29, 0)], [(32, 2), (33, 0)]]
def missMasks : List Nat := [352454673, 352454679, 352454675, 352454677, 352454672, 352454688, 352454656, 352454720, 352454704, 352454080, 352454848, 352454976, 352452928, 352457024, 352456000, 352416064, 352465216, 352473408, 352342336, 352604480, 352538944, 370954560, 1082937664, 1083461952, 353653056, 353128768, 1075073344, 1142182208, 1087656256, 1544835392, 387207488, 1276399936, 336875840, 1410617664]
def sbMasks : List (List Nat) := [[], [352454675, 352454677, 1291978794], [352454677, 352454675, 1291978796], [1276399936, 387207496, 1276399948, 387207500, 387207503, 1276399951, 352454690, 1082263594, 1276399946, 41814048, 41814045, 41814047, 41814043, 41814060, 387207498, 1291978786], [352454656, 352454592, 352454704, 352454624], [352454704, 352454688, 352454608, 352454624], [], [352454848, 352455344], [352454976, 352455472], [], [352452800, 352453952, 352448704, 352448832], [352454976, 352452800, 352450880, 352448704], [], [352465216, 352496960], [352473408, 352505152], [], [352334144, 352407872, 373043520, 373051712], [352473408, 352334144, 373182784, 373043520], [], [], [], [], [], [], [], [], [], [], [], [], []]

def sw0_0 : List (Nat × Bool) := [(0, false), (352454673, false), (352454672, true), (0, false)]
def sw0_1 : List (Nat × Bool) := [(0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false)]
def sw0_2 : List (Nat × Bool) := [(0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false)]
def sw0_3 : List (Nat × Bool) := [(0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false)]
def sw0_4 : List (Nat × Bool) := [(0, false), (352454672, false), (352454688, true), (352454672, false), (352454656, true), (352454608, false), (352454656, true), (352454608, false), (352454592, true), (352454672, false), (352454592, true), (352454672, false), (352454656, true), (352454704, false), (352454656, true), (0, false)]
def sw0_5 : List (Nat × Bool) := [(0, false), (352454672, true), (352454688, false), (352454688, false), (352454656, true), (352454656, true), (352454624, false), (352454624, false), (352454592, true), (352454592, true), (352454688, false), (352454688, false), (352454656, true), (352454656, true), (352454704, false), (0, false)]
def sw0_6 : List (Nat × Bool) := [(0, false), (352454656, true), (352454720, false), (0, false)]
def sw0_7 : List (Nat × Bool) := [(0, false), (352454720, true), (352454080, false), (352454720, true), (352454848, false), (352453952, true), (352454848, false), (0, false)]
def sw0_8 : List (Nat × Bool) := [(0, false), (352454720, true), (352454080, false), (352454720, true), (352454976, false), (352453824, true), (352454976, false), (0, false)]
def sw0_9 : List (Nat × Bool) := [(0, false), (352454592, false), (352454080, true), (0, false)]
def sw0_10 : List (Nat × Bool) := [(0, false), (352453952, false), (352453824, false), (352453952, false), (352452928, true), (352452800, true), (352452928, true), (352449856, false), (352448832, true), (352453952, false), (352453824, false), (352453952, false), (352452928, true), (352452800, true), (352452928, true), (0, false)]
def sw0_11 : List (Nat × Bool) := [(0, false), (352454848, false), (352454976, false), (352454976, false), (352452928, true), (352452928, true), (352452800, true), (352450880, false), (352448832, true), (352454848, false), (352454976, false), (352454976, false), (352452928, true), (352452928, true), (352452800, true), (0, false)]
def sw0_12 : List (Nat × Bool) := [(0, false), (352452928, true), (352457024, false), (0, false)]
def sw0_13 : List (Nat × Bool) := [(0, false), (352457024, true), (352416064, false), (352457024, true), (352465216, false), (352407872, true), (352465216, false), (0, false)]
def sw0_14 : List (Nat × Bool) := [(0, false), (352457024, true), (352416064, false), (352457024, true), (352473408, false), (352399680, true), (352473408, false), (0, false)]
def sw0_15 : List (Nat × Bool) := [(0, false), (352448832, false), (352416064, true), (0, false)]
def sw0_16 : List (Nat × Bool) := [(0, false), (352407872, false), (352399680, false), (352407872, false), (352342336, true), (352334144, true), (352342336, true), (373117248, false), (373051712, true), (352407872, false), (352399680, false), (352407872, false), (352342336, true), (352334144, true), (352342336, true), (0, false)]
def sw0_17 : List (Nat × Bool) := [(0, false), (352465216, false), (352473408, false), (352473408, false), (352342336, true), (352342336, true), (352334144, true), (373182784, false), (373051712, true), (352465216, false), (352473408, false), (352473408, false), (352342336, true), (352342336, true), (352334144, true), (0, false)]
def sw0_18 : List (Nat × Bool) := [(0, false), (352342336, true), (352604480, false), (0, false)]
def sw0_19 : List (Nat × Bool) := [(0, false), (352604480, true), (370954560, false), (352604480, true), (1082937664, false), (352604480, true), (1082937664, false), (352604480, true), (353128768, false), (1082413376, true), (353128768, false), (1082413376, true), (353128768, false), (370430272, true), (353128768, false), (0, false)]
def sw0_20 : List (Nat × Bool) := [(0, false), (352604480, true), (370954560, false), (352604480, true), (1083461952, false), (352604480, true), (1083461952, false), (352604480, true), (353653056, false), (1082413376, true), (353653056, false), (1082413376, true), (353653056, false), (369905984, true), (353653056, false), (0, false)]
def sw0_21 : List (Nat × Bool) := [(0, false), (373051712, false), (370954560, true), (0, false)]
def sw0_22 : List (Nat × Bool) := [(0, false), (1079267648, false), (1083461952, true), (1079267648, false), (1075073344, true), (2085900608, false), (1075073344, true), (2085900608, false), (2081706304, true), (1079267648, false), (2081706304, true), (1079267648, false), (1075073344, true), (1087656256, false), (1075073344, true), (0, false)]
def sw0_23 : List (Nat × Bool) := [(0, false), (1079267648, true), (1083461952, false), (1083461952, false), (1075073344, true), (1075073344, true), (2090094912, false), (2090094912, false), (2081706304, true), (2081706304, true), (1083461952, false), (1083461952, false), (1075073344, true), (1075073344, true), (1087656256, false), (0, false)]
def sw0_24 : List (Nat × Bool) := [(0, false), (353653056, false), (370430272, true), (353653056, false), (387207488, false), (353653056, false), (353128768, false), (353653056, false), (336875840, true), (336351552, true), (336875840, true), (370430272, true), (336875840, true), (387207488, false), (336875840, true), (0, false)]
def sw0_25 : List (Nat × Bool) := [(0, false), (353653056, true), (370430272, false), (370430272, false), (387207488, false), (369905984, false), (370430272, false), (370430272, false), (336875840, true), (336875840, true), (336351552, true), (353653056, true), (336875840, true), (336875840, true), (387207488, false), (0, false)]
def sw0_26 : List (Nat × Bool) := [(0, false), (1075073344, true), (1142182208, false), (0, false)]
def sw0_27 : List (Nat × Bool) := [(0, false), (1142182208, true), (1544835392, false), (1142182208, true), (1276399936, false), (1758744896, false), (1276399936, false), (1544835392, false), (1410617664, true), (1142182208, true), (1624527168, true), (1142182208, true), (1276399936, false), (1410617664, true), (1276399936, false), (0, false)]
def sw0_28 : List (Nat × Bool) := [(0, false), (1142182208, true), (1544835392, false), (1142182208, true), (1276399936, true), (1142182208, true), (1624527168, true), (1142182208, true), (1410617664, false), (1892962624, false), (1410617664, false), (1544835392, false), (1410617664, false), (1276399936, true), (1410617664, false), (0, false)]
def sw0_29 : List (Nat × Bool) := [(0, false), (2081706304, false), (1544835392, true), (0, false)]
def sw0_30 : List (Nat × Bool) := [(0, false), (336875840, true), (1410617664, false), (0, false)]
def sw0Table : List (List (Nat × Bool)) := [sw0_0, sw0_1, sw0_2, sw0_3, sw0_4, sw0_5, sw0_6, sw0_7, sw0_8, sw0_9, sw0_10, sw0_11, sw0_12, sw0_13, sw0_14, sw0_15, sw0_16, sw0_17, sw0_18, sw0_19, sw0_20, sw0_21, sw0_22, sw0_23, sw0_24, sw0_25, sw0_26, sw0_27, sw0_28, sw0_29, sw0_30]

def sw1_0 : List (Nat × Nat × Nat × Nat × Bool) := [(4, 4, 5, 352454672, false), (4, 4, 6, 352454608, false), (4, 4, 8, 352454672, false), (4, 5, 4, 352454688, true), (4, 5, 6, 352454688, true), (4, 5, 8, 352454624, true), (4, 6, 4, 352454640, false), (4, 6, 5, 352454656, true), (4, 6, 8, 352454656, true), (4, 8, 4, 352454704, false), (4, 8, 5, 352454592, true), (4, 8, 6, 352454592, true), (5, 4, 5, 352454672, true), (5, 4, 6, 352454672, true), (5, 4, 8, 352454608, true), (5, 5, 4, 352454688, false), (5, 5, 6, 352454624, false), (5, 5, 8, 352454688, false), (5, 6, 4, 352454656, true), (5, 6, 5, 352454640, false), (5, 6, 8, 352454656, true), (5, 8, 4, 352454592, true), (5, 8, 5, 352454704, false), (5, 8, 6, 352454592, true), (7, 7, 9, 352454720, true), (7, 9, 7, 352454080, false), (7, 10, 7, 352453952, true), (7, 10, 9, 352454848, false), (8, 7, 9, 352454720, true), (8, 9, 7, 352454080, false), (8, 11, 7, 352453824, true), (8, 11, 9, 352454976, false), (10, 10, 11, 352453952, false), (10, 10, 12, 352449856, false), (10, 10, 14, 352453952, false), (10, 11, 10, 352453824, false), (10, 11, 12, 352449728, false), (10, 11, 14, 352453824, false), (10, 12, 10, 352452800, true), (10, 12, 11, 352452928, true)]
def sw1_1 : List (Nat × Nat × Nat × Nat × Bool) := [(10, 12, 14, 352452928, true), (10, 14, 10, 352448704, true), (10, 14, 11, 352448832, true), (10, 14, 12, 352448832, true), (11, 10, 11, 352454848, false), (11, 10, 12, 352450752, false), (11, 10, 14, 352454848, false), (11, 11, 10, 352454976, false), (11, 11, 12, 352450880, false), (11, 11, 14, 352454976, false), (11, 12, 10, 352452928, true), (11, 12, 11, 352452800, true), (11, 12, 14, 352452928, true), (11, 14, 10, 352448832, true), (11, 14, 11, 352448704, true), (11, 14, 12, 352448832, true), (13, 13, 15, 352457024, true), (13, 15, 13, 352416064, false), (13, 16, 13, 352407872, true), (13, 16, 15, 352465216, false), (14, 13, 15, 352457024, true), (14, 15, 13, 352416064, false), (14, 17, 13, 352399680, true), (14, 17, 15, 352473408, false), (16, 16, 17, 352407872, false), (16, 16, 18, 373117248, false), (16, 16, 20, 352407872, false), (16, 17, 16, 352399680, false), (16, 17, 18, 373109056, false), (16, 17, 20, 352399680, false), (16, 18, 16, 352334144, true), (16, 18, 17, 352342336, true), (16, 18, 20, 352342336, true), (16, 20, 16, 373043520, true), (16, 20, 17, 373051712, true), (16, 20, 18, 373051712, true), (17, 16, 17, 352465216, false), (17, 16, 18, 373174592, false), (17, 16, 20, 352465216, false), (17, 17, 16, 352473408, false)]
def sw1_2 : List (Nat × Nat × Nat × Nat × Bool) := [(17, 17, 18, 373182784, false), (17, 17, 20, 352473408, false), (17, 18, 16, 352342336, true), (17, 18, 17, 352334144, true), (17, 18, 20, 352342336, true), (17, 20, 16, 373051712, true), (17, 20, 17, 373043520, true), (17, 20, 18, 373051712, true), (19, 19, 21, 352604480, true), (19, 19, 22, 352604480, true), (19, 19, 25, 1082413376, true), (19, 21, 19, 354636096, true), (19, 21, 22, 370954560, false), (19, 21, 25, 1079791936, false), (19, 22, 19, 1084969280, false), (19, 22, 21, 1082937664, false), (19, 22, 25, 1082937664, false), (19, 25, 19, 355160384, false), (19, 25, 21, 353128768, false), (19, 25, 22, 353128768, false), (20, 19, 21, 352604480, true), (20, 19, 23, 352604480, true), (20, 19, 24, 1082413376, true), (20, 21, 19, 354636096, true), (20, 21, 23, 370954560, false), (20, 21, 24, 1079791936, false), (20, 23, 19, 1085493568, false), (20, 23, 21, 1083461952, false), (20, 23, 24, 1083461952, false), (20, 24, 19, 355684672, false), (20, 24, 21, 353653056, false), (20, 24, 23, 353653056, false), (22, 22, 23, 1082937664, true), (22, 22, 26, 2085900608, false), (22, 22, 28, 1079267648, false), (22, 23, 22, 1083461952, true), (22, 23, 26, 2085376320, false), (22, 23, 28, 1078743360, false), (22, 26, 22, 2094289216, false), (22, 26, 23, 2093764928, false)]
def sw1_3 : List (Nat × Nat × Nat × Nat × Bool) := [(22, 26, 28, 1075073344, true), (22, 28, 22, 1087656256, false), (22, 28, 23, 1087131968, false), (22, 28, 26, 2081706304, true), (23, 22, 23, 1082937664, false), (23, 22, 26, 2089570624, false), (23, 22, 28, 1082937664, false), (23, 23, 22, 1083461952, false), (23, 23, 26, 2090094912, false), (23, 23, 28, 1083461952, false), (23, 26, 22, 1075073344, true), (23, 26, 23, 1074549056, true), (23, 26, 28, 1075073344, true), (23, 28, 22, 2081706304, true), (23, 28, 23, 2081182016, true), (23, 28, 26, 2081706304, true), (24, 24, 25, 353653056, false), (24, 24, 30, 353653056, false), (24, 24, 32, 369905984, true), (24, 25, 24, 353128768, false), (24, 25, 30, 353128768, false), (24, 25, 32, 370430272, true), (24, 30, 24, 387207488, false), (24, 30, 25, 386683200, false), (24, 30, 32, 387207488, false), (24, 32, 24, 336351552, true), (24, 32, 25, 336875840, true), (24, 32, 30, 336875840, true), (25, 24, 25, 353653056, true), (25, 24, 30, 369905984, false), (25, 24, 32, 353653056, true), (25, 25, 24, 353128768, true), (25, 25, 30, 370430272, false), (25, 25, 32, 353128768, true), (25, 30, 24, 386683200, false), (25, 30, 25, 387207488, false), (25, 30, 32, 387207488, false), (25, 32, 24, 336875840, true), (25, 32, 25, 336351552, true), (25, 32, 30, 336875840, true)]
def sw1_4 : List (Nat × Nat × Nat × Nat × Bool) := [(27, 27, 29, 1142182208, true), (27, 27, 31, 2027180352, false), (27, 27, 33, 1142182208, true), (27, 29, 27, 1624527168, true), (27, 29, 31, 1544835392, false), (27, 29, 33, 1624527168, true), (27, 31, 27, 1758744896, false), (27, 31, 29, 1276399936, false), (27, 31, 33, 1276399936, false), (27, 33, 27, 1410617664, true), (27, 33, 29, 1892962624, true), (27, 33, 31, 1410617664, true), (28, 27, 29, 1142182208, true), (28, 27, 31, 1142182208, true), (28, 27, 33, 2027180352, false), (28, 29, 27, 1624527168, true), (28, 29, 31, 1624527168, true), (28, 29, 33, 1544835392, false), (28, 31, 27, 1276399936, true), (28, 31, 29, 1758744896, true), (28, 31, 33, 1276399936, true), (28, 33, 27, 1892962624, false), (28, 33, 29, 1410617664, false), (28, 33, 31, 1410617664, false)]
def sw1Table : List (Nat × Nat × Nat × Nat × Bool) := sw1_0 ++ sw1_1 ++ sw1_2 ++ sw1_3 ++ sw1_4

def litEval (val : Nat → Bool) (l : Nat) : Bool :=
  val (l / 2) != (l % 2 == 1)

def clauseSatFn (evalAt : Nat → Bool) (len : Nat) : Bool :=
  (List.range len).any (fun p => (List.range len).any (fun q => evalAt p != evalAt q))

def clauseSat3 (a b c : Bool) : Bool :=
  (a != b) || (a != c) || (b != c)

def checkMiss : Bool :=
  (List.range clList.length).all (fun d =>
    let mask := missMasks.getD d 0
    (List.range clList.length).all (fun c =>
      c == d || clauseSatFn (fun p => litEval (fun u => mask.testBit u) ((clList.getD c []).getD p 0)) (clList.getD c []).length))

def checkDistinct : Bool :=
  (List.range clList.length).all (fun i =>
    (List.range clList.length).all (fun j =>
      i == j || clList.getD i [] != clList.getD j []))

def checkLen3AndVars : Bool :=
  clList.all (fun cl =>
    match cl with
    | [l0, l1, l2] =>
      let v0 := l0 / 2; let v1 := l1 / 2; let v2 := l2 / 2
      v0 < 31 && v1 < 31 && v2 < 31 && v0 != v1 && v0 != v2 && v1 != v2
    | _ => false)

def checkOccValid : Bool :=
  (List.range 31).all (fun u =>
    let ps := occList.getD u []
    ps.all (fun dp => dp.1 < 34 && dp.2 < 3 && (clList.getD dp.1 []).getD dp.2 0 / 2 == u) &&
    (List.range ps.length).all (fun i =>
      (List.range ps.length).all (fun j => i == j || (ps.getD i (0, 0)).1 != (ps.getD j (0, 0)).1))) &&
  (List.range 34).all (fun d =>
    (List.range 3).all (fun p =>
      let u := (clList.getD d []).getD p 0 / 2
      u < 31 && (occList.getD u []).contains (d, p)))

def clHasVar (d u : Nat) : Bool :=
  let cl := clList.getD d []
  cl.getD 0 0 / 2 == u || cl.getD 1 0 / 2 == u || cl.getD 2 0 / 2 == u

def evalLitSingle (u pat mask : Nat) (b0 : Bool) (ps : List (Nat × Nat)) (d p l : Nat) : Bool :=
  let v :=
    if l / 2 == u then
      if pat.testBit (ps.idxOf (d, p)) then b0 else mask.testBit u
    else mask.testBit (l / 2)
  v != (l % 2 == 1)

def checkSingleClauses (u pat mask : Nat) (b0 : Bool) (ps : List (Nat × Nat)) : Nat → List (List Nat) → Bool
  | _, [] => true
  | d, cl :: rest =>
    (match cl with
     | [l0, l1, l2] =>
       clauseSat3
         (evalLitSingle u pat mask b0 ps d 0 l0)
         (evalLitSingle u pat mask b0 ps d 1 l1)
         (evalLitSingle u pat mask b0 ps d 2 l2)
     | _ => false) &&
    checkSingleClauses u pat mask b0 ps (d + 1) rest

def checkSw0List (u k : Nat) (ps : List (Nat × Nat)) : Nat → List (Nat × Bool) → Bool
  | _, [] => true
  | pat, (mask, b0) :: rest =>
    (pat == 0 || pat == (1 <<< k) - 1 || checkSingleClauses u pat mask b0 ps 0 clList) &&
    checkSw0List u k ps (pat + 1) rest

def checkSw0 : Bool :=
  (List.range 31).all (fun u =>
    u == 1 || u == 2 || u == 3 ||
    let ps := occList.getD u []
    let k := ps.length
    let tbl := sw0Table.getD u []
    tbl.length == (1 <<< k) && checkSw0List u k ps 0 tbl)

def evalLitConst (u : Nat) (vu : Bool) (mask : Nat) (l : Nat) : Bool :=
  let v := if l / 2 == u then vu else mask.testBit (l / 2)
  v != (l % 2 == 1)

def checkClauseConst (u : Nat) (vu : Bool) (mask : Nat) (cl : List Nat) : Bool :=
  match cl with
  | [l0, l1, l2] =>
    clauseSat3 (evalLitConst u vu mask l0) (evalLitConst u vu mask l1) (evalLitConst u vu mask l2)
  | _ => false

def checkSw1Clauses (u ds dd mask : Nat) (b0 : Bool) : Nat → List (List Nat) → Bool
  | _, [] => true
  | d, cl :: rest =>
    (if d == ds then checkClauseConst u b0 mask cl
     else if d == dd then checkClauseConst u b0 mask cl && checkClauseConst u (mask.testBit u) mask cl
     else checkClauseConst u (mask.testBit u) mask cl) &&
    checkSw1Clauses u ds dd mask b0 (d + 1) rest

def isExc1 (u d : Nat) : Bool :=
  (u == 7 && d == 10) || (u == 8 && d == 11) || (u == 13 && d == 16) || (u == 14 && d == 17)

def checkSw1 : Bool :=
  sw1Table.all (fun e => checkSw1Clauses e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 0 clList) &&
  (List.range 31).all (fun u =>
    let ps := occList.getD u []
    u == 1 || u == 2 || u == 3 || ps.length < 3 ||
    ps.all (fun p1 =>
      ps.all (fun p2 =>
        p1.1 == p2.1 || isExc1 u p2.1 ||
        sw1Table.any (fun e => e.1 == u && e.2.1 == p1.1 && e.2.2.1 == p2.1))))

def checkSbMasksCl (u mask : Nat) : Nat → List (List Nat) → Bool
  | _, [] => true
  | d, cl :: rest =>
    (clHasVar d u || checkClauseConst u false mask cl) &&
    checkSbMasksCl u mask (d + 1) rest

def checkAllSbMasks : Bool :=
  (List.range 31).all fun u =>
    (sbMasks.getD u []).all fun mask => checkSbMasksCl u mask 0 clList

def occU (eu : List Nat) (u : Nat) : List (Nat × Nat) :=
  let base := occList.getD u []
  let ex := (List.range eu.length).flatMap (fun i =>
    let d := eu.getD i 0
    let cl := clList.getD d []
    (List.range 3).filterMap (fun p => if cl.getD p 0 / 2 == u then some (34 + i, p) else none))
  base ++ ex

def origU (eu : List Nat) (j : Nat) : Nat :=
  if j < 34 then j else eu.getD (j - 34) 0

def lowBit (bm : Nat) : Nat :=
  if bm % 2 == 1 then 0 else if (bm / 2) % 2 == 1 then 1 else if (bm / 4) % 2 == 1 then 2
  else if (bm / 8) % 2 == 1 then 3 else if (bm / 16) % 2 == 1 then 4
  else if (bm / 32) % 2 == 1 then 5 else if (bm / 64) % 2 == 1 then 6 else 7

def popcount (bm : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => if bm.testBit i then acc + 1 else acc) 0

def sameOrig (origs : List Nat) (bm : Nat) : Option Nat :=
  let ds := (List.range origs.length).filterMap (fun i => if bm.testBit i then some (origs.getD i 0) else none)
  match ds with
  | [] => none
  | d0 :: rest => if rest.all (· == d0) then some d0 else none

def isValidPat (origs : List Nat) (allowD : Option Nat) (bm : Nat) : Bool :=
  if popcount bm < 2 then false
  else match sameOrig origs bm with
    | none => true
    | some d0 =>
      match allowD with
      | some da => d0 == da && popcount bm == 2
      | none => false

def isDOnlyPat (origs : List Nat) (allowD : Option Nat) (bm : Nat) : Bool :=
  match allowD, sameOrig origs bm with
  | some da, some d0 => d0 == da
  | _, _ => false

def countDOnly (allowD : Option Nat) (origs : List Nat) (p : List Nat) : Nat :=
  match allowD with
  | none => 0
  | some _ => p.foldl (fun acc bm => if isDOnlyPat origs allowD bm then acc + 1 else acc) 0

def buildAllowMask (u mask : Nat) (vu : Bool) : Nat → List Nat → Nat
  | _, [] => 0
  | i, d :: rest =>
    (if checkClauseConst u vu mask (clList.getD d []) then 1 <<< i else 0) |||
    buildAllowMask u mask vu (i + 1) rest

def patKilledBy (full pat a0 a1 : Nat) : Bool :=
  let comp := full - pat
  ((pat &&& a0) == pat || (pat &&& a1) == pat) &&
  ((comp &&& a0) == comp || (comp &&& a1) == comp)

def checkSbUnitFast (u : Nat) (eu : List Nat) (allowD : Option Nat) (blks : List Nat) : Bool :=
  let ps := occU eu u
  let k := ps.length
  let full := (1 <<< k) - 1
  let origs := ps.map (fun jp => origU eu jp.1)
  let pairs := (sbMasks.getD u []).map fun mask =>
    (buildAllowMask u mask false 0 origs, buildAllowMask u mask true 0 origs)
  blks.all (fun bm => 0 < bm && bm < (1 <<< k)) &&
  (List.range (1 <<< k)).all fun pat =>
    pat == 0 || !isValidPat origs allowD pat || blks.contains pat ||
    pairs.any fun ab => patKilledBy full pat ab.1 ab.2

def origM (extra : List Nat) (j : Nat) : Nat :=
  if j < 34 then j else extra.getD (j - 34) 0

def occM (extra : List Nat) (u : Nat) : List (Nat × Nat) :=
  let base := occList.getD u []
  let ex := (List.range extra.length).flatMap (fun i =>
    let d := extra.getD i 0
    let cl := clList.getD d []
    (List.range 3).filterMap (fun p => if cl.getD p 0 / 2 == u then some (34 + i, p) else none))
  base ++ ex

def findIdx (xs : List Nat) (u : Nat) : Option Nat :=
  let rec go : Nat → List Nat → Option Nat
    | _, [] => none
    | i, y :: ys => if y == u then some i else go (i + 1) ys
  go 0 xs

def evalLitMulti (vars : List Nat) (occs : List (List (Nat × Nat))) (bmask : Nat) (oms : List Nat) (j p l : Nat) : Bool :=
  let u := l / 2
  let v :=
    match findIdx vars u with
    | none => bmask.testBit u
    | some vi => (oms.getD vi 0).testBit ((occs.getD vi []).idxOf (j, p))
  v != (l % 2 == 1)

def checkMultiClauses (vars : List Nat) (occs : List (List (Nat × Nat))) (bmask : Nat) (oms : List Nat) : Nat → List (List Nat) → Bool
  | _, [] => true
  | j, cl :: rest =>
    (match cl with
     | [l0, l1, l2] =>
       clauseSat3
         (evalLitMulti vars occs bmask oms j 0 l0)
         (evalLitMulti vars occs bmask oms j 1 l1)
         (evalLitMulti vars occs bmask oms j 2 l2)
     | _ => false) &&
    checkMultiClauses vars occs bmask oms (j + 1) rest

def checkMultiWit (extraCls : List (List Nat)) (vars : List Nat) (occs : List (List (Nat × Nat))) (bmask : Nat) (oms : List Nat) : Bool :=
  checkMultiClauses vars occs bmask oms 0 clList &&
  checkMultiClauses vars occs bmask oms 34 extraCls

def genPartsAux (buckets : Array (List Nat)) (k : Nat) : Nat → Nat → List (List Nat)
  | 0, rem => if rem == 0 then [[]] else []
  | fuel + 1, rem =>
    let i := k - (fuel + 1)
    if (rem >>> i) % 2 == 0 then genPartsAux buckets k fuel rem
    else
      (buckets.getD i []).foldr (fun bm acc =>
        if (bm &&& rem) == bm then
          (genPartsAux buckets k fuel (rem - bm)).map (bm :: ·) ++ acc
        else acc) []

def genParts (blks : List Nat) (k : Nat) : List (List Nat) :=
  let buckets := (Array.range k).map fun i => blks.filter fun bm => lowBit bm == i
  genPartsAux buckets k k ((1 <<< k) - 1)

def respects (om : Nat) (p : List Nat) : Bool :=
  p.all fun bm => let x := bm &&& om; x == 0 || x == bm

def mapMask12To3 (bm : Nat) : Nat :=
  if bm &&& 1 != 0 then 0 else
  ((if bm &&& 2 != 0 then 1 else 0) +
   (if bm &&& 4 != 0 then 2 else 0) +
   (if bm &&& 8 != 0 then 4 else 0) +
   (if bm &&& 16 != 0 then 64 else 0) +
   (if bm &&& 32 != 0 then 128 else 0))

def popcount2 (bm : Nat) : Bool :=
  bm != 0 && (let x := bm &&& (bm - 1); x != 0 && (x &&& (x - 1)) == 0)

def hasIso3 (p1 p2 p3 : List Nat) : Bool :=
  p1.any fun bm =>
    popcount2 bm && (bm &&& 1 == 0) && p2.contains bm && p3.contains (mapMask12To3 bm)

structure CaseSpec where
  extra : List Nat
  vars : List Nat
  bound : Nat
  allowDOnly : Option Nat
  forbidIso : Bool
  blks : List (List Nat)
  wits : List (Nat × List Nat)

def checkCovers2 (bound maxD : Nat) (ps0 ps1 : List (Nat × Nat × List Nat)) (wits : List (Nat × List Nat)) : Bool :=
  let ws := wits.map fun w => (w.2.getD 0 0, w.2.getD 1 0)
  ps0.all fun (l0, d0, p0) =>
    if d0 > maxD then true else
    let w0 := ws.filter fun w => respects w.1 p0
    ps1.all fun (l1, d1, p1) =>
      if l0 + l1 ≤ bound || d0 + d1 > maxD then true
      else w0.any fun w => respects w.2 p1

def checkCovers3 (bound maxD : Nat) (forbidIso : Bool) (ps0 ps1 ps2 : List (Nat × Nat × List Nat)) (wits : List (Nat × List Nat)) : Bool :=
  let ws := wits.map fun w => (w.2.getD 0 0, w.2.getD 1 0, w.2.getD 2 0)
  let ps2_ge4 := ps2.filter fun x => x.1 ≥ 4
  let ps2_ge3 := ps2.filter fun x => x.1 ≥ 3
  let ps2_ge2 := ps2.filter fun x => x.1 ≥ 2
  ps0.all fun (l0, d0, p0) =>
    if d0 > maxD then true else
    let w0 := ws.filter fun w => respects w.1 p0
    ps1.all fun (l1, d1, p1) =>
      if d0 + d1 > maxD then true else
      let l01 := l0 + l1
      let need := bound + 1 - l01
      let targets :=
        if l01 > bound then ps2
        else if need == 2 then ps2_ge2
        else if need == 3 then ps2_ge3
        else if need == 4 then ps2_ge4
        else ps2.filter fun x => x.1 ≥ need
      if targets.isEmpty then true else
      let w1 := w0.filter fun w => respects w.2.1 p1
      targets.all fun (l2, d2, p2) =>
        if l01 + l2 ≤ bound || d0 + d1 + d2 > maxD then true
        else if forbidIso && hasIso3 p0 p1 p2 then true
        else w1.any fun w => respects w.2.2 p2

def checkCovers4 (bound maxD : Nat) (ps0 ps1 ps2 ps3 : List (Nat × Nat × List Nat)) (wits : List (Nat × List Nat)) : Bool :=
  let ws := wits.map fun w => (w.2.getD 0 0, w.2.getD 1 0, w.2.getD 2 0, w.2.getD 3 0)
  ps0.all fun (l0, d0, p0) =>
    if d0 > maxD then true else
    let w0 := ws.filter fun w => respects w.1 p0
    ps1.all fun (l1, d1, p1) =>
      if d0 + d1 > maxD then true else
      let w1 := w0.filter fun w => respects w.2.1 p1
      ps2.all fun (l2, d2, p2) =>
        if d0 + d1 + d2 > maxD then true else
        let l012 := l0 + l1 + l2
        let need := bound + 1 - l012
        let targets := if l012 > bound then ps3 else ps3.filter fun x => x.1 ≥ need
        if targets.isEmpty then true else
        let w2 := w1.filter fun w => respects w.2.2.1 p2
        targets.all fun (l3, d3, p3) =>
          if l012 + l3 ≤ bound || d0 + d1 + d2 + d3 > maxD then true
          else w2.any fun w => respects w.2.2.2 p3

def checkCovers (spec : CaseSpec) (occs : List (List (Nat × Nat))) : Bool :=
  let maxD := if spec.allowDOnly.isSome then 1 else 0
  let origsOf (vi : Nat) : List Nat := (occs.getD vi []).map (fun jp => origM spec.extra jp.1)
  let mkPs (vi : Nat) :=
    let k := (occs.getD vi []).length
    let origs := origsOf vi
    (genParts (spec.blks.getD vi []) k).map (fun p => (p.length, countDOnly spec.allowDOnly origs p, p))
  match spec.vars.length with
  | 2 => checkCovers2 spec.bound maxD (mkPs 0) (mkPs 1) spec.wits
  | 3 => checkCovers3 spec.bound maxD spec.forbidIso (mkPs 0) (mkPs 1) (mkPs 2) spec.wits
  | 4 => checkCovers4 spec.bound maxD (mkPs 0) (mkPs 1) (mkPs 2) (mkPs 3) spec.wits
  | _ => false

def checkCase (spec : CaseSpec) : Bool :=
  let occs := spec.vars.map (occM spec.extra)
  let extraCls := spec.extra.map (fun d => clList.getD d [])
  let okMeta :=
    spec.vars.all (· < 31) &&
    spec.extra.all (· < 34) &&
    (List.range spec.vars.length).all (fun i =>
      (List.range spec.vars.length).all (fun j => i == j || spec.vars.getD i 0 != spec.vars.getD j 0)) &&
    (!spec.forbidIso || (spec.vars == [1, 2, 3] &&
      occs.getD 0 [] == [(0,1),(1,1),(2,1),(3,1),(34,1),(35,1)] &&
      occs.getD 1 [] == [(0,2),(1,2),(2,2),(3,2),(34,2),(35,2)] &&
      occs.getD 2 [] == [(1,0),(2,0),(3,0),(5,2),(30,2),(31,0),(34,0),(35,0)] &&
      spec.extra.all (fun d => d == 1 || d == 2 || d == 3)))
  let okWits :=
    spec.wits.all fun w => checkMultiWit extraCls spec.vars occs w.1 w.2
  okMeta && okWits && checkCovers spec occs

def inS123 (d : Nat) : Bool :=
  d == 0 || d == 1 || d == 2 || d == 3 || d == 5 || d == 30 || d == 31

def ubSimple (u d1 d2 : Nat) : Nat :=
  let i1 := clHasVar d1 u
  let i2 := clHasVar d2 u
  if i1 && i2 then 2
  else if i1 then (if isExc1 u d1 then 2 else 1)
  else if i2 then (if isExc1 u d2 then 2 else 1)
  else 1

def v123Bound (d1 d2 : Nat) : Nat :=
  if inS123 d1 && inS123 d2 then 7
  else if inS123 d1 then (if d1 == 30 || d1 == 31 then 5 else 6)
  else if inS123 d2 then (if d2 == 30 || d2 == 31 then 5 else 6)
  else 5

def isSpecialK2B (d1 d2 : Nat) : Bool :=
  (d1 == 4 && d2 == 5) || (d1 == 5 && d2 == 6) || (d1 == 5 && d2 == 8) ||
  (d1 == 10 && d2 == 11) || (d1 == 10 && d2 == 12) || (d1 == 10 && d2 == 14) ||
  (d1 == 11 && d2 == 12) || (d1 == 11 && d2 == 14) ||
  (d1 == 16 && d2 == 17) || (d1 == 16 && d2 == 18) || (d1 == 16 && d2 == 20) ||
  (d1 == 17 && d2 == 18) || (d1 == 17 && d2 == 20)

def checkK2BRest : Bool :=
  (List.range 34).all fun d1 =>
    (List.range 34).all fun d2 =>
      !(d1 < d2) || isSpecialK2B d1 d2 ||
      let sNon := ((List.range 31).filter (fun u => u != 1 && u != 2 && u != 3)).foldl (fun acc u => acc + ubSimple u d1 d2) 0
      sNon + v123Bound d1 d2 ≤ 35

def checkS123Exact : Bool :=
  (List.range 34).all fun d =>
    inS123 d == (clHasVar d 1 || clHasVar d 2 || clHasVar d 3)

def checkK1NonS123 : Bool :=
  (List.range 34).all fun d =>
    inS123 d ||
    ((List.range 31).filter (fun u => u != 1 && u != 2 && u != 3)).foldl
      (fun acc u => acc + (if clHasVar d u && isExc1 u d then 2 else 1)) 0 ≤ 29

def checkK1S123Clean : Bool :=
  (List.range 34).all fun d =>
    !inS123 d ||
    ((List.range 31).filter (fun u => u != 1 && u != 2 && u != 3)).all (fun u => !(clHasVar d u && isExc1 u d))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_miss : checkMiss = true := by decide +kernel
theorem h_dist : checkDistinct = true := by decide +kernel
theorem h_len3 : checkLen3AndVars = true := by decide +kernel
theorem h_occ : checkOccValid = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_sw0 : checkSw0 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_sw1 : checkSw1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_sb_masks : checkAllSbMasks = true := by decide +kernel
theorem h_k2b_rest : checkK2BRest = true := by decide +kernel
theorem h_s123_exact : checkS123Exact = true := by decide +kernel
theorem h_k1_non123 : checkK1NonS123 = true := by decide +kernel
theorem h_k1_123clean : checkK1S123Clean = true := by decide +kernel

def sbU_0_blks : List Nat := [5, 10, 15]
def sbU_1_blks : List Nat := [6, 9, 15]
def sbU_2_blks : List Nat := [6, 9, 15, 48, 54, 57, 63]
def sbU_3_blks : List Nat := [5, 10, 11, 15, 20, 21, 26, 30, 31]
def sbU_4_blks : List Nat := [6, 7, 9, 15, 22, 24, 25, 30, 31]
def sbU_5_blks : List Nat := [5, 7, 10, 15, 21, 24, 26, 29, 31]
def sbU_6_blks : List Nat := [6, 9, 11, 15, 20, 22, 25, 29, 31]
def sbU_7_blks : List Nat := [6, 7, 9, 15, 17, 23, 25, 31, 33, 39, 41, 47, 48, 49, 54, 55, 57, 63, 70, 72, 73, 78, 79, 80, 86, 88, 94, 96, 102, 104, 110, 112, 118, 120, 121, 126, 127]
def sbU_8_blks : List Nat := [5, 10, 14, 15, 17, 21, 26, 27, 31]
def sbU_9_blks : List Nat := [6, 9, 13, 15, 18, 22, 25, 27, 31]
def sbU_10_blks : List Nat := [6, 9, 11, 15, 48, 50, 54, 57, 59, 63, 68, 70, 73, 77, 79, 112, 116, 118, 121, 125, 127]
def sbU_11_blks : List Nat := [5, 10, 13, 15, 18, 21, 23, 26, 31]
def sbU_12_blks : List Nat := [6, 9, 14, 15, 17, 22, 23, 25, 31]
def sbU_13_blks : List Nat := [6, 9, 13, 15, 48, 52, 54, 57, 61, 63, 66, 70, 73, 75, 79, 112, 114, 118, 121, 123, 127]
def sbU_14_blks : List Nat := [6, 9, 10, 11, 12, 13, 14, 15, 48, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 79, 112, 113, 114, 115, 116, 117, 118, 119, 121, 127]
def sbU_15_blks : List Nat := [6, 9, 15, 22, 25, 31, 48, 54, 57, 63, 70, 73, 79, 96, 102, 105, 111, 112, 118, 121, 127]
def sbU_16_blks : List Nat := [6, 9, 15, 38, 41, 47, 48, 54, 57, 63, 70, 73, 79, 80, 86, 89, 95, 112, 118, 121, 127]
def sbU_17_blks : List Nat := [5, 10, 11, 15, 17, 20, 21, 26, 27, 30, 31, 33, 36, 37, 42, 43, 46, 47, 48, 52, 53, 58, 62, 63]
def sbU_18_blks : List Nat := [6, 7, 9, 15, 17, 22, 23, 24, 25, 30, 31, 33, 38, 39, 40, 41, 46, 47, 48, 54, 56, 57, 62, 63]
def sbU_19_blks : List Nat := [5, 7, 10, 15, 18, 21, 23, 24, 26, 29, 31, 34, 37, 39, 40, 42, 45, 47, 48, 53, 56, 58, 61, 63]
def sbU_20_blks : List Nat := [6, 9, 11, 15, 18, 20, 22, 25, 27, 29, 31, 34, 36, 38, 41, 43, 45, 47, 48, 52, 54, 57, 61, 63]
def sbU_21_blks : List Nat := [6, 7, 9, 15, 17, 23, 25, 31, 33, 39, 41, 47, 48, 49, 54, 55, 57, 63, 65, 70, 71, 72, 73, 78, 79, 80, 81, 86, 87, 88, 89, 94, 95, 96, 97, 102, 103, 104, 105, 110, 111, 112, 113, 118, 119, 120, 121, 126, 127, 129, 134, 135, 136, 137, 142, 143, 144, 145, 150, 151, 152, 153, 158, 159, 160, 161, 166, 167, 168, 169, 174, 175, 176, 177, 182, 183, 184, 185, 190, 191, 192, 198, 200, 201, 206, 207, 208, 214, 216, 222, 224, 230, 232, 238, 240, 246, 248, 249, 254, 255]
def sbU_22_blks : List Nat := [5, 10, 14, 15, 17, 20, 21, 26, 27, 30, 31, 33, 36, 37, 42, 43, 46, 47, 48, 49, 53, 58, 59, 63]
def sbU_23_blks : List Nat := [6, 9, 13, 15, 18, 20, 22, 25, 27, 29, 31, 34, 36, 38, 41, 43, 45, 47, 48, 50, 54, 57, 59, 63]
def sbU_24_blks : List Nat := [6, 9, 11, 15, 48, 50, 54, 57, 59, 63, 66, 68, 70, 73, 75, 77, 79, 112, 114, 116, 118, 121, 123, 125, 127, 130, 132, 134, 137, 139, 141, 143, 176, 178, 180, 182, 185, 187, 189, 191, 192, 196, 198, 201, 205, 207, 240, 244, 246, 249, 253, 255]
def sbU_25_blks : List Nat := [5, 10, 13, 15, 18, 21, 23, 24, 26, 29, 31, 34, 37, 39, 40, 42, 45, 47, 48, 50, 53, 55, 58, 63]
def sbU_26_blks : List Nat := [6, 9, 14, 15, 17, 22, 23, 24, 25, 30, 31, 33, 38, 39, 40, 41, 46, 47, 48, 49, 54, 55, 57, 63]
def sbU_27_blks : List Nat := [6, 9, 13, 15, 48, 52, 54, 57, 61, 63, 66, 68, 70, 73, 75, 77, 79, 112, 114, 116, 118, 121, 123, 125, 127, 130, 132, 134, 137, 139, 141, 143, 176, 178, 180, 182, 185, 187, 189, 191, 192, 194, 198, 201, 203, 207, 240, 242, 246, 249, 251, 255]
def sbU_28_blks : List Nat := [6, 9, 10, 11, 12, 13, 14, 15, 48, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 201, 207, 240, 241, 242, 243, 244, 245, 246, 247, 249, 255]
def sbU_29_blks : List Nat := [6, 9, 15, 22, 25, 31, 48, 54, 57, 63, 70, 73, 79, 80, 86, 89, 95, 96, 102, 105, 111, 112, 118, 121, 127, 134, 137, 143, 144, 150, 153, 159, 160, 166, 169, 175, 176, 182, 185, 191, 192, 198, 201, 207, 224, 230, 233, 239, 240, 246, 249, 255]
def sbU_30_blks : List Nat := [6, 9, 15, 38, 41, 47, 48, 54, 57, 63, 70, 73, 79, 80, 86, 89, 95, 96, 102, 105, 111, 112, 118, 121, 127, 134, 137, 143, 144, 150, 153, 159, 160, 166, 169, 175, 176, 182, 185, 191, 192, 198, 201, 207, 208, 214, 217, 223, 240, 246, 249, 255]
def sbU_31_blks : List Nat := [15, 18, 29, 31, 34, 45, 47, 48, 61, 63]
def sbU_32_blks : List Nat := [15, 18, 29, 31, 34, 45, 47, 48, 61, 63]
def sbU_33_blks : List Nat := [3, 5, 7, 10, 11, 15, 18, 20, 21, 22, 23, 26, 30, 31, 33, 37, 40, 41, 42, 43, 45, 47, 48, 52, 53, 56, 58, 60, 61, 62, 63]
def sbU_34_blks : List Nat := [3, 6, 7, 9, 11, 15, 18, 22, 24, 25, 26, 27, 30, 31, 33, 36, 37, 38, 39, 41, 45, 47, 48, 52, 54, 56, 57, 60, 61, 62, 63]
def sbU_35_blks : List Nat := [5, 10, 11, 14, 15, 20, 21, 26, 30, 31, 33, 37, 42, 43, 47, 48, 49, 52, 53, 58, 59, 62, 63]
def sbU_36_blks : List Nat := [5, 6, 7, 9, 13, 15, 20, 22, 24, 25, 28, 29, 30, 31, 33, 34, 35, 38, 39, 41, 43, 47, 48, 50, 54, 56, 57, 58, 59, 62, 63]
def sbU_37_blks : List Nat := [5, 9, 10, 11, 13, 15, 20, 21, 24, 26, 28, 29, 30, 31, 33, 34, 35, 37, 39, 42, 43, 47, 48, 50, 52, 53, 54, 55, 58, 62, 63]
def sbU_38_blks : List Nat := [6, 7, 9, 14, 15, 22, 24, 25, 30, 31, 33, 38, 39, 41, 47, 48, 49, 54, 55, 56, 57, 62, 63]
def sbU_39_blks : List Nat := [5, 6, 7, 10, 14, 15, 20, 21, 24, 26, 28, 29, 30, 31, 33, 34, 35, 37, 39, 42, 43, 47, 48, 49, 53, 56, 57, 58, 59, 61, 63]
def sbU_40_blks : List Nat := [6, 9, 11, 13, 15, 20, 22, 25, 29, 31, 34, 38, 41, 43, 47, 48, 50, 52, 54, 57, 59, 61, 63]
def sbU_41_blks : List Nat := [3, 6, 7, 9, 11, 15, 17, 19, 23, 25, 27, 31, 33, 35, 39, 41, 43, 47, 48, 49, 50, 51, 54, 55, 57, 59, 63, 66, 70, 72, 73, 74, 75, 78, 79, 80, 82, 86, 88, 90, 94, 96, 98, 102, 104, 106, 110, 112, 114, 118, 120, 121, 122, 123, 126, 127, 129, 132, 133, 134, 135, 137, 141, 143, 145, 149, 151, 153, 157, 159, 161, 165, 167, 169, 173, 175, 176, 177, 180, 181, 182, 183, 185, 189, 191, 192, 196, 198, 200, 201, 204, 205, 206, 207, 208, 212, 214, 216, 220, 222, 224, 228, 230, 232, 236, 238, 240, 244, 246, 248, 249, 252, 253, 254, 255]
def sbU_42_blks : List Nat := [5, 7, 10, 13, 15, 21, 24, 26, 29, 31, 34, 37, 39, 42, 47, 48, 50, 53, 55, 56, 58, 61, 63]
def sbU_43_blks : List Nat := [6, 9, 10, 11, 14, 15, 20, 22, 24, 25, 28, 29, 30, 31, 33, 34, 35, 38, 39, 41, 43, 47, 48, 49, 52, 53, 54, 55, 57, 61, 63]
def sbU_44_blks : List Nat := [5, 6, 7, 9, 13, 15, 17, 21, 23, 25, 29, 31, 33, 37, 39, 41, 45, 47, 48, 49, 52, 53, 54, 55, 57, 61, 63, 68, 70, 72, 73, 76, 77, 78, 79, 80, 84, 86, 88, 92, 94, 96, 100, 102, 104, 108, 110, 112, 116, 118, 120, 121, 124, 125, 126, 127, 129, 130, 131, 134, 135, 137, 139, 143, 145, 147, 151, 153, 155, 159, 161, 163, 167, 169, 171, 175, 176, 177, 178, 179, 182, 183, 185, 187, 191, 192, 194, 198, 200, 201, 202, 203, 206, 207, 208, 210, 214, 216, 218, 222, 224, 226, 230, 232, 234, 238, 240, 242, 246, 248, 249, 250, 251, 254, 255]
def sbU_45_blks : List Nat := [6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 23, 25, 31, 33, 39, 41, 47, 48, 49, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 86, 88, 94, 96, 102, 104, 110, 112, 118, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 137, 143, 145, 151, 153, 159, 161, 167, 169, 175, 176, 177, 178, 179, 180, 181, 182, 183, 185, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 206, 207, 208, 214, 216, 222, 224, 230, 232, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 254, 255]
def sbU_46_blks : List Nat := [6, 7, 9, 15, 17, 22, 23, 25, 31, 33, 39, 41, 47, 48, 49, 54, 55, 57, 63, 70, 72, 73, 78, 79, 80, 86, 88, 89, 94, 95, 96, 102, 104, 110, 112, 118, 120, 121, 126, 127, 129, 134, 135, 137, 143, 145, 151, 153, 159, 160, 161, 166, 167, 169, 175, 176, 177, 182, 183, 185, 191, 192, 198, 200, 201, 206, 207, 208, 214, 216, 222, 224, 230, 232, 233, 238, 239, 240, 246, 248, 249, 254, 255]
def sbU_47_blks : List Nat := [6, 7, 9, 15, 17, 23, 25, 31, 33, 38, 39, 41, 47, 48, 49, 54, 55, 57, 63, 70, 72, 73, 78, 79, 80, 86, 88, 94, 96, 102, 104, 105, 110, 111, 112, 118, 120, 121, 126, 127, 129, 134, 135, 137, 143, 144, 145, 150, 151, 153, 159, 161, 167, 169, 175, 176, 177, 182, 183, 185, 191, 192, 198, 200, 201, 206, 207, 208, 214, 216, 217, 222, 223, 224, 230, 232, 238, 240, 246, 248, 249, 254, 255]
def sbU_48_blks : List Nat := [5, 10, 12, 13, 14, 15, 17, 21, 24, 25, 26, 27, 29, 31, 34, 36, 37, 38, 39, 42, 46, 47, 48, 49, 50, 51, 53, 55, 58, 59, 63]
def sbU_49_blks : List Nat := [6, 9, 12, 13, 14, 15, 18, 22, 24, 25, 26, 27, 30, 31, 33, 36, 37, 38, 39, 41, 45, 47, 48, 49, 50, 51, 54, 55, 57, 59, 63]
def sbU_50_blks : List Nat := [6, 9, 11, 13, 15, 48, 50, 52, 54, 57, 59, 61, 63, 68, 70, 73, 77, 79, 112, 116, 118, 121, 125, 127, 130, 134, 137, 139, 143, 176, 178, 182, 185, 187, 191, 192, 194, 196, 198, 201, 203, 205, 207, 240, 242, 244, 246, 249, 251, 253, 255]
def sbU_51_blks : List Nat := [6, 9, 10, 11, 12, 13, 14, 15, 48, 50, 54, 56, 57, 58, 59, 60, 61, 62, 63, 68, 70, 72, 73, 74, 75, 76, 77, 78, 79, 112, 116, 118, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 137, 139, 143, 176, 177, 178, 179, 180, 181, 182, 183, 185, 187, 191, 192, 193, 194, 195, 196, 197, 198, 199, 201, 205, 207, 240, 241, 242, 243, 244, 245, 246, 247, 249, 253, 255]
def sbU_52_blks : List Nat := [6, 9, 11, 15, 18, 22, 25, 27, 31, 48, 50, 54, 57, 59, 63, 68, 70, 73, 77, 79, 80, 84, 86, 89, 93, 95, 112, 116, 118, 121, 125, 127, 130, 134, 137, 139, 143, 160, 162, 166, 169, 171, 175, 176, 178, 182, 185, 187, 191, 192, 196, 198, 201, 205, 207, 224, 228, 230, 233, 237, 239, 240, 244, 246, 249, 253, 255]
def sbU_53_blks : List Nat := [6, 9, 11, 15, 34, 38, 41, 43, 47, 48, 50, 54, 57, 59, 63, 68, 70, 73, 77, 79, 96, 100, 102, 105, 109, 111, 112, 116, 118, 121, 125, 127, 130, 134, 137, 139, 143, 144, 146, 150, 153, 155, 159, 176, 178, 182, 185, 187, 191, 192, 196, 198, 201, 205, 207, 208, 212, 214, 217, 221, 223, 240, 244, 246, 249, 253, 255]
def sbU_54_blks : List Nat := [6, 9, 10, 11, 12, 13, 14, 15, 48, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 66, 70, 72, 73, 74, 75, 76, 77, 78, 79, 112, 114, 118, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 137, 141, 143, 176, 177, 178, 179, 180, 181, 182, 183, 185, 189, 191, 192, 193, 194, 195, 196, 197, 198, 199, 201, 203, 207, 240, 241, 242, 243, 244, 245, 246, 247, 249, 251, 255]
def sbU_55_blks : List Nat := [6, 9, 13, 15, 20, 22, 25, 29, 31, 48, 52, 54, 57, 61, 63, 66, 70, 73, 75, 79, 80, 82, 86, 89, 91, 95, 112, 114, 118, 121, 123, 127, 132, 134, 137, 141, 143, 160, 164, 166, 169, 173, 175, 176, 180, 182, 185, 189, 191, 192, 194, 198, 201, 203, 207, 224, 226, 230, 233, 235, 239, 240, 242, 246, 249, 251, 255]
def sbU_56_blks : List Nat := [6, 9, 13, 15, 36, 38, 41, 45, 47, 48, 52, 54, 57, 61, 63, 66, 70, 73, 75, 79, 96, 98, 102, 105, 107, 111, 112, 114, 118, 121, 123, 127, 132, 134, 137, 141, 143, 144, 148, 150, 153, 157, 159, 176, 180, 182, 185, 189, 191, 192, 194, 198, 201, 203, 207, 208, 210, 214, 217, 219, 223, 240, 242, 246, 249, 251, 255]
def sbU_57_blks : List Nat := [6, 9, 10, 11, 12, 13, 14, 15, 22, 24, 25, 26, 27, 28, 29, 30, 31, 48, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 95, 112, 113, 114, 115, 116, 117, 118, 119, 121, 127, 134, 136, 137, 138, 139, 140, 141, 142, 143, 160, 166, 168, 169, 170, 171, 172, 173, 174, 175, 176, 182, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 201, 207, 224, 225, 226, 227, 228, 229, 230, 231, 233, 239, 240, 241, 242, 243, 244, 245, 246, 247, 249, 255]
def sbU_58_blks : List Nat := [6, 9, 10, 11, 12, 13, 14, 15, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 79, 96, 97, 98, 99, 100, 101, 102, 103, 105, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 127, 134, 136, 137, 138, 139, 140, 141, 142, 143, 144, 150, 152, 153, 154, 155, 156, 157, 158, 159, 176, 182, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 201, 207, 208, 209, 210, 211, 212, 213, 214, 215, 217, 223, 240, 241, 242, 243, 244, 245, 246, 247, 249, 255]
def sbU_59_blks : List Nat := [6, 9, 15, 22, 25, 31, 38, 41, 47, 48, 54, 57, 63, 70, 73, 79, 96, 102, 105, 111, 112, 118, 121, 127, 134, 137, 143, 144, 150, 153, 159, 176, 182, 185, 191, 192, 198, 201, 207, 208, 214, 217, 223, 224, 230, 233, 239, 240, 246, 249, 255]
def sbU_60_blks : List Nat := [3, 7, 11, 15, 18, 22, 26, 30, 31, 33, 37, 41, 45, 47, 48, 52, 56, 60, 61, 62, 63]
def sbU_61_blks : List Nat := [6, 15, 20, 29, 31, 34, 43, 47, 48, 57, 59, 61, 63]
def sbU_62_blks : List Nat := [10, 15, 24, 29, 31, 34, 39, 47, 48, 53, 55, 61, 63]
def sbU_63_blks : List Nat := [5, 6, 7, 9, 10, 11, 15]
def sbU_64_blks : List Nat := [3, 7, 11, 15, 18, 22, 26, 30, 31, 33, 37, 41, 45, 47, 48, 52, 56, 60, 61, 62, 63]
def sbU_65_blks : List Nat := [5, 15, 20, 30, 31, 33, 43, 47, 48, 58, 59, 62, 63]
def sbU_66_blks : List Nat := [9, 15, 24, 30, 31, 33, 39, 47, 48, 54, 55, 62, 63]
def sbU_67_blks : List Nat := [5, 6, 7, 9, 10, 11, 15]
def sbU_68_blks : List Nat := [3, 7, 11, 15, 18, 22, 26, 30, 31, 33, 37, 41, 45, 47, 48, 52, 56, 60, 61, 62, 63]
def sbU_69_blks : List Nat := [6, 15, 20, 29, 31, 34, 43, 47, 48, 57, 59, 61, 63]
def sbU_70_blks : List Nat := [10, 15, 24, 29, 31, 34, 39, 47, 48, 53, 55, 61, 63]
def sbU_71_blks : List Nat := [5, 6, 7, 9, 10, 11, 15]
def sbU_72_blks : List Nat := [3, 7, 11, 15, 18, 22, 26, 30, 31, 33, 37, 41, 45, 47, 48, 52, 56, 60, 61, 62, 63]
def sbU_73_blks : List Nat := [5, 15, 20, 30, 31, 33, 43, 47, 48, 58, 59, 62, 63]
def sbU_74_blks : List Nat := [9, 15, 24, 30, 31, 33, 39, 47, 48, 54, 55, 62, 63]
def sbU_75_blks : List Nat := [5, 6, 7, 9, 10, 11, 15]
def sbU_76_blks : List Nat := [3, 7, 11, 15, 18, 22, 26, 30, 31, 33, 37, 41, 45, 47, 48, 52, 56, 60, 61, 62, 63]
def sbU_77_blks : List Nat := [6, 15, 20, 29, 31, 34, 43, 47, 48, 57, 59, 61, 63]
def sbU_78_blks : List Nat := [10, 15, 24, 29, 31, 34, 39, 47, 48, 53, 55, 61, 63]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_0_ok : checkSbUnitFast 1 [] none sbU_0_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_1_ok : checkSbUnitFast 2 [] none sbU_1_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_2_ok : checkSbUnitFast 3 [] none sbU_2_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_3_ok : checkSbUnitFast 1 [0] none sbU_3_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_4_ok : checkSbUnitFast 2 [0] none sbU_4_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_5_ok : checkSbUnitFast 1 [1] none sbU_5_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_6_ok : checkSbUnitFast 2 [1] none sbU_6_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_7_ok : checkSbUnitFast 3 [1] none sbU_7_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_8_ok : checkSbUnitFast 1 [2] none sbU_8_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_9_ok : checkSbUnitFast 2 [2] none sbU_9_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_10_ok : checkSbUnitFast 3 [2] none sbU_10_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_11_ok : checkSbUnitFast 1 [3] none sbU_11_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_12_ok : checkSbUnitFast 2 [3] none sbU_12_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_13_ok : checkSbUnitFast 3 [3] none sbU_13_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_14_ok : checkSbUnitFast 3 [5] none sbU_14_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_15_ok : checkSbUnitFast 3 [30] none sbU_15_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_16_ok : checkSbUnitFast 3 [31] none sbU_16_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_17_ok : checkSbUnitFast 1 [0, 0] (some 0) sbU_17_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_18_ok : checkSbUnitFast 2 [0, 0] (some 0) sbU_18_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_19_ok : checkSbUnitFast 1 [1, 1] (some 1) sbU_19_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_20_ok : checkSbUnitFast 2 [1, 1] (some 1) sbU_20_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_21_ok : checkSbUnitFast 3 [1, 1] (some 1) sbU_21_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_22_ok : checkSbUnitFast 1 [2, 2] (some 2) sbU_22_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_23_ok : checkSbUnitFast 2 [2, 2] (some 2) sbU_23_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_24_ok : checkSbUnitFast 3 [2, 2] (some 2) sbU_24_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_25_ok : checkSbUnitFast 1 [3, 3] (some 3) sbU_25_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_26_ok : checkSbUnitFast 2 [3, 3] (some 3) sbU_26_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_27_ok : checkSbUnitFast 3 [3, 3] (some 3) sbU_27_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_28_ok : checkSbUnitFast 3 [5, 5] (some 5) sbU_28_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_29_ok : checkSbUnitFast 3 [30, 30] (some 30) sbU_29_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_30_ok : checkSbUnitFast 3 [31, 31] (some 31) sbU_30_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_31_ok : checkSbUnitFast 4 [5, 5] (some 5) sbU_31_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_32_ok : checkSbUnitFast 5 [5, 5] (some 5) sbU_32_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_33_ok : checkSbUnitFast 1 [0, 1] none sbU_33_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_34_ok : checkSbUnitFast 2 [0, 1] none sbU_34_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_35_ok : checkSbUnitFast 1 [0, 2] none sbU_35_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_36_ok : checkSbUnitFast 2 [0, 2] none sbU_36_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_37_ok : checkSbUnitFast 1 [0, 3] none sbU_37_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_38_ok : checkSbUnitFast 2 [0, 3] none sbU_38_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_39_ok : checkSbUnitFast 1 [1, 2] none sbU_39_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_40_ok : checkSbUnitFast 2 [1, 2] none sbU_40_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_41_ok : checkSbUnitFast 3 [1, 2] none sbU_41_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_42_ok : checkSbUnitFast 1 [1, 3] none sbU_42_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_43_ok : checkSbUnitFast 2 [1, 3] none sbU_43_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_44_ok : checkSbUnitFast 3 [1, 3] none sbU_44_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_45_ok : checkSbUnitFast 3 [1, 5] none sbU_45_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_46_ok : checkSbUnitFast 3 [1, 30] none sbU_46_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_47_ok : checkSbUnitFast 3 [1, 31] none sbU_47_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_48_ok : checkSbUnitFast 1 [2, 3] none sbU_48_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_49_ok : checkSbUnitFast 2 [2, 3] none sbU_49_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_50_ok : checkSbUnitFast 3 [2, 3] none sbU_50_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_51_ok : checkSbUnitFast 3 [2, 5] none sbU_51_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_52_ok : checkSbUnitFast 3 [2, 30] none sbU_52_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_53_ok : checkSbUnitFast 3 [2, 31] none sbU_53_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_54_ok : checkSbUnitFast 3 [3, 5] none sbU_54_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_55_ok : checkSbUnitFast 3 [3, 30] none sbU_55_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_56_ok : checkSbUnitFast 3 [3, 31] none sbU_56_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_57_ok : checkSbUnitFast 3 [5, 30] none sbU_57_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_58_ok : checkSbUnitFast 3 [5, 31] none sbU_58_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_59_ok : checkSbUnitFast 3 [30, 31] none sbU_59_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_60_ok : checkSbUnitFast 4 [4, 5] none sbU_60_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_61_ok : checkSbUnitFast 4 [5, 6] none sbU_61_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_62_ok : checkSbUnitFast 4 [5, 8] none sbU_62_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_63_ok : checkSbUnitFast 7 [10] none sbU_63_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_64_ok : checkSbUnitFast 10 [10, 11] none sbU_64_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_65_ok : checkSbUnitFast 10 [10, 12] none sbU_65_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_66_ok : checkSbUnitFast 10 [10, 14] none sbU_66_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_67_ok : checkSbUnitFast 8 [11] none sbU_67_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_68_ok : checkSbUnitFast 11 [10, 11] none sbU_68_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_69_ok : checkSbUnitFast 11 [11, 12] none sbU_69_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_70_ok : checkSbUnitFast 11 [11, 14] none sbU_70_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_71_ok : checkSbUnitFast 13 [16] none sbU_71_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_72_ok : checkSbUnitFast 16 [16, 17] none sbU_72_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_73_ok : checkSbUnitFast 16 [16, 18] none sbU_73_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_74_ok : checkSbUnitFast 16 [16, 20] none sbU_74_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_75_ok : checkSbUnitFast 14 [17] none sbU_75_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_76_ok : checkSbUnitFast 17 [16, 17] none sbU_76_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_77_ok : checkSbUnitFast 17 [17, 18] none sbU_77_blks = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sbU_78_ok : checkSbUnitFast 17 [17, 20] none sbU_78_blks = true := by decide +kernel

def case_K0_wits : List (Nat × List Nat) := [(352454677, [0, 9, 6]), (352454696, [0, 6, 9]), (352454677, [10, 9, 0]), (352454675, [5, 0, 6])]
def case_K0_spec : CaseSpec :=
  { extra := [], vars := [1, 2, 3], bound := 5, allowDOnly := none, forbidIso := false,
     blks := [sbU_0_blks, sbU_1_blks, sbU_2_blks], wits := case_K0_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K0_ok : checkCase case_K0_spec = true := by decide +kernel
def case_K1_0_wits : List (Nat × List Nat) := [(1291978796, [0, 7, 57]), (1291978792, [0, 22, 57]), (352454677, [0, 25, 6])]
def case_K1_0_spec : CaseSpec :=
  { extra := [0], vars := [1, 2, 3], bound := 6, allowDOnly := none, forbidIso := false,
     blks := [sbU_3_blks, sbU_4_blks, sbU_2_blks], wits := case_K1_0_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K1_0_ok : checkCase case_K1_0_spec = true := by decide +kernel
def case_K1_1_wits : List (Nat × List Nat) := [(352454688, [0, 22, 72]), (352454677, [0, 9, 6]), (1291978792, [0, 22, 57]), (352454688, [0, 20, 72]), (352454700, [0, 11, 15]), (1291978792, [26, 0, 57]), (1276399936, [0, 20, 104]), (1276399936, [0, 20, 96]), (387207488, [0, 20, 88]), (387207488, [0, 20, 80]), (352454677, [0, 11, 6]), (352454688, [26, 0, 72]), (352454677, [0, 25, 6]), (352454677, [24, 11, 0]), (352454688, [24, 0, 72]), (352454677, [0, 25, 70]), (352454675, [21, 0, 70]), (352454677, [10, 25, 0])]
def case_K1_1_spec : CaseSpec :=
  { extra := [1], vars := [1, 2, 3], bound := 6, allowDOnly := none, forbidIso := false,
     blks := [sbU_5_blks, sbU_6_blks, sbU_7_blks], wits := case_K1_1_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K1_1_ok : checkCase case_K1_1_spec = true := by decide +kernel
def case_K1_2_wits : List (Nat × List Nat) := [(352454677, [0, 9, 6]), (352454677, [0, 9, 68]), (352454677, [0, 9, 70]), (352454696, [0, 18, 15]), (352454677, [0, 13, 68]), (1291978792, [0, 18, 57]), (352454675, [5, 0, 6]), (352454696, [0, 6, 77]), (1291978792, [0, 6, 57]), (352454675, [5, 6, 0]), (352454675, [17, 18, 0]), (352454677, [0, 25, 6]), (352454675, [17, 0, 68]), (1291978792, [10, 0, 121]), (1291978792, [10, 0, 59])]
def case_K1_2_spec : CaseSpec :=
  { extra := [2], vars := [1, 2, 3], bound := 6, allowDOnly := none, forbidIso := false,
     blks := [sbU_8_blks, sbU_9_blks, sbU_10_blks], wits := case_K1_2_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K1_2_ok : checkCase case_K1_2_spec = true := by decide +kernel
def case_K1_3_wits : List (Nat × List Nat) := [(352454677, [0, 9, 6]), (1291978773, [0, 9, 52]), (352454677, [0, 9, 70]), (352454675, [5, 0, 66]), (1291978773, [0, 17, 112]), (352454677, [0, 17, 70]), (352454675, [5, 0, 6]), (352454677, [0, 25, 70]), (352454675, [13, 0, 66]), (352454677, [18, 17, 0]), (1291978792, [0, 6, 121]), (352454677, [10, 9, 0]), (352454677, [0, 17, 66]), (352454675, [21, 0, 6]), (1291978792, [0, 6, 61])]
def case_K1_3_spec : CaseSpec :=
  { extra := [3], vars := [1, 2, 3], bound := 6, allowDOnly := none, forbidIso := false,
     blks := [sbU_11_blks, sbU_12_blks, sbU_13_blks], wits := case_K1_3_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K1_3_ok : checkCase case_K1_3_spec = true := by decide +kernel
def case_K1_5_wits : List (Nat × List Nat) := [(352454677, [0, 9, 6]), (352454677, [10, 9, 0])]
def case_K1_5_spec : CaseSpec :=
  { extra := [5], vars := [1, 2, 3], bound := 6, allowDOnly := none, forbidIso := false,
     blks := [sbU_0_blks, sbU_1_blks, sbU_14_blks], wits := case_K1_5_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K1_5_ok : checkCase case_K1_5_spec = true := by decide +kernel
def case_K1_30_wits : List (Nat × List Nat) := [(1082263573, [0, 9, 6]), (373164053, [0, 9, 22]), (373164053, [0, 9, 70]), (1082263592, [0, 6, 9]), (1082263573, [10, 9, 0]), (1082263571, [5, 0, 6]), (373164051, [5, 0, 22]), (373164051, [5, 0, 70])]
def case_K1_30_spec : CaseSpec :=
  { extra := [30], vars := [1, 2, 3], bound := 5, allowDOnly := none, forbidIso := false,
     blks := [sbU_0_blks, sbU_1_blks, sbU_15_blks], wits := case_K1_30_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K1_30_ok : checkCase case_K1_30_spec = true := by decide +kernel
def case_K1_31_wits : List (Nat × List Nat) := [(1082263573, [0, 9, 6]), (1082263573, [0, 9, 38]), (1082263573, [0, 9, 70]), (1082263592, [0, 6, 9]), (1082263573, [10, 9, 0]), (1082263571, [5, 0, 6]), (1082263571, [5, 0, 38]), (1082263571, [5, 0, 70])]
def case_K1_31_spec : CaseSpec :=
  { extra := [31], vars := [1, 2, 3], bound := 5, allowDOnly := none, forbidIso := false,
     blks := [sbU_0_blks, sbU_1_blks, sbU_16_blks], wits := case_K1_31_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K1_31_ok : checkCase case_K1_31_spec = true := by decide +kernel
def case_K2A_0_wits : List (Nat × List Nat) := [(1291978796, [0, 7, 57]), (352454700, [0, 7, 9]), (352454677, [48, 7, 0]), (1291978792, [0, 54, 57]), (352454696, [0, 54, 9]), (352454675, [53, 54, 0]), (1291978796, [0, 23, 57]), (352454700, [0, 23, 9]), (352454677, [48, 23, 0]), (1291978792, [0, 38, 57]), (352454696, [0, 38, 9]), (352454675, [53, 38, 0]), (1291978796, [0, 39, 57]), (352454700, [0, 39, 9]), (352454677, [48, 39, 0]), (1291978792, [0, 22, 57]), (352454696, [0, 22, 9]), (352454675, [53, 22, 0]), (1291978792, [0, 6, 57]), (352454696, [0, 6, 9]), (352454677, [10, 57, 0]), (1291978792, [10, 0, 57]), (352454677, [58, 57, 0]), (1291978792, [58, 0, 57]), (352454675, [11, 48, 0]), (352454677, [52, 23, 0]), (1291978794, [11, 0, 57]), (352454677, [52, 39, 0]), (352454675, [27, 56, 0]), (352454677, [36, 23, 0]), (352454679, [53, 39, 0]), (352454677, [42, 57, 0]), (1291978792, [42, 0, 57]), (352454675, [27, 48, 0]), (1291978794, [27, 0, 57]), (352454679, [27, 57, 0]), (352454675, [43, 56, 0]), (352454679, [53, 23, 0]), (352454677, [26, 57, 0]), (1291978792, [26, 0, 57]), (352454675, [43, 48, 0]), (352454679, [43, 57, 0]), (1291978794, [43, 0, 57])]
def case_K2A_0_spec : CaseSpec :=
  { extra := [0, 0], vars := [1, 2, 3], bound := 6, allowDOnly := (some 0), forbidIso := false,
     blks := [sbU_17_blks, sbU_18_blks, sbU_2_blks], wits := case_K2A_0_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2A_0_ok : checkCase case_K2A_0_spec = true := by decide +kernel
def case_K2A_1_wits : List (Nat × List Nat) := [(352454688, [0, 54, 72]), (1276399936, [0, 54, 160]), (387207488, [0, 54, 144]), (352454688, [0, 54, 136]), (1276399936, [0, 54, 96]), (387207488, [0, 54, 80]), (352454688, [0, 54, 200]), (352454677, [0, 9, 6]), (1291978792, [0, 54, 185]), (1291978792, [0, 54, 121]), (1291978792, [0, 54, 57]), (352454688, [0, 52, 72]), (1276399936, [0, 52, 160]), (387207488, [0, 52, 144]), (352454688, [0, 52, 136]), (1276399936, [0, 52, 96]), (387207488, [0, 52, 80]), (352454688, [0, 52, 200]), (352454700, [0, 11, 15]), (352454675, [15, 52, 0]), (352454688, [48, 0, 72]), (1276399936, [0, 38, 160]), (387207488, [0, 38, 144]), (352454688, [0, 38, 136]), (387207488, [0, 38, 152]), (1276399936, [0, 38, 168]), (352454688, [48, 0, 200]), (352454677, [0, 25, 6]), (352454677, [0, 25, 70]), (352454696, [0, 38, 9]), (387207496, [0, 38, 17]), (387207496, [0, 38, 25]), (1276399944, [0, 38, 33]), (1276399944, [0, 38, 41]), (352454675, [53, 0, 134]), (1276399936, [0, 36, 160]), (387207488, [0, 36, 144]), (352454688, [0, 36, 136]), (387207488, [0, 36, 152]), (1276399936, [0, 36, 168]), (352454700, [0, 27, 15]), (352454700, [0, 27, 79]), (1276399936, [48, 0, 96]), (387207488, [48, 0, 80]), (352454675, [15, 36, 0]), (387207488, [0, 22, 88]), (1276399936, [0, 22, 104]), (352454688, [48, 0, 136]), (352454677, [0, 41, 6]), (352454696, [0, 22, 9]), (387207496, [0, 22, 17]), (387207496, [0, 22, 25]), (1276399944, [0, 22, 33]), (1276399944, [0, 22, 41]), (352454675, [53, 0, 70]), (387207488, [0, 20, 88]), (1276399936, [0, 20, 104]), (352454700, [0, 43, 15]), (1276399936, [48, 0, 160]), (387207488, [48, 0, 144]), (352454675, [15, 20, 0]), (352454677, [0, 57, 6]), (1291978792, [0, 6, 57]), (352454698, [23, 0, 79]), (352454677, [40, 11, 0]), (1291978779, [23, 0, 55]), (352454677, [40, 25, 0]), (352454677, [40, 27, 0]), (352454688, [40, 0, 136]), (1276399936, [0, 22, 96]), (387207488, [0, 22, 80]), (352454688, [0, 22, 72]), (352454677, [0, 41, 134]), (352454675, [23, 0, 70]), (1276399936, [0, 20, 96]), (387207488, [0, 20, 80]), (1276399936, [40, 0, 160]), (387207488, [40, 0, 144]), (352454700, [0, 43, 143]), (1291978792, [18, 0, 57]), (387207500, [0, 43, 23]), (352454688, [0, 20, 72]), (387207500, [0, 43, 31]), (1276399948, [0, 43, 39]), (1276399948, [0, 43, 47]), (352454677, [0, 43, 134]), (352454677, [0, 43, 6]), (387207488, [40, 0, 152]), (1276399936, [40, 0, 168]), (352454677, [0, 57, 134]), (387207492, [0, 57, 150]), (1276399940, [0, 57, 166]), (352454692, [0, 57, 142]), (352454688, [18, 0, 72]), (352454677, [24, 11, 0]), (352454688, [24, 0, 72]), (1291978779, [39, 0, 55]), (352454675, [39, 0, 134]), (1276399936, [24, 0, 96]), (387207488, [24, 0, 80]), (1291978792, [34, 0, 57]), (387207500, [0, 27, 23]), (387207500, [0, 27, 31]), (1276399948, [0, 27, 39]), (1276399948, [0, 27, 47]), (352454677, [0, 27, 6]), (352454677, [0, 27, 70]), (352454698, [39, 0, 143]), (352454677, [24, 41, 0]), (352454677, [24, 43, 0]), (387207488, [24, 0, 88]), (1276399936, [24, 0, 104]), (352454677, [0, 57, 70]), (387207492, [0, 57, 86]), (1276399940, [0, 57, 102]), (352454692, [0, 57, 78]), (352454688, [34, 0, 136]), (1276399936, [0, 48, 160]), (1276399936, [0, 48, 96]), (387207488, [0, 48, 144]), (387207488, [0, 48, 80]), (1276399936, [0, 34, 160]), (387207496, [0, 34, 159]), (387207488, [0, 34, 144]), (1276399944, [0, 34, 175]), (387207496, [0, 18, 95]), (1276399936, [0, 18, 96]), (1276399944, [0, 18, 111]), (387207488, [0, 18, 80])]
def case_K2A_1_spec : CaseSpec :=
  { extra := [1, 1], vars := [1, 2, 3], bound := 7, allowDOnly := (some 1), forbidIso := false,
     blks := [sbU_19_blks, sbU_20_blks, sbU_21_blks], wits := case_K2A_1_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2A_1_ok : checkCase case_K2A_1_spec = true := by decide +kernel
def case_K2A_2_wits : List (Nat × List Nat) := [(352454677, [0, 9, 6]), (352454677, [0, 9, 196]), (352454677, [0, 9, 70]), (352454677, [0, 9, 132]), (352454677, [0, 9, 134]), (352454677, [0, 9, 68]), (352454677, [0, 9, 198]), (352454696, [0, 50, 15]), (352454677, [0, 13, 196]), (352454696, [0, 50, 9]), (352454677, [0, 13, 68]), (352454677, [0, 13, 132]), (352454679, [15, 13, 0]), (352454677, [0, 25, 6]), (352454696, [0, 38, 9]), (1291978794, [15, 0, 187]), (352454677, [0, 25, 132]), (1291978794, [15, 0, 59]), (352454677, [0, 25, 134]), (1291978792, [10, 0, 185]), (352454696, [0, 34, 15]), (352454677, [0, 29, 132]), (1291978792, [0, 34, 121]), (1291978792, [0, 34, 57]), (352454696, [0, 34, 79]), (352454679, [15, 29, 0]), (352454677, [0, 41, 6]), (352454696, [0, 22, 141]), (352454696, [0, 22, 9]), (1291978794, [15, 0, 123]), (1291978792, [10, 0, 121]), (352454696, [0, 18, 15]), (1291978792, [0, 18, 57]), (352454679, [15, 45, 0]), (352454677, [0, 57, 6]), (1291978792, [0, 6, 57]), (1291978794, [27, 0, 249]), (352454679, [27, 25, 0]), (1291978792, [0, 34, 59]), (352454696, [0, 34, 77]), (352454679, [27, 29, 0]), (352454677, [0, 41, 68]), (1291978771, [27, 0, 112]), (1291978792, [10, 0, 59]), (1291978794, [27, 0, 123]), (352454677, [0, 45, 68]), (352454696, [0, 6, 77]), (352454679, [27, 57, 0]), (1291978771, [43, 0, 176]), (1291978794, [43, 0, 249]), (1291978794, [43, 0, 187]), (352454679, [43, 41, 0]), (352454696, [0, 18, 141]), (352454696, [0, 18, 143]), (352454679, [43, 45, 0]), (352454696, [0, 6, 141]), (352454679, [43, 57, 0])]
def case_K2A_2_spec : CaseSpec :=
  { extra := [2, 2], vars := [1, 2, 3], bound := 7, allowDOnly := (some 2), forbidIso := false,
     blks := [sbU_22_blks, sbU_23_blks, sbU_24_blks], wits := case_K2A_2_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2A_2_ok : checkCase case_K2A_2_spec = true := by decide +kernel
def case_K2A_3_wits : List (Nat × List Nat) := [(352454677, [0, 9, 6]), (1291978773, [0, 9, 180]), (352454677, [0, 9, 70]), (1291978773, [0, 9, 116]), (352454677, [0, 9, 134]), (1291978773, [0, 9, 52]), (352454677, [0, 9, 198]), (352454675, [15, 0, 66]), (352454675, [15, 0, 130]), (352454675, [15, 0, 194]), (1291978773, [0, 17, 240]), (352454677, [0, 17, 70]), (1291978773, [0, 17, 112]), (352454677, [0, 17, 198]), (352454677, [48, 17, 0]), (1291978792, [0, 38, 249]), (352454677, [0, 25, 70]), (1291978773, [0, 25, 246]), (1291978792, [10, 0, 121]), (1291978773, [0, 33, 240]), (1291978773, [0, 33, 176]), (352454677, [0, 33, 198]), (352454677, [48, 33, 0]), (1291978792, [0, 22, 249]), (1291978773, [0, 41, 246]), (1291978792, [10, 0, 185]), (1291978773, [0, 49, 240]), (352454677, [0, 49, 198]), (352454677, [48, 49, 0]), (1291978792, [0, 6, 249]), (1291978792, [0, 6, 57]), (352454677, [40, 9, 0]), (352454677, [0, 17, 66]), (1291978773, [0, 17, 116]), (352454677, [0, 17, 194]), (352454675, [23, 0, 6]), (352454675, [23, 0, 130]), (352454675, [23, 0, 134]), (1291978792, [0, 38, 189]), (1291978792, [18, 0, 61]), (1291978773, [0, 33, 180]), (352454677, [40, 33, 0]), (352454677, [40, 41, 0]), (1291978792, [0, 14, 189]), (1291978773, [0, 49, 246]), (1291978792, [18, 0, 185]), (1291978792, [0, 6, 189]), (352454698, [39, 0, 79]), (352454677, [24, 9, 0]), (352454677, [24, 17, 0]), (352454677, [24, 25, 0]), (352454677, [0, 33, 130]), (352454677, [0, 33, 134]), (352454677, [0, 33, 194]), (352454675, [39, 0, 6]), (352454675, [39, 0, 66]), (352454675, [39, 0, 70]), (1291978792, [0, 22, 125]), (1291978792, [34, 0, 61]), (352454677, [0, 41, 134]), (1291978792, [0, 14, 125]), (1291978792, [34, 0, 121]), (1291978792, [0, 6, 125]), (1291978796, [0, 15, 61]), (1291978796, [0, 23, 121]), (1291978796, [0, 39, 185])]
def case_K2A_3_spec : CaseSpec :=
  { extra := [3, 3], vars := [1, 2, 3], bound := 7, allowDOnly := (some 3), forbidIso := false,
     blks := [sbU_25_blks, sbU_26_blks, sbU_27_blks], wits := case_K2A_3_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2A_3_ok : checkCase case_K2A_3_spec = true := by decide +kernel
def case_K2A_5_wits : List (Nat × List Nat) := [(352454677, [0, 9, 6]), (352454677, [10, 9, 0])]
def case_K2A_5_spec : CaseSpec :=
  { extra := [5, 5], vars := [1, 2, 3], bound := 7, allowDOnly := (some 5), forbidIso := false,
     blks := [sbU_0_blks, sbU_1_blks, sbU_28_blks], wits := case_K2A_5_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2A_5_ok : checkCase case_K2A_5_spec = true := by decide +kernel
def case_K2A_30_wits : List (Nat × List Nat) := [(1082263573, [0, 9, 6]), (373164053, [0, 9, 22]), (1312688149, [0, 9, 54]), (373164053, [0, 9, 70]), (373164053, [0, 9, 86]), (1312688149, [0, 9, 102]), (373164053, [0, 9, 134]), (373164053, [0, 9, 150]), (1312688149, [0, 9, 166]), (373164053, [0, 9, 198]), (1082263573, [10, 9, 0]), (1082263571, [5, 0, 6])]
def case_K2A_30_spec : CaseSpec :=
  { extra := [30, 30], vars := [1, 2, 3], bound := 6, allowDOnly := (some 30), forbidIso := false,
     blks := [sbU_0_blks, sbU_1_blks, sbU_29_blks], wits := case_K2A_30_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2A_30_ok : checkCase case_K2A_30_spec = true := by decide +kernel
def case_K2A_31_wits : List (Nat × List Nat) := [(1082263573, [0, 9, 6]), (1082263573, [0, 9, 38]), (25298965, [0, 9, 54]), (1082263573, [0, 9, 70]), (25298965, [0, 9, 86]), (1082263573, [0, 9, 102]), (1082263573, [0, 9, 134]), (25298965, [0, 9, 150]), (1082263573, [0, 9, 166]), (1082263573, [0, 9, 198]), (1082263573, [10, 9, 0]), (1082263571, [5, 0, 6])]
def case_K2A_31_spec : CaseSpec :=
  { extra := [31, 31], vars := [1, 2, 3], bound := 6, allowDOnly := (some 31), forbidIso := false,
     blks := [sbU_0_blks, sbU_1_blks, sbU_30_blks], wits := case_K2A_31_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2A_31_ok : checkCase case_K2A_31_spec = true := by decide +kernel
def case_K2A_5_1234_wits : List (Nat × List Nat) := [(352454677, [0, 9, 6, 63]), (352454677, [0, 15, 132, 15]), (352454677, [0, 15, 132, 29]), (352454688, [0, 0, 132, 18]), (352454677, [10, 9, 0, 63]), (352454677, [0, 15, 68, 15]), (352454688, [0, 0, 68, 34]), (352454677, [0, 15, 68, 45]), (352454688, [0, 0, 12, 48]), (352454677, [0, 15, 12, 29]), (352454677, [0, 15, 12, 45])]
def case_K2A_5_1234_spec : CaseSpec :=
  { extra := [5, 5], vars := [1, 2, 3, 4], bound := 8, allowDOnly := (some 5), forbidIso := false,
     blks := [sbU_0_blks, sbU_1_blks, sbU_28_blks, sbU_31_blks], wits := case_K2A_5_1234_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2A_5_1234_ok : checkCase case_K2A_5_1234_spec = true := by decide +kernel
def case_K2A_5_1235_wits : List (Nat × List Nat) := [(352454677, [0, 9, 6, 0]), (352454677, [0, 15, 132, 48]), (352454677, [0, 15, 132, 34]), (352454688, [0, 0, 132, 45]), (352454677, [10, 9, 0, 0]), (352454677, [0, 15, 68, 48]), (352454688, [0, 0, 68, 29]), (352454677, [0, 15, 68, 18]), (352454688, [0, 0, 12, 15]), (352454677, [0, 15, 12, 34]), (352454677, [0, 15, 12, 18])]
def case_K2A_5_1235_spec : CaseSpec :=
  { extra := [5, 5], vars := [1, 2, 3, 5], bound := 8, allowDOnly := (some 5), forbidIso := false,
     blks := [sbU_0_blks, sbU_1_blks, sbU_28_blks, sbU_32_blks], wits := case_K2A_5_1235_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2A_5_1235_ok : checkCase case_K2A_5_1235_spec = true := by decide +kernel
def case_K2B_0_1_wits : List (Nat × List Nat) := [(352454692, [0, 39, 72]), (1291978788, [0, 39, 120]), (1291978796, [0, 39, 121]), (1291978796, [0, 39, 57]), (352454700, [0, 39, 9]), (352454700, [0, 27, 15]), (387207500, [0, 39, 17]), (1276399940, [0, 39, 104]), (387207500, [0, 39, 25]), (1276399940, [0, 39, 96]), (1276399948, [0, 39, 33]), (387207492, [0, 39, 88]), (1276399948, [0, 39, 41]), (387207492, [0, 39, 80]), (352454688, [40, 24, 78]), (352454700, [0, 39, 73]), (352454677, [40, 27, 0]), (352454688, [40, 0, 72]), (352454700, [0, 3, 15]), (1291978796, [0, 3, 57]), (387207500, [0, 3, 23]), (387207500, [0, 3, 31]), (1276399948, [0, 3, 39]), (1276399948, [0, 3, 47]), (352454675, [23, 0, 6]), (1291978796, [0, 7, 57]), (1291978784, [0, 48, 120]), (1291978792, [0, 6, 57]), (352454696, [0, 6, 9]), (352454698, [23, 0, 15]), (1276399936, [0, 48, 110]), (1276399936, [0, 48, 104]), (1276399936, [0, 48, 102]), (1276399936, [0, 48, 96]), (387207488, [0, 48, 94]), (387207488, [0, 48, 88]), (387207488, [0, 48, 86]), (387207488, [0, 48, 80]), (352454688, [0, 48, 78]), (1291978773, [0, 57, 54]), (352454675, [3, 48, 0]), (1291978792, [0, 54, 57]), (352454675, [23, 52, 0]), (1291978792, [0, 38, 57]), (352454677, [20, 39, 0]), (1291978792, [40, 30, 57]), (352454679, [23, 37, 0]), (1291978792, [0, 22, 57]), (1291978792, [0, 18, 57]), (352454688, [0, 36, 72]), (1276399936, [0, 36, 104]), (1276399936, [0, 36, 96]), (387207488, [0, 36, 88]), (387207488, [0, 36, 80]), (352454677, [0, 27, 6]), (352454688, [48, 0, 78]), (352454677, [48, 3, 0]), (352454688, [48, 0, 72]), (352454700, [0, 7, 9]), (387207500, [0, 7, 17]), (1276399936, [0, 56, 102]), (1276399948, [0, 7, 33]), (1276399948, [0, 7, 41]), (352454677, [48, 7, 0]), (352454677, [10, 57, 0]), (1291978784, [0, 36, 120]), (352454696, [0, 18, 9]), (387207496, [0, 18, 17]), (387207496, [0, 18, 25]), (1276399944, [0, 18, 33]), (1276399944, [0, 18, 41]), (1291978773, [0, 27, 54]), (352454675, [5, 54, 0]), (352454700, [0, 11, 15]), (352454675, [15, 52, 0]), (352454675, [53, 0, 6]), (1291978792, [10, 0, 57]), (1291978796, [40, 15, 57]), (352454677, [18, 33, 0]), (352454690, [43, 0, 72]), (352454688, [20, 36, 78]), (352454675, [33, 18, 0])]
def case_K2B_0_1_spec : CaseSpec :=
  { extra := [0, 1], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_33_blks, sbU_34_blks, sbU_7_blks], wits := case_K2B_0_1_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_0_1_ok : checkCase case_K2B_0_1_spec = true := by decide +kernel
def case_K2B_0_2_wits : List (Nat × List Nat) := [(352454700, [0, 39, 9]), (352454677, [0, 29, 68]), (352454696, [0, 34, 11]), (352454696, [0, 34, 15]), (1291978796, [0, 39, 57]), (352454677, [48, 39, 0]), (352454696, [0, 58, 15]), (1291978794, [15, 0, 59]), (1291978792, [10, 0, 57]), (1291978792, [10, 0, 121]), (352454696, [0, 6, 9]), (352454698, [15, 0, 11]), (352454677, [10, 57, 0]), (352454696, [0, 34, 9]), (352454675, [15, 20, 0]), (1291978792, [58, 0, 121]), (352454677, [58, 57, 0]), (1291978794, [11, 0, 121]), (1291978794, [11, 0, 59]), (352454677, [0, 57, 6]), (352454675, [21, 0, 6]), (352454679, [21, 15, 68]), (352454679, [21, 39, 0]), (352454698, [43, 0, 73]), (352454677, [20, 39, 0]), (352454677, [20, 5, 0]), (352454700, [0, 7, 77]), (352454677, [20, 7, 0]), (352454677, [10, 29, 0]), (352454696, [0, 54, 9]), (1291978792, [10, 0, 59]), (352454677, [30, 29, 0]), (1291978792, [30, 0, 59]), (1291978792, [26, 0, 121]), (1291978792, [26, 0, 59]), (352454675, [43, 48, 0]), (352454679, [49, 39, 0]), (352454675, [49, 0, 68]), (352454679, [49, 43, 6])]
def case_K2B_0_2_spec : CaseSpec :=
  { extra := [0, 2], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_35_blks, sbU_36_blks, sbU_10_blks], wits := case_K2B_0_2_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_0_2_ok : checkCase case_K2B_0_2_spec = true := by decide +kernel
def case_K2B_0_3_wits : List (Nat × List Nat) := [(1291978796, [0, 7, 121]), (1291978796, [0, 7, 61]), (1291978796, [0, 7, 57]), (1291978792, [0, 6, 121]), (1291978796, [0, 15, 61]), (1291978792, [0, 6, 57]), (352454696, [0, 6, 9]), (352454700, [0, 15, 13]), (352454675, [53, 6, 0]), (1291978792, [0, 54, 121]), (352454698, [15, 0, 75]), (1291978792, [10, 0, 57]), (352454675, [53, 54, 0]), (352454675, [53, 0, 6]), (352454679, [15, 25, 66]), (1291978792, [0, 30, 61]), (352454677, [48, 39, 0]), (1291978792, [0, 22, 61]), (352454677, [0, 49, 66]), (352454698, [39, 0, 15]), (352454696, [0, 6, 73]), (352454677, [24, 15, 0]), (352454677, [24, 9, 0]), (1291978773, [0, 25, 52]), (352454677, [0, 25, 70]), (352454677, [24, 25, 0]), (352454696, [0, 6, 13]), (352454675, [29, 6, 0]), (1291978792, [34, 0, 57]), (352454675, [29, 30, 0]), (352454675, [29, 0, 66]), (1291978796, [0, 39, 121]), (1291978792, [0, 22, 121]), (352454679, [39, 49, 6]), (352454698, [43, 0, 9]), (352454675, [43, 48, 0]), (352454677, [0, 25, 6]), (352454679, [43, 49, 0]), (352454679, [43, 25, 0]), (352454675, [43, 24, 0])]
def case_K2B_0_3_spec : CaseSpec :=
  { extra := [0, 3], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_37_blks, sbU_38_blks, sbU_13_blks], wits := case_K2B_0_3_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_0_3_ok : checkCase case_K2B_0_3_spec = true := by decide +kernel
def case_K2B_0_5_wits : List (Nat × List Nat) := []
def case_K2B_0_5_spec : CaseSpec :=
  { extra := [0, 5], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_3_blks, sbU_4_blks, sbU_14_blks], wits := case_K2B_0_5_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_0_5_ok : checkCase case_K2B_0_5_spec = true := by decide +kernel
def case_K2B_0_30_wits : List (Nat × List Nat) := []
def case_K2B_0_30_spec : CaseSpec :=
  { extra := [0, 30], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_3_blks, sbU_4_blks, sbU_15_blks], wits := case_K2B_0_30_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_0_30_ok : checkCase case_K2B_0_30_spec = true := by decide +kernel
def case_K2B_0_31_wits : List (Nat × List Nat) := []
def case_K2B_0_31_spec : CaseSpec :=
  { extra := [0, 31], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_3_blks, sbU_4_blks, sbU_16_blks], wits := case_K2B_0_31_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_0_31_ok : checkCase case_K2B_0_31_spec = true := by decide +kernel
def case_K2B_1_2_wits : List (Nat × List Nat) := [(352454688, [0, 48, 72]), (1291978784, [0, 48, 120]), (352454688, [48, 0, 204]), (352454683, [15, 0, 3]), (352454688, [48, 0, 200]), (1291978784, [48, 0, 248]), (352454677, [0, 57, 6]), (352454696, [0, 6, 9]), (352454677, [0, 15, 132]), (1291978794, [15, 0, 59]), (352454698, [15, 0, 11]), (352454677, [10, 57, 0]), (1291978796, [0, 43, 63]), (352454700, [0, 43, 15]), (352454677, [0, 29, 132]), (1291978773, [0, 29, 180]), (352454696, [0, 34, 9]), (1276399936, [0, 20, 232]), (1276399936, [0, 20, 104]), (387207496, [0, 34, 17]), (1276399936, [0, 20, 236]), (1276399936, [0, 20, 224]), (1276399936, [0, 20, 96]), (387207496, [0, 34, 25]), (1276399936, [0, 20, 228]), (387207488, [0, 20, 216]), (387207488, [0, 20, 88]), (1276399944, [0, 34, 33]), (387207488, [0, 20, 220]), (387207488, [0, 20, 208]), (387207488, [0, 20, 80]), (1276399944, [0, 34, 41]), (387207488, [0, 20, 212]), (352454688, [0, 20, 72]), (352454688, [48, 0, 206]), (1291978792, [0, 34, 57]), (352454677, [0, 43, 6]), (352454677, [0, 9, 134]), (352454696, [0, 54, 73]), (352454675, [15, 20, 0]), (352454677, [0, 9, 6]), (1291978773, [0, 9, 54]), (352454677, [0, 9, 132]), (1291978773, [0, 9, 180]), (352454696, [0, 54, 9]), (352454677, [10, 9, 0]), (1291978796, [0, 11, 63]), (352454700, [0, 11, 15]), (352454677, [0, 11, 132]), (1291978773, [0, 11, 180]), (352454675, [15, 52, 0]), (1291978792, [0, 50, 63]), (352454696, [0, 50, 15]), (352454677, [0, 13, 132]), (1291978773, [0, 13, 180]), (352454696, [0, 50, 79]), (1291978792, [0, 50, 121]), (1291978792, [0, 50, 57]), (387207496, [0, 50, 23]), (387207496, [0, 50, 31]), (1276399944, [0, 50, 39]), (1276399944, [0, 50, 47]), (352454688, [0, 50, 72]), (1291978784, [0, 50, 120]), (352454688, [0, 50, 78]), (352454688, [0, 50, 74]), (352454679, [15, 13, 0]), (352454696, [10, 0, 9]), (1276399936, [48, 0, 232]), (1276399936, [0, 48, 104]), (1276399936, [48, 0, 224]), (1276399936, [0, 48, 96]), (387207488, [48, 0, 216]), (387207488, [0, 48, 88]), (387207488, [48, 0, 208]), (387207488, [0, 48, 80]), (1291978771, [53, 0, 182]), (352454688, [0, 48, 78]), (352454688, [0, 48, 74]), (352454696, [10, 0, 137]), (1291978796, [0, 15, 189]), (352454675, [5, 0, 6]), (352454677, [10, 25, 0]), (1291978792, [0, 34, 63]), (352454679, [15, 29, 0]), (352454677, [10, 41, 0]), (352454677, [24, 15, 0]), (352454688, [0, 20, 204]), (1291978784, [0, 20, 252]), (352454688, [0, 20, 200]), (352454685, [0, 43, 7]), (352454677, [0, 29, 196]), (352454696, [0, 34, 11]), (352454677, [24, 43, 0]), (352454677, [24, 9, 0]), (352454677, [24, 11, 0]), (352454677, [24, 13, 0]), (352454677, [0, 25, 132]), (1291978773, [0, 25, 180]), (352454692, [0, 25, 204]), (352454688, [24, 0, 72]), (352454688, [24, 0, 200]), (352454677, [0, 25, 196]), (1291978773, [0, 25, 54]), (352454677, [0, 25, 70]), (352454677, [0, 25, 134]), (352454677, [0, 25, 198]), (352454677, [24, 25, 192]), (352454692, [0, 25, 78]), (352454688, [24, 0, 74]), (352454677, [24, 25, 66]), (352454692, [0, 29, 204]), (352454675, [39, 0, 134]), (1291978792, [34, 0, 185]), (352454675, [29, 0, 66]), (1291978784, [0, 22, 120]), (352454688, [0, 22, 204]), (352454696, [0, 22, 205]), (1291978773, [0, 41, 54]), (352454696, [0, 22, 141]), (1291978792, [0, 22, 57]), (352454698, [39, 0, 143]), (352454677, [24, 41, 0]), (1291978784, [24, 0, 120]), (352454675, [29, 6, 0]), (352454675, [5, 6, 0]), (352454675, [5, 20, 0]), (1291978779, [7, 0, 51]), (352454688, [56, 0, 200]), (1291978794, [7, 0, 59]), (1291978794, [7, 0, 63]), (352454677, [0, 57, 70]), (352454675, [7, 20, 0]), (352454688, [0, 52, 72]), (1291978779, [7, 0, 183]), (352454675, [21, 6, 0]), (352454690, [21, 0, 78]), (352454690, [21, 0, 74]), (352454675, [21, 0, 70]), (352454675, [21, 0, 66]), (352454675, [21, 0, 6]), (352454690, [29, 0, 74]), (352454679, [29, 15, 0]), (352454677, [0, 25, 6]), (1291978771, [39, 0, 182]), (352454675, [57, 34, 0]), (1291978792, [6, 0, 59]), (352454675, [57, 0, 192]), (387207496, [0, 6, 149]), (1276399936, [24, 0, 104]), (387207496, [0, 6, 157]), (1276399936, [24, 0, 96]), (1276399944, [0, 6, 165]), (387207488, [24, 0, 88]), (1276399944, [0, 6, 173]), (387207488, [24, 0, 80]), (1291978792, [0, 6, 189]), (352454675, [33, 0, 132]), (352454692, [0, 57, 78]), (352454675, [43, 52, 0]), (352454692, [20, 13, 204]), (352454677, [10, 13, 0]), (352454675, [43, 48, 0]), (1291978771, [43, 0, 176]), (352454677, [10, 29, 0]), (1291978792, [10, 0, 59]), (352454688, [20, 0, 78]), (352454688, [20, 0, 74]), (352454675, [33, 48, 0]), (352454675, [33, 34, 0]), (352454675, [35, 48, 0]), (1291978779, [35, 0, 177]), (352454688, [28, 0, 74]), (1291978794, [35, 0, 185]), (1291978794, [35, 0, 189]), (1291978779, [35, 0, 183]), (352454677, [26, 9, 0]), (1291978792, [26, 0, 249]), (1291978792, [26, 0, 123]), (1291978794, [43, 0, 185]), (352454679, [43, 57, 0]), (352454690, [49, 0, 204]), (352454690, [49, 0, 200]), (352454675, [49, 0, 196]), (352454675, [49, 0, 192]), (352454675, [49, 34, 0]), (352454675, [49, 0, 132]), (352454690, [57, 0, 200]), (352454679, [57, 43, 0])]
def case_K2B_1_2_spec : CaseSpec :=
  { extra := [1, 2], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := true,
     blks := [sbU_39_blks, sbU_40_blks, sbU_41_blks], wits := case_K2B_1_2_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_1_2_ok : checkCase case_K2B_1_2_spec = true := by decide +kernel
def case_K2B_1_3_wits : List (Nat × List Nat) := [(352454688, [0, 48, 202]), (352454685, [0, 15, 5]), (1291978784, [0, 48, 248]), (352454696, [0, 6, 9]), (352454700, [0, 15, 13]), (352454675, [53, 6, 0]), (352454688, [0, 20, 72]), (1291978784, [0, 20, 120]), (352454675, [15, 20, 0]), (352454688, [48, 0, 72]), (1291978784, [48, 0, 120]), (352454677, [10, 9, 0]), (1291978781, [0, 11, 53]), (352454688, [0, 52, 200]), (1291978796, [0, 11, 63]), (352454700, [0, 11, 15]), (1291978771, [15, 52, 176]), (1291978794, [15, 0, 187]), (352454698, [15, 0, 139]), (352454700, [0, 11, 143]), (1291978773, [0, 11, 52]), (1291978792, [10, 0, 57]), (1291978796, [0, 11, 61]), (1276399936, [0, 52, 232]), (1276399936, [48, 0, 108]), (387207500, [0, 11, 151]), (1276399936, [0, 52, 224]), (1276399936, [48, 0, 100]), (387207500, [0, 11, 159]), (387207488, [0, 52, 216]), (387207488, [48, 0, 92]), (1276399948, [0, 11, 167]), (387207488, [0, 52, 208]), (387207488, [48, 0, 84]), (1276399948, [0, 11, 175]), (352454688, [48, 0, 76]), (352454677, [0, 11, 134]), (352454675, [15, 0, 130]), (352454688, [48, 0, 78]), (352454677, [48, 11, 70]), (352454677, [0, 11, 6]), (352454675, [53, 0, 6]), (352454675, [53, 0, 70]), (352454696, [10, 0, 9]), (1276399936, [0, 48, 238]), (1276399936, [0, 48, 230]), (387207488, [0, 48, 222]), (387207488, [0, 48, 214]), (352454675, [5, 0, 134]), (352454677, [10, 25, 0]), (352454679, [15, 29, 0]), (352454677, [48, 33, 0]), (352454677, [48, 35, 0]), (352454677, [48, 39, 0]), (352454675, [5, 22, 0]), (352454692, [0, 49, 202]), (352454692, [0, 49, 200]), (352454677, [0, 49, 194]), (352454677, [0, 49, 192]), (352454692, [0, 53, 200]), (1291978792, [0, 10, 61]), (352454677, [0, 53, 192]), (1291978794, [39, 0, 63]), (352454698, [39, 0, 15]), (387207500, [0, 15, 21]), (1276399936, [0, 48, 232]), (1276399936, [0, 48, 226]), (1276399936, [0, 48, 224]), (1276399948, [0, 15, 37]), (387207488, [0, 48, 216]), (387207488, [0, 48, 210]), (387207488, [0, 48, 208]), (352454688, [0, 48, 200]), (352454688, [0, 48, 206]), (1291978792, [0, 6, 57]), (1291978796, [0, 15, 61]), (1291978773, [0, 57, 182]), (352454677, [24, 15, 0]), (352454688, [24, 0, 202]), (1291978784, [24, 0, 250]), (352454688, [0, 20, 200]), (1291978784, [0, 20, 248]), (1291978792, [0, 34, 185]), (352454677, [0, 29, 68]), (352454696, [0, 34, 139]), (1291978773, [0, 29, 52]), (352454675, [39, 20, 0]), (1291978784, [0, 54, 248]), (1291978792, [0, 54, 185]), (352454677, [24, 9, 0]), (1291978781, [0, 11, 183]), (352454677, [24, 11, 0]), (352454688, [24, 0, 72]), (352454688, [24, 0, 200]), (352454677, [0, 25, 70]), (352454677, [0, 25, 68]), (1291978773, [0, 25, 116]), (1291978773, [0, 25, 52]), (352454677, [0, 25, 198]), (1291978773, [24, 25, 112]), (352454677, [24, 25, 194]), (352454677, [0, 25, 6]), (1276399940, [0, 25, 108]), (1276399936, [24, 0, 104]), (1276399940, [0, 25, 100]), (1276399936, [24, 0, 96]), (387207492, [0, 25, 92]), (387207488, [24, 0, 88]), (387207492, [0, 25, 84]), (387207488, [24, 0, 80]), (352454692, [0, 25, 76]), (352454675, [29, 0, 130]), (352454692, [0, 25, 78]), (1291978792, [34, 0, 57]), (352454675, [29, 0, 194]), (1276399936, [24, 0, 232]), (1276399936, [24, 0, 224]), (387207488, [24, 0, 216]), (387207488, [24, 0, 208]), (352454675, [39, 0, 6]), (352454692, [0, 29, 76]), (352454683, [39, 0, 7]), (352454696, [0, 6, 13]), (1276399936, [0, 24, 238]), (387207496, [0, 6, 21]), (1276399936, [0, 24, 230]), (387207496, [0, 6, 29]), (387207488, [0, 24, 222]), (1276399944, [0, 6, 37]), (387207488, [0, 24, 214]), (1276399944, [0, 6, 45]), (352454688, [0, 24, 206]), (1291978773, [0, 33, 178]), (1291978773, [0, 39, 176]), (352454688, [0, 24, 78]), (352454685, [0, 39, 129]), (352454688, [0, 24, 76]), (1291978784, [0, 24, 124]), (1291978784, [24, 0, 120]), (1291978796, [0, 39, 185]), (352454700, [0, 39, 137]), (352454675, [29, 6, 0]), (1291978773, [0, 33, 176]), (352454677, [34, 33, 0]), (1291978773, [0, 35, 176]), (1291978796, [0, 35, 187]), (1291978781, [0, 35, 177]), (352454688, [0, 28, 76]), (1291978796, [0, 35, 185]), (1291978773, [0, 49, 176]), (1291978773, [0, 49, 178]), (352454677, [34, 49, 0]), (1291978773, [0, 53, 176]), (352454679, [39, 53, 0]), (352454675, [5, 6, 0]), (352454675, [5, 20, 0]), (352454688, [58, 0, 72]), (352454677, [0, 9, 6]), (352454675, [5, 0, 130]), (352454675, [5, 0, 6]), (1291978794, [7, 0, 63]), (352454675, [7, 0, 130]), (1291978773, [0, 9, 54]), (352454677, [56, 15, 0]), (352454675, [7, 20, 0]), (352454688, [56, 0, 72]), (352454677, [56, 39, 0]), (1291978792, [50, 0, 63]), (352454675, [13, 0, 130]), (352454688, [50, 0, 78]), (1291978773, [0, 15, 52]), (352454688, [50, 0, 76]), (352454688, [50, 0, 72]), (352454679, [13, 15, 0]), (352454675, [13, 20, 0]), (352454690, [13, 24, 202]), (352454675, [13, 6, 0]), (1291978792, [0, 22, 249]), (352454675, [21, 6, 0]), (352454690, [21, 0, 202]), (352454700, [0, 43, 143]), (352454675, [21, 0, 198]), (352454675, [21, 0, 194]), (352454675, [21, 20, 192]), (1276399936, [0, 20, 108]), (1276399936, [0, 20, 104]), (1276399936, [0, 20, 100]), (1276399936, [0, 20, 96]), (387207488, [0, 20, 92]), (387207488, [0, 20, 88]), (387207488, [0, 20, 84]), (387207488, [0, 20, 80]), (352454677, [0, 43, 134]), (352454675, [21, 0, 130]), (352454690, [21, 0, 78]), (352454696, [0, 10, 15]), (1276399936, [0, 20, 232]), (1276399936, [0, 20, 224]), (387207488, [0, 20, 216]), (387207488, [0, 20, 208]), (352454688, [0, 20, 76]), (352454675, [21, 0, 70]), (352454675, [21, 20, 68]), (352454675, [21, 0, 6]), (352454690, [29, 0, 202]), (1291978792, [34, 0, 63]), (352454679, [29, 15, 0]), (352454677, [34, 53, 0]), (352454675, [37, 6, 0]), (352454688, [26, 0, 202]), (1291978792, [26, 0, 57]), (352454675, [37, 20, 0]), (352454688, [26, 0, 72]), (1291978792, [0, 22, 125]), (352454677, [10, 29, 0]), (1291978773, [0, 43, 182]), (352454690, [53, 0, 78]), (1291978792, [10, 0, 187]), (1291978781, [0, 35, 183]), (352454679, [53, 39, 0])]
def case_K2B_1_3_spec : CaseSpec :=
  { extra := [1, 3], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := true,
     blks := [sbU_42_blks, sbU_43_blks, sbU_44_blks], wits := case_K2B_1_3_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_1_3_ok : checkCase case_K2B_1_3_spec = true := by decide +kernel
def case_K2B_1_5_wits : List (Nat × List Nat) := [(352454677, [0, 9, 6]), (1276399940, [0, 31, 228]), (1276399940, [0, 31, 108]), (387207492, [0, 31, 212]), (387207492, [0, 31, 92]), (352454677, [0, 11, 6]), (352454677, [0, 25, 6])]
def case_K2B_1_5_spec : CaseSpec :=
  { extra := [1, 5], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_5_blks, sbU_6_blks, sbU_45_blks], wits := case_K2B_1_5_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_1_5_ok : checkCase case_K2B_1_5_spec = true := by decide +kernel
def case_K2B_1_30_wits : List (Nat × List Nat) := [(1082263573, [0, 9, 6]), (373164051, [31, 20, 192]), (373164051, [31, 20, 80]), (1082263584, [0, 20, 72]), (1082263573, [0, 25, 6])]
def case_K2B_1_30_spec : CaseSpec :=
  { extra := [1, 30], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_5_blks, sbU_6_blks, sbU_46_blks], wits := case_K2B_1_30_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_1_30_ok : checkCase case_K2B_1_30_spec = true := by decide +kernel
def case_K2B_1_31_wits : List (Nat × List Nat) := [(1082263573, [0, 9, 6]), (1082263571, [31, 20, 192]), (1082263571, [31, 20, 96]), (1082263584, [0, 20, 72]), (1082263573, [0, 25, 6])]
def case_K2B_1_31_spec : CaseSpec :=
  { extra := [1, 31], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_5_blks, sbU_6_blks, sbU_47_blks], wits := case_K2B_1_31_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_1_31_ok : checkCase case_K2B_1_31_spec = true := by decide +kernel
def case_K2B_2_3_wits : List (Nat × List Nat) := [(1291978792, [0, 6, 249]), (352454677, [0, 15, 196]), (1291978792, [0, 6, 185]), (352454677, [0, 15, 68]), (1291978773, [0, 15, 116]), (352454677, [0, 57, 134]), (1291978773, [0, 15, 52]), (1291978792, [0, 6, 57]), (352454696, [0, 6, 9]), (1291978773, [0, 15, 244]), (1291978796, [0, 15, 125]), (1291978796, [0, 15, 61]), (352454700, [0, 15, 13]), (352454677, [10, 9, 0]), (352454679, [15, 13, 0]), (1291978792, [10, 0, 249]), (352454675, [53, 0, 70]), (1291978792, [10, 0, 121]), (1291978792, [10, 0, 57]), (352454696, [0, 38, 205]), (1291978773, [0, 25, 54]), (352454698, [15, 0, 139]), (1291978794, [15, 0, 187]), (1291978773, [0, 25, 52]), (1291978794, [15, 0, 59]), (352454675, [15, 0, 130]), (352454675, [15, 0, 194]), (352454677, [10, 25, 0]), (1291978796, [0, 27, 63]), (352454677, [0, 39, 192]), (1291978773, [0, 39, 244]), (352454696, [0, 6, 13]), (1291978773, [0, 39, 240]), (352454696, [0, 6, 73]), (352454696, [0, 6, 77]), (1291978773, [0, 39, 176]), (352454700, [0, 39, 137]), (1291978773, [48, 39, 112]), (352454700, [0, 39, 201]), (352454698, [15, 0, 203]), (352454700, [0, 39, 205]), (352454675, [5, 6, 0]), (1291978792, [0, 18, 63]), (352454696, [0, 18, 9]), (352454696, [0, 18, 11]), (352454696, [0, 18, 13]), (352454696, [0, 18, 15]), (1291978773, [0, 51, 182]), (1291978773, [0, 51, 178]), (1291978773, [0, 51, 176]), (352454700, [0, 51, 137]), (352454700, [0, 51, 143]), (352454677, [48, 51, 0]), (352454677, [0, 33, 192]), (352454677, [0, 37, 192]), (352454696, [0, 22, 9]), (352454696, [0, 22, 13]), (352454675, [53, 22, 0]), (352454677, [48, 49, 0]), (1291978792, [0, 18, 187]), (1291978792, [0, 18, 57]), (352454677, [0, 45, 196]), (1291978796, [0, 27, 61]), (352454677, [0, 27, 6]), (1291978773, [0, 27, 52]), (352454677, [0, 27, 134]), (1291978773, [0, 27, 182]), (352454677, [24, 27, 0]), (352454677, [0, 9, 6]), (352454677, [0, 9, 196]), (1291978773, [0, 9, 54]), (352454677, [0, 9, 70]), (352454677, [0, 9, 68]), (1291978773, [0, 9, 116]), (352454677, [0, 9, 134]), (1291978773, [0, 9, 52]), (352454677, [0, 9, 198]), (1291978794, [39, 0, 63]), (1291978773, [24, 9, 112]), (352454677, [24, 9, 194]), (1291978792, [34, 0, 125]), (352454698, [39, 0, 15]), (352454677, [0, 13, 196]), (1291978792, [0, 50, 185]), (352454696, [0, 50, 143]), (352454677, [0, 13, 68]), (1291978773, [0, 13, 52]), (1291978792, [34, 0, 57]), (352454675, [29, 0, 194]), (352454698, [39, 0, 79]), (1291978792, [34, 0, 121]), (352454675, [39, 0, 6]), (352454675, [39, 0, 70]), (352454677, [24, 25, 0]), (352454700, [0, 51, 139]), (1291978771, [39, 0, 54]), (1291978771, [39, 12, 52]), (1291978771, [39, 0, 50]), (352454677, [34, 33, 0]), (352454679, [39, 37, 0]), (352454677, [0, 41, 196]), (352454675, [29, 22, 0]), (1291978773, [0, 49, 178]), (1291978794, [39, 0, 59]), (352454677, [34, 49, 0]), (352454675, [5, 0, 130]), (352454675, [5, 0, 6]), (352454679, [13, 15, 0]), (352454675, [13, 0, 130]), (352454679, [13, 13, 0]), (352454675, [13, 6, 0]), (352454675, [13, 12, 0]), (352454677, [50, 49, 0]), (352454675, [27, 0, 192]), (1291978773, [0, 13, 116]), (352454675, [27, 0, 194]), (352454677, [10, 13, 0]), (1291978792, [10, 0, 59]), (1291978792, [10, 0, 187]), (1291978792, [0, 6, 125]), (352454677, [36, 39, 0]), (352454677, [0, 51, 130]), (352454698, [27, 0, 201]), (352454698, [27, 0, 203]), (1291978773, [36, 51, 50]), (352454675, [17, 18, 0]), (352454677, [0, 33, 130]), (352454677, [36, 37, 0]), (352454677, [0, 49, 130]), (352454677, [12, 15, 0]), (1291978773, [12, 9, 50]), (1291978792, [34, 0, 63]), (352454677, [12, 13, 0]), (352454677, [0, 25, 6]), (1291978792, [0, 38, 185]), (352454675, [51, 0, 68]), (1291978792, [34, 0, 59]), (352454698, [51, 0, 79]), (352454675, [51, 0, 70]), (1291978773, [0, 37, 240]), (352454696, [0, 26, 143]), (352454677, [34, 37, 0]), (352454675, [17, 0, 192]), (352454675, [17, 0, 68]), (352454677, [42, 57, 0]), (352454677, [42, 45, 0]), (352454675, [21, 0, 198]), (352454675, [25, 0, 192]), (352454679, [25, 27, 0]), (352454679, [25, 25, 0]), (352454675, [25, 24, 0]), (352454675, [25, 18, 0]), (352454677, [38, 37, 0]), (352454679, [27, 25, 0]), (352454675, [37, 6, 0]), (352454675, [37, 36, 0]), (352454675, [37, 0, 6]), (352454677, [26, 25, 0]), (352454679, [37, 37, 0]), (352454679, [37, 39, 0]), (352454675, [49, 48, 0]), (352454675, [49, 18, 0]), (352454677, [14, 13, 0]), (352454675, [49, 0, 68]), (352454679, [49, 49, 0]), (352454679, [49, 51, 0]), (1291978794, [51, 0, 125]), (352454679, [51, 49, 0])]
def case_K2B_2_3_spec : CaseSpec :=
  { extra := [2, 3], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := true,
     blks := [sbU_48_blks, sbU_49_blks, sbU_50_blks], wits := case_K2B_2_3_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_2_3_ok : checkCase case_K2B_2_3_spec = true := by decide +kernel
def case_K2B_2_5_wits : List (Nat × List Nat) := [(352454677, [0, 9, 6]), (352454677, [0, 9, 68]), (352454675, [5, 0, 6]), (352454677, [0, 13, 68]), (352454675, [5, 6, 0]), (352454675, [17, 18, 0]), (352454677, [0, 25, 6]), (352454675, [17, 0, 68]), (352454679, [21, 31, 6]), (352454679, [21, 31, 68])]
def case_K2B_2_5_spec : CaseSpec :=
  { extra := [2, 5], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_8_blks, sbU_9_blks, sbU_51_blks], wits := case_K2B_2_5_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_2_5_ok : checkCase case_K2B_2_5_spec = true := by decide +kernel
def case_K2B_2_30_wits : List (Nat × List Nat) := [(1082263573, [0, 9, 6]), (1082263573, [0, 9, 68]), (373164055, [31, 13, 192]), (373164055, [31, 13, 80]), (1082263573, [0, 13, 68]), (1082263573, [0, 25, 6]), (373164055, [31, 25, 18]), (373164055, [31, 25, 130])]
def case_K2B_2_30_spec : CaseSpec :=
  { extra := [2, 30], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_8_blks, sbU_9_blks, sbU_52_blks], wits := case_K2B_2_30_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_2_30_ok : checkCase case_K2B_2_30_spec = true := by decide +kernel
def case_K2B_2_31_wits : List (Nat × List Nat) := [(1082263573, [0, 9, 6]), (1082263573, [0, 9, 68]), (1082263575, [31, 13, 192]), (1082263575, [31, 13, 96]), (1082263573, [0, 13, 68]), (1082263573, [0, 25, 6]), (1082263575, [31, 25, 34]), (1082263575, [31, 25, 130])]
def case_K2B_2_31_spec : CaseSpec :=
  { extra := [2, 31], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_8_blks, sbU_9_blks, sbU_53_blks], wits := case_K2B_2_31_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_2_31_ok : checkCase case_K2B_2_31_spec = true := by decide +kernel
def case_K2B_3_5_wits : List (Nat × List Nat) := [(352454677, [0, 9, 6]), (352454675, [5, 0, 66]), (352454675, [5, 0, 6]), (352454675, [13, 0, 66]), (352454677, [18, 17, 0]), (352454679, [31, 25, 6]), (352454677, [10, 9, 0]), (352454675, [21, 0, 6]), (352454677, [0, 17, 66]), (352454679, [31, 25, 66])]
def case_K2B_3_5_spec : CaseSpec :=
  { extra := [3, 5], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_11_blks, sbU_12_blks, sbU_54_blks], wits := case_K2B_3_5_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_3_5_ok : checkCase case_K2B_3_5_spec = true := by decide +kernel
def case_K2B_3_30_wits : List (Nat × List Nat) := [(1082263573, [0, 9, 6]), (373164053, [0, 9, 20]), (373164053, [0, 9, 132]), (373164053, [0, 17, 192]), (373164053, [0, 17, 80]), (1082263573, [0, 17, 66]), (1082263575, [31, 25, 6]), (1082263575, [31, 25, 66])]
def case_K2B_3_30_spec : CaseSpec :=
  { extra := [3, 30], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_11_blks, sbU_12_blks, sbU_55_blks], wits := case_K2B_3_30_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_3_30_ok : checkCase case_K2B_3_30_spec = true := by decide +kernel
def case_K2B_3_31_wits : List (Nat × List Nat) := [(1082263573, [0, 9, 6]), (1082263573, [0, 9, 36]), (1082263573, [0, 9, 132]), (1082263573, [0, 17, 192]), (1082263573, [0, 17, 96]), (1082263573, [0, 17, 66]), (1082263575, [31, 25, 6]), (1082263575, [31, 25, 66])]
def case_K2B_3_31_spec : CaseSpec :=
  { extra := [3, 31], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_11_blks, sbU_12_blks, sbU_56_blks], wits := case_K2B_3_31_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_3_31_ok : checkCase case_K2B_3_31_spec = true := by decide +kernel
def case_K2B_5_30_wits : List (Nat × List Nat) := [(1082263573, [0, 9, 6])]
def case_K2B_5_30_spec : CaseSpec :=
  { extra := [5, 30], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_0_blks, sbU_1_blks, sbU_57_blks], wits := case_K2B_5_30_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_5_30_ok : checkCase case_K2B_5_30_spec = true := by decide +kernel
def case_K2B_5_31_wits : List (Nat × List Nat) := [(1082263573, [0, 9, 6])]
def case_K2B_5_31_spec : CaseSpec :=
  { extra := [5, 31], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_0_blks, sbU_1_blks, sbU_58_blks], wits := case_K2B_5_31_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_5_31_ok : checkCase case_K2B_5_31_spec = true := by decide +kernel
def case_K2B_30_31_wits : List (Nat × List Nat) := [(1082263573, [0, 9, 6])]
def case_K2B_30_31_spec : CaseSpec :=
  { extra := [30, 31], vars := [1, 2, 3], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_0_blks, sbU_1_blks, sbU_59_blks], wits := case_K2B_30_31_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_K2B_30_31_ok : checkCase case_K2B_30_31_spec = true := by decide +kernel
def case_FamB_4_5_wits : List (Nat × List Nat) := [(352454671, [15, 15, 15, 60]), (352454607, [15, 15, 15, 56]), (352454671, [15, 15, 15, 52]), (1291978792, [0, 6, 121, 0]), (1291978767, [15, 15, 57, 60]), (1291978703, [15, 15, 57, 56]), (1291978767, [15, 15, 57, 52]), (352454677, [0, 9, 70, 15]), (352454661, [0, 9, 70, 30]), (1291978783, [15, 15, 57, 37]), (1291978719, [15, 15, 57, 41]), (1291978783, [15, 15, 57, 45]), (352454677, [10, 9, 0, 63]), (1291978792, [10, 0, 121, 0]), (352454675, [5, 0, 70, 15]), (352454659, [5, 0, 70, 30]), (1291978763, [15, 0, 59, 60]), (352454677, [0, 15, 68, 7]), (352454613, [0, 15, 68, 11]), (352454677, [0, 15, 68, 15]), (352454661, [0, 15, 68, 30]), (352454597, [0, 15, 68, 26]), (352454661, [0, 15, 68, 22]), (1291978779, [15, 0, 59, 45]), (1291978765, [0, 15, 61, 60]), (352454675, [15, 0, 66, 7]), (352454611, [15, 0, 66, 11]), (352454675, [15, 0, 66, 15]), (352454659, [15, 0, 66, 30]), (352454595, [15, 0, 66, 26]), (352454659, [15, 0, 66, 22]), (1291978781, [0, 15, 61, 45]), (352454659, [5, 0, 14, 60]), (1291978783, [15, 15, 113, 7]), (1291978719, [15, 15, 113, 11]), (1291978783, [15, 15, 113, 15]), (1291978767, [15, 15, 113, 30]), (1291978703, [15, 15, 113, 26]), (1291978767, [15, 15, 113, 22]), (352454675, [5, 0, 14, 45]), (352454661, [0, 15, 12, 60]), (352454597, [0, 15, 12, 56]), (352454661, [0, 15, 12, 52]), (1291978779, [15, 0, 115, 15]), (1291978763, [15, 0, 115, 30]), (352454677, [0, 15, 12, 37]), (352454613, [0, 15, 12, 41]), (352454677, [0, 15, 12, 45]), (352454659, [15, 0, 10, 60]), (352454595, [15, 0, 10, 56]), (352454659, [15, 0, 10, 52]), (1291978781, [0, 15, 117, 15]), (1291978765, [0, 15, 117, 30]), (352454675, [15, 0, 10, 37]), (352454611, [15, 0, 10, 41]), (352454675, [15, 0, 10, 45]), (352454661, [0, 9, 14, 60]), (352454677, [0, 9, 14, 45])]
def case_FamB_4_5_spec : CaseSpec :=
  { extra := [4, 5], vars := [1, 2, 3, 4], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_0_blks, sbU_1_blks, sbU_14_blks, sbU_60_blks], wits := case_FamB_4_5_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_FamB_4_5_ok : checkCase case_FamB_4_5_spec = true := by decide +kernel
def case_FamB_5_6_wits : List (Nat × List Nat) := [(1291978792, [0, 6, 121, 0]), (352454613, [0, 9, 70, 15]), (1291978719, [15, 15, 57, 29]), (352454613, [0, 9, 70, 43]), (1291978719, [15, 15, 57, 57]), (352454677, [10, 9, 0, 63]), (1291978792, [10, 0, 121, 0]), (352454611, [5, 0, 70, 15]), (352454611, [5, 0, 70, 43]), (352454613, [0, 15, 68, 15]), (1291978715, [15, 0, 59, 29]), (352454613, [0, 15, 68, 43]), (1291978715, [15, 0, 59, 57]), (352454611, [15, 0, 66, 15]), (1291978717, [0, 15, 61, 29]), (352454611, [15, 0, 66, 43]), (1291978717, [0, 15, 61, 57]), (1291978719, [15, 15, 113, 15]), (352454611, [5, 0, 14, 29]), (1291978719, [15, 15, 113, 43]), (352454611, [5, 0, 14, 57]), (1291978715, [15, 0, 115, 15]), (352454613, [0, 15, 12, 29]), (1291978715, [15, 0, 115, 43]), (352454613, [0, 15, 12, 57]), (1291978717, [0, 15, 117, 15]), (352454611, [15, 0, 10, 29]), (1291978717, [0, 15, 117, 43]), (352454611, [15, 0, 10, 57]), (352454613, [0, 9, 14, 29]), (352454613, [0, 9, 14, 57])]
def case_FamB_5_6_spec : CaseSpec :=
  { extra := [5, 6], vars := [1, 2, 3, 4], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_0_blks, sbU_1_blks, sbU_14_blks, sbU_61_blks], wits := case_FamB_5_6_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_FamB_5_6_ok : checkCase case_FamB_5_6_spec = true := by decide +kernel
def case_FamB_5_8_wits : List (Nat × List Nat) := [(1291978792, [0, 6, 121, 0]), (352454677, [0, 9, 70, 15]), (1291978783, [15, 15, 57, 29]), (352454677, [0, 9, 70, 39]), (1291978783, [15, 15, 57, 53]), (352454677, [10, 9, 0, 63]), (1291978792, [10, 0, 121, 0]), (352454675, [5, 0, 70, 15]), (352454675, [5, 0, 70, 39]), (352454677, [0, 15, 68, 15]), (1291978779, [15, 0, 59, 29]), (352454677, [0, 15, 68, 39]), (1291978779, [15, 0, 59, 53]), (352454675, [15, 0, 66, 15]), (1291978781, [0, 15, 61, 29]), (352454675, [15, 0, 66, 39]), (1291978781, [0, 15, 61, 53]), (1291978783, [15, 15, 113, 15]), (352454675, [5, 0, 14, 29]), (1291978783, [15, 15, 113, 39]), (352454675, [5, 0, 14, 53]), (1291978779, [15, 0, 115, 15]), (352454677, [0, 15, 12, 29]), (1291978779, [15, 0, 115, 39]), (352454677, [0, 15, 12, 53]), (1291978781, [0, 15, 117, 15]), (352454675, [15, 0, 10, 29]), (1291978781, [0, 15, 117, 39]), (352454675, [15, 0, 10, 53]), (352454677, [0, 9, 14, 29]), (352454677, [0, 9, 14, 53])]
def case_FamB_5_8_spec : CaseSpec :=
  { extra := [5, 8], vars := [1, 2, 3, 4], bound := 7, allowDOnly := none, forbidIso := false,
     blks := [sbU_0_blks, sbU_1_blks, sbU_14_blks, sbU_62_blks], wits := case_FamB_5_8_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_FamB_5_8_ok : checkCase case_FamB_5_8_spec = true := by decide +kernel
def case_FamC7_10_11_wits : List (Nat × List Nat) := [(352453424, [10, 60]), (352454080, [5, 7]), (352449984, [5, 11]), (352454080, [5, 15]), (352453424, [10, 30]), (352454080, [5, 37]), (352449984, [5, 41]), (352454080, [5, 45]), (352453056, [9, 60]), (352448960, [9, 56]), (352453056, [9, 52]), (352454448, [6, 15]), (352453056, [9, 30]), (352448960, [9, 26]), (352453056, [9, 22]), (352454448, [6, 45])]
def case_FamC7_10_11_spec : CaseSpec :=
  { extra := [10, 11], vars := [7, 10], bound := 3, allowDOnly := none, forbidIso := false,
     blks := [sbU_63_blks, sbU_64_blks], wits := case_FamC7_10_11_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_FamC7_10_11_ok : checkCase case_FamC7_10_11_spec = true := by decide +kernel
def case_FamC7_10_12_wits : List (Nat × List Nat) := [(352449328, [10, 58]), (352449984, [5, 15]), (352449328, [10, 30]), (352449984, [5, 43]), (352448960, [9, 58]), (352450352, [6, 15]), (352448960, [9, 30]), (352450352, [6, 43])]
def case_FamC7_10_12_spec : CaseSpec :=
  { extra := [10, 12], vars := [7, 10], bound := 3, allowDOnly := none, forbidIso := false,
     blks := [sbU_63_blks, sbU_65_blks], wits := case_FamC7_10_12_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_FamC7_10_12_ok : checkCase case_FamC7_10_12_spec = true := by decide +kernel
def case_FamC7_10_14_wits : List (Nat × List Nat) := [(352453424, [10, 54]), (352454080, [5, 15]), (352453424, [10, 30]), (352454080, [5, 39]), (352453056, [9, 54]), (352454448, [6, 15]), (352453056, [9, 30]), (352454448, [6, 39])]
def case_FamC7_10_14_spec : CaseSpec :=
  { extra := [10, 14], vars := [7, 10], bound := 3, allowDOnly := none, forbidIso := false,
     blks := [sbU_63_blks, sbU_66_blks], wits := case_FamC7_10_14_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_FamC7_10_14_ok : checkCase case_FamC7_10_14_spec = true := by decide +kernel
def case_FamC8_10_11_wits : List (Nat × List Nat) := [(352452928, [5, 60]), (352448832, [5, 56]), (352452928, [5, 52]), (352455216, [10, 15]), (352453168, [10, 30]), (352454976, [5, 37]), (352450880, [5, 41]), (352454976, [5, 45]), (352453168, [6, 60]), (352454976, [9, 7]), (352450880, [9, 11]), (352454976, [9, 15]), (352452928, [9, 30]), (352448832, [9, 26]), (352452928, [9, 22]), (352455216, [6, 45])]
def case_FamC8_10_11_spec : CaseSpec :=
  { extra := [10, 11], vars := [8, 11], bound := 3, allowDOnly := none, forbidIso := false,
     blks := [sbU_67_blks, sbU_68_blks], wits := case_FamC8_10_11_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_FamC8_10_11_ok : checkCase case_FamC8_10_11_spec = true := by decide +kernel
def case_FamC8_11_12_wits : List (Nat × List Nat) := [(352451120, [10, 15]), (352450880, [5, 29]), (352451120, [10, 43]), (352450880, [5, 57]), (352450880, [9, 15]), (352451120, [6, 29]), (352450880, [9, 43]), (352451120, [6, 57])]
def case_FamC8_11_12_spec : CaseSpec :=
  { extra := [11, 12], vars := [8, 11], bound := 3, allowDOnly := none, forbidIso := false,
     blks := [sbU_67_blks, sbU_69_blks], wits := case_FamC8_11_12_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_FamC8_11_12_ok : checkCase case_FamC8_11_12_spec = true := by decide +kernel
def case_FamC8_11_14_wits : List (Nat × List Nat) := [(352455216, [10, 15]), (352454976, [5, 29]), (352455216, [10, 39]), (352454976, [5, 53]), (352454976, [9, 15]), (352455216, [6, 29]), (352454976, [9, 39]), (352455216, [6, 53])]
def case_FamC8_11_14_spec : CaseSpec :=
  { extra := [11, 14], vars := [8, 11], bound := 3, allowDOnly := none, forbidIso := false,
     blks := [sbU_67_blks, sbU_70_blks], wits := case_FamC8_11_14_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_FamC8_11_14_ok : checkCase case_FamC8_11_14_spec = true := by decide +kernel
def case_FamD13_16_17_wits : List (Nat × List Nat) := [(352374080, [10, 60]), (352416064, [5, 7]), (373125440, [5, 11]), (352416064, [5, 15]), (352374080, [10, 30]), (352416064, [5, 37]), (373125440, [5, 41]), (352416064, [5, 45]), (352350528, [9, 60]), (373059904, [9, 56]), (352350528, [9, 52]), (352439616, [6, 15]), (352350528, [9, 30]), (373059904, [9, 26]), (352350528, [9, 22]), (352439616, [6, 45])]
def case_FamD13_16_17_spec : CaseSpec :=
  { extra := [16, 17], vars := [13, 16], bound := 3, allowDOnly := none, forbidIso := false,
     blks := [sbU_71_blks, sbU_72_blks], wits := case_FamD13_16_17_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_FamD13_16_17_ok : checkCase case_FamD13_16_17_spec = true := by decide +kernel
def case_FamD13_16_18_wits : List (Nat × List Nat) := [(373083456, [10, 58]), (373125440, [5, 15]), (373083456, [10, 30]), (373125440, [5, 43]), (373059904, [9, 58]), (373148992, [6, 15]), (373059904, [9, 30]), (373148992, [6, 43])]
def case_FamD13_16_18_spec : CaseSpec :=
  { extra := [16, 18], vars := [13, 16], bound := 3, allowDOnly := none, forbidIso := false,
     blks := [sbU_71_blks, sbU_73_blks], wits := case_FamD13_16_18_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_FamD13_16_18_ok : checkCase case_FamD13_16_18_spec = true := by decide +kernel
def case_FamD13_16_20_wits : List (Nat × List Nat) := [(352374080, [10, 54]), (352416064, [5, 15]), (352374080, [10, 30]), (352416064, [5, 39]), (352350528, [9, 54]), (352439616, [6, 15]), (352350528, [9, 30]), (352439616, [6, 39])]
def case_FamD13_16_20_spec : CaseSpec :=
  { extra := [16, 20], vars := [13, 16], bound := 3, allowDOnly := none, forbidIso := false,
     blks := [sbU_71_blks, sbU_74_blks], wits := case_FamD13_16_20_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_FamD13_16_20_ok : checkCase case_FamD13_16_20_spec = true := by decide +kernel
def case_FamD14_16_17_wits : List (Nat × List Nat) := [(352342336, [5, 60]), (373051712, [5, 56]), (352342336, [5, 52]), (352488768, [10, 15]), (352357696, [10, 30]), (352473408, [5, 37]), (373182784, [5, 41]), (352473408, [5, 45]), (352357696, [6, 60]), (352473408, [9, 7]), (373182784, [9, 11]), (352473408, [9, 15]), (352342336, [9, 30]), (373051712, [9, 26]), (352342336, [9, 22]), (352488768, [6, 45])]
def case_FamD14_16_17_spec : CaseSpec :=
  { extra := [16, 17], vars := [14, 17], bound := 3, allowDOnly := none, forbidIso := false,
     blks := [sbU_75_blks, sbU_76_blks], wits := case_FamD14_16_17_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_FamD14_16_17_ok : checkCase case_FamD14_16_17_spec = true := by decide +kernel
def case_FamD14_17_18_wits : List (Nat × List Nat) := [(373198144, [10, 15]), (373182784, [5, 29]), (373198144, [10, 43]), (373182784, [5, 57]), (373182784, [9, 15]), (373198144, [6, 29]), (373182784, [9, 43]), (373198144, [6, 57])]
def case_FamD14_17_18_spec : CaseSpec :=
  { extra := [17, 18], vars := [14, 17], bound := 3, allowDOnly := none, forbidIso := false,
     blks := [sbU_75_blks, sbU_77_blks], wits := case_FamD14_17_18_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_FamD14_17_18_ok : checkCase case_FamD14_17_18_spec = true := by decide +kernel
def case_FamD14_17_20_wits : List (Nat × List Nat) := [(352488768, [10, 15]), (352473408, [5, 29]), (352488768, [10, 39]), (352473408, [5, 53]), (352473408, [9, 15]), (352488768, [6, 29]), (352473408, [9, 39]), (352488768, [6, 53])]
def case_FamD14_17_20_spec : CaseSpec :=
  { extra := [17, 20], vars := [14, 17], bound := 3, allowDOnly := none, forbidIso := false,
     blks := [sbU_75_blks, sbU_78_blks], wits := case_FamD14_17_20_wits }
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_FamD14_17_20_ok : checkCase case_FamD14_17_20_spec = true := by decide +kernel

theorem bool_eq_true_of_ne_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

theorem list_map_eq_id {α : Type} {f : α → α} : ∀ (xs : List α), (∀ x ∈ xs, f x = x) → xs.map f = xs := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    simp only [List.map_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem perm_sum_eq {xs ys : List Nat} (hp : xs.Perm ys) : xs.sum = ys.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem list_contains_iff_mem {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {x : α} :
    xs.contains x = true ↔ x ∈ xs := by
  rw [List.contains_iff_exists_mem_beq]
  constructor
  · rintro ⟨y, hy, hxy⟩; rw [beq_iff_eq.mp hxy]; exact hy
  · intro hx; exact ⟨x, hx, beq_self_eq_true x⟩

theorem add_eq_or_of_and_eq_zero : ∀ (a b : Nat), (a &&& b) = 0 → a + b = a ||| b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hand
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hdiv_lt : a / 2 < a := by omega
      have hdiv_and : ((a / 2) &&& (b / 2)) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two, Nat.zero_testBit]
        have := congrArg (fun x => x.testBit (i + 1)) hand
        simpa [Nat.testBit_and] using this
      have hrec := ih (a / 2) hdiv_lt (b / 2) hdiv_and
      have hbit0 : a % 2 = 0 ∨ b % 2 = 0 := by
        have h0 := congrArg (fun x => x.testBit 0) hand
        rw [Nat.testBit_and, Nat.zero_testBit] at h0
        simp only [Nat.testBit_zero] at h0
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        · exact Or.inl ha
        · exact Or.inl ha
        · exact Or.inr hb
        · simp [ha, hb] at h0
      have hor_div : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or, Nat.testBit_div_two, Nat.testBit_div_two]
      have hor_mod : (a ||| b) % 2 = a % 2 + b % 2 := by
        have h0 : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
        simp only [Nat.testBit_zero] at h0
        rcases Nat.mod_two_eq_zero_or_one (a ||| b) with hab | hab <;>
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        simp [hab, ha, hb] at h0 ⊢
        rcases hbit0 with h | h <;> omega
      have h1 := Nat.div_add_mod (a ||| b) 2
      have h2 := Nat.div_add_mod a 2
      have h3 := Nat.div_add_mod b 2
      omega

theorem testBit_two_pow_sub_one_lt : ∀ {k b : Nat}, b < k → (2 ^ k - 1).testBit b = true := by
  intro k
  induction k with
  | zero => intro b hb; omega
  | succ k ih =>
    intro b hb
    have hpow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have hpos := Nat.two_pow_pos k; rw [Nat.pow_succ]; omega
    rw [hpow]
    cases b with
    | zero => simp [Nat.testBit_zero]
    | succ b' =>
      rw [Nat.testBit_succ]
      have hdiv : (2 * (2 ^ k - 1) + 1) / 2 = 2 ^ k - 1 := by omega
      rw [hdiv]
      exact ih (by omega)

theorem nodup_of_inj_getD {α : Type} (d : α) :
    ∀ (xs : List α), (∀ i < xs.length, ∀ j < xs.length, xs.getD i d = xs.getD j d → i = j) → xs.Nodup := by
  intro xs
  induction xs with
  | nil => intro _; exact List.nodup_nil
  | cons x xs ih =>
    intro hinj
    rw [List.nodup_cons]
    refine ⟨?_, ih (fun i hi j hj heq => ?_)⟩
    · intro hmem
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      have h0 : (x :: xs).getD 0 d = (x :: xs).getD (i + 1) d := by
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hget]
      have := hinj 0 (by simp) (i + 1) (by simp; omega) h0
      omega
    · have h1 := hinj (i + 1) (by simp; omega) (j + 1) (by simp; omega) (by simpa [List.getD_cons_succ] using heq)
      omega

theorem nodup_getD_inj {α : Type} (d : α) :
    ∀ (xs : List α), xs.Nodup → ∀ i < xs.length, ∀ j < xs.length, xs.getD i d = xs.getD j d → i = j := by
  intro xs
  induction xs with
  | nil => intro _ i hi; simp at hi
  | cons x xs ih =>
    intro hnd i hi j hj heq
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
        have hj' : j' < xs.length := by simp at hj; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at heq
        rw [heq] at hnot; exact hnot (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero =>
        exfalso
        simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
        have hi' : i' < xs.length := by simp at hi; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at heq
        rw [← heq] at hnot; exact hnot (List.getElem_mem hi')
      | succ j' =>
        have hi' : i' < xs.length := by simp at hi; omega
        have hj' : j' < xs.length := by simp at hj; omega
        simp only [List.getD_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd' i' hi' j' hj' heq)

theorem nodup_map_of_inj_on {α β : Type} (f : α → β) :
    ∀ (xs : List α), xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup := by
  intro xs
  induction xs with
  | nil => intro _ _; exact List.nodup_nil
  | cons x xs ih =>
    intro hnd hinj
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd' (fun a ha b hb heq => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) heq)⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have hxy := hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hfy
    subst hxy; exact hnot hy

theorem surj_le : ∀ (b a : Nat) (g : Nat → Nat),
    (∀ d < b, ∃ c < a, g c = d) → b ≤ a := by
  intro b
  induction b with
  | zero => intro a g _; exact Nat.zero_le a
  | succ b ih =>
    intro a g hg
    obtain ⟨c0, hc0, hgc0⟩ := hg b (by omega)
    cases a with
    | zero => omega
    | succ a' =>
      let g' : Nat → Nat := fun c => if c = c0 then g a' else g c
      have hg' : ∀ d < b, ∃ c < a', g' c = d := by
        intro d hd
        obtain ⟨c, hc, hgc⟩ := hg d (by omega)
        have hne : c ≠ c0 := by intro h; subst h; omega
        by_cases hca : c = a'
        · subst hca; exact ⟨c0, by omega, by simp [g', hgc]⟩
        · exact ⟨c, by omega, by simp [g', hne, hgc]⟩
      have hle := ih a' g' hg'
      omega

theorem bool_xor_assoc (a b c : Bool) : ((a != b) != c) = (a != (b != c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mod2_xor (x y : Nat) :
    ((x % 2 == 1) != (y % 2 == 1)) = ((x % 2 + y % 2) % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
  simp [hx, hy]

theorem img_div2 (f : Nat → Nat) (l : Nat) :
    (2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2) / 2 = f (l / 2) / 2 := by
  omega

theorem nae2_sat : ∀ (a0 a1 a2 b0 b1 b2 : Bool),
    ∃ x0 x1 x2 : Bool,
      clauseSat3 (x0 != a0) (x1 != a1) (x2 != a2) = true ∧
      clauseSat3 (x0 != b0) (x1 != b1) (x2 != b2) = true := by
  decide

theorem clauseSatFn_spec (evalAt : Nat → Bool) (len : Nat)
    (h : clauseSatFn evalAt len = true) :
    ∃ p < len, ∃ q < len, evalAt p ≠ evalAt q := by
  unfold clauseSatFn at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hp, hq⟩ := h
  rw [List.mem_range] at hp
  rw [List.any_eq_true] at hq
  obtain ⟨q, hq_mem, hne⟩ := hq
  rw [List.mem_range] at hq_mem
  exact ⟨p, hp, q, hq_mem, bne_iff_ne.mp hne⟩

theorem clauseSat3_to_fn (evalAt : Nat → Bool)
    (h : clauseSat3 (evalAt 0) (evalAt 1) (evalAt 2) = true) :
    clauseSatFn evalAt 3 = true := by
  unfold clauseSat3 at h
  simp only [Bool.or_eq_true, bne_iff_ne] at h
  unfold clauseSatFn
  rcases h with (h01 | h02) | h12
  · rw [List.any_eq_true]; refine ⟨0, by simp, ?_⟩
    rw [List.any_eq_true]; exact ⟨1, by simp, bne_iff_ne.mpr h01⟩
  · rw [List.any_eq_true]; refine ⟨0, by simp, ?_⟩
    rw [List.any_eq_true]; exact ⟨2, by simp, bne_iff_ne.mpr h02⟩
  · rw [List.any_eq_true]; refine ⟨1, by simp, ?_⟩
    rw [List.any_eq_true]; exact ⟨2, by simp, bne_iff_ne.mpr h12⟩

theorem list_map_getD_eq (g : Nat → Nat) (xs ys : List Nat)
    (heq : xs.map g = ys) (p : Nat) (hp : p < ys.length) :
    g (xs.getD p 0) = ys.getD p 0 := by
  have hlen : xs.length = ys.length := by rw [← heq, List.length_map]
  have hpx : p < xs.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpx, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  have h1 := congrArg (fun l => l[p]?) heq
  rw [List.getElem?_map, List.getElem?_eq_getElem hpx, List.getElem?_eq_getElem hp] at h1
  simpa using h1

theorem filter_len_add_not {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter_cons, h] <;> omega

theorem filter_mono_len {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ (xs : List α), (xs.filter p).length ≤ (xs.filter q).length := by
  intro xs
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    cases hp : p x
    · cases hq : q x <;> simp [List.filter_cons, hp, hq] <;> omega
    · have hq := h x hp
      simp [List.filter_cons, hp, hq]; omega

theorem sum_fibers (m L : Nat) (φ : Nat → Nat) :
    ∀ (ds : List Nat), ds.Nodup →
      ((List.range L).filter (fun c => ds.contains (φ c))).length =
        (ds.map (fun d => ((List.range L).filter (fun c => φ c == d)).length)).sum := by
  intro ds
  induction ds with
  | nil => intro _; simp
  | cons d ds ih =>
    intro hnd
    have hnot : d ∉ ds := (List.nodup_cons.mp hnd).1
    have hnd' : ds.Nodup := (List.nodup_cons.mp hnd).2
    rw [List.map_cons, List.sum_cons, ← ih hnd']
    have hsplit : ∀ (cs : List Nat),
        (cs.filter (fun c => (d :: ds).contains (φ c))).length =
        (cs.filter (fun c => φ c == d)).length + (cs.filter (fun c => ds.contains (φ c))).length := by
      intro cs
      induction cs with
      | nil => rfl
      | cons c cs ihc =>
        rw [List.filter_cons, List.filter_cons, List.filter_cons]
        by_cases hcd : φ c = d
        · have hb1 : (φ c == d) = true := beq_iff_eq.mpr hcd
          have hb3 : ds.contains (φ c) = false := by
            cases hc : ds.contains (φ c)
            · rfl
            · exfalso
              rw [List.contains_iff_exists_mem_beq] at hc
              obtain ⟨x, hx, hxe⟩ := hc
              have hxeq := beq_iff_eq.mp hxe
              rw [← hxeq, hcd] at hx; exact hnot hx
          have hb0 : (d :: ds).contains (φ c) = true := by
            rw [List.contains_iff_exists_mem_beq]
            exact ⟨d, List.mem_cons_self, beq_iff_eq.mpr hcd⟩
          simp only [hb0, hb1, hb3, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
        · have hb1 : (φ c == d) = false := beq_false_of_ne hcd
          have hb0 : (d :: ds).contains (φ c) = ds.contains (φ c) := by
            cases hc : ds.contains (φ c)
            · cases hc2 : (d :: ds).contains (φ c)
              · rfl
              · exfalso
                rw [List.contains_iff_exists_mem_beq] at hc2
                obtain ⟨x, hx, hxe⟩ := hc2
                have hxeq := beq_iff_eq.mp hxe
                rcases List.mem_cons.mp hx with rfl | hmem
                · exact hcd hxeq
                · have : ds.contains (φ c) = true := by
                    rw [List.contains_iff_exists_mem_beq]
                    exact ⟨x, hmem, beq_iff_eq.mpr hxeq⟩
                  rw [hc] at this; cases this
            · rw [List.contains_iff_exists_mem_beq] at hc ⊢
              obtain ⟨x, hx, hxe⟩ := hc
              exact ⟨x, List.mem_cons_of_mem d hx, hxe⟩
          rw [hb0, hb1]
          cases ds.contains (φ c) <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
    exact hsplit (List.range L)

theorem sum_ge_const (f : Nat → Nat) (k : Nat) :
    ∀ (xs : List Nat), (∀ x ∈ xs, k ≤ f x) → k * xs.length ≤ (xs.map f).sum := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem sum_eq_one {α : Type} (f : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = 1) → (xs.map f).sum = xs.length := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sum_le_sum {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem foldl_add_eq_sum {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (acc : Nat), xs.foldl (fun a x => a + f x) acc = acc + (xs.map f).sum := by
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (acc + f x)]
    omega

theorem lowBit_spec : ∀ (bm : Fin 256), 0 < bm.val →
    bm.val.testBit (lowBit bm.val) = true ∧ ∀ j < lowBit bm.val, bm.val.testBit j = false := by
  decide +kernel

theorem lowBit_lt8 : ∀ (bm : Fin 256), 0 < bm.val → lowBit bm.val < 8 := by
  decide +kernel

theorem lowBit_unique (bm i : Nat) (hbm : bm < 256) (hi : bm.testBit i = true)
    (hlo : ∀ j < i, bm.testBit j = false) : lowBit bm = i := by
  have hpos : 0 < bm := by
    apply Classical.byContradiction; intro h0
    have : bm = 0 := by omega
    subst this; simp at hi
  have ⟨ht, hfl⟩ := lowBit_spec ⟨bm, hbm⟩ hpos
  apply Classical.byContradiction; intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := hlo (lowBit bm) hlt; rw [ht] at this; cases this
  · have := hfl i hgt; rw [hi] at this; cases this

theorem popcount_eq_filter : ∀ (bm : Fin 256),
    popcount bm.val = ((List.range 8).filter (fun i => bm.val.testBit i)).length := by
  decide +kernel

theorem popcount2_spec : ∀ (bm : Fin 64), popcount2 bm.val = true →
    ∃ a : Fin 6, ∃ b : Fin 6, a.val < b.val ∧
      ∀ i : Fin 6, bm.val.testBit i.val = decide (i.val = a.val ∨ i.val = b.val) := by
  decide +kernel

theorem mapMask12To3_spec : ∀ (bm : Fin 64), (bm.val &&& 1 == 0) = true →
    (mapMask12To3 bm.val).testBit 0 = bm.val.testBit 1 ∧
    (mapMask12To3 bm.val).testBit 1 = bm.val.testBit 2 ∧
    (mapMask12To3 bm.val).testBit 2 = bm.val.testBit 3 ∧
    (mapMask12To3 bm.val).testBit 3 = false ∧
    (mapMask12To3 bm.val).testBit 4 = false ∧
    (mapMask12To3 bm.val).testBit 5 = false ∧
    (mapMask12To3 bm.val).testBit 6 = bm.val.testBit 4 ∧
    (mapMask12To3 bm.val).testBit 7 = bm.val.testBit 5 := by
  decide +kernel

theorem respects_bit (om bm : Nat) (h : ((bm &&& om == 0) || (bm &&& om == bm)) = true)
    (i j : Nat) (hi : bm.testBit i = true) (hj : bm.testBit j = true) :
    om.testBit i = om.testBit j := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h0 | hbm
  · have h1 : (bm &&& om).testBit i = false := by rw [h0]; simp
    have h2 : (bm &&& om).testBit j = false := by rw [h0]; simp
    rw [Nat.testBit_and, hi, Bool.true_and] at h1
    rw [Nat.testBit_and, hj, Bool.true_and] at h2
    rw [h1, h2]
  · have h1 : (bm &&& om).testBit i = true := by rw [hbm]; exact hi
    have h2 : (bm &&& om).testBit j = true := by rw [hbm]; exact hj
    rw [Nat.testBit_and, hi, Bool.true_and] at h1
    rw [Nat.testBit_and, hj, Bool.true_and] at h2
    rw [h1, h2]

theorem sub_eq_xor_of_subset (rem bm : Nat) (hsub : ∀ b, bm.testBit b = true → rem.testBit b = true) :
    rem - bm = rem ^^^ bm := by
  have hdisj : (rem ^^^ bm) &&& bm = 0 := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases hb : bm.testBit b
    · simp
    · rw [hsub b hb]; simp
  have hadd : (rem ^^^ bm) + bm = rem := by
    have h1 : (rem ^^^ bm) + bm = (rem ^^^ bm) ||| bm := add_eq_or_of_and_eq_zero _ _ hdisj
    rw [h1]
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_or, Nat.testBit_xor]
    cases hb : bm.testBit b
    · simp
    · rw [hsub b hb]; simp
  omega

theorem and_eq_of_subset (rem bm : Nat) (hsub : ∀ b, bm.testBit b = true → rem.testBit b = true) :
    (bm &&& rem) = bm := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and]
  cases hb : bm.testBit b
  · simp
  · rw [hsub b hb]; simp

theorem testBit_false_of_lt_pow2 (x k b : Nat) (hx : x < 1 <<< k) (hb : k ≤ b) :
    x.testBit b = false := by
  rw [Nat.shiftLeft_eq, Nat.one_mul] at hx
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hb))

theorem countDOnly_perm (allowD : Option Nat) (origs : List Nat) {Q P : List Nat} (hp : Q.Perm P) :
    countDOnly allowD origs Q = countDOnly allowD origs P := by
  unfold countDOnly
  cases allowD with
  | none => rfl
  | some d =>
    have hf : ∀ (xs : List Nat) (acc : Nat),
        xs.foldl (fun a bm => if isDOnlyPat origs (some d) bm then a + 1 else a) acc =
        acc + (xs.map (fun bm => if isDOnlyPat origs (some d) bm then 1 else 0)).sum := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        split <;> rw [ih] <;> omega
    rw [hf Q 0, hf P 0, Nat.zero_add, Nat.zero_add]
    exact perm_sum_eq ((hp).map _)

theorem mem_foldr_cond_append {α β : Type} (p : α → Bool) (f : α → List β) (xs : List α) (y : β) :
    (∃ x ∈ xs, p x = true ∧ y ∈ f x) →
    y ∈ xs.foldr (fun x acc => if p x then f x ++ acc else acc) [] := by
  induction xs with
  | nil => rintro ⟨x, hx, _⟩; cases hx
  | cons x xs ih =>
    rintro ⟨a, ha, hpa, hy⟩
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp only [hpa, ↓reduceIte, List.mem_append]; exact Or.inl hy
    · cases hp : p x
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih ⟨a, hmem, hpa, hy⟩
      · simp only [↓reduceIte, List.mem_append]; exact Or.inr (ih ⟨a, hmem, hpa, hy⟩)

theorem mem_genPartsAux (blks : List Nat) (k : Nat) (hk : k ≤ 8) :
    let buckets := (Array.range k).map fun i => blks.filter fun bm => lowBit bm == i
    ∀ (fuel rem : Nat) (P : List Nat),
      fuel ≤ k →
      rem < (1 <<< k) →
      (∀ b < k - fuel, rem.testBit b = false) →
      (∀ bm ∈ P, bm ∈ blks ∧ 0 < bm ∧ bm < (1 <<< k) ∧ (∀ b < k, bm.testBit b = true → rem.testBit b = true)) →
      P.Pairwise (fun a b => ∀ bit < k, ¬ (a.testBit bit = true ∧ b.testBit bit = true)) →
      (∀ b < k, rem.testBit b = true → ∃ bm ∈ P, bm.testBit b = true) →
      ∃ Q ∈ genPartsAux buckets k fuel rem, Q.Perm P := by
  intro buckets fuel
  induction fuel with
  | zero =>
    intro rem P _ hrem hlo hP _ _
    have hrem0 : rem = 0 := by
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.zero_testBit]
      by_cases hb : b < k
      · exact hlo b (by omega)
      · exact testBit_false_of_lt_pow2 rem k b hrem (by omega)
    have hPnil : P = [] := by
      cases P with
      | nil => rfl
      | cons bm rest =>
        exfalso
        have ⟨_, hpos, hlt, hsub⟩ := hP bm List.mem_cons_self
        have hlt256 : bm < 256 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul] at hlt
          exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hk)
        have hlb_t := (lowBit_spec ⟨bm, hlt256⟩ hpos).1
        have hlb_lt : lowBit bm < k := by
          apply Classical.byContradiction; intro hge
          have := testBit_false_of_lt_pow2 bm k (lowBit bm) hlt (by omega)
          rw [hlb_t] at this; cases this
        have := hsub (lowBit bm) hlb_lt hlb_t
        rw [hrem0, Nat.zero_testBit] at this; cases this
    subst hrem0 hPnil
    exact ⟨[], by simp [genPartsAux], List.Perm.refl _⟩
  | succ fuel ih =>
    intro rem P hfk hrem hlo hP hdisj hcov
    let i := k - (fuel + 1)
    have hik : i < k := by omega
    have hbit_eq : ((rem >>> i) % 2 == 1) = rem.testBit i := by
      simp [Nat.testBit, Nat.and_one_is_mod]
    unfold genPartsAux
    dsimp only
    by_cases hri : rem.testBit i = false
    · have h0 : ((rem >>> i) % 2 == 0) = true := by
        rw [beq_iff_eq]
        rcases Nat.mod_two_eq_zero_or_one (rem >>> i) with h | h
        · exact h
        · exfalso; have : ((rem >>> i) % 2 == 1) = true := beq_iff_eq.mpr h
          rw [hbit_eq, hri] at this; cases this
      rw [if_pos h0]
      exact ih rem P (by omega) hrem (fun b hb => by
        by_cases hbi : b = i
        · subst hbi; exact hri
        · exact hlo b (by omega)) hP hdisj hcov
    · have hrt : rem.testBit i = true := bool_eq_true_of_ne_false hri
      have h0 : ((rem >>> i) % 2 == 0) = false := by
        cases hc : ((rem >>> i) % 2 == 0)
        · rfl
        · exfalso
          have hmod0 : (rem >>> i) % 2 = 0 := beq_iff_eq.mp hc
          have : ((rem >>> i) % 2 == 1) = false := by rw [hmod0]; rfl
          rw [hbit_eq, hrt] at this; cases this
      rw [if_neg (by rw [h0]; decide)]
      obtain ⟨bm, hbmP, hbmi⟩ := hcov i hik hrt
      have ⟨hbm_blk, hbm_pos, hbm_lt, hbm_sub⟩ := hP bm hbmP
      have hbm_lt256 : bm < 256 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul] at hbm_lt
        exact Nat.lt_of_lt_of_le hbm_lt (Nat.pow_le_pow_right (by omega) hk)
      have hbm_lo : ∀ j < i, bm.testBit j = false := by
        intro j hj
        cases hbj : bm.testBit j
        · rfl
        · exfalso
          have := hbm_sub j (by omega) hbj
          rw [hlo j (by omega)] at this; cases this
      have hlb_eq : lowBit bm = i := lowBit_unique bm i hbm_lt256 hbmi hbm_lo
      have hbm_bkt : bm ∈ buckets.getD i [] := by
        have hlen : buckets.size = k := by simp [buckets]
        have hget : buckets.getD i [] = buckets[i]'(by omega) := by
          simp [Array.getD, show i < buckets.size by omega]
        rw [hget]
        simp only [buckets, Array.getElem_map, Array.getElem_range]
        exact List.mem_filter.mpr ⟨hbm_blk, beq_iff_eq.mpr hlb_eq⟩
      have hsub_all : ∀ b, bm.testBit b = true → rem.testBit b = true := by
        intro b hb
        by_cases hbk : b < k
        · exact hbm_sub b hbk hb
        · exfalso; have := testBit_false_of_lt_pow2 bm k b hbm_lt (by omega); rw [hb] at this; cases this
      have hand_eq : (bm &&& rem) = bm := and_eq_of_subset rem bm hsub_all
      have hsub_xor : rem - bm = rem ^^^ bm := sub_eq_xor_of_subset rem bm hsub_all
      let P' := P.erase bm
      have hpermP : (bm :: P').Perm P := (List.perm_cons_erase hbmP).symm
      have hdisj_cons : (bm :: P').Pairwise (fun a b => ∀ bit < k, ¬ (a.testBit bit = true ∧ b.testBit bit = true)) :=
        hpermP.pairwise_iff (fun {a b} h bit hbit hab => h bit hbit ⟨hab.2, hab.1⟩) |>.mpr hdisj
      have hbm_disj_P' : ∀ x ∈ P', ∀ bit < k, ¬ (bm.testBit bit = true ∧ x.testBit bit = true) :=
        (List.pairwise_cons.mp hdisj_cons).1
      have hdisj' : P'.Pairwise (fun a b => ∀ bit < k, ¬ (a.testBit bit = true ∧ b.testBit bit = true)) :=
        (List.pairwise_cons.mp hdisj_cons).2
      have hrem'_lt : rem - bm < 1 <<< k := by omega
      have hrem'_lo : ∀ b < k - fuel, (rem - bm).testBit b = false := by
        intro b hb
        rw [hsub_xor, Nat.testBit_xor]
        by_cases hbi : b = i
        · subst hbi; rw [hrt, hbmi]; rfl
        · rw [hlo b (by omega), hbm_lo b (by omega)]; rfl
      have hP' : ∀ x ∈ P', x ∈ blks ∧ 0 < x ∧ x < (1 <<< k) ∧
          (∀ b < k, x.testBit b = true → (rem - bm).testBit b = true) := by
        intro x hx
        have hxP : x ∈ P := hpermP.subset (List.mem_cons_of_mem bm hx)
        have ⟨h1, h2, h3, h4⟩ := hP x hxP
        refine ⟨h1, h2, h3, fun b hbk hxb => ?_⟩
        rw [hsub_xor, Nat.testBit_xor, h4 b hbk hxb]
        cases hbb : bm.testBit b
        · rfl
        · exact absurd ⟨hbb, hxb⟩ (hbm_disj_P' x hx b hbk)
      have hcov' : ∀ b < k, (rem - bm).testBit b = true → ∃ x ∈ P', x.testBit b = true := by
        intro b hbk hb
        rw [hsub_xor, Nat.testBit_xor] at hb
        cases hrb : rem.testBit b <;> cases hbb : bm.testBit b
        · rw [hrb, hbb] at hb; simp at hb
        · exfalso; have := hsub_all b hbb; rw [hrb] at this; cases this
        · obtain ⟨x, hxP, hxb⟩ := hcov b hbk hrb
          have hxne : x ≠ bm := by intro h; subst h; rw [hbb] at hxb; cases hxb
          have hxP' : x ∈ P' := by
            have := hpermP.symm.subset hxP
            rcases List.mem_cons.mp this with rfl | hm
            · exact absurd rfl hxne
            · exact hm
          exact ⟨x, hxP', hxb⟩
        · rw [hrb, hbb] at hb; simp at hb
      obtain ⟨Q', hQ'mem, hQ'perm⟩ := ih (rem - bm) P' (by omega) hrem'_lt hrem'_lo hP' hdisj' hcov'
      refine ⟨bm :: Q', ?_, (List.Perm.cons bm hQ'perm).trans hpermP⟩
      apply mem_foldr_cond_append (fun x => (x &&& rem) == x) (fun x => (genPartsAux buckets k fuel (rem - x)).map (x :: ·))
      exact ⟨bm, hbm_bkt, beq_iff_eq.mpr hand_eq, List.mem_map.mpr ⟨Q', hQ'mem, rfl⟩⟩

theorem mem_genParts (blks : List Nat) (k : Nat) (hk : k ≤ 8) (P : List Nat)
    (hP : ∀ bm ∈ P, bm ∈ blks ∧ 0 < bm ∧ bm < (1 <<< k))
    (hdisj : P.Pairwise (fun a b => ∀ bit < k, ¬ (a.testBit bit = true ∧ b.testBit bit = true)))
    (hcov : ∀ b < k, ∃ bm ∈ P, bm.testBit b = true) :
    ∃ Q ∈ genParts blks k, Q.Perm P := by
  unfold genParts
  have hfull_lt : (1 <<< k) - 1 < 1 <<< k := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have := Nat.two_pow_pos k; omega
  have hfull_bit : ∀ b < k, ((1 <<< k) - 1).testBit b = true := by
    intro b hb
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact testBit_two_pow_sub_one_lt hb
  exact mem_genPartsAux blks k hk k ((1 <<< k) - 1) P (Nat.le_refl k) hfull_lt
    (fun b hb => by omega)
    (fun bm hbm =>
      let ⟨h1, h2, h3⟩ := hP bm hbm
      ⟨h1, h2, h3, fun b hbk _ => hfull_bit b hbk⟩)
    hdisj
    (fun b hbk _ => hcov b hbk)

def buildPat (varAt : Nat → Nat → Nat) (x0 : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | dp :: rest, idx =>
    (if varAt dp.1 dp.2 == x0 then 1 <<< idx else 0) ||| buildPat varAt x0 rest (idx + 1)

theorem testBit_buildPat (varAt : Nat → Nat → Nat) (x0 : Nat) :
    ∀ (ps : List (Nat × Nat)) (base k : Nat),
      (buildPat varAt x0 ps base).testBit k =
        if base ≤ k ∧ k - base < ps.length then
          decide (varAt (ps.getD (k - base) (0, 0)).1 (ps.getD (k - base) (0, 0)).2 = x0)
        else false := by
  intro ps
  induction ps with
  | nil => intro base k; simp [buildPat]
  | cons dp rest ih =>
    intro base k
    unfold buildPat
    rw [Nat.testBit_or, ih (base + 1) k]
    by_cases hkeq : k = base
    · subst hkeq
      simp only [Nat.le_refl, Nat.sub_self, List.length_cons, Nat.zero_lt_succ, and_self, ↓reduceIte,
                 List.getD_cons_zero]
      have hright : ¬ (k + 1 ≤ k ∧ k - (k + 1) < rest.length) := by omega
      simp only [hright, ↓reduceIte, Bool.or_false]
      by_cases hv : varAt dp.1 dp.2 = x0
      · simp [hv, Nat.shiftLeft_eq, Nat.testBit_two_pow_self]
      · simp [hv]
    · have hleft : (if (varAt dp.1 dp.2 == x0) = true then 1 <<< base else 0).testBit k = false := by
        split
        · simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, Ne.symm hkeq]
        · simp
      rw [hleft, Bool.false_or]
      by_cases hle : base + 1 ≤ k
      · have hle0 : base ≤ k := by omega
        have hsub : k - base = (k - (base + 1)) + 1 := by omega
        by_cases hlt : k - (base + 1) < rest.length
        · have hlt0 : k - (base + 1) + 1 < (dp :: rest).length := by simp; omega
          simp only [hle, hlt, hle0, hsub, hlt0, and_self, ↓reduceIte, List.getD_cons_succ]
        · have hlt0 : ¬ (k - base < (dp :: rest).length) := by simp; omega
          simp only [hle, hlt, hle0, hlt0, and_false, ↓reduceIte]
      · have hle0 : ¬ (base ≤ k) := by omega
        simp only [hle, hle0, false_and, ↓reduceIte]

theorem testBit_buildPat0 (varAt : Nat → Nat → Nat) (x0 : Nat) (ps : List (Nat × Nat)) (k : Nat) (hk : k < ps.length) :
    (buildPat varAt x0 ps 0).testBit k =
      decide (varAt (ps.getD k (0, 0)).1 (ps.getD k (0, 0)).2 = x0) := by
  rw [testBit_buildPat]
  simp only [Nat.zero_le, Nat.sub_zero, hk, and_self, ↓reduceIte]

theorem buildPat_lt (varAt : Nat → Nat → Nat) (x0 : Nat) :
    ∀ (ps : List (Nat × Nat)) (base : Nat),
      buildPat varAt x0 ps base < 1 <<< (base + ps.length) := by
  intro ps
  induction ps with
  | nil =>
    intro base
    simp only [buildPat, List.length_nil, Nat.add_zero, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.two_pow_pos _
  | cons dp rest ih =>
    intro base
    unfold buildPat
    simp only [List.length_cons, Nat.shiftLeft_eq, Nat.one_mul]
    have h1 : buildPat varAt x0 rest (base + 1) < 2 ^ (base + (rest.length + 1)) := by
      have := ih (base + 1)
      simp only [Nat.shiftLeft_eq, Nat.one_mul] at this
      rwa [show base + 1 + rest.length = base + (rest.length + 1) by omega] at this
    have h2 : (if (varAt dp.1 dp.2 == x0) = true then 2 ^ base else 0) < 2 ^ (base + (rest.length + 1)) := by
      split
      · exact Nat.pow_lt_pow_right (by decide) (by omega)
      · exact Nat.two_pow_pos _
    exact Nat.or_lt_two_pow h2 h1

theorem idxOf_getD_eq {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α) (i : Nat), xs.Nodup → (hi : i < xs.length) → xs.idxOf (xs[i]'hi) = i := by
  intro xs
  induction xs with
  | nil => intro i _ hi; simp at hi
  | cons x xs ih =>
    intro i hnd hi
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero => simp [List.idxOf_cons_self]
    | succ i' =>
      have hi' : i' < xs.length := by simp at hi; omega
      have hne : (x == xs[i']'hi') = false := by
        cases h : (x == xs[i']'hi')
        · rfl
        · exfalso
          have heq := beq_iff_eq.mp h
          subst heq
          exact hnot (List.getElem_mem hi')
      simp only [List.getElem_cons_succ, List.idxOf_cons, hne, cond_false]
      exact congrArg Nat.succ (ih i' hnd' hi')

theorem findIdx_none_iff (xs : List Nat) (u : Nat) :
    findIdx xs u = none ↔ u ∉ xs := by
  unfold findIdx
  suffices ∀ (k : Nat) (ys : List Nat), findIdx.go u k ys = none ↔ u ∉ ys from this 0 xs
  intro k ys
  induction ys generalizing k with
  | nil => simp [findIdx.go]
  | cons y ys ih =>
    unfold findIdx.go
    by_cases h : y = u
    · subst h; simp
    · have hne : (y == u) = false := beq_false_of_ne h
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      rw [ih (k + 1)]
      exact ⟨fun h2 => ⟨Ne.symm h, h2⟩, fun h2 => h2.2⟩

theorem findIdx_some_iff (xs : List Nat) (u : Nat) (hnd : xs.Nodup) :
    ∀ vi, findIdx xs u = some vi ↔ (vi < xs.length ∧ xs.getD vi 0 = u) := by
  unfold findIdx
  suffices ∀ (k : Nat) (ys : List Nat), ys.Nodup →
      ∀ vi, findIdx.go u k ys = some vi ↔ (k ≤ vi ∧ vi - k < ys.length ∧ ys.getD (vi - k) 0 = u) by
    intro vi
    have h := this 0 xs hnd vi
    simpa using h
  intro k ys
  induction ys generalizing k with
  | nil => intro _ vi; simp [findIdx.go]
  | cons y ys ih =>
    intro hnd vi
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    unfold findIdx.go
    by_cases h : y = u
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      constructor
      · intro rfl; exact ⟨Nat.le_refl _, by simp, by simp⟩
      · rintro ⟨hle, hlt, hget⟩
        apply Classical.byContradiction; intro hne
        have hgt : k < vi := by omega
        have hsub : vi - k = (vi - (k + 1)) + 1 := by omega
        rw [hsub, List.getD_cons_succ] at hget
        have hlt' : vi - (k + 1) < ys.length := by simp at hlt; omega
        have hmem : y ∈ ys := by
          rw [← hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
          exact List.getElem_mem hlt'
        exact hnot hmem
    · have hne : (y == u) = false := beq_false_of_ne h
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih (k + 1) hnd' vi]
      constructor
      · rintro ⟨hle, hlt, hget⟩
        refine ⟨by omega, by simp; omega, ?_⟩
        rw [show vi - k = (vi - (k + 1)) + 1 by omega, List.getD_cons_succ]
        exact hget
      · rintro ⟨hle, hlt, hget⟩
        have hne2 : vi ≠ k := by
          intro heq; subst heq; simp at hget; exact h hget
        refine ⟨by omega, by simp at hlt; omega, ?_⟩
        rw [show vi - k = (vi - (k + 1)) + 1 by omega, List.getD_cons_succ] at hget
        exact hget

theorem checkSingleClauses_spec (u pat mask : Nat) (b0 : Bool) (ps : List (Nat × Nat)) :
    ∀ (base : Nat) (cls : List (List Nat)),
      checkSingleClauses u pat mask b0 ps base cls = true →
      ∀ i < cls.length,
        let cl := cls.getD i []
        cl.length = 3 ∧
        clauseSat3
          (evalLitSingle u pat mask b0 ps (base + i) 0 (cl.getD 0 0))
          (evalLitSingle u pat mask b0 ps (base + i) 1 (cl.getD 1 0))
          (evalLitSingle u pat mask b0 ps (base + i) 2 (cl.getD 2 0)) = true := by
  intro base cls
  induction cls generalizing base with
  | nil => intro _ i hi; simp at hi
  | cons cl rest ih =>
    intro h i hi
    unfold checkSingleClauses at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      cases cl with
      | nil => simp at h
      | cons l0 t1 =>
        cases t1 with
        | nil => simp at h
        | cons l1 t2 =>
          cases t2 with
          | nil => simp at h
          | cons l2 t3 =>
            cases t3 with
            | nil => exact ⟨rfl, h.1⟩
            | cons _ _ => simp at h
    | succ i' =>
      have hlt : i' < rest.length := by simp at hi; omega
      have hrec := ih (base + 1) h.2 i' hlt
      simpa [List.getD_cons_succ, show base + (i' + 1) = base + 1 + i' by omega] using hrec

theorem checkMultiClauses_spec (vars : List Nat) (occs : List (List (Nat × Nat))) (bmask : Nat) (oms : List Nat) :
    ∀ (base : Nat) (cls : List (List Nat)),
      checkMultiClauses vars occs bmask oms base cls = true →
      ∀ i < cls.length,
        let cl := cls.getD i []
        cl.length = 3 ∧
        clauseSat3
          (evalLitMulti vars occs bmask oms (base + i) 0 (cl.getD 0 0))
          (evalLitMulti vars occs bmask oms (base + i) 1 (cl.getD 1 0))
          (evalLitMulti vars occs bmask oms (base + i) 2 (cl.getD 2 0)) = true := by
  intro base cls
  induction cls generalizing base with
  | nil => intro _ i hi; simp at hi
  | cons cl rest ih =>
    intro h i hi
    unfold checkMultiClauses at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      cases cl with
      | nil => simp at h
      | cons l0 t1 =>
        cases t1 with
        | nil => simp at h
        | cons l1 t2 =>
          cases t2 with
          | nil => simp at h
          | cons l2 t3 =>
            cases t3 with
            | nil => exact ⟨rfl, h.1⟩
            | cons _ _ => simp at h
    | succ i' =>
      have hlt : i' < rest.length := by simp at hi; omega
      have hrec := ih (base + 1) h.2 i' hlt
      simpa [List.getD_cons_succ, show base + (i' + 1) = base + 1 + i' by omega] using hrec

theorem checkSw0List_spec (u k : Nat) (ps : List (Nat × Nat)) :
    ∀ (base : Nat) (xs : List (Nat × Bool)),
      checkSw0List u k ps base xs = true →
      ∀ i < xs.length,
        let pat := base + i
        pat = 0 ∨ pat = (1 <<< k) - 1 ∨
        checkSingleClauses u pat (xs.getD i (0, false)).1 (xs.getD i (0, false)).2 ps 0 clList = true := by
  intro base xs
  induction xs generalizing base with
  | nil => intro _ i hi; simp at hi
  | cons wb rest ih =>
    intro h i hi
    unfold checkSw0List at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      have h1 := h.1
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with (h1 | h1) | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    | succ i' =>
      have hlt : i' < rest.length := by simp at hi; omega
      have hrec := ih (base + 1) h.2 i' hlt
      simpa [List.getD_cons_succ, show base + (i' + 1) = base + 1 + i' by omega] using hrec

theorem checkSw1Clauses_spec (u ds dd mask : Nat) (b0 : Bool) :
    ∀ (base : Nat) (cls : List (List Nat)),
      checkSw1Clauses u ds dd mask b0 base cls = true →
      ∀ i < cls.length,
        let d := base + i
        let cl := cls.getD i []
        (if d = ds then checkClauseConst u b0 mask cl = true
         else if d = dd then checkClauseConst u b0 mask cl = true ∧ checkClauseConst u (mask.testBit u) mask cl = true
         else checkClauseConst u (mask.testBit u) mask cl = true) := by
  intro base cls
  induction cls generalizing base with
  | nil => intro _ i hi; simp at hi
  | cons cl rest ih =>
    intro h i hi
    unfold checkSw1Clauses at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      have h1 := h.1
      by_cases hds : base = ds
      · simp only [hds, beq_self_eq_true, ↓reduceIte] at h1 ⊢; exact h1
      · have hds_f : (base == ds) = false := beq_false_of_ne hds
        simp only [hds, hds_f, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        by_cases hdd : base = dd
        · simp only [hdd, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at h1 ⊢; exact h1
        · have hdd_f : (base == dd) = false := beq_false_of_ne hdd
          simp only [hdd, hdd_f, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact h1
    | succ i' =>
      have hlt : i' < rest.length := by simp at hi; omega
      have hrec := ih (base + 1) h.2 i' hlt
      simpa [List.getD_cons_succ, show base + (i' + 1) = base + 1 + i' by omega] using hrec

theorem checkClauseConst_spec (u : Nat) (vu : Bool) (mask : Nat) (cl : List Nat)
    (h : checkClauseConst u vu mask cl = true) :
    cl.length = 3 ∧
    clauseSat3 (evalLitConst u vu mask (cl.getD 0 0))
               (evalLitConst u vu mask (cl.getD 1 0))
               (evalLitConst u vu mask (cl.getD 2 0)) = true := by
  unfold checkClauseConst at h
  cases cl with
  | nil => simp at h
  | cons l0 t1 =>
    cases t1 with
    | nil => simp at h
    | cons l1 t2 =>
      cases t2 with
      | nil => simp at h
      | cons l2 t3 =>
        cases t3 with
        | nil => exact ⟨rfl, h⟩
        | cons _ _ => simp at h

def imgFn (f : Nat → Nat) (l : Nat) : Nat :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

structure FoldCtx where
  Cp : List (List Nat)
  f : Nat → Nat
  hsq : (∀ c < Cp.length, ∀ p < (Cp.getD c []).length, (Cp.getD c []).getD p 0 / 2 < Cp.length) ∧
        (∀ v < Cp.length, ∃ c < Cp.length, ∃ p < (Cp.getD c []).length, (Cp.getD c []).getD p 0 / 2 = v)
  hbad : ¬ ∃ A : Nat → Bool, ∀ c < Cp.length,
    ∃ p < (Cp.getD c []).length, ∃ q < (Cp.getD c []).length,
      (A ((Cp.getD c []).getD p 0 / 2) != ((Cp.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((Cp.getD c []).getD q 0 / 2) != ((Cp.getD c []).getD q 0 % 2 == 1))
  hmin : ∀ c < Cp.length, ∃ A : Nat → Bool, ∀ d < Cp.length, d ≠ c →
    ∃ p < (Cp.getD d []).length, ∃ q < (Cp.getD d []).length,
      (A ((Cp.getD d []).getD p 0 / 2) != ((Cp.getD d []).getD p 0 % 2 == 1)) ≠
      (A ((Cp.getD d []).getD q 0 / 2) != ((Cp.getD d []).getD q 0 % 2 == 1))
  honto : ∀ c < Cp.length, ∃ d < clList.length, (Cp.getD c []).map (imgFn f) = clList.getD d []
  hlen_le : Cp.length ≤ 36

namespace FoldCtx

theorem cl_len3 (d : Nat) (hd : d < 34) : (clList.getD d []).length = 3 := by
  have h := h_len3; unfold checkLen3AndVars at h; rw [List.all_eq_true] at h
  have hmem : clList.getD d [] ∈ clList := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [clList] using hd), Option.getD_some]
    exact List.getElem_mem _
  have h1 := h _ hmem
  cases hc : clList.getD d [] with
  | nil => rw [hc] at h1; simp at h1
  | cons l0 t1 =>
    cases t1 with
    | nil => rw [hc] at h1; simp at h1
    | cons l1 t2 =>
      cases t2 with
      | nil => rw [hc] at h1; simp at h1
      | cons l2 t3 =>
        cases t3 with
        | nil => rfl
        | cons _ _ => rw [hc] at h1; simp at h1

theorem cl_vars_lt_and_dist (d : Nat) (hd : d < 34) :
    let cl := clList.getD d []
    cl.getD 0 0 / 2 < 31 ∧ cl.getD 1 0 / 2 < 31 ∧ cl.getD 2 0 / 2 < 31 ∧
    cl.getD 0 0 / 2 ≠ cl.getD 1 0 / 2 ∧ cl.getD 0 0 / 2 ≠ cl.getD 2 0 / 2 ∧ cl.getD 1 0 / 2 ≠ cl.getD 2 0 / 2 := by
  have h := h_len3; unfold checkLen3AndVars at h; rw [List.all_eq_true] at h
  have hmem : clList.getD d [] ∈ clList := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [clList] using hd), Option.getD_some]
    exact List.getElem_mem _
  have h1 := h _ hmem
  cases hc : clList.getD d [] with
  | nil => rw [hc] at h1; simp at h1
  | cons l0 t1 =>
    cases t1 with
    | nil => rw [hc] at h1; simp at h1
    | cons l1 t2 =>
      cases t2 with
      | nil => rw [hc] at h1; simp at h1
      | cons l2 t3 =>
        cases t3 with
        | nil =>
          rw [hc] at h1
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h1
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          exact ⟨h1.1.1.1.1.1, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
        | cons _ _ => rw [hc] at h1; simp at h1

theorem cl_var_distinct (d p q : Nat) (hd : d < 34) (hp : p < 3) (hq : q < 3)
    (heq : (clList.getD d []).getD p 0 / 2 = (clList.getD d []).getD q 0 / 2) : p = q := by
  have ⟨_, _, _, h01, h02, h12⟩ := cl_vars_lt_and_dist d hd
  match p, q with
  | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
  | 0, 1 => exact absurd heq h01 | 1, 0 => exact absurd heq.symm h01
  | 0, 2 => exact absurd heq h02 | 2, 0 => exact absurd heq.symm h02
  | 1, 2 => exact absurd heq h12 | 2, 1 => exact absurd heq.symm h12

theorem cl_dist (i j : Nat) (hi : i < 34) (hj : j < 34)
    (heq : clList.getD i [] = clList.getD j []) : i = j := by
  have hd := h_dist; unfold checkDistinct at hd; rw [List.all_eq_true] at hd
  have h1 := hd i (List.mem_range.mpr (by simpa [clList] using hi))
  rw [List.all_eq_true] at h1
  have h2 := h1 j (List.mem_range.mpr (by simpa [clList] using hj))
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h2
  rcases h2 with h2 | h2
  · exact h2
  · exact absurd heq h2

theorem occ_mem_spec (u : Nat) (hu : u < 31) (dp : Nat × Nat) (hmem : dp ∈ occList.getD u []) :
    dp.1 < 34 ∧ dp.2 < 3 ∧ (clList.getD dp.1 []).getD dp.2 0 / 2 = u := by
  have h := h_occ; unfold checkOccValid at h; rw [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.1 u (List.mem_range.mpr hu)
  rw [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.mp h1.1 dp hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  exact ⟨h2.1.1, h2.1.2, h2.2⟩

theorem occ_complete (d p : Nat) (hd : d < 34) (hp : p < 3) :
    let u := (clList.getD d []).getD p 0 / 2
    u < 31 ∧ (d, p) ∈ occList.getD u [] := by
  have h := h_occ; unfold checkOccValid at h; rw [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.2 d (List.mem_range.mpr hd)
  have h2 := List.all_eq_true.mp h1 p (List.mem_range.mpr hp)
  simp only [Bool.and_eq_true, decide_eq_true_eq, list_contains_iff_mem] at h2
  exact h2

theorem occ_nodup_fst (u : Nat) (hu : u < 31) :
    let ps := occList.getD u []
    ∀ i < ps.length, ∀ j < ps.length, (ps.getD i (0, 0)).1 = (ps.getD j (0, 0)).1 → i = j := by
  intro ps i hi j hj heq
  have h := h_occ; unfold checkOccValid at h; rw [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.1 u (List.mem_range.mpr hu)
  rw [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.mp h1.2 i (List.mem_range.mpr hi)
  have h3 := List.all_eq_true.mp h2 j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h3
  rcases h3 with h3 | h3
  · exact h3
  · exact absurd heq h3

theorem occ_nodup (u : Nat) (hu : u < 31) : (occList.getD u []).Nodup := by
  apply nodup_of_inj_getD (0, 0)
  intro i hi j hj heq
  exact occ_nodup_fst u hu i hi j hj (congrArg Prod.fst heq)

theorem pullback_unsat (ctx : FoldCtx) (val : Nat → Bool)
    (hsat : ∀ c < ctx.Cp.length, ∀ d < 34, (ctx.Cp.getD c []).map (imgFn ctx.f) = clList.getD d [] →
      clauseSatFn (fun p => val ((ctx.Cp.getD c []).getD p 0 / 2) != ((clList.getD d []).getD p 0 % 2 == 1))
        (clList.getD d []).length = true) : False := by
  apply ctx.hbad
  refine ⟨fun w => val w != (ctx.f w % 2 == 1), fun c hc => ?_⟩
  obtain ⟨d, hd, hmap⟩ := ctx.honto c hc
  have hd34 : d < 34 := by simpa [clList] using hd
  obtain ⟨p, hp, q, hq, hne⟩ := clauseSatFn_spec _ _ (hsat c hc d hd34 hmap)
  have hcl_eq : (ctx.Cp.getD c []).length = (clList.getD d []).length := by rw [← hmap, List.length_map]
  refine ⟨p, by omega, q, by omega, ?_⟩
  have hp_img := list_map_getD_eq (imgFn ctx.f) (ctx.Cp.getD c []) (clList.getD d []) hmap p hp
  have hq_img := list_map_getD_eq (imgFn ctx.f) (ctx.Cp.getD c []) (clList.getD d []) hmap q hq
  have hpe : ((val ((ctx.Cp.getD c []).getD p 0 / 2) != (ctx.f ((ctx.Cp.getD c []).getD p 0 / 2) % 2 == 1)) !=
      ((ctx.Cp.getD c []).getD p 0 % 2 == 1)) =
      (val ((ctx.Cp.getD c []).getD p 0 / 2) != ((clList.getD d []).getD p 0 % 2 == 1)) := by
    rw [bool_xor_assoc, mod2_xor, ← hp_img]; simp [imgFn]
  have hqe : ((val ((ctx.Cp.getD c []).getD q 0 / 2) != (ctx.f ((ctx.Cp.getD c []).getD q 0 / 2) % 2 == 1)) !=
      ((ctx.Cp.getD c []).getD q 0 % 2 == 1)) =
      (val ((ctx.Cp.getD c []).getD q 0 / 2) != ((clList.getD d []).getD q 0 % 2 == 1)) := by
    rw [bool_xor_assoc, mod2_xor, ← hq_img]; simp [imgFn]
  rw [hpe, hqe]; exact hne

def L (ctx : FoldCtx) : Nat := ctx.Cp.length

noncomputable def φ (ctx : FoldCtx) (c : Nat) : Nat :=
  if hc : c < ctx.L then Classical.choose (ctx.honto c hc) else 0

theorem hφ_spec (ctx : FoldCtx) (c : Nat) (hc : c < ctx.L) :
    ctx.φ c < 34 ∧ (ctx.Cp.getD c []).map (imgFn ctx.f) = clList.getD (ctx.φ c) [] := by
  dsimp [φ]; simp only [hc, ↓reduceDIte]
  have hs := Classical.choose_spec (ctx.honto c hc)
  exact ⟨by simpa [clList] using hs.1, hs.2⟩

theorem cp_len3 (ctx : FoldCtx) (c : Nat) (hc : c < ctx.L) : (ctx.Cp.getD c []).length = 3 := by
  have ⟨hφlt, hmap⟩ := ctx.hφ_spec c hc
  have h1 := congrArg List.length hmap
  rw [List.length_map, cl_len3 (ctx.φ c) hφlt] at h1
  exact h1

def varAtC (ctx : FoldCtx) (c p : Nat) : Nat := (ctx.Cp.getD c []).getD p 0 / 2

def hasVar (ctx : FoldCtx) (c v : Nat) : Bool :=
  (ctx.varAtC c 0 == v) || (ctx.varAtC c 1 == v) || (ctx.varAtC c 2 == v)

theorem varAtC_f (ctx : FoldCtx) (c p : Nat) (hc : c < ctx.L) (hp : p < 3) :
    ctx.f (ctx.varAtC c p) / 2 = (clList.getD (ctx.φ c) []).getD p 0 / 2 := by
  have ⟨hφlt, hmap⟩ := ctx.hφ_spec c hc
  have hp' : p < (clList.getD (ctx.φ c) []).length := by rw [cl_len3 _ hφlt]; exact hp
  have himg := list_map_getD_eq (imgFn ctx.f) (ctx.Cp.getD c []) (clList.getD (ctx.φ c) []) hmap p hp'
  dsimp [varAtC]; rw [← himg]; exact (img_div2 ctx.f _).symm

theorem varAtC_lt (ctx : FoldCtx) (c p : Nat) (hc : c < ctx.L) (hp : p < 3) :
    ctx.varAtC c p < ctx.L := by
  apply ctx.hsq.1 c hc p
  rw [ctx.cp_len3 c hc]; exact hp

theorem varAtC_distinct (ctx : FoldCtx) (c p q : Nat) (hc : c < ctx.L) (hp : p < 3) (hq : q < 3)
    (heq : ctx.varAtC c p = ctx.varAtC c q) : p = q := by
  have hf1 := ctx.varAtC_f c p hc hp
  have hf2 := ctx.varAtC_f c q hc hq
  rw [heq] at hf1
  exact cl_var_distinct (ctx.φ c) p q (ctx.hφ_spec c hc).1 hp hq (hf1.symm.trans hf2)

theorem hasVar_iff (ctx : FoldCtx) (c v : Nat) :
    ctx.hasVar c v = true ↔ ∃ p < 3, ctx.varAtC c p = v := by
  unfold hasVar
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
  · rintro ⟨p, hp, h⟩
    match p with
    | 0 => exact Or.inl (Or.inl h)
    | 1 => exact Or.inl (Or.inr h)
    | 2 => exact Or.inr h

theorem hasVar_f (ctx : FoldCtx) (c v : Nat) (hc : c < ctx.L) (hv : ctx.hasVar c v = true) :
    clHasVar (ctx.φ c) (ctx.f v / 2) = true := by
  obtain ⟨p, hp, rfl⟩ := (ctx.hasVar_iff c v).mp hv
  rw [ctx.varAtC_f c p hc hp]
  unfold clHasVar
  simp only [Bool.or_eq_true, beq_iff_eq]
  match p with
  | 0 => exact Or.inl (Or.inl rfl)
  | 1 => exact Or.inl (Or.inr rfl)
  | 2 => exact Or.inr rfl

theorem f_div2_lt31 (ctx : FoldCtx) (v : Nat) (hv : v < ctx.L) : ctx.f v / 2 < 31 := by
  obtain ⟨c, hc, p, hp, heq⟩ := ctx.hsq.2 v hv
  have hp3 : p < 3 := by rw [ctx.cp_len3 c hc] at hp; exact hp
  have h1 := ctx.varAtC_f c p hc hp3
  dsimp [varAtC] at h1
  rw [heq] at h1
  rw [h1]
  exact (occ_complete (ctx.φ c) p (ctx.hφ_spec c hc).1 hp3).1

theorem hit_all (ctx : FoldCtx) (d : Nat) (hd : d < 34) :
    ∃ c < ctx.L, ctx.φ c = d := by
  apply Classical.byContradiction
  intro hno
  apply ctx.pullback_unsat (fun w => (missMasks.getD d 0).testBit (ctx.f w / 2))
  intro c hc d' hd' hmap
  have hφeq : ctx.φ c = d' := cl_dist _ _ (ctx.hφ_spec c hc).1 hd' ((ctx.hφ_spec c hc).2.symm.trans hmap)
  have hne : d' ≠ d := fun h => hno ⟨c, hc, hφeq.trans h⟩
  have hm := h_miss; unfold checkMiss at hm; rw [List.all_eq_true] at hm
  have h1 := hm d (List.mem_range.mpr (by simpa [clList] using hd))
  rw [List.all_eq_true] at h1
  have h2 := h1 d' (List.mem_range.mpr (by simpa [clList] using hd'))
  simp only [Bool.or_eq_true, beq_iff_eq] at h2
  have h3 : clauseSatFn (fun p => litEval (fun u => (missMasks.getD d 0).testBit u) ((clList.getD d' []).getD p 0))
      (clList.getD d' []).length = true := by
    rcases h2 with h2 | h2
    · exact absurd h2 hne
    · exact h2
  obtain ⟨p, hp, q, hq, hne_b⟩ := clauseSatFn_spec _ _ h3
  unfold clauseSatFn; rw [List.any_eq_true]
  refine ⟨p, List.mem_range.mpr hp, ?_⟩
  rw [List.any_eq_true]
  refine ⟨q, List.mem_range.mpr hq, bne_iff_ne.mpr ?_⟩
  have hp_img := list_map_getD_eq (imgFn ctx.f) (ctx.Cp.getD c []) (clList.getD d' []) hmap p hp
  have hq_img := list_map_getD_eq (imgFn ctx.f) (ctx.Cp.getD c []) (clList.getD d' []) hmap q hq
  have hpf : ctx.f ((ctx.Cp.getD c []).getD p 0 / 2) / 2 = (clList.getD d' []).getD p 0 / 2 := by
    rw [← hp_img]; exact (img_div2 ctx.f _).symm
  have hqf : ctx.f ((ctx.Cp.getD c []).getD q 0 / 2) / 2 = (clList.getD d' []).getD q 0 / 2 := by
    rw [← hq_img]; exact (img_div2 ctx.f _).symm
  dsimp only; rw [hpf, hqf]; exact hne_b

theorem hL_ge (ctx : FoldCtx) : 34 ≤ ctx.L := surj_le 34 ctx.L ctx.φ ctx.hit_all

noncomputable def ψ (ctx : FoldCtx) (d : Nat) : Nat :=
  if hd : d < 34 then Classical.choose (ctx.hit_all d hd) else 0

theorem hψ_spec (ctx : FoldCtx) (d : Nat) (hd : d < 34) : ctx.ψ d < ctx.L ∧ ctx.φ (ctx.ψ d) = d := by
  dsimp [ψ]; simp only [hd, ↓reduceDIte]; exact Classical.choose_spec (ctx.hit_all d hd)

noncomputable def cnt (ctx : FoldCtx) (d : Nat) : Nat :=
  ((List.range ctx.L).filter (fun c => ctx.φ c == d)).length

noncomputable def isDup (ctx : FoldCtx) (d : Nat) : Bool := decide (1 < ctx.cnt d)

noncomputable def dupClauses (ctx : FoldCtx) : List Nat := (List.range 34).filter ctx.isDup

noncomputable def uniqClauses (ctx : FoldCtx) : List Nat := (List.range 34).filter (fun d => !ctx.isDup d)

noncomputable def dupPre (ctx : FoldCtx) : List Nat := (List.range ctx.L).filter (fun c => ctx.isDup (ctx.φ c))

def pre (ctx : FoldCtx) (u : Nat) : List Nat := (List.range ctx.L).filter (fun v => ctx.f v / 2 == u)

theorem hpre_sum (ctx : FoldCtx) : ((List.range 31).map (fun u => (ctx.pre u).length)).sum = ctx.L := by
  have h1 := sum_fibers 31 ctx.L (fun v => ctx.f v / 2) (List.range 31) List.nodup_range
  have hfilt : (List.range ctx.L).filter (fun v => (List.range 31).contains (ctx.f v / 2)) = List.range ctx.L := by
    apply List.filter_eq_self.mpr
    intro v hv
    rw [List.contains_iff_exists_mem_beq]
    exact ⟨ctx.f v / 2, List.mem_range.mpr (ctx.f_div2_lt31 v (List.mem_range.mp hv)), beq_self_eq_true _⟩
  rw [hfilt, List.length_range] at h1
  exact h1.symm

theorem deg_ge_two (ctx : FoldCtx) (v : Nat) (hv : v < ctx.L) :
    ∃ c1 < ctx.L, ∃ c2 < ctx.L, c1 ≠ c2 ∧ ctx.hasVar c1 v = true ∧ ctx.hasVar c2 v = true := by
  obtain ⟨c0, hc0, p0, hp0, heq0⟩ := ctx.hsq.2 v hv
  have hp0_3 : p0 < 3 := by rw [ctx.cp_len3 c0 hc0] at hp0; exact hp0
  have hv0 : ctx.hasVar c0 v = true := (ctx.hasVar_iff c0 v).mpr ⟨p0, hp0_3, heq0⟩
  apply Classical.byContradiction
  intro hno
  have honly : ∀ c < ctx.L, c ≠ c0 → ctx.hasVar c v = false := by
    intro c hc hne
    cases hb : ctx.hasVar c v
    · rfl
    · exact absurd ⟨c0, hc0, c, hc, Ne.symm hne, hv0, hb⟩ hno
  obtain ⟨A, hA⟩ := ctx.hmin c0 hc0
  let p1 : Nat := if p0 = 0 then 1 else 0
  have hp1_3 : p1 < 3 := by dsimp [p1]; split <;> omega
  have hp1_ne : p1 ≠ p0 := by dsimp [p1]; split <;> omega
  have hv1_ne : ctx.varAtC c0 p1 ≠ v := by
    intro h; exact hp1_ne (ctx.varAtC_distinct c0 p1 p0 hc0 hp1_3 hp0_3 (h.trans heq0.symm))
  let target : Bool :=
    !(A (ctx.varAtC c0 p1) != ((ctx.Cp.getD c0 []).getD p1 0 % 2 == 1)) !=
      ((ctx.Cp.getD c0 []).getD p0 0 % 2 == 1)
  let A' : Nat → Bool := fun w => if w = v then target else A w
  apply ctx.hbad
  refine ⟨A', fun c hc => ?_⟩
  by_cases hcc0 : c = c0
  · subst c
    refine ⟨p0, by rw [ctx.cp_len3 c0 hc0]; exact hp0_3, p1, by rw [ctx.cp_len3 c0 hc0]; exact hp1_3, ?_⟩
    have h1 : A' ((ctx.Cp.getD c0 []).getD p0 0 / 2) = target := by
      dsimp [A']; rw [heq0]; simp
    have h2 : A' ((ctx.Cp.getD c0 []).getD p1 0 / 2) = A (ctx.varAtC c0 p1) := by
      dsimp [A', varAtC] at hv1_ne ⊢; rw [if_neg hv1_ne]
    rw [h1, h2]
    dsimp [target, varAtC]
    cases (A ((ctx.Cp.getD c0 []).getD p1 0 / 2) != ((ctx.Cp.getD c0 []).getD p1 0 % 2 == 1)) <;>
    cases ((ctx.Cp.getD c0 []).getD p0 0 % 2 == 1) <;> decide
  · obtain ⟨p, hp, q, hq, hne⟩ := hA c hc hcc0
    have hno_c := honly c hc hcc0
    have hp3 : p < 3 := by rw [ctx.cp_len3 c hc] at hp; exact hp
    have hq3 : q < 3 := by rw [ctx.cp_len3 c hc] at hq; exact hq
    have hvp : ctx.varAtC c p ≠ v := by
      intro heq; have := (ctx.hasVar_iff c v).mpr ⟨p, hp3, heq⟩; rw [hno_c] at this; cases this
    have hvq : ctx.varAtC c q ≠ v := by
      intro heq; have := (ctx.hasVar_iff c v).mpr ⟨q, hq3, heq⟩; rw [hno_c] at this; cases this
    refine ⟨p, hp, q, hq, ?_⟩
    have h1 : A' ((ctx.Cp.getD c []).getD p 0 / 2) = A ((ctx.Cp.getD c []).getD p 0 / 2) := by
      dsimp [A']; dsimp [varAtC] at hvp; rw [if_neg hvp]
    have h2 : A' ((ctx.Cp.getD c []).getD q 0 / 2) = A ((ctx.Cp.getD c []).getD q 0 / 2) := by
      dsimp [A']; dsimp [varAtC] at hvq; rw [if_neg hvq]
    rw [h1, h2]; exact hne

theorem not_all_only (ctx : FoldCtx) (v d : Nat) (hv : v < ctx.L) (hd : d < 34)
    (honly : ∀ c < ctx.L, ctx.hasVar c v = true → ctx.φ c = d)
    (hall : ∀ c < ctx.L, ctx.φ c = d → ctx.hasVar c v = true) : False := by
  have ⟨hψlt, hφψ⟩ := ctx.hψ_spec d hd
  have hvψ := hall (ctx.ψ d) hψlt hφψ
  obtain ⟨p0, hp0, heq0⟩ := (ctx.hasVar_iff (ctx.ψ d) v).mp hvψ
  let p1 : Nat := if p0 = 0 then 1 else 0
  have hp1 : p1 < 3 := by dsimp [p1]; split <;> omega
  have hp1_ne : p1 ≠ p0 := by dsimp [p1]; split <;> omega
  let mask := missMasks.getD d 0
  let target : Bool :=
    !(mask.testBit ((clList.getD d []).getD p1 0 / 2) != ((clList.getD d []).getD p1 0 % 2 == 1)) !=
      ((clList.getD d []).getD p0 0 % 2 == 1)
  apply ctx.pullback_unsat (fun w => if w = v then target else mask.testBit (ctx.f w / 2))
  intro c hc d' hd' hmap
  have hφeq : ctx.φ c = d' := cl_dist _ _ (ctx.hφ_spec c hc).1 hd' ((ctx.hφ_spec c hc).2.symm.trans hmap)
  by_cases hdd : d' = d
  · rw [hdd] at hφeq ⊢
    have hvc : ctx.hasVar c v = true := hall c hc hφeq
    obtain ⟨pc, hpc, heqc⟩ := (ctx.hasVar_iff c v).mp hvc
    have hpc_eq : pc = p0 := by
      have hf1 := ctx.varAtC_f c pc hc hpc
      have hf2 := ctx.varAtC_f (ctx.ψ d) p0 hψlt hp0
      rw [hφeq, heqc] at hf1; rw [hφψ, heq0] at hf2
      exact cl_var_distinct d pc p0 hd hpc hp0 (hf1.symm.trans hf2)
    subst hpc_eq
    have hv1_ne : ctx.varAtC c p1 ≠ v := by
      intro h; exact hp1_ne (ctx.varAtC_distinct c p1 pc hc hp1 hpc (h.trans heqc.symm))
    unfold clauseSatFn; rw [List.any_eq_true]
    refine ⟨pc, List.mem_range.mpr (by rw [cl_len3 d hd]; exact hpc), ?_⟩
    rw [List.any_eq_true]
    refine ⟨p1, List.mem_range.mpr (by rw [cl_len3 d hd]; exact hp1), bne_iff_ne.mpr ?_⟩
    have h1 : (if (ctx.Cp.getD c []).getD pc 0 / 2 = v then target else mask.testBit (ctx.f ((ctx.Cp.getD c []).getD pc 0 / 2) / 2)) = target := by
      dsimp [varAtC] at heqc; rw [if_pos heqc]
    have h2 : (if (ctx.Cp.getD c []).getD p1 0 / 2 = v then target else mask.testBit (ctx.f ((ctx.Cp.getD c []).getD p1 0 / 2) / 2)) =
        mask.testBit ((clList.getD d []).getD p1 0 / 2) := by
      dsimp [varAtC] at hv1_ne; simp only [hv1_ne, ↓reduceIte]
      have hf := ctx.varAtC_f c p1 hc hp1; rw [hφeq] at hf; dsimp [varAtC] at hf; rw [hf]
    dsimp only; rw [h1, h2]
    dsimp [target]
    cases (mask.testBit ((clList.getD d []).getD p1 0 / 2) != ((clList.getD d []).getD p1 0 % 2 == 1)) <;>
    cases ((clList.getD d []).getD pc 0 % 2 == 1) <;> decide
  · have hno_c : ctx.hasVar c v = false := by
      cases hb : ctx.hasVar c v
      · rfl
      · exact absurd (hφeq.symm.trans (honly c hc hb)) hdd
    have hm := h_miss; unfold checkMiss at hm; rw [List.all_eq_true] at hm
    have h1 := hm d (List.mem_range.mpr (by simpa [clList] using hd))
    rw [List.all_eq_true] at h1
    have h2 := h1 d' (List.mem_range.mpr (by simpa [clList] using hd'))
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    have h3 : clauseSatFn (fun p => litEval (fun u => mask.testBit u) ((clList.getD d' []).getD p 0))
        (clList.getD d' []).length = true := by
      rcases h2 with h2 | h2
      · exact absurd h2 hdd
      · exact h2
    obtain ⟨p, hp, q, hq, hne_b⟩ := clauseSatFn_spec _ _ h3
    have hp3 : p < 3 := by rw [cl_len3 d' hd'] at hp; exact hp
    have hq3 : q < 3 := by rw [cl_len3 d' hd'] at hq; exact hq
    have hvp : ctx.varAtC c p ≠ v := by
      intro h; have := (ctx.hasVar_iff c v).mpr ⟨p, hp3, h⟩; rw [hno_c] at this; cases this
    have hvq : ctx.varAtC c q ≠ v := by
      intro h; have := (ctx.hasVar_iff c v).mpr ⟨q, hq3, h⟩; rw [hno_c] at this; cases this
    unfold clauseSatFn; rw [List.any_eq_true]
    refine ⟨p, List.mem_range.mpr hp, ?_⟩
    rw [List.any_eq_true]
    refine ⟨q, List.mem_range.mpr hq, bne_iff_ne.mpr ?_⟩
    have hfp := ctx.varAtC_f c p hc hp3; rw [hφeq] at hfp
    have hfq := ctx.varAtC_f c q hc hq3; rw [hφeq] at hfq
    dsimp [varAtC] at hvp hvq hfp hfq ⊢
    simp only [hvp, hvq, ↓reduceIte, hfp, hfq]
    exact hne_b

theorem at_most_one_only (ctx : FoldCtx) (d c0 c1 c2 : Nat) (hd : d < 34)
    (hc0 : c0 < ctx.L) (hc1 : c1 < ctx.L) (hc2 : c2 < ctx.L)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (hφ0 : ctx.φ c0 = d) (hφ1 : ctx.φ c1 = d) (hφ2 : ctx.φ c2 = d)
    (hcov : ∀ c < ctx.L, ctx.φ c = d → c = c0 ∨ c = c1 ∨ c = c2)
    (v0 v1 : Nat) (hv0 : v0 < ctx.L) (hv1 : v1 < ctx.L)
    (ho0 : ∀ c < ctx.L, ctx.hasVar c v0 = true → ctx.φ c = d)
    (ho1 : ∀ c < ctx.L, ctx.hasVar c v1 = true → ctx.φ c = d) : v0 = v1 := by
  apply Classical.byContradiction; intro hvne

  have hhit2 : ∀ v < ctx.L, (∀ c < ctx.L, ctx.hasVar c v = true → ctx.φ c = d) →
      (ctx.hasVar c0 v = true ∧ ctx.hasVar c1 v = true) ∨
      (ctx.hasVar c0 v = true ∧ ctx.hasVar c2 v = true) ∨
      (ctx.hasVar c1 v = true ∧ ctx.hasVar c2 v = true) := by
    intro v hv ho
    obtain ⟨a, ha, b, hb, hab, hva, hvb⟩ := ctx.deg_ge_two v hv
    have ha' := hcov a ha (ho a ha hva)
    have hb' := hcov b hb (ho b hb hvb)
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨hva, hvb⟩
    · exact Or.inr (Or.inl ⟨hva, hvb⟩)
    · exact Or.inl ⟨hvb, hva⟩
    · exact absurd rfl hab
    · exact Or.inr (Or.inr ⟨hva, hvb⟩)
    · exact Or.inr (Or.inl ⟨hvb, hva⟩)
    · exact Or.inr (Or.inr ⟨hvb, hva⟩)
    · exact absurd rfl hab
  have h2_0 := hhit2 v0 hv0 ho0
  have h2_1 := hhit2 v1 hv1 ho1

  have hpos_of : ∀ v < ctx.L, (∀ c < ctx.L, ctx.hasVar c v = true → ctx.φ c = d) →
      ∃ p < 3, ∀ c < ctx.L, ctx.hasVar c v = true → ctx.varAtC c p = v := by
    intro v hv ho
    obtain ⟨a, ha, b, _, _, hva, _⟩ := ctx.deg_ge_two v hv
    obtain ⟨p, hp, heqp⟩ := (ctx.hasVar_iff a v).mp hva
    refine ⟨p, hp, fun c hc hvc => ?_⟩
    obtain ⟨pc, hpc, heqc⟩ := (ctx.hasVar_iff c v).mp hvc
    have hpeq : pc = p := by
      have hf1 := ctx.varAtC_f c pc hc hpc
      have hf2 := ctx.varAtC_f a p ha hp
      rw [ho c hc hvc, heqc] at hf1; rw [ho a ha hva, heqp] at hf2
      exact cl_var_distinct d pc p hd hpc hp (hf1.symm.trans hf2)
    rw [← hpeq]; exact heqc
  obtain ⟨p0, hp0, hpos0⟩ := hpos_of v0 hv0 ho0
  obtain ⟨p1, hp1, hpos1⟩ := hpos_of v1 hv1 ho1

  have hp_ne : p0 ≠ p1 := by
    intro hpeq; subst hpeq

    have hboth : ∃ c < ctx.L, ctx.hasVar c v0 = true ∧ ctx.hasVar c v1 = true := by
      rcases h2_0 with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;>
      rcases h2_1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
      · exact ⟨c0, hc0, h0a, h1a⟩
      · exact ⟨c0, hc0, h0a, h1a⟩
      · exact ⟨c1, hc1, h0b, h1a⟩
      · exact ⟨c0, hc0, h0a, h1a⟩
      · exact ⟨c0, hc0, h0a, h1a⟩
      · exact ⟨c2, hc2, h0b, h1b⟩
      · exact ⟨c1, hc1, h0a, h1b⟩
      · exact ⟨c2, hc2, h0b, h1b⟩
      · exact ⟨c1, hc1, h0a, h1a⟩
    obtain ⟨c, hc, hvc0, hvc1⟩ := hboth
    exact hvne ((hpos0 c hc hvc0).symm.trans (hpos1 c hc hvc1))

  by_cases hall : (ctx.hasVar c0 v0 = true ∨ ctx.hasVar c0 v1 = true) ∧
                  (ctx.hasVar c1 v0 = true ∨ ctx.hasVar c1 v1 = true) ∧
                  (ctx.hasVar c2 v0 = true ∨ ctx.hasVar c2 v1 = true)
  ·
    let p2 : Nat := 3 - p0 - p1
    have hp2 : p2 < 3 := by omega
    have hp2_0 : p2 ≠ p0 := by omega
    have hp2_1 : p2 ≠ p1 := by omega
    let mask := missMasks.getD d 0
    let b2 : Bool := mask.testBit ((clList.getD d []).getD p2 0 / 2) != ((clList.getD d []).getD p2 0 % 2 == 1)
    let t0 : Bool := (!b2) != ((clList.getD d []).getD p0 0 % 2 == 1)
    let t1 : Bool := (!b2) != ((clList.getD d []).getD p1 0 % 2 == 1)
    apply ctx.pullback_unsat (fun w => if w = v0 then t0 else if w = v1 then t1 else mask.testBit (ctx.f w / 2))
    intro c hc d' hd' hmap
    have hφeq : ctx.φ c = d' := cl_dist _ _ (ctx.hφ_spec c hc).1 hd' ((ctx.hφ_spec c hc).2.symm.trans hmap)
    by_cases hdd : d' = d
    · rw [hdd] at hφeq ⊢
      have hmem3 := hcov c hc hφeq
      have hhit : ctx.hasVar c v0 = true ∨ ctx.hasVar c v1 = true := by
        rcases hmem3 with rfl | rfl | rfl
        · exact hall.1
        · exact hall.2.1
        · exact hall.2.2
      have hv2_ne0 : ctx.varAtC c p2 ≠ v0 := by
        intro h
        have hvc := (ctx.hasVar_iff c v0).mpr ⟨p2, hp2, h⟩
        exact hp2_0 (ctx.varAtC_distinct c p2 p0 hc hp2 hp0 (h.trans (hpos0 c hc hvc).symm))
      have hv2_ne1 : ctx.varAtC c p2 ≠ v1 := by
        intro h
        have hvc := (ctx.hasVar_iff c v1).mpr ⟨p2, hp2, h⟩
        exact hp2_1 (ctx.varAtC_distinct c p2 p1 hc hp2 hp1 (h.trans (hpos1 c hc hvc).symm))
      have hfp2 := ctx.varAtC_f c p2 hc hp2; rw [hφeq] at hfp2
      rcases hhit with hvc0 | hvc1
      · have heqc := hpos0 c hc hvc0
        unfold clauseSatFn; rw [List.any_eq_true]
        refine ⟨p0, List.mem_range.mpr (by rw [cl_len3 d hd]; exact hp0), ?_⟩
        rw [List.any_eq_true]
        refine ⟨p2, List.mem_range.mpr (by rw [cl_len3 d hd]; exact hp2), bne_iff_ne.mpr ?_⟩
        dsimp [varAtC] at heqc hv2_ne0 hv2_ne1 hfp2 ⊢
        simp only [heqc, hv2_ne0, hv2_ne1, ↓reduceIte, hfp2]
        dsimp [t0, b2]
        cases (mask.testBit ((clList.getD d []).getD p2 0 / 2) != ((clList.getD d []).getD p2 0 % 2 == 1)) <;>
        cases ((clList.getD d []).getD p0 0 % 2 == 1) <;> decide
      · have heqc := hpos1 c hc hvc1
        unfold clauseSatFn; rw [List.any_eq_true]
        refine ⟨p1, List.mem_range.mpr (by rw [cl_len3 d hd]; exact hp1), ?_⟩
        rw [List.any_eq_true]
        refine ⟨p2, List.mem_range.mpr (by rw [cl_len3 d hd]; exact hp2), bne_iff_ne.mpr ?_⟩
        dsimp [varAtC] at heqc hv2_ne0 hv2_ne1 hfp2 ⊢
        have hv10 : v1 ≠ v0 := Ne.symm hvne
        simp only [heqc, hv10, hv2_ne0, hv2_ne1, ↓reduceIte, hfp2]
        dsimp [t1, b2]
        cases (mask.testBit ((clList.getD d []).getD p2 0 / 2) != ((clList.getD d []).getD p2 0 % 2 == 1)) <;>
        cases ((clList.getD d []).getD p1 0 % 2 == 1) <;> decide
    · have hno0 : ctx.hasVar c v0 = false := by
        cases hb : ctx.hasVar c v0
        · rfl
        · exact absurd (hφeq.symm.trans (ho0 c hc hb)) hdd
      have hno1 : ctx.hasVar c v1 = false := by
        cases hb : ctx.hasVar c v1
        · rfl
        · exact absurd (hφeq.symm.trans (ho1 c hc hb)) hdd
      have hm := h_miss; unfold checkMiss at hm; rw [List.all_eq_true] at hm
      have h1 := hm d (List.mem_range.mpr (by simpa [clList] using hd))
      rw [List.all_eq_true] at h1
      have h2 := h1 d' (List.mem_range.mpr (by simpa [clList] using hd'))
      simp only [Bool.or_eq_true, beq_iff_eq] at h2
      have h3 : clauseSatFn (fun p => litEval (fun u => mask.testBit u) ((clList.getD d' []).getD p 0))
          (clList.getD d' []).length = true := by
        rcases h2 with h2 | h2
        · exact absurd h2 hdd
        · exact h2
      obtain ⟨p, hp, q, hq, hne_b⟩ := clauseSatFn_spec _ _ h3
      have hp3 : p < 3 := by rw [cl_len3 d' hd'] at hp; exact hp
      have hq3 : q < 3 := by rw [cl_len3 d' hd'] at hq; exact hq
      have hvp0 : ctx.varAtC c p ≠ v0 := fun h => by have := (ctx.hasVar_iff c v0).mpr ⟨p, hp3, h⟩; rw [hno0] at this; cases this
      have hvp1 : ctx.varAtC c p ≠ v1 := fun h => by have := (ctx.hasVar_iff c v1).mpr ⟨p, hp3, h⟩; rw [hno1] at this; cases this
      have hvq0 : ctx.varAtC c q ≠ v0 := fun h => by have := (ctx.hasVar_iff c v0).mpr ⟨q, hq3, h⟩; rw [hno0] at this; cases this
      have hvq1 : ctx.varAtC c q ≠ v1 := fun h => by have := (ctx.hasVar_iff c v1).mpr ⟨q, hq3, h⟩; rw [hno1] at this; cases this
      unfold clauseSatFn; rw [List.any_eq_true]
      refine ⟨p, List.mem_range.mpr hp, ?_⟩
      rw [List.any_eq_true]
      refine ⟨q, List.mem_range.mpr hq, bne_iff_ne.mpr ?_⟩
      have hfp := ctx.varAtC_f c p hc hp3; rw [hφeq] at hfp
      have hfq := ctx.varAtC_f c q hc hq3; rw [hφeq] at hfq
      dsimp [varAtC] at hvp0 hvp1 hvq0 hvq1 hfp hfq ⊢
      simp only [hvp0, hvp1, hvq0, hvq1, ↓reduceIte, hfp, hfq]
      exact hne_b
  ·
    have hsame2 : ∃ ca < ctx.L, ∃ cb < ctx.L, ca ≠ cb ∧ ctx.φ ca = d ∧ ctx.φ cb = d ∧
        ctx.hasVar ca v0 = true ∧ ctx.hasVar ca v1 = true ∧
        ctx.hasVar cb v0 = true ∧ ctx.hasVar cb v1 = true ∧
        (∀ c < ctx.L, c ≠ ca → c ≠ cb → ctx.hasVar c v0 = false ∧ ctx.hasVar c v1 = false) := by
      have hmiss_one : (ctx.hasVar c0 v0 = false ∧ ctx.hasVar c0 v1 = false) ∨
                       (ctx.hasVar c1 v0 = false ∧ ctx.hasVar c1 v1 = false) ∨
                       (ctx.hasVar c2 v0 = false ∧ ctx.hasVar c2 v1 = false) := by
        cases h00 : ctx.hasVar c0 v0 <;> cases h01' : ctx.hasVar c0 v1 <;>
        cases h10 : ctx.hasVar c1 v0 <;> cases h11' : ctx.hasVar c1 v1 <;>
        cases h20 : ctx.hasVar c2 v0 <;> cases h21' : ctx.hasVar c2 v1
        all_goals first | (left; exact ⟨rfl, rfl⟩) | (right; left; exact ⟨rfl, rfl⟩) | (right; right; exact ⟨rfl, rfl⟩) |
          (exfalso; exact hall ⟨by simp [h00, h01'], by simp [h10, h11'], by simp [h20, h21']⟩)
      rcases hmiss_one with ⟨hm0, hm1⟩ | ⟨hm0, hm1⟩ | ⟨hm0, hm1⟩
      · refine ⟨c1, hc1, c2, hc2, h12, hφ1, hφ2, ?_, ?_, ?_, ?_, ?_⟩
        · rcases h2_0 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · rw [hm0] at h; cases h
          · rw [hm0] at h; cases h
          · exact h
        · rcases h2_1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · rw [hm1] at h; cases h
          · rw [hm1] at h; cases h
          · exact h
        · rcases h2_0 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · rw [hm0] at h; cases h
          · rw [hm0] at h; cases h
          · exact h
        · rcases h2_1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · rw [hm1] at h; cases h
          · rw [hm1] at h; cases h
          · exact h
        · intro c hc hne1 hne2
          constructor
          · cases hb : ctx.hasVar c v0
            · rfl
            · rcases hcov c hc (ho0 c hc hb) with rfl | rfl | rfl
              · rw [hm0] at hb; cases hb
              · exact absurd rfl hne1
              · exact absurd rfl hne2
          · cases hb : ctx.hasVar c v1
            · rfl
            · rcases hcov c hc (ho1 c hc hb) with rfl | rfl | rfl
              · rw [hm1] at hb; cases hb
              · exact absurd rfl hne1
              · exact absurd rfl hne2
      · refine ⟨c0, hc0, c2, hc2, h02, hφ0, hφ2, ?_, ?_, ?_, ?_, ?_⟩
        · rcases h2_0 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · rw [hm0] at h; cases h
          · exact h
          · rw [hm0] at h; cases h
        · rcases h2_1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · rw [hm1] at h; cases h
          · exact h
          · rw [hm1] at h; cases h
        · rcases h2_0 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · rw [hm0] at h; cases h
          · exact h
          · rw [hm0] at h; cases h
        · rcases h2_1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · rw [hm1] at h; cases h
          · exact h
          · rw [hm1] at h; cases h
        · intro c hc hne0 hne2
          constructor
          · cases hb : ctx.hasVar c v0
            · rfl
            · rcases hcov c hc (ho0 c hc hb) with rfl | rfl | rfl
              · exact absurd rfl hne0
              · rw [hm0] at hb; cases hb
              · exact absurd rfl hne2
          · cases hb : ctx.hasVar c v1
            · rfl
            · rcases hcov c hc (ho1 c hc hb) with rfl | rfl | rfl
              · exact absurd rfl hne0
              · rw [hm1] at hb; cases hb
              · exact absurd rfl hne2
      · refine ⟨c0, hc0, c1, hc1, h01, hφ0, hφ1, ?_, ?_, ?_, ?_, ?_⟩
        · rcases h2_0 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · rw [hm0] at h; cases h
          · rw [hm0] at h; cases h
        · rcases h2_1 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · rw [hm1] at h; cases h
          · rw [hm1] at h; cases h
        · rcases h2_0 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · rw [hm0] at h; cases h
          · rw [hm0] at h; cases h
        · rcases h2_1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · rw [hm1] at h; cases h
          · rw [hm1] at h; cases h
        · intro c hc hne0 hne1
          constructor
          · cases hb : ctx.hasVar c v0
            · rfl
            · rcases hcov c hc (ho0 c hc hb) with rfl | rfl | rfl
              · exact absurd rfl hne0
              · exact absurd rfl hne1
              · rw [hm0] at hb; cases hb
          · cases hb : ctx.hasVar c v1
            · rfl
            · rcases hcov c hc (ho1 c hc hb) with rfl | rfl | rfl
              · exact absurd rfl hne0
              · exact absurd rfl hne1
              · rw [hm1] at hb; cases hb
    obtain ⟨ca, hca, cb, hcb, hcab, hφa, hφb, hva0, hva1, hvb0, hvb1, hout⟩ := hsame2
    obtain ⟨A, hA⟩ := ctx.hmin ca hca

    let t0 : Bool := !(ctx.f v0 % 2 == 1) != ((clList.getD d []).getD p0 0 % 2 == 1)
    let t1 : Bool := (ctx.f v1 % 2 == 1) != ((clList.getD d []).getD p1 0 % 2 == 1)
    let A' : Nat → Bool := fun w => if w = v0 then t0 else if w = v1 then t1 else A w
    have hsat_ab : ∀ c < ctx.L, ctx.φ c = d → ctx.hasVar c v0 = true → ctx.hasVar c v1 = true →
        ∃ p < (ctx.Cp.getD c []).length, ∃ q < (ctx.Cp.getD c []).length,
          (A' ((ctx.Cp.getD c []).getD p 0 / 2) != ((ctx.Cp.getD c []).getD p 0 % 2 == 1)) ≠
          (A' ((ctx.Cp.getD c []).getD q 0 / 2) != ((ctx.Cp.getD c []).getD q 0 % 2 == 1)) := by
      intro c hc hφc hvc0 hvc1
      have h0eq := hpos0 c hc hvc0
      have h1eq := hpos1 c hc hvc1
      have hmap := (ctx.hφ_spec c hc).2; rw [hφc] at hmap
      have hp0_img := list_map_getD_eq (imgFn ctx.f) (ctx.Cp.getD c []) (clList.getD d []) hmap p0 (by rw [cl_len3 d hd]; exact hp0)
      have hp1_img := list_map_getD_eq (imgFn ctx.f) (ctx.Cp.getD c []) (clList.getD d []) hmap p1 (by rw [cl_len3 d hd]; exact hp1)
      refine ⟨p0, by rw [ctx.cp_len3 c hc]; exact hp0, p1, by rw [ctx.cp_len3 c hc]; exact hp1, ?_⟩
      dsimp [varAtC] at h0eq h1eq
      have hA0 : A' ((ctx.Cp.getD c []).getD p0 0 / 2) = t0 := by dsimp [A']; rw [if_pos h0eq]
      have hA1 : A' ((ctx.Cp.getD c []).getD p1 0 / 2) = t1 := by dsimp [A']; rw [if_neg (by rw [h1eq]; exact Ne.symm hvne), if_pos h1eq]
      rw [hA0, hA1]
      have hm0 : ((ctx.f v0 % 2 == 1) != ((ctx.Cp.getD c []).getD p0 0 % 2 == 1)) =
          ((clList.getD d []).getD p0 0 % 2 == 1) := by
        rw [mod2_xor, ← h0eq, ← hp0_img]; simp [imgFn]
      have hm1 : ((ctx.f v1 % 2 == 1) != ((ctx.Cp.getD c []).getD p1 0 % 2 == 1)) =
          ((clList.getD d []).getD p1 0 % 2 == 1) := by
        rw [mod2_xor, ← h1eq, ← hp1_img]; simp [imgFn]
      dsimp [t0, t1]
      rw [← hm0, ← hm1]
      cases (ctx.f v0 % 2 == 1) <;> cases ((ctx.Cp.getD c []).getD p0 0 % 2 == 1) <;>
      cases (ctx.f v1 % 2 == 1) <;> cases ((ctx.Cp.getD c []).getD p1 0 % 2 == 1) <;> decide
    apply ctx.hbad
    refine ⟨A', fun c hc => ?_⟩
    by_cases hca' : c = ca
    · rw [hca']; exact hsat_ab ca hca hφa hva0 hva1
    · by_cases hcb' : c = cb
      · rw [hcb']; exact hsat_ab cb hcb hφb hvb0 hvb1
      · obtain ⟨p, hp, q, hq, hne⟩ := hA c hc hca'
        have ⟨hno0, hno1⟩ := hout c hc hca' hcb'
        have hp3 : p < 3 := by rw [ctx.cp_len3 c hc] at hp; exact hp
        have hq3 : q < 3 := by rw [ctx.cp_len3 c hc] at hq; exact hq
        have hvp0 : ctx.varAtC c p ≠ v0 := fun h => by have := (ctx.hasVar_iff c v0).mpr ⟨p, hp3, h⟩; rw [hno0] at this; cases this
        have hvp1 : ctx.varAtC c p ≠ v1 := fun h => by have := (ctx.hasVar_iff c v1).mpr ⟨p, hp3, h⟩; rw [hno1] at this; cases this
        have hvq0 : ctx.varAtC c q ≠ v0 := fun h => by have := (ctx.hasVar_iff c v0).mpr ⟨q, hq3, h⟩; rw [hno0] at this; cases this
        have hvq1 : ctx.varAtC c q ≠ v1 := fun h => by have := (ctx.hasVar_iff c v1).mpr ⟨q, hq3, h⟩; rw [hno1] at this; cases this
        refine ⟨p, hp, q, hq, ?_⟩
        dsimp [varAtC] at hvp0 hvp1 hvq0 hvq1
        dsimp [A']; simp only [hvp0, hvp1, hvq0, hvq1, ↓reduceIte]; exact hne

theorem no_iso_pair (ctx : FoldCtx) (c1 c2 v0 v1 v2 : Nat)
    (hc1 : c1 < ctx.L) (hc2 : c2 < ctx.L) (hne : c1 ≠ c2)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
    (ha0 : ctx.varAtC c1 0 = v0) (ha1 : ctx.varAtC c1 1 = v1) (ha2 : ctx.varAtC c1 2 = v2)
    (hb0 : ctx.varAtC c2 0 = v0) (hb1 : ctx.varAtC c2 1 = v1) (hb2 : ctx.varAtC c2 2 = v2)
    (hout : ∀ c < ctx.L, c ≠ c1 → c ≠ c2 →
      ctx.hasVar c v0 = false ∧ ctx.hasVar c v1 = false ∧ ctx.hasVar c v2 = false) : False := by
  obtain ⟨A, hA⟩ := ctx.hmin c1 hc1
  let a0 := (ctx.Cp.getD c1 []).getD 0 0 % 2 == 1
  let a1 := (ctx.Cp.getD c1 []).getD 1 0 % 2 == 1
  let a2 := (ctx.Cp.getD c1 []).getD 2 0 % 2 == 1
  let b0 := (ctx.Cp.getD c2 []).getD 0 0 % 2 == 1
  let b1 := (ctx.Cp.getD c2 []).getD 1 0 % 2 == 1
  let b2 := (ctx.Cp.getD c2 []).getD 2 0 % 2 == 1
  obtain ⟨x0, x1, x2, hsat1, hsat2⟩ := nae2_sat a0 a1 a2 b0 b1 b2
  let A' : Nat → Bool := fun w => if w = v0 then x0 else if w = v1 then x1 else if w = v2 then x2 else A w
  apply ctx.hbad
  refine ⟨A', fun c hc => ?_⟩
  by_cases h1 : c = c1
  · subst c
    have hfn := clauseSat3_to_fn (fun p => A' ((ctx.Cp.getD c1 []).getD p 0 / 2) != ((ctx.Cp.getD c1 []).getD p 0 % 2 == 1))
      (by
        dsimp [varAtC] at ha0 ha1 ha2
        dsimp [A', a0, a1, a2] at hsat1 ⊢
        simp only [ha0, ha1, ha2, Ne.symm h01, Ne.symm h02, Ne.symm h12, ↓reduceIte]
        exact hsat1)
    obtain ⟨p, hp, q, hq, hneq⟩ := clauseSatFn_spec _ _ hfn
    exact ⟨p, by rw [ctx.cp_len3 c1 hc1]; exact hp, q, by rw [ctx.cp_len3 c1 hc1]; exact hq, hneq⟩
  · by_cases h2 : c = c2
    · subst c
      have hfn := clauseSat3_to_fn (fun p => A' ((ctx.Cp.getD c2 []).getD p 0 / 2) != ((ctx.Cp.getD c2 []).getD p 0 % 2 == 1))
        (by
          dsimp [varAtC] at hb0 hb1 hb2
          dsimp [A', b0, b1, b2] at hsat2 ⊢
          simp only [hb0, hb1, hb2, Ne.symm h01, Ne.symm h02, Ne.symm h12, ↓reduceIte]
          exact hsat2)
      obtain ⟨p, hp, q, hq, hneq⟩ := clauseSatFn_spec _ _ hfn
      exact ⟨p, by rw [ctx.cp_len3 c2 hc2]; exact hp, q, by rw [ctx.cp_len3 c2 hc2]; exact hq, hneq⟩
    · obtain ⟨p, hp, q, hq, hneq⟩ := hA c hc h1
      have ⟨hno0, hno1, hno2⟩ := hout c hc h1 h2
      have hp3 : p < 3 := by rw [ctx.cp_len3 c hc] at hp; exact hp
      have hq3 : q < 3 := by rw [ctx.cp_len3 c hc] at hq; exact hq
      have hvp0 : ctx.varAtC c p ≠ v0 := fun h => by have := (ctx.hasVar_iff c v0).mpr ⟨p, hp3, h⟩; rw [hno0] at this; cases this
      have hvp1 : ctx.varAtC c p ≠ v1 := fun h => by have := (ctx.hasVar_iff c v1).mpr ⟨p, hp3, h⟩; rw [hno1] at this; cases this
      have hvp2 : ctx.varAtC c p ≠ v2 := fun h => by have := (ctx.hasVar_iff c v2).mpr ⟨p, hp3, h⟩; rw [hno2] at this; cases this
      have hvq0 : ctx.varAtC c q ≠ v0 := fun h => by have := (ctx.hasVar_iff c v0).mpr ⟨q, hq3, h⟩; rw [hno0] at this; cases this
      have hvq1 : ctx.varAtC c q ≠ v1 := fun h => by have := (ctx.hasVar_iff c v1).mpr ⟨q, hq3, h⟩; rw [hno1] at this; cases this
      have hvq2 : ctx.varAtC c q ≠ v2 := fun h => by have := (ctx.hasVar_iff c v2).mpr ⟨q, hq3, h⟩; rw [hno2] at this; cases this
      refine ⟨p, hp, q, hq, ?_⟩
      dsimp [varAtC] at hvp0 hvp1 hvp2 hvq0 hvq1 hvq2
      dsimp [A']; simp only [hvp0, hvp1, hvp2, hvq0, hvq1, hvq2, ↓reduceIte]; exact hneq

end FoldCtx

namespace FoldCtx

theorem cnt_pos (ctx : FoldCtx) (d : Nat) (hd : d < 34) : 1 ≤ ctx.cnt d := by
  obtain ⟨c, hc, hφc⟩ := ctx.hit_all d hd
  have hmem : c ∈ (List.range ctx.L).filter (fun c => ctx.φ c == d) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hc, beq_iff_eq.mpr hφc⟩
  dsimp [cnt]
  cases hf : (List.range ctx.L).filter (fun c => ctx.φ c == d) with
  | nil => rw [hf] at hmem; cases hmem
  | cons _ _ => simp

theorem uniq_pre (ctx : FoldCtx) (c : Nat) (hc : c < ctx.L) (hnd : ctx.isDup (ctx.φ c) = false) :
    c = ctx.ψ (ctx.φ c) := by
  have hφlt := (ctx.hφ_spec c hc).1
  have ⟨hψlt, hφψ⟩ := ctx.hψ_spec (ctx.φ c) hφlt
  apply Classical.byContradiction
  intro hne
  have h1 : c ∈ (List.range ctx.L).filter (fun x => ctx.φ x == ctx.φ c) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hc, beq_self_eq_true _⟩
  have h2 : ctx.ψ (ctx.φ c) ∈ (List.range ctx.L).filter (fun x => ctx.φ x == ctx.φ c) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hψlt, beq_iff_eq.mpr hφψ⟩
  have hgt1 : 1 < ctx.cnt (ctx.φ c) := by
    dsimp [cnt]
    cases hf : (List.range ctx.L).filter (fun x => ctx.φ x == ctx.φ c) with
    | nil => rw [hf] at h1; cases h1
    | cons a t =>
      cases t with
      | nil =>
        rw [hf] at h1 h2; simp at h1 h2
        exact absurd (h1.trans h2.symm) hne
      | cons _ _ => simp
  have : ctx.isDup (ctx.φ c) = true := decide_eq_true hgt1
  rw [hnd] at this; cases this

theorem dup_summary (ctx : FoldCtx) :
    ctx.dupPre.length = (ctx.dupClauses.map ctx.cnt).sum ∧
    ctx.dupPre.length + ctx.uniqClauses.length = ctx.L ∧
    ctx.dupClauses.length + ctx.uniqClauses.length = 34 ∧
    2 * ctx.dupClauses.length ≤ ctx.dupPre.length := by
  have hdup_nd : ctx.dupClauses.Nodup := List.nodup_range.filter _
  have huniq_nd : ctx.uniqClauses.Nodup := List.nodup_range.filter _
  have hdup_sum : ctx.dupPre.length = (ctx.dupClauses.map ctx.cnt).sum := by
    have h1 := sum_fibers 34 ctx.L ctx.φ ctx.dupClauses hdup_nd
    have hfilt : (List.range ctx.L).filter (fun c => ctx.dupClauses.contains (ctx.φ c)) = ctx.dupPre := by
      apply List.filter_congr
      intro c hc
      have hlt := (ctx.hφ_spec c (List.mem_range.mp hc)).1
      cases hd : ctx.isDup (ctx.φ c)
      · cases hc2 : ctx.dupClauses.contains (ctx.φ c)
        · rfl
        · exfalso
          rw [List.contains_iff_exists_mem_beq] at hc2
          obtain ⟨x, hx, hxe⟩ := hc2
          have hxd := (List.mem_filter.mp hx).2
          rw [← beq_iff_eq.mp hxe, hd] at hxd; cases hxd
      · rw [List.contains_iff_exists_mem_beq]
        exact ⟨ctx.φ c, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hd⟩, beq_self_eq_true _⟩
    rw [← hfilt]; exact h1
  have huniq_sum : ((List.range ctx.L).filter (fun c => !ctx.isDup (ctx.φ c))).length = ctx.uniqClauses.length := by
    have h1 := sum_fibers 34 ctx.L ctx.φ ctx.uniqClauses huniq_nd
    have hfilt : (List.range ctx.L).filter (fun c => ctx.uniqClauses.contains (ctx.φ c)) =
        (List.range ctx.L).filter (fun c => !ctx.isDup (ctx.φ c)) := by
      apply List.filter_congr
      intro c hc
      have hlt := (ctx.hφ_spec c (List.mem_range.mp hc)).1
      cases hd : ctx.isDup (ctx.φ c)
      · simp only [Bool.not_false]
        rw [List.contains_iff_exists_mem_beq]
        exact ⟨ctx.φ c, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, by simp [hd]⟩, beq_self_eq_true _⟩
      · simp only [Bool.not_true]
        cases hc2 : ctx.uniqClauses.contains (ctx.φ c)
        · rfl
        · exfalso
          rw [List.contains_iff_exists_mem_beq] at hc2
          obtain ⟨x, hx, hxe⟩ := hc2
          have hxd := (List.mem_filter.mp hx).2
          rw [← beq_iff_eq.mp hxe, hd] at hxd; simp at hxd
    rw [← hfilt, h1]
    apply sum_eq_one
    intro d hd
    have hmem := List.mem_filter.mp hd
    have hpos := ctx.cnt_pos d (List.mem_range.mp hmem.1)
    have hnot : ¬ (1 < ctx.cnt d) := by
      intro hgt; have hdt : ctx.isDup d = true := decide_eq_true hgt; have h2 := hmem.2; rw [hdt] at h2; cases h2
    change ctx.cnt d = 1; omega
  have hL_sp : ctx.dupPre.length + ctx.uniqClauses.length = ctx.L := by
    rw [← huniq_sum]
    simpa [dupPre] using filter_len_add_not (fun c => ctx.isDup (ctx.φ c)) (List.range ctx.L)
  have hM_sp : ctx.dupClauses.length + ctx.uniqClauses.length = 34 := by
    simpa [dupClauses, uniqClauses] using filter_len_add_not ctx.isDup (List.range 34)
  have hge : 2 * ctx.dupClauses.length ≤ ctx.dupPre.length := by
    rw [hdup_sum]
    apply sum_ge_const ctx.cnt 2 ctx.dupClauses
    intro d hd
    have hgt : 1 < ctx.cnt d := of_decide_eq_true (List.mem_filter.mp hd).2
    omega
  exact ⟨hdup_sum, hL_sp, hM_sp, hge⟩

theorem sw0_kill_pat (ctx : FoldCtx) (u v0 : Nat) (hu : u < 31)
    (hu1 : u ≠ 1) (hu2 : u ≠ 2) (hu3 : u ≠ 3)
    (hv0 : v0 < ctx.L) (hfu : ctx.f v0 / 2 = u)
    (hclean : ∀ c < ctx.L, ctx.hasVar c v0 = true → ctx.isDup (ctx.φ c) = false)
    (hproper : ∃ dp ∈ occList.getD u [], ctx.varAtC (ctx.ψ dp.1) dp.2 ≠ v0) : False := by
  let ps := occList.getD u []
  let k := ps.length
  let varAt : Nat → Nat → Nat := fun d p => ctx.varAtC (ctx.ψ d) p
  let pat := buildPat varAt v0 ps 0
  have hpat_lt : pat < 1 <<< k := by simpa [pat, k] using buildPat_lt varAt v0 ps 0

  have hpat_ne0 : pat ≠ 0 := by
    obtain ⟨c0, hc0, p0, hp0, heq0⟩ := ctx.hsq.2 v0 hv0
    have hp0_3 : p0 < 3 := by rw [ctx.cp_len3 c0 hc0] at hp0; exact hp0
    have hv_c0 : ctx.hasVar c0 v0 = true := (ctx.hasVar_iff c0 v0).mpr ⟨p0, hp0_3, heq0⟩
    have hc0_eq : c0 = ctx.ψ (ctx.φ c0) := ctx.uniq_pre c0 hc0 (hclean c0 hc0 hv_c0)
    have hf0 := ctx.varAtC_f c0 p0 hc0 hp0_3
    dsimp [varAtC] at hf0; rw [heq0, hfu] at hf0
    have hmem : (ctx.φ c0, p0) ∈ ps := by
      have h := (occ_complete (ctx.φ c0) p0 (ctx.hφ_spec c0 hc0).1 hp0_3).2
      rw [← hf0] at h; exact h
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hbit : pat.testBit i = true := by
      dsimp [pat]; rw [testBit_buildPat0 varAt v0 ps i hi]
      have hgd : ps.getD i (0, 0) = (ctx.φ c0, p0) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact hget
      have h1 : ctx.varAtC (ctx.ψ (ctx.φ c0)) p0 = v0 := by rw [← hc0_eq]; exact heq0
      rw [hgd]; dsimp [varAt]; exact decide_eq_true h1
    intro h0; rw [h0, Nat.zero_testBit] at hbit; cases hbit

  have hpat_ne_full : pat ≠ (1 <<< k) - 1 := by
    obtain ⟨dp, hdp, hne⟩ := hproper
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hdp
    have hbit : pat.testBit i = false := by
      dsimp [pat]; rw [testBit_buildPat0 varAt v0 ps i hi]
      have hgd : ps.getD i (0, 0) = dp := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact hget
      rw [hgd]; dsimp [varAt]; exact decide_eq_false hne
    intro hfull
    have ht : ((1 <<< k) - 1).testBit i = true := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact testBit_two_pow_sub_one_lt hi
    rw [hfull, ht] at hbit; cases hbit

  have hsw := h_sw0; unfold checkSw0 at hsw
  have h1 := List.all_eq_true.mp hsw u (List.mem_range.mpr hu)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  have h2 : (sw0Table.getD u []).length = 1 <<< k ∧ checkSw0List u k ps 0 (sw0Table.getD u []) = true := by
    rcases h1 with ((h1 | h1) | h1) | h1
    · exact absurd h1 hu1
    · exact absurd h1 hu2
    · exact absurd h1 hu3
    · exact h1
  have h3 := checkSw0List_spec u k ps 0 (sw0Table.getD u []) h2.2 pat (by omega)
  simp only [Nat.zero_add] at h3
  have hsat : checkSingleClauses u pat ((sw0Table.getD u []).getD pat (0, false)).1
      ((sw0Table.getD u []).getD pat (0, false)).2 ps 0 clList = true := by
    rcases h3 with h3 | h3 | h3
    · exact absurd h3 hpat_ne0
    · exact absurd h3 hpat_ne_full
    · exact h3
  let mask := ((sw0Table.getD u []).getD pat (0, false)).1
  let b0 := ((sw0Table.getD u []).getD pat (0, false)).2
  apply ctx.pullback_unsat (fun w => if w = v0 then b0 else mask.testBit (ctx.f w / 2))
  intro c hc d hd hmap
  have hφeq : ctx.φ c = d := cl_dist _ _ (ctx.hφ_spec c hc).1 hd ((ctx.hφ_spec c hc).2.symm.trans hmap)
  have ⟨hcl3, hcs3⟩ := checkSingleClauses_spec u pat mask b0 ps 0 clList hsat d (by simpa [clList] using hd)
  simp only [Nat.zero_add] at hcs3
  rw [hcl3]
  apply clauseSat3_to_fn
  have hlit_eq : ∀ p < 3,
      ((if (ctx.Cp.getD c []).getD p 0 / 2 = v0 then b0 else mask.testBit (ctx.f ((ctx.Cp.getD c []).getD p 0 / 2) / 2)) !=
        ((clList.getD d []).getD p 0 % 2 == 1)) =
      evalLitSingle u pat mask b0 ps d p ((clList.getD d []).getD p 0) := by
    intro p hp
    have hfp := ctx.varAtC_f c p hc hp; rw [hφeq] at hfp
    dsimp [evalLitSingle, varAtC] at hfp ⊢
    by_cases hlu : (clList.getD d []).getD p 0 / 2 = u
    · simp only [hlu, beq_self_eq_true, ↓reduceIte]
      have hmem : (d, p) ∈ ps := by
        have h := (occ_complete d p hd hp).2; rw [hlu] at h; exact h
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      have hidx : ps.idxOf (d, p) = i := by
        rw [← hget]; exact idxOf_getD_eq ps i (occ_nodup u hu) hi
      have hgd : ps.getD i (0, 0) = (d, p) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact hget
      rw [hidx, testBit_buildPat0 varAt v0 ps i hi, hgd]
      dsimp [varAt]
      by_cases hveq : (ctx.Cp.getD c []).getD p 0 / 2 = v0
      · have hvc : ctx.hasVar c v0 = true := (ctx.hasVar_iff c v0).mpr ⟨p, hp, hveq⟩
        have hceq : c = ctx.ψ d := by rw [← hφeq]; exact ctx.uniq_pre c hc (hclean c hc hvc)
        have hvv : ctx.varAtC (ctx.ψ d) p = v0 := by rw [← hceq]; exact hveq
        rw [if_pos hveq, decide_eq_true hvv]; rfl
      · by_cases hvv : ctx.varAtC (ctx.ψ d) p = v0
        · exfalso
          have ⟨hψlt, hφψ⟩ := ctx.hψ_spec d hd
          have hvψ : ctx.hasVar (ctx.ψ d) v0 = true := (ctx.hasVar_iff (ctx.ψ d) v0).mpr ⟨p, hp, hvv⟩
          have hnd_d : ctx.isDup d = false := by rw [← hφψ]; exact hclean (ctx.ψ d) hψlt hvψ
          have hceq : c = ctx.ψ d := by rw [← hφeq]; exact ctx.uniq_pre c hc (by rw [hφeq]; exact hnd_d)
          rw [← hceq] at hvv; exact hveq hvv
        · rw [if_neg hveq, decide_eq_false hvv, hfp, hlu]; rfl
    · have hlu_f : ((clList.getD d []).getD p 0 / 2 == u) = false := beq_false_of_ne hlu
      have hv_ne : (ctx.Cp.getD c []).getD p 0 / 2 ≠ v0 := by
        intro h; rw [h, hfu] at hfp; exact hlu hfp.symm
      simp only [hlu_f, hv_ne, Bool.false_eq_true, ↓reduceIte, hfp]
  rw [hlit_eq 0 (by omega), hlit_eq 1 (by omega), hlit_eq 2 (by omega)]
  exact hcs3

theorem sw0_bound (ctx : FoldCtx) (u : Nat) (hu : u < 31)
    (hu1 : u ≠ 1) (hu2 : u ≠ 2) (hu3 : u ≠ 3)
    (hnd : ∀ d < 34, clHasVar d u = true → ctx.isDup d = false) :
    (ctx.pre u).length ≤ 1 := by
  apply Classical.byContradiction; intro hgt
  have hge2 : 2 ≤ (ctx.pre u).length := by omega
  cases hpre : ctx.pre u with
  | nil => rw [hpre] at hge2; simp at hge2
  | cons v0 rest =>
    cases rest with
    | nil => rw [hpre] at hge2; simp at hge2
    | cons v1 _ =>
      have hnd_pre : (ctx.pre u).Nodup := List.nodup_range.filter _
      rw [hpre] at hnd_pre
      have hv01 : v0 ≠ v1 := fun h => (List.nodup_cons.mp hnd_pre).1 (h ▸ List.mem_cons_self)
      have hv0_mem : v0 ∈ ctx.pre u := by rw [hpre]; exact List.mem_cons_self
      have hv1_mem : v1 ∈ ctx.pre u := by rw [hpre]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have hv0_lt : v0 < ctx.L := List.mem_range.mp (List.mem_filter.mp hv0_mem).1
      have hv1_lt : v1 < ctx.L := List.mem_range.mp (List.mem_filter.mp hv1_mem).1
      have hfu0 : ctx.f v0 / 2 = u := beq_iff_eq.mp (List.mem_filter.mp hv0_mem).2
      have hfu1 : ctx.f v1 / 2 = u := beq_iff_eq.mp (List.mem_filter.mp hv1_mem).2
      have hclean : ∀ c < ctx.L, ctx.hasVar c v0 = true → ctx.isDup (ctx.φ c) = false := by
        intro c hc hvc
        have hcl := ctx.hasVar_f c v0 hc hvc; rw [hfu0] at hcl
        exact hnd (ctx.φ c) (ctx.hφ_spec c hc).1 hcl

      obtain ⟨c1, hc1, p1, hp1, heq1⟩ := ctx.hsq.2 v1 hv1_lt
      have hp1_3 : p1 < 3 := by rw [ctx.cp_len3 c1 hc1] at hp1; exact hp1
      have hvc1 : ctx.hasVar c1 v1 = true := (ctx.hasVar_iff c1 v1).mpr ⟨p1, hp1_3, heq1⟩
      have hcl1 := ctx.hasVar_f c1 v1 hc1 hvc1; rw [hfu1] at hcl1
      have hc1_eq : c1 = ctx.ψ (ctx.φ c1) := ctx.uniq_pre c1 hc1 (hnd (ctx.φ c1) (ctx.hφ_spec c1 hc1).1 hcl1)
      have hf1 := ctx.varAtC_f c1 p1 hc1 hp1_3; dsimp [varAtC] at hf1; rw [heq1, hfu1] at hf1
      have hdp_mem : (ctx.φ c1, p1) ∈ occList.getD u [] := by
        have h := (occ_complete (ctx.φ c1) p1 (ctx.hφ_spec c1 hc1).1 hp1_3).2; rw [← hf1] at h; exact h
      have hne_v0 : ctx.varAtC (ctx.ψ (ctx.φ c1)) p1 ≠ v0 := by
        rw [← hc1_eq]; dsimp [varAtC]; rw [heq1]; exact Ne.symm hv01
      exact ctx.sw0_kill_pat u v0 hu hu1 hu2 hu3 hv0_lt hfu0 hclean ⟨(ctx.φ c1, p1), hdp_mem, hne_v0⟩

theorem sw1_kill (ctx : FoldCtx) (u ds dd v0 : Nat) (hu : u < 31)
    (hu1 : u ≠ 1) (hu2 : u ≠ 2) (hu3 : u ≠ 3)
    (hdeg : 3 ≤ (occList.getD u []).length)
    (hds : ds < 34) (hdd : dd < 34) (hne_d : ds ≠ dd)
    (hds_u : clHasVar ds u = true) (hdd_u : clHasVar dd u = true)
    (hno_exc : isExc1 u dd = false)
    (hv0 : v0 < ctx.L) (hfu : ctx.f v0 / 2 = u)
    (hds_nd : ctx.isDup ds = false)
    (honly : ∀ c < ctx.L, ctx.hasVar c v0 = true → ctx.φ c = ds ∨ ctx.φ c = dd)
    (hhit_ds : ctx.hasVar (ctx.ψ ds) v0 = true) : False := by

  have h1 := h_sw1; unfold checkSw1 at h1; rw [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.mp h1.2 u (List.mem_range.mpr hu)
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  have h3 : ∀ p1 ∈ occList.getD u [], ∀ p2 ∈ occList.getD u [],
      p1.1 = p2.1 ∨ isExc1 u p2.1 = true ∨
      ∃ e ∈ sw1Table, e.1 = u ∧ e.2.1 = p1.1 ∧ e.2.2.1 = p2.1 := by
    have h2' : (occList.getD u []).all (fun p1 => (occList.getD u []).all (fun p2 =>
        p1.1 == p2.1 || isExc1 u p2.1 || sw1Table.any (fun e => e.1 == u && e.2.1 == p1.1 && e.2.2.1 == p2.1))) = true := by
      rcases h2 with (((h2 | h2) | h2) | h2) | h2
      · exact absurd h2 hu1
      · exact absurd h2 hu2
      · exact absurd h2 hu3
      · omega
      · exact h2
    intro p1 hp1 p2 hp2
    have ha := List.all_eq_true.mp (List.all_eq_true.mp h2' p1 hp1) p2 hp2
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at ha
    rcases ha with (ha | ha) | ⟨e, he, ⟨⟨e1, e2⟩, e3⟩⟩
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ⟨e, he, e1, e2, e3⟩)

  have hmem_of_clHasVar : ∀ d < 34, clHasVar d u = true → ∃ p < 3, (d, p) ∈ occList.getD u [] := by
    intro d hd hcl
    unfold clHasVar at hcl
    simp only [Bool.or_eq_true, beq_iff_eq] at hcl
    rcases hcl with (h | h) | h
    · exact ⟨0, by omega, by have := (occ_complete d 0 hd (by omega)).2; rwa [h] at this⟩
    · exact ⟨1, by omega, by have := (occ_complete d 1 hd (by omega)).2; rwa [h] at this⟩
    · exact ⟨2, by omega, by have := (occ_complete d 2 hd (by omega)).2; rwa [h] at this⟩
  obtain ⟨ps1, _, hps1⟩ := hmem_of_clHasVar ds hds hds_u
  obtain ⟨pd1, _, hpd1⟩ := hmem_of_clHasVar dd hdd hdd_u
  have hent : ∃ e ∈ sw1Table, e.1 = u ∧ e.2.1 = ds ∧ e.2.2.1 = dd := by
    rcases h3 (ds, ps1) hps1 (dd, pd1) hpd1 with h | h | h
    · exact absurd h hne_d
    · rw [hno_exc] at h; cases h
    · exact h
  obtain ⟨e, he_mem, heu, heds, hedd⟩ := hent
  have he_ok := List.all_eq_true.mp h1.1 e he_mem
  rw [heu, heds, hedd] at he_ok
  let mask := e.2.2.2.1
  let b0 := e.2.2.2.2
  apply ctx.pullback_unsat (fun w => if w = v0 then b0 else mask.testBit (ctx.f w / 2))
  intro c hc d hd hmap
  have hφeq : ctx.φ c = d := cl_dist _ _ (ctx.hφ_spec c hc).1 hd ((ctx.hφ_spec c hc).2.symm.trans hmap)
  have hcl_ok := checkSw1Clauses_spec u ds dd mask b0 0 clList he_ok d (by simpa [clList] using hd)
  simp only [Nat.zero_add] at hcl_ok
  have hcheck_const : ∀ vu : Bool,
      checkClauseConst u vu mask (clList.getD d []) = true →
      (∀ p < 3, (clList.getD d []).getD p 0 / 2 = u →
        (if (ctx.Cp.getD c []).getD p 0 / 2 = v0 then b0 else mask.testBit (ctx.f ((ctx.Cp.getD c []).getD p 0 / 2) / 2)) = vu) →
      clauseSatFn (fun p =>
        (if (ctx.Cp.getD c []).getD p 0 / 2 = v0 then b0 else mask.testBit (ctx.f ((ctx.Cp.getD c []).getD p 0 / 2) / 2)) !=
        ((clList.getD d []).getD p 0 % 2 == 1)) (clList.getD d []).length = true := by
    intro vu hcc hmatch
    have ⟨hlen3, hcs3⟩ := checkClauseConst_spec u vu mask (clList.getD d []) hcc
    rw [hlen3]
    apply clauseSat3_to_fn
    have hpe : ∀ p < 3,
        ((if (ctx.Cp.getD c []).getD p 0 / 2 = v0 then b0 else mask.testBit (ctx.f ((ctx.Cp.getD c []).getD p 0 / 2) / 2)) !=
          ((clList.getD d []).getD p 0 % 2 == 1)) =
        evalLitConst u vu mask ((clList.getD d []).getD p 0) := by
      intro p hp
      have hfp := ctx.varAtC_f c p hc hp; rw [hφeq] at hfp
      dsimp [evalLitConst, varAtC] at hfp ⊢
      by_cases hlu : (clList.getD d []).getD p 0 / 2 = u
      · rw [hmatch p hp hlu, beq_iff_eq.mpr hlu]; rfl
      · have hlu_f : ((clList.getD d []).getD p 0 / 2 == u) = false := beq_false_of_ne hlu
        have hv_ne : (ctx.Cp.getD c []).getD p 0 / 2 ≠ v0 := fun h => by rw [h, hfu] at hfp; exact hlu hfp.symm
        rw [hlu_f, if_neg hv_ne, hfp]; rfl
    rw [hpe 0 (by omega), hpe 1 (by omega), hpe 2 (by omega)]
    exact hcs3
  by_cases hcds : d = ds
  · subst hcds
    simp only [↓reduceIte] at hcl_ok
    apply hcheck_const b0 hcl_ok
    intro p hp hlu
    have hceq : c = ctx.ψ d := by rw [← hφeq]; exact ctx.uniq_pre c hc (by rw [hφeq]; exact hds_nd)
    obtain ⟨p0, hp0, heq0⟩ := (ctx.hasVar_iff (ctx.ψ d) v0).mp hhit_ds
    have hpeq : p = p0 := by
      have hf0 := ctx.varAtC_f (ctx.ψ d) p0 (ctx.hψ_spec d hds).1 hp0
      rw [(ctx.hψ_spec d hds).2, heq0, hfu] at hf0
      exact cl_var_distinct d p p0 hds hp hp0 (hlu.trans hf0)
    subst hpeq; rw [hceq]; dsimp [varAtC] at heq0; rw [if_pos heq0]
  · simp only [hcds, ↓reduceIte] at hcl_ok
    by_cases hcdd : d = dd
    · subst hcdd
      simp only [↓reduceIte] at hcl_ok
      by_cases hvc : ctx.hasVar c v0 = true
      · apply hcheck_const b0 hcl_ok.1
        intro p hp hlu
        obtain ⟨p0, hp0, heq0⟩ := (ctx.hasVar_iff c v0).mp hvc
        have hpeq : p = p0 := by
          have hf0 := ctx.varAtC_f c p0 hc hp0; rw [hφeq, heq0, hfu] at hf0
          exact cl_var_distinct d p p0 hdd hp hp0 (hlu.trans hf0)
        subst hpeq; dsimp [varAtC] at heq0; rw [if_pos heq0]
      · apply hcheck_const (mask.testBit u) hcl_ok.2
        intro p hp hlu
        have hv_ne : (ctx.Cp.getD c []).getD p 0 / 2 ≠ v0 := fun h => hvc ((ctx.hasVar_iff c v0).mpr ⟨p, hp, h⟩)
        have hfp := ctx.varAtC_f c p hc hp; rw [hφeq] at hfp; dsimp [varAtC] at hfp
        rw [if_neg hv_ne, hfp, hlu]
    · simp only [hcdd, ↓reduceIte] at hcl_ok
      apply hcheck_const (mask.testBit u) hcl_ok
      intro p hp hlu
      have hv_ne : (ctx.Cp.getD c []).getD p 0 / 2 ≠ v0 := by
        intro h
        have hvc := (ctx.hasVar_iff c v0).mpr ⟨p, hp, h⟩
        rcases honly c hc hvc with h1 | h1
        · exact hcds (hφeq.symm.trans h1)
        · exact hcdd (hφeq.symm.trans h1)
      have hfp := ctx.varAtC_f c p hc hp; rw [hφeq] at hfp; dsimp [varAtC] at hfp
      rw [if_neg hv_ne, hfp, hlu]

end FoldCtx

namespace FoldCtx

noncomputable def occCp (ctx : FoldCtx) (u : Nat) : List (Nat × Nat) :=
  (List.range ctx.L).flatMap (fun c =>
    (List.range 3).filterMap (fun p => if (clList.getD (ctx.φ c) []).getD p 0 / 2 == u then some (c, p) else none))

theorem unique_pos_of_clHasVar (d u : Nat) (hd : d < 34) (hcl : clHasVar d u = true) :
    ∃ p < 3, (clList.getD d []).getD p 0 / 2 = u := by
  unfold clHasVar at hcl
  simp only [Bool.or_eq_true, beq_iff_eq] at hcl
  rcases hcl with (h | h) | h
  · exact ⟨0, by omega, h⟩
  · exact ⟨1, by omega, h⟩
  · exact ⟨2, by omega, h⟩

noncomputable def clausesWithU (ctx : FoldCtx) (u : Nat) : List Nat :=
  (List.range ctx.L).filter (fun c => clHasVar (ctx.φ c) u)

def clausesOfVar (ctx : FoldCtx) (v : Nat) : List Nat :=
  (List.range ctx.L).filter (fun c => ctx.hasVar c v)

theorem clausesOfVar_len_ge2 (ctx : FoldCtx) (v : Nat) (hv : v < ctx.L) :
    2 ≤ (ctx.clausesOfVar v).length := by
  obtain ⟨c1, hc1, c2, hc2, hne, hv1, hv2⟩ := ctx.deg_ge_two v hv
  have h1 : c1 ∈ ctx.clausesOfVar v := List.mem_filter.mpr ⟨List.mem_range.mpr hc1, hv1⟩
  have h2 : c2 ∈ ctx.clausesOfVar v := List.mem_filter.mpr ⟨List.mem_range.mpr hc2, hv2⟩
  cases hf : ctx.clausesOfVar v with
  | nil => rw [hf] at h1; cases h1
  | cons a t =>
    cases t with
    | nil => rw [hf] at h1 h2; simp at h1 h2; exact absurd (h1.trans h2.symm) hne
    | cons _ _ => simp

noncomputable def varOfUInC (ctx : FoldCtx) (u c : Nat) : Nat :=
  if (clList.getD (ctx.φ c) []).getD 0 0 / 2 == u then ctx.varAtC c 0
  else if (clList.getD (ctx.φ c) []).getD 1 0 / 2 == u then ctx.varAtC c 1
  else ctx.varAtC c 2

theorem hasVar_iff_varOfUInC (ctx : FoldCtx) (u c v : Nat) (hc : c < ctx.L)
    (hcl : clHasVar (ctx.φ c) u = true) (hfu : ctx.f v / 2 = u) :
    ctx.hasVar c v = true ↔ ctx.varOfUInC u c = v := by
  have hd := (ctx.hφ_spec c hc).1
  obtain ⟨p, hp, hpu⟩ := unique_pos_of_clHasVar (ctx.φ c) u hd hcl
  have hvar_eq : ctx.varOfUInC u c = ctx.varAtC c p := by
    unfold varOfUInC
    by_cases h0 : (clList.getD (ctx.φ c) []).getD 0 0 / 2 = u
    · have hp0 : p = 0 := cl_var_distinct (ctx.φ c) p 0 hd hp (by omega) (hpu.trans h0.symm)
      subst hp0; rw [if_pos (beq_iff_eq.mpr h0)]
    · have h0f : ((clList.getD (ctx.φ c) []).getD 0 0 / 2 == u) = false := beq_false_of_ne h0
      rw [if_neg (by rw [h0f]; decide)]
      by_cases h1 : (clList.getD (ctx.φ c) []).getD 1 0 / 2 = u
      · have hp1 : p = 1 := cl_var_distinct (ctx.φ c) p 1 hd hp (by omega) (hpu.trans h1.symm)
        subst hp1; rw [if_pos (beq_iff_eq.mpr h1)]
      · have h1f : ((clList.getD (ctx.φ c) []).getD 1 0 / 2 == u) = false := beq_false_of_ne h1
        have hp2 : p = 2 := by
          match p with
          | 0 => exact absurd hpu h0
          | 1 => exact absurd hpu h1
          | 2 => rfl
        subst hp2; rw [if_neg (by rw [h1f]; decide)]
  rw [hvar_eq]
  constructor
  · intro hv
    obtain ⟨q, hq, heqq⟩ := (ctx.hasVar_iff c v).mp hv
    have hfq := ctx.varAtC_f c q hc hq; rw [heqq, hfu] at hfq
    have hqp : q = p := cl_var_distinct (ctx.φ c) q p hd hq hp (hfq.symm.trans hpu.symm)
    rw [← hqp]; exact heqq
  · intro heq; exact (ctx.hasVar_iff c v).mpr ⟨p, hp, heq⟩

theorem sum_clausesOfVar_pre (ctx : FoldCtx) (u : Nat) (hu : u < 31) :
    ((ctx.pre u).map (fun v => (ctx.clausesOfVar v).length)).sum = (ctx.clausesWithU u).length := by

  have hsub_map : ∀ c ∈ ctx.clausesWithU u, ctx.varOfUInC u c ∈ ctx.pre u := by
    intro c hc
    have hcm := List.mem_filter.mp hc
    have hclt : c < ctx.L := List.mem_range.mp hcm.1
    obtain ⟨p, hp, hpu⟩ := unique_pos_of_clHasVar (ctx.φ c) u (ctx.hφ_spec c hclt).1 hcm.2
    have hveq : ctx.varOfUInC u c = ctx.varAtC c p := by
      have hfu := ctx.varAtC_f c p hclt hp; rw [hpu] at hfu
      exact (ctx.hasVar_iff_varOfUInC u c (ctx.varAtC c p) hclt hcm.2 hfu).mp
        ((ctx.hasVar_iff c (ctx.varAtC c p)).mpr ⟨p, hp, rfl⟩)
    rw [hveq]
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (ctx.varAtC_lt c p hclt hp), beq_iff_eq.mpr ?_⟩
    rw [ctx.varAtC_f c p hclt hp]; exact hpu

  have hpart : ∀ (vs : List Nat), vs.Nodup → (∀ v ∈ vs, v ∈ ctx.pre u) →
      ((ctx.clausesWithU u).filter (fun c => vs.contains (ctx.varOfUInC u c))).length =
        (vs.map (fun v => (ctx.clausesOfVar v).length)).sum := by
    intro vs
    induction vs with
    | nil => intro _ _; simp
    | cons v vs ih =>
      intro hnd hsub
      have hnot := (List.nodup_cons.mp hnd).1
      have hnd' := (List.nodup_cons.mp hnd).2
      have hv_mem := hsub v List.mem_cons_self
      have hfu : ctx.f v / 2 = u := beq_iff_eq.mp (List.mem_filter.mp hv_mem).2
      rw [List.map_cons, List.sum_cons, ← ih hnd' (fun x hx => hsub x (List.mem_cons_of_mem _ hx))]
      have hcl_v : (ctx.clausesWithU u).filter (fun c => ctx.varOfUInC u c == v) = ctx.clausesOfVar v := by
        unfold clausesWithU clausesOfVar
        rw [List.filter_filter]
        apply List.filter_congr
        intro c hc
        have hclt := List.mem_range.mp hc
        cases hcl : clHasVar (ctx.φ c) u
        · simp only [Bool.and_false]
          cases hhv : ctx.hasVar c v
          · rfl
          · exfalso; have := ctx.hasVar_f c v hclt hhv; rw [hfu, hcl] at this; cases this
        · simp only [Bool.and_true]
          by_cases heq : ctx.varOfUInC u c = v
          · rw [beq_iff_eq.mpr heq, (ctx.hasVar_iff_varOfUInC u c v hclt hcl hfu).mpr heq]
          · have hbf : (ctx.varOfUInC u c == v) = false := beq_false_of_ne heq
            rw [hbf]
            cases hhv : ctx.hasVar c v
            · rfl
            · exact absurd ((ctx.hasVar_iff_varOfUInC u c v hclt hcl hfu).mp hhv) heq
      rw [← hcl_v]
      have hsp : ∀ (cs : List Nat),
          (cs.filter (fun c => (v :: vs).contains (ctx.varOfUInC u c))).length =
          (cs.filter (fun c => ctx.varOfUInC u c == v)).length +
          (cs.filter (fun c => vs.contains (ctx.varOfUInC u c))).length := by
        intro cs
        induction cs with
        | nil => rfl
        | cons c cs ihc =>
          rw [List.filter_cons, List.filter_cons, List.filter_cons]
          by_cases heq : ctx.varOfUInC u c = v
          · have hb1 : (ctx.varOfUInC u c == v) = true := beq_iff_eq.mpr heq
            have hb0 : (v :: vs).contains (ctx.varOfUInC u c) = true :=
              List.contains_iff_exists_mem_beq.mpr ⟨v, List.mem_cons_self, hb1⟩
            have hb3 : vs.contains (ctx.varOfUInC u c) = false := by
              cases h : vs.contains (ctx.varOfUInC u c)
              · rfl
              · exfalso
                obtain ⟨x, hx, hxe⟩ := List.contains_iff_exists_mem_beq.mp h
                rw [← beq_iff_eq.mp hxe, heq] at hx; exact hnot hx
            simp only [hb0, hb1, hb3, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
          · have hb1 : (ctx.varOfUInC u c == v) = false := beq_false_of_ne heq
            have hb0 : (v :: vs).contains (ctx.varOfUInC u c) = vs.contains (ctx.varOfUInC u c) := by
              cases h : vs.contains (ctx.varOfUInC u c)
              · cases h2 : (v :: vs).contains (ctx.varOfUInC u c)
                · rfl
                · exfalso
                  obtain ⟨x, hx, hxe⟩ := List.contains_iff_exists_mem_beq.mp h2
                  rcases List.mem_cons.mp hx with rfl | hm
                  · exact heq (beq_iff_eq.mp hxe)
                  · have : vs.contains (ctx.varOfUInC u c) = true :=
                      List.contains_iff_exists_mem_beq.mpr ⟨x, hm, hxe⟩
                    rw [h] at this; cases this
              · obtain ⟨x, hx, hxe⟩ := List.contains_iff_exists_mem_beq.mp h
                exact List.contains_iff_exists_mem_beq.mpr ⟨x, List.mem_cons_of_mem v hx, hxe⟩
            rw [hb0, hb1]
            cases vs.contains (ctx.varOfUInC u c) <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
      exact hsp (ctx.clausesWithU u)
  have h1 := hpart (ctx.pre u) (List.nodup_range.filter _) (fun _ h => h)
  have hall : (ctx.clausesWithU u).filter (fun c => (ctx.pre u).contains (ctx.varOfUInC u c)) = ctx.clausesWithU u := by
    apply List.filter_eq_self.mpr
    intro c hc
    exact List.contains_iff_exists_mem_beq.mpr ⟨ctx.varOfUInC u c, hsub_map c hc, beq_self_eq_true _⟩
  rw [hall] at h1
  exact h1.symm

theorem clausesWithU_len (ctx : FoldCtx) (u : Nat) (hu : u < 31) :
    (ctx.clausesWithU u).length = ((occList.getD u []).map (fun dp => ctx.cnt dp.1)).sum := by
  let ds := (occList.getD u []).map Prod.fst
  have hnd : ds.Nodup := by
    apply nodup_of_inj_getD 0
    intro i hi j hj heq
    have hi' : i < (occList.getD u []).length := by simpa [ds] using hi
    have hj' : j < (occList.getD u []).length := by simpa [ds] using hj
    have h1 : ((occList.getD u []).getD i (0, 0)).1 = ((occList.getD u []).getD j (0, 0)).1 := by
      have hgm : ∀ (xs : List (Nat × Nat)) (k : Nat), k < xs.length → (xs.map Prod.fst).getD k 0 = (xs.getD k (0, 0)).1 := by
        intro xs k hk
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      dsimp [ds] at heq
      rw [hgm _ i hi', hgm _ j hj'] at heq
      exact heq
    exact occ_nodup_fst u hu i hi' j hj' h1
  have h1 := sum_fibers 34 ctx.L ctx.φ ds hnd
  have hfilt : (List.range ctx.L).filter (fun c => ds.contains (ctx.φ c)) = ctx.clausesWithU u := by
    unfold clausesWithU
    apply List.filter_congr
    intro c hc
    have hclt := List.mem_range.mp hc
    have hφlt := (ctx.hφ_spec c hclt).1
    cases hcl : clHasVar (ctx.φ c) u
    · cases hc2 : ds.contains (ctx.φ c)
      · rfl
      · exfalso
        obtain ⟨x, hx, hxe⟩ := List.contains_iff_exists_mem_beq.mp hc2
        obtain ⟨dp, hdp, rfl⟩ := List.mem_map.mp hx
        have ⟨_, hp3, hpu⟩ := occ_mem_spec u hu dp hdp
        have hdeq : ctx.φ c = dp.1 := beq_iff_eq.mp hxe
        have : clHasVar (ctx.φ c) u = true := by
          rw [hdeq]; unfold clHasVar; simp only [Bool.or_eq_true, beq_iff_eq]
          match h2 : dp.2 with
          | 0 => rw [h2] at hpu; exact Or.inl (Or.inl hpu)
          | 1 => rw [h2] at hpu; exact Or.inl (Or.inr hpu)
          | 2 => rw [h2] at hpu; exact Or.inr hpu
          | _ + 3 => omega
        rw [hcl] at this; cases this
    · obtain ⟨p, hp, hpu⟩ := unique_pos_of_clHasVar (ctx.φ c) u hφlt hcl
      have hmem_occ : (ctx.φ c, p) ∈ occList.getD u [] := by
        have := (occ_complete (ctx.φ c) p hφlt hp).2; rwa [hpu] at this
      exact List.contains_iff_exists_mem_beq.mpr ⟨ctx.φ c, List.mem_map.mpr ⟨(ctx.φ c, p), hmem_occ, rfl⟩, beq_self_eq_true _⟩
  rw [hfilt] at h1
  rw [h1, List.map_map]
  rfl

theorem two_mul_pre_le_clausesWithU (ctx : FoldCtx) (u : Nat) (hu : u < 31) :
    2 * (ctx.pre u).length ≤ (ctx.clausesWithU u).length := by
  rw [← ctx.sum_clausesOfVar_pre u hu]
  apply sum_ge_const (fun v => (ctx.clausesOfVar v).length) 2 (ctx.pre u)
  intro v hv
  exact ctx.clausesOfVar_len_ge2 v (List.mem_range.mp (List.mem_filter.mp hv).1)

theorem pre_le_one_of_one_dup (ctx : FoldCtx) (u d1 : Nat) (hu : u < 31)
    (hu1 : u ≠ 1) (hu2 : u ≠ 2) (hu3 : u ≠ 3)
    (hd1 : d1 < 34) (hcnt1 : ctx.cnt d1 = 2)
    (hother : ∀ d < 34, clHasVar d u = true → d ≠ d1 → ctx.isDup d = false)
    (hno_exc : isExc1 u d1 = false) :
    (ctx.pre u).length ≤ 1 := by
  by_cases hd1u : clHasVar d1 u = false
  · apply ctx.sw0_bound u hu hu1 hu2 hu3
    intro d hd hcl
    by_cases hdd : d = d1
    · subst hdd; rw [hd1u] at hcl; cases hcl
    · exact hother d hd hcl hdd
  · have hd1u_t : clHasVar d1 u = true := bool_eq_true_of_ne_false hd1u

    have hcl_len : (ctx.clausesWithU u).length = (occList.getD u []).length + 1 := by
      rw [ctx.clausesWithU_len u hu]
      obtain ⟨p1, hp1, hpu1⟩ := unique_pos_of_clHasVar d1 u hd1 hd1u_t
      have hmem1 : (d1, p1) ∈ occList.getD u [] := by
        have := (occ_complete d1 p1 hd1 hp1).2; rwa [hpu1] at this
      have hperm := (List.perm_cons_erase hmem1).symm
      have hsum_eq := perm_sum_eq (hperm.map (fun dp => ctx.cnt dp.1))
      rw [← hsum_eq, List.map_cons, List.sum_cons, hcnt1]
      have hrest : (((occList.getD u []).erase (d1, p1)).map (fun dp => ctx.cnt dp.1)).sum =
          ((occList.getD u []).erase (d1, p1)).length := by
        apply sum_eq_one
        intro dp hdp
        have hdp_mem : dp ∈ occList.getD u [] := List.mem_of_mem_erase hdp
        have ⟨hdp1, hdp2, hpu⟩ := occ_mem_spec u hu dp hdp_mem
        have hne : dp.1 ≠ d1 := by
          intro heq
          have hpeq : dp.2 = p1 := cl_var_distinct d1 dp.2 p1 hd1 hdp2 hp1 (by rw [heq] at hpu; exact hpu.trans hpu1.symm)
          have hdpeq : dp = (d1, p1) := Prod.ext heq hpeq
          subst hdpeq
          have hnd := occ_nodup u hu
          have hnd' := hperm.nodup_iff.mpr hnd
          exact (List.nodup_cons.mp hnd').1 hdp
        have hcl_dp : clHasVar dp.1 u = true := by
          unfold clHasVar; simp only [Bool.or_eq_true, beq_iff_eq]
          match h2 : dp.2 with
          | 0 => rw [h2] at hpu; exact Or.inl (Or.inl hpu)
          | 1 => rw [h2] at hpu; exact Or.inl (Or.inr hpu)
          | 2 => rw [h2] at hpu; exact Or.inr hpu
          | _ + 3 => omega
        have hnd_dp := hother dp.1 hdp1 hcl_dp hne
        have hpos := ctx.cnt_pos dp.1 hdp1
        have hle1 : ¬ (1 < ctx.cnt dp.1) := fun hgt => by
          unfold isDup at hnd_dp; rw [decide_eq_true hgt] at hnd_dp; cases hnd_dp
        omega
      rw [hrest]
      have hlen_er := hperm.length_eq
      simp only [List.length_cons] at hlen_er; omega

    have hdeg_le4 : (occList.getD u []).length ≤ 4 := by
      have h : (List.range 31).all (fun u => u == 1 || u == 2 || u == 3 || (occList.getD u []).length ≤ 4) = true := by
        decide +kernel
      have h1 := List.all_eq_true.mp h u (List.mem_range.mpr hu)
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      rcases h1 with ((h1 | h1) | h1) | h1
      · exact absurd h1 hu1
      · exact absurd h1 hu2
      · exact absurd h1 hu3
      · exact h1
    apply Classical.byContradiction; intro hgt
    have hge2 : 2 ≤ (ctx.pre u).length := by omega
    have h2le := ctx.two_mul_pre_le_clausesWithU u hu

    by_cases hdeg3 : (occList.getD u []).length < 3
    · omega
    ·
      have hv0_ex : ∃ v0 ∈ ctx.pre u, (ctx.clausesOfVar v0).length = 2 := by
        apply Classical.byContradiction; intro hno2
        have hge3 : ∀ v ∈ ctx.pre u, 3 ≤ (ctx.clausesOfVar v).length := by
          intro v hv
          have h2 := ctx.clausesOfVar_len_ge2 v (List.mem_range.mp (List.mem_filter.mp hv).1)
          have hne2 : (ctx.clausesOfVar v).length ≠ 2 := fun h => hno2 ⟨v, hv, h⟩
          omega
        have hsum3 := sum_ge_const (fun v => (ctx.clausesOfVar v).length) 3 (ctx.pre u) hge3
        rw [ctx.sum_clausesOfVar_pre u hu] at hsum3
        omega
      obtain ⟨v0, hv0_mem, hv0_len2⟩ := hv0_ex
      have hv0_lt : v0 < ctx.L := List.mem_range.mp (List.mem_filter.mp hv0_mem).1
      have hfu0 : ctx.f v0 / 2 = u := beq_iff_eq.mp (List.mem_filter.mp hv0_mem).2

      cases hf : ctx.clausesOfVar v0 with
      | nil => rw [hf] at hv0_len2; simp at hv0_len2
      | cons ca rest =>
        cases rest with
        | nil => rw [hf] at hv0_len2; simp at hv0_len2
        | cons cb rest2 =>
          cases rest2 with
          | cons _ _ => rw [hf] at hv0_len2; simp at hv0_len2
          | nil =>
            have hnd_cl : (ctx.clausesOfVar v0).Nodup := List.nodup_range.filter _
            rw [hf] at hnd_cl
            have hcab : ca ≠ cb := fun h => (List.nodup_cons.mp hnd_cl).1 (h ▸ List.mem_cons_self)
            have hca_m : ca ∈ ctx.clausesOfVar v0 := by rw [hf]; exact List.mem_cons_self
            have hcb_m : cb ∈ ctx.clausesOfVar v0 := by rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self
            have hca_lt : ca < ctx.L := List.mem_range.mp (List.mem_filter.mp hca_m).1
            have hcb_lt : cb < ctx.L := List.mem_range.mp (List.mem_filter.mp hcb_m).1
            have hca_v : ctx.hasVar ca v0 = true := (List.mem_filter.mp hca_m).2
            have hcb_v : ctx.hasVar cb v0 = true := (List.mem_filter.mp hcb_m).2
            have honly2 : ∀ c < ctx.L, ctx.hasVar c v0 = true → c = ca ∨ c = cb := by
              intro c hc hvc
              have hm : c ∈ ctx.clausesOfVar v0 := List.mem_filter.mpr ⟨List.mem_range.mpr hc, hvc⟩
              rw [hf] at hm; simpa using hm

            by_cases ha1 : ctx.φ ca = d1
            · by_cases hb1 : ctx.φ cb = d1
              · apply ctx.not_all_only v0 d1 hv0_lt hd1
                · intro c hc hvc; rcases honly2 c hc hvc with rfl | rfl <;> assumption
                · intro c hc hφc

                  have hm1 : ca ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d1) :=
                    List.mem_filter.mpr ⟨List.mem_range.mpr hca_lt, beq_iff_eq.mpr ha1⟩
                  have hm2 : cb ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d1) :=
                    List.mem_filter.mpr ⟨List.mem_range.mpr hcb_lt, beq_iff_eq.mpr hb1⟩
                  have hmc : c ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d1) :=
                    List.mem_filter.mpr ⟨List.mem_range.mpr hc, beq_iff_eq.mpr hφc⟩
                  have hlen2 : ((List.range ctx.L).filter (fun x => ctx.φ x == d1)).length = 2 := hcnt1
                  cases hfd : (List.range ctx.L).filter (fun x => ctx.φ x == d1) with
                  | nil => rw [hfd] at hlen2; simp at hlen2
                  | cons x t =>
                    cases t with
                    | nil => rw [hfd] at hlen2; simp at hlen2
                    | cons y t2 =>
                      cases t2 with
                      | cons _ _ => rw [hfd] at hlen2; simp at hlen2
                      | nil =>
                        rw [hfd] at hm1 hm2 hmc; simp at hm1 hm2 hmc
                        rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
                        · exact absurd rfl hcab
                        · rcases hmc with rfl | rfl; exact hca_v; exact hcb_v
                        · rcases hmc with rfl | rfl; exact hcb_v; exact hca_v
                        · exact absurd rfl hcab
              ·
                have hφb_lt := (ctx.hφ_spec cb hcb_lt).1
                have hclb := ctx.hasVar_f cb v0 hcb_lt hcb_v; rw [hfu0] at hclb
                have hnd_b := hother (ctx.φ cb) hφb_lt hclb hb1
                have hcb_eq := ctx.uniq_pre cb hcb_lt hnd_b
                exact ctx.sw1_kill u (ctx.φ cb) d1 v0 hu hu1 hu2 hu3 (by omega) hφb_lt hd1 hb1 hclb hd1u_t hno_exc
                  hv0_lt hfu0 hnd_b
                  (fun c hc hvc => by rcases honly2 c hc hvc with rfl | rfl; exact Or.inr ha1; exact Or.inl rfl)
                  (by rw [← hcb_eq]; exact hcb_v)
            · by_cases hb1 : ctx.φ cb = d1
              ·
                have hφa_lt := (ctx.hφ_spec ca hca_lt).1
                have hcla := ctx.hasVar_f ca v0 hca_lt hca_v; rw [hfu0] at hcla
                have hnd_a := hother (ctx.φ ca) hφa_lt hcla ha1
                have hca_eq := ctx.uniq_pre ca hca_lt hnd_a
                exact ctx.sw1_kill u (ctx.φ ca) d1 v0 hu hu1 hu2 hu3 (by omega) hφa_lt hd1 ha1 hcla hd1u_t hno_exc
                  hv0_lt hfu0 hnd_a
                  (fun c hc hvc => by rcases honly2 c hc hvc with rfl | rfl; exact Or.inl rfl; exact Or.inr hb1)
                  (by rw [← hca_eq]; exact hca_v)
              ·
                have hclean : ∀ c < ctx.L, ctx.hasVar c v0 = true → ctx.isDup (ctx.φ c) = false := by
                  intro c hc hvc
                  have hcl := ctx.hasVar_f c v0 hc hvc; rw [hfu0] at hcl
                  rcases honly2 c hc hvc with hca | hcb
                  · rw [hca]; exact hother (ctx.φ ca) (ctx.hφ_spec ca hca_lt).1 (by rw [← hca]; exact hcl) ha1
                  · rw [hcb]; exact hother (ctx.φ cb) (ctx.hφ_spec cb hcb_lt).1 (by rw [← hcb]; exact hcl) hb1

                obtain ⟨p1, hp1, hpu1⟩ := unique_pos_of_clHasVar d1 u hd1 hd1u_t
                have hmem1 : (d1, p1) ∈ occList.getD u [] := by
                  have := (occ_complete d1 p1 hd1 hp1).2; rwa [hpu1] at this
                have hne_v0 : ctx.varAtC (ctx.ψ d1) p1 ≠ v0 := by
                  intro h
                  have ⟨hψlt, hφψ⟩ := ctx.hψ_spec d1 hd1
                  have hvc := (ctx.hasVar_iff (ctx.ψ d1) v0).mpr ⟨p1, hp1, h⟩
                  rcases honly2 (ctx.ψ d1) hψlt hvc with h1 | h1
                  · rw [h1] at hφψ; exact ha1 hφψ
                  · rw [h1] at hφψ; exact hb1 hφψ
                exact ctx.sw0_kill_pat u v0 hu hu1 hu2 hu3 hv0_lt hfu0 hclean ⟨(d1, p1), hmem1, hne_v0⟩

theorem pre_le_two_of_two_dups (ctx : FoldCtx) (u d1 d2 : Nat) (hu : u < 31)
    (hu1 : u ≠ 1) (hu2 : u ≠ 2) (hu3 : u ≠ 3)
    (hd1 : d1 < 34) (hd2 : d2 < 34) (hne12 : d1 ≠ d2)
    (hcnt1 : ctx.cnt d1 = 2) (hcnt2 : ctx.cnt d2 = 2)
    (hother : ∀ d < 34, clHasVar d u = true → d ≠ d1 → d ≠ d2 → ctx.isDup d = false) :
    (ctx.pre u).length ≤ ubSimple u d1 d2 := by
  by_cases hi1 : clHasVar d1 u = true
  · by_cases hi2 : clHasVar d2 u = true
    ·
      have hub : ubSimple u d1 d2 = 2 := by unfold ubSimple; simp [hi1, hi2]
      rw [hub]
      have hdeg_le4 : (occList.getD u []).length ≤ 4 := by
        have h : (List.range 31).all (fun u => u == 1 || u == 2 || u == 3 || (occList.getD u []).length ≤ 4) = true := by
          decide +kernel
        have h1 := List.all_eq_true.mp h u (List.mem_range.mpr hu)
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
        rcases h1 with ((h1 | h1) | h1) | h1
        · exact absurd h1 hu1
        · exact absurd h1 hu2
        · exact absurd h1 hu3
        · exact h1

      have hcl_len : (ctx.clausesWithU u).length = (occList.getD u []).length + 2 := by
        rw [ctx.clausesWithU_len u hu]
        obtain ⟨p1, hp1, hpu1⟩ := unique_pos_of_clHasVar d1 u hd1 hi1
        obtain ⟨p2, hp2, hpu2⟩ := unique_pos_of_clHasVar d2 u hd2 hi2
        have hm1 : (d1, p1) ∈ occList.getD u [] := by have := (occ_complete d1 p1 hd1 hp1).2; rwa [hpu1] at this
        have hm2 : (d2, p2) ∈ occList.getD u [] := by have := (occ_complete d2 p2 hd2 hp2).2; rwa [hpu2] at this
        have hne_p : (d1, p1) ≠ (d2, p2) := fun h => hne12 (congrArg Prod.fst h)
        have hperm1 := (List.perm_cons_erase hm1).symm
        have hm2' : (d2, p2) ∈ (occList.getD u []).erase (d1, p1) :=
          (List.mem_erase_of_ne (Ne.symm hne_p)).mpr hm2
        have hperm2 := (List.perm_cons_erase hm2').symm
        have hperm : ((d1, p1) :: (d2, p2) :: (((occList.getD u []).erase (d1, p1)).erase (d2, p2))).Perm (occList.getD u []) :=
          (List.Perm.cons _ hperm2).trans hperm1
        have hsum_eq := perm_sum_eq (hperm.map (fun dp => ctx.cnt dp.1))
        rw [← hsum_eq, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hcnt1, hcnt2]
        have hrest : (((((occList.getD u []).erase (d1, p1)).erase (d2, p2))).map (fun dp => ctx.cnt dp.1)).sum =
            ((((occList.getD u []).erase (d1, p1)).erase (d2, p2))).length := by
          apply sum_eq_one
          intro dp hdp
          have hnd' := hperm.nodup_iff.mpr (occ_nodup u hu)
          have hdp_mem : dp ∈ occList.getD u [] := List.mem_of_mem_erase (List.mem_of_mem_erase hdp)
          have ⟨hdp1, hdp2, hpu⟩ := occ_mem_spec u hu dp hdp_mem
          have hne_d1 : dp.1 ≠ d1 := by
            intro heq
            have hpeq : dp.2 = p1 := cl_var_distinct d1 dp.2 p1 hd1 hdp2 hp1 (by rw [heq] at hpu; exact hpu.trans hpu1.symm)
            have : dp = (d1, p1) := Prod.ext heq hpeq
            subst this
            exact (List.nodup_cons.mp hnd').1 (List.mem_cons_of_mem _ hdp)
          have hne_d2 : dp.1 ≠ d2 := by
            intro heq
            have hpeq : dp.2 = p2 := cl_var_distinct d2 dp.2 p2 hd2 hdp2 hp2 (by rw [heq] at hpu; exact hpu.trans hpu2.symm)
            have : dp = (d2, p2) := Prod.ext heq hpeq
            subst this
            exact (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1 hdp
          have hcl_dp : clHasVar dp.1 u = true := by
            unfold clHasVar; simp only [Bool.or_eq_true, beq_iff_eq]
            match h2 : dp.2 with
            | 0 => rw [h2] at hpu; exact Or.inl (Or.inl hpu)
            | 1 => rw [h2] at hpu; exact Or.inl (Or.inr hpu)
            | 2 => rw [h2] at hpu; exact Or.inr hpu
            | _ + 3 => omega
          have hnd_dp := hother dp.1 hdp1 hcl_dp hne_d1 hne_d2
          have hpos := ctx.cnt_pos dp.1 hdp1
          have hle1 : ¬ (1 < ctx.cnt dp.1) := fun hgt => by
            unfold isDup at hnd_dp; rw [decide_eq_true hgt] at hnd_dp; cases hnd_dp
          omega
        rw [hrest]
        have hlen := hperm.length_eq; simp only [List.length_cons] at hlen; omega
      apply Classical.byContradiction; intro hgt
      have hge3 : 3 ≤ (ctx.pre u).length := by omega
      have h2le := ctx.two_mul_pre_le_clausesWithU u hu

      have hdeg4 : (occList.getD u []).length = 4 := by omega
      have hpre3 : (ctx.pre u).length = 3 := by omega
      have hall2 : ∀ v ∈ ctx.pre u, (ctx.clausesOfVar v).length = 2 := by
        intro v hv
        have h2 := ctx.clausesOfVar_len_ge2 v (List.mem_range.mp (List.mem_filter.mp hv).1)
        apply Classical.byContradiction; intro hne2
        have hge3v : 3 ≤ (ctx.clausesOfVar v).length := by omega
        have hperm := (List.perm_cons_erase hv).symm
        have hsum_eq := perm_sum_eq (hperm.map (fun w => (ctx.clausesOfVar w).length))
        rw [ctx.sum_clausesOfVar_pre u hu] at hsum_eq
        rw [List.map_cons, List.sum_cons] at hsum_eq
        have hrest_ge := sum_ge_const (fun w => (ctx.clausesOfVar w).length) 2 ((ctx.pre u).erase v)
          (fun w hw => ctx.clausesOfVar_len_ge2 w (List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_erase hw)).1))
        have hlen_er := hperm.length_eq; simp at hlen_er; omega

      have hno_exc : ∀ d, isExc1 u d = false := by
        intro d
        have h : (List.range 31).all (fun u => (occList.getD u []).length != 4 || (u != 7 && u != 8 && u != 13 && u != 14)) = true := by
          decide +kernel
        have h1 := List.all_eq_true.mp h u (List.mem_range.mpr hu)
        simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h1
        have hne : u ≠ 7 ∧ u ≠ 8 ∧ u ≠ 13 ∧ u ≠ 14 := by
          rcases h1 with h1 | ⟨⟨⟨a, b⟩, c⟩, e⟩
          · exact absurd hdeg4 h1
          · exact ⟨a, b, c, e⟩
        unfold isExc1
        have h7 : (u == 7) = false := beq_false_of_ne hne.1
        have h8 : (u == 8) = false := beq_false_of_ne hne.2.1
        have h13 : (u == 13) = false := beq_false_of_ne hne.2.2.1
        have h14 : (u == 14) = false := beq_false_of_ne hne.2.2.2
        simp [h7, h8, h13, h14]

      have hd3_ex : ∃ dp ∈ occList.getD u [], dp.1 ≠ d1 ∧ dp.1 ≠ d2 := by
        apply Classical.byContradiction; intro hno
        have hsub : ∀ dp ∈ occList.getD u [], dp.1 = d1 ∨ dp.1 = d2 := by
          intro dp hdp
          by_cases h1 : dp.1 = d1
          · exact Or.inl h1
          · by_cases h2 : dp.1 = d2
            · exact Or.inr h2
            · exact absurd ⟨dp, hdp, h1, h2⟩ hno

        have h0 := occ_nodup_fst u hu
        have hle2 : (occList.getD u []).length ≤ 2 := by
          have hl : ∀ i < (occList.getD u []).length, ((occList.getD u []).getD i (0, 0)).1 = d1 ∨ ((occList.getD u []).getD i (0, 0)).1 = d2 := by
            intro i hi
            let ps := occList.getD u []
            have hm : ps.getD i (0, 0) ∈ ps := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
              exact List.getElem_mem hi
            exact hsub _ hm
          have ha := hl 0 (by omega); have hb := hl 1 (by omega); have hc := hl 2 (by omega)
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
          · have := h0 0 (by omega) 1 (by omega) (ha.trans hb.symm); omega
          · have := h0 0 (by omega) 1 (by omega) (ha.trans hb.symm); omega
          · have := h0 0 (by omega) 2 (by omega) (ha.trans hc.symm); omega
          · have := h0 1 (by omega) 2 (by omega) (hb.trans hc.symm); omega
          · have := h0 1 (by omega) 2 (by omega) (hb.trans hc.symm); omega
          · have := h0 0 (by omega) 2 (by omega) (ha.trans hc.symm); omega
          · have := h0 0 (by omega) 1 (by omega) (ha.trans hb.symm); omega
          · have := h0 0 (by omega) 1 (by omega) (ha.trans hb.symm); omega
        omega
      obtain ⟨⟨d3, p3⟩, hdp3_mem, hd3_1, hd3_2⟩ := hd3_ex
      have ⟨hd3, hp3, hpu3⟩ := occ_mem_spec u hu (d3, p3) hdp3_mem
      have hcl3 : clHasVar d3 u = true := by
        unfold clHasVar; simp only [Bool.or_eq_true, beq_iff_eq]
        match p3 with
        | 0 => exact Or.inl (Or.inl hpu3)
        | 1 => exact Or.inl (Or.inr hpu3)
        | 2 => exact Or.inr hpu3
      have hnd3 : ctx.isDup d3 = false := hother d3 hd3 hcl3 hd3_1 hd3_2
      have ⟨hψ3_lt, hφψ3⟩ := ctx.hψ_spec d3 hd3
      let v0 := ctx.varAtC (ctx.ψ d3) p3
      have hv0_lt : v0 < ctx.L := ctx.varAtC_lt (ctx.ψ d3) p3 hψ3_lt hp3
      have hfu0 : ctx.f v0 / 2 = u := by dsimp [v0]; rw [ctx.varAtC_f _ _ hψ3_lt hp3, hφψ3]; exact hpu3
      have hv0_mem : v0 ∈ ctx.pre u := List.mem_filter.mpr ⟨List.mem_range.mpr hv0_lt, beq_iff_eq.mpr hfu0⟩
      have hv0_len2 := hall2 v0 hv0_mem
      have hψ3_in : ctx.ψ d3 ∈ ctx.clausesOfVar v0 :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hψ3_lt, (ctx.hasVar_iff _ _).mpr ⟨p3, hp3, rfl⟩⟩

      cases hf : ctx.clausesOfVar v0 with
      | nil => rw [hf] at hv0_len2; simp at hv0_len2
      | cons ca rest =>
        cases rest with
        | nil => rw [hf] at hv0_len2; simp at hv0_len2
        | cons cb rest2 =>
          cases rest2 with
          | cons _ _ => rw [hf] at hv0_len2; simp at hv0_len2
          | nil =>
            have hnd_cl : (ctx.clausesOfVar v0).Nodup := List.nodup_range.filter _
            rw [hf] at hnd_cl hψ3_in
            have hcab : ca ≠ cb := fun h => (List.nodup_cons.mp hnd_cl).1 (h ▸ List.mem_cons_self)
            have hex_other : ∃ c' < ctx.L, c' ≠ ctx.ψ d3 ∧ ctx.hasVar c' v0 = true ∧
                ∀ c < ctx.L, ctx.hasVar c v0 = true → c = ctx.ψ d3 ∨ c = c' := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ3_in
              rcases hψ3_in with rfl | rfl
              · have hcb_m : cb ∈ ctx.clausesOfVar v0 := by rw [hf]; simp
                exact ⟨cb, List.mem_range.mp (List.mem_filter.mp hcb_m).1, Ne.symm hcab,
                  (List.mem_filter.mp hcb_m).2, fun c hc hvc => by
                    have hm : c ∈ ctx.clausesOfVar v0 := List.mem_filter.mpr ⟨List.mem_range.mpr hc, hvc⟩
                    rw [hf] at hm; simpa using hm⟩
              · have hca_m : ca ∈ ctx.clausesOfVar v0 := by rw [hf]; simp
                exact ⟨ca, List.mem_range.mp (List.mem_filter.mp hca_m).1, hcab,
                  (List.mem_filter.mp hca_m).2, fun c hc hvc => by
                    have hm : c ∈ ctx.clausesOfVar v0 := List.mem_filter.mpr ⟨List.mem_range.mpr hc, hvc⟩
                    rw [hf] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with h | h; exact Or.inr h; exact Or.inl h⟩
            obtain ⟨c', hc'_lt, hc'_ne, hc'_v, honly2⟩ := hex_other
            have hφc'_lt := (ctx.hφ_spec c' hc'_lt).1
            have hφc'_ne3 : ctx.φ c' ≠ d3 := fun h => hc'_ne (by rw [← h]; exact ctx.uniq_pre c' hc'_lt (by rw [h]; exact hnd3))
            have hclc' := ctx.hasVar_f c' v0 hc'_lt hc'_v; rw [hfu0] at hclc'
            by_cases h1 : ctx.φ c' = d1
            · exact ctx.sw1_kill u d3 d1 v0 hu hu1 hu2 hu3 (by omega) hd3 hd1 hd3_1 hcl3 hi1 (hno_exc d1)
                hv0_lt hfu0 hnd3
                (fun c hc hvc => by rcases honly2 c hc hvc with rfl | rfl; exact Or.inl hφψ3; exact Or.inr h1)
                ((ctx.hasVar_iff _ _).mpr ⟨p3, hp3, rfl⟩)
            · by_cases h2 : ctx.φ c' = d2
              · exact ctx.sw1_kill u d3 d2 v0 hu hu1 hu2 hu3 (by omega) hd3 hd2 hd3_2 hcl3 hi2 (hno_exc d2)
                  hv0_lt hfu0 hnd3
                  (fun c hc hvc => by rcases honly2 c hc hvc with rfl | rfl; exact Or.inl hφψ3; exact Or.inr h2)
                  ((ctx.hasVar_iff _ _).mpr ⟨p3, hp3, rfl⟩)
              ·
                have hclean : ∀ c < ctx.L, ctx.hasVar c v0 = true → ctx.isDup (ctx.φ c) = false := by
                  intro c hc hvc
                  rcases honly2 c hc hvc with hψ | hc'
                  · rw [hψ, hφψ3]; exact hnd3
                  · rw [hc']; exact hother (ctx.φ c') hφc'_lt hclc' h1 h2
                obtain ⟨p1, hp1, hpu1⟩ := unique_pos_of_clHasVar d1 u hd1 hi1
                have hm1 : (d1, p1) ∈ occList.getD u [] := by have := (occ_complete d1 p1 hd1 hp1).2; rwa [hpu1] at this
                have hne_v0 : ctx.varAtC (ctx.ψ d1) p1 ≠ v0 := by
                  intro h
                  have ⟨hψ1_lt, hφψ1⟩ := ctx.hψ_spec d1 hd1
                  have hvc := (ctx.hasVar_iff _ _).mpr ⟨p1, hp1, h⟩
                  rcases honly2 (ctx.ψ d1) hψ1_lt hvc with h3 | h3
                  · rw [h3] at hφψ1; exact hd3_1 (hφψ3.symm.trans hφψ1)
                  · rw [h3] at hφψ1; exact h1 hφψ1
                exact ctx.sw0_kill_pat u v0 hu hu1 hu2 hu3 hv0_lt hfu0 hclean ⟨(d1, p1), hm1, hne_v0⟩
    ·
      have hi2f : clHasVar d2 u = false := Bool.eq_false_iff.mpr hi2
      have hub : ubSimple u d1 d2 = if isExc1 u d1 then 2 else 1 := by unfold ubSimple; simp [hi1, hi2f]
      rw [hub]
      by_cases hexc : isExc1 u d1 = true
      · simp only [hexc, ↓reduceIte]

        have hdeg3 : (occList.getD u []).length = 3 := by
          have h : (List.range 31).all (fun u => !(u == 7 || u == 8 || u == 13 || u == 14) || (occList.getD u []).length == 3) = true := by
            decide +kernel
          have h1 := List.all_eq_true.mp h u (List.mem_range.mpr hu)
          unfold isExc1 at hexc
          have hu_in : (u == 7 || u == 8 || u == 13 || u == 14) = true := by
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hexc ⊢
            rcases hexc with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩
            · exact Or.inl (Or.inl (Or.inl h))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
          simp [hu_in] at h1; exact h1
        have hcl_le4 : (ctx.clausesWithU u).length ≤ 4 := by
          rw [ctx.clausesWithU_len u hu]
          obtain ⟨p1, hp1, hpu1⟩ := unique_pos_of_clHasVar d1 u hd1 hi1
          have hm1 : (d1, p1) ∈ occList.getD u [] := by have := (occ_complete d1 p1 hd1 hp1).2; rwa [hpu1] at this
          have hperm := (List.perm_cons_erase hm1).symm
          rw [← perm_sum_eq (hperm.map (fun dp => ctx.cnt dp.1)), List.map_cons, List.sum_cons, hcnt1]
          have hrest : (((occList.getD u []).erase (d1, p1)).map (fun dp => ctx.cnt dp.1)).sum =
              ((occList.getD u []).erase (d1, p1)).length := by
            apply sum_eq_one
            intro dp hdp
            have hdp_mem := List.mem_of_mem_erase hdp
            have ⟨hdp1, hdp2, hpu⟩ := occ_mem_spec u hu dp hdp_mem
            have hne1 : dp.1 ≠ d1 := by
              intro heq
              have hpeq : dp.2 = p1 := cl_var_distinct d1 dp.2 p1 hd1 hdp2 hp1 (by rw [heq] at hpu; exact hpu.trans hpu1.symm)
              have : dp = (d1, p1) := Prod.ext heq hpeq; subst this
              exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (occ_nodup u hu))).1 hdp
            have hcl_dp : clHasVar dp.1 u = true := by
              unfold clHasVar; simp only [Bool.or_eq_true, beq_iff_eq]
              match h2 : dp.2 with | 0 => rw [h2] at hpu; exact Or.inl (Or.inl hpu) | 1 => rw [h2] at hpu; exact Or.inl (Or.inr hpu) | 2 => rw [h2] at hpu; exact Or.inr hpu | _ + 3 => omega
            have hne2 : dp.1 ≠ d2 := fun heq => by rw [heq, hi2f] at hcl_dp; cases hcl_dp
            have hnd := hother dp.1 hdp1 hcl_dp hne1 hne2
            have hpos := ctx.cnt_pos dp.1 hdp1
            have hle1 : ¬ (1 < ctx.cnt dp.1) := fun hgt => by unfold isDup at hnd; rw [decide_eq_true hgt] at hnd; cases hnd
            omega
          rw [hrest]; have hl := hperm.length_eq; simp only [List.length_cons] at hl; omega
        have h2le := ctx.two_mul_pre_le_clausesWithU u hu; omega
      · have hexc_f : isExc1 u d1 = false := Bool.eq_false_iff.mpr hexc
        simp only [hexc_f, Bool.false_eq_true, ↓reduceIte]
        apply ctx.pre_le_one_of_one_dup u d1 hu hu1 hu2 hu3 hd1 hcnt1 _ hexc_f
        intro d hd hcl hne1
        have hne2 : d ≠ d2 := fun h => by rw [h, hi2f] at hcl; cases hcl
        exact hother d hd hcl hne1 hne2
  · have hi1f : clHasVar d1 u = false := Bool.eq_false_iff.mpr hi1
    by_cases hi2 : clHasVar d2 u = true
    ·
      have hub : ubSimple u d1 d2 = if isExc1 u d2 then 2 else 1 := by unfold ubSimple; simp [hi1f, hi2]
      rw [hub]
      by_cases hexc : isExc1 u d2 = true
      · simp only [hexc, ↓reduceIte]
        have hdeg3 : (occList.getD u []).length = 3 := by
          have h : (List.range 31).all (fun u => !(u == 7 || u == 8 || u == 13 || u == 14) || (occList.getD u []).length == 3) = true := by
            decide +kernel
          have h1 := List.all_eq_true.mp h u (List.mem_range.mpr hu)
          unfold isExc1 at hexc
          have hu_in : (u == 7 || u == 8 || u == 13 || u == 14) = true := by
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hexc ⊢
            rcases hexc with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩
            · exact Or.inl (Or.inl (Or.inl h))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
          simp [hu_in] at h1; exact h1
        have hcl_le4 : (ctx.clausesWithU u).length ≤ 4 := by
          rw [ctx.clausesWithU_len u hu]
          obtain ⟨p2, hp2, hpu2⟩ := unique_pos_of_clHasVar d2 u hd2 hi2
          have hm2 : (d2, p2) ∈ occList.getD u [] := by have := (occ_complete d2 p2 hd2 hp2).2; rwa [hpu2] at this
          have hperm := (List.perm_cons_erase hm2).symm
          rw [← perm_sum_eq (hperm.map (fun dp => ctx.cnt dp.1)), List.map_cons, List.sum_cons, hcnt2]
          have hrest : (((occList.getD u []).erase (d2, p2)).map (fun dp => ctx.cnt dp.1)).sum =
              ((occList.getD u []).erase (d2, p2)).length := by
            apply sum_eq_one
            intro dp hdp
            have hdp_mem := List.mem_of_mem_erase hdp
            have ⟨hdp1, hdp2, hpu⟩ := occ_mem_spec u hu dp hdp_mem
            have hne2 : dp.1 ≠ d2 := by
              intro heq
              have hpeq : dp.2 = p2 := cl_var_distinct d2 dp.2 p2 hd2 hdp2 hp2 (by rw [heq] at hpu; exact hpu.trans hpu2.symm)
              have : dp = (d2, p2) := Prod.ext heq hpeq; subst this
              exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (occ_nodup u hu))).1 hdp
            have hcl_dp : clHasVar dp.1 u = true := by
              unfold clHasVar; simp only [Bool.or_eq_true, beq_iff_eq]
              match h2 : dp.2 with | 0 => rw [h2] at hpu; exact Or.inl (Or.inl hpu) | 1 => rw [h2] at hpu; exact Or.inl (Or.inr hpu) | 2 => rw [h2] at hpu; exact Or.inr hpu | _ + 3 => omega
            have hne1 : dp.1 ≠ d1 := fun heq => by rw [heq, hi1f] at hcl_dp; cases hcl_dp
            have hnd := hother dp.1 hdp1 hcl_dp hne1 hne2
            have hpos := ctx.cnt_pos dp.1 hdp1
            have hle1 : ¬ (1 < ctx.cnt dp.1) := fun hgt => by unfold isDup at hnd; rw [decide_eq_true hgt] at hnd; cases hnd
            omega
          rw [hrest]; have hl := hperm.length_eq; simp only [List.length_cons] at hl; omega
        have h2le := ctx.two_mul_pre_le_clausesWithU u hu; omega
      · have hexc_f : isExc1 u d2 = false := Bool.eq_false_iff.mpr hexc
        simp only [hexc_f, Bool.false_eq_true, ↓reduceIte]
        apply ctx.pre_le_one_of_one_dup u d2 hu hu1 hu2 hu3 hd2 hcnt2 _ hexc_f
        intro d hd hcl hne2
        have hne1 : d ≠ d1 := fun h => by rw [h, hi1f] at hcl; cases hcl
        exact hother d hd hcl hne1 hne2
    ·
      have hi2f : clHasVar d2 u = false := Bool.eq_false_iff.mpr hi2
      have hub : ubSimple u d1 d2 = 1 := by unfold ubSimple; simp [hi1f, hi2f]
      rw [hub]
      apply ctx.sw0_bound u hu hu1 hu2 hu3
      intro d hd hcl
      have hne1 : d ≠ d1 := fun h => by rw [h, hi1f] at hcl; cases hcl
      have hne2 : d ≠ d2 := fun h => by rw [h, hi2f] at hcl; cases hcl
      exact hother d hd hcl hne1 hne2

noncomputable def preNonOnly (ctx : FoldCtx) (d1 u : Nat) : List Nat :=
  (ctx.pre u).filter (fun v => decide (∃ c < ctx.L, ctx.φ c ≠ d1 ∧ ctx.hasVar c v = true))

theorem preNonOnly_le_of_k2a (ctx : FoldCtx) (u d1 : Nat) (hu : u < 31)
    (hu1 : u ≠ 1) (hu2 : u ≠ 2) (hu3 : u ≠ 3)
    (hd1 : d1 < 34) (hother : ∀ d < 34, d ≠ d1 → ctx.isDup d = false) :
    (ctx.preNonOnly d1 u).length ≤ if clHasVar d1 u && isExc1 u d1 then 2 else 1 := by
  by_cases hd1u : clHasVar d1 u = false
  · simp only [hd1u, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hle := ctx.sw0_bound u hu hu1 hu2 hu3 (fun d hd hcl => hother d hd (fun h => by rw [h, hd1u] at hcl; cases hcl))
    have hsub : (ctx.preNonOnly d1 u).length ≤ (ctx.pre u).length := List.length_filter_le _ _
    omega
  · have hd1u_t : clHasVar d1 u = true := bool_eq_true_of_ne_false hd1u

    let nonD := (occList.getD u []).filter (fun dp => dp.1 != d1)
    have hnonD_len : nonD.length = (occList.getD u []).length - 1 := by
      obtain ⟨p1, hp1, hpu1⟩ := unique_pos_of_clHasVar d1 u hd1 hd1u_t
      have hm1 : (d1, p1) ∈ occList.getD u [] := by have := (occ_complete d1 p1 hd1 hp1).2; rwa [hpu1] at this
      have hperm := (List.perm_cons_erase hm1).symm
      have hf_perm : nonD.Perm (((d1, p1) :: (occList.getD u []).erase (d1, p1)).filter (fun dp => dp.1 != d1)) :=
        hperm.symm.filter _
      rw [hf_perm.length_eq, List.filter_cons]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hall : ((occList.getD u []).erase (d1, p1)).filter (fun dp => dp.1 != d1) = (occList.getD u []).erase (d1, p1) := by
        apply List.filter_eq_self.mpr
        intro dp hdp
        have hdp_mem := List.mem_of_mem_erase hdp
        have ⟨_, hdp2, hpu⟩ := occ_mem_spec u hu dp hdp_mem
        rw [bne_iff_ne]
        intro heq
        have hpeq : dp.2 = p1 := cl_var_distinct d1 dp.2 p1 hd1 hdp2 hp1 (by rw [heq] at hpu; exact hpu.trans hpu1.symm)
        have : dp = (d1, p1) := Prod.ext heq hpeq; subst this
        exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (occ_nodup u hu))).1 hdp
      rw [hall]
      have hl := hperm.length_eq; simp only [List.length_cons] at hl; omega

    have hsum_nonD : ((ctx.preNonOnly d1 u).map (fun v => (nonD.filter (fun dp => ctx.varAtC (ctx.ψ dp.1) dp.2 == v)).length)).sum ≤ nonD.length := by
      have hpart : ∀ (vs : List Nat), vs.Nodup →
          (nonD.filter (fun dp => vs.contains (ctx.varAtC (ctx.ψ dp.1) dp.2))).length =
          (vs.map (fun v => (nonD.filter (fun dp => ctx.varAtC (ctx.ψ dp.1) dp.2 == v)).length)).sum := by
        intro vs
        induction vs with
        | nil => intro _; simp
        | cons v vs ih =>
          intro hnd
          have hnot := (List.nodup_cons.mp hnd).1
          have hnd' := (List.nodup_cons.mp hnd).2
          rw [List.map_cons, List.sum_cons, ← ih hnd']
          have hsp : ∀ (xs : List (Nat × Nat)),
              (xs.filter (fun dp => (v :: vs).contains (ctx.varAtC (ctx.ψ dp.1) dp.2))).length =
              (xs.filter (fun dp => ctx.varAtC (ctx.ψ dp.1) dp.2 == v)).length +
              (xs.filter (fun dp => vs.contains (ctx.varAtC (ctx.ψ dp.1) dp.2))).length := by
            intro xs
            induction xs with
            | nil => rfl
            | cons x xs ihx =>
              rw [List.filter_cons, List.filter_cons, List.filter_cons]
              by_cases heq : ctx.varAtC (ctx.ψ x.1) x.2 = v
              · have hb1 : (ctx.varAtC (ctx.ψ x.1) x.2 == v) = true := beq_iff_eq.mpr heq
                have hb0 : (v :: vs).contains (ctx.varAtC (ctx.ψ x.1) x.2) = true :=
                  List.contains_iff_exists_mem_beq.mpr ⟨v, List.mem_cons_self, hb1⟩
                have hb3 : vs.contains (ctx.varAtC (ctx.ψ x.1) x.2) = false := by
                  cases h : vs.contains (ctx.varAtC (ctx.ψ x.1) x.2)
                  · rfl
                  · exfalso; obtain ⟨y, hy, hye⟩ := List.contains_iff_exists_mem_beq.mp h
                    rw [← beq_iff_eq.mp hye, heq] at hy; exact hnot hy
                simp only [hb0, hb1, hb3, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
              · have hb1 : (ctx.varAtC (ctx.ψ x.1) x.2 == v) = false := beq_false_of_ne heq
                have hb0 : (v :: vs).contains (ctx.varAtC (ctx.ψ x.1) x.2) = vs.contains (ctx.varAtC (ctx.ψ x.1) x.2) := by
                  cases h : vs.contains (ctx.varAtC (ctx.ψ x.1) x.2)
                  · cases h2 : (v :: vs).contains (ctx.varAtC (ctx.ψ x.1) x.2)
                    · rfl
                    · exfalso; obtain ⟨y, hy, hye⟩ := List.contains_iff_exists_mem_beq.mp h2
                      rcases List.mem_cons.mp hy with rfl | hm
                      · exact heq (beq_iff_eq.mp hye)
                      · have : vs.contains (ctx.varAtC (ctx.ψ x.1) x.2) = true :=
                          List.contains_iff_exists_mem_beq.mpr ⟨y, hm, hye⟩
                        rw [h] at this; cases this
                  · obtain ⟨y, hy, hye⟩ := List.contains_iff_exists_mem_beq.mp h
                    exact List.contains_iff_exists_mem_beq.mpr ⟨y, List.mem_cons_of_mem v hy, hye⟩
                rw [hb0, hb1]
                cases vs.contains (ctx.varAtC (ctx.ψ x.1) x.2) <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
          exact hsp nonD
      rw [← hpart (ctx.preNonOnly d1 u) ((List.nodup_range.filter _).filter _)]
      exact List.length_filter_le _ _
    have hge1_each : ∀ v ∈ ctx.preNonOnly d1 u, 1 ≤ (nonD.filter (fun dp => ctx.varAtC (ctx.ψ dp.1) dp.2 == v)).length := by
      intro v hv
      have hvm := List.mem_filter.mp hv
      have hfu : ctx.f v / 2 = u := beq_iff_eq.mp (List.mem_filter.mp hvm.1).2
      obtain ⟨c, hc, hφne, hvc⟩ := of_decide_eq_true hvm.2
      have hφlt := (ctx.hφ_spec c hc).1
      have hc_eq : c = ctx.ψ (ctx.φ c) := ctx.uniq_pre c hc (hother (ctx.φ c) hφlt hφne)
      obtain ⟨p, hp, heqp⟩ := (ctx.hasVar_iff c v).mp hvc
      have hpu : (clList.getD (ctx.φ c) []).getD p 0 / 2 = u := by
        have hf := ctx.varAtC_f c p hc hp; rw [heqp, hfu] at hf; exact hf.symm
      have hmem_occ : (ctx.φ c, p) ∈ occList.getD u [] := by
        have := (occ_complete (ctx.φ c) p hφlt hp).2; rwa [hpu] at this
      have hmem_nonD : (ctx.φ c, p) ∈ nonD := List.mem_filter.mpr ⟨hmem_occ, bne_iff_ne.mpr hφne⟩
      have hmem_f : (ctx.φ c, p) ∈ nonD.filter (fun dp => ctx.varAtC (ctx.ψ dp.1) dp.2 == v) := by
        apply List.mem_filter.mpr
        refine ⟨hmem_nonD, beq_iff_eq.mpr ?_⟩
        rw [← hc_eq]; exact heqp
      cases hf : nonD.filter (fun dp => ctx.varAtC (ctx.ψ dp.1) dp.2 == v) with
      | nil => rw [hf] at hmem_f; cases hmem_f
      | cons _ _ => simp
    have hle_nonD : (ctx.preNonOnly d1 u).length ≤ nonD.length := by
      have h1 := sum_ge_const (fun v => (nonD.filter (fun dp => ctx.varAtC (ctx.ψ dp.1) dp.2 == v)).length) 1 (ctx.preNonOnly d1 u) hge1_each
      omega
    have hdeg_le4 : (occList.getD u []).length ≤ 4 := by
      have h : (List.range 31).all (fun u => u == 1 || u == 2 || u == 3 || (occList.getD u []).length ≤ 4) = true := by
        decide +kernel
      have h1 := List.all_eq_true.mp h u (List.mem_range.mpr hu)
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      rcases h1 with ((h1 | h1) | h1) | h1
      · exact absurd h1 hu1
      · exact absurd h1 hu2
      · exact absurd h1 hu3
      · exact h1
    by_cases hexc : isExc1 u d1 = true
    · simp only [hd1u_t, hexc, Bool.and_self, ↓reduceIte]
      have hdeg3 : (occList.getD u []).length = 3 := by
        have h : (List.range 31).all (fun u => !(u == 7 || u == 8 || u == 13 || u == 14) || (occList.getD u []).length == 3) = true := by
          decide +kernel
        have h1 := List.all_eq_true.mp h u (List.mem_range.mpr hu)
        unfold isExc1 at hexc
        have hu_in : (u == 7 || u == 8 || u == 13 || u == 14) = true := by
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hexc ⊢
          rcases hexc with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        simp [hu_in] at h1; exact h1
      omega
    · have hexc_f : isExc1 u d1 = false := Bool.eq_false_iff.mpr hexc
      simp only [hd1u_t, hexc_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      apply Classical.byContradiction; intro hgt
      have hge2 : 2 ≤ (ctx.preNonOnly d1 u).length := by omega

      have hex1 : ∃ v0 ∈ ctx.preNonOnly d1 u, (nonD.filter (fun dp => ctx.varAtC (ctx.ψ dp.1) dp.2 == v0)).length = 1 := by
        apply Classical.byContradiction; intro hno1
        let fcnt : Nat → Nat := fun v => (nonD.filter (fun dp => ctx.varAtC (ctx.ψ dp.1) dp.2 == v)).length
        have hge2_each : ∀ v ∈ ctx.preNonOnly d1 u, 2 ≤ fcnt v := by
          intro v hv
          have h1 := hge1_each v hv
          have hne1 : fcnt v ≠ 1 := fun h => hno1 ⟨v, hv, h⟩
          dsimp [fcnt] at hne1 ⊢; omega
        have h2 := sum_ge_const fcnt 2 (ctx.preNonOnly d1 u) hge2_each
        change ((ctx.preNonOnly d1 u).map fcnt).sum ≤ nonD.length at hsum_nonD
        omega
      obtain ⟨v0, hv0_mem, hv0_len1⟩ := hex1
      have hv0_pre := (List.mem_filter.mp hv0_mem).1
      have hv0_lt : v0 < ctx.L := List.mem_range.mp (List.mem_filter.mp hv0_pre).1
      have hfu0 : ctx.f v0 / 2 = u := beq_iff_eq.mp (List.mem_filter.mp hv0_pre).2
      cases hf : nonD.filter (fun dp => ctx.varAtC (ctx.ψ dp.1) dp.2 == v0) with
      | nil => rw [hf] at hv0_len1; simp at hv0_len1
      | cons dp0 rest =>
        cases rest with
        | cons _ _ => rw [hf] at hv0_len1; simp at hv0_len1
        | nil =>
          have hdp0_f : dp0 ∈ nonD.filter (fun dp => ctx.varAtC (ctx.ψ dp.1) dp.2 == v0) := by rw [hf]; simp
          have hdp0_nonD := (List.mem_filter.mp hdp0_f).1
          have hdp0_v : ctx.varAtC (ctx.ψ dp0.1) dp0.2 = v0 := beq_iff_eq.mp (List.mem_filter.mp hdp0_f).2
          have hdp0_occ := (List.mem_filter.mp hdp0_nonD).1
          have hdp0_ne : dp0.1 ≠ d1 := bne_iff_ne.mp (List.mem_filter.mp hdp0_nonD).2
          have ⟨hds, hps, hpu0⟩ := occ_mem_spec u hu dp0 hdp0_occ
          have hcl_ds : clHasVar dp0.1 u = true := by
            unfold clHasVar; simp only [Bool.or_eq_true, beq_iff_eq]
            match h2 : dp0.2 with
            | 0 => rw [h2] at hpu0; exact Or.inl (Or.inl hpu0)
            | 1 => rw [h2] at hpu0; exact Or.inl (Or.inr hpu0)
            | 2 => rw [h2] at hpu0; exact Or.inr hpu0
            | _ + 3 => omega
          have honly : ∀ c < ctx.L, ctx.hasVar c v0 = true → ctx.φ c = dp0.1 ∨ ctx.φ c = d1 := by
            intro c hc hvc
            by_cases hc1 : ctx.φ c = d1
            · exact Or.inr hc1
            · left
              have hφlt := (ctx.hφ_spec c hc).1
              have hc_eq := ctx.uniq_pre c hc (hother (ctx.φ c) hφlt hc1)
              obtain ⟨p, hp, heqp⟩ := (ctx.hasVar_iff c v0).mp hvc
              have hpu : (clList.getD (ctx.φ c) []).getD p 0 / 2 = u := by
                have hf2 := ctx.varAtC_f c p hc hp; rw [heqp, hfu0] at hf2; exact hf2.symm
              have hm_occ : (ctx.φ c, p) ∈ occList.getD u [] := by
                have := (occ_complete (ctx.φ c) p hφlt hp).2; rwa [hpu] at this
              have hm_nonD : (ctx.φ c, p) ∈ nonD := List.mem_filter.mpr ⟨hm_occ, bne_iff_ne.mpr hc1⟩
              have hm_f : (ctx.φ c, p) ∈ nonD.filter (fun dp => ctx.varAtC (ctx.ψ dp.1) dp.2 == v0) :=
                List.mem_filter.mpr ⟨hm_nonD, beq_iff_eq.mpr (by rw [← hc_eq]; exact heqp)⟩
              rw [hf] at hm_f; simp at hm_f
              exact congrArg Prod.fst hm_f
          exact ctx.sw1_kill u dp0.1 d1 v0 hu hu1 hu2 hu3 (by omega) hds hd1 hdp0_ne hcl_ds hd1u_t hexc_f
            hv0_lt hfu0 (hother dp0.1 hds hdp0_ne) honly ((ctx.hasVar_iff _ _).mpr ⟨dp0.2, hps, hdp0_v⟩)

end FoldCtx

namespace FoldCtx

def mapExtraIdx (extra : List Nat) (u j' : Nat) : Nat :=
  if j' < 34 then j'
  else match extra with
  | [d1, _] => if !clHasVar d1 u && j' == 34 then 35 else j'
  | _ => j'

theorem occU_map_eq_occM (extra : List Nat) (u : Nat) (hu : u < 31) (hex_len : extra.length ≤ 2)
    (hex_lt : ∀ d ∈ extra, d < 34) :
    (occU (extra.filter (clHasVar · u)) u).map (fun jp => (mapExtraIdx extra u jp.1, jp.2)) = occM extra u := by
  unfold occU occM
  rw [List.map_append]
  have hbase : (occList.getD u []).map (fun jp => (mapExtraIdx extra u jp.1, jp.2)) = occList.getD u [] := by
    apply list_map_eq_id
    intro jp hjp
    have hlt := (occ_mem_spec u hu jp hjp).1
    simp [mapExtraIdx, hlt]
  rw [hbase]
  congr 1
  have hr1 : List.range 1 = [0] := rfl
  have hr2 : List.range 2 = [0, 1] := rfl
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  have hfm_map : ∀ (f : Nat → Nat) (d k : Nat),
      ((List.range 3).filterMap (fun p => if (clList.getD d []).getD p 0 / 2 == u then some (k, p) else none)).map (fun jp => (f jp.1, jp.2)) =
      (List.range 3).filterMap (fun p => if (clList.getD d []).getD p 0 / 2 == u then some (f k, p) else none) := by
    intro f d k; rw [hr3]
    simp only [List.filterMap_cons, List.filterMap_nil]
    cases ((clList.getD d []).getD 0 0 / 2 == u) <;>
    cases ((clList.getD d []).getD 1 0 / 2 == u) <;>
    cases ((clList.getD d []).getD 2 0 / 2 == u) <;> rfl
  have hcl_empty : ∀ (d k : Nat), clHasVar d u = false →
      (List.range 3).filterMap (fun p => if (clList.getD d []).getD p 0 / 2 == u then some (k, p) else none) = [] := by
    intro d k hf
    unfold clHasVar at hf
    simp only [Bool.or_eq_false_iff] at hf
    rw [hr3]; simp only [List.filterMap_cons, List.filterMap_nil, hf.1.1, hf.1.2, hf.2, Bool.false_eq_true, ↓reduceIte]
  cases extra with
  | nil => simp
  | cons d1 t1 =>
    cases t1 with
    | nil =>
      cases hc1 : clHasVar d1 u
      · simp only [List.filter_cons, List.filter_nil, hc1, Bool.false_eq_true, ↓reduceIte,
                   List.length_cons, List.length_nil, hr1, List.range_zero, List.flatMap_cons, List.flatMap_nil,
                   List.append_nil, List.getD_cons_zero, List.map_nil]
        exact (hcl_empty d1 34 hc1).symm
      · simp only [List.filter_cons, List.filter_nil, hc1, ↓reduceIte, List.length_cons, List.length_nil, hr1,
                   List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getD_cons_zero]
        rw [hfm_map (mapExtraIdx [d1] u) d1 34]; rfl
    | cons d2 t2 =>
      cases t2 with
      | cons _ _ => simp at hex_len
      | nil =>
        cases hc1 : clHasVar d1 u <;> cases hc2 : clHasVar d2 u
        · simp only [List.filter_cons, List.filter_nil, hc1, hc2, Bool.false_eq_true, ↓reduceIte,
                     List.length_cons, List.length_nil, hr2, List.range_zero, List.flatMap_cons, List.flatMap_nil,
                     List.append_nil, List.getD_cons_zero, List.getD_cons_succ, List.map_nil]
          rw [hcl_empty d1 34 hc1, hcl_empty d2 35 hc2]; rfl
        · simp only [List.filter_cons, List.filter_nil, hc1, hc2, Bool.false_eq_true, ↓reduceIte,
                     List.length_cons, List.length_nil, hr1, hr2, List.flatMap_cons, List.flatMap_nil,
                     List.append_nil, List.getD_cons_zero, List.getD_cons_succ]
          rw [hcl_empty d1 34 hc1, List.nil_append, hfm_map (mapExtraIdx [d1, d2] u) d2 34]
          have hm : mapExtraIdx [d1, d2] u 34 = 35 := by simp [mapExtraIdx, hc1]
          rw [hm]
        · simp only [List.filter_cons, List.filter_nil, hc1, hc2, Bool.false_eq_true, ↓reduceIte,
                     List.length_cons, List.length_nil, hr1, hr2, List.flatMap_cons, List.flatMap_nil,
                     List.append_nil, List.getD_cons_zero, List.getD_cons_succ]
          rw [hcl_empty d2 35 hc2, List.append_nil, hfm_map (mapExtraIdx [d1, d2] u) d1 34]
          have hm : mapExtraIdx [d1, d2] u 34 = 34 := by simp [mapExtraIdx, hc1]
          rw [hm]
        · simp only [List.filter_cons, List.filter_nil, hc1, hc2, ↓reduceIte,
                     List.length_cons, List.length_nil, hr2, List.flatMap_cons, List.flatMap_nil,
                     List.append_nil, List.getD_cons_zero, List.getD_cons_succ, List.map_append]
          rw [hfm_map (mapExtraIdx [d1, d2] u) d1 34, hfm_map (mapExtraIdx [d1, d2] u) d2 35]
          have hm1 : mapExtraIdx [d1, d2] u 34 = 34 := by simp [mapExtraIdx, hc1]
          have hm2 : mapExtraIdx [d1, d2] u 35 = 35 := by simp [mapExtraIdx, hc1]
          rw [hm1, hm2]

theorem occU_spec (eu : List Nat) (u : Nat) (hu : u < 31) (heu : ∀ d ∈ eu, d < 34) :
    (∀ jp ∈ occU eu u, jp.1 < 34 + eu.length ∧ jp.2 < 3 ∧ (clList.getD (origU eu jp.1) []).getD jp.2 0 / 2 = u) ∧
    (∀ j < 34 + eu.length, ∀ p < 3, (clList.getD (origU eu j) []).getD p 0 / 2 = u → (j, p) ∈ occU eu u) ∧
    (occU eu u).Nodup := by
  refine ⟨?_, ?_, ?_⟩
  · intro jp hjp
    unfold occU at hjp
    rcases List.mem_append.mp hjp with hbase | hex
    · have ⟨h1, h2, h3⟩ := occ_mem_spec u hu jp hbase
      exact ⟨by omega, h2, by unfold origU; rw [if_pos h1]; exact h3⟩
    · rw [List.mem_flatMap] at hex
      obtain ⟨i, hi, hfm⟩ := hex
      rw [List.mem_range] at hi
      rw [List.mem_filterMap] at hfm
      obtain ⟨p, hp, hsome⟩ := hfm
      rw [List.mem_range] at hp
      by_cases heq : (clList.getD (eu.getD i 0) []).getD p 0 / 2 = u
      · rw [if_pos (beq_iff_eq.mpr heq)] at hsome
        injection hsome with hjp_eq
        subst hjp_eq
        refine ⟨by omega, hp, ?_⟩
        unfold origU; rw [if_neg (by omega)]; simpa using heq
      · rw [if_neg (by rw [beq_false_of_ne heq]; decide)] at hsome; cases hsome
  · intro j hj p hp hlu
    unfold occU
    rw [List.mem_append]
    by_cases hj34 : j < 34
    · left
      simp only [origU, hj34, ↓reduceIte] at hlu
      have := (occ_complete j p hj34 hp).2
      rwa [hlu] at this
    · right
      rw [List.mem_flatMap]
      refine ⟨j - 34, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_filterMap]
      refine ⟨p, List.mem_range.mpr hp, ?_⟩
      simp only [origU, hj34, ↓reduceIte] at hlu
      have hsub : 34 + (j - 34) = j := by omega
      simp only [hlu, hsub, beq_self_eq_true, ↓reduceIte]
  · unfold occU
    rw [List.nodup_append]
    refine ⟨occ_nodup u hu, ?_, ?_⟩
    · have hex_nd : ∀ (is : List Nat), is.Nodup → (∀ i ∈ is, i < eu.length) →
          (is.flatMap (fun i =>
            let d := eu.getD i 0
            let cl := clList.getD d []
            (List.range 3).filterMap (fun p => if cl.getD p 0 / 2 == u then some (34 + i, p) else none))).Nodup := by
        intro is
        induction is with
        | nil => intro _ _; simp
        | cons i is ih =>
          intro hnd hlt
          rw [List.flatMap_cons, List.nodup_append]
          have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
          refine ⟨?_, ih hnd' (fun x hx => hlt x (List.mem_cons_of_mem _ hx)), ?_⟩
          · rw [show List.range 3 = [0, 1, 2] from rfl]
            simp only [List.filterMap_cons, List.filterMap_nil]
            cases ((clList.getD (eu.getD i 0) []).getD 0 0 / 2 == u) <;>
            cases ((clList.getD (eu.getD i 0) []).getD 1 0 / 2 == u) <;>
            cases ((clList.getD (eu.getD i 0) []).getD 2 0 / 2 == u) <;> simp
          · intro a ha b hb heq
            subst heq
            rw [List.mem_filterMap] at ha
            obtain ⟨p1, _, hs1⟩ := ha
            rw [List.mem_flatMap] at hb
            obtain ⟨j, hj, hfm2⟩ := hb
            rw [List.mem_filterMap] at hfm2
            obtain ⟨p2, _, hs2⟩ := hfm2
            by_cases h1b : ((clList.getD (eu.getD i 0) []).getD p1 0 / 2 == u) = true
            · rw [if_pos h1b] at hs1
              by_cases h2b : ((clList.getD (eu.getD j 0) []).getD p2 0 / 2 == u) = true
              · rw [if_pos h2b] at hs2
                injection hs1 with h1; injection hs2 with h2
                have hf1 := congrArg Prod.fst (h1.trans h2.symm)
                have hij : i = j := by omega
                subst hij; exact hnot hj
              · rw [if_neg h2b] at hs2; cases hs2
            · rw [if_neg h1b] at hs1; cases hs1
      exact hex_nd (List.range eu.length) List.nodup_range (fun i hi => List.mem_range.mp hi)
    · intro a ha b hb heq
      subst heq
      have h1 := (occ_mem_spec u hu a ha).1
      rw [List.mem_flatMap] at hb
      obtain ⟨i, _, hfm⟩ := hb
      rw [List.mem_filterMap] at hfm
      obtain ⟨p, _, hs⟩ := hfm
      by_cases hb' : ((clList.getD (eu.getD i 0) []).getD p 0 / 2 == u) = true
      · rw [if_pos hb'] at hs; injection hs with h2; have := congrArg Prod.fst h2; omega
      · rw [if_neg hb'] at hs; cases hs

theorem occM_len_le8 (extra : List Nat) (u : Nat) (hu : u < 31) (hex_len : extra.length ≤ 2)
    (hex_lt : ∀ d ∈ extra, d < 34) : (occM extra u).length ≤ 8 := by
  have h1 : (occList.getD u []).length ≤ 6 := by
    have h : (List.range 31).all (fun u => (occList.getD u []).length ≤ 6) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h u (List.mem_range.mpr hu))
  have hmap := occU_map_eq_occM extra u hu hex_len hex_lt
  rw [← hmap, List.length_map]
  unfold occU
  rw [List.length_append]
  have h2 : ∀ (is : List Nat), (∀ i ∈ is, i < (extra.filter (clHasVar · u)).length) →
      (is.flatMap (fun i =>
        let d := (extra.filter (clHasVar · u)).getD i 0
        let cl := clList.getD d []
        (List.range 3).filterMap (fun p => if cl.getD p 0 / 2 == u then some (34 + i, p) else none))).length ≤ is.length := by
    intro is
    induction is with
    | nil => intro _; simp
    | cons i is ih =>
      intro hlt
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have hi : i < (extra.filter (clHasVar · u)).length := hlt i List.mem_cons_self
      have hd_mem : (extra.filter (clHasVar · u)).getD i 0 ∈ extra := by
        have hget : (extra.filter (clHasVar · u)).getD i 0 ∈ extra.filter (clHasVar · u) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.getElem_mem hi
        exact (List.mem_filter.mp hget).1
      have hd_lt : (extra.filter (clHasVar · u)).getD i 0 < 34 := hex_lt _ hd_mem
      have hdist := cl_vars_lt_and_dist _ hd_lt
      have hle1 : ((List.range 3).filterMap (fun p =>
          if (clList.getD ((extra.filter (clHasVar · u)).getD i 0) []).getD p 0 / 2 == u then some (34 + i, p) else none)).length ≤ 1 := by
        rw [show List.range 3 = [0, 1, 2] from rfl]
        simp only [List.filterMap_cons, List.filterMap_nil]
        by_cases h0 : (clList.getD ((extra.filter (clHasVar · u)).getD i 0) []).getD 0 0 / 2 = u
        · have h1f : ((clList.getD ((extra.filter (clHasVar · u)).getD i 0) []).getD 1 0 / 2 == u) = false :=
            beq_false_of_ne (fun h => hdist.2.2.2.1 (h0.trans h.symm))
          have h2f : ((clList.getD ((extra.filter (clHasVar · u)).getD i 0) []).getD 2 0 / 2 == u) = false :=
            beq_false_of_ne (fun h => hdist.2.2.2.2.1 (h0.trans h.symm))
          simp only [beq_iff_eq.mpr h0, h1f, h2f, ↓reduceIte, Bool.false_eq_true, List.length_cons, List.length_nil]; omega
        · have h0f : ((clList.getD ((extra.filter (clHasVar · u)).getD i 0) []).getD 0 0 / 2 == u) = false := beq_false_of_ne h0
          by_cases h1 : (clList.getD ((extra.filter (clHasVar · u)).getD i 0) []).getD 1 0 / 2 = u
          · have h2f : ((clList.getD ((extra.filter (clHasVar · u)).getD i 0) []).getD 2 0 / 2 == u) = false :=
              beq_false_of_ne (fun h => hdist.2.2.2.2.2 (h1.trans h.symm))
            simp only [h0f, beq_iff_eq.mpr h1, h2f, ↓reduceIte, Bool.false_eq_true, List.length_cons, List.length_nil]; omega
          · have h1f : ((clList.getD ((extra.filter (clHasVar · u)).getD i 0) []).getD 1 0 / 2 == u) = false := beq_false_of_ne h1
            cases ((clList.getD ((extra.filter (clHasVar · u)).getD i 0) []).getD 2 0 / 2 == u) <;>
            simp only [h0f, h1f, ↓reduceIte, Bool.false_eq_true, List.length_cons, List.length_nil] <;> omega
      have hrec := ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
      dsimp only at hrec ⊢; omega
  have h3 := h2 (List.range (extra.filter (clHasVar · u)).length) (fun i hi => List.mem_range.mp hi)
  have h4 : (extra.filter (clHasVar · u)).length ≤ extra.length := List.length_filter_le _ _
  rw [List.length_range] at h3
  omega

end FoldCtx

namespace FoldCtx

theorem testBit_buildAllowMask (u mask : Nat) (vu : Bool) :
    ∀ (origs : List Nat) (base k : Nat),
      (buildAllowMask u mask vu base origs).testBit k =
        if base ≤ k ∧ k - base < origs.length then
          checkClauseConst u vu mask (clList.getD (origs.getD (k - base) 0) [])
        else false := by
  intro origs
  induction origs with
  | nil => intro base k; simp [buildAllowMask]
  | cons d rest ih =>
    intro base k
    unfold buildAllowMask
    rw [Nat.testBit_or, ih (base + 1) k]
    by_cases hkeq : k = base
    · subst hkeq
      simp only [Nat.le_refl, Nat.sub_self, List.length_cons, Nat.zero_lt_succ, and_self, ↓reduceIte,
                 List.getD_cons_zero]
      have hright : ¬ (k + 1 ≤ k ∧ k - (k + 1) < rest.length) := by omega
      simp only [hright, ↓reduceIte, Bool.or_false]
      cases hc : checkClauseConst u vu mask (clList.getD d [])
      · simp
      · simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_self]
    · have hleft : (if checkClauseConst u vu mask (clList.getD d []) = true then 1 <<< base else 0).testBit k = false := by
        split
        · simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, Ne.symm hkeq]
        · simp
      rw [hleft, Bool.false_or]
      by_cases hle : base + 1 ≤ k
      · have hle0 : base ≤ k := by omega
        have hsub : k - base = (k - (base + 1)) + 1 := by omega
        by_cases hlt : k - (base + 1) < rest.length
        · have hlt0 : k - (base + 1) + 1 < (d :: rest).length := by simp; omega
          simp only [hle, hlt, hle0, hsub, hlt0, and_self, ↓reduceIte, List.getD_cons_succ]
        · have hlt0 : ¬ (k - base < (d :: rest).length) := by simp; omega
          simp only [hle, hlt, hle0, hlt0, and_false, ↓reduceIte]
      · have hle0 : ¬ (base ≤ k) := by omega
        simp only [hle, hle0, false_and, ↓reduceIte]

theorem checkSbMasksCl_spec (u mask : Nat) :
    ∀ (base : Nat) (cls : List (List Nat)),
      checkSbMasksCl u mask base cls = true →
      ∀ i < cls.length,
        clHasVar (base + i) u = false → checkClauseConst u false mask (cls.getD i []) = true := by
  intro base cls
  induction cls generalizing base with
  | nil => intro _ i hi; simp at hi
  | cons cl rest ih =>
    intro h i hi hno
    unfold checkSbMasksCl at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero] at hno ⊢
      have h1 := h.1
      rw [hno, Bool.false_or] at h1
      exact h1
    | succ i' =>
      have hlt : i' < rest.length := by simp at hi; omega
      have hrec := ih (base + 1) h.2 i' hlt (by simpa [show base + 1 + i' = base + (i' + 1) by omega] using hno)
      simpa [List.getD_cons_succ] using hrec

theorem checkClauseConst_no_u (u : Nat) (vu1 vu2 : Bool) (mask : Nat) (d : Nat) (hd : d < 34)
    (hno : clHasVar d u = false) :
    checkClauseConst u vu1 mask (clList.getD d []) = checkClauseConst u vu2 mask (clList.getD d []) := by
  unfold clHasVar at hno
  simp only [Bool.or_eq_false_iff] at hno
  have hlen := cl_len3 d hd
  cases hcl : clList.getD d [] with
  | nil => rw [hcl] at hlen; simp at hlen
  | cons l0 t1 =>
    cases t1 with
    | nil => rw [hcl] at hlen; simp at hlen
    | cons l1 t2 =>
      cases t2 with
      | nil => rw [hcl] at hlen; simp at hlen
      | cons l2 t3 =>
        cases t3 with
        | cons _ _ => rw [hcl] at hlen; simp at hlen
        | nil =>
          rw [hcl] at hno
          simp only [List.getD_cons_zero, List.getD_cons_succ] at hno
          simp [checkClauseConst, evalLitConst, hno.1.1, hno.1.2, hno.2]

theorem sbUnitFast_mem_blks (ctx : FoldCtx) (u : Nat) (extra : List Nat) (allowD : Option Nat)
    (blks : List Nat) (idx : Nat → Nat) (v : Nat)
    (hu : u < 31) (hex_len : extra.length ≤ 2) (hex_lt : ∀ d ∈ extra, d < 34)
    (eu : List Nat) (adU : Option Nat)
    (heu_eq : eu = extra.filter (clHasVar · u))
    (hadU_eq : adU = match allowD with | some d => if clHasVar d u then some d else none | none => none)
    (hsb : checkSbUnitFast u eu adU blks = true)
    (hidx_lt : ∀ j < 34 + extra.length, idx j < ctx.L)
    (hidx_inj : ∀ j1 < 34 + extra.length, ∀ j2 < 34 + extra.length, idx j1 = idx j2 → j1 = j2)
    (hidx_φ : ∀ j < 34 + extra.length, ctx.φ (idx j) = origM extra j)
    (hidx_cov : ∀ c < ctx.L, clHasVar (ctx.φ c) u = true → ∃ j < 34 + extra.length, idx j = c)
    (hv_lt : v < ctx.L) (hfu : ctx.f v / 2 = u)
    (h_donly : ∀ d0 < 34, (∀ c < ctx.L, ctx.hasVar c v = true → ctx.φ c = d0) →
      allowD = some d0 ∧ (ctx.clausesOfVar v).length = 2) :
    let pat := buildPat (fun j p => ctx.varAtC (idx j) p) v (occM extra u) 0
    pat ∈ blks ∧ 0 < pat ∧ pat < (1 <<< (occM extra u).length) := by
  let psU := occU eu u
  let psM := occM extra u
  let idxU : Nat → Nat := fun j' => idx (mapExtraIdx extra u j')
  have hmap_occ : psU.map (fun jp => (mapExtraIdx extra u jp.1, jp.2)) = psM := by
    dsimp [psU, psM]; rw [heu_eq]; exact occU_map_eq_occM extra u hu hex_len hex_lt
  have heu_lt : ∀ d ∈ eu, d < 34 := fun d hd => by rw [heu_eq] at hd; exact hex_lt d (List.mem_filter.mp hd).1
  have ⟨hoccU_spec, hoccU_comp, hoccU_nd⟩ := occU_spec eu u hu heu_lt
  have hmap_prop : ∀ j' < 34 + eu.length,
      mapExtraIdx extra u j' < 34 + extra.length ∧ origM extra (mapExtraIdx extra u j') = origU eu j' := by
    intro j' hj'
    rw [heu_eq] at hj' ⊢
    by_cases h34 : j' < 34
    · simp [mapExtraIdx, origM, origU, h34]; omega
    · cases extra with
      | nil => simp at hj'; omega
      | cons d1 t1 =>
        cases t1 with
        | nil =>
          cases hc1 : clHasVar d1 u
          · simp [hc1] at hj'; omega
          · have hj34 : j' = 34 := by simp [hc1] at hj'; omega
            subst hj34; simp [mapExtraIdx, origM, origU, hc1]
        | cons d2 t2 =>
          cases t2 with
          | cons _ _ => simp at hex_len
          | nil =>
            cases hc1 : clHasVar d1 u <;> cases hc2 : clHasVar d2 u
            · simp [hc1, hc2] at hj'; omega
            · have hj34 : j' = 34 := by simp [hc1, hc2] at hj'; omega
              subst hj34; simp [mapExtraIdx, origM, origU, hc1, hc2]
            · have hj34 : j' = 34 := by simp [hc1, hc2] at hj'; omega
              subst hj34; simp [mapExtraIdx, origM, origU, hc1, hc2]
            · have hj_cases : j' = 34 ∨ j' = 35 := by simp [hc1, hc2] at hj'; omega
              rcases hj_cases with rfl | rfl <;> simp [mapExtraIdx, origM, origU, hc1, hc2]
  have hmap_inj : ∀ j1 < 34 + eu.length, ∀ j2 < 34 + eu.length,
      mapExtraIdx extra u j1 = mapExtraIdx extra u j2 → j1 = j2 := by
    intro j1 h1 j2 h2 heq
    rw [heu_eq] at h1 h2
    by_cases h1_34 : j1 < 34 <;> by_cases h2_34 : j2 < 34
    · simp [mapExtraIdx, h1_34, h2_34] at heq; exact heq
    · have hge34 : mapExtraIdx extra u j2 ≥ 34 := by
        unfold mapExtraIdx; rw [if_neg h2_34]
        cases extra with
        | nil => dsimp only; omega
        | cons d1 t1 => cases t1 with
          | nil => dsimp only; omega
          | cons d2 t2 => cases t2 with
            | nil => dsimp only; split <;> omega
            | cons _ _ => dsimp only; omega
      have h1_eq : mapExtraIdx extra u j1 = j1 := by simp [mapExtraIdx, h1_34]
      rw [h1_eq] at heq; omega
    · have hge34 : mapExtraIdx extra u j1 ≥ 34 := by
        unfold mapExtraIdx; rw [if_neg h1_34]
        cases extra with
        | nil => dsimp only; omega
        | cons d1 t1 => cases t1 with
          | nil => dsimp only; omega
          | cons d2 t2 => cases t2 with
            | nil => dsimp only; split <;> omega
            | cons _ _ => dsimp only; omega
      have h2_eq : mapExtraIdx extra u j2 = j2 := by simp [mapExtraIdx, h2_34]
      rw [h2_eq] at heq; omega
    · cases extra with
      | nil => simp at h1; omega
      | cons d1 t1 =>
        cases t1 with
        | nil => have : (List.filter (clHasVar · u) [d1]).length ≤ 1 := List.length_filter_le _ _; omega
        | cons d2 t2 =>
          cases t2 with
          | cons _ _ => simp at hex_len
          | nil =>
            cases hc1 : clHasVar d1 u <;> cases hc2 : clHasVar d2 u
            · simp [hc1, hc2] at h1; omega
            · simp [hc1, hc2] at h1 h2; omega
            · simp [hc1, hc2] at h1 h2; omega
            · simp [mapExtraIdx, h1_34, h2_34, hc1] at heq; exact heq
  have hpat_eq : buildPat (fun j p => ctx.varAtC (idx j) p) v psM 0 =
      buildPat (fun j' p => ctx.varAtC (idxU j') p) v psU 0 := by
    rw [← hmap_occ]
    suffices ∀ (xs : List (Nat × Nat)) (base : Nat),
        buildPat (fun j p => ctx.varAtC (idx j) p) v (xs.map (fun jp => (mapExtraIdx extra u jp.1, jp.2))) base =
        buildPat (fun j' p => ctx.varAtC (idxU j') p) v xs base from this psU 0
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons jp rest ih => intro base; simp [buildPat, idxU, ih (base + 1)]
  let pat := buildPat (fun j' p => ctx.varAtC (idxU j') p) v psU 0
  have hk_eq : psM.length = psU.length := by rw [← hmap_occ, List.length_map]
  have hk_le8 : psU.length ≤ 8 := by rw [← hk_eq]; exact occM_len_le8 extra u hu hex_len hex_lt
  have hpat_lt : pat < 1 <<< psU.length := by simpa [pat] using buildPat_lt (fun j' p => ctx.varAtC (idxU j') p) v psU 0
  have hpat_lt256 : pat < 256 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul] at hpat_lt
    exact Nat.lt_of_lt_of_le hpat_lt (Nat.pow_le_pow_right (by omega) hk_le8)
  have hidxU_cov : ∀ c < ctx.L, clHasVar (ctx.φ c) u = true → ∃ j' < 34 + eu.length, idxU j' = c := by
    intro c hc hcl
    rw [heu_eq]
    obtain ⟨j, hj, rfl⟩ := hidx_cov c hc hcl
    by_cases hj34 : j < 34
    · exact ⟨j, by omega, by simp [idxU, mapExtraIdx, hj34]⟩
    · cases extra with
      | nil => simp at hj; omega
      | cons d1 t1 =>
        cases t1 with
        | nil =>
          have hj_eq : j = 34 := by simp at hj; omega
          subst hj_eq
          have hφ34 : ctx.φ (idx 34) = d1 := by rw [hidx_φ 34 hj]; simp [origM]
          rw [hφ34] at hcl
          exact ⟨34, by simp [hcl], by simp [idxU, mapExtraIdx]⟩
        | cons d2 t2 =>
          cases t2 with
          | cons _ _ => simp at hex_len
          | nil =>
            have hj_cases : j = 34 ∨ j = 35 := by simp at hj; omega
            rcases hj_cases with rfl | rfl
            · have hφ34 : ctx.φ (idx 34) = d1 := by rw [hidx_φ 34 hj]; simp [origM]
              rw [hφ34] at hcl
              exact ⟨34, by simp [hcl], by simp [idxU, mapExtraIdx, hcl]⟩
            · have hφ35 : ctx.φ (idx 35) = d2 := by rw [hidx_φ 35 hj]; simp [origM]
              rw [hφ35] at hcl
              cases hc1 : clHasVar d1 u
              · exact ⟨34, by simp [hc1, hcl], by simp [idxU, mapExtraIdx, hc1]⟩
              · exact ⟨35, by simp [hc1, hcl], by simp [idxU, mapExtraIdx, hc1]⟩
  have hbit_of_c : ∀ c < ctx.L, ctx.hasVar c v = true →
      ∃ i < psU.length, pat.testBit i = true ∧ idxU (psU.getD i (0, 0)).1 = c ∧ origU eu (psU.getD i (0, 0)).1 = ctx.φ c := by
    intro c hc hvc
    have hcl := ctx.hasVar_f c v hc hvc; rw [hfu] at hcl
    obtain ⟨j', hj', hidx_eq⟩ := hidxU_cov c hc hcl
    obtain ⟨p, hp, heqp⟩ := (ctx.hasVar_iff c v).mp hvc
    have ⟨hmap_lt, hmap_orig⟩ := hmap_prop j' hj'
    have hφc : ctx.φ c = origU eu j' := by rw [← hidx_eq]; dsimp [idxU]; rw [hidx_φ _ hmap_lt, hmap_orig]
    have hlu : (clList.getD (origU eu j') []).getD p 0 / 2 = u := by
      have hf := ctx.varAtC_f c p hc hp; rw [heqp, hfu, hφc] at hf; exact hf.symm
    have hmem : (j', p) ∈ psU := hoccU_comp j' hj' p hp hlu
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hgd : psU.getD i (0, 0) = (j', p) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact hget
    refine ⟨i, hi, ?_, by rw [hgd]; exact hidx_eq, by rw [hgd]; exact hφc.symm⟩
    dsimp [pat]; rw [testBit_buildPat0 _ _ _ i hi, hgd]; dsimp only
    rw [hidx_eq, heqp]; simp
  have hc_of_bit : ∀ i < psU.length, pat.testBit i = true →
      let jp := psU.getD i (0, 0)
      idxU jp.1 < ctx.L ∧ ctx.hasVar (idxU jp.1) v = true ∧ ctx.φ (idxU jp.1) = origU eu jp.1 := by
    intro i hi hbi
    dsimp [pat] at hbi; rw [testBit_buildPat0 _ _ _ i hi] at hbi
    have heqv : ctx.varAtC (idxU (psU.getD i (0, 0)).1) (psU.getD i (0, 0)).2 = v := of_decide_eq_true hbi
    have hmem : psU.getD i (0, 0) ∈ psU := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
    have ⟨hjp1, hjp2, _⟩ := hoccU_spec _ hmem
    have ⟨hmlt, hmorig⟩ := hmap_prop _ hjp1
    refine ⟨hidx_lt _ hmlt, (ctx.hasVar_iff _ _).mpr ⟨_, hjp2, heqv⟩, ?_⟩
    dsimp [idxU]; rw [hidx_φ _ hmlt, hmorig]
  have hpop_eq : popcount pat = (ctx.clausesOfVar v).length := by
    rw [popcount_eq_filter ⟨pat, hpat_lt256⟩]
    let bs := (List.range 8).filter (fun i => pat.testBit i)
    let f_map : Nat → Nat := fun i => idxU (psU.getD i (0, 0)).1
    have hsub1 : ∀ i ∈ bs, i < psU.length := by
      intro i hi
      have hbi : pat.testBit i = true := (List.mem_filter.mp hi).2
      apply Classical.byContradiction; intro hge
      have := testBit_false_of_lt_pow2 pat psU.length i hpat_lt (by omega)
      rw [hbi] at this; cases this
    have hnodup_map : (bs.map f_map).Nodup := by
      apply nodup_map_of_inj_on f_map bs (List.nodup_range.filter _)
      intro i1 hi1 i2 hi2 heq
      have h1lt := hsub1 i1 hi1; have h2lt := hsub1 i2 hi2
      have hm1 : psU.getD i1 (0, 0) ∈ psU := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1lt, Option.getD_some]; exact List.getElem_mem h1lt
      have hm2 : psU.getD i2 (0, 0) ∈ psU := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2lt, Option.getD_some]; exact List.getElem_mem h2lt
      have ⟨hjp1, hp1, hlu1⟩ := hoccU_spec _ hm1
      have ⟨hjp2, hp2, hlu2⟩ := hoccU_spec _ hm2
      have hmeq := hidx_inj _ (hmap_prop _ hjp1).1 _ (hmap_prop _ hjp2).1 heq
      have hfst := hmap_inj _ hjp1 _ hjp2 hmeq
      have hsnd : (psU.getD i1 (0, 0)).2 = (psU.getD i2 (0, 0)).2 := by
        have hd_lt : origU eu (psU.getD i1 (0, 0)).1 < 34 := by
          unfold origU; split
          · omega
          · have : (psU.getD i1 (0, 0)).1 - 34 < eu.length := by omega
            apply heu_lt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]; exact List.getElem_mem this
        rw [← hfst] at hlu2
        exact cl_var_distinct _ _ _ hd_lt hp1 hp2 (hlu1.trans hlu2.symm)
      have hpeq : psU.getD i1 (0, 0) = psU.getD i2 (0, 0) := Prod.ext hfst hsnd
      exact nodup_getD_inj (0, 0) psU hoccU_nd i1 h1lt i2 h2lt hpeq
    have hperm : (bs.map f_map).Perm (ctx.clausesOfVar v) := by
      unfold clausesOfVar
      rw [List.perm_ext_iff_of_nodup hnodup_map (List.nodup_range.filter _)]
      intro c
      constructor
      · intro hc
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
        have ⟨hclt, hvc, _⟩ := hc_of_bit i (hsub1 i hi) (List.mem_filter.mp hi).2
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hclt, hvc⟩
      · intro hc
        have hcm := List.mem_filter.mp hc
        obtain ⟨i, hilt, hbi, hfeq, _⟩ := hbit_of_c c (List.mem_range.mp hcm.1) hcm.2
        exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hbi⟩, hfeq⟩
    have := hperm.length_eq; rw [List.length_map] at this; exact this
  have hpop_ge2 : 2 ≤ popcount pat := by rw [hpop_eq]; exact ctx.clausesOfVar_len_ge2 v hv_lt
  have hpat_pos : 0 < pat := by
    apply Classical.byContradiction; intro h0; have : pat = 0 := by omega
    rw [this] at hpop_ge2
    have hpop0 : popcount 0 = 0 := by decide
    rw [hpop0] at hpop_ge2; omega
  let origs := psU.map (fun jp => origU eu jp.1)
  have hvalid : isValidPat origs adU pat = true := by
    unfold isValidPat
    have hnotlt : ¬ (popcount pat < 2) := by omega
    simp only [hnotlt, ↓reduceIte]
    cases hso : sameOrig origs pat with
    | none => rfl
    | some d0 =>
      have honly_d0 : ∀ c < ctx.L, ctx.hasVar c v = true → ctx.φ c = d0 := by
        intro c hc hvc
        obtain ⟨i, hi, hbi, _, hφc⟩ := hbit_of_c c hc hvc
        unfold sameOrig at hso
        have hlen_o : origs.length = psU.length := by simp [origs]
        have hmem_ds : origs.getD i 0 ∈ (List.range origs.length).filterMap (fun idx => if pat.testBit idx then some (origs.getD idx 0) else none) := by
          rw [List.mem_filterMap]
          exact ⟨i, List.mem_range.mpr (by omega), by simp [hbi]⟩
        cases hds : (List.range origs.length).filterMap (fun idx => if pat.testBit idx then some (origs.getD idx 0) else none) with
        | nil => rw [hds] at hmem_ds; cases hmem_ds
        | cons x rest =>
          rw [hds] at hso hmem_ds
          dsimp only at hso
          split at hso
          · next hall =>
            injection hso with hxd0; subst hxd0
            have hget_orig : origs.getD i 0 = origU eu (psU.getD i (0, 0)).1 := by
              dsimp [origs]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            rw [← hφc, ← hget_orig]
            rcases List.mem_cons.mp hmem_ds with h | h
            · exact h
            · exact beq_iff_eq.mp (List.all_eq_true.mp hall _ h)
          · cases hso
      obtain ⟨c0, hc0, _, _, _, hvc0, _⟩ := ctx.deg_ge_two v hv_lt
      have hd0_eq : ctx.φ c0 = d0 := honly_d0 c0 hc0 hvc0
      have hd0_lt : d0 < 34 := by rw [← hd0_eq]; exact (ctx.hφ_spec c0 hc0).1
      have hd0_u : clHasVar d0 u = true := by rw [← hd0_eq, ← hfu]; exact ctx.hasVar_f c0 v hc0 hvc0
      have ⟨had_eq, hlen2⟩ := h_donly d0 hd0_lt honly_d0
      have hadU_eq' : adU = some d0 := by rw [hadU_eq, had_eq]; dsimp only; rw [hd0_u]; rfl
      rw [hadU_eq']; simp [hpop_eq, hlen2]

  unfold checkSbUnitFast at hsb
  rw [Bool.and_eq_true] at hsb
  have hpat_chk := List.all_eq_true.mp hsb.2 pat (List.mem_range.mpr hpat_lt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, list_contains_iff_mem, List.any_eq_true, List.mem_map] at hpat_chk
  have hmem_blks : pat ∈ blks := by
    rcases hpat_chk with ((h0 | hinv) | hmem) | ⟨ab, ⟨mask, hmask_mem, rfl⟩, hkill⟩
    · omega
    · rw [hvalid] at hinv; cases hinv
    · exact hmem
    · exfalso

      let full := (1 <<< psU.length) - 1
      let a0 := buildAllowMask u mask false 0 origs
      let a1 := buildAllowMask u mask true 0 origs
      unfold patKilledBy at hkill
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hkill
      let b0 : Bool := if (pat &&& a0) == pat then false else true
      let b1 : Bool := if ((full - pat) &&& a0) == (full - pat) then false else true
      have hsub_pat : ∀ i < psU.length, pat.testBit i = true →
          checkClauseConst u b0 mask (clList.getD (origs.getD i 0) []) = true := by
        intro i hi hbi
        have hlen_o : origs.length = psU.length := by simp [origs]
        by_cases h0 : (pat &&& a0) = pat
        · have hb0 : b0 = false := by dsimp [b0]; simp [h0]
          rw [hb0]
          have h1 : (pat &&& a0).testBit i = true := by rw [h0]; exact hbi
          rw [Nat.testBit_and, hbi, Bool.true_and] at h1
          dsimp [a0] at h1; rw [testBit_buildAllowMask] at h1
          simpa [Nat.zero_le, Nat.sub_zero, show i < origs.length by omega] using h1
        · have hb0 : b0 = true := by dsimp [b0]; simp [beq_false_of_ne h0]
          have h1_eq : (pat &&& a1) = pat := by rcases hkill.1 with h | h; exact absurd h h0; exact h
          rw [hb0]
          have h1 : (pat &&& a1).testBit i = true := by rw [h1_eq]; exact hbi
          rw [Nat.testBit_and, hbi, Bool.true_and] at h1
          dsimp [a1] at h1; rw [testBit_buildAllowMask] at h1
          simpa [Nat.zero_le, Nat.sub_zero, show i < origs.length by omega] using h1
      have hsub_comp : ∀ i < psU.length, pat.testBit i = false →
          checkClauseConst u b1 mask (clList.getD (origs.getD i 0) []) = true := by
        intro i hi hbi
        have hlen_o : origs.length = psU.length := by simp [origs]
        have hcomp_bit : (full - pat).testBit i = true := by
          have hsub_f : ∀ b, pat.testBit b = true → full.testBit b = true := by
            intro b hb
            have hblt : b < psU.length := by
              apply Classical.byContradiction; intro hge; have := testBit_false_of_lt_pow2 pat psU.length b hpat_lt (by omega); rw [hb] at this; cases this
            dsimp [full]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact testBit_two_pow_sub_one_lt hblt
          rw [sub_eq_xor_of_subset full pat hsub_f, Nat.testBit_xor, hbi]
          have hf_t : full.testBit i = true := by
            dsimp [full]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact testBit_two_pow_sub_one_lt hi
          rw [hf_t]; rfl
        by_cases h0 : ((full - pat) &&& a0) = full - pat
        · have hb1 : b1 = false := by dsimp [b1]; simp [h0]
          rw [hb1]
          have h1 : ((full - pat) &&& a0).testBit i = true := by rw [h0]; exact hcomp_bit
          rw [Nat.testBit_and, hcomp_bit, Bool.true_and] at h1
          dsimp [a0] at h1; rw [testBit_buildAllowMask] at h1
          simpa [Nat.zero_le, Nat.sub_zero, show i < origs.length by omega] using h1
        · have hb1 : b1 = true := by dsimp [b1]; simp [beq_false_of_ne h0]
          have h1_eq : ((full - pat) &&& a1) = full - pat := by rcases hkill.2 with h | h; exact absurd h h0; exact h
          rw [hb1]
          have h1 : ((full - pat) &&& a1).testBit i = true := by rw [h1_eq]; exact hcomp_bit
          rw [Nat.testBit_and, hcomp_bit, Bool.true_and] at h1
          dsimp [a1] at h1; rw [testBit_buildAllowMask] at h1
          simpa [Nat.zero_le, Nat.sub_zero, show i < origs.length by omega] using h1
      have hmask_cl : checkSbMasksCl u mask 0 clList = true := by
        have h := h_sb_masks; unfold checkAllSbMasks at h
        exact List.all_eq_true.mp (List.all_eq_true.mp h u (List.mem_range.mpr hu)) mask hmask_mem
      apply ctx.pullback_unsat (fun w => if w = v then b0 else if ctx.f w / 2 = u then b1 else mask.testBit (ctx.f w / 2))
      intro c hc d hd hmap
      have hφeq : ctx.φ c = d := cl_dist _ _ (ctx.hφ_spec c hc).1 hd ((ctx.hφ_spec c hc).2.symm.trans hmap)
      by_cases hclu : clHasVar d u = true
      · obtain ⟨j', hj', hidx_eq⟩ := hidxU_cov c hc (by rw [hφeq]; exact hclu)
        obtain ⟨p0, hp0, hlu0⟩ := unique_pos_of_clHasVar d u hd hclu
        have ⟨hmlt, hmorig⟩ := hmap_prop j' hj'
        have horig_eq : origU eu j' = d := by rw [← hφeq, ← hidx_eq]; dsimp [idxU]; rw [hidx_φ _ hmlt, hmorig]
        have hmem_occ : (j', p0) ∈ psU := hoccU_comp j' hj' p0 hp0 (by rw [horig_eq]; exact hlu0)
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem_occ
        have hgd : psU.getD i (0, 0) = (j', p0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact hget
        have horig_i : origs.getD i 0 = d := by
          dsimp [origs]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
          simp [hget, horig_eq]
        have hbit_i : pat.testBit i = decide (ctx.varAtC c p0 = v) := by
          dsimp [pat]; rw [testBit_buildPat0 _ _ _ i hi, hgd]; dsimp only; rw [hidx_eq]
        let vu : Bool := if pat.testBit i then b0 else b1
        have hcc : checkClauseConst u vu mask (clList.getD d []) = true := by
          dsimp [vu]; cases hbi : pat.testBit i
          · rw [← horig_i]; exact hsub_comp i hi hbi
          · rw [← horig_i]; exact hsub_pat i hi hbi
        have ⟨hlen3, hcs3⟩ := checkClauseConst_spec u vu mask (clList.getD d []) hcc
        rw [hlen3]; apply clauseSat3_to_fn
        have hlit : ∀ p < 3,
            ((if (ctx.Cp.getD c []).getD p 0 / 2 = v then b0 else if ctx.f ((ctx.Cp.getD c []).getD p 0 / 2) / 2 = u then b1 else mask.testBit (ctx.f ((ctx.Cp.getD c []).getD p 0 / 2) / 2)) !=
              ((clList.getD d []).getD p 0 % 2 == 1)) =
            evalLitConst u vu mask ((clList.getD d []).getD p 0) := by
          intro p hp
          have hfp := ctx.varAtC_f c p hc hp; rw [hφeq] at hfp
          dsimp [evalLitConst, varAtC] at hfp ⊢
          by_cases hlu : (clList.getD d []).getD p 0 / 2 = u
          · have hpeq : p = p0 := cl_var_distinct d p p0 hd hp hp0 (hlu.trans hlu0.symm)
            subst hpeq
            simp only [hlu, beq_self_eq_true, ↓reduceIte, hfp]
            dsimp [vu]; rw [hbit_i]; dsimp [varAtC]
            by_cases hveq : (ctx.Cp.getD c []).getD p 0 / 2 = v <;> simp [hveq]
          · have hlu_f : ((clList.getD d []).getD p 0 / 2 == u) = false := beq_false_of_ne hlu
            have hv_ne : (ctx.Cp.getD c []).getD p 0 / 2 ≠ v := fun h => by rw [h, hfu] at hfp; exact hlu hfp.symm
            have hfu_ne : ctx.f ((ctx.Cp.getD c []).getD p 0 / 2) / 2 ≠ u := by rw [hfp]; exact hlu
            simp only [hlu_f, hv_ne, hfu_ne, hfp, hlu, Bool.false_eq_true, ↓reduceIte]
        rw [hlit 0 (by omega), hlit 1 (by omega), hlit 2 (by omega)]; exact hcs3
      · have hclu_f : clHasVar d u = false := Bool.eq_false_iff.mpr hclu
        have hcc := checkSbMasksCl_spec u mask 0 clList hmask_cl d (by simpa [clList] using hd) (by simpa using hclu_f)
        have ⟨hlen3, hcs3⟩ := checkClauseConst_spec u false mask (clList.getD d []) hcc
        rw [hlen3]; apply clauseSat3_to_fn
        have hlit : ∀ p < 3,
            ((if (ctx.Cp.getD c []).getD p 0 / 2 = v then b0 else if ctx.f ((ctx.Cp.getD c []).getD p 0 / 2) / 2 = u then b1 else mask.testBit (ctx.f ((ctx.Cp.getD c []).getD p 0 / 2) / 2)) !=
              ((clList.getD d []).getD p 0 % 2 == 1)) =
            evalLitConst u false mask ((clList.getD d []).getD p 0) := by
          intro p hp
          have hlu_ne : (clList.getD d []).getD p 0 / 2 ≠ u := fun h => by
            have : clHasVar d u = true := by
              unfold clHasVar; simp only [Bool.or_eq_true, beq_iff_eq]
              match p with | 0 => exact Or.inl (Or.inl h) | 1 => exact Or.inl (Or.inr h) | 2 => exact Or.inr h
            rw [hclu_f] at this; cases this
          have hfp := ctx.varAtC_f c p hc hp; rw [hφeq] at hfp
          have hv_ne : (ctx.Cp.getD c []).getD p 0 / 2 ≠ v := fun h => by dsimp [varAtC] at hfp; rw [h, hfu] at hfp; exact hlu_ne hfp.symm
          have hfu_ne : ctx.f ((ctx.Cp.getD c []).getD p 0 / 2) / 2 ≠ u := by dsimp [varAtC] at hfp; rw [hfp]; exact hlu_ne
          dsimp [evalLitConst, varAtC] at hfp ⊢
          have hlu_f : ((clList.getD d []).getD p 0 / 2 == u) = false := beq_false_of_ne hlu_ne
          simp only [hlu_f, hv_ne, hfu_ne, hfp, hlu_ne, Bool.false_eq_true, ↓reduceIte]
        rw [hlit 0 (by omega), hlit 1 (by omega), hlit 2 (by omega)]; exact hcs3
  rw [hpat_eq, hk_eq]
  exact ⟨hmem_blks, hpat_pos, hpat_lt⟩

end FoldCtx

namespace FoldCtx

theorem occM_spec (extra : List Nat) (u : Nat) (hu : u < 31) (hex_lt : ∀ d ∈ extra, d < 34) :
    (∀ jp ∈ occM extra u, jp.1 < 34 + extra.length ∧ jp.2 < 3 ∧ (clList.getD (origM extra jp.1) []).getD jp.2 0 / 2 = u) ∧
    (∀ j < 34 + extra.length, ∀ p < 3, (clList.getD (origM extra j) []).getD p 0 / 2 = u → (j, p) ∈ occM extra u) ∧
    (occM extra u).Nodup := by

  exact occU_spec extra u hu hex_lt

theorem respects_of_perm {om : Nat} {Q P : List Nat} (hp : Q.Perm P) (h : respects om Q = true) :
    respects om P = true := by
  unfold respects at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro bm hbm
  exact h bm (hp.symm.subset hbm)

theorem hasIso3_of_perm {Q0 Q1 Q2 P0 P1 P2 : List Nat}
    (hp0 : Q0.Perm P0) (hp1 : Q1.Perm P1) (hp2 : Q2.Perm P2)
    (h : hasIso3 Q0 Q1 Q2 = true) : hasIso3 P0 P1 P2 = true := by
  unfold hasIso3 at h ⊢
  rw [List.any_eq_true] at h ⊢
  obtain ⟨bm, hbm, hcond⟩ := h
  simp only [Bool.and_eq_true, list_contains_iff_mem] at hcond ⊢
  exact ⟨bm, hp0.subset hbm, ⟨⟨hcond.1.1, hp1.subset hcond.1.2⟩, hp2.subset hcond.2⟩⟩

theorem countDOnly_eq_filter_len (d0 : Nat) (origs : List Nat) (f : Nat → Nat) (vs : List Nat) :
    countDOnly (some d0) origs (vs.map f) =
      (vs.filter (fun v => isDOnlyPat origs (some d0) (f v))).length := by
  unfold countDOnly
  have hf : ∀ (xs : List Nat) (acc : Nat),
      (xs.map f).foldl (fun a bm => if isDOnlyPat origs (some d0) bm then a + 1 else a) acc =
      acc + (xs.filter (fun v => isDOnlyPat origs (some d0) (f v))).length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, List.filter_cons]
      cases hb : isDOnlyPat origs (some d0) (f x)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih acc
      · simp only [↓reduceIte, List.length_cons]; rw [ih (acc + 1)]; omega
  simpa using hf vs 0

theorem checkCovers2_spec (bound maxD : Nat) (ps0 ps1 : List (Nat × Nat × List Nat)) (wits : List (Nat × List Nat))
    (hc : checkCovers2 bound maxD ps0 ps1 wits = true)
    (l0 d0 : Nat) (p0 : List Nat) (h0 : (l0, d0, p0) ∈ ps0)
    (l1 d1 : Nat) (p1 : List Nat) (h1 : (l1, d1, p1) ∈ ps1)
    (hsum : bound < l0 + l1) (hd : d0 + d1 ≤ maxD) :
    ∃ w ∈ wits, respects (w.2.getD 0 0) p0 = true ∧ respects (w.2.getD 1 0) p1 = true := by
  unfold checkCovers2 at hc
  have ha0 := List.all_eq_true.mp hc (l0, d0, p0) h0
  have hd0 : ¬ (d0 > maxD) := by omega
  simp only [hd0, ↓reduceIte] at ha0
  have ha1 := List.all_eq_true.mp ha0 (l1, d1, p1) h1
  have hns : ¬ (l0 + l1 ≤ bound ∨ d0 + d1 > maxD) := by omega
  simp only [Bool.or_eq_true, decide_eq_true_eq, hns, ↓reduceIte, List.any_eq_true, List.mem_filter, List.mem_map] at ha1
  obtain ⟨_, ⟨⟨w, hw, rfl⟩, hr0⟩, hr1⟩ := ha1
  exact ⟨w, hw, hr0, hr1⟩

theorem checkCovers3_spec (bound maxD : Nat) (forbidIso : Bool) (ps0 ps1 ps2 : List (Nat × Nat × List Nat)) (wits : List (Nat × List Nat))
    (hc : checkCovers3 bound maxD forbidIso ps0 ps1 ps2 wits = true)
    (l0 d0 : Nat) (p0 : List Nat) (h0 : (l0, d0, p0) ∈ ps0)
    (l1 d1 : Nat) (p1 : List Nat) (h1 : (l1, d1, p1) ∈ ps1)
    (l2 d2 : Nat) (p2 : List Nat) (h2 : (l2, d2, p2) ∈ ps2)
    (hsum : bound < l0 + l1 + l2) (hd : d0 + d1 + d2 ≤ maxD)
    (hiso : (forbidIso && hasIso3 p0 p1 p2) = false) :
    ∃ w ∈ wits, respects (w.2.getD 0 0) p0 = true ∧ respects (w.2.getD 1 0) p1 = true ∧ respects (w.2.getD 2 0) p2 = true := by
  unfold checkCovers3 at hc
  have ha0 := List.all_eq_true.mp hc (l0, d0, p0) h0
  have hd0 : ¬ (d0 > maxD) := by omega
  simp only [hd0, ↓reduceIte] at ha0
  have ha1 := List.all_eq_true.mp ha0 (l1, d1, p1) h1
  have hd01 : ¬ (d0 + d1 > maxD) := by omega
  simp only [hd01, ↓reduceIte] at ha1
  let l01 := l0 + l1
  let need := bound + 1 - l01
  let targets :=
    if l01 > bound then ps2
    else if need == 2 then ps2.filter fun x => x.1 ≥ 2
    else if need == 3 then ps2.filter fun x => x.1 ≥ 3
    else if need == 4 then ps2.filter fun x => x.1 ≥ 4
    else ps2.filter fun x => x.1 ≥ need
  have h2t : (l2, d2, p2) ∈ targets := by
    dsimp [targets, need, l01]
    split
    · exact h2
    · split
      · next h => exact List.mem_filter.mpr ⟨h2, decide_eq_true (by have := beq_iff_eq.mp h; omega)⟩
      · split
        · next h => exact List.mem_filter.mpr ⟨h2, decide_eq_true (by have := beq_iff_eq.mp h; omega)⟩
        · split
          · next h => exact List.mem_filter.mpr ⟨h2, decide_eq_true (by have := beq_iff_eq.mp h; omega)⟩
          · exact List.mem_filter.mpr ⟨h2, decide_eq_true (by omega)⟩
  have hne : targets.isEmpty = false := by
    cases ht : targets with
    | nil => rw [ht] at h2t; cases h2t
    | cons _ _ => rfl
  change (if targets.isEmpty = true then true else _) = true at ha1
  rw [hne] at ha1
  simp only [Bool.false_eq_true, ↓reduceIte] at ha1
  have ha2 := List.all_eq_true.mp ha1 (l2, d2, p2) h2t
  have hns : ¬ (l0 + l1 + l2 ≤ bound ∨ d0 + d1 + d2 > maxD) := by omega
  simp only [Bool.or_eq_true, decide_eq_true_eq, hns, hiso, Bool.false_eq_true, ↓reduceIte,
             List.any_eq_true, List.mem_filter, List.mem_map] at ha2
  obtain ⟨_, ⟨⟨⟨w, hw, rfl⟩, hr0⟩, hr1⟩, hr2⟩ := ha2
  exact ⟨w, hw, hr0, hr1, hr2⟩

theorem checkCovers4_spec (bound maxD : Nat) (ps0 ps1 ps2 ps3 : List (Nat × Nat × List Nat)) (wits : List (Nat × List Nat))
    (hc : checkCovers4 bound maxD ps0 ps1 ps2 ps3 wits = true)
    (l0 d0 : Nat) (p0 : List Nat) (h0 : (l0, d0, p0) ∈ ps0)
    (l1 d1 : Nat) (p1 : List Nat) (h1 : (l1, d1, p1) ∈ ps1)
    (l2 d2 : Nat) (p2 : List Nat) (h2 : (l2, d2, p2) ∈ ps2)
    (l3 d3 : Nat) (p3 : List Nat) (h3 : (l3, d3, p3) ∈ ps3)
    (hsum : bound < l0 + l1 + l2 + l3) (hd : d0 + d1 + d2 + d3 ≤ maxD) :
    ∃ w ∈ wits, respects (w.2.getD 0 0) p0 = true ∧ respects (w.2.getD 1 0) p1 = true ∧
                respects (w.2.getD 2 0) p2 = true ∧ respects (w.2.getD 3 0) p3 = true := by
  unfold checkCovers4 at hc
  have ha0 := List.all_eq_true.mp hc (l0, d0, p0) h0
  have hd0 : ¬ (d0 > maxD) := by omega
  simp only [hd0, ↓reduceIte] at ha0
  have ha1 := List.all_eq_true.mp ha0 (l1, d1, p1) h1
  have hd01 : ¬ (d0 + d1 > maxD) := by omega
  simp only [hd01, ↓reduceIte] at ha1
  have ha2 := List.all_eq_true.mp ha1 (l2, d2, p2) h2
  have hd012 : ¬ (d0 + d1 + d2 > maxD) := by omega
  simp only [hd012, ↓reduceIte] at ha2
  let l012 := l0 + l1 + l2
  let need := bound + 1 - l012
  let targets := if l012 > bound then ps3 else ps3.filter fun x => x.1 ≥ need
  have h3t : (l3, d3, p3) ∈ targets := by
    dsimp [targets, need, l012]
    split
    · exact h3
    · exact List.mem_filter.mpr ⟨h3, decide_eq_true (by omega)⟩
  have hne : targets.isEmpty = false := by
    cases ht : targets with
    | nil => rw [ht] at h3t; cases h3t
    | cons _ _ => rfl
  change (if targets.isEmpty = true then true else _) = true at ha2
  rw [hne] at ha2
  simp only [Bool.false_eq_true, ↓reduceIte] at ha2
  have ha3 := List.all_eq_true.mp ha2 (l3, d3, p3) h3t
  have hns : ¬ (l0 + l1 + l2 + l3 ≤ bound ∨ d0 + d1 + d2 + d3 > maxD) := by omega
  simp only [Bool.or_eq_true, decide_eq_true_eq, hns, ↓reduceIte,
             List.any_eq_true, List.mem_filter, List.mem_map] at ha3
  obtain ⟨_, ⟨⟨⟨⟨w, hw, rfl⟩, hr0⟩, hr1⟩, hr2⟩, hr3⟩ := ha3
  exact ⟨w, hw, hr0, hr1, hr2, hr3⟩

theorem multi_case_sound (ctx : FoldCtx) (spec : CaseSpec) (idx : Nat → Nat)
    (hcase : checkCase spec = true)
    (hex_len : spec.extra.length ≤ 2)
    (hidx_lt : ∀ j < 34 + spec.extra.length, idx j < ctx.L)
    (hidx_inj : ∀ j1 < 34 + spec.extra.length, ∀ j2 < 34 + spec.extra.length, idx j1 = idx j2 → j1 = j2)
    (hidx_φ : ∀ j < 34 + spec.extra.length, ctx.φ (idx j) = origM spec.extra j)
    (hidx_cov : ∀ u ∈ spec.vars, ∀ c < ctx.L, clHasVar (ctx.φ c) u = true → ∃ j < 34 + spec.extra.length, idx j = c)
    (hblks : ∀ vi < spec.vars.length, ∀ v ∈ ctx.pre (spec.vars.getD vi 0),
      let pat := buildPat (fun j p => ctx.varAtC (idx j) p) v (occM spec.extra (spec.vars.getD vi 0)) 0
      pat ∈ spec.blks.getD vi [] ∧ 0 < pat ∧ pat < (1 <<< (occM spec.extra (spec.vars.getD vi 0)).length))
    (hdonly_le : match spec.allowDOnly with
      | none => True
      | some d0 => ∀ v1 < ctx.L, ∀ v2 < ctx.L,
          (∀ c < ctx.L, ctx.hasVar c v1 = true → ctx.φ c = d0) →
          (∀ c < ctx.L, ctx.hasVar c v2 = true → ctx.φ c = d0) → v1 = v2) :
    (spec.vars.map (fun u => (ctx.pre u).length)).sum ≤ spec.bound := by
  apply Classical.byContradiction; intro hgt
  have hsum_gt : spec.bound < (spec.vars.map (fun u => (ctx.pre u).length)).sum := by omega

  unfold checkCase at hcase
  simp only [Bool.and_eq_true] at hcase
  have ⟨⟨⟨⟨hvars_lt, hex_lt_b⟩, hvars_dist⟩, hiso_meta⟩, hwits_ok⟩ := hcase.1
  have hcov_ok : checkCovers spec (spec.vars.map (occM spec.extra)) = true := hcase.2
  have hvars_lt' : ∀ u ∈ spec.vars, u < 31 := fun u hu => of_decide_eq_true (List.all_eq_true.mp hvars_lt u hu)
  have hex_lt' : ∀ d ∈ spec.extra, d < 34 := fun d hd => of_decide_eq_true (List.all_eq_true.mp hex_lt_b d hd)
  have hvars_nd : spec.vars.Nodup := by
    apply nodup_of_inj_getD 0
    intro i hi j hj heq
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hvars_dist i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h1
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd heq h1
  let occs := spec.vars.map (occM spec.extra)
  let patOf (vi v : Nat) : Nat := buildPat (fun j p => ctx.varAtC (idx j) p) v (occM spec.extra (spec.vars.getD vi 0)) 0
  let POf (vi : Nat) : List Nat := (ctx.pre (spec.vars.getD vi 0)).map (patOf vi)

  have hQ_ex : ∀ vi < spec.vars.length,
      ∃ Q ∈ genParts (spec.blks.getD vi []) (occs.getD vi []).length, Q.Perm (POf vi) := by
    intro vi hvi
    let u := spec.vars.getD vi 0
    have hu_mem : u ∈ spec.vars := by
      dsimp [u]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi, Option.getD_some]; exact List.getElem_mem hvi
    have hu_lt : u < 31 := hvars_lt' u hu_mem
    have hocc_eq : occs.getD vi [] = occM spec.extra u := by
      dsimp [occs, u]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hvi]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi]
    rw [hocc_eq]
    have hk_le8 : (occM spec.extra u).length ≤ 8 := occM_len_le8 spec.extra u hu_lt hex_len hex_lt'
    have ⟨hocc_spec, _, _⟩ := occM_spec spec.extra u hu_lt hex_lt'
    apply mem_genParts (spec.blks.getD vi []) (occM spec.extra u).length hk_le8 (POf vi)
    · intro bm hbm
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hbm
      exact hblks vi hvi v hv
    ·
      dsimp [POf]
      rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (List.nodup_range.filter _)
      intro v1 v2 _ _ hvne b hb ⟨hb1, hb2⟩
      dsimp [patOf] at hb1 hb2
      rw [testBit_buildPat0 _ _ _ b hb] at hb1 hb2
      exact hvne ((of_decide_eq_true hb1).symm.trans (of_decide_eq_true hb2))
    ·
      intro b hb
      let jp := (occM spec.extra u).getD b (0, 0)
      have hjp_mem : jp ∈ occM spec.extra u := by
        dsimp [jp]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]; exact List.getElem_mem hb
      have ⟨hj_lt, hp_lt, hlu⟩ := hocc_spec jp hjp_mem
      let v := ctx.varAtC (idx jp.1) jp.2
      have hv_lt : v < ctx.L := ctx.varAtC_lt (idx jp.1) jp.2 (hidx_lt jp.1 hj_lt) hp_lt
      have hfu : ctx.f v / 2 = u := by
        dsimp [v]; rw [ctx.varAtC_f _ _ (hidx_lt jp.1 hj_lt) hp_lt, hidx_φ jp.1 hj_lt]; exact hlu
      have hv_mem : v ∈ ctx.pre u := List.mem_filter.mpr ⟨List.mem_range.mpr hv_lt, beq_iff_eq.mpr hfu⟩
      refine ⟨patOf vi v, List.mem_map.mpr ⟨v, hv_mem, rfl⟩, ?_⟩
      dsimp [patOf]; rw [testBit_buildPat0 _ _ _ b hb]; simp [v, jp]

  have hdonly_imp : ∀ d0, spec.allowDOnly = some d0 → ∀ vi < spec.vars.length, ∀ v ∈ ctx.pre (spec.vars.getD vi 0),
      isDOnlyPat ((occs.getD vi []).map (fun jp => origM spec.extra jp.1)) (some d0) (patOf vi v) = true →
      ∀ c < ctx.L, ctx.hasVar c v = true → ctx.φ c = d0 := by
    intro d0 _ vi hvi v hv his c hc hvc
    let u := spec.vars.getD vi 0
    have hu_mem : u ∈ spec.vars := by
      dsimp [u]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi, Option.getD_some]; exact List.getElem_mem hvi
    have hu_lt : u < 31 := hvars_lt' u hu_mem
    have hocc_eq : occs.getD vi [] = occM spec.extra u := by
      dsimp [occs, u]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hvi]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi]
    rw [hocc_eq] at his
    have hfu : ctx.f v / 2 = u := beq_iff_eq.mp (List.mem_filter.mp hv).2
    have hcl := ctx.hasVar_f c v hc hvc; rw [hfu] at hcl
    obtain ⟨j, hj, hidx_eq⟩ := hidx_cov u hu_mem c hc hcl
    obtain ⟨p, hp, heqp⟩ := (ctx.hasVar_iff c v).mp hvc
    have hφc : ctx.φ c = origM spec.extra j := by rw [← hidx_eq]; exact hidx_φ j hj
    have hlu : (clList.getD (origM spec.extra j) []).getD p 0 / 2 = u := by
      have hf := ctx.varAtC_f c p hc hp; rw [heqp, hfu, hφc] at hf; exact hf.symm
    have hmem_occ : (j, p) ∈ occM spec.extra u := (occM_spec spec.extra u hu_lt hex_lt').2.1 j hj p hp hlu
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem_occ
    have hgd : (occM spec.extra u).getD i (0, 0) = (j, p) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact hget
    have hbi : (patOf vi v).testBit i = true := by
      dsimp [patOf]; rw [testBit_buildPat0 _ _ _ i hi, hgd]; dsimp only; rw [hidx_eq, heqp]; simp
    let origs := (occM spec.extra u).map (fun jp => origM spec.extra jp.1)
    unfold isDOnlyPat at his
    cases hso : sameOrig origs (patOf vi v) with
    | none => rw [hso] at his; cases his
    | some dx =>
      rw [hso] at his
      have hdx_eq : dx = d0 := beq_iff_eq.mp his
      subst hdx_eq
      unfold sameOrig at hso
      have hlen_o : origs.length = (occM spec.extra u).length := by simp [origs]
      have hmem_ds : origs.getD i 0 ∈ (List.range origs.length).filterMap (fun k => if (patOf vi v).testBit k then some (origs.getD k 0) else none) := by
        rw [List.mem_filterMap]
        exact ⟨i, List.mem_range.mpr (by omega), by simp [hbi]⟩
      cases hds : (List.range origs.length).filterMap (fun k => if (patOf vi v).testBit k then some (origs.getD k 0) else none) with
      | nil => rw [hds] at hmem_ds; cases hmem_ds
      | cons x rest =>
        rw [hds] at hso hmem_ds
        dsimp only at hso
        split at hso
        · next hall =>
          injection hso with hxd0; subst hxd0
          have hget_o : origs.getD i 0 = origM spec.extra j := by
            dsimp [origs]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
            simp [hget]
          rw [hφc, ← hget_o]
          rcases List.mem_cons.mp hmem_ds with h | h
          · exact h
          · exact beq_iff_eq.mp (List.all_eq_true.mp hall _ h)
        · cases hso

  have hdonly_sum_le : ((List.range spec.vars.length).map (fun vi =>
      countDOnly spec.allowDOnly ((occs.getD vi []).map (fun jp => origM spec.extra jp.1)) (POf vi))).sum ≤
      (if spec.allowDOnly.isSome then 1 else 0) := by
    cases had : spec.allowDOnly with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have h0 : ∀ vi ∈ List.range spec.vars.length, countDOnly none ((occs.getD vi []).map (fun jp => origM spec.extra jp.1)) (POf vi) = 0 := by
        intro _ _; rfl
      have : ∀ (xs : List Nat), (∀ x ∈ xs, countDOnly none ((occs.getD x []).map (fun jp => origM spec.extra jp.1)) (POf x) = 0) →
          (xs.map (fun x => countDOnly none ((occs.getD x []).map (fun jp => origM spec.extra jp.1)) (POf x))).sum = 0 := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro h
          rw [List.map_cons, List.sum_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      rw [this _ h0]; exact Nat.le_refl 0
    | some d0 =>
      simp only [Option.isSome_some, ↓reduceIte]
      rw [had] at hdonly_le

      let mkF (vi : Nat) := (ctx.pre (spec.vars.getD vi 0)).filter (fun v =>
        isDOnlyPat ((occs.getD vi []).map (fun jp => origM spec.extra jp.1)) (some d0) (patOf vi v))
      have hlen_eq : ((List.range spec.vars.length).map (fun vi =>
          countDOnly (some d0) ((occs.getD vi []).map (fun jp => origM spec.extra jp.1)) (POf vi))).sum =
          ((List.range spec.vars.length).flatMap mkF).length := by
        rw [List.length_flatMap]
        congr 1; apply List.map_congr_left
        intro vi _
        exact countDOnly_eq_filter_len d0 _ _ _
      rw [hlen_eq]

      have hflat_nd : ((List.range spec.vars.length).flatMap mkF).Nodup := by
        have hgo : ∀ (is : List Nat), is.Nodup → (∀ i ∈ is, i < spec.vars.length) → (is.flatMap mkF).Nodup := by
          intro is
          induction is with
          | nil => intro _ _; simp
          | cons i is ih =>
            intro hnd hlt
            rw [List.flatMap_cons, List.nodup_append]
            have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
            refine ⟨(List.nodup_range.filter _).filter _, ih hnd' (fun x hx => hlt x (List.mem_cons_of_mem _ hx)), ?_⟩
            intro a ha b hb heq
            subst heq
            rw [List.mem_flatMap] at hb
            obtain ⟨j, hj, hbj⟩ := hb
            have hfa : ctx.f a / 2 = spec.vars.getD i 0 := beq_iff_eq.mp (List.mem_filter.mp (List.mem_filter.mp ha).1).2
            have hfb : ctx.f a / 2 = spec.vars.getD j 0 := beq_iff_eq.mp (List.mem_filter.mp (List.mem_filter.mp hbj).1).2
            have hilt := hlt i List.mem_cons_self
            have hjlt := hlt j (List.mem_cons_of_mem _ hj)
            have hij : i = j := nodup_getD_inj 0 spec.vars hvars_nd i hilt j hjlt (hfa.symm.trans hfb)
            subst hij; exact hnot hj
        exact hgo (List.range spec.vars.length) List.nodup_range (fun i hi => List.mem_range.mp hi)
      cases hfl : (List.range spec.vars.length).flatMap mkF with
      | nil => simp
      | cons v1 rest =>
        cases rest with
        | nil => simp
        | cons v2 _ =>
          exfalso
          rw [hfl] at hflat_nd
          have hvne : v1 ≠ v2 := fun h => (List.nodup_cons.mp hflat_nd).1 (h ▸ List.mem_cons_self)
          have hm1 : v1 ∈ (List.range spec.vars.length).flatMap mkF := by rw [hfl]; simp
          have hm2 : v2 ∈ (List.range spec.vars.length).flatMap mkF := by rw [hfl]; simp
          obtain ⟨i1, hi1, hv1_m⟩ := List.mem_flatMap.mp hm1
          obtain ⟨i2, hi2, hv2_m⟩ := List.mem_flatMap.mp hm2
          have hv1_pre := (List.mem_filter.mp hv1_m).1
          have hv2_pre := (List.mem_filter.mp hv2_m).1
          have ho1 := hdonly_imp d0 had i1 (List.mem_range.mp hi1) v1 hv1_pre (List.mem_filter.mp hv1_m).2
          have ho2 := hdonly_imp d0 had i2 (List.mem_range.mp hi2) v2 hv2_pre (List.mem_filter.mp hv2_m).2
          exact hvne (hdonly_le v1 (List.mem_range.mp (List.mem_filter.mp hv1_pre).1) v2 (List.mem_range.mp (List.mem_filter.mp hv2_pre).1) ho1 ho2)

  have hno_iso_P : spec.forbidIso = true → hasIso3 (POf 0) (POf 1) (POf 2) = false := by
    intro hfi
    rw [hfi] at hiso_meta
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hiso_meta
    have ⟨⟨⟨⟨hvs123, hocc0⟩, hocc1⟩, hocc2⟩, hex123⟩ := hiso_meta
    cases hiso : hasIso3 (POf 0) (POf 1) (POf 2)
    · rfl
    · exfalso
      unfold hasIso3 at hiso
      rw [List.any_eq_true] at hiso
      obtain ⟨bm, hbm0, hcond⟩ := hiso
      simp only [Bool.and_eq_true, list_contains_iff_mem] at hcond
      have ⟨⟨⟨hpop2, hbit0⟩, hbm1⟩, hbm2⟩ := hcond

      obtain ⟨v1, hv1_pre, hv1_pat⟩ := List.mem_map.mp hbm0
      obtain ⟨v2, hv2_pre, hv2_pat⟩ := List.mem_map.mp hbm1
      obtain ⟨v3, hv3_pre, hv3_pat⟩ := List.mem_map.mp hbm2
      have hv1_lt : v1 < ctx.L := List.mem_range.mp (List.mem_filter.mp hv1_pre).1
      have hv2_lt : v2 < ctx.L := List.mem_range.mp (List.mem_filter.mp hv2_pre).1
      have hv3_lt : v3 < ctx.L := List.mem_range.mp (List.mem_filter.mp hv3_pre).1
      have hf1 : ctx.f v1 / 2 = 1 := by simpa [hvs123] using beq_iff_eq.mp (List.mem_filter.mp hv1_pre).2
      have hf2 : ctx.f v2 / 2 = 2 := by simpa [hvs123] using beq_iff_eq.mp (List.mem_filter.mp hv2_pre).2
      have hf3 : ctx.f v3 / 2 = 3 := by simpa [hvs123] using beq_iff_eq.mp (List.mem_filter.mp hv3_pre).2
      have hne12 : v1 ≠ v2 := fun h => by rw [h, hf2] at hf1; omega
      have hne13 : v1 ≠ v3 := fun h => by rw [h, hf3] at hf1; omega
      have hne23 : v2 ≠ v3 := fun h => by rw [h, hf3] at hf2; omega
      have hbm_lt64 : bm < 64 := by
        have hlt := (hblks 0 (by simp [hvs123]) v1 hv1_pre).2.2
        have hlen6 : (occM spec.extra (spec.vars.getD 0 0)).length = 6 := by
          have : occs.getD 0 [] = occM spec.extra (spec.vars.getD 0 0) := by simp [occs, hvs123]
          rw [← this, hocc0]; rfl
        rw [hlen6] at hlt; rw [← hv1_pat]; exact hlt
      obtain ⟨⟨a, ha6⟩, ⟨b, hb6⟩, hab, hbits⟩ := popcount2_spec ⟨bm, hbm_lt64⟩ hpop2
      have hab' : a < b := hab
      have ha_ne0 : a ≠ 0 := by
        intro ha0; subst ha0
        have hba := hbits ⟨0, by omega⟩; simp at hba
        have h00 : (bm &&& 1).testBit 0 = false := by rw [beq_iff_eq.mp hbit0]; simp
        rw [Nat.testBit_and, Nat.testBit_zero] at h00; rw [hba] at h00; simp at h00
      have hb_ne0 : b ≠ 0 := by omega

      let clOfBit : Nat → Nat := fun k => if k = 1 then 1 else if k = 2 then 2 else if k = 3 then 3 else if k = 4 then 34 else 35
      let bit3Of : Nat → Nat := fun k => if k = 1 then 0 else if k = 2 then 1 else if k = 3 then 2 else if k = 4 then 6 else 7
      let j1 := clOfBit a; let j2 := clOfBit b
      have hcl_dec : ∀ (k1 k2 : Fin 6), 1 ≤ k1.val → 1 ≤ k2.val →
          clOfBit k1.val < 36 ∧ bit3Of k1.val < 8 ∧ (clOfBit k1.val = clOfBit k2.val → k1.val = k2.val) := by
        decide
      have hex2 : spec.extra.length = 2 := by
        have h6 : (occM spec.extra 1).length = 6 := by
          have : occs.getD 0 [] = occM spec.extra 1 := by simp [occs, hvs123]
          rw [← this, hocc0]; rfl
        apply Classical.byContradiction; intro hne2
        have hle1 : spec.extra.length ≤ 1 := by omega
        cases hex : spec.extra with
        | nil => rw [hex] at h6; revert h6; decide +kernel
        | cons d1 t1 =>
          cases t1 with
          | cons _ _ => rw [hex] at hle1; simp at hle1
          | nil =>
            rw [hex] at h6
            have hd1 : d1 = 1 ∨ d1 = 2 ∨ d1 = 3 := by
              have := List.all_eq_true.mp hex123 d1 (by rw [hex]; simp)
              simp only [Bool.or_eq_true, beq_iff_eq] at this
              rcases this with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
            rcases hd1 with rfl | rfl | rfl <;> (revert h6; decide +kernel)
      have hj1_lt : j1 < 34 + spec.extra.length := by
        have h := (hcl_dec ⟨a, ha6⟩ ⟨a, ha6⟩ (by dsimp; omega) (by dsimp; omega)).1
        dsimp [j1] at h ⊢; omega
      have hj2_lt : j2 < 34 + spec.extra.length := by
        have h := (hcl_dec ⟨b, hb6⟩ ⟨b, hb6⟩ (by dsimp; omega) (by dsimp; omega)).1
        dsimp [j2] at h ⊢; omega
      have hj12 : j1 ≠ j2 := fun heq => by
        have h := (hcl_dec ⟨a, ha6⟩ ⟨b, hb6⟩ (by dsimp; omega) (by dsimp; omega)).2.2 heq
        dsimp at h; omega
      let c1 := idx j1; let c2 := idx j2
      have hc1_lt : c1 < ctx.L := hidx_lt j1 hj1_lt
      have hc2_lt : c2 < ctx.L := hidx_lt j2 hj2_lt
      have hc12 : c1 ≠ c2 := fun h => hj12 (hidx_inj j1 hj1_lt j2 hj2_lt h)

      have hocc_eq0 : occM spec.extra (spec.vars.getD 0 0) = [(0,1),(1,1),(2,1),(3,1),(34,1),(35,1)] := by
        have : occs.getD 0 [] = occM spec.extra (spec.vars.getD 0 0) := by simp [occs, hvs123]
        rw [← this, hocc0]
      have hocc_eq1 : occM spec.extra (spec.vars.getD 1 0) = [(0,2),(1,2),(2,2),(3,2),(34,2),(35,2)] := by
        have : occs.getD 1 [] = occM spec.extra (spec.vars.getD 1 0) := by simp [occs, hvs123]
        rw [← this, hocc1]
      have hocc_eq2 : occM spec.extra (spec.vars.getD 2 0) = [(1,0),(2,0),(3,0),(5,2),(30,2),(31,0),(34,0),(35,0)] := by
        have : occs.getD 2 [] = occM spec.extra (spec.vars.getD 2 0) := by simp [occs, hvs123]
        rw [← this, hocc2]
      have hget_at : ∀ k : Nat, 1 ≤ k → k < 6 → bm.testBit k = true →
          ctx.varAtC (idx (clOfBit k)) 0 = v3 ∧ ctx.varAtC (idx (clOfBit k)) 1 = v1 ∧ ctx.varAtC (idx (clOfBit k)) 2 = v2 := by
        intro k hk1 hk6 hbk
        have h1 : (patOf 0 v1).testBit k = true := by rw [hv1_pat]; exact hbk
        have h2 : (patOf 1 v2).testBit k = true := by rw [hv2_pat]; exact hbk
        have h3 : (patOf 2 v3).testBit (bit3Of k) = true := by
          rw [hv3_pat]
          have hm := mapMask12To3_spec ⟨bm, hbm_lt64⟩ hbit0
          match k with
          | 1 => exact hm.1.trans hbk
          | 2 => exact hm.2.1.trans hbk
          | 3 => exact hm.2.2.1.trans hbk
          | 4 => exact hm.2.2.2.2.2.2.1.trans hbk
          | 5 => exact hm.2.2.2.2.2.2.2.trans hbk
        dsimp [patOf] at h1 h2 h3
        rw [hocc_eq0] at h1; rw [hocc_eq1] at h2; rw [hocc_eq2] at h3
        rw [testBit_buildPat0 _ _ _ k (by simp; omega)] at h1
        rw [testBit_buildPat0 _ _ _ k (by simp; omega)] at h2
        rw [testBit_buildPat0 _ _ _ (bit3Of k) (by have := (hcl_dec ⟨k, hk6⟩ ⟨k, hk6⟩ hk1 hk1).2.1; simpa using this)] at h3
        match k with
        | 1 => exact ⟨of_decide_eq_true h3, of_decide_eq_true h1, of_decide_eq_true h2⟩
        | 2 => exact ⟨of_decide_eq_true h3, of_decide_eq_true h1, of_decide_eq_true h2⟩
        | 3 => exact ⟨of_decide_eq_true h3, of_decide_eq_true h1, of_decide_eq_true h2⟩
        | 4 => exact ⟨of_decide_eq_true h3, of_decide_eq_true h1, of_decide_eq_true h2⟩
        | 5 => exact ⟨of_decide_eq_true h3, of_decide_eq_true h1, of_decide_eq_true h2⟩
      have ⟨ha0, ha1, ha2⟩ := hget_at a (by omega) ha6 (by simpa using hbits ⟨a, ha6⟩)
      have ⟨hb0, hb1, hb2⟩ := hget_at b (by omega) hb6 (by simpa using hbits ⟨b, hb6⟩)

      have hout_u : ∀ (vi u v : Nat), vi < 3 → spec.vars.getD vi 0 = u → ctx.f v / 2 = u →
          (∀ i < (occM spec.extra u).length, (patOf vi v).testBit i = true →
            ((occM spec.extra u).getD i (0, 0)).1 = j1 ∨ ((occM spec.extra u).getD i (0, 0)).1 = j2) →
          ∀ c < ctx.L, c ≠ c1 → c ≠ c2 → ctx.hasVar c v = false := by
        intro vi u v hvi huv hfu hsub c hc hnc1 hnc2
        cases hvc : ctx.hasVar c v
        · rfl
        · exfalso
          have hcl := ctx.hasVar_f c v hc hvc; rw [hfu] at hcl
          have hu_mem : u ∈ spec.vars := by
            rw [← huv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hvs123]; simp; omega), Option.getD_some]
            exact List.getElem_mem _
          obtain ⟨j, hj, hidx_eq⟩ := hidx_cov u hu_mem c hc hcl
          obtain ⟨p, hp, heqp⟩ := (ctx.hasVar_iff c v).mp hvc
          have hlu : (clList.getD (origM spec.extra j) []).getD p 0 / 2 = u := by
            have hf := ctx.varAtC_f c p hc hp; rw [← hidx_eq] at hf; rw [hidx_φ j hj] at hf
            rw [hidx_eq, heqp, hfu] at hf; exact hf.symm
          have hu_lt : u < 31 := hvars_lt' u hu_mem
          have hmem := (occM_spec spec.extra u hu_lt hex_lt').2.1 j hj p hp hlu
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
          have hgd : (occM spec.extra u).getD i (0, 0) = (j, p) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact hget
          have hbi : (patOf vi v).testBit i = true := by
            dsimp [patOf]; rw [huv, testBit_buildPat0 _ _ _ i hi, hgd]; dsimp only; rw [hidx_eq, heqp]; simp
          rcases hsub i hi hbi with h | h
          · rw [hgd] at h; dsimp only at h; exact hnc1 (by rw [← hidx_eq, h])
          · rw [hgd] at h; dsimp only at h; exact hnc2 (by rw [← hidx_eq, h])
      have hout1 : ∀ c < ctx.L, c ≠ c1 → c ≠ c2 → ctx.hasVar c v1 = false := by
        apply hout_u 0 1 v1 (by omega) (by simp [hvs123]) hf1
        intro i hi hbi
        have h0_eq : occM spec.extra 1 = [(0,1),(1,1),(2,1),(3,1),(34,1),(35,1)] := by
          simpa [hvs123] using hocc_eq0
        rw [h0_eq] at hi ⊢; rw [hv1_pat] at hbi
        have hi6 : i < 6 := by simpa using hi
        have heq := hbits ⟨i, hi6⟩; rw [hbi] at heq
        have hab_i : i = a ∨ i = b := of_decide_eq_true heq.symm
        rcases hab_i with ha_i | hb_i
        · left; rw [ha_i]; dsimp [j1, clOfBit]; match a, ha_ne0, ha6 with | 1, _, _ => rfl | 2, _, _ => rfl | 3, _, _ => rfl | 4, _, _ => rfl | 5, _, _ => rfl
        · right; rw [hb_i]; dsimp [j2, clOfBit]; match b, hb_ne0, hb6 with | 1, _, _ => rfl | 2, _, _ => rfl | 3, _, _ => rfl | 4, _, _ => rfl | 5, _, _ => rfl
      have hout2 : ∀ c < ctx.L, c ≠ c1 → c ≠ c2 → ctx.hasVar c v2 = false := by
        apply hout_u 1 2 v2 (by omega) (by simp [hvs123]) hf2
        intro i hi hbi
        have h1_eq : occM spec.extra 2 = [(0,2),(1,2),(2,2),(3,2),(34,2),(35,2)] := by
          simpa [hvs123] using hocc_eq1
        rw [h1_eq] at hi ⊢; rw [hv2_pat] at hbi
        have hi6 : i < 6 := by simpa using hi
        have heq := hbits ⟨i, hi6⟩; rw [hbi] at heq
        have hab_i : i = a ∨ i = b := of_decide_eq_true heq.symm
        rcases hab_i with ha_i | hb_i
        · left; rw [ha_i]; dsimp [j1, clOfBit]; match a, ha_ne0, ha6 with | 1, _, _ => rfl | 2, _, _ => rfl | 3, _, _ => rfl | 4, _, _ => rfl | 5, _, _ => rfl
        · right; rw [hb_i]; dsimp [j2, clOfBit]; match b, hb_ne0, hb6 with | 1, _, _ => rfl | 2, _, _ => rfl | 3, _, _ => rfl | 4, _, _ => rfl | 5, _, _ => rfl
      have hout3 : ∀ c < ctx.L, c ≠ c1 → c ≠ c2 → ctx.hasVar c v3 = false := by
        apply hout_u 2 3 v3 (by omega) (by simp [hvs123]) hf3
        intro i hi hbi
        have h2_eq : occM spec.extra 3 = [(1,0),(2,0),(3,0),(5,2),(30,2),(31,0),(34,0),(35,0)] := by
          simpa [hvs123] using hocc_eq2
        rw [h2_eq] at hi ⊢; rw [hv3_pat] at hbi
        have hm := mapMask12To3_spec ⟨bm, hbm_lt64⟩ hbit0
        have hi8 : i < 8 := by simpa using hi
        have hk_of : ∀ k < 6, bm.testBit k = true → clOfBit k = j1 ∨ clOfBit k = j2 := by
          intro k hk6 hbk
          have heq := hbits ⟨k, hk6⟩; rw [hbk] at heq
          rcases of_decide_eq_true heq.symm with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
        match i with
        | 0 => rw [hm.1] at hbi; exact hk_of 1 (by omega) hbi
        | 1 => rw [hm.2.1] at hbi; exact hk_of 2 (by omega) hbi
        | 2 => rw [hm.2.2.1] at hbi; exact hk_of 3 (by omega) hbi
        | 3 => rw [hm.2.2.2.1] at hbi; cases hbi
        | 4 => rw [hm.2.2.2.2.1] at hbi; cases hbi
        | 5 => rw [hm.2.2.2.2.2.1] at hbi; cases hbi
        | 6 => rw [hm.2.2.2.2.2.2.1] at hbi; exact hk_of 4 (by omega) hbi
        | 7 => rw [hm.2.2.2.2.2.2.2] at hbi; exact hk_of 5 (by omega) hbi
      exact ctx.no_iso_pair c1 c2 v3 v1 v2 hc1_lt hc2_lt hc12 (Ne.symm hne13) (Ne.symm hne23) hne12
        ha0 ha1 ha2 hb0 hb1 hb2 (fun c hc h1 h2 => ⟨hout3 c hc h1 h2, hout1 c hc h1 h2, hout2 c hc h1 h2⟩)

  have hwit_ex : ∃ w ∈ spec.wits, ∀ vi < spec.vars.length, respects (w.2.getD vi 0) (POf vi) = true := by
    unfold checkCovers at hcov_ok
    dsimp only at hcov_ok
    match hlen_v : spec.vars.length with
    | 2 =>
      rw [hlen_v] at hcov_ok
      obtain ⟨Q0, hQ0, hp0⟩ := hQ_ex 0 (by omega)
      obtain ⟨Q1, hQ1, hp1⟩ := hQ_ex 1 (by omega)
      have hl0 : Q0.length = (ctx.pre (spec.vars.getD 0 0)).length := by rw [hp0.length_eq]; simp [POf]
      have hl1 : Q1.length = (ctx.pre (spec.vars.getD 1 0)).length := by rw [hp1.length_eq]; simp [POf]
      have hsum_v : (spec.vars.map (fun u => (ctx.pre u).length)).sum = Q0.length + Q1.length := by
        cases hv : spec.vars with
        | nil => rw [hv] at hlen_v; simp at hlen_v
        | cons u0 t1 =>
          cases t1 with
          | nil => rw [hv] at hlen_v; simp at hlen_v
          | cons u1 t2 =>
            cases t2 with
            | cons _ _ => rw [hv] at hlen_v; simp at hlen_v
            | nil => rw [hv] at hl0 hl1; simp [hl0, hl1]
      have hd_sum : countDOnly spec.allowDOnly ((occs.getD 0 []).map (fun jp => origM spec.extra jp.1)) Q0 +
                    countDOnly spec.allowDOnly ((occs.getD 1 []).map (fun jp => origM spec.extra jp.1)) Q1 ≤
                    (if spec.allowDOnly.isSome then 1 else 0) := by
        rw [countDOnly_perm _ _ hp0, countDOnly_perm _ _ hp1]
        rw [hlen_v] at hdonly_sum_le; simpa [List.range_succ] using hdonly_sum_le
      obtain ⟨w, hw, hr0, hr1⟩ := checkCovers2_spec spec.bound (if spec.allowDOnly.isSome then 1 else 0) _ _ spec.wits hcov_ok
        Q0.length _ Q0 (List.mem_map.mpr ⟨Q0, hQ0, rfl⟩)
        Q1.length _ Q1 (List.mem_map.mpr ⟨Q1, hQ1, rfl⟩)
        (by omega) hd_sum
      refine ⟨w, hw, fun vi hvi => ?_⟩
      match vi with
      | 0 => exact respects_of_perm hp0 hr0
      | 1 => exact respects_of_perm hp1 hr1
    | 3 =>
      rw [hlen_v] at hcov_ok
      obtain ⟨Q0, hQ0, hp0⟩ := hQ_ex 0 (by omega)
      obtain ⟨Q1, hQ1, hp1⟩ := hQ_ex 1 (by omega)
      obtain ⟨Q2, hQ2, hp2⟩ := hQ_ex 2 (by omega)
      have hl0 : Q0.length = (ctx.pre (spec.vars.getD 0 0)).length := by rw [hp0.length_eq]; simp [POf]
      have hl1 : Q1.length = (ctx.pre (spec.vars.getD 1 0)).length := by rw [hp1.length_eq]; simp [POf]
      have hl2 : Q2.length = (ctx.pre (spec.vars.getD 2 0)).length := by rw [hp2.length_eq]; simp [POf]
      have hsum_v : (spec.vars.map (fun u => (ctx.pre u).length)).sum = Q0.length + Q1.length + Q2.length := by
        cases hv : spec.vars with
        | nil => rw [hv] at hlen_v; simp at hlen_v
        | cons u0 t1 =>
          cases t1 with
          | nil => rw [hv] at hlen_v; simp at hlen_v
          | cons u1 t2 =>
            cases t2 with
            | nil => rw [hv] at hlen_v; simp at hlen_v
            | cons u2 t3 =>
              cases t3 with
              | cons _ _ => rw [hv] at hlen_v; simp at hlen_v
              | nil => rw [hv] at hl0 hl1 hl2; simp [hl0, hl1, hl2]; omega
      have hd_sum : countDOnly spec.allowDOnly ((occs.getD 0 []).map (fun jp => origM spec.extra jp.1)) Q0 +
                    countDOnly spec.allowDOnly ((occs.getD 1 []).map (fun jp => origM spec.extra jp.1)) Q1 +
                    countDOnly spec.allowDOnly ((occs.getD 2 []).map (fun jp => origM spec.extra jp.1)) Q2 ≤
                    (if spec.allowDOnly.isSome then 1 else 0) := by
        rw [countDOnly_perm _ _ hp0, countDOnly_perm _ _ hp1, countDOnly_perm _ _ hp2]
        rw [hlen_v] at hdonly_sum_le; simpa [List.range_succ, Nat.add_assoc] using hdonly_sum_le
      have hnot_iso : (spec.forbidIso && hasIso3 Q0 Q1 Q2) = false := by
        cases hfi : spec.forbidIso
        · rfl
        · simp only [Bool.true_and]
          cases hiq : hasIso3 Q0 Q1 Q2
          · rfl
          · exfalso
            have := hasIso3_of_perm hp0 hp1 hp2 hiq
            rw [hno_iso_P hfi] at this; cases this
      obtain ⟨w, hw, hr0, hr1, hr2⟩ := checkCovers3_spec spec.bound (if spec.allowDOnly.isSome then 1 else 0) spec.forbidIso _ _ _ spec.wits hcov_ok
        Q0.length _ Q0 (List.mem_map.mpr ⟨Q0, hQ0, rfl⟩)
        Q1.length _ Q1 (List.mem_map.mpr ⟨Q1, hQ1, rfl⟩)
        Q2.length _ Q2 (List.mem_map.mpr ⟨Q2, hQ2, rfl⟩)
        (by omega) hd_sum hnot_iso
      refine ⟨w, hw, fun vi hvi => ?_⟩
      match vi with
      | 0 => exact respects_of_perm hp0 hr0
      | 1 => exact respects_of_perm hp1 hr1
      | 2 => exact respects_of_perm hp2 hr2
    | 4 =>
      rw [hlen_v] at hcov_ok
      obtain ⟨Q0, hQ0, hp0⟩ := hQ_ex 0 (by omega)
      obtain ⟨Q1, hQ1, hp1⟩ := hQ_ex 1 (by omega)
      obtain ⟨Q2, hQ2, hp2⟩ := hQ_ex 2 (by omega)
      obtain ⟨Q3, hQ3, hp3⟩ := hQ_ex 3 (by omega)
      have hl0 : Q0.length = (ctx.pre (spec.vars.getD 0 0)).length := by rw [hp0.length_eq]; simp [POf]
      have hl1 : Q1.length = (ctx.pre (spec.vars.getD 1 0)).length := by rw [hp1.length_eq]; simp [POf]
      have hl2 : Q2.length = (ctx.pre (spec.vars.getD 2 0)).length := by rw [hp2.length_eq]; simp [POf]
      have hl3 : Q3.length = (ctx.pre (spec.vars.getD 3 0)).length := by rw [hp3.length_eq]; simp [POf]
      have hsum_v : (spec.vars.map (fun u => (ctx.pre u).length)).sum = Q0.length + Q1.length + Q2.length + Q3.length := by
        cases hv : spec.vars with
        | nil => rw [hv] at hlen_v; simp at hlen_v
        | cons u0 t1 =>
          cases t1 with
          | nil => rw [hv] at hlen_v; simp at hlen_v
          | cons u1 t2 =>
            cases t2 with
            | nil => rw [hv] at hlen_v; simp at hlen_v
            | cons u2 t3 =>
              cases t3 with
              | nil => rw [hv] at hlen_v; simp at hlen_v
              | cons u3 t4 =>
                cases t4 with
                | cons _ _ => rw [hv] at hlen_v; simp at hlen_v
                | nil => rw [hv] at hl0 hl1 hl2 hl3; simp [hl0, hl1, hl2, hl3]; omega
      have hd_sum : countDOnly spec.allowDOnly ((occs.getD 0 []).map (fun jp => origM spec.extra jp.1)) Q0 +
                    countDOnly spec.allowDOnly ((occs.getD 1 []).map (fun jp => origM spec.extra jp.1)) Q1 +
                    countDOnly spec.allowDOnly ((occs.getD 2 []).map (fun jp => origM spec.extra jp.1)) Q2 +
                    countDOnly spec.allowDOnly ((occs.getD 3 []).map (fun jp => origM spec.extra jp.1)) Q3 ≤
                    (if spec.allowDOnly.isSome then 1 else 0) := by
        rw [countDOnly_perm _ _ hp0, countDOnly_perm _ _ hp1, countDOnly_perm _ _ hp2, countDOnly_perm _ _ hp3]
        rw [hlen_v] at hdonly_sum_le; simpa [List.range_succ, Nat.add_assoc] using hdonly_sum_le
      obtain ⟨w, hw, hr0, hr1, hr2, hr3⟩ := checkCovers4_spec spec.bound (if spec.allowDOnly.isSome then 1 else 0) _ _ _ _ spec.wits hcov_ok
        Q0.length _ Q0 (List.mem_map.mpr ⟨Q0, hQ0, rfl⟩)
        Q1.length _ Q1 (List.mem_map.mpr ⟨Q1, hQ1, rfl⟩)
        Q2.length _ Q2 (List.mem_map.mpr ⟨Q2, hQ2, rfl⟩)
        Q3.length _ Q3 (List.mem_map.mpr ⟨Q3, hQ3, rfl⟩)
        (by omega) hd_sum
      refine ⟨w, hw, fun vi hvi => ?_⟩
      match vi with
      | 0 => exact respects_of_perm hp0 hr0
      | 1 => exact respects_of_perm hp1 hr1
      | 2 => exact respects_of_perm hp2 hr2
      | 3 => exact respects_of_perm hp3 hr3
    | 0 => rw [hlen_v] at hcov_ok; cases hcov_ok
    | 1 => rw [hlen_v] at hcov_ok; cases hcov_ok
    | _ + 5 => rw [hlen_v] at hcov_ok; cases hcov_ok

  obtain ⟨⟨bmask, oms⟩, hw_mem, hw_resp⟩ := hwit_ex
  have hw_sat : checkMultiWit (spec.extra.map (fun d => clList.getD d [])) spec.vars occs bmask oms = true :=
    List.all_eq_true.mp hwits_ok (bmask, oms) hw_mem
  unfold checkMultiWit at hw_sat
  rw [Bool.and_eq_true] at hw_sat
  let val : Nat → Bool := fun w =>
    match findIdx spec.vars (ctx.f w / 2) with
    | none => bmask.testBit (ctx.f w / 2)
    | some vi => (oms.getD vi 0).testBit (lowBit (patOf vi w))
  apply ctx.pullback_unsat val
  intro c hc d hd hmap
  have hφeq : ctx.φ c = d := cl_dist _ _ (ctx.hφ_spec c hc).1 hd ((ctx.hφ_spec c hc).2.symm.trans hmap)

  by_cases hhit_v : ∃ u ∈ spec.vars, clHasVar d u = true
  · obtain ⟨u0, hu0, hclu0⟩ := hhit_v
    obtain ⟨j, hj, hidx_eq⟩ := hidx_cov u0 hu0 c hc (by rw [hφeq]; exact hclu0)
    have horig_eq : origM spec.extra j = d := by rw [← hφeq, ← hidx_eq]; exact (hidx_φ j hj).symm
    have hsat_j : (clList.getD d []).length = 3 ∧
        clauseSat3
          (evalLitMulti spec.vars occs bmask oms j 0 ((clList.getD d []).getD 0 0))
          (evalLitMulti spec.vars occs bmask oms j 1 ((clList.getD d []).getD 1 0))
          (evalLitMulti spec.vars occs bmask oms j 2 ((clList.getD d []).getD 2 0)) = true := by
      by_cases hj34 : j < 34
      · have hd_eq : j = d := by simpa [origM, hj34] using horig_eq
        subst hd_eq
        have h := checkMultiClauses_spec spec.vars occs bmask oms 0 clList hw_sat.1 j (by simpa [clList] using hd)
        simpa using h
      · have hi_lt : j - 34 < (spec.extra.map (fun d => clList.getD d [])).length := by simp; omega
        have h := checkMultiClauses_spec spec.vars occs bmask oms 34 (spec.extra.map (fun d => clList.getD d [])) hw_sat.2 (j - 34) hi_lt
        have hget_cl : (spec.extra.map (fun d => clList.getD d [])).getD (j - 34) [] = clList.getD d [] := by
          rw [← horig_eq]; simp only [origM, hj34, ↓reduceIte]
          have hlt_e : j - 34 < spec.extra.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt_e]
          simp only [Option.map_some, Option.getD_some]
          have h_el : spec.extra.getD (j - 34) 0 = spec.extra[j - 34] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_e, Option.getD_some]
          rw [h_el]
        rw [hget_cl, show 34 + (j - 34) = j by omega] at h
        exact h
    rw [hsat_j.1]; apply clauseSat3_to_fn
    have hlit : ∀ p < 3,
        (val ((ctx.Cp.getD c []).getD p 0 / 2) != ((clList.getD d []).getD p 0 % 2 == 1)) =
        evalLitMulti spec.vars occs bmask oms j p ((clList.getD d []).getD p 0) := by
      intro p hp
      have hfp := ctx.varAtC_f c p hc hp; rw [hφeq] at hfp
      dsimp [val, evalLitMulti, varAtC] at hfp ⊢
      rw [hfp]
      cases hfi : findIdx spec.vars ((clList.getD d []).getD p 0 / 2) with
      | none => rfl
      | some vi =>
        dsimp only
        have ⟨hvi_lt, hvi_eq⟩ := (findIdx_some_iff spec.vars _ hvars_nd vi).mp hfi
        have hocc_eq : occs.getD vi [] = occM spec.extra (spec.vars.getD vi 0) := by
          dsimp [occs]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hvi_lt]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi_lt]
        rw [hocc_eq]
        let u := spec.vars.getD vi 0
        have hu_mem : u ∈ spec.vars := by
          dsimp [u]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi_lt, Option.getD_some]; exact List.getElem_mem hvi_lt
        have hu_lt : u < 31 := hvars_lt' u hu_mem
        have ⟨_, hocc_comp, hocc_nd⟩ := occM_spec spec.extra u hu_lt hex_lt'
        have hmem_occ : (j, p) ∈ occM spec.extra u := hocc_comp j hj p hp (by rw [horig_eq]; exact hvi_eq.symm)
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem_occ
        have hidx_of : (occM spec.extra u).idxOf (j, p) = i := by rw [← hget]; exact idxOf_getD_eq _ i hocc_nd hi
        have hgd : (occM spec.extra u).getD i (0, 0) = (j, p) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact hget
        rw [hidx_of]
        let w := (ctx.Cp.getD c []).getD p 0 / 2
        have hw_lt : w < ctx.L := ctx.varAtC_lt c p hc hp
        have hw_pre : w ∈ ctx.pre u := List.mem_filter.mpr ⟨List.mem_range.mpr hw_lt, beq_iff_eq.mpr (hfp.trans hvi_eq.symm)⟩
        have hbi : (patOf vi w).testBit i = true := by
          dsimp [patOf]; rw [testBit_buildPat0 _ _ _ i hi, hgd]; dsimp only; rw [hidx_eq]; simp [varAtC, w]
        have ⟨_, hpos, hlt⟩ := hblks vi hvi_lt w hw_pre
        have hk_le8 := occM_len_le8 spec.extra u hu_lt hex_len hex_lt'
        have hlt256 : patOf vi w < 256 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul] at hlt
          exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hk_le8)
        have hlb_t := (lowBit_spec ⟨patOf vi w, hlt256⟩ hpos).1
        have hresp_vi := hw_resp vi hvi_lt
        unfold respects at hresp_vi
        have hresp_w := List.all_eq_true.mp hresp_vi (patOf vi w) (List.mem_map.mpr ⟨w, hw_pre, rfl⟩)
        have hbit_eq := respects_bit (oms.getD vi 0) (patOf vi w) hresp_w (lowBit (patOf vi w)) i hlb_t hbi
        rw [hbit_eq]
    rw [hlit 0 (by omega), hlit 1 (by omega), hlit 2 (by omega)]; exact hsat_j.2
  ·
    have hsat_d := checkMultiClauses_spec spec.vars occs bmask oms 0 clList hw_sat.1 d (by simpa [clList] using hd)
    simp only [Nat.zero_add] at hsat_d
    rw [hsat_d.1]; apply clauseSat3_to_fn
    have hlit : ∀ p < 3,
        (val ((ctx.Cp.getD c []).getD p 0 / 2) != ((clList.getD d []).getD p 0 % 2 == 1)) =
        evalLitMulti spec.vars occs bmask oms d p ((clList.getD d []).getD p 0) := by
      intro p hp
      have hfp := ctx.varAtC_f c p hc hp; rw [hφeq] at hfp
      have hnot_in : (clList.getD d []).getD p 0 / 2 ∉ spec.vars := by
        intro hmem
        have hcl : clHasVar d ((clList.getD d []).getD p 0 / 2) = true := by
          unfold clHasVar; simp only [Bool.or_eq_true, beq_iff_eq]
          match p with | 0 => exact Or.inl (Or.inl rfl) | 1 => exact Or.inl (Or.inr rfl) | 2 => exact Or.inr rfl
        exact hhit_v ⟨_, hmem, hcl⟩
      have hnone : findIdx spec.vars ((clList.getD d []).getD p 0 / 2) = none :=
        (findIdx_none_iff spec.vars _).mpr hnot_in
      dsimp [val, evalLitMulti, varAtC] at hfp ⊢
      rw [hfp, hnone]
    rw [hlit 0 (by omega), hlit 1 (by omega), hlit 2 (by omega)]; exact hsat_d.2

end FoldCtx

namespace FoldCtx

theorem sum_pre_split (ctx : FoldCtx) (U : List Nat) (hnd : U.Nodup) (hlt : ∀ u ∈ U, u < 31) :
    (U.map (fun u => (ctx.pre u).length)).sum +
    (((List.range 31).filter (fun u => !U.contains u)).map (fun u => (ctx.pre u).length)).sum = ctx.L := by
  rw [← ctx.hpre_sum]
  have hperm : (U ++ (List.range 31).filter (fun u => !U.contains u)).Perm (List.range 31) := by
    rw [List.perm_ext_iff_of_nodup]
    · intro x
      simp only [List.mem_append, List.mem_filter, List.mem_range, Bool.not_eq_true']
      constructor
      · rintro (hx | ⟨hx, _⟩)
        · exact hlt x hx
        · exact hx
      · intro hx
        by_cases hmem : x ∈ U
        · exact Or.inl hmem
        · refine Or.inr ⟨hx, ?_⟩
          cases hc : U.contains x
          · rfl
          · exfalso; obtain ⟨y, hy, hye⟩ := List.contains_iff_exists_mem_beq.mp hc
            rw [← beq_iff_eq.mp hye] at hy; exact hmem hy
    · rw [List.nodup_append]
      refine ⟨hnd, List.nodup_range.filter _, fun a ha b hb heq => ?_⟩
      subst heq
      have hnot := (List.mem_filter.mp hb).2
      have hcon : U.contains a = true := List.contains_iff_exists_mem_beq.mpr ⟨a, ha, beq_self_eq_true _⟩
      rw [hcon] at hnot; simp at hnot
    · exact List.nodup_range
  have hsum := perm_sum_eq (hperm.map (fun u => (ctx.pre u).length))
  rw [List.map_append, List.sum_append] at hsum
  exact hsum

theorem no_donly_of_cnt_le2 (ctx : FoldCtx) (hle2 : ∀ d < 34, ctx.cnt d ≤ 2)
    (v d0 : Nat) (hv : v < ctx.L) (hd0 : d0 < 34)
    (honly : ∀ c < ctx.L, ctx.hasVar c v = true → ctx.φ c = d0) : False := by
  obtain ⟨c1, hc1, c2, hc2, hne, hv1, hv2⟩ := ctx.deg_ge_two v hv
  have hφ1 := honly c1 hc1 hv1
  have hφ2 := honly c2 hc2 hv2
  apply ctx.not_all_only v d0 hv hd0 honly
  intro c hc hφc
  have hm1 : c1 ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d0) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hc1, beq_iff_eq.mpr hφ1⟩
  have hm2 : c2 ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d0) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hc2, beq_iff_eq.mpr hφ2⟩
  have hmc : c ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d0) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hc, beq_iff_eq.mpr hφc⟩
  have hlen : ((List.range ctx.L).filter (fun x => ctx.φ x == d0)).length ≤ 2 := hle2 d0 hd0
  cases hf : (List.range ctx.L).filter (fun x => ctx.φ x == d0) with
  | nil => rw [hf] at hm1; cases hm1
  | cons a t =>
    cases t with
    | nil => rw [hf] at hm1 hm2; simp at hm1 hm2; exact absurd (hm1.trans hm2.symm) hne
    | cons b t2 =>
      cases t2 with
      | cons _ _ => rw [hf] at hlen; simp at hlen
      | nil =>
        rw [hf] at hm1 hm2 hmc; simp at hm1 hm2 hmc
        rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
        · exact absurd rfl hne
        · rcases hmc with rfl | rfl; exact hv1; exact hv2
        · rcases hmc with rfl | rfl; exact hv2; exact hv1
        · exact absurd rfl hne

theorem donly_k2a_spec (ctx : FoldCtx) (d1 : Nat) (hd1 : d1 < 34) (hcnt1 : ctx.cnt d1 = 3)
    (hother : ∀ d < 34, d ≠ d1 → ctx.isDup d = false)
    (v d0 : Nat) (hv : v < ctx.L) (hd0 : d0 < 34)
    (honly : ∀ c < ctx.L, ctx.hasVar c v = true → ctx.φ c = d0) :
    d0 = d1 ∧ (ctx.clausesOfVar v).length = 2 := by
  have hd_eq : d0 = d1 := by
    apply Classical.byContradiction; intro hne
    have hnd := hother d0 hd0 hne
    obtain ⟨c1, hc1, c2, hc2, hc12, hv1, hv2⟩ := ctx.deg_ge_two v hv
    have h1 := ctx.uniq_pre c1 hc1 (by rw [honly c1 hc1 hv1]; exact hnd)
    have h2 := ctx.uniq_pre c2 hc2 (by rw [honly c2 hc2 hv2]; exact hnd)
    rw [honly c1 hc1 hv1] at h1; rw [honly c2 hc2 hv2] at h2
    exact hc12 (h1.trans h2.symm)
  subst hd_eq
  refine ⟨rfl, ?_⟩
  have hge2 := ctx.clausesOfVar_len_ge2 v hv
  have hsub : ∀ c ∈ ctx.clausesOfVar v, c ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d0) := by
    intro c hc
    have hcm := List.mem_filter.mp hc
    exact List.mem_filter.mpr ⟨hcm.1, beq_iff_eq.mpr (honly c (List.mem_range.mp hcm.1) hcm.2)⟩
  have hle3' : (ctx.clausesOfVar v).length ≤ ctx.cnt d0 := by
    unfold clausesOfVar cnt
    have hsub2 : ∀ c ∈ List.range ctx.L, ctx.hasVar c v = true → (ctx.φ c == d0) = true := by
      intro c hc hvc; exact beq_iff_eq.mpr (honly c (List.mem_range.mp hc) hvc)
    have hgo : ∀ (xs : List Nat), (∀ x ∈ xs, ctx.hasVar x v = true → (ctx.φ x == d0) = true) →
        (xs.filter (fun x => ctx.hasVar x v)).length ≤ (xs.filter (fun x => ctx.φ x == d0)).length := by
      intro xs; induction xs with
      | nil => intro _; exact Nat.le_refl 0
      | cons x xs ih =>
        intro h
        rw [List.filter_cons, List.filter_cons]
        cases hvx : ctx.hasVar x v
        · cases hφx : (ctx.φ x == d0) <;> simp [List.length_cons] <;>
          have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) <;> omega
        · have hφx := h x List.mem_cons_self hvx
          simp only [hφx, ↓reduceIte, List.length_cons]
          have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)); omega
    exact hgo (List.range ctx.L) hsub2
  apply Classical.byContradiction; intro hne2
  have heq3 : (ctx.clausesOfVar v).length = 3 := by omega

  apply ctx.not_all_only v d0 hv hd0 honly
  intro c hc hφc
  apply Classical.byContradiction; intro hnot_v
  have hnf : ctx.hasVar c v = false := Bool.eq_false_iff.mpr hnot_v

  have hmem_c : c ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d0) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hc, beq_iff_eq.mpr hφc⟩
  have hperm := (List.perm_cons_erase hmem_c).symm
  have hsub_er : ∀ x ∈ ctx.clausesOfVar v, x ∈ ((List.range ctx.L).filter (fun x => ctx.φ x == d0)).erase c := by
    intro x hx
    have hx_ne : x ≠ c := by
      intro h; subst h; rw [(List.mem_filter.mp hx).2] at hnf; cases hnf
    exact (List.mem_erase_of_ne hx_ne).mpr (hsub x hx)
  have hle2 : (ctx.clausesOfVar v).length ≤ (((List.range ctx.L).filter (fun x => ctx.φ x == d0)).erase c).length := by
    have hnd : (ctx.clausesOfVar v).Nodup := List.nodup_range.filter _
    have hgo : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
      intro xs; induction xs with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a as ih =>
        intro ys hnd' hsub'
        have ⟨hnot', hnd''⟩ := List.nodup_cons.mp hnd'
        have ha_y : a ∈ ys := hsub' a List.mem_cons_self
        have hp := (List.perm_cons_erase ha_y).symm
        have hrec := ih (ys.erase a) hnd'' (fun x hx =>
          (List.mem_erase_of_ne (fun h => by subst h; exact hnot' hx)).mpr (hsub' x (List.mem_cons_of_mem _ hx)))
        have hl := hp.length_eq; simp only [List.length_cons] at hl ⊢; omega
    exact hgo _ _ hnd hsub_er
  have hl := hperm.length_eq; simp at hl; dsimp [cnt] at hcnt1; omega

theorem extract_one_extra (ctx : FoldCtx) (d1 : Nat) (hd1 : d1 < 34) (hcnt1 : ctx.cnt d1 = 2) :
    ∃ e1 < ctx.L, e1 ≠ ctx.ψ d1 ∧ ctx.φ e1 = d1 ∧
      ∀ c < ctx.L, ctx.φ c = d1 → c = ctx.ψ d1 ∨ c = e1 := by
  have ⟨hψlt, hφψ⟩ := ctx.hψ_spec d1 hd1
  have hmψ : ctx.ψ d1 ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d1) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hψlt, beq_iff_eq.mpr hφψ⟩
  have hnd : ((List.range ctx.L).filter (fun x => ctx.φ x == d1)).Nodup := List.nodup_range.filter _
  dsimp [cnt] at hcnt1
  cases hf : (List.range ctx.L).filter (fun x => ctx.φ x == d1) with
  | nil => rw [hf] at hcnt1; simp at hcnt1
  | cons a t =>
    cases t with
    | nil => rw [hf] at hcnt1; simp at hcnt1
    | cons b t2 =>
      cases t2 with
      | cons _ _ => rw [hf] at hcnt1; simp at hcnt1
      | nil =>
        rw [hf] at hmψ hnd
        have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmψ
        rcases hmψ with rfl | rfl
        · have hmb : b ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d1) := by rw [hf]; simp
          refine ⟨b, List.mem_range.mp (List.mem_filter.mp hmb).1, Ne.symm hab, beq_iff_eq.mp (List.mem_filter.mp hmb).2, ?_⟩
          intro c hc hφc
          have hmc : c ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d1) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hc, beq_iff_eq.mpr hφc⟩
          rw [hf] at hmc; simpa using hmc
        · have hma : a ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d1) := by rw [hf]; simp
          refine ⟨a, List.mem_range.mp (List.mem_filter.mp hma).1, hab, beq_iff_eq.mp (List.mem_filter.mp hma).2, ?_⟩
          intro c hc hφc
          have hmc : c ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d1) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hc, beq_iff_eq.mpr hφc⟩
          rw [hf] at hmc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmc
          rcases hmc with h | h; exact Or.inr h; exact Or.inl h

theorem extract_two_extras (ctx : FoldCtx) (d1 : Nat) (hd1 : d1 < 34) (hcnt1 : ctx.cnt d1 = 3) :
    ∃ e1 < ctx.L, ∃ e2 < ctx.L, e1 ≠ ctx.ψ d1 ∧ e2 ≠ ctx.ψ d1 ∧ e1 ≠ e2 ∧
      ctx.φ e1 = d1 ∧ ctx.φ e2 = d1 ∧
      ∀ c < ctx.L, ctx.φ c = d1 → c = ctx.ψ d1 ∨ c = e1 ∨ c = e2 := by
  have ⟨hψlt, hφψ⟩ := ctx.hψ_spec d1 hd1
  have hmψ : ctx.ψ d1 ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d1) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hψlt, beq_iff_eq.mpr hφψ⟩
  have hnd : ((List.range ctx.L).filter (fun x => ctx.φ x == d1)).Nodup := List.nodup_range.filter _
  have hperm := (List.perm_cons_erase hmψ).symm
  have hnd' := hperm.nodup_iff.mpr hnd
  have hl := hperm.length_eq; dsimp [cnt] at hcnt1; rw [hcnt1] at hl; simp at hl
  cases hf : ((List.range ctx.L).filter (fun x => ctx.φ x == d1)).erase (ctx.ψ d1) with
  | nil => rw [hf] at hl; simp at hl
  | cons e1 t =>
    cases t with
    | nil => rw [hf] at hl; simp at hl
    | cons e2 t2 =>
      cases t2 with
      | cons _ _ => rw [hf] at hl; simp at hl
      | nil =>
        rw [hf] at hnd' hperm
        have ⟨hnotψ, hnd12⟩ := List.nodup_cons.mp hnd'
        have he1_ne : e1 ≠ ctx.ψ d1 := fun h => hnotψ (h ▸ List.mem_cons_self)
        have he2_ne : e2 ≠ ctx.ψ d1 := fun h => hnotψ (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have he12 : e1 ≠ e2 := fun h => (List.nodup_cons.mp hnd12).1 (h ▸ List.mem_cons_self)
        have hm1 : e1 ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d1) := hperm.subset (by simp)
        have hm2 : e2 ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d1) := hperm.subset (by simp)
        refine ⟨e1, List.mem_range.mp (List.mem_filter.mp hm1).1,
                e2, List.mem_range.mp (List.mem_filter.mp hm2).1,
                he1_ne, he2_ne, he12,
                beq_iff_eq.mp (List.mem_filter.mp hm1).2,
                beq_iff_eq.mp (List.mem_filter.mp hm2).2, ?_⟩
        intro c hc hφc
        have hmc : c ∈ (List.range ctx.L).filter (fun x => ctx.φ x == d1) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hc, beq_iff_eq.mpr hφc⟩
        have := hperm.symm.subset hmc; simpa using this

theorem dupClauses_eq_one (ctx : FoldCtx) (h1 : ctx.dupClauses.length = 1) :
    ∃ d1 < 34, ctx.dupClauses = [d1] ∧ ctx.isDup d1 = true ∧ ∀ d < 34, d ≠ d1 → ctx.isDup d = false := by
  cases hd : ctx.dupClauses with
  | nil => rw [hd] at h1; simp at h1
  | cons d1 t =>
    cases t with
    | cons _ _ => rw [hd] at h1; simp at h1
    | nil =>
      have hm : d1 ∈ ctx.dupClauses := by rw [hd]; simp
      have hmm := List.mem_filter.mp hm
      refine ⟨d1, List.mem_range.mp hmm.1, rfl, hmm.2, ?_⟩
      intro d hdlt hne
      cases hi : ctx.isDup d
      · rfl
      · exfalso
        have hmd : d ∈ ctx.dupClauses := List.mem_filter.mpr ⟨List.mem_range.mpr hdlt, hi⟩
        rw [hd] at hmd; simp at hmd; exact hne hmd

theorem dupClauses_eq_two (ctx : FoldCtx) (h2 : ctx.dupClauses.length = 2) :
    ∃ d1 < 34, ∃ d2 < 34, d1 < d2 ∧ ctx.dupClauses = [d1, d2] ∧
      ctx.isDup d1 = true ∧ ctx.isDup d2 = true ∧
      ∀ d < 34, d ≠ d1 → d ≠ d2 → ctx.isDup d = false := by
  have hpair : ctx.dupClauses.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  cases hd : ctx.dupClauses with
  | nil => rw [hd] at h2; simp at h2
  | cons d1 t =>
    cases t with
    | nil => rw [hd] at h2; simp at h2
    | cons d2 t2 =>
      cases t2 with
      | cons _ _ => rw [hd] at h2; simp at h2
      | nil =>
        rw [hd] at hpair
        have hlt12 : d1 < d2 := (List.pairwise_cons.mp hpair).1 d2 List.mem_cons_self
        have hm1 : d1 ∈ ctx.dupClauses := by rw [hd]; simp
        have hm2 : d2 ∈ ctx.dupClauses := by rw [hd]; simp
        have hmm1 := List.mem_filter.mp hm1
        have hmm2 := List.mem_filter.mp hm2
        refine ⟨d1, List.mem_range.mp hmm1.1, d2, List.mem_range.mp hmm2.1, hlt12, rfl, hmm1.2, hmm2.2, ?_⟩
        intro d hdlt hne1 hne2
        cases hi : ctx.isDup d
        · rfl
        · exfalso
          have hmd : d ∈ ctx.dupClauses := List.mem_filter.mpr ⟨List.mem_range.mpr hdlt, hi⟩
          rw [hd] at hmd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmd
          rcases hmd with h | h; exact hne1 h; exact hne2 h

theorem apply_case_0 (ctx : FoldCtx) (spec : CaseSpec) (hcase : checkCase spec = true)
    (hex : spec.extra = []) (had : spec.allowDOnly = none)
    (hnd_vars : ∀ u ∈ spec.vars, ∀ d < 34, clHasVar d u = true → ctx.isDup d = false)
    (hsb : ∀ vi < spec.vars.length, checkSbUnitFast (spec.vars.getD vi 0) [] none (spec.blks.getD vi []) = true) :
    (spec.vars.map (fun u => (ctx.pre u).length)).sum ≤ spec.bound := by
  have hvars_lt : ∀ u ∈ spec.vars, u < 31 := by
    unfold checkCase at hcase; simp only [Bool.and_eq_true] at hcase
    exact fun u hu => of_decide_eq_true (List.all_eq_true.mp hcase.1.1.1.1.1 u hu)
  apply ctx.multi_case_sound spec ctx.ψ hcase (by rw [hex]; simp)
  · intro j hj; rw [hex] at hj; exact (ctx.hψ_spec j (by simpa using hj)).1
  · intro j1 h1 j2 h2 heq
    rw [hex] at h1 h2
    have hφ1 := (ctx.hψ_spec j1 (by simpa using h1)).2
    have hφ2 := (ctx.hψ_spec j2 (by simpa using h2)).2
    rw [← hφ1, ← hφ2, heq]
  · intro j hj; rw [hex] at hj; simp only [origM, show j < 34 by simpa using hj, ↓reduceIte]
    exact (ctx.hψ_spec j (by simpa using hj)).2
  · intro u hu c hc hcl
    have hφlt := (ctx.hφ_spec c hc).1
    have hceq := ctx.uniq_pre c hc (hnd_vars u hu (ctx.φ c) hφlt hcl)
    exact ⟨ctx.φ c, by rw [hex]; simp; omega, hceq.symm⟩
  · intro vi hvi v hv
    let u := spec.vars.getD vi 0
    have hu_mem : u ∈ spec.vars := by
      dsimp [u]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi, Option.getD_some]; exact List.getElem_mem hvi
    have hu_lt : u < 31 := hvars_lt u hu_mem
    have hv_lt : v < ctx.L := List.mem_range.mp (List.mem_filter.mp hv).1
    have hfu : ctx.f v / 2 = u := beq_iff_eq.mp (List.mem_filter.mp hv).2
    have hsb_vi : checkSbUnitFast u (spec.extra.filter (clHasVar · u)) none (spec.blks.getD vi []) = true := by
      rw [hex]; exact hsb vi hvi
    exact ctx.sbUnitFast_mem_blks u spec.extra none (spec.blks.getD vi []) ctx.ψ v hu_lt
      (by rw [hex]; simp) (by rw [hex]; simp) (spec.extra.filter (clHasVar · u)) none rfl rfl hsb_vi
      (fun j hj => by rw [hex] at hj; exact (ctx.hψ_spec j (by simpa using hj)).1)
      (fun j1 h1 j2 h2 heq => by
        rw [hex] at h1 h2
        have hφ1 := (ctx.hψ_spec j1 (by simpa using h1)).2
        have hφ2 := (ctx.hψ_spec j2 (by simpa using h2)).2
        rw [← hφ1, ← hφ2, heq])
      (fun j hj => by rw [hex] at hj; simp [origM, show j < 34 by simpa using hj, (ctx.hψ_spec j (by simpa using hj)).2])
      (fun c hc hcl => ⟨ctx.φ c, by rw [hex]; simp; exact (ctx.hφ_spec c hc).1, (ctx.uniq_pre c hc (hnd_vars u hu_mem (ctx.φ c) (ctx.hφ_spec c hc).1 hcl)).symm⟩)
      hv_lt hfu
      (fun d0 hd0 honly => by
        exfalso
        obtain ⟨c1, hc1, c2, hc2, hne, hv1, hv2⟩ := ctx.deg_ge_two v hv_lt
        have hcl1 := ctx.hasVar_f c1 v hc1 hv1; rw [hfu, honly c1 hc1 hv1] at hcl1
        have hnd0 := hnd_vars u hu_mem d0 hd0 hcl1
        have h1 := ctx.uniq_pre c1 hc1 (by rw [honly c1 hc1 hv1]; exact hnd0)
        have h2 := ctx.uniq_pre c2 hc2 (by rw [honly c2 hc2 hv2]; exact hnd0)
        rw [honly c1 hc1 hv1] at h1; rw [honly c2 hc2 hv2] at h2
        exact hne (h1.trans h2.symm))
  · rw [had]; trivial

theorem apply_case_1 (ctx : FoldCtx) (spec : CaseSpec) (d1 e1 : Nat)
    (hcase : checkCase spec = true)
    (hex : spec.extra = [d1]) (had : spec.allowDOnly = none)
    (hd1 : d1 < 34) (he1_lt : e1 < ctx.L) (he1_ne : e1 ≠ ctx.ψ d1) (he1_φ : ctx.φ e1 = d1)
    (hcov1 : ∀ c < ctx.L, ctx.φ c = d1 → c = ctx.ψ d1 ∨ c = e1)
    (hcnt1 : ctx.cnt d1 = 2)
    (hnd_other : ∀ u ∈ spec.vars, ∀ d < 34, d ≠ d1 → clHasVar d u = true → ctx.isDup d = false)
    (hsb : ∀ vi < spec.vars.length,
      checkSbUnitFast (spec.vars.getD vi 0) (spec.extra.filter (clHasVar · (spec.vars.getD vi 0))) none (spec.blks.getD vi []) = true) :
    (spec.vars.map (fun u => (ctx.pre u).length)).sum ≤ spec.bound := by
  have hvars_lt : ∀ u ∈ spec.vars, u < 31 := by
    unfold checkCase at hcase; simp only [Bool.and_eq_true] at hcase
    exact fun u hu => of_decide_eq_true (List.all_eq_true.mp hcase.1.1.1.1.1 u hu)
  let idx : Nat → Nat := fun j => if j < 34 then ctx.ψ j else e1
  have hidx_lt : ∀ j < 34 + spec.extra.length, idx j < ctx.L := by
    intro j hj; dsimp [idx]; split
    · next h => exact (ctx.hψ_spec j h).1
    · exact he1_lt
  have hidx_φ : ∀ j < 34 + spec.extra.length, ctx.φ (idx j) = origM spec.extra j := by
    intro j hj; rw [hex] at hj ⊢; dsimp [idx, origM]; split
    · next h => exact (ctx.hψ_spec j h).2
    · next h => have hj34 : j = 34 := by simp at hj; omega
                subst hj34; simpa using he1_φ
  have hidx_inj : ∀ j1 < 34 + spec.extra.length, ∀ j2 < 34 + spec.extra.length, idx j1 = idx j2 → j1 = j2 := by
    intro j1 h1 j2 h2 heq
    rw [hex] at h1 h2
    by_cases a : j1 < 34 <;> by_cases b : j2 < 34
    · dsimp [idx] at heq; simp only [a, b, ↓reduceIte] at heq
      have := (ctx.hψ_spec j1 a).2; rw [heq, (ctx.hψ_spec j2 b).2] at this; exact this.symm
    · dsimp [idx] at heq; simp only [a, b, ↓reduceIte] at heq
      have hφ1 := (ctx.hψ_spec j1 a).2; rw [heq, he1_φ] at hφ1; subst hφ1; exact absurd heq.symm he1_ne
    · dsimp [idx] at heq; simp only [a, b, ↓reduceIte] at heq
      have hφ2 := (ctx.hψ_spec j2 b).2; rw [← heq, he1_φ] at hφ2; subst hφ2; exact absurd heq he1_ne
    · simp at h1 h2; omega
  have hidx_cov : ∀ u ∈ spec.vars, ∀ c < ctx.L, clHasVar (ctx.φ c) u = true → ∃ j < 34 + spec.extra.length, idx j = c := by
    intro u hu c hc hcl
    by_cases hcd1 : ctx.φ c = d1
    · rcases hcov1 c hc hcd1 with rfl | rfl
      · exact ⟨d1, by rw [hex]; simp; omega, by simp [idx, hd1]⟩
      · exact ⟨34, by rw [hex]; simp, by simp [idx]⟩
    · have hφlt := (ctx.hφ_spec c hc).1
      have hceq := ctx.uniq_pre c hc (hnd_other u hu (ctx.φ c) hφlt hcd1 hcl)
      exact ⟨ctx.φ c, by rw [hex]; simp; omega, by simp [idx, hφlt, hceq.symm]⟩
  apply ctx.multi_case_sound spec idx hcase (by rw [hex]; simp) hidx_lt hidx_inj hidx_φ hidx_cov
  · intro vi hvi v hv
    let u := spec.vars.getD vi 0
    have hu_mem : u ∈ spec.vars := by
      dsimp [u]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi, Option.getD_some]; exact List.getElem_mem hvi
    have hu_lt : u < 31 := hvars_lt u hu_mem
    have hv_lt : v < ctx.L := List.mem_range.mp (List.mem_filter.mp hv).1
    have hfu : ctx.f v / 2 = u := beq_iff_eq.mp (List.mem_filter.mp hv).2
    exact ctx.sbUnitFast_mem_blks u spec.extra none (spec.blks.getD vi []) idx v hu_lt
      (by rw [hex]; simp) (by rw [hex]; simp [hd1]) (spec.extra.filter (clHasVar · u)) none rfl rfl (hsb vi hvi)
      hidx_lt hidx_inj hidx_φ (hidx_cov u hu_mem) hv_lt hfu
      (fun d0 hd0 honly => by
        exfalso
        by_cases h01 : d0 = d1
        · subst h01
          apply ctx.not_all_only v d0 hv_lt hd0 honly
          obtain ⟨c1, hc1, c2, hc2, hc12, hv1, hv2⟩ := ctx.deg_ge_two v hv_lt
          intro c hc hφc
          rcases hcov1 c1 hc1 (honly c1 hc1 hv1) with rfl | rfl <;>
          rcases hcov1 c2 hc2 (honly c2 hc2 hv2) with rfl | rfl
          · exact absurd rfl hc12
          · rcases hcov1 c hc hφc with rfl | rfl; exact hv1; exact hv2
          · rcases hcov1 c hc hφc with rfl | rfl; exact hv2; exact hv1
          · exact absurd rfl hc12
        · obtain ⟨c1, hc1, c2, hc2, hc12, hv1, hv2⟩ := ctx.deg_ge_two v hv_lt
          have hcl0 := ctx.hasVar_f c1 v hc1 hv1; rw [hfu, honly c1 hc1 hv1] at hcl0
          have hnd0 := hnd_other u hu_mem d0 hd0 h01 hcl0
          have h1 := ctx.uniq_pre c1 hc1 (by rw [honly c1 hc1 hv1]; exact hnd0)
          have h2 := ctx.uniq_pre c2 hc2 (by rw [honly c2 hc2 hv2]; exact hnd0)
          rw [honly c1 hc1 hv1] at h1; rw [honly c2 hc2 hv2] at h2
          exact hc12 (h1.trans h2.symm))
  · rw [had]; trivial

theorem apply_case_2A (ctx : FoldCtx) (spec : CaseSpec) (d1 e1 e2 : Nat)
    (hcase : checkCase spec = true)
    (hex : spec.extra = [d1, d1]) (had : spec.allowDOnly = some d1)
    (hd1 : d1 < 34) (he1_lt : e1 < ctx.L) (he2_lt : e2 < ctx.L)
    (he1_ne : e1 ≠ ctx.ψ d1) (he2_ne : e2 ≠ ctx.ψ d1) (he12 : e1 ≠ e2)
    (he1_φ : ctx.φ e1 = d1) (he2_φ : ctx.φ e2 = d1)
    (hcov2 : ∀ c < ctx.L, ctx.φ c = d1 → c = ctx.ψ d1 ∨ c = e1 ∨ c = e2)
    (hcnt1 : ctx.cnt d1 = 3)
    (hnd_other : ∀ d < 34, d ≠ d1 → ctx.isDup d = false)
    (hsb : ∀ vi < spec.vars.length,
      checkSbUnitFast (spec.vars.getD vi 0) (spec.extra.filter (clHasVar · (spec.vars.getD vi 0)))
        (if clHasVar d1 (spec.vars.getD vi 0) then some d1 else none) (spec.blks.getD vi []) = true) :
    (spec.vars.map (fun u => (ctx.pre u).length)).sum ≤ spec.bound := by
  have hvars_lt : ∀ u ∈ spec.vars, u < 31 := by
    unfold checkCase at hcase; simp only [Bool.and_eq_true] at hcase
    exact fun u hu => of_decide_eq_true (List.all_eq_true.mp hcase.1.1.1.1.1 u hu)
  let idx : Nat → Nat := fun j => if j < 34 then ctx.ψ j else if j = 34 then e1 else e2
  have hidx_lt : ∀ j < 34 + spec.extra.length, idx j < ctx.L := by
    intro j hj; dsimp [idx]; split
    · next h => exact (ctx.hψ_spec j h).1
    · split; exact he1_lt; exact he2_lt
  have hidx_φ : ∀ j < 34 + spec.extra.length, ctx.φ (idx j) = origM spec.extra j := by
    intro j hj; rw [hex] at hj ⊢; dsimp [idx, origM]; split
    · next h => exact (ctx.hψ_spec j h).2
    · next h =>
      have hj_cases : j = 34 ∨ j = 35 := by simp at hj; omega
      rcases hj_cases with rfl | rfl
      · simpa using he1_φ
      · simpa using he2_φ
  have hidx_inj : ∀ j1 < 34 + spec.extra.length, ∀ j2 < 34 + spec.extra.length, idx j1 = idx j2 → j1 = j2 := by
    intro j1 h1 j2 h2 heq
    rw [hex] at h1 h2
    by_cases a : j1 < 34 <;> by_cases b : j2 < 34
    · dsimp [idx] at heq; simp only [a, b, ↓reduceIte] at heq
      have := (ctx.hψ_spec j1 a).2; rw [heq, (ctx.hψ_spec j2 b).2] at this; exact this.symm
    · dsimp [idx] at heq; simp only [a, b, ↓reduceIte] at heq
      have hj2 : j2 = 34 ∨ j2 = 35 := by simp at h2; omega
      rcases hj2 with rfl | rfl
      · simp at heq; have := (ctx.hψ_spec j1 a).2; rw [heq, he1_φ] at this; subst this; exact absurd heq.symm he1_ne
      · simp at heq; have := (ctx.hψ_spec j1 a).2; rw [heq, he2_φ] at this; subst this; exact absurd heq.symm he2_ne
    · dsimp [idx] at heq; simp only [a, b, ↓reduceIte] at heq
      have hj1 : j1 = 34 ∨ j1 = 35 := by simp at h1; omega
      rcases hj1 with rfl | rfl
      · simp at heq; have := (ctx.hψ_spec j2 b).2; rw [← heq, he1_φ] at this; subst this; exact absurd heq he1_ne
      · simp at heq; have := (ctx.hψ_spec j2 b).2; rw [← heq, he2_φ] at this; subst this; exact absurd heq he2_ne
    · have hj1 : j1 = 34 ∨ j1 = 35 := by simp at h1; omega
      have hj2 : j2 = 34 ∨ j2 = 35 := by simp at h2; omega
      rcases hj1 with rfl | rfl <;> rcases hj2 with rfl | rfl
      · rfl
      · simp [idx] at heq; exact absurd heq he12
      · simp [idx] at heq; exact absurd heq.symm he12
      · rfl
  have hidx_cov : ∀ u ∈ spec.vars, ∀ c < ctx.L, clHasVar (ctx.φ c) u = true → ∃ j < 34 + spec.extra.length, idx j = c := by
    intro u _ c hc _
    by_cases hcd1 : ctx.φ c = d1
    · rcases hcov2 c hc hcd1 with rfl | rfl | rfl
      · exact ⟨d1, by rw [hex]; simp; omega, by simp [idx, hd1]⟩
      · exact ⟨34, by rw [hex]; simp, by simp [idx]⟩
      · exact ⟨35, by rw [hex]; simp, by simp [idx]⟩
    · have hφlt := (ctx.hφ_spec c hc).1
      have hceq := ctx.uniq_pre c hc (hnd_other (ctx.φ c) hφlt hcd1)
      exact ⟨ctx.φ c, by rw [hex]; simp; omega, by simp [idx, hφlt, hceq.symm]⟩
  apply ctx.multi_case_sound spec idx hcase (by rw [hex]; simp) hidx_lt hidx_inj hidx_φ hidx_cov
  · intro vi hvi v hv
    let u := spec.vars.getD vi 0
    have hu_mem : u ∈ spec.vars := by
      dsimp [u]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi, Option.getD_some]; exact List.getElem_mem hvi
    have hu_lt : u < 31 := hvars_lt u hu_mem
    have hv_lt : v < ctx.L := List.mem_range.mp (List.mem_filter.mp hv).1
    have hfu : ctx.f v / 2 = u := beq_iff_eq.mp (List.mem_filter.mp hv).2
    exact ctx.sbUnitFast_mem_blks u spec.extra (some d1) (spec.blks.getD vi []) idx v hu_lt
      (by rw [hex]; simp) (by rw [hex]; simp [hd1]) (spec.extra.filter (clHasVar · u)) (if clHasVar d1 u then some d1 else none) rfl rfl (hsb vi hvi)
      hidx_lt hidx_inj hidx_φ (hidx_cov u hu_mem) hv_lt hfu
      (fun d0 hd0 honly => by
        have ⟨heq, hlen2⟩ := ctx.donly_k2a_spec d1 hd1 hcnt1 hnd_other v d0 hv_lt hd0 honly
        exact ⟨by rw [heq], hlen2⟩)
  · rw [had]; dsimp only
    have ⟨hψlt, hφψ⟩ := ctx.hψ_spec d1 hd1
    exact fun v1 hv1 v2 hv2 ho1 ho2 =>
      ctx.at_most_one_only d1 (ctx.ψ d1) e1 e2 hd1 hψlt he1_lt he2_lt (Ne.symm he1_ne) (Ne.symm he2_ne) he12 hφψ he1_φ he2_φ hcov2 v1 v2 hv1 hv2 ho1 ho2

theorem apply_case_2B (ctx : FoldCtx) (spec : CaseSpec) (d1 d2 e1 e2 : Nat)
    (hcase : checkCase spec = true)
    (hex : spec.extra = [d1, d2]) (had : spec.allowDOnly = none)
    (hd1 : d1 < 34) (hd2 : d2 < 34) (hne12 : d1 ≠ d2)
    (he1_lt : e1 < ctx.L) (he2_lt : e2 < ctx.L)
    (he1_ne : e1 ≠ ctx.ψ d1) (he2_ne : e2 ≠ ctx.ψ d2)
    (he1_φ : ctx.φ e1 = d1) (he2_φ : ctx.φ e2 = d2)
    (hcov1 : ∀ c < ctx.L, ctx.φ c = d1 → c = ctx.ψ d1 ∨ c = e1)
    (hcov2 : ∀ c < ctx.L, ctx.φ c = d2 → c = ctx.ψ d2 ∨ c = e2)
    (hcnt1 : ctx.cnt d1 = 2) (hcnt2 : ctx.cnt d2 = 2)
    (hnd_other : ∀ d < 34, d ≠ d1 → d ≠ d2 → ctx.isDup d = false)
    (hsb : ∀ vi < spec.vars.length,
      checkSbUnitFast (spec.vars.getD vi 0) (spec.extra.filter (clHasVar · (spec.vars.getD vi 0))) none (spec.blks.getD vi []) = true) :
    (spec.vars.map (fun u => (ctx.pre u).length)).sum ≤ spec.bound := by
  have hvars_lt : ∀ u ∈ spec.vars, u < 31 := by
    unfold checkCase at hcase; simp only [Bool.and_eq_true] at hcase
    exact fun u hu => of_decide_eq_true (List.all_eq_true.mp hcase.1.1.1.1.1 u hu)
  have he12 : e1 ≠ e2 := fun h => hne12 (by rw [← he1_φ, ← he2_φ, h])
  have hle2_all : ∀ d < 34, ctx.cnt d ≤ 2 := by
    intro d hd
    by_cases h1 : d = d1
    · rw [h1, hcnt1]; exact Nat.le_refl 2
    · by_cases h2 : d = d2
      · rw [h2, hcnt2]; exact Nat.le_refl 2
      · have hnd := hnd_other d hd h1 h2
        have hnot : ¬ (1 < ctx.cnt d) := fun hgt => by unfold isDup at hnd; rw [decide_eq_true hgt] at hnd; cases hnd
        omega
  let idx : Nat → Nat := fun j => if j < 34 then ctx.ψ j else if j = 34 then e1 else e2
  have hidx_lt : ∀ j < 34 + spec.extra.length, idx j < ctx.L := by
    intro j hj; dsimp [idx]; split
    · next h => exact (ctx.hψ_spec j h).1
    · split; exact he1_lt; exact he2_lt
  have hidx_φ : ∀ j < 34 + spec.extra.length, ctx.φ (idx j) = origM spec.extra j := by
    intro j hj; rw [hex] at hj ⊢; dsimp [idx, origM]; split
    · next h => exact (ctx.hψ_spec j h).2
    · next h =>
      have hj_cases : j = 34 ∨ j = 35 := by simp at hj; omega
      rcases hj_cases with rfl | rfl
      · simpa using he1_φ
      · simpa using he2_φ
  have hidx_inj : ∀ j1 < 34 + spec.extra.length, ∀ j2 < 34 + spec.extra.length, idx j1 = idx j2 → j1 = j2 := by
    intro j1 h1 j2 h2 heq
    rw [hex] at h1 h2
    by_cases a : j1 < 34 <;> by_cases b : j2 < 34
    · dsimp [idx] at heq; simp only [a, b, ↓reduceIte] at heq
      have := (ctx.hψ_spec j1 a).2; rw [heq, (ctx.hψ_spec j2 b).2] at this; exact this.symm
    · dsimp [idx] at heq; simp only [a, b, ↓reduceIte] at heq
      have hj2 : j2 = 34 ∨ j2 = 35 := by simp at h2; omega
      rcases hj2 with rfl | rfl
      · simp at heq; have := (ctx.hψ_spec j1 a).2; rw [heq, he1_φ] at this; subst this; exact absurd heq.symm he1_ne
      · simp at heq; have := (ctx.hψ_spec j1 a).2; rw [heq, he2_φ] at this; subst this; exact absurd heq.symm he2_ne
    · dsimp [idx] at heq; simp only [a, b, ↓reduceIte] at heq
      have hj1 : j1 = 34 ∨ j1 = 35 := by simp at h1; omega
      rcases hj1 with rfl | rfl
      · simp at heq; have := (ctx.hψ_spec j2 b).2; rw [← heq, he1_φ] at this; subst this; exact absurd heq he1_ne
      · simp at heq; have := (ctx.hψ_spec j2 b).2; rw [← heq, he2_φ] at this; subst this; exact absurd heq he2_ne
    · have hj1 : j1 = 34 ∨ j1 = 35 := by simp at h1; omega
      have hj2 : j2 = 34 ∨ j2 = 35 := by simp at h2; omega
      rcases hj1 with rfl | rfl <;> rcases hj2 with rfl | rfl
      · rfl
      · simp [idx] at heq; exact absurd heq he12
      · simp [idx] at heq; exact absurd heq.symm he12
      · rfl
  have hidx_cov : ∀ u ∈ spec.vars, ∀ c < ctx.L, clHasVar (ctx.φ c) u = true → ∃ j < 34 + spec.extra.length, idx j = c := by
    intro u _ c hc _
    by_cases h1 : ctx.φ c = d1
    · rcases hcov1 c hc h1 with rfl | rfl
      · exact ⟨d1, by rw [hex]; simp; omega, by simp [idx, hd1]⟩
      · exact ⟨34, by rw [hex]; simp, by simp [idx]⟩
    · by_cases h2 : ctx.φ c = d2
      · rcases hcov2 c hc h2 with rfl | rfl
        · exact ⟨d2, by rw [hex]; simp; omega, by simp [idx, hd2]⟩
        · exact ⟨35, by rw [hex]; simp, by simp [idx]⟩
      · have hφlt := (ctx.hφ_spec c hc).1
        have hceq := ctx.uniq_pre c hc (hnd_other (ctx.φ c) hφlt h1 h2)
        exact ⟨ctx.φ c, by rw [hex]; simp; omega, by simp [idx, hφlt, hceq.symm]⟩
  apply ctx.multi_case_sound spec idx hcase (by rw [hex]; simp) hidx_lt hidx_inj hidx_φ hidx_cov
  · intro vi hvi v hv
    let u := spec.vars.getD vi 0
    have hu_mem : u ∈ spec.vars := by
      dsimp [u]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvi, Option.getD_some]; exact List.getElem_mem hvi
    have hu_lt : u < 31 := hvars_lt u hu_mem
    have hv_lt : v < ctx.L := List.mem_range.mp (List.mem_filter.mp hv).1
    have hfu : ctx.f v / 2 = u := beq_iff_eq.mp (List.mem_filter.mp hv).2
    exact ctx.sbUnitFast_mem_blks u spec.extra none (spec.blks.getD vi []) idx v hu_lt
      (by rw [hex]; simp) (by rw [hex]; simp [hd1, hd2]) (spec.extra.filter (clHasVar · u)) none rfl rfl (hsb vi hvi)
      hidx_lt hidx_inj hidx_φ (hidx_cov u hu_mem) hv_lt hfu
      (fun d0 hd0 honly => absurd (ctx.no_donly_of_cnt_le2 hle2_all v d0 hv_lt hd0 honly) id)
  · rw [had]; trivial

end FoldCtx

namespace FoldCtx

theorem v123_k0_bound (ctx : FoldCtx)
    (hnd : ∀ d < 34, inS123 d = true → ctx.isDup d = false) :
    (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ 5 := by
  have h := ctx.apply_case_0 case_K0_spec case_K0_ok rfl rfl
    (fun u hu d hd hcl => by
      have hs : inS123 d = true := by
        have hx := List.all_eq_true.mp h_s123_exact d (List.mem_range.mpr hd)
        have h123 : (clHasVar d 1 || clHasVar d 2 || clHasVar d 3) = true := by
          simp only [case_K0_spec, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl <;> simp [hcl]
        rw [h123] at hx; exact beq_iff_eq.mp hx
      exact hnd d hd hs)
    (fun vi hvi => by match vi with | 0 => exact sbU_0_ok | 1 => exact sbU_1_ok | 2 => exact sbU_2_ok | _ + 3 => simp [case_K0_spec] at hvi; omega)
  simpa [case_K0_spec, Nat.add_assoc] using h

theorem v123_k1_bound (ctx : FoldCtx) (d1 e1 : Nat) (hd1 : d1 < 34) (hs1 : inS123 d1 = true)
    (he1_lt : e1 < ctx.L) (he1_ne : e1 ≠ ctx.ψ d1) (he1_φ : ctx.φ e1 = d1)
    (hcov1 : ∀ c < ctx.L, ctx.φ c = d1 → c = ctx.ψ d1 ∨ c = e1) (hcnt1 : ctx.cnt d1 = 2)
    (hnd_other : ∀ u ∈ ([1, 2, 3] : List Nat), ∀ d < 34, d ≠ d1 → clHasVar d u = true → ctx.isDup d = false) :
    (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if d1 == 30 || d1 == 31 then 5 else 6 := by
  unfold inS123 at hs1; simp only [Bool.or_eq_true, beq_iff_eq] at hs1
  rcases hs1 with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · have h := ctx.apply_case_1 case_K1_0_spec 0 e1 case_K1_0_ok rfl rfl (by omega) he1_lt he1_ne he1_φ hcov1 hcnt1
      (fun u hu d' hd' hne hcl => hnd_other u hu d' hd' hne hcl) (fun vi hvi => by match vi with | 0 => exact sbU_3_ok | 1 => exact sbU_4_ok | 2 => exact sbU_2_ok | _ + 3 => simp [case_K1_0_spec] at hvi; omega)
    simp only [case_K1_0_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    show (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if 0 == 30 || 0 == 31 then 5 else 6
    rw [show (if 0 == 30 || 0 == 31 then 5 else 6) = 6 from rfl]; omega
  · have h := ctx.apply_case_1 case_K1_1_spec 1 e1 case_K1_1_ok rfl rfl (by omega) he1_lt he1_ne he1_φ hcov1 hcnt1
      (fun u hu d' hd' hne hcl => hnd_other u hu d' hd' hne hcl) (fun vi hvi => by match vi with | 0 => exact sbU_5_ok | 1 => exact sbU_6_ok | 2 => exact sbU_7_ok | _ + 3 => simp [case_K1_1_spec] at hvi; omega)
    simp only [case_K1_1_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    show (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if 1 == 30 || 1 == 31 then 5 else 6
    rw [show (if 1 == 30 || 1 == 31 then 5 else 6) = 6 from rfl]; omega
  · have h := ctx.apply_case_1 case_K1_2_spec 2 e1 case_K1_2_ok rfl rfl (by omega) he1_lt he1_ne he1_φ hcov1 hcnt1
      (fun u hu d' hd' hne hcl => hnd_other u hu d' hd' hne hcl) (fun vi hvi => by match vi with | 0 => exact sbU_8_ok | 1 => exact sbU_9_ok | 2 => exact sbU_10_ok | _ + 3 => simp [case_K1_2_spec] at hvi; omega)
    simp only [case_K1_2_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    show (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if 2 == 30 || 2 == 31 then 5 else 6
    rw [show (if 2 == 30 || 2 == 31 then 5 else 6) = 6 from rfl]; omega
  · have h := ctx.apply_case_1 case_K1_3_spec 3 e1 case_K1_3_ok rfl rfl (by omega) he1_lt he1_ne he1_φ hcov1 hcnt1
      (fun u hu d' hd' hne hcl => hnd_other u hu d' hd' hne hcl) (fun vi hvi => by match vi with | 0 => exact sbU_11_ok | 1 => exact sbU_12_ok | 2 => exact sbU_13_ok | _ + 3 => simp [case_K1_3_spec] at hvi; omega)
    simp only [case_K1_3_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    show (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if 3 == 30 || 3 == 31 then 5 else 6
    rw [show (if 3 == 30 || 3 == 31 then 5 else 6) = 6 from rfl]; omega
  · have h := ctx.apply_case_1 case_K1_5_spec 5 e1 case_K1_5_ok rfl rfl (by omega) he1_lt he1_ne he1_φ hcov1 hcnt1
      (fun u hu d' hd' hne hcl => hnd_other u hu d' hd' hne hcl) (fun vi hvi => by match vi with | 0 => exact sbU_0_ok | 1 => exact sbU_1_ok | 2 => exact sbU_14_ok | _ + 3 => simp [case_K1_5_spec] at hvi; omega)
    simp only [case_K1_5_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    show (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if 5 == 30 || 5 == 31 then 5 else 6
    rw [show (if 5 == 30 || 5 == 31 then 5 else 6) = 6 from rfl]; omega
  · have h := ctx.apply_case_1 case_K1_30_spec 30 e1 case_K1_30_ok rfl rfl (by omega) he1_lt he1_ne he1_φ hcov1 hcnt1
      (fun u hu d' hd' hne hcl => hnd_other u hu d' hd' hne hcl) (fun vi hvi => by match vi with | 0 => exact sbU_0_ok | 1 => exact sbU_1_ok | 2 => exact sbU_15_ok | _ + 3 => simp [case_K1_30_spec] at hvi; omega)
    simp only [case_K1_30_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    show (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if 30 == 30 || 30 == 31 then 5 else 6
    rw [show (if 30 == 30 || 30 == 31 then 5 else 6) = 5 from rfl]; omega
  · have h := ctx.apply_case_1 case_K1_31_spec 31 e1 case_K1_31_ok rfl rfl (by omega) he1_lt he1_ne he1_φ hcov1 hcnt1
      (fun u hu d' hd' hne hcl => hnd_other u hu d' hd' hne hcl) (fun vi hvi => by match vi with | 0 => exact sbU_0_ok | 1 => exact sbU_1_ok | 2 => exact sbU_16_ok | _ + 3 => simp [case_K1_31_spec] at hvi; omega)
    simp only [case_K1_31_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    show (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if 31 == 30 || 31 == 31 then 5 else 6
    rw [show (if 31 == 30 || 31 == 31 then 5 else 6) = 5 from rfl]; omega

theorem v123_k2a_bound (ctx : FoldCtx) (d1 e1 e2 : Nat) (hd1 : d1 < 34) (hs1 : inS123 d1 = true)
    (he1_lt : e1 < ctx.L) (he2_lt : e2 < ctx.L) (he1_ne : e1 ≠ ctx.ψ d1) (he2_ne : e2 ≠ ctx.ψ d1) (he12 : e1 ≠ e2)
    (he1_φ : ctx.φ e1 = d1) (he2_φ : ctx.φ e2 = d1)
    (hcov2 : ∀ c < ctx.L, ctx.φ c = d1 → c = ctx.ψ d1 ∨ c = e1 ∨ c = e2) (hcnt1 : ctx.cnt d1 = 3)
    (hnd_other : ∀ d < 34, d ≠ d1 → ctx.isDup d = false) :
    (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if d1 == 0 || d1 == 30 || d1 == 31 then 6 else 7 := by
  unfold inS123 at hs1; simp only [Bool.or_eq_true, beq_iff_eq] at hs1
  rcases hs1 with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · have h := ctx.apply_case_2A case_K2A_0_spec 0 e1 e2 case_K2A_0_ok rfl rfl (by omega) he1_lt he2_lt he1_ne he2_ne he12 he1_φ he2_φ hcov2 hcnt1 hnd_other
      (fun vi hvi => by match vi with | 0 => exact sbU_17_ok | 1 => exact sbU_18_ok | 2 => exact sbU_2_ok | _ + 3 => simp [case_K2A_0_spec] at hvi; omega)
    simp only [case_K2A_0_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    show (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if 0 == 0 || 0 == 30 || 0 == 31 then 6 else 7
    rw [show (if 0 == 0 || 0 == 30 || 0 == 31 then 6 else 7) = 6 from rfl]; omega
  · have h := ctx.apply_case_2A case_K2A_1_spec 1 e1 e2 case_K2A_1_ok rfl rfl (by omega) he1_lt he2_lt he1_ne he2_ne he12 he1_φ he2_φ hcov2 hcnt1 hnd_other
      (fun vi hvi => by match vi with | 0 => exact sbU_19_ok | 1 => exact sbU_20_ok | 2 => exact sbU_21_ok | _ + 3 => simp [case_K2A_1_spec] at hvi; omega)
    simp only [case_K2A_1_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    show (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if 1 == 0 || 1 == 30 || 1 == 31 then 6 else 7
    rw [show (if 1 == 0 || 1 == 30 || 1 == 31 then 6 else 7) = 7 from rfl]; omega
  · have h := ctx.apply_case_2A case_K2A_2_spec 2 e1 e2 case_K2A_2_ok rfl rfl (by omega) he1_lt he2_lt he1_ne he2_ne he12 he1_φ he2_φ hcov2 hcnt1 hnd_other
      (fun vi hvi => by match vi with | 0 => exact sbU_22_ok | 1 => exact sbU_23_ok | 2 => exact sbU_24_ok | _ + 3 => simp [case_K2A_2_spec] at hvi; omega)
    simp only [case_K2A_2_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    show (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if 2 == 0 || 2 == 30 || 2 == 31 then 6 else 7
    rw [show (if 2 == 0 || 2 == 30 || 2 == 31 then 6 else 7) = 7 from rfl]; omega
  · have h := ctx.apply_case_2A case_K2A_3_spec 3 e1 e2 case_K2A_3_ok rfl rfl (by omega) he1_lt he2_lt he1_ne he2_ne he12 he1_φ he2_φ hcov2 hcnt1 hnd_other
      (fun vi hvi => by match vi with | 0 => exact sbU_25_ok | 1 => exact sbU_26_ok | 2 => exact sbU_27_ok | _ + 3 => simp [case_K2A_3_spec] at hvi; omega)
    simp only [case_K2A_3_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    show (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if 3 == 0 || 3 == 30 || 3 == 31 then 6 else 7
    rw [show (if 3 == 0 || 3 == 30 || 3 == 31 then 6 else 7) = 7 from rfl]; omega
  · have h := ctx.apply_case_2A case_K2A_5_spec 5 e1 e2 case_K2A_5_ok rfl rfl (by omega) he1_lt he2_lt he1_ne he2_ne he12 he1_φ he2_φ hcov2 hcnt1 hnd_other
      (fun vi hvi => by match vi with | 0 => exact sbU_0_ok | 1 => exact sbU_1_ok | 2 => exact sbU_28_ok | _ + 3 => simp [case_K2A_5_spec] at hvi; omega)
    simp only [case_K2A_5_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    show (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if 5 == 0 || 5 == 30 || 5 == 31 then 6 else 7
    rw [show (if 5 == 0 || 5 == 30 || 5 == 31 then 6 else 7) = 7 from rfl]; omega
  · have h := ctx.apply_case_2A case_K2A_30_spec 30 e1 e2 case_K2A_30_ok rfl rfl (by omega) he1_lt he2_lt he1_ne he2_ne he12 he1_φ he2_φ hcov2 hcnt1 hnd_other
      (fun vi hvi => by match vi with | 0 => exact sbU_0_ok | 1 => exact sbU_1_ok | 2 => exact sbU_29_ok | _ + 3 => simp [case_K2A_30_spec] at hvi; omega)
    simp only [case_K2A_30_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    show (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if 30 == 0 || 30 == 30 || 30 == 31 then 6 else 7
    rw [show (if 30 == 0 || 30 == 30 || 30 == 31 then 6 else 7) = 6 from rfl]; omega
  · have h := ctx.apply_case_2A case_K2A_31_spec 31 e1 e2 case_K2A_31_ok rfl rfl (by omega) he1_lt he2_lt he1_ne he2_ne he12 he1_φ he2_φ hcov2 hcnt1 hnd_other
      (fun vi hvi => by match vi with | 0 => exact sbU_0_ok | 1 => exact sbU_1_ok | 2 => exact sbU_30_ok | _ + 3 => simp [case_K2A_31_spec] at hvi; omega)
    simp only [case_K2A_31_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
    show (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ if 31 == 0 || 31 == 30 || 31 == 31 then 6 else 7
    rw [show (if 31 == 0 || 31 == 30 || 31 == 31 then 6 else 7) = 6 from rfl]; omega

theorem v123_k2b_s123_bound (ctx : FoldCtx) (d1 d2 e1 e2 : Nat)
    (hd1 : d1 < 34) (hd2 : d2 < 34) (hlt12 : d1 < d2) (hs1 : inS123 d1 = true) (hs2 : inS123 d2 = true)
    (he1_lt : e1 < ctx.L) (he2_lt : e2 < ctx.L) (he1_ne : e1 ≠ ctx.ψ d1) (he2_ne : e2 ≠ ctx.ψ d2)
    (he1_φ : ctx.φ e1 = d1) (he2_φ : ctx.φ e2 = d2)
    (hcov1 : ∀ c < ctx.L, ctx.φ c = d1 → c = ctx.ψ d1 ∨ c = e1)
    (hcov2 : ∀ c < ctx.L, ctx.φ c = d2 → c = ctx.ψ d2 ∨ c = e2)
    (hcnt1 : ctx.cnt d1 = 2) (hcnt2 : ctx.cnt d2 = 2)
    (hnd_other : ∀ d < 34, d ≠ d1 → d ≠ d2 → ctx.isDup d = false) :
    (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ 7 := by
  if h12 : d1 = 0 ∧ d2 = 1 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_0_1_spec 0 1 e1 e2 case_K2B_0_1_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_33_ok | 1 => exact sbU_34_ok | 2 => exact sbU_7_ok | _ + 3 => simp [case_K2B_0_1_spec] at hvi; omega)
    simp only [case_K2B_0_1_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 0 ∧ d2 = 2 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_0_2_spec 0 2 e1 e2 case_K2B_0_2_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_35_ok | 1 => exact sbU_36_ok | 2 => exact sbU_10_ok | _ + 3 => simp [case_K2B_0_2_spec] at hvi; omega)
    simp only [case_K2B_0_2_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 0 ∧ d2 = 3 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_0_3_spec 0 3 e1 e2 case_K2B_0_3_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_37_ok | 1 => exact sbU_38_ok | 2 => exact sbU_13_ok | _ + 3 => simp [case_K2B_0_3_spec] at hvi; omega)
    simp only [case_K2B_0_3_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 0 ∧ d2 = 5 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_0_5_spec 0 5 e1 e2 case_K2B_0_5_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_3_ok | 1 => exact sbU_4_ok | 2 => exact sbU_14_ok | _ + 3 => simp [case_K2B_0_5_spec] at hvi; omega)
    simp only [case_K2B_0_5_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 0 ∧ d2 = 30 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_0_30_spec 0 30 e1 e2 case_K2B_0_30_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_3_ok | 1 => exact sbU_4_ok | 2 => exact sbU_15_ok | _ + 3 => simp [case_K2B_0_30_spec] at hvi; omega)
    simp only [case_K2B_0_30_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 0 ∧ d2 = 31 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_0_31_spec 0 31 e1 e2 case_K2B_0_31_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_3_ok | 1 => exact sbU_4_ok | 2 => exact sbU_16_ok | _ + 3 => simp [case_K2B_0_31_spec] at hvi; omega)
    simp only [case_K2B_0_31_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 1 ∧ d2 = 2 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_1_2_spec 1 2 e1 e2 case_K2B_1_2_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_39_ok | 1 => exact sbU_40_ok | 2 => exact sbU_41_ok | _ + 3 => simp [case_K2B_1_2_spec] at hvi; omega)
    simp only [case_K2B_1_2_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 1 ∧ d2 = 3 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_1_3_spec 1 3 e1 e2 case_K2B_1_3_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_42_ok | 1 => exact sbU_43_ok | 2 => exact sbU_44_ok | _ + 3 => simp [case_K2B_1_3_spec] at hvi; omega)
    simp only [case_K2B_1_3_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 1 ∧ d2 = 5 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_1_5_spec 1 5 e1 e2 case_K2B_1_5_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_5_ok | 1 => exact sbU_6_ok | 2 => exact sbU_45_ok | _ + 3 => simp [case_K2B_1_5_spec] at hvi; omega)
    simp only [case_K2B_1_5_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 1 ∧ d2 = 30 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_1_30_spec 1 30 e1 e2 case_K2B_1_30_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_5_ok | 1 => exact sbU_6_ok | 2 => exact sbU_46_ok | _ + 3 => simp [case_K2B_1_30_spec] at hvi; omega)
    simp only [case_K2B_1_30_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 1 ∧ d2 = 31 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_1_31_spec 1 31 e1 e2 case_K2B_1_31_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_5_ok | 1 => exact sbU_6_ok | 2 => exact sbU_47_ok | _ + 3 => simp [case_K2B_1_31_spec] at hvi; omega)
    simp only [case_K2B_1_31_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 2 ∧ d2 = 3 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_2_3_spec 2 3 e1 e2 case_K2B_2_3_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_48_ok | 1 => exact sbU_49_ok | 2 => exact sbU_50_ok | _ + 3 => simp [case_K2B_2_3_spec] at hvi; omega)
    simp only [case_K2B_2_3_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 2 ∧ d2 = 5 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_2_5_spec 2 5 e1 e2 case_K2B_2_5_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_8_ok | 1 => exact sbU_9_ok | 2 => exact sbU_51_ok | _ + 3 => simp [case_K2B_2_5_spec] at hvi; omega)
    simp only [case_K2B_2_5_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 2 ∧ d2 = 30 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_2_30_spec 2 30 e1 e2 case_K2B_2_30_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_8_ok | 1 => exact sbU_9_ok | 2 => exact sbU_52_ok | _ + 3 => simp [case_K2B_2_30_spec] at hvi; omega)
    simp only [case_K2B_2_30_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 2 ∧ d2 = 31 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_2_31_spec 2 31 e1 e2 case_K2B_2_31_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_8_ok | 1 => exact sbU_9_ok | 2 => exact sbU_53_ok | _ + 3 => simp [case_K2B_2_31_spec] at hvi; omega)
    simp only [case_K2B_2_31_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 3 ∧ d2 = 5 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_3_5_spec 3 5 e1 e2 case_K2B_3_5_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_11_ok | 1 => exact sbU_12_ok | 2 => exact sbU_54_ok | _ + 3 => simp [case_K2B_3_5_spec] at hvi; omega)
    simp only [case_K2B_3_5_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 3 ∧ d2 = 30 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_3_30_spec 3 30 e1 e2 case_K2B_3_30_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_11_ok | 1 => exact sbU_12_ok | 2 => exact sbU_55_ok | _ + 3 => simp [case_K2B_3_30_spec] at hvi; omega)
    simp only [case_K2B_3_30_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 3 ∧ d2 = 31 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_3_31_spec 3 31 e1 e2 case_K2B_3_31_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_11_ok | 1 => exact sbU_12_ok | 2 => exact sbU_56_ok | _ + 3 => simp [case_K2B_3_31_spec] at hvi; omega)
    simp only [case_K2B_3_31_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 5 ∧ d2 = 30 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_5_30_spec 5 30 e1 e2 case_K2B_5_30_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_0_ok | 1 => exact sbU_1_ok | 2 => exact sbU_57_ok | _ + 3 => simp [case_K2B_5_30_spec] at hvi; omega)
    simp only [case_K2B_5_30_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 5 ∧ d2 = 31 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_5_31_spec 5 31 e1 e2 case_K2B_5_31_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_0_ok | 1 => exact sbU_1_ok | 2 => exact sbU_58_ok | _ + 3 => simp [case_K2B_5_31_spec] at hvi; omega)
    simp only [case_K2B_5_31_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  if h12 : d1 = 30 ∧ d2 = 31 then
    obtain ⟨rfl, rfl⟩ := h12
    have h := ctx.apply_case_2B case_K2B_30_31_spec 30 31 e1 e2 case_K2B_30_31_ok rfl rfl (by omega) (by omega) (by omega)
      he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_0_ok | 1 => exact sbU_1_ok | 2 => exact sbU_59_ok | _ + 3 => simp [case_K2B_30_31_spec] at hvi; omega)
    simp only [case_K2B_30_31_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h; omega
  else
  exfalso; unfold inS123 at hs1 hs2
  simp only [Bool.or_eq_true, beq_iff_eq] at hs1 hs2
  rcases hs1 with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
  rcases hs2 with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
  simp_all <;> omega

theorem no_fold (ctx : FoldCtx) : False := by
  have hL_ge := ctx.hL_ge
  have hL_le : ctx.L ≤ 36 := ctx.hlen_le
  have ⟨hdup_sum, hL_sp, hM_sp, hdup_ge⟩ := ctx.dup_summary
  have hdupPre_eq : ctx.dupPre.length = ctx.dupClauses.length + (ctx.L - 34) := by omega
  have hdupCl_le2 : ctx.dupClauses.length ≤ 2 := by omega
  have hdup_pos : 34 < ctx.L → 1 ≤ ctx.dupClauses.length := by
    intro hgt
    cases hc : ctx.dupClauses with
    | nil => rw [hc] at hdup_sum hdupPre_eq; simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_add] at hdup_sum hdupPre_eq; omega
    | cons _ _ => simp
  let non123 : List Nat := (List.range 31).filter (fun u => !([1, 2, 3] : List Nat).contains u)
  have hnon123_len : non123.length = 28 := by decide +kernel
  have hnon123_mem : ∀ u ∈ non123, u < 31 ∧ u ≠ 1 ∧ u ≠ 2 ∧ u ≠ 3 := by
    intro u hu
    have hm := List.mem_filter.mp hu
    refine ⟨List.mem_range.mp hm.1, ?_, ?_, ?_⟩
    · intro h; subst h; simp at hm
    · intro h; subst h; simp at hm
    · intro h; subst h; simp at hm
  have hsplit123 := ctx.sum_pre_split [1, 2, 3] (by decide) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsplit123
  change (ctx.pre 1).length + ((ctx.pre 2).length + (ctx.pre 3).length) + (non123.map (fun u => (ctx.pre u).length)).sum = ctx.L at hsplit123

  by_cases hL34 : ctx.L = 34
  ·
    have hdup0 : ctx.dupClauses.length = 0 := by omega
    have hall_nd : ∀ d < 34, ctx.isDup d = false := by
      intro d hd; cases hi : ctx.isDup d
      · rfl
      · exfalso
        have hm : d ∈ ctx.dupClauses := List.mem_filter.mpr ⟨List.mem_range.mpr hd, hi⟩
        cases hc : ctx.dupClauses with
        | nil => rw [hc] at hm; cases hm
        | cons _ _ => rw [hc] at hdup0; simp at hdup0
    have hnon_le : (non123.map (fun u => (ctx.pre u).length)).sum ≤ 28 := by
      have h1 := sum_le_sum (fun u => (ctx.pre u).length) (fun _ => 1) non123 (fun u hu => by
        have ⟨hu31, h1, h2, h3⟩ := hnon123_mem u hu
        exact ctx.sw0_bound u hu31 h1 h2 h3 (fun d hd _ => hall_nd d hd))
      have h2 := sum_eq_one (fun _ => 1) non123 (fun _ _ => rfl)
      omega
    have hv123 := ctx.v123_k0_bound (fun d hd _ => hall_nd d hd)
    omega
  · by_cases hL35 : ctx.L = 35
    ·
      have hdup_ge1 : 1 ≤ ctx.dupClauses.length := hdup_pos (by omega)
      have hdup1 : ctx.dupClauses.length = 1 := by omega
      obtain ⟨d1, hd1, hdup_eq, _, hnd_other⟩ := ctx.dupClauses_eq_one hdup1
      have hcnt1 : ctx.cnt d1 = 2 := by rw [hdup_eq] at hdup_sum; simp at hdup_sum; omega
      obtain ⟨e1, he1_lt, he1_ne, he1_φ, hcov1⟩ := ctx.extract_one_extra d1 hd1 hcnt1
      have hnon_each : ∀ u ∈ non123, (ctx.pre u).length ≤ if clHasVar d1 u && isExc1 u d1 then 2 else 1 := by
        intro u hu
        have ⟨hu31, h1, h2, h3⟩ := hnon123_mem u hu
        by_cases hce : (clHasVar d1 u && isExc1 u d1) = true
        · simp only [hce, ↓reduceIte]

          rw [Bool.and_eq_true] at hce
          have hdeg3 : (occList.getD u []).length = 3 := by
            have h : (List.range 31).all (fun u => !(u == 7 || u == 8 || u == 13 || u == 14) || (occList.getD u []).length == 3) = true := by decide +kernel
            have h1' := List.all_eq_true.mp h u (List.mem_range.mpr hu31)
            have hexc := hce.2; unfold isExc1 at hexc
            have hu_in : (u == 7 || u == 8 || u == 13 || u == 14) = true := by
              simp only [Bool.or_eq_true, Bool.and_eq_true] at hexc ⊢
              rcases hexc with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩
              · exact Or.inl (Or.inl (Or.inl h))
              · exact Or.inl (Or.inl (Or.inr h))
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
            simp [hu_in] at h1'; exact h1'
          have hcl_le4 : (ctx.clausesWithU u).length ≤ 4 := by
            rw [ctx.clausesWithU_len u hu31]
            obtain ⟨p1, hp1, hpu1⟩ := unique_pos_of_clHasVar d1 u hd1 hce.1
            have hm1 : (d1, p1) ∈ occList.getD u [] := by have := (occ_complete d1 p1 hd1 hp1).2; rwa [hpu1] at this
            have hperm := (List.perm_cons_erase hm1).symm
            rw [← perm_sum_eq (hperm.map (fun dp => ctx.cnt dp.1)), List.map_cons, List.sum_cons, hcnt1]
            have hrest : (((occList.getD u []).erase (d1, p1)).map (fun dp => ctx.cnt dp.1)).sum =
                ((occList.getD u []).erase (d1, p1)).length := by
              apply sum_eq_one
              intro dp hdp
              have hdp_mem := List.mem_of_mem_erase hdp
              have ⟨hdp1, hdp2, hpu⟩ := occ_mem_spec u hu31 dp hdp_mem
              have hne1 : dp.1 ≠ d1 := by
                intro heq
                have hpeq : dp.2 = p1 := cl_var_distinct d1 dp.2 p1 hd1 hdp2 hp1 (by rw [heq] at hpu; exact hpu.trans hpu1.symm)
                have : dp = (d1, p1) := Prod.ext heq hpeq; subst this
                exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (occ_nodup u hu31))).1 hdp
              have hnd := hnd_other dp.1 hdp1 hne1
              have hpos := ctx.cnt_pos dp.1 hdp1
              have hle1 : ¬ (1 < ctx.cnt dp.1) := fun hgt => by unfold isDup at hnd; rw [decide_eq_true hgt] at hnd; cases hnd
              omega
            rw [hrest]; have hl := hperm.length_eq; simp only [List.length_cons] at hl; omega
          have h2le := ctx.two_mul_pre_le_clausesWithU u hu31; omega
        · have hcef : (clHasVar d1 u && isExc1 u d1) = false := Bool.eq_false_iff.mpr hce
          simp only [hcef, Bool.false_eq_true, ↓reduceIte]
          by_cases hd1u : clHasVar d1 u = true
          · have hexc_f : isExc1 u d1 = false := by rw [hd1u, Bool.true_and] at hcef; exact hcef
            exact ctx.pre_le_one_of_one_dup u d1 hu31 h1 h2 h3 hd1 hcnt1 (fun d hd _ hne => hnd_other d hd hne) hexc_f
          · exact ctx.sw0_bound u hu31 h1 h2 h3 (fun d hd hcl => hnd_other d hd (fun h => by rw [h] at hcl; exact hd1u hcl))
      by_cases hs1 : inS123 d1 = true
      ·
        have hclean := List.all_eq_true.mp h_k1_123clean d1 (List.mem_range.mpr hd1)
        simp only [hs1, Bool.not_true, Bool.false_or, List.all_eq_true] at hclean
        have hnon_le : (non123.map (fun u => (ctx.pre u).length)).sum ≤ 28 := by
          have h1 := sum_le_sum (fun u => (ctx.pre u).length) (fun _ => 1) non123 (fun u hu => by
            have ⟨hu31, h1, h2, h3⟩ := hnon123_mem u hu
            have hle := hnon_each u hu
            have hno : (clHasVar d1 u && isExc1 u d1) = false := by
              have hfilt_mem : u ∈ (List.range 31).filter (fun u => u != 1 && u != 2 && u != 3) :=
                List.mem_filter.mpr ⟨List.mem_range.mpr hu31, by simp [bne_iff_ne, h1, h2, h3]⟩
              exact (Bool.not_eq_true' _).mp (hclean u hfilt_mem)
            rw [hno] at hle; exact hle)
          have h2 := sum_eq_one (fun _ => 1) non123 (fun _ _ => rfl)
          omega
        have hv123 := ctx.v123_k1_bound d1 e1 hd1 hs1 he1_lt he1_ne he1_φ hcov1 hcnt1 (fun _ _ d hd hne _ => hnd_other d hd hne)
        have hv123' : (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ 6 := by split at hv123 <;> omega
        omega
      ·
        have hs1f : inS123 d1 = false := Bool.eq_false_iff.mpr hs1
        have hv123 := ctx.v123_k0_bound (fun d hd hs => hnd_other d hd (fun h => by rw [h, hs1f] at hs; cases hs))
        have hsum_chk := List.all_eq_true.mp h_k1_non123 d1 (List.mem_range.mpr hd1)
        simp only [hs1f, Bool.false_or, decide_eq_true_eq] at hsum_chk
        rw [foldl_add_eq_sum, Nat.zero_add] at hsum_chk
        have hnon_eq : non123 = (List.range 31).filter (fun u => u != 1 && u != 2 && u != 3) := by decide +kernel
        have hnon_le : (non123.map (fun u => (ctx.pre u).length)).sum ≤ 29 := by
          have h1 := sum_le_sum (fun u => (ctx.pre u).length) (fun u => if clHasVar d1 u && isExc1 u d1 then 2 else 1) non123 hnon_each
          rw [← hnon_eq] at hsum_chk; omega
        omega
    ·
      have hL36 : ctx.L = 36 := by omega
      have hdup_ge1 : 1 ≤ ctx.dupClauses.length := hdup_pos (by omega)
      by_cases hdup1 : ctx.dupClauses.length = 1
      ·
        obtain ⟨d1, hd1, hdup_eq, _, hnd_other⟩ := ctx.dupClauses_eq_one hdup1
        have hcnt1 : ctx.cnt d1 = 3 := by rw [hdup_eq] at hdup_sum; simp at hdup_sum; omega
        obtain ⟨e1, he1_lt, e2, he2_lt, he1_ne, he2_ne, he12, he1_φ, he2_φ, hcov2⟩ := ctx.extract_two_extras d1 hd1 hcnt1
        have ⟨hψ1_lt, hφψ1⟩ := ctx.hψ_spec d1 hd1
        have hat1 := ctx.at_most_one_only d1 (ctx.ψ d1) e1 e2 hd1 hψ1_lt he1_lt he2_lt (Ne.symm he1_ne) (Ne.symm he2_ne) he12 hφψ1 he1_φ he2_φ hcov2

        let isOnly (v : Nat) : Bool := !decide (∃ c < ctx.L, ctx.φ c ≠ d1 ∧ ctx.hasVar c v = true)
        let allOnly := (List.range ctx.L).filter isOnly
        have hallOnly_le1 : allOnly.length ≤ 1 := by
          have hnd : allOnly.Nodup := List.nodup_range.filter _
          cases hf : allOnly with
          | nil => simp
          | cons v1 rest =>
            cases rest with
            | nil => simp
            | cons v2 _ =>
              exfalso
              rw [hf] at hnd
              have hne : v1 ≠ v2 := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
              have hm1 : v1 ∈ allOnly := by rw [hf]; simp
              have hm2 : v2 ∈ allOnly := by rw [hf]; simp
              have ho : ∀ v ∈ allOnly, ∀ c < ctx.L, ctx.hasVar c v = true → ctx.φ c = d1 := by
                intro v hv c hc hvc
                have hno := (List.mem_filter.mp hv).2
                apply Classical.byContradiction; intro hne_d
                have hdec : decide (∃ c < ctx.L, ctx.φ c ≠ d1 ∧ ctx.hasVar c v = true) = true := decide_eq_true ⟨c, hc, hne_d, hvc⟩
                dsimp [isOnly] at hno; rw [hdec] at hno; cases hno
              exact hne (hat1 v1 v2 (List.mem_range.mp (List.mem_filter.mp hm1).1) (List.mem_range.mp (List.mem_filter.mp hm2).1) (ho v1 hm1) (ho v2 hm2))

        have hsum_nonOnly_add : ∀ (S : List Nat), S.Nodup → (∀ u ∈ S, u < 31) →
            (S.map (fun u => (ctx.pre u).length)).sum ≤ (S.map (fun u => (ctx.preNonOnly d1 u).length)).sum + 1 := by
          intro S hndS hltS
          have hpre_sp : ∀ u, (ctx.pre u).length = (ctx.preNonOnly d1 u).length + ((ctx.pre u).filter isOnly).length := by
            intro u
            unfold preNonOnly isOnly
            exact (filter_len_add_not (fun v => decide (∃ c < ctx.L, ctx.φ c ≠ d1 ∧ ctx.hasVar c v = true)) (ctx.pre u)).symm
          have h1 : (S.map (fun u => (ctx.pre u).length)).sum =
              (S.map (fun u => (ctx.preNonOnly d1 u).length)).sum +
              (S.map (fun u => ((ctx.pre u).filter isOnly).length)).sum := by
            clear hndS hltS
            induction S with
            | nil => simp
            | cons x xs ih => rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, hpre_sp x, ih]; omega
          rw [h1]
          have h2 : (S.map (fun u => ((ctx.pre u).filter isOnly).length)).sum ≤ allOnly.length := by
            have heq_f : ∀ u, (ctx.pre u).filter isOnly = allOnly.filter (fun v => ctx.f v / 2 == u) := by
              intro u; unfold pre allOnly; rw [List.filter_filter, List.filter_filter]
              apply List.filter_congr; intro v _; exact Bool.and_comm _ _
            have hpart : ∀ (xs : List Nat), xs.Nodup →
                (allOnly.filter (fun v => xs.contains (ctx.f v / 2))).length =
                (xs.map (fun u => (allOnly.filter (fun v => ctx.f v / 2 == u)).length)).sum := by
              intro xs; induction xs with
              | nil => intro _; simp
              | cons u us ih =>
                intro hnd'
                have ⟨hnot, hnd''⟩ := List.nodup_cons.mp hnd'
                rw [List.map_cons, List.sum_cons, ← ih hnd'']
                have hsp : ∀ (vs : List Nat),
                    (vs.filter (fun v => (u :: us).contains (ctx.f v / 2))).length =
                    (vs.filter (fun v => ctx.f v / 2 == u)).length + (vs.filter (fun v => us.contains (ctx.f v / 2))).length := by
                  intro vs; induction vs with
                  | nil => rfl
                  | cons v vs ihv =>
                    rw [List.filter_cons, List.filter_cons, List.filter_cons]
                    by_cases heq : ctx.f v / 2 = u
                    · have hb1 : (ctx.f v / 2 == u) = true := beq_iff_eq.mpr heq
                      have hb0 : (u :: us).contains (ctx.f v / 2) = true := List.contains_iff_exists_mem_beq.mpr ⟨u, List.mem_cons_self, hb1⟩
                      have hb3 : us.contains (ctx.f v / 2) = false := by
                        cases h : us.contains (ctx.f v / 2)
                        · rfl
                        · exfalso; obtain ⟨y, hy, hye⟩ := List.contains_iff_exists_mem_beq.mp h
                          rw [heq] at hye; rw [← beq_iff_eq.mp hye] at hy; exact hnot hy
                      simp only [hb0, hb1, hb3, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
                    · have hb1 : (ctx.f v / 2 == u) = false := beq_false_of_ne heq
                      have hb0 : (u :: us).contains (ctx.f v / 2) = us.contains (ctx.f v / 2) := by
                        cases h : us.contains (ctx.f v / 2)
                        · cases h2 : (u :: us).contains (ctx.f v / 2)
                          · rfl
                          · exfalso; obtain ⟨y, hy, hye⟩ := List.contains_iff_exists_mem_beq.mp h2
                            rcases List.mem_cons.mp hy with rfl | hm
                            · exact heq (beq_iff_eq.mp hye)
                            · have : us.contains (ctx.f v / 2) = true := List.contains_iff_exists_mem_beq.mpr ⟨y, hm, hye⟩
                              rw [h] at this; cases this
                        · obtain ⟨y, hy, hye⟩ := List.contains_iff_exists_mem_beq.mp h
                          exact List.contains_iff_exists_mem_beq.mpr ⟨y, List.mem_cons_of_mem u hy, hye⟩
                      rw [hb0, hb1]
                      cases us.contains (ctx.f v / 2) <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
                exact hsp allOnly
            have hm_eq : S.map (fun u => ((ctx.pre u).filter isOnly).length) = S.map (fun u => (allOnly.filter (fun v => ctx.f v / 2 == u)).length) := by
              apply List.map_congr_left; intro u _; rw [heq_f u]
            rw [hm_eq, ← hpart S hndS]
            exact List.length_filter_le _ _
          omega
        by_cases hs1 : inS123 d1 = true
        · have hv123 := ctx.v123_k2a_bound d1 e1 e2 hd1 hs1 he1_lt he2_lt he1_ne he2_ne he12 he1_φ he2_φ hcov2 hcnt1 hnd_other
          have hclean := List.all_eq_true.mp h_k1_123clean d1 (List.mem_range.mpr hd1)
          simp only [hs1, Bool.not_true, Bool.false_or, List.all_eq_true] at hclean
          have hnonOnly_le28 : (non123.map (fun u => (ctx.preNonOnly d1 u).length)).sum ≤ 28 := by
            have h1 := sum_le_sum (fun u => (ctx.preNonOnly d1 u).length) (fun _ => 1) non123 (fun u hu => by
              have ⟨hu31, h1, h2, h3⟩ := hnon123_mem u hu
              have hle := ctx.preNonOnly_le_of_k2a u d1 hu31 h1 h2 h3 hd1 hnd_other
              have hno : (clHasVar d1 u && isExc1 u d1) = false := by
                have hfm : u ∈ (List.range 31).filter (fun u => u != 1 && u != 2 && u != 3) :=
                  List.mem_filter.mpr ⟨List.mem_range.mpr hu31, by simp [bne_iff_ne, h1, h2, h3]⟩
                exact (Bool.not_eq_true' _).mp (hclean u hfm)
              rw [hno] at hle; exact hle)
            have h2 := sum_eq_one (fun _ => 1) non123 (fun _ _ => rfl); omega
          by_cases hd_03031 : (d1 == 0 || d1 == 30 || d1 == 31) = true
          ·
            simp only [hd_03031, ↓reduceIte] at hv123
            have hnon_le := hsum_nonOnly_add non123 (List.nodup_range.filter _) (fun u hu => (hnon123_mem u hu).1)
            omega
          ·
            simp only [hd_03031, Bool.false_eq_true, ↓reduceIte] at hv123
            by_cases hd5 : d1 = 5
            ·
              subst hd5
              have hother26 : ∀ u ∈ non123, u ≠ 4 → u ≠ 5 → (ctx.pre u).length ≤ 1 := by
                intro u hu h4 h5
                have ⟨hu31, h1, h2, h3⟩ := hnon123_mem u hu
                have hno5 : clHasVar 5 u = false := by
                  unfold clHasVar; simp [clList, beq_false_of_ne (Ne.symm h4), beq_false_of_ne (Ne.symm h5), beq_false_of_ne (Ne.symm h3)]
                exact ctx.sw0_bound u hu31 h1 h2 h3 (fun d hd hcl => hnd_other d hd (fun h => by rw [h, hno5] at hcl; cases hcl))
              have h4_no := ctx.preNonOnly_le_of_k2a 4 5 (by omega) (by omega) (by omega) (by omega) (by omega) hnd_other
              have h5_no := ctx.preNonOnly_le_of_k2a 5 5 (by omega) (by omega) (by omega) (by omega) (by omega) hnd_other
              rw [show (if clHasVar 5 4 && isExc1 4 5 then 2 else 1) = 1 from by decide] at h4_no
              rw [show (if clHasVar 5 5 && isExc1 5 5 then 2 else 1) = 1 from by decide] at h5_no

              by_cases h4_only : ((ctx.pre 4).filter isOnly).length = 0
              · by_cases h5_only : ((ctx.pre 5).filter isOnly).length = 0
                ·
                  have h4_le1 : (ctx.pre 4).length ≤ 1 := by
                    have hsp := filter_len_add_not (fun v => decide (∃ c < ctx.L, ctx.φ c ≠ 5 ∧ ctx.hasVar c v = true)) (ctx.pre 4)
                    change (ctx.preNonOnly 5 4).length + ((ctx.pre 4).filter isOnly).length = (ctx.pre 4).length at hsp; omega
                  have h5_le1 : (ctx.pre 5).length ≤ 1 := by
                    have hsp := filter_len_add_not (fun v => decide (∃ c < ctx.L, ctx.φ c ≠ 5 ∧ ctx.hasVar c v = true)) (ctx.pre 5)
                    change (ctx.preNonOnly 5 5).length + ((ctx.pre 5).filter isOnly).length = (ctx.pre 5).length at hsp; omega
                  have hnon_le28 : (non123.map (fun u => (ctx.pre u).length)).sum ≤ 28 := by
                    have h1 := sum_le_sum (fun u => (ctx.pre u).length) (fun _ => 1) non123 (fun u hu => by
                      by_cases h4 : u = 4
                      · rw [h4]; exact h4_le1
                      · by_cases h5 : u = 5
                        · rw [h5]; exact h5_le1
                        · exact hother26 u hu h4 h5)
                    have h2 := sum_eq_one (fun _ => 1) non123 (fun _ _ => rfl); omega
                  omega
                ·
                  have h4_le1 : (ctx.pre 4).length ≤ 1 := by
                    have hsp := filter_len_add_not (fun v => decide (∃ c < ctx.L, ctx.φ c ≠ 5 ∧ ctx.hasVar c v = true)) (ctx.pre 4)
                    change (ctx.preNonOnly 5 4).length + ((ctx.pre 4).filter isOnly).length = (ctx.pre 4).length at hsp; omega
                  have hv1235 := ctx.apply_case_2A case_K2A_5_1235_spec 5 e1 e2 case_K2A_5_1235_ok rfl rfl (by omega)
                    he1_lt he2_lt he1_ne he2_ne he12 he1_φ he2_φ hcov2 hcnt1 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_0_ok | 1 => exact sbU_1_ok | 2 => exact sbU_28_ok | 3 => exact sbU_32_ok | _ + 4 => simp [case_K2A_5_1235_spec] at hvi; omega)
                  simp only [case_K2A_5_1235_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hv1235
                  have hsp5 := ctx.sum_pre_split [1, 2, 3, 5] (by decide) (by decide)
                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsp5
                  let rest27 := (List.range 31).filter (fun u => !([1, 2, 3, 5] : List Nat).contains u)
                  change (ctx.pre 1).length + ((ctx.pre 2).length + ((ctx.pre 3).length + (ctx.pre 5).length)) + (rest27.map (fun u => (ctx.pre u).length)).sum = ctx.L at hsp5
                  have hrest_len : rest27.length = 27 := by decide +kernel
                  have hrest_le : (rest27.map (fun u => (ctx.pre u).length)).sum ≤ 27 := by
                    have h1 := sum_le_sum (fun u => (ctx.pre u).length) (fun _ => 1) rest27 (fun u hu => by
                      have hm := List.mem_filter.mp hu
                      have hu31 := List.mem_range.mp hm.1
                      have hne1 : u ≠ 1 := fun h => by subst h; simp at hm
                      have hne2 : u ≠ 2 := fun h => by subst h; simp at hm
                      have hne3 : u ≠ 3 := fun h => by subst h; simp at hm
                      have hne5 : u ≠ 5 := fun h => by subst h; simp at hm
                      by_cases h4 : u = 4
                      · rw [h4]; exact h4_le1
                      · exact hother26 u (List.mem_filter.mpr ⟨hm.1, by simp [hne1, hne2, hne3]⟩) h4 hne5)
                    have h2 := sum_eq_one (fun _ => 1) rest27 (fun _ _ => rfl); omega
                  omega
              ·
                have h5_only : ((ctx.pre 5).filter isOnly).length = 0 := by
                  apply Classical.byContradiction; intro hne0
                  have h1 : 1 ≤ ((ctx.pre 4).filter isOnly).length := by omega
                  have h2 : 1 ≤ ((ctx.pre 5).filter isOnly).length := by omega
                  cases ha : (ctx.pre 4).filter isOnly with
                  | nil => rw [ha] at h1; simp at h1
                  | cons v4 _ =>
                    cases hb : (ctx.pre 5).filter isOnly with
                    | nil => rw [hb] at h2; simp at h2
                    | cons v5 _ =>
                      have hm4 : v4 ∈ (ctx.pre 4).filter isOnly := by rw [ha]; simp
                      have hm5 : v5 ∈ (ctx.pre 5).filter isOnly := by rw [hb]; simp
                      have hf4 : ctx.f v4 / 2 = 4 := beq_iff_eq.mp (List.mem_filter.mp (List.mem_filter.mp hm4).1).2
                      have hf5 : ctx.f v5 / 2 = 5 := beq_iff_eq.mp (List.mem_filter.mp (List.mem_filter.mp hm5).1).2
                      have hv45 : v4 ≠ v5 := fun h => by rw [h, hf5] at hf4; omega
                      have ho : ∀ v, isOnly v = true → ∀ c < ctx.L, ctx.hasVar c v = true → ctx.φ c = 5 := by
                        intro v hv c hc hvc; apply Classical.byContradiction; intro hne_d
                        have hd : decide (∃ c < ctx.L, ctx.φ c ≠ 5 ∧ ctx.hasVar c v = true) = true := decide_eq_true ⟨c, hc, hne_d, hvc⟩
                        dsimp [isOnly] at hv; rw [hd] at hv; cases hv
                      exact hv45 (hat1 v4 v5 (List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hm4).1).1)
                        (List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hm5).1).1)
                        (ho v4 (List.mem_filter.mp hm4).2) (ho v5 (List.mem_filter.mp hm5).2))
                have h5_le1 : (ctx.pre 5).length ≤ 1 := by
                  have hsp := filter_len_add_not (fun v => decide (∃ c < ctx.L, ctx.φ c ≠ 5 ∧ ctx.hasVar c v = true)) (ctx.pre 5)
                  change (ctx.preNonOnly 5 5).length + ((ctx.pre 5).filter isOnly).length = (ctx.pre 5).length at hsp; omega
                have hv1234 := ctx.apply_case_2A case_K2A_5_1234_spec 5 e1 e2 case_K2A_5_1234_ok rfl rfl (by omega)
                  he1_lt he2_lt he1_ne he2_ne he12 he1_φ he2_φ hcov2 hcnt1 hnd_other (fun vi hvi => by match vi with | 0 => exact sbU_0_ok | 1 => exact sbU_1_ok | 2 => exact sbU_28_ok | 3 => exact sbU_31_ok | _ + 4 => simp [case_K2A_5_1234_spec] at hvi; omega)
                simp only [case_K2A_5_1234_spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hv1234
                have hsp4 := ctx.sum_pre_split [1, 2, 3, 4] (by decide) (by decide)
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsp4
                let rest27 := (List.range 31).filter (fun u => !([1, 2, 3, 4] : List Nat).contains u)
                change (ctx.pre 1).length + ((ctx.pre 2).length + ((ctx.pre 3).length + (ctx.pre 4).length)) + (rest27.map (fun u => (ctx.pre u).length)).sum = ctx.L at hsp4
                have hrest_len : rest27.length = 27 := by decide +kernel
                have hrest_le : (rest27.map (fun u => (ctx.pre u).length)).sum ≤ 27 := by
                  have h1 := sum_le_sum (fun u => (ctx.pre u).length) (fun _ => 1) rest27 (fun u hu => by
                    have hm := List.mem_filter.mp hu
                    have hu31 := List.mem_range.mp hm.1
                    have hne1 : u ≠ 1 := fun h => by subst h; simp at hm
                    have hne2 : u ≠ 2 := fun h => by subst h; simp at hm
                    have hne3 : u ≠ 3 := fun h => by subst h; simp at hm
                    have hne4 : u ≠ 4 := fun h => by subst h; simp at hm
                    by_cases h5 : u = 5
                    · rw [h5]; exact h5_le1
                    · exact hother26 u (List.mem_filter.mpr ⟨hm.1, by simp [hne1, hne2, hne3]⟩) hne4 h5)
                  have h2 := sum_eq_one (fun _ => 1) rest27 (fun _ _ => rfl); omega
                omega
            ·
              have hd123 : d1 = 1 ∨ d1 = 2 ∨ d1 = 3 := by
                unfold inS123 at hs1; simp only [Bool.or_eq_true, beq_iff_eq] at hs1 hd_03031; omega
              have hnon_le28 : (non123.map (fun u => (ctx.pre u).length)).sum ≤ 28 := by
                have h1 := sum_le_sum (fun u => (ctx.pre u).length) (fun _ => 1) non123 (fun u hu => by
                  have ⟨hu31, h1, h2, h3⟩ := hnon123_mem u hu
                  have hno : clHasVar d1 u = false := by
                    rcases hd123 with rfl | rfl | rfl <;>
                    (unfold clHasVar; simp [clList, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h3)])
                  exact ctx.sw0_bound u hu31 h1 h2 h3 (fun d hd hcl => hnd_other d hd (fun h => by rw [h, hno] at hcl; cases hcl)))
                have h2 := sum_eq_one (fun _ => 1) non123 (fun _ _ => rfl); omega
              omega
        ·
          have hs1f : inS123 d1 = false := Bool.eq_false_iff.mpr hs1
          have hv123 := ctx.v123_k0_bound (fun d hd hs => hnd_other d hd (fun h => by rw [h, hs1f] at hs; cases hs))
          have hsum_chk := List.all_eq_true.mp h_k1_non123 d1 (List.mem_range.mpr hd1)
          simp only [hs1f, Bool.false_or, decide_eq_true_eq] at hsum_chk
          rw [foldl_add_eq_sum, Nat.zero_add] at hsum_chk
          have hnon_eq : non123 = (List.range 31).filter (fun u => u != 1 && u != 2 && u != 3) := by decide +kernel
          have hnonOnly_le29 : (non123.map (fun u => (ctx.preNonOnly d1 u).length)).sum ≤ 29 := by
            have h1 := sum_le_sum (fun u => (ctx.preNonOnly d1 u).length) (fun u => if clHasVar d1 u && isExc1 u d1 then 2 else 1) non123
              (fun u hu => by have ⟨hu31, h1, h2, h3⟩ := hnon123_mem u hu; exact ctx.preNonOnly_le_of_k2a u d1 hu31 h1 h2 h3 hd1 hnd_other)
            rw [← hnon_eq] at hsum_chk; omega
          have hnon_le := hsum_nonOnly_add non123 (List.nodup_range.filter _) (fun u hu => (hnon123_mem u hu).1)
          omega
      ·
        have hdup2 : ctx.dupClauses.length = 2 := by omega
        obtain ⟨d1, hd1, d2, hd2, hlt12, hdup_eq, his1, his2, hnd_other⟩ := ctx.dupClauses_eq_two hdup2
        have hcnt1_ge2 : 2 ≤ ctx.cnt d1 := of_decide_eq_true his1
        have hcnt2_ge2 : 2 ≤ ctx.cnt d2 := of_decide_eq_true his2
        have hcnt_sum4 : ctx.cnt d1 + ctx.cnt d2 = 4 := by rw [hdup_eq] at hdup_sum; simp at hdup_sum; omega
        have hcnt1 : ctx.cnt d1 = 2 := by omega
        have hcnt2 : ctx.cnt d2 = 2 := by omega
        obtain ⟨e1, he1_lt, he1_ne, he1_φ, hcov1⟩ := ctx.extract_one_extra d1 hd1 hcnt1
        obtain ⟨e2, he2_lt, he2_ne, he2_φ, hcov2⟩ := ctx.extract_one_extra d2 hd2 hcnt2
        have hnon_ub : ∀ u ∈ non123, (ctx.pre u).length ≤ ubSimple u d1 d2 := by
          intro u hu
          have ⟨hu31, h1, h2, h3⟩ := hnon123_mem u hu
          exact ctx.pre_le_two_of_two_dups u d1 d2 hu31 h1 h2 h3 hd1 hd2 (by omega) hcnt1 hcnt2
            (fun d hd _ hn1 hn2 => hnd_other d hd hn1 hn2)
        have hv123_ub : (ctx.pre 1).length + (ctx.pre 2).length + (ctx.pre 3).length ≤ v123Bound d1 d2 := by
          unfold v123Bound
          by_cases hs1 : inS123 d1 = true <;> by_cases hs2 : inS123 d2 = true
          · simp only [hs1, hs2, Bool.and_self, ↓reduceIte]
            exact ctx.v123_k2b_s123_bound d1 d2 e1 e2 hd1 hd2 hlt12 hs1 hs2 he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other
          · have hs2f : inS123 d2 = false := Bool.eq_false_iff.mpr hs2
            simp only [hs1, hs2f, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact ctx.v123_k1_bound d1 e1 hd1 hs1 he1_lt he1_ne he1_φ hcov1 hcnt1
              (fun u hu d hd hne1 hcl => hnd_other d hd hne1 (fun h => by
                have hs : inS123 d = true := by
                  have hx := List.all_eq_true.mp h_s123_exact d (List.mem_range.mpr hd)
                  have h123 : (clHasVar d 1 || clHasVar d 2 || clHasVar d 3) = true := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                    rcases hu with rfl | rfl | rfl <;> simp [hcl]
                  rw [h123] at hx; exact beq_iff_eq.mp hx
                rw [h, hs2f] at hs; cases hs))
          · have hs1f : inS123 d1 = false := Bool.eq_false_iff.mpr hs1
            simp only [hs1f, hs2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact ctx.v123_k1_bound d2 e2 hd2 hs2 he2_lt he2_ne he2_φ hcov2 hcnt2
              (fun u hu d hd hne2 hcl => hnd_other d hd (fun h => by
                have hs : inS123 d = true := by
                  have hx := List.all_eq_true.mp h_s123_exact d (List.mem_range.mpr hd)
                  have h123 : (clHasVar d 1 || clHasVar d 2 || clHasVar d 3) = true := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                    rcases hu with rfl | rfl | rfl <;> simp [hcl]
                  rw [h123] at hx; exact beq_iff_eq.mp hx
                rw [h, hs1f] at hs; cases hs) hne2)
          · have hs1f : inS123 d1 = false := Bool.eq_false_iff.mpr hs1
            have hs2f : inS123 d2 = false := Bool.eq_false_iff.mpr hs2
            simp only [hs1f, hs2f, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact ctx.v123_k0_bound (fun d hd hs => hnd_other d hd
              (fun h => by rw [h, hs1f] at hs; cases hs)
              (fun h => by rw [h, hs2f] at hs; cases hs))
        by_cases hsp : isSpecialK2B d1 d2 = false
        ·
          have hchk := List.all_eq_true.mp (List.all_eq_true.mp h_k2b_rest d1 (List.mem_range.mpr hd1)) d2 (List.mem_range.mpr hd2)
          simp only [decide_eq_true hlt12, Bool.not_true, hsp, Bool.false_or, decide_eq_true_eq] at hchk
          rw [foldl_add_eq_sum, Nat.zero_add] at hchk
          have hnon_eq : non123 = (List.range 31).filter (fun u => u != 1 && u != 2 && u != 3) := by decide +kernel
          have hnon_le := sum_le_sum (fun u => (ctx.pre u).length) (fun u => ubSimple u d1 d2) non123 hnon_ub
          rw [← hnon_eq] at hchk
          omega
        ·
          have hsp_t : isSpecialK2B d1 d2 = true := bool_eq_true_of_ne_false hsp

          have kill_famB : ∀ (spec : CaseSpec), checkCase spec = true → spec.extra = [d1, d2] → spec.vars = [1, 2, 3, 4] →
              spec.bound = 7 → spec.allowDOnly = none →
              (∀ vi < spec.vars.length, checkSbUnitFast (spec.vars.getD vi 0) (spec.extra.filter (clHasVar · (spec.vars.getD vi 0))) none (spec.blks.getD vi []) = true) →
              (((List.range 31).filter (fun u => !([1, 2, 3, 4] : List Nat).contains u)).map (fun u => ubSimple u d1 d2)).sum ≤ 28 →
              False := by
            intro spec hcs hex hvs hbnd had hsb hrest_ub
            have h1 := ctx.apply_case_2B spec d1 d2 e1 e2 hcs hex had hd1 hd2 (by omega)
              he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other hsb
            rw [hvs, hbnd] at h1
            have hsp4 := ctx.sum_pre_split [1, 2, 3, 4] (by decide) (by decide)
            have hrest_le := sum_le_sum (fun u => (ctx.pre u).length) (fun u => ubSimple u d1 d2)
              ((List.range 31).filter (fun u => !([1, 2, 3, 4] : List Nat).contains u))
              (fun u hu => by
                have hm := List.mem_filter.mp hu
                exact hnon_ub u (List.mem_filter.mpr ⟨hm.1, by
                  have h1' : u ≠ 1 := fun h => by subst h; simp at hm
                  have h2' : u ≠ 2 := fun h => by subst h; simp at hm
                  have h3' : u ≠ 3 := fun h => by subst h; simp at hm
                  simp [h1', h2', h3']⟩))
            omega

          have kill_pair1 : ∀ (ua ub : Nat) (spec : CaseSpec), ua < 31 → ub < 31 → ua ≠ ub →
              ua ≠ 1 → ua ≠ 2 → ua ≠ 3 → ub ≠ 1 → ub ≠ 2 → ub ≠ 3 →
              checkCase spec = true → spec.extra = [d1, d2] → spec.vars = [ua, ub] →
              spec.bound = 3 → spec.allowDOnly = none →
              (∀ vi < spec.vars.length, checkSbUnitFast (spec.vars.getD vi 0) (spec.extra.filter (clHasVar · (spec.vars.getD vi 0))) none (spec.blks.getD vi []) = true) →
              (((List.range 31).filter (fun u => !([1, 2, 3, ua, ub] : List Nat).contains u)).map (fun u => ubSimple u d1 d2)).sum ≤ 27 →
              v123Bound d1 d2 = 5 →
              False := by
            intro ua ub spec hua hub hneab ha1 ha2 ha3 hb1 hb2 hb3 hcs hex hvs hbnd had hsb hrest_ub hv5
            have h1 := ctx.apply_case_2B spec d1 d2 e1 e2 hcs hex had hd1 hd2 (by omega)
              he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other hsb
            rw [hvs, hbnd] at h1
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h1
            have hsp5 := ctx.sum_pre_split [1, 2, 3, ua, ub]
              (by simp [hneab, ha1, ha2, ha3, hb1, hb2, hb3, Ne.symm ha1, Ne.symm ha2, Ne.symm ha3, Ne.symm hb1, Ne.symm hb2, Ne.symm hb3])
              (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega)
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsp5
            have hrest_le := sum_le_sum (fun u => (ctx.pre u).length) (fun u => ubSimple u d1 d2)
              ((List.range 31).filter (fun u => !([1, 2, 3, ua, ub] : List Nat).contains u))
              (fun u hu => by
                have hm := List.mem_filter.mp hu
                exact hnon_ub u (List.mem_filter.mpr ⟨hm.1, by
                  have h1' : u ≠ 1 := fun h => by subst h; simp at hm
                  have h2' : u ≠ 2 := fun h => by subst h; simp at hm
                  have h3' : u ≠ 3 := fun h => by subst h; simp at hm
                  simp [h1', h2', h3']⟩))
            omega

          have kill_pair2 : ∀ (ua ub uc ud : Nat) (sp1 sp2 : CaseSpec),
              ([1, 2, 3, ua, ub, uc, ud] : List Nat).Nodup →
              (∀ x ∈ ([1, 2, 3, ua, ub, uc, ud] : List Nat), x < 31) →
              checkCase sp1 = true → sp1.extra = [d1, d2] → sp1.vars = [ua, ub] → sp1.bound = 3 → sp1.allowDOnly = none →
              (∀ vi < sp1.vars.length, checkSbUnitFast (sp1.vars.getD vi 0) (sp1.extra.filter (clHasVar · (sp1.vars.getD vi 0))) none (sp1.blks.getD vi []) = true) →
              checkCase sp2 = true → sp2.extra = [d1, d2] → sp2.vars = [uc, ud] → sp2.bound = 3 → sp2.allowDOnly = none →
              (∀ vi < sp2.vars.length, checkSbUnitFast (sp2.vars.getD vi 0) (sp2.extra.filter (clHasVar · (sp2.vars.getD vi 0))) none (sp2.blks.getD vi []) = true) →
              (((List.range 31).filter (fun u => !([1, 2, 3, ua, ub, uc, ud] : List Nat).contains u)).map (fun u => ubSimple u d1 d2)).sum ≤ 24 →
              v123Bound d1 d2 = 5 →
              False := by
            intro ua ub uc ud sp1 sp2 hnd7 hlt7 hc1 hex1 hvs1 hb1 had1 hsb1 hc2 hex2 hvs2 hb2 had2 hsb2 hrest_ub hv5
            have h1 := ctx.apply_case_2B sp1 d1 d2 e1 e2 hc1 hex1 had1 hd1 hd2 (by omega)
              he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other hsb1
            have h2 := ctx.apply_case_2B sp2 d1 d2 e1 e2 hc2 hex2 had2 hd1 hd2 (by omega)
              he1_lt he2_lt he1_ne he2_ne he1_φ he2_φ hcov1 hcov2 hcnt1 hcnt2 hnd_other hsb2
            rw [hvs1, hb1] at h1; rw [hvs2, hb2] at h2
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h1 h2
            have hsp7 := ctx.sum_pre_split [1, 2, 3, ua, ub, uc, ud] hnd7 hlt7
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsp7
            have hrest_le := sum_le_sum (fun u => (ctx.pre u).length) (fun u => ubSimple u d1 d2)
              ((List.range 31).filter (fun u => !([1, 2, 3, ua, ub, uc, ud] : List Nat).contains u))
              (fun u hu => by
                have hm := List.mem_filter.mp hu
                exact hnon_ub u (List.mem_filter.mpr ⟨hm.1, by
                  have h1' : u ≠ 1 := fun h => by subst h; simp at hm
                  have h2' : u ≠ 2 := fun h => by subst h; simp at hm
                  have h3' : u ≠ 3 := fun h => by subst h; simp at hm
                  simp [h1', h2', h3']⟩))
            omega

          if h_4_5 : d1 = 4 ∧ d2 = 5 then obtain ⟨rfl, rfl⟩ := h_4_5; exact kill_famB case_FamB_4_5_spec case_FamB_4_5_ok rfl rfl rfl rfl (fun vi hvi => by match vi with | 0 => exact sbU_0_ok | 1 => exact sbU_1_ok | 2 => exact sbU_14_ok | 3 => exact sbU_60_ok | _ + 4 => simp [case_FamB_4_5_spec] at hvi; omega) (by decide +kernel)
          else if h_5_6 : d1 = 5 ∧ d2 = 6 then obtain ⟨rfl, rfl⟩ := h_5_6; exact kill_famB case_FamB_5_6_spec case_FamB_5_6_ok rfl rfl rfl rfl (fun vi hvi => by match vi with | 0 => exact sbU_0_ok | 1 => exact sbU_1_ok | 2 => exact sbU_14_ok | 3 => exact sbU_61_ok | _ + 4 => simp [case_FamB_5_6_spec] at hvi; omega) (by decide +kernel)
          else if h_5_8 : d1 = 5 ∧ d2 = 8 then obtain ⟨rfl, rfl⟩ := h_5_8; exact kill_famB case_FamB_5_8_spec case_FamB_5_8_ok rfl rfl rfl rfl (fun vi hvi => by match vi with | 0 => exact sbU_0_ok | 1 => exact sbU_1_ok | 2 => exact sbU_14_ok | 3 => exact sbU_62_ok | _ + 4 => simp [case_FamB_5_8_spec] at hvi; omega) (by decide +kernel)
          else if h_10_11 : d1 = 10 ∧ d2 = 11 then obtain ⟨rfl, rfl⟩ := h_10_11; exact kill_pair2 7 10 8 11 case_FamC7_10_11_spec case_FamC8_10_11_spec (by decide) (by decide) case_FamC7_10_11_ok rfl rfl rfl rfl (fun vi hvi => by match vi with | 0 => exact sbU_63_ok | 1 => exact sbU_64_ok | _ + 2 => simp [case_FamC7_10_11_spec] at hvi; omega) case_FamC8_10_11_ok rfl rfl rfl rfl (fun vi hvi => by match vi with | 0 => exact sbU_67_ok | 1 => exact sbU_68_ok | _ + 2 => simp [case_FamC8_10_11_spec] at hvi; omega) (by decide +kernel) rfl
          else if h_10_12 : d1 = 10 ∧ d2 = 12 then obtain ⟨rfl, rfl⟩ := h_10_12; exact kill_pair1 7 10 case_FamC7_10_12_spec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) case_FamC7_10_12_ok rfl rfl rfl rfl (fun vi hvi => by match vi with | 0 => exact sbU_63_ok | 1 => exact sbU_65_ok | _ + 2 => simp [case_FamC7_10_12_spec] at hvi; omega) (by decide +kernel) rfl
          else if h_10_14 : d1 = 10 ∧ d2 = 14 then obtain ⟨rfl, rfl⟩ := h_10_14; exact kill_pair1 7 10 case_FamC7_10_14_spec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) case_FamC7_10_14_ok rfl rfl rfl rfl (fun vi hvi => by match vi with | 0 => exact sbU_63_ok | 1 => exact sbU_66_ok | _ + 2 => simp [case_FamC7_10_14_spec] at hvi; omega) (by decide +kernel) rfl
          else if h_11_12 : d1 = 11 ∧ d2 = 12 then obtain ⟨rfl, rfl⟩ := h_11_12; exact kill_pair1 8 11 case_FamC8_11_12_spec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) case_FamC8_11_12_ok rfl rfl rfl rfl (fun vi hvi => by match vi with | 0 => exact sbU_67_ok | 1 => exact sbU_69_ok | _ + 2 => simp [case_FamC8_11_12_spec] at hvi; omega) (by decide +kernel) rfl
          else if h_11_14 : d1 = 11 ∧ d2 = 14 then obtain ⟨rfl, rfl⟩ := h_11_14; exact kill_pair1 8 11 case_FamC8_11_14_spec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) case_FamC8_11_14_ok rfl rfl rfl rfl (fun vi hvi => by match vi with | 0 => exact sbU_67_ok | 1 => exact sbU_70_ok | _ + 2 => simp [case_FamC8_11_14_spec] at hvi; omega) (by decide +kernel) rfl
          else if h_16_17 : d1 = 16 ∧ d2 = 17 then obtain ⟨rfl, rfl⟩ := h_16_17; exact kill_pair2 13 16 14 17 case_FamD13_16_17_spec case_FamD14_16_17_spec (by decide) (by decide) case_FamD13_16_17_ok rfl rfl rfl rfl (fun vi hvi => by match vi with | 0 => exact sbU_71_ok | 1 => exact sbU_72_ok | _ + 2 => simp [case_FamD13_16_17_spec] at hvi; omega) case_FamD14_16_17_ok rfl rfl rfl rfl (fun vi hvi => by match vi with | 0 => exact sbU_75_ok | 1 => exact sbU_76_ok | _ + 2 => simp [case_FamD14_16_17_spec] at hvi; omega) (by decide +kernel) rfl
          else if h_16_18 : d1 = 16 ∧ d2 = 18 then obtain ⟨rfl, rfl⟩ := h_16_18; exact kill_pair1 13 16 case_FamD13_16_18_spec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) case_FamD13_16_18_ok rfl rfl rfl rfl (fun vi hvi => by match vi with | 0 => exact sbU_71_ok | 1 => exact sbU_73_ok | _ + 2 => simp [case_FamD13_16_18_spec] at hvi; omega) (by decide +kernel) rfl
          else if h_16_20 : d1 = 16 ∧ d2 = 20 then obtain ⟨rfl, rfl⟩ := h_16_20; exact kill_pair1 13 16 case_FamD13_16_20_spec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) case_FamD13_16_20_ok rfl rfl rfl rfl (fun vi hvi => by match vi with | 0 => exact sbU_71_ok | 1 => exact sbU_74_ok | _ + 2 => simp [case_FamD13_16_20_spec] at hvi; omega) (by decide +kernel) rfl
          else if h_17_18 : d1 = 17 ∧ d2 = 18 then obtain ⟨rfl, rfl⟩ := h_17_18; exact kill_pair1 14 17 case_FamD14_17_18_spec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) case_FamD14_17_18_ok rfl rfl rfl rfl (fun vi hvi => by match vi with | 0 => exact sbU_75_ok | 1 => exact sbU_77_ok | _ + 2 => simp [case_FamD14_17_18_spec] at hvi; omega) (by decide +kernel) rfl
          else if h_17_20 : d1 = 17 ∧ d2 = 20 then obtain ⟨rfl, rfl⟩ := h_17_20; exact kill_pair1 14 17 case_FamD14_17_20_spec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) case_FamD14_17_20_ok rfl rfl rfl rfl (fun vi hvi => by match vi with | 0 => exact sbU_75_ok | 1 => exact sbU_78_ok | _ + 2 => simp [case_FamD14_17_20_spec] at hvi; omega) (by decide +kernel) rfl
          else
            exfalso; unfold isSpecialK2B at hsp_t; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsp_t
            rcases hsp_t with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
            · exact h_4_5 h
            · exact h_5_6 h
            · exact h_5_8 h
            · exact h_10_11 h
            · exact h_10_12 h
            · exact h_10_14 h
            · exact h_11_12 h
            · exact h_11_14 h
            · exact h_16_17 h
            · exact h_16_18 h
            · exact h_16_20 h
            · exact h_17_18 h
            · exact h_17_20 h

end FoldCtx

end PEqualNP.Outside.L_lib_27728

theorem PEqualNP.Outside.L_lib_27728 : (
  ¬ (∀ (Cl : List (List ℕ)),
    Cl = [[1, 2, 4], [7, 2, 4], [7, 2, 5], [6, 2, 5], [9, 10, 0], [8, 11, 6], [8, 10, 12], [13, 14, 16], [9, 11, 18], [19, 14, 16], [21, 22, 14], [20, 23, 17], [20, 22, 24], [25, 26, 28], [21, 23, 30], [31, 26, 28], [33, 34, 26], [32, 35, 29], [32, 34, 36], [37, 38, 40], [33, 35, 42], [43, 38, 40], [45, 46, 38], [44, 47, 41], [49, 50, 41], [48, 51, 38], [44, 46, 52], [53, 54, 56], [45, 47, 58], [59, 54, 56], [48, 50, 7], [6, 55, 56], [48, 50, 60], [61, 54, 57]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
    let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
      ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
    let sq : List (List ℕ) → Prop := fun F =>
      (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
      (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 36)
  ) := by
  intro hall
  obtain ⟨Cp, f, ⟨hsq, hbad, hmin, honto⟩, hlen_le⟩ := hall PEqualNP.Outside.L_lib_27728.clList rfl
  exact PEqualNP.Outside.L_lib_27728.FoldCtx.no_fold ⟨Cp, f, hsq, hbad, hmin, honto, hlen_le⟩
