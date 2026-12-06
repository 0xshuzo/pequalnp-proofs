import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_27740

def clList : List (List Nat) := [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 36], [42, 14, 10], [42, 20, 16], [44, 28, 36], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 36, 26], [48, 38, 28], [22, 28, 52], [18, 36, 8], [20, 38, 10], [24, 36, 32], [30, 36, 14], [32, 38, 16]]

def occList : List (List (Nat × Nat)) := [[(0, 0), (10, 0)], [(0, 1), (7, 0), (9, 0), (11, 0), (13, 0), (16, 0), (26, 2)], [(0, 2), (8, 0), (12, 0), (14, 0), (15, 0), (17, 0)], [(1, 0), (12, 2), (22, 0), (24, 0), (26, 0)], [(1, 1), (10, 2), (25, 0), (32, 2)], [(1, 2), (11, 2), (18, 2), (23, 0), (33, 2)], [(2, 0), (15, 2), (22, 1), (23, 2)], [(2, 1), (9, 1), (18, 1), (35, 2)], [(2, 2), (19, 2), (27, 0), (36, 2)], [(3, 0), (8, 2), (27, 2), (32, 0)], [(3, 1), (13, 1), (19, 1), (33, 0)], [(3, 2), (7, 2), (14, 1), (31, 0)], [(4, 0), (24, 1), (34, 0)], [(4, 1), (25, 1), (29, 2)], [(4, 2), (9, 2), (15, 1), (20, 1), (30, 2), (31, 1)], [(5, 0), (14, 2), (21, 1), (26, 1), (28, 1), (35, 0)], [(5, 1), (16, 1), (22, 2), (34, 2), (36, 0)], [(5, 2), (13, 2), (17, 1), (27, 1)], [(6, 0), (17, 2), (20, 2), (29, 1), (32, 1), (34, 1), (35, 1)], [(6, 1), (30, 1), (33, 1), (36, 1)], [(6, 2), (16, 2)], [(7, 1), (18, 0), (19, 0), (28, 2)], [(8, 1), (20, 0)], [(10, 1), (28, 0), (29, 0)], [(11, 1), (21, 2), (24, 2), (30, 0)], [(12, 1), (23, 1), (25, 2)], [(21, 0), (31, 2)]]

def missMasks : List Nat := [70038119, 108704451, 114170315, 81441142, 70972009, 76290422, 125709513, 75119323, 133829334, 126174614, 64179353, 59067179, 133383324, 114171083, 75117275, 114170283, 131143062, 113874642, 114170187, 81410795, 129635030, 42289963, 133901001, 114170219, 133839561, 80615787, 75150043, 132715670, 72235371, 80623979, 71611766, 109398827, 107779666, 67941750, 133835465, 81410422, 130750870]

def blocks : List (Nat × List (Nat × Nat)) := [
  (0, [(0, 0), (10, 0)]),
  (1, [(0, 1), (7, 0), (9, 0), (11, 0), (13, 0), (16, 0), (26, 2)]),
  (2, [(0, 2), (8, 0), (12, 0), (14, 0), (15, 0), (17, 0)]),
  (3, [(1, 0), (12, 2), (22, 0), (24, 0), (26, 0)]),
  (4, [(1, 1), (10, 2), (25, 0), (32, 2)]),
  (5, [(1, 2), (11, 2), (18, 2), (23, 0), (33, 2)]),
  (6, [(2, 0), (15, 2), (22, 1), (23, 2)]),
  (7, [(2, 1), (9, 1), (18, 1), (35, 2)]),
  (8, [(2, 2), (19, 2), (27, 0), (36, 2)]),
  (9, [(3, 0), (8, 2), (27, 2), (32, 0)]),
  (10, [(3, 1), (13, 1), (19, 1), (33, 0)]),
  (11, [(3, 2), (7, 2), (14, 1), (31, 0)]),
  (12, [(4, 0), (24, 1), (34, 0)]),
  (13, [(4, 1), (25, 1), (29, 2)]),
  (14, [(4, 2), (9, 2), (15, 1), (20, 1), (30, 2), (31, 1)]),
  (15, [(5, 0), (14, 2), (21, 1), (26, 1), (28, 1), (35, 0)]),
  (16, [(5, 1), (16, 1), (22, 2), (34, 2), (36, 0)]),
  (17, [(5, 2), (13, 2), (17, 1), (27, 1)]),
  (18, [(6, 0), (34, 1)]),
  (18, [(17, 2), (35, 1)]),
  (18, [(20, 2), (29, 1), (32, 1)]),
  (19, [(6, 1), (36, 1)]),
  (19, [(30, 1), (33, 1)]),
  (20, [(6, 2), (16, 2)]),
  (21, [(7, 1), (18, 0), (19, 0), (28, 2)]),
  (22, [(8, 1), (20, 0)]),
  (23, [(10, 1), (28, 0), (29, 0)]),
  (24, [(11, 1), (21, 2), (24, 2), (30, 0)]),
  (25, [(12, 1), (23, 1), (25, 2)]),
  (26, [(21, 0), (31, 2)])
]

def swV_0 : List (Nat × Bool) := [(0, false), (69559087, false), (69559086, true), (0, false)]
def swV_1 : List (Nat × Bool) := [(0, false), (69559087, false), (75119323, false), (133830870, false), (126174614, false), (126174614, false), (75119323, false), (133830870, false), (59067179, false), (75151065, true), (91105499, false), (75151065, true), (59067307, false), (75151065, true), (91105499, false), (75151065, true), (114171083, false), (133829846, false), (75119323, false), (133831894, false), (114171083, false), (133829846, false), (75119323, false), (133831894, false), (130948306, false), (75152089, true), (91106523, false), (75150041, true), (130948306, false), (75152089, true), (91106523, false), (75150041, true), (120466121, true), (91106521, true), (75119323, false), (133896406, false), (129062550, false), (91106521, true), (75119323, false), (133896406, false), (60115755, false), (75151065, true), (133896914, false), (75151065, true), (60115883, false), (75151065, true), (133896914, false), (75151065, true), (120466121, true), (91105497, true), (75119323, false), (133897430, false), (129058454, false), (91105497, true), (75119323, false), (133897430, false), (120466121, true), (75152089, true), (133897430, false), (75150041, true), (129193110, false), (75152089, true), (133897430, false), (75150041, true), (75150043, false), (133897428, true), (75152091, false), (129193108, true), (75150043, false), (133897428, true), (75152091, false), (120466123, false), (133897428, true), (75119321, true), (91105499, false), (129058452, true), (133897428, true), (75119321, true), (91105499, false), (120466123, false), (75151067, false), (133896912, true), (75151067, false), (60115881, true), (75151067, false), (133896912, true), (75151067, false), (60115753, true), (133896404, true), (75119321, true), (91106523, false), (129062548, true), (133896404, true), (75119321, true), (91106523, false), (120466123, false), (75150043, false), (91106521, true), (75152091, false), (130948304, true), (75150043, false), (91106521, true), (75152091, false), (130948304, true), (133831892, true), (75119321, true), (133829844, true), (114171081, true), (133831892, true), (75119321, true), (133829844, true), (114171081, true), (75151067, false), (91105497, true), (75151067, false), (59067305, true), (75151067, false), (91105497, true), (75151067, false), (59067177, true), (133830868, true), (75119321, true), (126174612, true), (126174612, true), (133830868, true), (75119321, true), (69559085, true), (0, false)]
def swV_2 : List (Nat × Bool) := [(0, false), (70038375, false), (132780758, false), (75117279, false), (133383324, false), (129320589, false), (133383324, false), (75117279, false), (75117275, true), (133383320, true), (129451657, true), (113874646, false), (75117275, true), (132780754, true), (70136427, true), (133900941, false), (114170283, true), (132852360, true), (114170283, true), (75117279, false), (133383324, false), (129320589, false), (133383324, false), (75117279, false), (75117275, true), (133383320, true), (129451657, true), (113874646, false), (75117275, true), (132780754, true), (70136427, true), (113874646, false), (113874642, true), (70136431, false), (132780758, false), (75117279, false), (113874642, true), (129451661, false), (133383324, false), (75117279, false), (75117275, true), (133383320, true), (129320585, true), (133383320, true), (75117275, true), (114170287, false), (132852364, false), (114170287, false), (133900937, true), (70136431, false), (132780758, false), (75117279, false), (113874642, true), (129451661, false), (133383324, false), (75117279, false), (75117275, true), (133383320, true), (129320585, true), (133383320, true), (75117275, true), (132780754, true), (70038371, true), (0, false)]
def swV_3 : List (Nat × Bool) := [(0, false), (80615802, false), (70169187, true), (75150035, true), (130685334, true), (80615802, false), (102029091, true), (75150035, true), (109397302, true), (80615802, false), (103146275, true), (75150035, true), (113908118, true), (98249948, false), (104129315, true), (75150035, true), (75150043, false), (104129323, false), (98249940, true), (113908126, false), (75150043, false), (103146283, false), (80615794, true), (109397310, false), (75150043, false), (102029099, false), (80615794, true), (130685342, false), (75150043, false), (70169195, false), (80615794, true), (0, false)]
def swV_4 : List (Nat × Bool) := [(0, false), (107655875, true), (67941222, true), (80615803, false), (80615787, true), (103584579, true), (107655763, false), (80361918, false), (80361902, true), (107655747, true), (103584595, false), (80615803, false), (80615787, true), (67941238, false), (107655891, false), (0, false)]
def swV_5 : List (Nat × Bool) := [(0, false), (103600963, true), (59067179, false), (59067179, false), (114170187, true), (114170187, true), (114989394, true), (114170187, true), (114170219, false), (114989426, false), (114170219, false), (114170219, false), (126174486, true), (117062377, false), (103600995, false), (57895593, false), (57895561, true), (103600963, true), (117062345, true), (126174518, false), (114170187, true), (114170187, true), (114989394, true), (114170187, true), (114170219, false), (114989426, false), (114170219, false), (114170219, false), (59067147, true), (59067147, true), (103600995, false), (0, false)]
def swV_6 : List (Nat × Bool) := [(0, false), (114170315, false), (114170283, true), (114170155, true), (130685334, true), (114170315, false), (114170283, true), (114170155, true), (114170219, false), (114170347, false), (114170251, true), (130685398, false), (114170219, false), (114170347, false), (114170251, true), (0, false)]
def swV_7 : List (Nat × Bool) := [(0, false), (114170315, false), (126174614, false), (114170315, false), (114170187, true), (126174486, true), (114170187, true), (80353782, false), (80353654, true), (114170315, false), (126174614, false), (114170315, false), (114170187, true), (126174486, true), (114170187, true), (0, false)]
def swV_8 : List (Nat × Bool) := [(0, false), (114170315, false), (81410795, true), (125185481, false), (132715734, true), (81411051, false), (114170059, true), (125185481, false), (125185225, true), (114170315, false), (81410795, true), (132715990, false), (125185225, true), (81411051, false), (114170059, true), (0, false)]
def swV_9 : List (Nat × Bool) := [(0, false), (133828822, true), (132716182, false), (132716182, false), (132715670, true), (133828822, true), (132846230, false), (81410989, false), (81410477, true), (132845718, true), (133829334, false), (132716182, false), (132715670, true), (132715670, true), (133829334, false), (0, false)]
def swV_10 : List (Nat × Bool) := [(0, false), (73970006, true), (114171083, false), (114966219, false), (81410795, true), (114170059, true), (81410793, true), (53956233, false), (53955209, true), (81411817, false), (114171083, false), (81411819, false), (114965195, true), (114170059, true), (73971030, false), (0, false)]
def swV_11 : List (Nat × Bool) := [(0, false), (132845782, true), (75119323, false), (75119323, false), (75117275, true), (75117275, true), (109397803, true), (109396779, true), (109398827, false), (109399851, false), (75119323, false), (75119323, false), (75117275, true), (75117275, true), (132847830, false), (0, false)]
def swV_12 : List (Nat × Bool) := [(0, false), (70972009, false), (109397302, true), (133839561, false), (133835465, true), (109401398, false), (70967913, true), (0, false)]
def swV_13 : List (Nat × Bool) := [(0, false), (75166313, false), (80615787, true), (80615787, true), (80623979, false), (80623979, false), (75158121, true), (0, false)]
def swV_14 : List (Nat × Bool) := [(0, false), (130352534, true), (126174614, false), (109696662, false), (114170283, true), (114170283, true), (114170155, true), (114170155, true), (128586454, true), (129635030, true), (63262091, false), (76059510, true), (133900937, true), (133900937, true), (133900937, true), (67433846, false), (75797878, true), (130354582, true), (126174614, false), (128668310, false), (114170283, true), (113576875, true), (114170155, true), (113576747, true), (109680278, true), (126158230, true), (63262091, false), (77108086, true), (109680278, true), (109382571, true), (130368918, false), (109382443, true), (109398827, false), (130352534, true), (109398955, false), (109696662, false), (77124470, false), (63245707, true), (126174614, false), (109696662, false), (113593131, false), (114186539, false), (113593259, false), (114186667, false), (128651926, true), (126158230, true), (130370966, false), (75814262, false), (67417462, true), (133917321, false), (133917321, false), (133917321, false), (76075894, false), (63245707, true), (129651414, false), (128602838, false), (114186539, false), (114186539, false), (114186667, false), (114186667, false), (109680278, true), (126158230, true), (130368918, false), (0, false)]
def swV_15 : List (Nat × Bool) := [(0, false), (76290422, true), (75117275, true), (75117275, true), (42289963, true), (42752811, true), (75117275, true), (75117275, true), (75150043, false), (75150043, false), (72137579, false), (72268139, false), (75150043, false), (75150043, false), (72137579, false), (72268139, false), (72235371, true), (72104811, true), (75117275, true), (75117275, true), (72235371, true), (72104811, true), (75117275, true), (75117275, true), (75150043, false), (75150043, false), (42785579, false), (42322731, false), (75150043, false), (75150043, false), (76323190, false), (80394614, false), (80361846, true), (76290422, true), (75117275, true), (75117275, true), (42289963, true), (42752811, true), (75117275, true), (75117275, true), (75150043, false), (75150043, false), (72137579, false), (72268139, false), (75150043, false), (75150043, false), (72137579, false), (72268139, false), (72235371, true), (72104811, true), (75117275, true), (75117275, true), (72235371, true), (72104811, true), (75117275, true), (75117275, true), (75150043, false), (75150043, false), (42785579, false), (42322731, false), (75150043, false), (75150043, false), (76323190, false), (0, false)]
def swV_16 : List (Nat × Bool) := [(0, false), (80484726, true), (120466121, true), (114414902, false), (130685334, true), (133901001, false), (130685334, true), (133901001, false), (133835465, true), (109434166, false), (133835465, true), (114414902, false), (130685334, true), (120531657, false), (130685334, true), (125250761, false), (125185225, true), (130750870, false), (120466121, true), (130750870, false), (114349366, true), (133901001, false), (109368630, true), (133901001, false), (133835465, true), (130750870, false), (133835465, true), (130750870, false), (114349366, true), (120531657, false), (80550262, false), (0, false)]
def swV_17 : List (Nat × Bool) := [(0, false), (80484726, true), (114171083, false), (132846742, false), (113809106, true), (113809106, true), (114171083, false), (132846742, false), (132715670, true), (114040011, true), (113940178, false), (113940178, false), (132715670, true), (114040011, true), (80615798, false), (0, false)]
def swV_18 : List (Nat × Bool) := [(0, false), (125709513, false), (113874642, true), (125709513, false), (128586454, true), (125709513, false), (126424790, true), (125709513, false), (80623979, false), (81672555, false), (80623979, false), (81672555, false), (80623979, false), (81672555, false), (80623979, false), (81672555, false), (81410476, true), (121514697, false), (97594796, true), (129897046, false), (76067686, true), (125709001, false), (77116262, true), (125709001, false), (41605417, true), (134097609, false), (77947694, false), (134097609, false), (75851566, false), (134097609, false), (80623990, false), (134097609, false), (133835465, true), (0, false), (133835465, true), (77470070, false), (133835465, true), (95101654, true), (133835465, true), (81664374, false), (80623979, false), (81672555, false), (80623979, false), (81672555, false), (80623979, false), (81672555, false), (80623979, false), (81672555, false), (133835977, true), (126686870, false), (133835977, true), (128848598, false), (133835977, true), (103600978, false), (133835977, true), (103731794, false), (125446345, true), (126686934, false), (125447369, true), (128848598, false), (125447369, true), (0, false), (125447369, true), (80623990, false), (80361846, true), (125709513, false), (0, false), (125709513, false), (128586454, true), (125709513, false), (126424790, true), (125708489, false), (103469650, true), (134098121, false), (103338834, true), (134098121, false), (128586454, true), (134098121, false), (126424726, true), (134098121, false), (81410411, true), (80361835, true), (81410411, true), (80361835, true), (81410411, true), (80361835, true), (81410411, true), (80361835, true), (81402230, true), (134097609, false), (95363798, false), (134097609, false), (77207926, true), (134097609, false), (0, false), (134097609, false), (133835465, true), (80361846, true), (133835465, true), (75589422, true), (133835465, true), (77685550, true), (133835465, true), (41867561, false), (125446857, true), (77378406, false), (125446857, true), (76329830, false), (129634902, true), (97856940, false), (121252553, true), (81672620, false), (81410411, true), (80361835, true), (81410411, true), (80361835, true), (81410411, true), (80361835, true), (81410411, true), (80361835, true), (125447369, true), (126686934, false), (125447369, true), (128848598, false), (125447369, true), (114136786, false), (125447369, true), (0, false)]
def swV_19 : List (Nat × Bool) := [(0, false), (121514697, false), (75797878, true), (125709513, false), (52906633, true), (125709513, false), (0, false), (125709513, false), (125185225, true), (0, false), (125185225, true), (53430921, false), (125185225, true), (76322166, false), (120990409, true), (0, false)]
def swV_20 : List (Nat × Bool) := [(0, false), (121514697, false), (120466121, true), (0, false)]
def swV_21 : List (Nat × Bool) := [(0, false), (75119323, false), (114170187, true), (75119323, false), (81410795, true), (74332507, false), (114965195, true), (74332523, false), (72235371, true), (117062347, false), (72235355, true), (83507947, false), (73022171, true), (116267339, false), (73022171, true), (0, false)]
def swV_22 : List (Nat × Bool) := [(0, false), (133829334, false), (129635030, true), (0, false)]
def swV_23 : List (Nat × Bool) := [(0, false), (66276505, false), (72235371, true), (72235371, true), (80623979, false), (80623979, false), (57887897, true), (0, false)]
def swV_24 : List (Nat × Bool) := [(0, false), (59067179, false), (42289963, true), (126174518, false), (101040931, true), (59067179, false), (42289963, true), (97564022, false), (80786806, true), (59067179, false), (42289963, true), (117818147, false), (109397302, true), (59067179, false), (42289963, true), (0, false)]
def swV_25 : List (Nat × Bool) := [(0, false), (109397294, false), (114170219, false), (114170219, false), (80615787, true), (80615787, true), (75842862, true), (0, false)]
def swV_26 : List (Nat × Bool) := [(0, false), (42289963, true), (109398827, false), (0, false)]
def swByVar : List (List (Nat × Bool)) := [swV_0, swV_1, swV_2, swV_3, swV_4, swV_5, swV_6, swV_7, swV_8, swV_9, swV_10, swV_11, swV_12, swV_13, swV_14, swV_15, swV_16, swV_17, swV_18, swV_19, swV_20, swV_21, swV_22, swV_23, swV_24, swV_25, swV_26]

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

def checkLen3 : Bool :=
  clList.all (fun cl => cl.length == 3)

def checkOccValid : Bool :=
  (List.range 27).all (fun u =>
    let ps := occList.getD u []
    ps.all (fun dp => dp.1 < clList.length && dp.2 < (clList.getD dp.1 []).length &&
      (clList.getD dp.1 []).getD dp.2 0 / 2 == u)) &&
  (List.range clList.length).all (fun d =>
    (List.range (clList.getD d []).length).all (fun p =>
      let u := (clList.getD d []).getD p 0 / 2
      u < 27 && (occList.getD u []).contains (d, p)))

def evalLitSingle (u pat mask : Nat) (b0 : Bool) (ps : List (Nat × Nat)) (d p l : Nat) : Bool :=
  let v :=
    if l / 2 == u then
      if pat.testBit (ps.idxOf (d, p)) then b0 else mask.testBit u
    else mask.testBit (l / 2)
  v != (l % 2 == 1)

def checkSingleAux (u pat mask : Nat) (b0 : Bool) (ps : List (Nat × Nat)) : Nat → List (List Nat) → Bool
  | _, [] => true
  | d, cl :: rest =>
    (match cl with
     | [l0, l1, l2] =>
       clauseSat3
         (evalLitSingle u pat mask b0 ps d 0 l0)
         (evalLitSingle u pat mask b0 ps d 1 l1)
         (evalLitSingle u pat mask b0 ps d 2 l2)
     | _ => false) &&
    checkSingleAux u pat mask b0 ps (d + 1) rest

def checkSingle (u pat mask : Nat) (b0 : Bool) : Bool :=
  checkSingleAux u pat mask b0 (occList.getD u []) 0 clList

def hasFullBlock (u pat : Nat) : Bool :=
  let ps := occList.getD u []
  blocks.any (fun blk =>
    blk.1 == u && !blk.2.isEmpty && blk.2.all (fun dp => pat.testBit (ps.idxOf dp)))

def checkCoverAndSingle : Bool :=
  (List.range 27).all (fun u =>
    let ps := occList.getD u []
    let k := ps.length
    let tbl := swByVar.getD u []
    (List.range (1 <<< k)).all (fun pat =>
      pat == 0 || hasFullBlock u pat ||
        (let wb := tbl.getD pat (0, false)
         checkSingle u pat wb.1 wb.2)))

def checkBlocksHit : Bool :=
  (List.range clList.length).all (fun d =>
    3 ≤ (blocks.filter (fun blk => blk.2.any (fun dp => dp.1 == d))).length) &&
  (List.range clList.length).all (fun d1 =>
    (List.range clList.length).all (fun d2 =>
      d1 == d2 ||
      4 ≤ (blocks.filter (fun blk => blk.2.any (fun dp => dp.1 == d1 || dp.1 == d2))).length))

def checkBlocksValid : Bool :=
  blocks.all (fun blk =>
    blk.1 < 27 && !blk.2.isEmpty &&
    blk.2.all (fun dp => (occList.getD blk.1 []).contains dp))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_miss : checkMiss = true := by decide +kernel

theorem h_dist : checkDistinct = true := by decide +kernel

theorem h_len3 : checkLen3 = true := by decide +kernel

theorem h_occ : checkOccValid = true := by decide +kernel

theorem h_blk_valid : checkBlocksValid = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_blk_hit : checkBlocksHit = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_cov_single : checkCoverAndSingle = true := by decide +kernel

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
        · subst hca
          refine ⟨c0, by omega, by simp [g', hgc]⟩
        · refine ⟨c, by omega, by simp [g', hne, hgc]⟩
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

theorem checkSingleAux_spec (u pat mask : Nat) (b0 : Bool) (ps : List (Nat × Nat)) :
    ∀ (base : Nat) (cls : List (List Nat)),
      checkSingleAux u pat mask b0 ps base cls = true →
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
    unfold checkSingleAux at h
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

def buildPat (varAt : Nat → Nat → Nat) (x0 : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | dp :: rest, idx =>
    (if varAt dp.1 dp.2 == x0 then (1 <<< idx) else 0) ||| buildPat varAt x0 rest (idx + 1)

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
    by_cases hkb : k = base
    · subst hkb
      have h1 : ¬ (k + 1 ≤ k) := by omega
      simp only [h1, false_and, ↓reduceIte, Bool.or_false, Nat.le_refl, Nat.sub_self, true_and,
        List.length_cons, Nat.zero_lt_succ, List.getD_cons_zero]
      by_cases hv : varAt dp.1 dp.2 = x0
      · simp [hv, Nat.testBit_shiftLeft]
      · simp [hv, beq_false_of_ne hv]
    · have hbit0 : (if (varAt dp.1 dp.2 == x0) = true then 1 <<< base else 0).testBit k = false := by
        split
        · rw [Nat.testBit_shiftLeft]
          by_cases hle : base ≤ k
          · cases hd : k - base with
            | zero => omega
            | succ m => simp [hle, Nat.testBit_succ]
          · simp [hle]
        · simp
      rw [hbit0, Bool.false_or]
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

theorem mem_of_in_list_or (x : Nat) (xs : List Nat) : x ∈ xs → ∃ i < xs.length, xs.getD i 0 = x := by
  intro hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨i, hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]⟩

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

theorem flatMap_len_le3 {α : Type} (g : α → List Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, (g x).length ≤ 3) → (xs.flatMap g).length ≤ 3 * xs.length := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem sum_fibers (m L : Nat) (φ : Nat → Nat) (hφ : ∀ c < L, φ c < m) :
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
              have := beq_iff_eq.mp hxe
              rw [hcd] at this
              exact hnot (this ▸ hx)
          have hb0 : (d :: ds).contains (φ c) = true := by simp [hcd]
          rw [hb0, hb1, hb3]
          simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, ihc]
          omega
        · have hb1 : (φ c == d) = false := beq_false_of_ne hcd
          have hb0 : (d :: ds).contains (φ c) = ds.contains (φ c) := by
            simp only [List.contains_cons, hb1, Bool.false_or]
          cases hc : ds.contains (φ c)
          · rw [hb0, hb1, hc]; simp only [Bool.false_eq_true, ↓reduceIte, ihc]
          · rw [hb0, hb1, hc]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, ihc]; omega
    exact hsplit (List.range L)

theorem sum_ge_const {α : Type} (g : α → Nat) (k : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, k ≤ g x) → k * xs.length ≤ (xs.map g).sum := by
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

theorem sum_eq_one {α : Type} (g : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, g x = 1) → (xs.map g).sum = xs.length := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem no_fold :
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
    ¬ ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp clList f ∧ Cp.length ≤ 39 := by
  intro naeL bad minl img onto sq fold
  rintro ⟨Cp, f, ⟨hsq, hbad, _, honto⟩, hlen_le⟩
  have hcl_len : clList.length = 37 := by decide
  have hcl_len3 : ∀ d < 37, (clList.getD d []).length = 3 := by
    intro d hd
    have h := h_len3; unfold checkLen3 at h; rw [List.all_eq_true] at h
    have hd' : d < clList.length := by omega
    have hmem : clList.getD d [] ∈ clList := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd', Option.getD_some]
      exact List.getElem_mem hd'
    exact beq_iff_eq.mp (h _ hmem)
  have pullback_unsat : ∀ (val : Nat → Bool),
      (∀ c < Cp.length, ∀ d < clList.length, (Cp.getD c []).map (img f) = clList.getD d [] →
        clauseSatFn (fun p => val ((Cp.getD c []).getD p 0 / 2) != ((clList.getD d []).getD p 0 % 2 == 1))
          (clList.getD d []).length = true) → False := by
    intro val hsat
    apply hbad
    refine ⟨fun w => val w != (f w % 2 == 1), fun c hc => ?_⟩
    obtain ⟨d, hd, hmap⟩ := honto c hc
    obtain ⟨p, hp, q, hq, hne⟩ := clauseSatFn_spec _ _ (hsat c hc d hd hmap)
    have hcl_eq : (Cp.getD c []).length = (clList.getD d []).length := by rw [← hmap, List.length_map]
    refine ⟨p, by omega, q, by omega, ?_⟩
    have hp_img := list_map_getD_eq (img f) (Cp.getD c []) (clList.getD d []) hmap p hp
    have hq_img := list_map_getD_eq (img f) (Cp.getD c []) (clList.getD d []) hmap q hq
    have hpe : ((val ((Cp.getD c []).getD p 0 / 2) != (f ((Cp.getD c []).getD p 0 / 2) % 2 == 1)) !=
        ((Cp.getD c []).getD p 0 % 2 == 1)) =
        (val ((Cp.getD c []).getD p 0 / 2) != ((clList.getD d []).getD p 0 % 2 == 1)) := by
      rw [bool_xor_assoc, mod2_xor, ← hp_img]; simp [img]
    have hqe : ((val ((Cp.getD c []).getD q 0 / 2) != (f ((Cp.getD c []).getD q 0 / 2) % 2 == 1)) !=
        ((Cp.getD c []).getD q 0 % 2 == 1)) =
        (val ((Cp.getD c []).getD q 0 / 2) != ((clList.getD d []).getD q 0 % 2 == 1)) := by
      rw [bool_xor_assoc, mod2_xor, ← hq_img]; simp [img]
    rw [hpe, hqe]
    exact hne
  have hhit : ∀ d < 37, ∃ c < Cp.length, (Cp.getD c []).map (img f) = clList.getD d [] := by
    intro d hd
    apply Classical.byContradiction
    intro hno
    apply pullback_unsat (fun w => (missMasks.getD d 0).testBit (f w / 2))
    intro c hc d' hd' hmap
    have hne : d' ≠ d := fun h => hno ⟨c, hc, h ▸ hmap⟩
    have hm := h_miss; unfold checkMiss at hm; rw [List.all_eq_true] at hm
    have h1 := hm d (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h1
    have h2 := h1 d' (List.mem_range.mpr hd')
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
    have hp_img := list_map_getD_eq (img f) (Cp.getD c []) (clList.getD d' []) hmap p hp
    have hq_img := list_map_getD_eq (img f) (Cp.getD c []) (clList.getD d' []) hmap q hq
    have hpf : f ((Cp.getD c []).getD p 0 / 2) / 2 = (clList.getD d' []).getD p 0 / 2 := by
      rw [← hp_img]; exact (img_div2 f _).symm
    have hqf : f ((Cp.getD c []).getD q 0 / 2) / 2 = (clList.getD d' []).getD q 0 / 2 := by
      rw [← hq_img]; exact (img_div2 f _).symm
    dsimp only; rw [hpf, hqf]; exact hne_b
  let L := Cp.length
  let φ : Nat → Nat := fun c => if hc : c < L then Classical.choose (honto c hc) else 0
  have hφ_spec : ∀ c < L, φ c < 37 ∧ (Cp.getD c []).map (img f) = clList.getD (φ c) [] := by
    intro c hc
    dsimp [φ]; simp only [hc, ↓reduceDIte]
    have hs := Classical.choose_spec (honto c hc)
    exact ⟨by omega, hs.2⟩
  have hdist : ∀ i < 37, ∀ j < 37, clList.getD i [] = clList.getD j [] → i = j := by
    intro i hi j hj heq
    have hd := h_dist; unfold checkDistinct at hd; rw [List.all_eq_true] at hd
    have h1 := hd i (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h1
    have h2 := h1 j (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h2
    rcases h2 with h2 | h2
    · exact h2
    · exact absurd heq h2
  have hφ_surj : ∀ d < 37, ∃ c < L, φ c = d := by
    intro d hd
    obtain ⟨c, hc, hmap⟩ := hhit d hd
    have ⟨hφlt, hφmap⟩ := hφ_spec c hc
    exact ⟨c, hc, hdist (φ c) hφlt d hd (hφmap.symm.trans hmap)⟩
  have hL_ge : 37 ≤ L := surj_le 37 L φ hφ_surj

  let ψ : Nat → Nat := fun d => if hd : d < 37 then Classical.choose (hφ_surj d hd) else 0
  have hψ_spec : ∀ d < 37, ψ d < L ∧ φ (ψ d) = d := by
    intro d hd
    dsimp [ψ]; simp only [hd, ↓reduceDIte]
    exact Classical.choose_spec (hφ_surj d hd)
  let varAt : Nat → Nat → Nat := fun d p => (Cp.getD (ψ d) []).getD p 0 / 2
  have hvarAt_f : ∀ d < 37, ∀ p < (clList.getD d []).length,
      f (varAt d p) / 2 = (clList.getD d []).getD p 0 / 2 := by
    intro d hd p hp
    have ⟨hψlt, hφψ⟩ := hψ_spec d hd
    have hmap := (hφ_spec (ψ d) hψlt).2
    rw [hφψ] at hmap
    have himg := list_map_getD_eq (img f) (Cp.getD (ψ d) []) (clList.getD d []) hmap p hp
    rw [← himg]; exact (img_div2 f _).symm

  let cnt : Nat → Nat := fun d => ((List.range L).filter (fun c => φ c == d)).length
  let isDup : Nat → Bool := fun d => decide (1 < cnt d)
  let dupClauses : List Nat := (List.range 37).filter isDup
  let uniqClauses : List Nat := (List.range 37).filter (fun d => !isDup d)
  let dupPre : List Nat := (List.range L).filter (fun c => isDup (φ c))
  have hcnt_pos : ∀ d < 37, 1 ≤ cnt d := by
    intro d hd
    obtain ⟨c, hc, hφc⟩ := hφ_surj d hd
    have hmem : c ∈ (List.range L).filter (fun c => φ c == d) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hc, beq_iff_eq.mpr hφc⟩
    have hne : (List.range L).filter (fun c => φ c == d) ≠ [] := by intro h; rw [h] at hmem; cases hmem
    cases h : (List.range L).filter (fun c => φ c == d) with
    | nil => exact absurd h hne
    | cons _ _ => dsimp [cnt]; rw [h]; simp
  have hdup_nodup : dupClauses.Nodup := List.nodup_range.filter _
  have huniq_nodup : uniqClauses.Nodup := List.nodup_range.filter _
  have hdup_cnt_sum : dupPre.length = (dupClauses.map cnt).sum := by
    have h1 := sum_fibers 37 L φ (fun c hc => (hφ_spec c hc).1) dupClauses hdup_nodup
    have hfilt : (List.range L).filter (fun c => dupClauses.contains (φ c)) = dupPre := by
      have hpred : ∀ c ∈ List.range L, dupClauses.contains (φ c) = isDup (φ c) := by
        intro c hc
        have hlt := (hφ_spec c (List.mem_range.mp hc)).1
        cases hd : isDup (φ c)
        · cases hc2 : dupClauses.contains (φ c)
          · rfl
          · exfalso
            rw [List.contains_iff_exists_mem_beq] at hc2
            obtain ⟨x, hx, hxe⟩ := hc2
            have hxeq := beq_iff_eq.mp hxe
            have hxd := (List.mem_filter.mp hx).2
            rw [← hxeq, hd] at hxd; cases hxd
        · rw [List.contains_iff_exists_mem_beq]
          exact ⟨φ c, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hd⟩, beq_self_eq_true _⟩
      exact List.filter_congr hpred
    rw [← hfilt]; exact h1
  have huniq_cnt_sum : ((List.range L).filter (fun c => !isDup (φ c))).length = uniqClauses.length := by
    have h1 := sum_fibers 37 L φ (fun c hc => (hφ_spec c hc).1) uniqClauses huniq_nodup
    have hfilt : (List.range L).filter (fun c => uniqClauses.contains (φ c)) =
        (List.range L).filter (fun c => !isDup (φ c)) := by
      have hpred : ∀ c ∈ List.range L, uniqClauses.contains (φ c) = !isDup (φ c) := by
        intro c hc
        have hlt := (hφ_spec c (List.mem_range.mp hc)).1
        cases hd : isDup (φ c)
        · simp only [Bool.not_false]
          rw [List.contains_iff_exists_mem_beq]
          exact ⟨φ c, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, by simp [hd]⟩, beq_self_eq_true _⟩
        · simp only [Bool.not_true]
          cases hc2 : uniqClauses.contains (φ c)
          · rfl
          · exfalso
            rw [List.contains_iff_exists_mem_beq] at hc2
            obtain ⟨x, hx, hxe⟩ := hc2
            have hxeq := beq_iff_eq.mp hxe
            have hxd := (List.mem_filter.mp hx).2
            rw [← hxeq, hd] at hxd; simp at hxd
      exact List.filter_congr hpred
    rw [← hfilt, h1]
    apply sum_eq_one
    intro d hd
    have hmem := List.mem_filter.mp hd
    have hdlt : d < 37 := List.mem_range.mp hmem.1
    have hpos := hcnt_pos d hdlt
    have hnot : ¬ (1 < cnt d) := by
      intro hgt
      have htrue : isDup d = true := decide_eq_true hgt
      have := hmem.2; rw [htrue] at this; cases this
    change cnt d = 1
    omega
  have hL_split : dupPre.length + uniqClauses.length = L := by
    rw [← huniq_cnt_sum]
    have := filter_len_add_not (fun c => isDup (φ c)) (List.range L)
    simpa [dupPre] using this
  have hM_split : dupClauses.length + uniqClauses.length = 37 := by
    have := filter_len_add_not isDup (List.range 37)
    simpa [dupClauses, uniqClauses] using this
  have hdupPre_ge : 2 * dupClauses.length ≤ dupPre.length := by
    rw [hdup_cnt_sum]
    apply sum_ge_const cnt 2 dupClauses
    intro d hd
    have h2 : isDup d = true := (List.mem_filter.mp hd).2
    have hgt : 1 < cnt d := of_decide_eq_true h2
    omega
  have hdupPre_eq : dupPre.length = dupClauses.length + (L - 37) := by omega
  have hdupCl_le2 : dupClauses.length ≤ 2 := by omega

  have huniq_pre : ∀ c < L, isDup (φ c) = false → c = ψ (φ c) := by
    intro c hc hnd
    have hφlt := (hφ_spec c hc).1
    have ⟨hψlt, hφψ⟩ := hψ_spec (φ c) hφlt
    apply Classical.byContradiction
    intro hne
    have h1 : c ∈ (List.range L).filter (fun x => φ x == φ c) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hc, beq_self_eq_true _⟩
    have h2 : ψ (φ c) ∈ (List.range L).filter (fun x => φ x == φ c) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hψlt, beq_iff_eq.mpr hφψ⟩
    have hgt1 : 1 < cnt (φ c) := by
      dsimp [cnt]
      cases hf : (List.range L).filter (fun x => φ x == φ c) with
      | nil => rw [hf] at h1; cases h1
      | cons a t =>
        cases t with
        | nil =>
          rw [hf] at h1 h2
          simp at h1 h2
          exact absurd (h1.trans h2.symm) hne
        | cons _ _ => simp
    have : isDup (φ c) = true := decide_eq_true hgt1
    rw [hnd] at this; cases this

  have hocc_all : ∀ d < 37, ∀ p < (clList.getD d []).length,
      let u := (clList.getD d []).getD p 0 / 2
      u < 27 ∧ (d, p) ∈ occList.getD u [] := by
    have ho := h_occ; unfold checkOccValid at ho; rw [Bool.and_eq_true] at ho
    have h2 := ho.2; rw [List.all_eq_true] at h2
    intro d hd p hp
    have h3 := h2 d (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h3
    have h4 := h3 p (List.mem_range.mpr hp)
    rw [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_exists_mem_beq] at h4
    obtain ⟨x, hx, hxe⟩ := h4.2
    exact ⟨h4.1, (beq_iff_eq.mp hxe).symm ▸ hx⟩
  have hocc_sound : ∀ u < 27, ∀ dp ∈ occList.getD u [],
      dp.1 < 37 ∧ dp.2 < (clList.getD dp.1 []).length ∧ (clList.getD dp.1 []).getD dp.2 0 / 2 = u := by
    have ho := h_occ; unfold checkOccValid at ho; rw [Bool.and_eq_true] at ho
    have h1 := ho.1; rw [List.all_eq_true] at h1
    intro u hu dp hdp
    have h2 := h1 u (List.mem_range.mpr hu)
    rw [List.all_eq_true] at h2
    have h3 := h2 dp hdp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
    exact ⟨by omega, h3.1.2, h3.2⟩

  let badVars : List Nat := dupPre.flatMap (fun c => (Cp.getD c []).map (fun l => l / 2))
  have hbadVars_len : badVars.length ≤ 3 * dupPre.length := by
    apply flatMap_len_le3
    intro c hc_mem
    have hc : c < L := List.mem_range.mp (List.mem_filter.mp hc_mem).1
    have ⟨hφlt, hmap⟩ := hφ_spec c hc
    have hlen1 : (Cp.getD c []).length = (clList.getD (φ c) []).length := by rw [← hmap, List.length_map]
    rw [List.length_map, hlen1, hcl_len3 (φ c) hφlt]
    exact Nat.le_refl 3

  let cleanBlocks := blocks.filter (fun blk => blk.2.all (fun dp => !isDup dp.1))
  let dirtyBlocks := blocks.filter (fun blk => !(blk.2.all (fun dp => !isDup dp.1)))
  have hclean_dirty : cleanBlocks.length + dirtyBlocks.length = blocks.length :=
    filter_len_add_not (fun blk => blk.2.all (fun dp => !isDup dp.1)) blocks
  have hblocks_len : blocks.length = 30 := by decide

  let cleanReps : List Nat := cleanBlocks.map (fun blk =>
    let dp := blk.2.getD 0 (0, 0)
    varAt dp.1 dp.2)
  have hcleanReps_len : cleanReps.length = cleanBlocks.length := List.length_map _
  have hnot_bad_in_clean : ∀ v < L, v ∉ badVars → v ∈ cleanReps := by
    intro v hv hnbad

    have hnot_in_dup : ∀ c < L, isDup (φ c) = true → ∀ p < (Cp.getD c []).length, (Cp.getD c []).getD p 0 / 2 ≠ v := by
      intro c hc hdup p hp heq
      apply hnbad
      rw [List.mem_flatMap]
      refine ⟨c, List.mem_filter.mpr ⟨List.mem_range.mpr hc, hdup⟩, ?_⟩
      rw [List.mem_map]
      let cl := Cp.getD c []
      have hget : cl.getD p 0 ∈ cl := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
        exact List.getElem_mem hp
      exact ⟨cl.getD p 0, hget, heq⟩

    obtain ⟨c0, hc0, p0, hp0, hv0⟩ := hsq.2 v hv
    have hd0_not_dup : isDup (φ c0) = false := by
      cases hd : isDup (φ c0)
      · rfl
      · exact absurd hv0 (hnot_in_dup c0 hc0 hd p0 hp0)
    have hc0_eq : c0 = ψ (φ c0) := huniq_pre c0 hc0 hd0_not_dup
    let d0 := φ c0
    have hd0_lt : d0 < 37 := (hφ_spec c0 hc0).1
    have hp0_lt : p0 < (clList.getD d0 []).length := by
      have := (hφ_spec c0 hc0).2
      have hlen1 : (Cp.getD c0 []).length = (clList.getD d0 []).length := by rw [← this, List.length_map]
      omega
    have hvar0 : varAt d0 p0 = v := by dsimp [varAt]; rw [← hc0_eq]; exact hv0
    let u := (clList.getD d0 []).getD p0 0 / 2
    have ⟨hu_lt, hdp0_mem⟩ := hocc_all d0 hd0_lt p0 hp0_lt
    have hfv : f v / 2 = u := by rw [← hvar0]; exact hvarAt_f d0 hd0_lt p0 hp0_lt
    let ps := occList.getD u []
    let pat := buildPat varAt v ps 0
    have hpat_lt : pat < 1 <<< ps.length := by simpa using buildPat_lt varAt v ps 0
    have hpat_pos : pat ≠ 0 := by
      intro hzero
      have hidx0 : ps.idxOf (d0, p0) < ps.length := List.idxOf_lt_length_iff.mpr hdp0_mem
      have hget0 : ps.getD (ps.idxOf (d0, p0)) (0, 0) = (d0, p0) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx0, Option.getD_some]
        exact List.getElem_idxOf hidx0
      have htb := testBit_buildPat0 varAt v ps (ps.idxOf (d0, p0)) hidx0
      rw [hget0, hvar0] at htb
      have htb_zero : pat.testBit (ps.idxOf (d0, p0)) = false := by rw [hzero]; simp
      dsimp only [pat] at htb_zero
      rw [htb] at htb_zero; simp at htb_zero

    have hno_single : ∀ (mask : Nat) (b0 : Bool), checkSingle u pat mask b0 = true → False := by
      intro mask b0 hchk
      let val : Nat → Bool := fun w => if w = v then b0 else mask.testBit (f w / 2)
      apply pullback_unsat val
      intro c hc d hd hmap
      have hφc_eq : φ c = d := hdist (φ c) (hφ_spec c hc).1 d (by omega) ((hφ_spec c hc).2.symm.trans hmap)
      have hspec := checkSingleAux_spec u pat mask b0 ps 0 clList hchk d hd
      have ⟨hlen_d, hsat3⟩ := hspec
      have heval_r : ∀ r < 3,
          (val ((Cp.getD c []).getD r 0 / 2) != ((clList.getD d []).getD r 0 % 2 == 1)) =
            evalLitSingle u pat mask b0 ps d r ((clList.getD d []).getD r 0) := by
        intro r hr
        unfold evalLitSingle
        dsimp only [val]
        have hr_d : r < (clList.getD d []).length := by omega
        have himg := list_map_getD_eq (img f) (Cp.getD c []) (clList.getD d []) hmap r hr_d
        have hfc : f ((Cp.getD c []).getD r 0 / 2) / 2 = (clList.getD d []).getD r 0 / 2 := by
          rw [← himg]; exact (img_div2 f _).symm
        by_cases hlu : (clList.getD d []).getD r 0 / 2 = u
        · simp only [hlu, beq_self_eq_true, ↓reduceIte, hfc]
          have hmem_dr := (hocc_all d (by omega) r hr_d).2
          rw [hlu] at hmem_dr
          let idx := ps.idxOf (d, r)
          have hidx_lt : idx < ps.length := List.idxOf_lt_length_iff.mpr hmem_dr
          have hget_dr : ps.getD idx (0, 0) = (d, r) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
            exact List.getElem_idxOf hidx_lt
          have htb : pat.testBit idx = decide (varAt d r = v) := by
            rw [testBit_buildPat0 varAt v ps idx hidx_lt, hget_dr]
          have heq_dec : decide ((Cp.getD c []).getD r 0 / 2 = v) = decide (varAt d r = v) := by
            cases hdup : isDup d
            · have hc_eq : c = ψ d := by
                have hnd_c : isDup (φ c) = false := by rw [hφc_eq]; exact hdup
                have := huniq_pre c hc hnd_c
                rwa [hφc_eq] at this
              simp [varAt, hc_eq]
            · have hdup_c : isDup (φ c) = true := by rw [hφc_eq]; exact hdup
              have hlen_c : (Cp.getD c []).length = 3 := by
                have hlm : ((Cp.getD c []).map (img f)).length = (clList.getD d []).length := congrArg List.length hmap
                rw [List.length_map] at hlm; omega
              have hne1 : (Cp.getD c []).getD r 0 / 2 ≠ v := hnot_in_dup c hc hdup_c r (by omega)
              have ⟨hψlt, hφψ⟩ := hψ_spec d (by omega)
              have hdup_ψ : isDup (φ (ψ d)) = true := by rw [hφψ]; exact hdup
              have hlen_ψ : (Cp.getD (ψ d) []).length = 3 := by
                have hmp := (hφ_spec (ψ d) hψlt).2; rw [hφψ] at hmp
                have hlm : ((Cp.getD (ψ d) []).map (img f)).length = (clList.getD d []).length := congrArg List.length hmp
                rw [List.length_map] at hlm; omega
              have hne2 : varAt d r ≠ v := hnot_in_dup (ψ d) hψlt hdup_ψ r (by omega)
              rw [decide_eq_false hne1, decide_eq_false hne2]
          change ((if (Cp.getD c []).getD r 0 / 2 = v then b0 else mask.testBit u) != ((clList.getD d []).getD r 0 % 2 == 1)) =
            ((if pat.testBit idx = true then b0 else mask.testBit u) != ((clList.getD d []).getD r 0 % 2 == 1))
          rw [htb, ← heq_dec]
          by_cases hcv : (Cp.getD c []).getD r 0 / 2 = v <;> simp [hcv]
        · have hne_v : (Cp.getD c []).getD r 0 / 2 ≠ v := fun h => hlu (by rw [← hfc, h, hfv])
          have hbeq : ((clList.getD d []).getD r 0 / 2 == u) = false := beq_false_of_ne hlu
          simp only [hne_v, ↓reduceIte, hbeq, hfc]
          rfl

      unfold clauseSat3 at hsat3
      simp only [Nat.zero_add, Bool.or_eq_true, bne_iff_ne] at hsat3
      unfold clauseSatFn
      rw [List.any_eq_true]
      rcases hsat3 with (h01 | h02) | h12
      · refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
        rw [List.any_eq_true]
        refine ⟨1, List.mem_range.mpr (by omega), bne_iff_ne.mpr ?_⟩
        dsimp only; rw [heval_r 0 (by omega), heval_r 1 (by omega)]; exact h01
      · refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
        rw [List.any_eq_true]
        refine ⟨2, List.mem_range.mpr (by omega), bne_iff_ne.mpr ?_⟩
        dsimp only; rw [heval_r 0 (by omega), heval_r 2 (by omega)]; exact h02
      · refine ⟨1, List.mem_range.mpr (by omega), ?_⟩
        rw [List.any_eq_true]
        refine ⟨2, List.mem_range.mpr (by omega), bne_iff_ne.mpr ?_⟩
        dsimp only; rw [heval_r 1 (by omega), heval_r 2 (by omega)]; exact h12

    have hfull : hasFullBlock u pat = true := by
      have hc := h_cov_single; unfold checkCoverAndSingle at hc; rw [List.all_eq_true] at hc
      have h1 := hc u (List.mem_range.mpr hu_lt)
      rw [List.all_eq_true] at h1
      have h2 := h1 pat (List.mem_range.mpr hpat_lt)
      simp only [Bool.or_eq_true, beq_iff_eq] at h2
      rcases h2 with (h0 | hfb) | hcs
      · exact absurd h0 hpat_pos
      · exact hfb
      · exact absurd hcs (hno_single _ _)
    unfold hasFullBlock at hfull
    rw [List.any_eq_true] at hfull
    obtain ⟨blk, hblk_mem, hblk_cond⟩ := hfull
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hblk_cond
    obtain ⟨⟨hblk_u, hblk_ne⟩, hblk_all⟩ := hblk_cond
    rw [List.all_eq_true] at hblk_all

    have hblk_var : ∀ dp ∈ blk.2, varAt dp.1 dp.2 = v := by
      intro dp hdp
      have hbv := h_blk_valid; unfold checkBlocksValid at hbv; rw [List.all_eq_true] at hbv
      have hbv1 := hbv blk hblk_mem
      simp only [Bool.and_eq_true] at hbv1
      have hbv2 := List.all_eq_true.mp hbv1.2 dp hdp
      rw [hblk_u, List.contains_iff_exists_mem_beq] at hbv2
      obtain ⟨x, hx, hxe⟩ := hbv2
      have hdp_ps : dp ∈ ps := (beq_iff_eq.mp hxe).symm ▸ hx
      have hidx_lt : ps.idxOf dp < ps.length := List.idxOf_lt_length_iff.mpr hdp_ps
      have hget : ps.getD (ps.idxOf dp) (0, 0) = dp := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
        exact List.getElem_idxOf hidx_lt
      have hbit := hblk_all dp hdp
      have htb := testBit_buildPat0 varAt v ps (ps.idxOf dp) hidx_lt
      rw [hget] at htb
      dsimp only [pat] at hbit
      rw [htb] at hbit
      exact of_decide_eq_true hbit
    have hblk_clean : blk ∈ cleanBlocks := by
      rw [List.mem_filter]
      refine ⟨hblk_mem, ?_⟩
      rw [List.all_eq_true]
      intro dp hdp
      cases hdup : isDup dp.1
      · rfl
      · exfalso
        have hbv := h_blk_valid; unfold checkBlocksValid at hbv; rw [List.all_eq_true] at hbv
        have hbv1 := hbv blk hblk_mem
        simp only [Bool.and_eq_true] at hbv1
        have hbv2 := List.all_eq_true.mp hbv1.2 dp hdp
        rw [hblk_u, List.contains_iff_exists_mem_beq] at hbv2
        obtain ⟨x, hx, hxe⟩ := hbv2
        have hdp_ps : dp ∈ ps := (beq_iff_eq.mp hxe).symm ▸ hx
        have ⟨hd1, hd2, _⟩ := hocc_sound u hu_lt dp hdp_ps
        have ⟨hψlt, hφψ⟩ := hψ_spec dp.1 hd1
        have hlen_ψ : (Cp.getD (ψ dp.1) []).length = (clList.getD dp.1 []).length := by
          have hmp := (hφ_spec (ψ dp.1) hψlt).2; rw [hφψ] at hmp; rw [← hmp, List.length_map]
        have hne := hnot_in_dup (ψ dp.1) hψlt (by rw [hφψ]; exact hdup) dp.2 (by omega)
        exact hne (hblk_var dp hdp)
    rw [List.mem_map]
    refine ⟨blk, hblk_clean, ?_⟩
    cases hb2 : blk.2 with
    | nil => rw [hb2] at hblk_ne; simp at hblk_ne
    | cons dp0 rest =>
      simp only [List.getD_cons_zero]
      exact hblk_var dp0 (by rw [hb2]; exact List.mem_cons_self)

  let reps := badVars ++ cleanReps
  have hsurj_reps : ∀ v < L, ∃ i < reps.length, reps.getD i 0 = v := by
    intro v hv
    by_cases hbv : v ∈ badVars
    · exact mem_of_in_list_or v reps (List.mem_append_left _ hbv)
    · exact mem_of_in_list_or v reps (List.mem_append_right _ (hnot_bad_in_clean v hv hbv))
  have hL_le_reps : L ≤ 3 * dupPre.length + cleanBlocks.length := by
    have h1 := surj_le L reps.length (fun i => reps.getD i 0) hsurj_reps
    have h2 : reps.length = badVars.length + cleanReps.length := List.length_append
    omega

  have hbh := h_blk_hit; unfold checkBlocksHit at hbh; rw [Bool.and_eq_true] at hbh
  cases hdup : dupClauses with
  | nil =>
    have hlen0 : dupClauses.length = 0 := by rw [hdup]; rfl
    omega
  | cons d1 t1 =>
    have hd1_mem : d1 ∈ dupClauses := by rw [hdup]; exact List.mem_cons_self
    have hd1_lt : d1 < 37 := List.mem_range.mp (List.mem_filter.mp hd1_mem).1
    have hd1_dup : isDup d1 = true := (List.mem_filter.mp hd1_mem).2
    cases t1 with
    | nil =>
      have hlen1 : dupClauses.length = 1 := by rw [hdup]; rfl
      have h3 : 3 ≤ (blocks.filter (fun blk => blk.2.any (fun dp => dp.1 == d1))).length := by
        have := List.all_eq_true.mp hbh.1 d1 (List.mem_range.mpr (by omega))
        exact of_decide_eq_true this
      have hmono : (blocks.filter (fun blk => blk.2.any (fun dp => dp.1 == d1))).length ≤ dirtyBlocks.length := by
        apply filter_mono_len
        intro blk h
        rw [List.any_eq_true] at h
        obtain ⟨dp, hdp, hdp1⟩ := h
        have heq1 : dp.1 = d1 := beq_iff_eq.mp hdp1
        cases hall : blk.2.all (fun dp => !isDup dp.1)
        · rfl
        · exfalso
          have := List.all_eq_true.mp hall dp hdp
          rw [heq1, hd1_dup] at this; cases this
      omega
    | cons d2 t2 =>
      cases t2 with
      | nil =>
        have hlen2 : dupClauses.length = 2 := by rw [hdup]; rfl
        have hd2_mem : d2 ∈ dupClauses := by rw [hdup]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have hd2_lt : d2 < 37 := List.mem_range.mp (List.mem_filter.mp hd2_mem).1
        have hd2_dup : isDup d2 = true := (List.mem_filter.mp hd2_mem).2
        have hd12 : d1 ≠ d2 := by
          have hnd := hdup_nodup; rw [hdup] at hnd
          intro heq; exact (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)
        have h4 : 4 ≤ (blocks.filter (fun blk => blk.2.any (fun dp => dp.1 == d1 || dp.1 == d2))).length := by
          have h1 := List.all_eq_true.mp hbh.2 d1 (List.mem_range.mpr (by omega))
          have h2 := List.all_eq_true.mp h1 d2 (List.mem_range.mpr (by omega))
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
          rcases h2 with heq | hle
          · exact absurd heq hd12
          · exact hle
        have hmono : (blocks.filter (fun blk => blk.2.any (fun dp => dp.1 == d1 || dp.1 == d2))).length ≤ dirtyBlocks.length := by
          apply filter_mono_len
          intro blk h
          rw [List.any_eq_true] at h
          obtain ⟨dp, hdp, hdp12⟩ := h
          simp only [Bool.or_eq_true, beq_iff_eq] at hdp12
          cases hall : blk.2.all (fun dp => !isDup dp.1)
          · rfl
          · exfalso
            have := List.all_eq_true.mp hall dp hdp
            rcases hdp12 with h1 | h2
            · rw [h1, hd1_dup] at this; cases this
            · rw [h2, hd2_dup] at this; cases this
        omega
      | cons _ _ =>
        have hge3 : 3 ≤ dupClauses.length := by rw [hdup]; simp
        omega

end PEqualNP.Outside.L_lib_27740

theorem PEqualNP.Outside.L_lib_27740 : (
  ¬ (∀ (Cl : List (List ℕ)),
    Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 36], [42, 14, 10], [42, 20, 16], [44, 28, 36], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 36, 26], [48, 38, 28], [22, 28, 52], [18, 36, 8], [20, 38, 10], [24, 36, 32], [30, 36, 14], [32, 38, 16]] →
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
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 39)
  ) := by
  intro h
  exact PEqualNP.Outside.L_lib_27740.no_fold (h PEqualNP.Outside.L_lib_27740.clList rfl)
