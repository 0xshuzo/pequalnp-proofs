import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_27756

def original : List (List ℕ) := [
  [0, 3, 4],
  [6, 9, 11],
  [9, 12, 15],
  [17, 19, 2],
  [9, 1, 20],
  [14, 22, 24],
  [26, 25, 28],
  [1, 20, 31],
  [32, 35, 37],
  [39, 16, 41],
  [42, 10, 9],
  [28, 32, 44],
  [46, 48, 7],
  [51, 53, 54],
  [30, 1, 47],
  [31, 51, 44],
  [34, 17, 41],
  [56, 3, 58],
  [3, 39, 17],
  [33, 42, 12],
  [19, 21, 3],
  [25, 18, 49],
  [3, 57, 29],
  [21, 35, 61],
  [28, 23, 5],
  [36, 24, 29],
  [58, 32, 29],
  [37, 16, 19],
  [21, 32, 28],
  [47, 39, 7],
  [6, 14, 18],
  [63, 5, 61],
  [52, 36, 59],
  [26, 56, 50],
  [29, 63, 54],
  [24, 37, 52],
  [52, 0, 50],
  [38, 32, 1],
  [26, 28, 61]]

def literalData := original.flatten.toArray
def incidenceData : Array (List (Fin 39)) := #[
  [0, 4, 7, 14, 36, 37],
  [0, 3, 17, 18, 20, 22],
  [0, 24, 31],
  [1, 12, 29, 30],
  [1, 2, 4, 10],
  [1, 10],
  [2, 19],
  [2, 5, 30],
  [3, 9, 16, 18, 27],
  [3, 20, 21, 27, 30],
  [4, 7, 20, 23, 28],
  [5, 24],
  [5, 6, 21, 25, 35],
  [6, 33, 38],
  [6, 11, 22, 24, 25, 26, 28, 34, 38],
  [7, 14, 15],
  [8, 11, 19, 26, 28, 37],
  [8, 16, 23],
  [8, 25, 27, 32, 35],
  [9, 18, 29, 37],
  [9, 16],
  [10, 19],
  [11, 15],
  [12, 14, 29],
  [12, 21],
  [13, 15, 33, 36],
  [13, 32, 35, 36],
  [13, 34],
  [17, 22, 33],
  [17, 26, 32],
  [23, 31, 38],
  [31, 34]]

def deletionColor : Array ℕ := #[4014483970, 2932657392, 2934754448, 1863076608, 2932657280, 324141614, 315757062, 2938915864,
    586601756, 2472151552, 2932657360, 1426598400, 1439214080, 1732780678, 1430825472, 1430792704,
    2471102976, 884458964, 2471627304, 2934754512, 1422434432, 1422436864, 1128802816, 2470971904,
    324143662, 1862814208, 1107843584, 1863076352, 783761798, 1439214120, 585946132, 4014482054,
    1644714496, 1397238272, 1866998406, 1422438912, 1355330048, 1689122004, 1397230080]
def splitColor : Array (Array ℕ) := #[
  #[0, 2471627306, 2932657280, 2932657280, 2938915864, 2938915864, 2920041600, 2920041600,
    1430825472, 1430825472, 1430825472, 1430825472, 2938915864, 2938915864, 2920041600, 2920041600,
    1355330048, 1355330048, 1355330048, 1355330048, 45569492, 2327272728, 571233412, 2327272728,
    1363716608, 1363716608, 1363716608, 1363716608, 280483284, 2471627306, 571233412, 2471627306,
    1689122004, 4014483970, 2932657280, 2932657280, 774718676, 2922204368, 2920041600, 2920041600,
    1430825472, 1430825472, 1430825472, 1430825472, 774718676, 2922204368, 2920041600, 2920041600,
    1355330048, 1355330048, 1355330048, 1355330048, 36525268, 2327272728, 571233412, 2327272728,
    1363716608, 1363716608, 1363716608, 1363716608, 36525268, 2436051482, 571233412, 0],
  #[0, 571233413, 1863076608, 1863076612, 884458964, 884458964, 1963739904, 1963739908,
    2471627304, 1688597716, 2471627304, 280221189, 2471627304, 883279060, 2471627304, 884463380,
    1422434432, 1422434436, 1863076608, 1863076612, 1422434432, 1422434436, 1959567744, 1959567748,
    1421910144, 1421910148, 2471627304, 280483205, 1421910144, 1421910148, 2471627304, 884458964,
    1128802816, 1112027652, 1128802816, 1112027652, 4014483968, 571233413, 4014483968, 1863076612,
    1119891968, 1119891972, 1119891968, 1119891972, 4014483968, 1688597716, 4014483968, 2427696641,
    1128802816, 1112027652, 1128802816, 1112027652, 4014483968, 1690869892, 4014483968, 1691132292,
    1119887488, 1119891972, 1128278568, 1119891972, 4005568640, 1690345604, 2471627304, 0],
  #[0, 4014483970, 2852934785, 4014482050, 280485145, 1707125290, 571233409, 0],
  #[0, 2932657392, 1439214080, 1439214112, 324141702, 324141734, 324141702, 324141734,
    2852936705, 2852936737, 1439214080, 1439214112, 2852936705, 2852936737, 2436051459, 0],
  #[0, 2436051467, 2433954411, 2436051467, 2932657280, 2932657280, 2932657344, 2932657344,
    2436051499, 2436051467, 2436051499, 2436051467, 2934754432, 2934754432, 2932657376, 0],
  #[0, 2436051467, 2932657360, 0],
  #[0, 2934754448, 2433954347, 0],
  #[0, 2433954411, 324141614, 324141614, 2852936705, 2852936705, 787268628, 0],
  #[0, 1690345606, 2472151552, 2419786881, 2471102976, 2418738305, 2471102976, 2418738305,
    2471627304, 1688597716, 2472151552, 1689646292, 2471102976, 1688597716, 2471102976, 2494792912,
    1863076352, 1690607750, 1863076352, 1691656326, 1863076352, 1690607750, 1863076352, 1691132038,
    1652840960, 1688597716, 1653889536, 1689646292, 1652840960, 1688597716, 1863076352, 0],
  #[0, 1846296710, 1846296708, 1422434432, 2869713961, 2869713961, 1863073924, 1863073924,
    2494793168, 1690345606, 1846296964, 1422434432, 2511572248, 1707122862, 1863074180, 353566958,
    585946132, 1689056276, 1846298624, 1422436352, 2867649552, 1689058320, 1863075840, 1863075840,
    585946388, 1690345606, 1846298880, 1422436352, 2867649808, 2427696131, 1863076096, 0],
  #[0, 2436051483, 1363716609, 1363716609, 1422434432, 1865173016, 1422434432, 1363716609,
    2470971904, 2473069072, 2470971905, 2470971905, 2470971904, 2473069072, 2496168064, 2470971905,
    792152350, 582439702, 1689776902, 1689776918, 1863075880, 783761876, 1858914432, 1689776596,
    582439686, 582439702, 2427695619, 2436041243, 2936817704, 45568468, 2932656256, 0],
  #[0, 324141614, 2852934785, 0],
  #[0, 324141614, 1695312937, 2941395502, 1422436864, 1422434816, 1422436864, 1422434816,
    1862814208, 1862814208, 1862814208, 1862814208, 1846036992, 1846036992, 1846036992, 1846036992,
    2869709865, 324141614, 2869709865, 2869709865, 2465697048, 315752966, 2427956505, 2427954457,
    2869709865, 324141614, 2869709865, 2869709865, 315753094, 315752966, 2852932737, 0],
  #[0, 315757062, 2903264297, 2897730840, 1397230080, 1397230080, 1695304745, 0],
  #[0, 315757062, 1426598400, 1342714369, 1128802816, 1112027648, 1124608512, 1107833344,
    324143662, 324143662, 1426598400, 2937195054, 1128802816, 2941389358, 1124608512, 2937195054,
    2427958553, 315757062, 1342714369, 1342714369, 1112027648, 1112027648, 1107833344, 1107833344,
    2427960601, 315757062, 1342716417, 1342716417, 1112029696, 1112029696, 1107835392, 1107835392,
    3040283931, 3040283931, 1695033859, 3040283931, 4014483968, 2935459096, 1695033856, 2931229062,
    1707125294, 902990382, 1695033862, 890374702, 4014483968, 2941389358, 1695033856, 2937195054,
    3040283931, 3040283931, 3040283931, 3040283931, 2763500824, 2935459096, 2763500824, 2931229062,
    892799262, 892799262, 892799262, 892799262, 2763500824, 2935459096, 2763500824, 2939619614,
    2470972929, 2470972929, 1426598400, 2433224193, 1128802816, 2202537473, 1124608512, 2198343169,
    2470972929, 2470972929, 1426598400, 2433224193, 1128802816, 2202537473, 1124608512, 2198343169,
    2420684289, 2420676097, 1342714369, 1342714369, 2773265449, 1112027648, 2769038377, 1107833344,
    2420686337, 2420678145, 1342716417, 1342716417, 2773265449, 1112029696, 2769038377, 1107835392,
    3040283931, 3040283931, 1695033859, 3040283931, 4014483968, 2935459096, 1695033856, 0,
    1707125294, 902990382, 1695033862, 890374702, 4014483968, 2941389358, 1695033856, 2937195054,
    3040283931, 3040283931, 3040283931, 3040283931, 2763500824, 2935459096, 2763500824, 2763502872,
    884444446, 884444446, 884444446, 884444446, 2773265449, 2935459096, 2769038377, 2763504920,
    1866998406, 315757062, 1426598400, 1342714369, 1128802816, 1112027648, 1124608512, 1107833344,
    1867000326, 324143662, 1426598400, 789711406, 1128802816, 793905710, 1124608512, 789711406,
    280474911, 315757062, 1342714369, 1342714369, 1112027648, 1112027648, 1107833344, 1107833344,
    280474911, 315757062, 1342716417, 1342716417, 1112029696, 1112029696, 1107835392, 1107835392,
    3174501659, 3174501659, 1695033859, 3174501659, 1867000320, 2935459096, 1695033856, 783745414,
    1867000326, 902990382, 1695033862, 890374702, 1867000320, 793905710, 1695033856, 789711406,
    3174501659, 3174501659, 3174501659, 3174501659, 2897718552, 2935459096, 2897718552, 783745414,
    892799262, 892799262, 892799262, 892799262, 2897718552, 2935459096, 2897718552, 792135966,
    2605190657, 2638777857, 1426598400, 2634550785, 1128802816, 2638777857, 1124608512, 2634550785,
    2605190657, 2638777857, 1426598400, 2634550785, 1128802816, 2638777857, 1124608512, 2634550785,
    1346942465, 1346942465, 1342714369, 1342714369, 2907483177, 1112027648, 2903256105, 1107833344,
    1346944513, 1346944513, 1342716417, 1342716417, 2907483177, 1112029696, 2903256105, 1107835392,
    3174501659, 3174501659, 1695033859, 3174501659, 1867000320, 2935459096, 1695033856, 0,
    1867000326, 902990382, 1695033862, 890374702, 1867000320, 793905710, 1695033856, 789711406,
    3174501659, 3174501659, 3174501659, 3174501659, 2897718552, 2935459096, 2897718552, 2897720600,
    884444446, 884444446, 884444446, 884444446, 2907483177, 2935459096, 2903256105, 2897722648,
    1397230080, 1397230080, 1426590208, 1426590208, 1128794624, 1128794624, 1124600320, 1124600320,
    1397230080, 1397230080, 1426590208, 1426590208, 1128794624, 1128794624, 1124600320, 1124600320,
    1345139841, 1380454912, 1342714369, 1376260608, 1112027648, 1112019456, 1107833344, 1107825152,
    0, 1380456960, 1342716417, 1376262656, 1112029696, 1112021504, 1107835392, 1107827200,
    3040283931, 3040283931, 1963461123, 1963461123, 4014475776, 4014475776, 1695033856, 4010281472,
    1975552558, 1975552558, 1963461126, 1963461126, 4014475776, 4014475776, 1695033856, 4010281472,
    3040283931, 3040283931, 3040283931, 3040283931, 2935459096, 2935459096, 1697459225, 2931229062,
    892799262, 892799262, 892799262, 892799262, 2935459096, 2935459096, 1698113822, 2939619614,
    1397230080, 1397230080, 1426590208, 1426590208, 1128794624, 1128794624, 1124600320, 1124600320,
    1397230080, 1397230080, 1426590208, 1426590208, 1128794624, 1128794624, 1124600320, 1124600320,
    1346942465, 1380454912, 1342714369, 1376260608, 1699523625, 1112019456, 1695296553, 1107825152,
    1346944513, 1380456960, 1342716417, 1376262656, 1699523625, 1112021504, 1695296553, 1107827200,
    3040283931, 3040283931, 1963461123, 1963461123, 4014475776, 4014475776, 1695033856, 4010281472,
    1975552558, 1975552558, 1963461126, 1963461126, 4014475776, 4014475776, 1695033856, 4010281472,
    3040283931, 3040283931, 3040283931, 3040283931, 2935459096, 2935459096, 1695296553, 2427950361,
    884444446, 884444446, 884444446, 884444446, 1699523625, 2935459096, 1695296553, 2427952409,
    1397230080, 1397230080, 1426590208, 1426590208, 1128794624, 1128794624, 1124600320, 1124600320,
    1397230080, 1397230080, 1426590208, 1426590208, 1128794624, 1128794624, 1124600320, 1124600320,
    1345139841, 1380454912, 1342714369, 1376260608, 1112027648, 1112019456, 1107833344, 1107825152,
    0, 1380456960, 1342716417, 1376262656, 1112029696, 1112021504, 1107835392, 1107827200,
    3174501659, 3174501659, 1963461123, 1963461123, 1866992128, 1866992128, 1695033856, 1862797824,
    1866992134, 1866992134, 1963461126, 1963461126, 1866992128, 1866992128, 1695033856, 1862797824,
    3174501659, 3174501659, 3174501659, 3174501659, 2935459096, 2935459096, 1697459225, 783745414,
    892799262, 892799262, 892799262, 892799262, 2935459096, 2935459096, 1698113822, 792135966,
    1397230080, 1397230080, 1426590208, 1426590208, 1128794624, 1128794624, 1124600320, 1124600320,
    1397230080, 1397230080, 1426590208, 1426590208, 1128794624, 1128794624, 1124600320, 1124600320,
    1346942465, 1380454912, 1342714369, 1376260608, 1699523625, 1112019456, 1695296553, 1107825152,
    1346944513, 1380456960, 1342716417, 1376262656, 1699523625, 1112021504, 1695296553, 1107827200,
    3174501659, 3174501659, 1963461123, 1963461123, 1866992128, 1866992128, 1695033856, 1862797824,
    1866992134, 1866992134, 1963461126, 1963461126, 1866992128, 1866992128, 1695033856, 1862797824,
    3174501659, 3174501659, 3174501659, 3174501659, 2935459096, 2935459096, 1695296553, 2852918401,
    884444446, 884444446, 884444446, 884444446, 1699523625, 2935459096, 1695296553, 0],
  #[0, 2938915864, 2327272729, 45569492, 1430792704, 1430792704, 1363683841, 0],
  #[0, 886473094, 1426598400, 882246022, 2934754512, 2934754512, 1428695552, 1689056468,
    1107843584, 789989678, 1426598400, 789989678, 2934754512, 2934754512, 1428695552, 1689056468,
    2470972929, 886473094, 1426598400, 882246022, 2473070081, 787268820, 1428695552, 1689056468,
    2470972929, 49730844, 1426598400, 0, 2473070081, 787268820, 1428695552, 1689056468,
    2471627307, 886473094, 1359489537, 882246022, 0, 888570246, 1361586689, 884343174,
    1342724609, 2471627307, 1359489537, 2433888811, 1344821761, 2935409944, 1361586689, 792086814,
    2470972929, 2471627307, 1359489537, 2769431083, 2473070081, 3044445467, 1361586689, 3040218395,
    2470972929, 2471627307, 1359489537, 2433878571, 2473070081, 49731028, 1361586689, 0],
  #[0, 1361652225, 1691656582, 1689646548, 2470971904, 2470971904, 886342022, 0],
  #[0, 1361652225, 1862814208, 1862814208, 315752838, 2494795032, 315752838, 2494795032,
    1656762886, 1656762886, 1665671814, 1665671814, 584200966, 2465434904, 584188294, 2869447721,
    1422438912, 1422438912, 1862814208, 1862814208, 2933011206, 2494795032, 617783686, 2494795032,
    1656762886, 1690350086, 1862814208, 1862814208, 584200966, 2427696409, 886210950, 0],
  #[0, 1688597972, 2471627304, 1438689832, 324141702, 1688597972, 2471627264, 1688597716,
    2471627307, 1688532252, 2471627304, 1438689832, 324141702, 1690608006, 2471627264, 0],
  #[0, 1688597972, 2471102976, 0],
  #[0, 2932657360, 2433954347, 0],
  #[0, 1426598400, 2931281176, 0],
  #[0, 2852936745, 1430825472, 1430825512, 324141702, 2419274243, 1430825472, 0],
  #[0, 2852936745, 1422436864, 0],
  #[0, 2562186521, 1363683841, 1363683841, 548918663, 2293751065, 1699226246, 2886487169,
    280179206, 280179206, 1363683840, 1363683840, 12047828, 12047828, 1699226246, 0],
  #[0, 2562186521, 1611168257, 1611168257, 2418869377, 2418869377, 1665671814, 2852932737,
    280179206, 280179206, 1611168256, 1611168256, 280428934, 280428934, 1665671814, 0],
  #[0, 1732780678, 2427968793, 0],
  #[0, 1119891974, 1128802816, 1128802816, 616023508, 616023510, 616023508, 0],
  #[0, 1119891974, 1107843584, 1107843584, 2495055312, 347537798, 347588052, 0],
  #[0, 2470971904, 280485145, 323488256, 616035796, 2940740230, 616035796, 0],
  #[0, 280485145, 1866998406, 0]]

def exceptionalData : Array (Fin 32 × ℕ) := #[(14,103), (14,231), (14,280), (14,408), (16,27), (16,36)]
def exceptional (t : Fin 6) : Fin 32 × ℕ := exceptionalData.getD t.val (0,0)
def literal (r : Fin 39) (p : Fin 3) := literalData.getD (3*r.val+p.val) 0
def vertex (r : Fin 39) (p : Fin 3) := literal r p / 2
def sign (r : Fin 39) (p : Fin 3) := literal r p % 2 == 1
def incidences (v : Fin 32) := incidenceData.getD v.val []
def slot (v : Fin 32) (r : Fin 39) := (incidences v).idxOf r
abbrev mixed (r : Fin 39) (b : Fin 3 → Bool) : Prop :=
  (b 0 != sign r 0) ≠ (b 1 != sign r 1) ∨ (b 1 != sign r 1) ≠ (b 2 != sign r 2)

def deletedAt (d : Fin 39) (w : ℕ) := (deletionColor.getD d.val 0).testBit w
def colorAt (v : Fin 32) (k : ℕ) := (splitColor.getD v.val #[]).getD k 0
def splitEval (v : Fin 32) (pick : Fin 39 → Bool) (a : ℕ → Bool)
    (r : Fin 39) (p : Fin 3) : Bool :=
  if vertex r p = v.val then pick r else a (vertex r p)

theorem rowLength : ∀ r : Fin 39, (original.getD r.val []).length = 3 := by decide

set_option maxRecDepth 8192 in
theorem rowLiteral : ∀ (r : Fin 39) (p : Fin 3),
    (original.getD r.val []).getD p.val 0 = literal r p := by decide

set_option maxRecDepth 8192 in
theorem vertexBound : ∀ (r : Fin 39) (p : Fin 3), vertex r p < 32 := by decide

set_option maxRecDepth 8192 in
theorem rowDistinct : ∀ (r : Fin 39) (p q : Fin 3), vertex r p = vertex r q → p = q := by decide

set_option maxRecDepth 8192 in
theorem occurs : ∀ (r : Fin 39) (p : Fin 3),
    r ∈ incidences ⟨vertex r p, vertexBound r p⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem deletionCheck : ∀ (d r : Fin 39), r ≠ d → mixed r (fun p => deletedAt d (vertex r p)) := by
  decide +kernel

def SplitCheck (v : Fin 32) : Prop :=
  ∀ k : Fin (2^(incidences v).length), k.val ≠ 0 → k.val ≠ 2^(incidences v).length-1 →
    (∀ t : Fin 6, exceptional t ≠ (v,k.val)) →
    ∀ r : Fin 39, mixed r (splitEval v (fun d => k.val.testBit (slot v d)) (colorAt v k.val).testBit r)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem splitCheck : ∀ v, SplitCheck v := by
  unfold SplitCheck
  decide +kernel

def mask (v : Fin 32) (pick : Fin 39 → Bool) :=
  (BitVec.ofBoolListLE ((incidences v).map pick)).toNat

theorem maskBound (v : Fin 32) (pick : Fin 39 → Bool) : mask v pick < 2^(incidences v).length := by
  simpa only [mask,List.length_map] using (BitVec.ofBoolListLE ((incidences v).map pick)).isLt

theorem maskBit (v : Fin 32) (pick : Fin 39 → Bool) (r : Fin 39) (hr : r ∈ incidences v) :
    (mask v pick).testBit (slot v r) = pick r := by
  have h := List.idxOf_lt_length_of_mem hr
  rw [mask, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ (by simpa [slot] using h)]
  simp only [slot, List.getElem_map, List.getElem_idxOf]

theorem splitColoring (v : Fin 32) (pick : Fin 39 → Bool)
    (nz : mask v pick ≠ 0) (nf : mask v pick ≠ 2^(incidences v).length-1)
    (regular : ∀ t : Fin 6, exceptional t ≠ (v,mask v pick)) :
    ∃ a : ℕ → Bool, ∀ r : Fin 39, mixed r (splitEval v pick a r) := by
  let k := mask v pick
  let a := (colorAt v k).testBit
  refine ⟨a, fun r => ?_⟩
  have eq : splitEval v (fun d => k.testBit (slot v d)) a r = splitEval v pick a r := by
    funext p
    by_cases hv : vertex r p = v.val
    · have eqv : (⟨vertex r p, vertexBound r p⟩ : Fin 32) = v := Fin.ext hv
      have hr := occurs r p
      rw [eqv] at hr
      simp [splitEval,hv,k,maskBit v pick r hr]
    · simp [splitEval,hv]
  exact eq ▸ splitCheck v ⟨k,maskBound v pick⟩ nz nf regular r

theorem noLift {m : ℕ} (cap : m ≤ 39) (row : Fin m → Fin 39)
    (u : Fin m → Fin 3 → Fin m) (proj : Fin m → ℕ)
    (used : ∀ j, ∃ c p, u c p = j)
    (lands : ∀ c p, proj (u c p) = vertex (row c) p)
    (bad : ∀ B : Fin m → Bool, ¬ ∀ c, mixed (row c) (fun p => B (u c p))) : False := by
  classical
  have surj : Function.Surjective row := by
    intro d
    by_contra missing
    apply bad (fun j => deletedAt d (proj j))
    intro c
    have ne : row c ≠ d := fun h => missing ⟨c,h⟩
    simpa only [lands] using deletionCheck d (row c) ne
  have card := Fintype.card_le_of_surjective row surj
  simp only [Fintype.card_fin] at card
  have eqCard : m = 39 := le_antisymm cap card
  let e := Equiv.ofBijective row ((Fintype.bijective_iff_surjective_and_card row).2
    ⟨surj, by simpa only [Fintype.card_fin] using eqCard⟩)
  have bound (j : Fin m) : proj j < 32 := by
    obtain ⟨c,p,h⟩ := used j
    rw [←h,lands]
    exact vertexBound _ _
  let image (j : Fin m) : Fin 32 := ⟨proj j,bound j⟩
  let pick (j : Fin m) (r : Fin 39) := decide (∃ p : Fin 3, u (e.symm r) p = j)
  have selected (j c : Fin m) (p : Fin 3) (hv : vertex (row c) p = (image j).val) :
      pick j (row c) = decide (u c p = j) := by
    have back : e.symm (row c) = c := e.symm_apply_apply c
    simp only [pick,back,decide_eq_decide]
    constructor
    · rintro ⟨q,hq⟩
      have qp : q = p := rowDistinct (row c) q p (by rw [←lands c q,hq]; exact hv.symm)
      exact qp ▸ hq
    · exact fun hj => ⟨p,hj⟩
  have mem (v : Fin 32) (c : Fin m) (p : Fin 3) (hv : vertex (row c) p = v.val) :
      row c ∈ incidences v := by
    have he : (⟨vertex (row c) p,vertexBound _ _⟩ : Fin 32) = v := Fin.ext hv
    rw [←he]
    exact occurs _ _
  let signature (j : Fin m) := (image j, mask (image j) (pick j))
  have unique : Function.Injective signature := by
    intro j k equal
    have same : image j = image k := congrArg Prod.fst equal
    have bits : mask (image j) (pick j) = mask (image k) (pick k) := congrArg Prod.snd equal
    obtain ⟨c,p,hj⟩ := used j
    have vj : vertex (row c) p = (image j).val := by rw [←lands,hj]
    have vk : vertex (row c) p = (image k).val := vj.trans (congrArg Fin.val same)
    have a := maskBit (image j) (pick j) (row c) (mem _ c p vj)
    have b := maskBit (image k) (pick k) (row c) (mem _ c p vk)
    rw [bits,same,b] at a
    simpa [selected j c p vj,selected k c p vk,hj] using a
  let code : Fin 32 ⊕ Fin 6 → Fin 32 × ℕ :=
    Sum.elim (fun v => (v,2^(incidences v).length-1)) exceptional
  have covers (j : Fin m) : ∃ t, code t = signature j := by
    let v := image j
    let k := mask v (pick j)
    by_cases full : k = 2^(incidences v).length-1
    · exact ⟨Sum.inl v,Prod.ext rfl full.symm⟩
    by_cases listed : ∃ t : Fin 6, exceptional t = (v,k)
    · obtain ⟨t,ht⟩ := listed
      exact ⟨Sum.inr t,ht⟩
    exfalso
    obtain ⟨c₀,p₀,h₀⟩ := used j
    have hv₀ : vertex (row c₀) p₀ = v.val := by rw [←lands,h₀]
    have nz : k ≠ 0 := by
      intro z
      have h : k.testBit (slot v (row c₀)) = pick j (row c₀) :=
        maskBit v (pick j) _ (mem v c₀ p₀ hv₀)
      simp [z,selected j c₀ p₀ hv₀,h₀] at h
    obtain ⟨a,ha⟩ := splitColoring v (pick j) nz full (fun t he => listed ⟨t,he⟩)
    let B (x : Fin m) := if proj x = v.val then decide (x = j) else a (proj x)
    apply bad B
    intro c
    have evalEq : (fun p => B (u c p)) = splitEval v (pick j) a (row c) := by
      funext p
      by_cases hv : vertex (row c) p = v.val
      · simp only [B,splitEval,lands,ite_eq_left hv,selected j c p hv]
      · simp only [B,splitEval,lands,ite_eq_right hv]
    rw [evalEq]
    exact ha _
  choose tag htag using covers
  have inj : Function.Injective tag := fun j k eq => unique
    ((htag j).symm.trans ((congrArg code eq).trans (htag k)))
  have small := Fintype.card_le_of_injective tag inj
  simp only [Fintype.card_fin,Fintype.card_sum] at small
  omega

def img (f : ℕ → ℕ) (l : ℕ) := 2 * (f (l/2)/2) + (f (l/2)%2 + l%2)%2

def nae (C : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (C.getD c []).length ∧ ∃ q : ℕ, q < (C.getD c []).length ∧
    (A ((C.getD c []).getD p 0 / 2) != ((C.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((C.getD c []).getD q 0 / 2) != ((C.getD c []).getD q 0 % 2 == 1))

theorem imageVertex {a l t : ℕ} (h : 2*(a/2)+(a%2+l%2)%2 = t) : a/2 = t/2 := by omega

theorem imageSign {a l t : ℕ} (h : 2*(a/2)+(a%2+l%2)%2 = t) (b : Bool) :
    ((b != (a%2 == 1)) != (l%2 == 1)) = (b != (t%2 == 1)) := by
  have parity : t%2 = (a%2+l%2)%2 := by omega
  rw [parity]
  rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with ha|ha <;>
    rcases (show l%2 = 0 ∨ l%2 = 1 by omega) with hl|hl <;>
    cases b <;> simp [ha,hl]

theorem noCandidate (C : List (List ℕ)) (f : ℕ → ℕ) (cap : C.length ≤ 39)
    (square : (∀ c < C.length, ∀ p < (C.getD c []).length,
        (C.getD c []).getD p 0 / 2 < C.length) ∧
      (∀ j < C.length, ∃ c < C.length, ∃ p < (C.getD c []).length,
        (C.getD c []).getD p 0 / 2 = j))
    (bad : ¬ ∃ A : ℕ → Bool, ∀ c < C.length, nae C A c)
    (maps : ∀ c < C.length, ∃ d < original.length,
        (C.getD c []).map (img f) = original.getD d []) : False := by
  classical
  have chooseRow (c : Fin C.length) : ∃ r : Fin 39,
      (C.getD c.val []).map (img f) = original.getD r.val [] := by
    obtain ⟨d,hd,h⟩ := maps c.val c.isLt
    exact ⟨⟨d,hd⟩,h⟩
  choose row hrow using chooseRow
  have len (c : Fin C.length) : (C.getD c.val []).length = 3 := by
    simpa only [List.length_map,rowLength] using congrArg List.length (hrow c)
  have pos (c : Fin C.length) (p : Fin 3) : p.val < (C.getD c.val []).length := by
    rw [len]
    exact p.isLt
  let lit (c : Fin C.length) (p : Fin 3) := (C.getD c.val []).getD p.val 0
  let u (c : Fin C.length) (p : Fin 3) : Fin C.length :=
    ⟨lit c p/2,square.1 c.val c.isLt p.val (pos c p)⟩
  let proj (j : Fin C.length) := f j.val/2
  have word (c : Fin C.length) (p : Fin 3) : img f (lit c p) = literal (row c) p := by
    have h := congrArg (fun xs : List ℕ => xs.getD p.val 0) (hrow c)
    change ((C.getD c.val []).map (img f)).getD p.val 0 = (original.getD (row c).val []).getD p.val 0 at h
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using pos c p),List.getElem_map] at h
    change img f ((C.getD c.val []).getD p.val 0) = _
    rw [List.getD_eq_getElem _ _ (pos c p)]
    exact h.trans (rowLiteral (row c) p)
  have used (j : Fin C.length) : ∃ c p, u c p = j := by
    obtain ⟨i,hi,t,ht,h⟩ := square.2 j.val j.isLt
    let c : Fin C.length := ⟨i,hi⟩
    have hlen : (C.getD i []).length = 3 := len c
    exact ⟨c,⟨t,by omega⟩,Fin.ext h⟩
  apply noLift cap row u proj used (fun c p => imageVertex (word c p))
  intro B colors
  apply bad
  let A (t : ℕ) := if ht : t < C.length then B ⟨t,ht⟩ != (f t%2 == 1) else false
  have value (c : Fin C.length) (p : Fin 3) :
      (A (lit c p/2) != (lit c p%2 == 1)) = (B (u c p) != sign (row c) p) := by
    have lt : lit c p/2 < C.length := (u c p).isLt
    simp only [A,dite_eq_left lt]
    exact imageSign (word c p) _
  refine ⟨A, fun i hi => ?_⟩
  let c : Fin C.length := ⟨i,hi⟩
  have pair (p q : Fin 3)
      (h : (B (u c p) != sign (row c) p) ≠ (B (u c q) != sign (row c) q)) : nae C A i := by
    refine ⟨p.val,pos c p,q.val,pos c q,?_⟩
    change (A (lit c p/2) != (lit c p%2 == 1)) ≠ (A (lit c q/2) != (lit c q%2 == 1))
    simpa only [value] using h
  exact (colors c).elim (pair 0 1) (pair 1 2)

end PEqualNP.Outside.L_lib_27756

theorem PEqualNP.Outside.L_lib_27756 : (¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 4], [6, 9, 11], [9, 12, 15], [17, 19, 2], [9, 1, 20], [14, 22, 24], [26, 25, 28], [1, 20, 31], [32, 35, 37], [39, 16, 41], [42, 10, 9], [28, 32, 44], [46, 48, 7], [51, 53, 54], [30, 1, 47], [31, 51, 44], [34, 17, 41], [56, 3, 58], [3, 39, 17], [33, 42, 12], [19, 21, 3], [25, 18, 49], [3, 57, 29], [21, 35, 61], [28, 23, 5], [36, 24, 29], [58, 32, 29], [37, 16, 19], [21, 32, 28], [47, 39, 7], [6, 14, 18], [63, 5, 61], [52, 36, 59], [26, 56, 50], [29, 63, 54], [24, 37, 52], [52, 0, 50], [38, 32, 1], [26, 28, 61]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 39)) := by
  intro claim
  obtain ⟨C,f,⟨square,bad,_,maps⟩,cap⟩ := claim PEqualNP.Outside.L_lib_27756.original rfl
  exact PEqualNP.Outside.L_lib_27756.noCandidate C f cap square bad maps
