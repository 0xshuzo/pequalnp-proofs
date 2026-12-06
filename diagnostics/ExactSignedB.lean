import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25906_aux

abbrev R := Fin 73
abbrev J := Fin 3
abbrev Port := R × J
def board : List (List ℕ) := [[0, 3, 5], [7, 9, 11], [13, 14, 0], [16, 18, 20], [22, 24, 27], [28, 30, 32], [0, 35, 10], [37, 38, 1], [27, 40, 38], [43, 45, 46], [29, 41, 18], [48, 18, 50], [44, 52, 15], [52, 31, 18], [53, 55, 57], [59, 6, 40], [47, 55, 60], [63, 65, 35], [61, 50, 67], [68, 70, 73], [33, 37, 72], [74, 16, 18], [57, 28, 53], [77, 42, 73], [77, 50, 78], [63, 13, 19], [56, 21, 34], [53, 70, 30], [11, 75, 79], [40, 53, 68], [43, 80, 14], [47, 31, 73], [82, 85, 45], [47, 87, 89], [91, 6, 0], [48, 27, 84], [36, 47, 45], [53, 92, 51], [94, 21, 51], [0, 4, 35], [59, 5, 17], [57, 5, 95], [19, 90, 75], [60, 45, 22], [11, 80, 23], [29, 96, 88], [86, 4, 48], [36, 56, 44], [32, 41, 95], [77, 75, 57], [18, 56, 61], [25, 2, 12], [67, 60, 99], [31, 39, 1], [25, 11, 73], [0, 40, 100], [91, 18, 100], [89, 99, 22], [53, 101, 82], [100, 77, 52], [94, 92, 1], [94, 69, 48], [80, 22, 41], [50, 0, 81], [60, 1, 37], [58, 21, 82], [26, 12, 96], [6, 90, 68], [56, 96, 9], [17, 37, 0], [46, 58, 30], [64, 28, 46], [7, 19, 5]]
def lit (i : Port) : ℕ := (board.getD i.1.val []).getD i.2.val 0
def var (i : Port) := lit i / 2
def signed (b : Bool) (i : Port) : Bool := b != (lit i%2==1)
def Triple (A : Port → Bool) := ∀ c : R, ∃ p q : J, A (c,p) ≠ A (c,q)
structure Link where
  a : Port
  b : Port
  mask : ℕ
  deriving Inhabited
def links : List Link := [
  ⟨(6, 0), (64, 1), 119861700244266⟩,
  ⟨(60, 2), (64, 1), 2014860829315866⟩,
  ⟨(63, 1), (64, 1), 1592931865645850⟩,
  ⟨(64, 1), (69, 2), 96200959142373⟩,
  ⟨(7, 2), (63, 1), 659450586660581⟩,
  ⟨(53, 2), (63, 1), 659450587184869⟩,
  ⟨(7, 2), (34, 2), 694248428468965⟩,
  ⟨(7, 2), (55, 0), 988204562306805⟩,
  ⟨(39, 0), (55, 0), 88532513247700⟩,
  ⟨(0, 1), (51, 1), 299913360505492⟩,
  ⟨(0, 2), (41, 1), 299913360505746⟩,
  ⟨(40, 1), (41, 1), 18421740779976⟩,
  ⟨(41, 1), (46, 1), 164079339383816⟩,
  ⟨(41, 1), (72, 2), 1072293726864695⟩,
  ⟨(39, 1), (72, 2), 915604713001431⟩,
  ⟨(1, 0), (15, 1), 2234048624674363⟩,
  ⟨(1, 0), (34, 1), 2020081810567730⟩,
  ⟨(1, 0), (72, 0), 2233360893035835⟩,
  ⟨(1, 1), (68, 2), 2234048624674363⟩,
  ⟨(1, 2), (44, 0), 2234048624674363⟩,
  ⟨(6, 2), (44, 0), 2234065267540787⟩,
  ⟨(44, 0), (54, 1), 1329048274963144⟩,
  ⟨(6, 2), (28, 0), 1118323489196851⟩,
  ⟨(2, 0), (25, 1), 1292180276587564⟩,
  ⟨(2, 0), (66, 1), 1329598030776872⟩,
  ⟨(51, 2), (66, 1), 1951886453179755⟩,
  ⟨(2, 1), (12, 2), 975012560567191⟩,
  ⟨(2, 1), (30, 2), 922201782908311⟩,
  ⟨(3, 0), (40, 2), 2234065267672883⟩,
  ⟨(3, 0), (69, 0), 958520026658615⟩,
  ⟨(21, 1), (69, 0), 966167058680789⟩,
  ⟨(3, 1), (10, 2), 923335654569783⟩,
  ⟨(3, 1), (72, 1), 1072875694118899⟩,
  ⟨(10, 2), (50, 0), 1398025996928741⟩,
  ⟨(25, 2), (72, 1), 924435165008851⟩,
  ⟨(13, 2), (50, 0), 800304056445925⟩,
  ⟨(21, 2), (56, 1), 1100868742089499⟩,
  ⟨(3, 2), (26, 1), 2234065267672883⟩,
  ⟨(3, 2), (38, 1), 2232855992391671⟩,
  ⟨(26, 1), (65, 1), 1335645344741898⟩,
  ⟨(4, 0), (43, 2), 1428012289544660⟩,
  ⟨(4, 0), (57, 2), 2096516567325655⟩,
  ⟨(4, 0), (62, 1), 966235778112471⟩,
  ⟨(43, 2), (44, 2), 1105262500871707⟩,
  ⟨(4, 1), (54, 0), 1428012289542612⟩,
  ⟨(51, 0), (54, 0), 299913360501396⟩,
  ⟨(4, 2), (8, 0), 1105262232413739⟩,
  ⟨(4, 2), (35, 1), 922751538718007⟩,
  ⟨(4, 2), (66, 0), 1951886453187883⟩,
  ⟨(5, 0), (45, 0), 513192979844565⟩,
  ⟨(10, 0), (22, 1), 17751990123732⟩,
  ⟨(5, 1), (70, 2), 513190832360917⟩,
  ⟨(13, 1), (31, 1), 1406425599497579⟩,
  ⟨(13, 1), (53, 0), 1557551384691992⟩,
  ⟨(27, 2), (53, 0), 202564252535496⟩,
  ⟨(5, 2), (20, 0), 513190832360917⟩,
  ⟨(20, 0), (48, 0), 1030385913070120⟩,
  ⟨(6, 1), (26, 2), 17734546013388⟩,
  ⟨(17, 2), (26, 2), 1292182423940140⟩,
  ⟨(26, 2), (39, 2), 915604713132503⟩,
  ⟨(7, 0), (36, 0), 694660745329639⟩,
  ⟨(7, 0), (47, 0), 131710787711975⟩,
  ⟨(7, 0), (69, 1), 1106922264039125⟩,
  ⟨(36, 0), (64, 2), 2014861366186522⟩,
  ⟨(20, 1), (64, 2), 1030385912873512⟩,
  ⟨(7, 1), (8, 2), 1423612359799066⟩,
  ⟨(7, 1), (53, 1), 1557551384691992⟩,
  ⟨(8, 1), (10, 1), 2156388898636328⟩,
  ⟨(8, 1), (15, 2), 1105262500857395⟩,
  ⟨(10, 1), (48, 1), 95376555867607⟩,
  ⟨(10, 1), (55, 1), 89366309421544⟩,
  ⟨(55, 1), (62, 2), 1969480781217115⟩,
  ⟨(29, 0), (62, 2), 1285564035574792⟩,
  ⟨(9, 0), (23, 1), 966304499731413⟩,
  ⟨(9, 0), (30, 0), 89367654738340⟩,
  ⟨(9, 1), (36, 2), 299982078134932⟩,
  ⟨(9, 1), (47, 2), 89367652641188⟩,
  ⟨(32, 2), (36, 2), 206962295646728⟩,
  ⟨(12, 0), (47, 2), 89230211590436⟩,
  ⟨(43, 1), (47, 2), 1593480817246760⟩,
  ⟨(9, 2), (16, 0), 959619535000339⟩,
  ⟨(9, 2), (31, 0), 1951819878839659⟩,
  ⟨(9, 2), (36, 1), 1143735581438986⟩,
  ⟨(16, 0), (71, 2), 1292178129103916⟩,
  ⟨(33, 0), (36, 1), 172879718984712⟩,
  ⟨(36, 1), (70, 0), 513190707023317⟩,
  ⟨(11, 0), (35, 0), 687449982315237⟩,
  ⟨(11, 0), (46, 2), 1184461562343978⟩,
  ⟨(11, 0), (61, 2), 353248287687204⟩,
  ⟨(11, 2), (37, 2), 687441392380645⟩,
  ⟨(11, 2), (63, 0), 353798026723876⟩,
  ⟨(24, 1), (37, 2), 978127166720795⟩,
  ⟨(37, 2), (38, 2), 159187146488202⟩,
  ⟨(12, 1), (22, 2), 1688606360130423⟩,
  ⟨(12, 1), (59, 2), 1101449972124471⟩,
  ⟨(13, 0), (22, 2), 1679496745797365⟩,
  ⟨(13, 0), (29, 1), 757827349982949⟩,
  ⟨(13, 0), (37, 0), 687441425936101⟩,
  ⟨(13, 0), (58, 0), 834784590769893⟩,
  ⟨(14, 0), (37, 0), 695447501994971⟩,
  ⟨(27, 0), (37, 0), 2049235561116983⟩,
  ⟨(14, 1), (16, 1), 695756739640283⟩,
  ⟨(14, 2), (41, 0), 695756739640267⟩,
  ⟨(22, 0), (41, 0), 572577748662666⟩,
  ⟨(41, 0), (47, 1), 1644622814303735⟩,
  ⟨(41, 0), (50, 1), 518139866465781⟩,
  ⟨(22, 0), (26, 0), 713332416953738⟩,
  ⟨(22, 0), (68, 0), 17751189010900⟩,
  ⟨(26, 0), (49, 2), 959888051374903⟩,
  ⟨(15, 0), (40, 0), 2233378609776179⟩,
  ⟨(15, 0), (65, 0), 916155005814005⟩,
  ⟨(16, 2), (50, 2), 695756605422555⟩,
  ⟨(43, 0), (50, 2), 976112212572947⟩,
  ⟨(50, 2), (64, 0), 236939521240549⟩,
  ⟨(18, 0), (43, 0), 1533575203836919⟩,
  ⟨(43, 0), (52, 1), 718233199782920⟩,
  ⟨(17, 0), (25, 0), 1292180276587564⟩,
  ⟨(17, 1), (71, 0), 1292178129103916⟩,
  ⟨(18, 2), (52, 0), 95377628755415⟩,
  ⟨(29, 2), (61, 1), 757827282874085⟩,
  ⟨(61, 1), (67, 2), 353228960334372⟩,
  ⟨(19, 1), (27, 1), 2049269920855351⟩,
  ⟨(19, 2), (20, 2), 1030385913135656⟩,
  ⟨(19, 2), (54, 2), 202461173353160⟩,
  ⟨(23, 2), (54, 2), 966304497634261⟩,
  ⟨(31, 2), (54, 2), 845271134407316⟩,
  ⟨(21, 0), (28, 1), 1118460928150299⟩,
  ⟨(21, 0), (49, 1), 966167058680789⟩,
  ⟨(42, 2), (49, 1), 299707202325140⟩,
  ⟨(23, 0), (49, 0), 966304497634261⟩,
  ⟨(49, 0), (59, 1), 1150899664483528⟩,
  ⟨(24, 2), (28, 2), 1118873245010715⟩,
  ⟨(30, 1), (44, 1), 88130704157092⟩,
  ⟨(30, 1), (62, 0), 685860313084903⟩,
  ⟨(30, 1), (63, 2), 1688606360130551⟩,
  ⟨(32, 0), (58, 2), 1417015290024218⟩,
  ⟨(32, 0), (65, 2), 918353492198901⟩,
  ⟨(32, 1), (35, 2), 832585500405477⟩,
  ⟨(33, 1), (46, 0), 1407145013573227⟩,
  ⟨(33, 2), (45, 2), 1407145013573227⟩,
  ⟨(33, 2), (57, 0), 155283246361608⟩,
  ⟨(34, 0), (42, 1), 299294885464724⟩,
  ⟨(34, 0), (56, 0), 2122900534904484⟩,
  ⟨(34, 0), (67, 1), 353228960334372⟩,
  ⟨(37, 1), (60, 1), 687441358827237⟩,
  ⟨(38, 0), (41, 2), 571976453302664⟩,
  ⟨(38, 0), (60, 0), 1048495877344027⟩,
  ⟨(38, 0), (61, 0), 2232855992390647⟩,
  ⟨(41, 2), (48, 2), 1362151388970455⟩,
  ⟨(45, 1), (66, 2), 1329598030776872⟩,
  ⟨(45, 1), (68, 1), 17822056032660⟩,
  ⟨(52, 2), (57, 1), 1593480821443112⟩,
  ⟨(55, 2), (56, 2), 1822148387223899⟩,
  ⟨(55, 2), (58, 1), 1960684430503653⟩,
  ⟨(55, 2), (59, 0), 2227349811858231⟩]
def link (i : Fin 155) := links.getD i.val default
def rawPaint (e : Link) (i : Port) : Option Bool :=
  if i=e.a then some false else if i=e.b then some true
  else if var i=var e.a then none else some (e.mask.testBit (var i))
def paint (e : Link) (i : Port) : Option Bool := (rawPaint e i).map (fun b=>signed b i)
def del : List ℕ := [299913360505494, 17751189010884, 1329598030776936, 88214976170188, 1428012289546708, 1738608981324330, 17734546144460, 1293279786764744, 1423612359799066, 89367656835492, 853773816756506, 1564349831370010, 89230215784740, 1416727460090138, 1556043074044964, 17839235901836, 1556043208262692, 1292182424071212, 2156422184929832, 202529892829896, 1030385913135656, 1285632755004458, 17822857145364, 1285495316050986, 1132926568674532, 1292180276587564, 713332416953738, 202564252568264, 1133476324488420, 1493972530811162, 89230215784868, 845339853884052, 1419214313279770, 844654800112020, 1336194563681056, 1423612359790874, 89363370256804, 1564358454858010, 713332416952714, 1336195100683816, 18421740779980, 572577748662666, 299294885464724, 1419214317474202, 1146537581267432, 299297032735124, 853450893134228, 89230211590436, 1030385913070120, 1285770193957930, 1451910204805658, 299913360505492, 2156430774864424, 1557551384691992, 1428012289542612, 290428725285914, 2122900534904484, 1593480821443112, 1417015290024218, 1150349908669640, 1634727199035674, 1493989710680346, 1567039012228120, 564292965182472, 2156423258669608, 1335645344741898, 1329598030776872, 353228960334372, 17751189010900, 1293279787026888, 1738608980832810, 1292178129103916, 1179506086820556]
def routeData : List (Option (Fin 155 × Bool)) := [
none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some (20, false), none, none, some (4, false), some (46, true), none, some (65, true), none, none, none, none, some (67, true), some (31, true), none, none, none, some (78, false), none, some (26, true), some (95, false), none, some (35, false), some (99, false), none, none, none, some (15, true), some (68, true), some (80, true), some (101, true), none, none, none, some (58, false), some (114, false), none, none, none, none, none, some (55, true), some (64, false), some (122, true), none, some (30, false), none, some (103, false), some (50, true), some (93, true), none, some (73, true), some (124, false), none, some (91, false), none, some (116, true), some (23, true), some (34, false), some (106, true), some (37, true), some (57, true), some (100, false), some (121, true), some (54, false), some (22, true), some (126, true), some (131, true), some (72, false), some (96, true), none, some (74, true), none, some (27, true), some (81, true), some (52, true), some (125, false), none, none, some (77, false), some (84, false), none, none, none, some (16, true), some (6, true), some (86, true), some (47, true), some (137, true), some (60, true), some (82, true), some (75, true), some (97, true), none, some (89, true), none, some (38, true), some (92, true), some (8, false), some (14, false), some (59, true), some (109, true), some (11, false), some (28, true), some (102, true), some (10, true), some (145, true), none, some (141, true), some (128, false), some (112, false), some (79, false), some (40, true), some (19, true), some (132, true), some (43, true), some (49, true), none, some (139, true), some (138, true), some (12, true), some (87, true), some (61, true), some (104, true), some (76, true), some (56, true), some (69, true), some (148, true), some (129, true), some (127, true), some (108, true), some (33, true), some (105, true), some (111, true), some (45, false), some (9, true), some (25, false), some (118, true), some (115, true), none, some (53, true), some (66, true), some (5, false), some (44, true), some (21, true), some (123, true), some (7, true), some (70, true), none, some (142, true), some (36, true), some (152, true), some (140, true), some (151, true), some (41, true), some (98, true), some (153, true), some (135, true), some (154, true), some (130, true), some (94, true), some (146, true), some (144, true), some (1, false), some (147, true), some (119, true), some (88, true), some (133, true), some (42, true), some (71, true), some (90, true), some (2, false), some (134, true), some (113, true), some (0, true), some (63, true), some (110, true), some (39, true), some (136, true), some (48, true), some (24, true), some (149, true), none, some (143, true), some (120, true), some (107, true), some (150, true), some (18, true), some (29, true), some (62, true), some (3, true), some (85, true), none, some (51, true), some (117, true), none, some (83, true), some (17, true), some (32, true), some (13, true)]
def route (i : Port) := routeData.getD (i.1.val*3+i.2.val) none
def up (i : Port) : Port :=
  match route i with
  | none => i
  | some (l,b) => if b then (link l).a else (link l).b
def rootData : List Port := [(0, 0), (2, 2), (6, 0), (0, 1), (0, 2), (1, 0), (67, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0), (3, 1), (11, 1), (21, 2), (42, 0), (3, 2), (4, 0), (4, 1), (4, 2), (5, 0), (10, 0), (71, 1), (5, 1), (13, 1), (5, 2), (6, 1), (7, 0), (7, 1), (8, 1), (9, 0), (9, 1), (9, 2), (11, 0), (11, 2), (18, 1), (12, 1), (14, 1), (14, 2), (15, 0), (70, 1), (16, 2), (17, 0), (17, 1), (18, 2), (19, 0), (29, 2), (19, 1), (19, 2), (21, 0), (23, 0), (24, 0), (24, 2), (30, 1), (32, 0), (32, 1), (33, 1), (33, 2), (34, 0), (37, 1), (38, 0), (45, 1), (52, 2), (55, 2)]
def repData : List (Fin 64) := [0, 3, 4, 5, 7, 8, 9, 10, 1, 11, 12, 16, 17, 18, 19, 20, 23, 25, 2, 26, 8, 27, 28, 2, 19, 29, 28, 30, 31, 32, 21, 29, 12, 33, 13, 34, 31, 36, 10, 36, 24, 12, 36, 37, 38, 39, 5, 29, 32, 37, 41, 42, 43, 26, 41, 35, 44, 45, 47, 48, 25, 27, 48, 49, 11, 14, 38, 21, 36, 50, 30, 48, 51, 34, 52, 42, 9, 12, 38, 16, 26, 36, 47, 24, 8, 49, 52, 29, 36, 46, 30, 53, 10, 32, 24, 48, 54, 55, 31, 32, 56, 57, 58, 5, 2, 33, 19, 55, 27, 32, 31, 36, 59, 34, 60, 16, 34, 2, 4, 26, 39, 4, 11, 38, 4, 60, 15, 58, 49, 41, 31, 17, 8, 53, 17, 20, 61, 57, 56, 4, 33, 27, 38, 31, 25, 29, 60, 50, 49, 38, 12, 38, 41, 18, 3, 9, 44, 41, 62, 24, 28, 2, 18, 8, 48, 2, 29, 63, 58, 14, 63, 57, 62, 17, 36, 63, 54, 63, 50, 36, 60, 59, 2, 60, 46, 33, 53, 17, 29, 34, 2, 53, 41, 2, 27, 39, 16, 54, 19, 9, 61, 6, 58, 46, 38, 61, 7, 11, 27, 2, 32, 40, 23, 43, 22, 32, 5, 12, 4]
def rep (i : Port) := repData.getD (i.1.val*3+i.2.val) 0
def anchor (i : Fin 64) := rootData.getD i.val default
def stepN (n : ℕ) (i : Port) : Port :=
  match n with
  | 0 => i
  | t+1 => stepN t (up i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem deletions : ∀ a c : R, c ≠ a → ∃ p q : J,
    signed ((del.getD a.val 0).testBit (var (c,p))) (c,p) ≠ signed ((del.getD a.val 0).testBit (var (c,q))) (c,q) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem links_ok : ∀ l : Fin 155, var (link l).a = var (link l).b ∧
    ∀ c : R, ∃ p q : J, paint (link l) (c,p)=some false ∧ paint (link l) (c,q)=some true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem startsBool : ∀ i : Port, (match route i with
  | none => true
  | some (l,b) => decide ((if b then (link l).b else (link l).a)=i))=true := by decide +kernel
theorem starts (i : Port) (l : Fin 155) (b : Bool) (h : route i=some (l,b)) :
    (if b then (link l).b else (link l).a)=i := by
  have ok:=startsBool i
  simpa only [h,decide_eq_true_eq] using ok

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem finish : ∀ i : Port, stepN 5 i=anchor (rep i) := by decide +kernel
theorem endsAt (i : Port) : ∃ j : Fin 64, stepN 5 i=anchor j := ⟨rep i,finish i⟩

theorem widths : ∀ c : R, (board.getD c.val []).length=3 := by decide +kernel
theorem linked {n : ℕ} (src : Port→Fin n) (own : Fin n→ℕ)
    (maps : ∀i,own (src i)=var i)
    (bad : ¬∃A : Fin n→Bool,Triple (fun i=>signed (A (src i)) i)) :
    ∀ l : Fin 155, src (link l).a=src (link l).b := by
  intro l
  let e:=link l
  change src e.a=src e.b
  by_contra diff
  obtain ⟨same,cert⟩:=links_ok l
  change var e.a=var e.b at same
  let A (v : Fin n) := if own v=var e.a then decide (v≠src e.a) else e.mask.testBit (own v)
  have value (i : Port) (t : Bool) (h : paint e i=some t) : signed (A (src i)) i=t := by
    by_cases ha : i=e.a
    · subst i
      simpa [A,maps,paint,rawPaint] using h
    by_cases hb : i=e.b
    · subst i
      simpa [A,maps,←same,paint,rawPaint,ha,Ne.symm diff] using h
    by_cases hv : var i=var e.a
    · simp [paint,rawPaint,ha,hb,hv] at h
    · simpa [A,maps,paint,rawPaint,ha,hb,hv] using h
  apply bad
  refine ⟨A,?_⟩
  intro c
  obtain ⟨p,q,hp,hq⟩:=cert c
  refine ⟨p,q,?_⟩
  change signed (A (src (c,p))) (c,p) ≠ signed (A (src (c,q))) (c,q)
  simp [value _ _ hp,value _ _ hq]

theorem few {n : ℕ} (src : Port→Fin n) (all : Function.Surjective src)
    (eqs : ∀ l : Fin 155, src (link l).a=src (link l).b) : n≤64 := by
  have one (i : Port) : src i=src (up i) := by
    cases h:route i with
    | none=>simp [up,h]
    | some z=>
      obtain ⟨l,b⟩:=z
      have ini:=starts i l b h
      cases b
      · change (link l).a=i at ini
        rw [show up i=(link l).b by simp [up,h],←ini]
        exact eqs l
      · change (link l).b=i at ini
        rw [show up i=(link l).a by simp [up,h],←ini]
        exact (eqs l).symm
  have many (t : ℕ) (i : Port) : src i=src (stepN t i) := by
    induction t generalizing i with
    | zero=>rfl
    | succ t ih=>exact (one i).trans (ih (up i))
  have onto : Function.Surjective (fun j : Fin 64=>src (anchor j)) := by
    intro v
    obtain ⟨i,rfl⟩:=all v
    obtain ⟨j,hj⟩:=endsAt i
    refine ⟨j,?_⟩
    change src (anchor j)=src i
    rw [←hj]
    exact (many 5 i).symm
  simpa using Fintype.card_le_of_surjective _ onto

end PEqualNP.Outside.L_lib_25906_aux

namespace PEqualNP.Outside.L_lib_25906_aux

def img (f : ℕ→ℕ) (l : ℕ) := 2*(f (l/2)/2)+(f (l/2)%2+l%2)%2
def twist (f : ℕ→ℕ) (A : ℕ→Bool) (u : ℕ) := A u != (f u%2==1)
def NAE (L : List ℕ) (A : ℕ→Bool) : Prop :=
  ∃p : ℕ,p<L.length ∧ ∃q : ℕ,q<L.length ∧
    (A (L.getD p 0/2) != (L.getD p 0%2==1)) ≠
    (A (L.getD q 0/2) != (L.getD q 0%2==1))
theorem untwist (f : ℕ→ℕ) (A : ℕ→Bool) (l : ℕ) :
    (twist f A (l/2) != (l%2==1)) = (A (l/2) != (img f l%2==1)) := by
  have rem : img f l%2=(f (l/2)%2+l%2)%2 := by unfold img;omega
  have ha : f (l/2)%2=0 ∨ f (l/2)%2=1 := by omega
  have hb : l%2=0 ∨ l%2=1 := by omega
  rw [rem]
  unfold twist
  rcases ha with a|a <;> rcases hb with b|b <;> rw [a,b] <;> cases A (l/2) <;> decide

theorem impossible (C : List (List ℕ)) (f : ℕ→ℕ) (cap : C.length≤73)
    (bounds : ∀c : ℕ,c<C.length → ∀p : ℕ,p<(C.getD c []).length → (C.getD c []).getD p 0/2<C.length)
    (occurs : ∀v : ℕ,v<C.length → ∃ c : ℕ,c<C.length ∧ ∃p : ℕ,p<(C.getD c []).length ∧
      (C.getD c []).getD p 0/2=v)
    (bad : ¬∃A : ℕ→Bool,∀c : ℕ,c<C.length → NAE (C.getD c []) A)
    (onto : ∀c : ℕ,c<C.length → ∃d : ℕ,d<board.length ∧ (C.getD c []).map (img f)=board.getD d []) : False := by
  classical
  have has (c : Fin C.length) : ∃r : R,(C.getD c.val []).map (img f)=board.getD r.val [] := by
    obtain ⟨r,hr,e⟩:=onto c.val c.isLt
    exact ⟨⟨r,hr⟩,e⟩
  choose d mapped using has
  have width (c : Fin C.length) : (C.getD c.val []).length=3 := by
    have he:=congrArg List.length (mapped c)
    simpa only [List.length_map,widths] using he
  let raw (c : Fin C.length) (p : J) := (C.getD c.val []).getD p.val 0
  have commute (L : List ℕ) (i : ℕ) (hi : i<L.length) :
      img f (L.getD i 0)=(L.map (img f)).getD i 0 := by
    have atidx : L[i]?=some L[i] := List.getElem?_eq_getElem hi
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,atidx,Option.map_some,Option.getD_some]
  have img_at (c : Fin C.length) (p : J) : img f (raw c p)=lit (d c,p) := by
    have hp : p.val<(C.getD c.val []).length:=by rw [width];exact p.isLt
    change img f ((C.getD c.val []).getD p.val 0)=(board.getD (d c).val []).getD p.val 0
    rw [←mapped c]
    exact commute _ _ hp
  have owner_at (c : Fin C.length) (p : J) : f (raw c p/2)/2=var (d c,p) := by
    have h:=img_at c p
    unfold img at h
    unfold var
    omega
  have lift (A : ℕ→Bool) (ok : ∀c : Fin C.length, ∃p q : J,signed (A (raw c p/2)) (d c,p)≠signed (A (raw c q/2)) (d c,q)) :
      ∃B : ℕ→Bool,∀c : ℕ,c<C.length → NAE (C.getD c []) B := by
    refine ⟨twist f A,?_⟩
    intro i hi
    let c : Fin C.length:=⟨i,hi⟩
    obtain ⟨p,q,hpq⟩:=ok c
    have len : (C.getD i []).length=3:=width c
    refine ⟨p.val,by rw [len];exact p.isLt,q.val,by rw [len];exact q.isLt,?_⟩
    change (twist f A (raw c p/2) != (raw c p%2==1)) ≠ (twist f A (raw c q/2) != (raw c q%2==1))
    rw [untwist,untwist,img_at,img_at]
    exact hpq
  have surj : Function.Surjective d := by
    intro r
    by_contra no
    apply bad
    apply lift (fun u=>(del.getD r.val 0).testBit (f u/2))
    intro c
    obtain ⟨p,q,hpq⟩:=deletions r (d c) (fun eq=>no ⟨c,eq⟩)
    exact ⟨p,q,by simpa only [owner_at] using hpq⟩
  have cnt := Fintype.card_le_of_surjective _ surj
  have lb : 73≤C.length := by simpa [R] using cnt
  have sz : C.length=73:=by omega
  choose parent back using surj
  have inj : Function.Injective parent := by
    intro a b h
    simpa only [back] using congrArg d h
  have allP : Function.Surjective parent := by
    have bi : Function.Bijective parent := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨inj,by simp [R,sz]⟩
    exact bi.2
  have rel (c : Fin C.length) : parent (d c)=c := by
    obtain ⟨r,rfl⟩:=allP c
    rw [back]
  let src (i : Port) : Fin C.length:=⟨raw (parent i.1) i.2/2,
    bounds _ (parent i.1).isLt _ (by rw [width];exact i.2.isLt)⟩
  have sig (i : Port) : f (src i).val/2=var i := by
    obtain ⟨r,p⟩:=i
    simpa only [src,back] using owner_at (parent r) p
  have full : Function.Surjective src := by
    intro v
    obtain ⟨i,hi,j,hj,value⟩:=occurs v.val v.isLt
    let c : Fin C.length:=⟨i,hi⟩
    have len : (C.getD i []).length=3 := width c
    let p : J:=⟨j,by omega⟩
    refine ⟨(d c,p),Fin.ext ?_⟩
    change raw (parent (d c)) p/2=v.val
    rw [rel]
    exact value
  have noColor : ¬∃A : Fin C.length→Bool,Triple (fun i=>signed (A (src i)) i) := by
    rintro ⟨A,all⟩
    apply bad
    let col (u : ℕ) := if h:u<C.length then A ⟨u,h⟩ else false
    apply lift col
    intro c
    obtain ⟨p,q,hpq⟩:=all (d c)
    have cv (s : J) : col (raw c s/2)=A (src (d c,s)) := by
      have ok : raw c s/2<C.length:=bounds _ c.isLt _ (by rw [width];exact s.isLt)
      simp only [col,dif_pos ok,src,rel]
    exact ⟨p,q,by rw [cv,cv];exact hpq⟩
  have last:=few src full (linked src (fun u=>f u.val/2) sig noColor)
  omega

theorem exact_refutation : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 5], [7, 9, 11], [13, 14, 0], [16, 18, 20], [22, 24, 27], [28, 30, 32], [0, 35, 10], [37, 38, 1], [27, 40, 38], [43, 45, 46], [29, 41, 18], [48, 18, 50], [44, 52, 15], [52, 31, 18], [53, 55, 57], [59, 6, 40], [47, 55, 60], [63, 65, 35], [61, 50, 67], [68, 70, 73], [33, 37, 72], [74, 16, 18], [57, 28, 53], [77, 42, 73], [77, 50, 78], [63, 13, 19], [56, 21, 34], [53, 70, 30], [11, 75, 79], [40, 53, 68], [43, 80, 14], [47, 31, 73], [82, 85, 45], [47, 87, 89], [91, 6, 0], [48, 27, 84], [36, 47, 45], [53, 92, 51], [94, 21, 51], [0, 4, 35], [59, 5, 17], [57, 5, 95], [19, 90, 75], [60, 45, 22], [11, 80, 23], [29, 96, 88], [86, 4, 48], [36, 56, 44], [32, 41, 95], [77, 75, 57], [18, 56, 61], [25, 2, 12], [67, 60, 99], [31, 39, 1], [25, 11, 73], [0, 40, 100], [91, 18, 100], [89, 99, 22], [53, 101, 82], [100, 77, 52], [94, 92, 1], [94, 69, 48], [80, 22, 41], [50, 0, 81], [60, 1, 37], [58, 21, 82], [26, 12, 96], [6, 90, 68], [56, 96, 9], [17, 37, 0], [46, 58, 30], [64, 28, 46], [7, 19, 5]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 73) := by
  intro h
  obtain ⟨C,f,hf,hs⟩:=h board rfl
  exact impossible C f hs hf.1.1 hf.1.2 hf.2.1 hf.2.2.2

end PEqualNP.Outside.L_lib_25906_aux
