import Mathlib

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace RingCoreSupport

abbrev Clause := Finset (ℕ × Bool)


def Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))

def Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))


/-- One bit per original physical clause: the two pins, the positive successor
clauses, then the negative successor clauses, each in original row-major order. -/
def failures (x : BitVec 180) : BitVec 362 :=
  let horizontal := ((x >>> 1) &&& 766247039681428864775645698041202728418966576689577983) ||| ((x <<< 19) &&& 766248501184459993582701329109106455199772545494024192)
  let vertical := ((x >>> 20) &&& 510831846955296286119449009050103061206246374061200725) ||| ((x <<< 20) &&& 1021663693910592572238898018100206122412492748122401450)
  let bad := (x ^^^ horizontal) &&& ((x ^^^ vertical) ||| 510831359788083842485142941155158822445239822084385450)
  let pos := bad &&& x
  let neg := bad &&& (~~~x)
  ((neg ++ pos) ++ (if x.getLsbD 10 then (1 : BitVec 1) else 0)) ++
    (if x.getLsbD 0 then (0 : BitVec 1) else 1)


abbrev Lit := ℕ × Bool
abbrev RawRow := ℕ × List Lit
abbrev SetRow := ℕ × Clause

def canonical : List SetRow := ((Cls (Ring 9 20) 0 10).zipIdx).map fun q => (q.2, q.1)

def evalRow (x : BitVec 180) (lits : List Lit) : Bool :=
  lits.any fun l => x.getLsbD l.1 == l.2

def satRow (x : BitVec 180) (c : Clause) : Bool :=
  decide (∃ l ∈ c, x.getLsbD l.1 = l.2)

private def asSet (r : RawRow) : SetRow := (r.1, r.2.toFinset)

private theorem eval_eq (x : BitVec 180) (lits : List Lit) :
    satRow x lits.toFinset = evalRow x lits := by
  apply Bool.eq_iff_iff.mpr
  simp [satRow, evalRow]

private def rawMask (x : BitVec 180) : List RawRow → BitVec 362
  | [] => 0
  | (j,lits) :: rows => (if evalRow x lits then (0 : BitVec 362) else (1 : BitVec 362) <<< j) ||| rawMask x rows

def setMask (x : BitVec 180) : List SetRow → BitVec 362
  | [] => 0
  | (j,c) :: rows => (if satRow x c then (0 : BitVec 362) else (1 : BitVec 362) <<< j) ||| setMask x rows

private theorem setMask_map (x : BitVec 180) (rows : List RawRow) :
    setMask x (rows.map asSet) = rawMask x rows := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    obtain ⟨j,lits⟩ := a
    simp only [List.map_cons, asSet, setMask, rawMask, ih, eval_eq]

private theorem rawMask_append (x : BitVec 180) (a b : List RawRow) :
    rawMask x (a ++ b) = rawMask x a ||| rawMask x b := by
  induction a with
  | nil => simp [rawMask]
  | cons r a ih =>
    obtain ⟨j,lits⟩ := r
    simp only [List.cons_append, rawMask, ih, BitVec.or_assoc]

private def part0 : List RawRow := [
  (0, [(0, true)]),
  (1, [(10, false)]),
  (2, [(0, false), (1, true), (20, true)]),
  (3, [(1, false), (2, true)]),
  (4, [(2, false), (3, true), (22, true)]),
  (5, [(3, false), (4, true)]),
  (6, [(4, false), (5, true), (24, true)]),
  (7, [(5, false), (6, true)]),
  (8, [(6, false), (7, true), (26, true)]),
  (9, [(7, false), (8, true)]),
  (10, [(8, false), (9, true), (28, true)]),
  (11, [(9, false), (10, true)]),
  (12, [(10, false), (11, true), (30, true)]),
  (13, [(11, false), (12, true)]),
  (14, [(12, false), (13, true), (32, true)]),
  (15, [(13, false), (14, true)])]
private theorem check0 (x : BitVec 180) :
    rawMask x part0 = failures x &&& 65535 := by
  simp only [part0, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part1 : List RawRow := [
  (16, [(14, false), (15, true), (34, true)]),
  (17, [(15, false), (16, true)]),
  (18, [(16, false), (17, true), (36, true)]),
  (19, [(17, false), (18, true)]),
  (20, [(18, false), (19, true), (38, true)]),
  (21, [(19, false), (0, true)]),
  (22, [(20, false), (21, true), (40, true)]),
  (23, [(21, false), (22, true), (1, true)]),
  (24, [(22, false), (23, true), (42, true)]),
  (25, [(23, false), (24, true), (3, true)]),
  (26, [(24, false), (25, true), (44, true)]),
  (27, [(25, false), (26, true), (5, true)]),
  (28, [(26, false), (27, true), (46, true)]),
  (29, [(27, false), (28, true), (7, true)]),
  (30, [(28, false), (29, true), (48, true)]),
  (31, [(29, false), (30, true), (9, true)])]
private theorem check1 (x : BitVec 180) :
    rawMask x part1 = failures x &&& 4294901760 := by
  simp only [part1, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part2 : List RawRow := [
  (32, [(30, false), (31, true), (50, true)]),
  (33, [(31, false), (32, true), (11, true)]),
  (34, [(32, false), (33, true), (52, true)]),
  (35, [(33, false), (34, true), (13, true)]),
  (36, [(34, false), (35, true), (54, true)]),
  (37, [(35, false), (36, true), (15, true)]),
  (38, [(36, false), (37, true), (56, true)]),
  (39, [(37, false), (38, true), (17, true)]),
  (40, [(38, false), (39, true), (58, true)]),
  (41, [(39, false), (20, true), (19, true)]),
  (42, [(40, false), (41, true), (60, true)]),
  (43, [(41, false), (42, true), (21, true)]),
  (44, [(42, false), (43, true), (62, true)]),
  (45, [(43, false), (44, true), (23, true)]),
  (46, [(44, false), (45, true), (64, true)]),
  (47, [(45, false), (46, true), (25, true)])]
private theorem check2 (x : BitVec 180) :
    rawMask x part2 = failures x &&& 281470681743360 := by
  simp only [part2, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part3 : List RawRow := [
  (48, [(46, false), (47, true), (66, true)]),
  (49, [(47, false), (48, true), (27, true)]),
  (50, [(48, false), (49, true), (68, true)]),
  (51, [(49, false), (50, true), (29, true)]),
  (52, [(50, false), (51, true), (70, true)]),
  (53, [(51, false), (52, true), (31, true)]),
  (54, [(52, false), (53, true), (72, true)]),
  (55, [(53, false), (54, true), (33, true)]),
  (56, [(54, false), (55, true), (74, true)]),
  (57, [(55, false), (56, true), (35, true)]),
  (58, [(56, false), (57, true), (76, true)]),
  (59, [(57, false), (58, true), (37, true)]),
  (60, [(58, false), (59, true), (78, true)]),
  (61, [(59, false), (40, true), (39, true)]),
  (62, [(60, false), (61, true), (80, true)]),
  (63, [(61, false), (62, true), (41, true)])]
private theorem check3 (x : BitVec 180) :
    rawMask x part3 = failures x &&& 18446462598732840960 := by
  simp only [part3, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part4 : List RawRow := [
  (64, [(62, false), (63, true), (82, true)]),
  (65, [(63, false), (64, true), (43, true)]),
  (66, [(64, false), (65, true), (84, true)]),
  (67, [(65, false), (66, true), (45, true)]),
  (68, [(66, false), (67, true), (86, true)]),
  (69, [(67, false), (68, true), (47, true)]),
  (70, [(68, false), (69, true), (88, true)]),
  (71, [(69, false), (70, true), (49, true)]),
  (72, [(70, false), (71, true), (90, true)]),
  (73, [(71, false), (72, true), (51, true)]),
  (74, [(72, false), (73, true), (92, true)]),
  (75, [(73, false), (74, true), (53, true)]),
  (76, [(74, false), (75, true), (94, true)]),
  (77, [(75, false), (76, true), (55, true)]),
  (78, [(76, false), (77, true), (96, true)]),
  (79, [(77, false), (78, true), (57, true)])]
private theorem check4 (x : BitVec 180) :
    rawMask x part4 = failures x &&& 1208907372870555465154560 := by
  simp only [part4, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part5 : List RawRow := [
  (80, [(78, false), (79, true), (98, true)]),
  (81, [(79, false), (60, true), (59, true)]),
  (82, [(80, false), (81, true), (100, true)]),
  (83, [(81, false), (82, true), (61, true)]),
  (84, [(82, false), (83, true), (102, true)]),
  (85, [(83, false), (84, true), (63, true)]),
  (86, [(84, false), (85, true), (104, true)]),
  (87, [(85, false), (86, true), (65, true)]),
  (88, [(86, false), (87, true), (106, true)]),
  (89, [(87, false), (88, true), (67, true)]),
  (90, [(88, false), (89, true), (108, true)]),
  (91, [(89, false), (90, true), (69, true)]),
  (92, [(90, false), (91, true), (110, true)]),
  (93, [(91, false), (92, true), (71, true)]),
  (94, [(92, false), (93, true), (112, true)]),
  (95, [(93, false), (94, true), (73, true)])]
private theorem check5 (x : BitVec 180) :
    rawMask x part5 = failures x &&& 79226953588444722964369244160 := by
  simp only [part5, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part6 : List RawRow := [
  (96, [(94, false), (95, true), (114, true)]),
  (97, [(95, false), (96, true), (75, true)]),
  (98, [(96, false), (97, true), (116, true)]),
  (99, [(97, false), (98, true), (77, true)]),
  (100, [(98, false), (99, true), (118, true)]),
  (101, [(99, false), (80, true), (79, true)]),
  (102, [(100, false), (101, true), (120, true)]),
  (103, [(101, false), (102, true), (81, true)]),
  (104, [(102, false), (103, true), (122, true)]),
  (105, [(103, false), (104, true), (83, true)]),
  (106, [(104, false), (105, true), (124, true)]),
  (107, [(105, false), (106, true), (85, true)]),
  (108, [(106, false), (107, true), (126, true)]),
  (109, [(107, false), (108, true), (87, true)]),
  (110, [(108, false), (109, true), (128, true)]),
  (111, [(109, false), (110, true), (89, true)])]
private theorem check6 (x : BitVec 180) :
    rawMask x part6 = failures x &&& 5192217630372313364192902785269760 := by
  simp only [part6, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part7 : List RawRow := [
  (112, [(110, false), (111, true), (130, true)]),
  (113, [(111, false), (112, true), (91, true)]),
  (114, [(112, false), (113, true), (132, true)]),
  (115, [(113, false), (114, true), (93, true)]),
  (116, [(114, false), (115, true), (134, true)]),
  (117, [(115, false), (116, true), (95, true)]),
  (118, [(116, false), (117, true), (136, true)]),
  (119, [(117, false), (118, true), (97, true)]),
  (120, [(118, false), (119, true), (138, true)]),
  (121, [(119, false), (100, true), (99, true)]),
  (122, [(120, false), (121, true), (140, true)]),
  (123, [(121, false), (122, true), (101, true)]),
  (124, [(122, false), (123, true), (142, true)]),
  (125, [(123, false), (124, true), (103, true)]),
  (126, [(124, false), (125, true), (144, true)]),
  (127, [(125, false), (126, true), (105, true)])]
private theorem check7 (x : BitVec 180) :
    rawMask x part7 = failures x &&& 340277174624079928635746076935438991360 := by
  simp only [part7, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part8 : List RawRow := [
  (128, [(126, false), (127, true), (146, true)]),
  (129, [(127, false), (128, true), (107, true)]),
  (130, [(128, false), (129, true), (148, true)]),
  (131, [(129, false), (130, true), (109, true)]),
  (132, [(130, false), (131, true), (150, true)]),
  (133, [(131, false), (132, true), (111, true)]),
  (134, [(132, false), (133, true), (152, true)]),
  (135, [(133, false), (134, true), (113, true)]),
  (136, [(134, false), (135, true), (154, true)]),
  (137, [(135, false), (136, true), (115, true)]),
  (138, [(136, false), (137, true), (156, true)]),
  (139, [(137, false), (138, true), (117, true)]),
  (140, [(138, false), (139, true), (158, true)]),
  (141, [(139, false), (120, true), (119, true)]),
  (142, [(140, false), (141, true), (160, true)]),
  (143, [(141, false), (142, true), (121, true)])]
private theorem check8 (x : BitVec 180) :
    rawMask x part8 = failures x &&& 22300404916163702203072254898040929737768960 := by
  simp only [part8, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part9 : List RawRow := [
  (144, [(142, false), (143, true), (162, true)]),
  (145, [(143, false), (144, true), (123, true)]),
  (146, [(144, false), (145, true), (164, true)]),
  (147, [(145, false), (146, true), (125, true)]),
  (148, [(146, false), (147, true), (166, true)]),
  (149, [(147, false), (148, true), (127, true)]),
  (150, [(148, false), (149, true), (168, true)]),
  (151, [(149, false), (150, true), (129, true)]),
  (152, [(150, false), (151, true), (170, true)]),
  (153, [(151, false), (152, true), (131, true)]),
  (154, [(152, false), (153, true), (172, true)]),
  (155, [(153, false), (154, true), (133, true)]),
  (156, [(154, false), (155, true), (174, true)]),
  (157, [(155, false), (156, true), (135, true)]),
  (158, [(156, false), (157, true), (176, true)]),
  (159, [(157, false), (158, true), (137, true)])]
private theorem check9 (x : BitVec 180) :
    rawMask x part9 = failures x &&& 1461479336585704387580543296998010371294426562560 := by
  simp only [part9, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part10 : List RawRow := [
  (160, [(158, false), (159, true), (178, true)]),
  (161, [(159, false), (140, true), (139, true)]),
  (162, [(160, false), (161, true)]),
  (163, [(161, false), (162, true), (141, true)]),
  (164, [(162, false), (163, true)]),
  (165, [(163, false), (164, true), (143, true)]),
  (166, [(164, false), (165, true)]),
  (167, [(165, false), (166, true), (145, true)]),
  (168, [(166, false), (167, true)]),
  (169, [(167, false), (168, true), (147, true)]),
  (170, [(168, false), (169, true)]),
  (171, [(169, false), (170, true), (149, true)]),
  (172, [(170, false), (171, true)]),
  (173, [(171, false), (172, true), (151, true)]),
  (174, [(172, false), (173, true)]),
  (175, [(173, false), (174, true), (153, true)])]
private theorem check10 (x : BitVec 180) :
    rawMask x part10 = failures x &&& 95779509802480722744478485512061607693151539203932160 := by
  simp only [part10, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part11 : List RawRow := [
  (176, [(174, false), (175, true)]),
  (177, [(175, false), (176, true), (155, true)]),
  (178, [(176, false), (177, true)]),
  (179, [(177, false), (178, true), (157, true)]),
  (180, [(178, false), (179, true)]),
  (181, [(179, false), (160, true), (159, true)]),
  (182, [(0, true), (1, false), (20, false)]),
  (183, [(1, true), (2, false)]),
  (184, [(2, true), (3, false), (22, false)]),
  (185, [(3, true), (4, false)]),
  (186, [(4, true), (5, false), (24, false)]),
  (187, [(5, true), (6, false)]),
  (188, [(6, true), (7, false), (26, false)]),
  (189, [(7, true), (8, false)]),
  (190, [(8, true), (9, false), (28, false)]),
  (191, [(9, true), (10, false)])]
private theorem check11 (x : BitVec 180) :
    rawMask x part11 = failures x &&& 6277005954415376645782142026518469521778379273268898037760 := by
  simp only [part11, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part12 : List RawRow := [
  (192, [(10, true), (11, false), (30, false)]),
  (193, [(11, true), (12, false)]),
  (194, [(12, true), (13, false), (32, false)]),
  (195, [(13, true), (14, false)]),
  (196, [(14, true), (15, false), (34, false)]),
  (197, [(15, true), (16, false)]),
  (198, [(16, true), (17, false), (36, false)]),
  (199, [(17, true), (18, false)]),
  (200, [(18, true), (19, false), (38, false)]),
  (201, [(19, true), (0, false)]),
  (202, [(20, true), (21, false), (40, false)]),
  (203, [(21, true), (22, false), (1, false)]),
  (204, [(22, true), (23, false), (42, false)]),
  (205, [(23, true), (24, false), (3, false)]),
  (206, [(24, true), (25, false), (44, false)]),
  (207, [(25, true), (26, false), (5, false)])]
private theorem check12 (x : BitVec 180) :
    rawMask x part12 = failures x &&& 411369862228566123857978459849914418579267864052950501802639360 := by
  simp only [part12, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part13 : List RawRow := [
  (208, [(26, true), (27, false), (46, false)]),
  (209, [(27, true), (28, false), (7, false)]),
  (210, [(28, true), (29, false), (48, false)]),
  (211, [(29, true), (30, false), (9, false)]),
  (212, [(30, true), (31, false), (50, false)]),
  (213, [(31, true), (32, false), (11, false)]),
  (214, [(32, true), (33, false), (52, false)]),
  (215, [(33, true), (34, false), (13, false)]),
  (216, [(34, true), (35, false), (54, false)]),
  (217, [(35, true), (36, false), (15, false)]),
  (218, [(36, true), (37, false), (56, false)]),
  (219, [(37, true), (38, false), (17, false)]),
  (220, [(38, true), (39, false), (58, false)]),
  (221, [(39, true), (20, false), (19, false)]),
  (222, [(40, true), (41, false), (60, false)]),
  (223, [(41, true), (42, false), (21, false)])]
private theorem check13 (x : BitVec 180) :
    rawMask x part13 = failures x &&& 26959535291011309493156476344723991336010898738574164086137773096960 := by
  simp only [part13, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part14 : List RawRow := [
  (224, [(42, true), (43, false), (62, false)]),
  (225, [(43, true), (44, false), (23, false)]),
  (226, [(44, true), (45, false), (64, false)]),
  (227, [(45, true), (46, false), (25, false)]),
  (228, [(46, true), (47, false), (66, false)]),
  (229, [(47, true), (48, false), (27, false)]),
  (230, [(48, true), (49, false), (68, false)]),
  (231, [(49, true), (50, false), (29, false)]),
  (232, [(50, true), (51, false), (70, false)]),
  (233, [(51, true), (52, false), (31, false)]),
  (234, [(52, true), (53, false), (72, false)]),
  (235, [(53, true), (54, false), (33, false)]),
  (236, [(54, true), (55, false), (74, false)]),
  (237, [(55, true), (56, false), (35, false)]),
  (238, [(56, true), (57, false), (76, false)]),
  (239, [(57, true), (58, false), (37, false)])]
private theorem check14 (x : BitVec 180) :
    rawMask x part14 = failures x &&& 1766820104831717178943502833727831496196810259731196417549125097682370560 := by
  simp only [part14, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part15 : List RawRow := [
  (240, [(58, true), (59, false), (78, false)]),
  (241, [(59, true), (40, false), (39, false)]),
  (242, [(60, true), (61, false), (80, false)]),
  (243, [(61, true), (62, false), (41, false)]),
  (244, [(62, true), (63, false), (82, false)]),
  (245, [(63, true), (64, false), (43, false)]),
  (246, [(64, true), (65, false), (84, false)]),
  (247, [(65, true), (66, false), (45, false)]),
  (248, [(66, true), (67, false), (86, false)]),
  (249, [(67, true), (68, false), (47, false)]),
  (250, [(68, true), (69, false), (88, false)]),
  (251, [(69, true), (70, false), (49, false)]),
  (252, [(70, true), (71, false), (90, false)]),
  (253, [(71, true), (72, false), (51, false)]),
  (254, [(72, true), (73, false), (92, false)]),
  (255, [(73, true), (74, false), (53, false)])]
private theorem check15 (x : BitVec 180) :
    rawMask x part15 = failures x &&& 115790322390251417039241401711187164934754157181743688420499462401711837020160 := by
  simp only [part15, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part16 : List RawRow := [
  (256, [(74, true), (75, false), (94, false)]),
  (257, [(75, true), (76, false), (55, false)]),
  (258, [(76, true), (77, false), (96, false)]),
  (259, [(77, true), (78, false), (57, false)]),
  (260, [(78, true), (79, false), (98, false)]),
  (261, [(79, true), (60, false), (59, false)]),
  (262, [(80, true), (81, false), (100, false)]),
  (263, [(81, true), (82, false), (61, false)]),
  (264, [(82, true), (83, false), (102, false)]),
  (265, [(83, true), (84, false), (63, false)]),
  (266, [(84, true), (85, false), (104, false)]),
  (267, [(85, true), (86, false), (65, false)]),
  (268, [(86, true), (87, false), (106, false)]),
  (269, [(87, true), (88, false), (67, false)]),
  (270, [(88, true), (89, false), (108, false)]),
  (271, [(89, true), (90, false), (69, false)])]
private theorem check16 (x : BitVec 180) :
    rawMask x part16 = failures x &&& 7588434568167516867083724502544362041164048445062754364325852767958586950953205760 := by
  simp only [part16, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part17 : List RawRow := [
  (272, [(90, true), (91, false), (110, false)]),
  (273, [(91, true), (92, false), (71, false)]),
  (274, [(92, true), (93, false), (112, false)]),
  (275, [(93, true), (94, false), (73, false)]),
  (276, [(94, true), (95, false), (114, false)]),
  (277, [(95, true), (96, false), (75, false)]),
  (278, [(96, true), (97, false), (116, false)]),
  (279, [(97, true), (98, false), (77, false)]),
  (280, [(98, true), (99, false), (118, false)]),
  (281, [(99, true), (80, false), (79, false)]),
  (282, [(100, true), (101, false), (120, false)]),
  (283, [(101, true), (102, false), (81, false)]),
  (284, [(102, true), (103, false), (122, false)]),
  (285, [(103, true), (104, false), (83, false)]),
  (286, [(104, true), (105, false), (124, false)]),
  (287, [(105, true), (106, false), (85, false)])]
private theorem check17 (x : BitVec 180) :
    rawMask x part17 = failures x &&& 497315647859426385401198968998747310729727078895632670020459087000933954417669292687360 := by
  simp only [part17, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part18 : List RawRow := [
  (288, [(106, true), (107, false), (126, false)]),
  (289, [(107, true), (108, false), (87, false)]),
  (290, [(108, true), (109, false), (128, false)]),
  (291, [(109, true), (110, false), (89, false)]),
  (292, [(110, true), (111, false), (130, false)]),
  (293, [(111, true), (112, false), (91, false)]),
  (294, [(112, true), (113, false), (132, false)]),
  (295, [(113, true), (114, false), (93, false)]),
  (296, [(114, true), (115, false), (134, false)]),
  (297, [(115, true), (116, false), (95, false)]),
  (298, [(116, true), (117, false), (136, false)]),
  (299, [(117, true), (118, false), (97, false)]),
  (300, [(118, true), (119, false), (138, false)]),
  (301, [(119, true), (100, false), (99, false)]),
  (302, [(120, true), (121, false), (140, false)]),
  (303, [(121, true), (122, false), (101, false)])]
private theorem check18 (x : BitVec 180) :
    rawMask x part18 = failures x &&& 32592078298115367593652975632301903755983393842504182662460806725693207636716374765558824960 := by
  simp only [part18, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part19 : List RawRow := [
  (304, [(122, true), (123, false), (142, false)]),
  (305, [(123, true), (124, false), (103, false)]),
  (306, [(124, true), (125, false), (144, false)]),
  (307, [(125, true), (126, false), (105, false)]),
  (308, [(126, true), (127, false), (146, false)]),
  (309, [(127, true), (128, false), (107, false)]),
  (310, [(128, true), (129, false), (148, false)]),
  (311, [(129, true), (130, false), (109, false)]),
  (312, [(130, true), (131, false), (150, false)]),
  (313, [(131, true), (132, false), (111, false)]),
  (314, [(132, true), (133, false), (152, false)]),
  (315, [(133, true), (134, false), (113, false)]),
  (316, [(134, true), (135, false), (154, false)]),
  (317, [(135, true), (136, false), (115, false)]),
  (318, [(136, true), (137, false), (156, false)]),
  (319, [(137, true), (138, false), (117, false)])]
private theorem check19 (x : BitVec 180) :
    rawMask x part19 = failures x &&& 2135954443345288730617641411038537564552127698862354114967031429575030055679844336635663152578560 := by
  simp only [part19, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part20 : List RawRow := [
  (320, [(138, true), (139, false), (158, false)]),
  (321, [(139, true), (120, false), (119, false)]),
  (322, [(140, true), (141, false), (160, false)]),
  (323, [(141, true), (142, false), (121, false)]),
  (324, [(142, true), (143, false), (162, false)]),
  (325, [(143, true), (144, false), (123, false)]),
  (326, [(144, true), (145, false), (164, false)]),
  (327, [(145, true), (146, false), (125, false)]),
  (328, [(146, true), (147, false), (166, false)]),
  (329, [(147, true), (148, false), (127, false)]),
  (330, [(148, true), (149, false), (168, false)]),
  (331, [(149, true), (150, false), (129, false)]),
  (332, [(150, true), (151, false), (170, false)]),
  (333, [(151, true), (152, false), (131, false)]),
  (334, [(152, true), (153, false), (172, false)]),
  (335, [(153, true), (154, false), (133, false)])]
private theorem check20 (x : BitVec 180) :
    rawMask x part20 = failures x &&& 139981910399076842249757747513821597830488240872643239278479371768629169729034278445754820367388508160 := by
  simp only [part20, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part21 : List RawRow := [
  (336, [(154, true), (155, false), (174, false)]),
  (337, [(155, true), (156, false), (135, false)]),
  (338, [(156, true), (157, false), (176, false)]),
  (339, [(157, true), (158, false), (137, false)]),
  (340, [(158, true), (159, false), (178, false)]),
  (341, [(159, true), (140, false), (139, false)]),
  (342, [(160, true), (161, false)]),
  (343, [(161, true), (162, false), (141, false)]),
  (344, [(162, true), (163, false)]),
  (345, [(163, true), (164, false), (143, false)]),
  (346, [(164, true), (165, false)]),
  (347, [(165, true), (166, false), (145, false)]),
  (348, [(166, true), (167, false)]),
  (349, [(167, true), (168, false), (147, false)]),
  (350, [(168, true), (169, false)]),
  (351, [(169, true), (170, false), (149, false)])]
private theorem check21 (x : BitVec 180) :
    rawMask x part21 = failures x &&& 9173854479913899933680123741065812235418877353829547329354424108228881267361990472220987907597173270773760 := by
  simp only [part21, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def part22 : List RawRow := [
  (352, [(170, true), (171, false)]),
  (353, [(171, true), (172, false), (151, false)]),
  (354, [(172, true), (173, false)]),
  (355, [(173, true), (174, false), (153, false)]),
  (356, [(174, true), (175, false)]),
  (357, [(175, true), (176, false), (155, false)]),
  (358, [(176, true), (177, false)]),
  (359, [(177, true), (178, false), (157, false)]),
  (360, [(178, true), (179, false)]),
  (361, [(179, true), (160, false), (159, false)])]
private theorem check22 (x : BitVec 180) :
    rawMask x part22 = failures x &&& 9384996336631372625511479103576139761739543935676606358334213530771288408954079834622515919326634309381521408 := by
  simp only [part22, rawMask, evalRow, List.any_cons, List.any_nil, Prod.fst, Prod.snd]
  unfold failures
  bv_decide
private def allRows : List RawRow := ((((part0 ++ part1) ++ (part2 ++ (part3 ++ part4))) ++ ((part5 ++ (part6 ++ part7)) ++ (part8 ++ (part9 ++ part10)))) ++ (((part11 ++ (part12 ++ part13)) ++ (part14 ++ (part15 ++ part16))) ++ ((part17 ++ (part18 ++ part19)) ++ (part20 ++ (part21 ++ part22)))))
private theorem indexed : allRows.map asSet = canonical := by decide +kernel
/-- The failure mask is exactly the original indexed list of graph clauses. -/
theorem physicalMask (x : BitVec 180) : setMask x canonical = failures x := by
  rw [← indexed, setMask_map]
  simp only [allRows, rawMask_append, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22]
  generalize failures x = z
  bv_decide

end RingCoreSupport
