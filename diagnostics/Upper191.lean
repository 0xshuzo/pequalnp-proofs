import PEqualNP.Defs
namespace CrossUpper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
inductive Kind | a | o | n
abbrev Op := Kind × Nat × Nat
def mk (t : Op) : Gate := match t with
  | (.a,u,v) => ⟨.and,[u,v]⟩
  | (.o,u,v) => ⟨.or,[u,v]⟩
  | (.n,u,_) => ⟨.not,[u]⟩
def ops : List Op := [
  (.o,1,66),
  (.o,2,65),
  (.o,3,67),
  (.o,4,72),
  (.o,5,74),
  (.o,6,73),
  (.o,7,75),
  (.o,8,68),
  (.o,9,70),
  (.o,10,69),
  (.o,11,71),
  (.o,12,76),
  (.o,13,78),
  (.o,14,77),
  (.o,15,79),
  (.o,16,96),
  (.o,17,98),
  (.o,18,97),
  (.o,19,99),
  (.o,20,104),
  (.o,21,106),
  (.o,22,105),
  (.o,23,107),
  (.o,24,100),
  (.o,25,102),
  (.o,26,101),
  (.o,27,103),
  (.o,28,108),
  (.o,29,110),
  (.o,30,109),
  (.o,31,111),
  (.o,32,80),
  (.o,33,82),
  (.o,34,81),
  (.o,35,83),
  (.o,36,88),
  (.o,37,90),
  (.o,38,89),
  (.o,39,91),
  (.o,40,84),
  (.o,41,86),
  (.o,42,85),
  (.o,43,87),
  (.o,44,92),
  (.o,45,94),
  (.o,46,93),
  (.o,47,95),
  (.o,48,112),
  (.o,49,114),
  (.o,50,113),
  (.o,51,115),
  (.o,52,120),
  (.o,53,122),
  (.o,54,121),
  (.o,55,123),
  (.o,56,116),
  (.o,57,118),
  (.o,58,117),
  (.o,59,119),
  (.o,60,124),
  (.o,61,126),
  (.o,62,125),
  (.o,63,127),
  (.o,128,144),
  (.o,191,160),
  (.o,192,176),
  (.o,129,145),
  (.o,194,161),
  (.o,195,177),
  (.o,130,146),
  (.o,197,162),
  (.o,198,178),
  (.o,131,147),
  (.o,200,163),
  (.o,201,179),
  (.o,132,148),
  (.o,203,164),
  (.o,204,180),
  (.o,133,149),
  (.o,206,165),
  (.o,207,181),
  (.o,134,150),
  (.o,209,166),
  (.o,210,182),
  (.o,135,151),
  (.o,212,167),
  (.o,213,183),
  (.o,136,152),
  (.o,215,168),
  (.o,216,184),
  (.o,137,153),
  (.o,218,169),
  (.o,219,185),
  (.o,138,154),
  (.o,221,170),
  (.o,222,186),
  (.o,139,155),
  (.o,224,171),
  (.o,225,187),
  (.o,140,156),
  (.o,227,172),
  (.o,228,188),
  (.o,141,157),
  (.o,230,173),
  (.o,231,189),
  (.o,142,158),
  (.o,233,174),
  (.o,234,190),
  (.o,193,205),
  (.o,236,217),
  (.o,237,229),
  (.o,196,208),
  (.o,239,220),
  (.o,240,232),
  (.o,199,211),
  (.o,242,223),
  (.o,243,235),
  (.o,202,205),
  (.o,245,208),
  (.o,246,211),
  (.o,214,217),
  (.o,248,220),
  (.o,249,223),
  (.o,226,229),
  (.o,251,232),
  (.o,252,235),
  (.o,143,144),
  (.o,254,145),
  (.o,255,146),
  (.o,256,147),
  (.o,257,148),
  (.o,258,149),
  (.o,259,150),
  (.o,260,151),
  (.o,261,152),
  (.o,262,153),
  (.o,263,154),
  (.o,264,155),
  (.o,265,156),
  (.o,266,157),
  (.o,267,158),
  (.o,159,160),
  (.o,269,161),
  (.o,270,162),
  (.o,271,163),
  (.o,272,164),
  (.o,273,165),
  (.o,274,166),
  (.o,275,167),
  (.o,276,168),
  (.o,277,169),
  (.o,278,170),
  (.o,279,171),
  (.o,280,172),
  (.o,281,173),
  (.o,282,174),
  (.o,175,176),
  (.o,284,177),
  (.o,285,178),
  (.o,286,179),
  (.o,287,180),
  (.o,288,181),
  (.o,289,182),
  (.o,290,183),
  (.o,291,184),
  (.o,292,185),
  (.o,293,186),
  (.o,294,187),
  (.o,295,188),
  (.o,296,189),
  (.o,297,190),
  (.a,238,241),
  (.o,238,241),
  (.a,300,244),
  (.o,299,301),
  (.a,247,250),
  (.o,247,250),
  (.a,304,253),
  (.o,303,305),
  (.a,268,283),
  (.o,268,283),
  (.a,308,298),
  (.o,307,309),
  (.a,302,306),
  (.o,302,306),
  (.n,311,311),
  (.a,312,313),
  (.a,314,310),
  (.o,314,310),
  (.n,315,315),
  (.a,316,317)]
def C : Circuit := ⟨ops.map mk,318⟩
def mask : Nat := 18446744073709551615
def numStep (w : List Nat) (t : Op) : List Nat :=
  let a := w.getD t.2.1 0
  let b := w.getD t.2.2 0
  w ++ [match t.1 with | .a => a &&& b | .o => a ||| b | .n => a ^^^ mask]
def boolStep (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def sample (w : List Nat) (k : Nat) := w.map (fun a => a.testBit k)
lemma getSample (w : List Nat) (i k : Nat) :
    (sample w k).getD i false = (w.getD i 0).testBit k := by
  induction w generalizing i with
  | nil => simp [sample]
  | cons h t ih => cases i with
    | zero => rfl
    | succ i => exact ih i
theorem allOn : ∀ j : Fin 64, mask.testBit j.val = true := by decide +kernel
lemma step (w : List Nat) (j : Fin 64) (t : Op) :
    boolStep (sample w j.val) (mk t) = sample (numStep w t) j.val := by
  rcases t with ⟨op,a,b⟩
  cases op <;> simp [boolStep,mk,numStep,GateOp.eval,sample,List.map_append,
    show ∀ i,(w.map (fun v => v.testBit j.val)).getD i false=(w.getD i 0).testBit j.val from
      fun i => getSample w i j.val,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,allOn]
lemma run (ts : List Op) (w : List Nat) (j : Fin 64) :
    (ts.map mk).foldl boolStep (sample w j.val) = sample (ts.foldl numStep w) j.val := by
  induction ts generalizing w with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons,List.foldl_cons,step,ih]
def seed (r : Fin 64) : List Nat :=
  List.ofFn (fun i : Fin 64 => if i=r then mask else 0) ++
  List.ofFn (fun i : Fin 64 => 2^i.val)
def bits (q : Fin 64) := (Finset.univ : Finset (Fin 6)).filter (fun i => q.val.testBit i.val)
def G (r j : Fin 64) := ((bits r ∩ bits j).card % 2 == 1)
def table : List Nat := [0, 12297829382473034410, 14757395258967641292, 7378697629483820646, 17361641481138401520, 6510615555426900570, 4340410370284600380, 10851025925711500950, 18374966859414961920, 6172840429334713770, 3732415143318664140, 11053691001366813030, 1148435428713435120, 11915017572901889370, 14068334001739580220, 7608384715226507670, 18446462603027742720, 6149008514797120170, 3689517697150995660, 11067990150089369190, 1085350949055099120, 11936045732788001370, 14106184689534581820, 7595767819294840470, 72056494543077120, 12273810550958675370, 14714161362241795020, 7393108928392436070, 17298062221247451120, 6531808642057217370, 4378557926219170620, 10838310073733310870, 18446744069414584320, 6148914692668172970, 3689348817318890700, 11068046443366737510, 1085102596360827120, 11936128517019425370, 14106333701151145020, 7595718148755986070, 71777218556133120, 12273903642954323370, 14714328927833961420, 7393053073195047270, 17298308641235931120, 6531726502061057370, 4378410074226082620, 10838359357731006870, 281474976645120, 12297735557480819370, 14757226373981654220, 7378753924479149670, 17361393120864891120, 6510698342184737370, 4340559386448706620, 10850976253656798870, 18374687574905061120, 6172933524171347370, 3732582714024604620, 11053635144464832870, 1148681856222171120, 11914935430398977370, 14068186145234338620, 7608434000728254870]
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
theorem bitsPow : ∀ j i : Fin 64, (2^i.val : Nat).testBit j.val = decide (i=j) := by decide +kernel
theorem starts (r j : Fin 64) : sample (seed r) j.val = oneEach r j := by
  simp only [sample,seed,oneEach,List.map_append,List.map_ofFn,Function.comp_def]
  congr 1
  · congr 1; funext i; by_cases e : i = r <;> simp [e,allOn]
  · congr 1; funext i; exact bitsPow j i
def check (r : Fin 64) : Prop := (ops.foldl numStep (seed r)).getD 318 0 = table.getD r.val 0 ∧
  ∀ j : Fin 64, (table.getD r.val 0).testBit j.val = G r j
instance (r : Fin 64) : Decidable (check r) := by unfold check; infer_instance
private theorem check0 : check 0 := by decide +kernel
private theorem check1 : check 1 := by decide +kernel
private theorem check2 : check 2 := by decide +kernel
private theorem check3 : check 3 := by decide +kernel
private theorem check4 : check 4 := by decide +kernel
private theorem check5 : check 5 := by decide +kernel
private theorem check6 : check 6 := by decide +kernel
private theorem check7 : check 7 := by decide +kernel
private theorem check8 : check 8 := by decide +kernel
private theorem check9 : check 9 := by decide +kernel
private theorem check10 : check 10 := by decide +kernel
private theorem check11 : check 11 := by decide +kernel
private theorem check12 : check 12 := by decide +kernel
private theorem check13 : check 13 := by decide +kernel
private theorem check14 : check 14 := by decide +kernel
private theorem check15 : check 15 := by decide +kernel
private theorem check16 : check 16 := by decide +kernel
private theorem check17 : check 17 := by decide +kernel
private theorem check18 : check 18 := by decide +kernel
private theorem check19 : check 19 := by decide +kernel
private theorem check20 : check 20 := by decide +kernel
private theorem check21 : check 21 := by decide +kernel
private theorem check22 : check 22 := by decide +kernel
private theorem check23 : check 23 := by decide +kernel
private theorem check24 : check 24 := by decide +kernel
private theorem check25 : check 25 := by decide +kernel
private theorem check26 : check 26 := by decide +kernel
private theorem check27 : check 27 := by decide +kernel
private theorem check28 : check 28 := by decide +kernel
private theorem check29 : check 29 := by decide +kernel
private theorem check30 : check 30 := by decide +kernel
private theorem check31 : check 31 := by decide +kernel
private theorem check32 : check 32 := by decide +kernel
private theorem check33 : check 33 := by decide +kernel
private theorem check34 : check 34 := by decide +kernel
private theorem check35 : check 35 := by decide +kernel
private theorem check36 : check 36 := by decide +kernel
private theorem check37 : check 37 := by decide +kernel
private theorem check38 : check 38 := by decide +kernel
private theorem check39 : check 39 := by decide +kernel
private theorem check40 : check 40 := by decide +kernel
private theorem check41 : check 41 := by decide +kernel
private theorem check42 : check 42 := by decide +kernel
private theorem check43 : check 43 := by decide +kernel
private theorem check44 : check 44 := by decide +kernel
private theorem check45 : check 45 := by decide +kernel
private theorem check46 : check 46 := by decide +kernel
private theorem check47 : check 47 := by decide +kernel
private theorem check48 : check 48 := by decide +kernel
private theorem check49 : check 49 := by decide +kernel
private theorem check50 : check 50 := by decide +kernel
private theorem check51 : check 51 := by decide +kernel
private theorem check52 : check 52 := by decide +kernel
private theorem check53 : check 53 := by decide +kernel
private theorem check54 : check 54 := by decide +kernel
private theorem check55 : check 55 := by decide +kernel
private theorem check56 : check 56 := by decide +kernel
private theorem check57 : check 57 := by decide +kernel
private theorem check58 : check 58 := by decide +kernel
private theorem check59 : check 59 := by decide +kernel
private theorem check60 : check 60 := by decide +kernel
private theorem check61 : check 61 := by decide +kernel
private theorem check62 : check 62 := by decide +kernel
private theorem check63 : check 63 := by decide +kernel
theorem checks (p : Fin 64) : check p := by
  fin_cases p
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
theorem upper : FanInTwo C ∧ Represents G C ∧ C.size = 191 := by
  refine ⟨?_,?_,by decide⟩
  · intro g hg
    change g ∈ ops.map mk at hg
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hg
    rcases t with ⟨o,a,b⟩
    cases o <;> simp [mk]
  · intro r j
    rw [← starts r j]
    change ((ops.map mk).foldl boolStep (sample (seed r) j.val)).getD 318 false = G r j
    rw [run,getSample,(checks r).1,(checks r).2]
end CrossUpper
