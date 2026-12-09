import Mathlib
import Std.Tactic.BVDecide

namespace Choice805.Orbit
abbrev V := Fin 12
abbrev S := Finset V
abbrev Pick := Fin 4 → Fin 3
def word (s : Pick) : S := Finset.univ.image (fun b => finProdFinEquiv (b,s b))
def legal (s : Pick) : Prop := (∑ b, (s b : ℕ)) % 3 = 0
def zeroWord : S := {0,3,6,9}
def move (e : V ≃ V) (x : S) : S := x.image e
def mask (s : S) : Nat := ∑ i ∈ s, 2^i.val
def legalWords : Finset S := {
  ({0,3,6,9} : S),
  ({0,3,7,11} : S),
  ({0,3,8,10} : S),
  ({0,4,6,11} : S),
  ({0,4,7,10} : S),
  ({0,4,8,9} : S),
  ({0,5,6,10} : S),
  ({0,5,7,9} : S),
  ({0,5,8,11} : S),
  ({1,3,6,11} : S),
  ({1,3,7,10} : S),
  ({1,3,8,9} : S),
  ({1,4,6,10} : S),
  ({1,4,7,9} : S),
  ({1,4,8,11} : S),
  ({1,5,6,9} : S),
  ({1,5,7,11} : S),
  ({1,5,8,10} : S),
  ({2,3,6,10} : S),
  ({2,3,7,9} : S),
  ({2,3,8,11} : S),
  ({2,4,6,9} : S),
  ({2,4,7,11} : S),
  ({2,4,8,10} : S),
  ({2,5,6,11} : S),
  ({2,5,7,10} : S),
  ({2,5,8,9} : S)}
def representatives : Finset S := {
  ({0,1,2,3,4,5,6,7} : S),
  ({0,1,2,3,4,5,7,8} : S),
  ({0,1,2,3,4,5,6,9} : S),
  ({0,1,2,3,4,5,7,9} : S),
  ({0,1,2,3,4,6,7,9} : S),
  ({0,1,2,3,5,6,7,9} : S),
  ({0,1,2,4,5,6,7,9} : S),
  ({0,1,2,4,5,7,8,9} : S),
  ({0,1,2,3,4,5,7,10} : S),
  ({0,1,2,3,4,6,7,10} : S),
  ({0,1,2,3,5,6,7,10} : S),
  ({0,1,2,4,5,6,7,10} : S),
  ({0,1,2,3,4,5,8,10} : S),
  ({0,1,2,3,5,6,8,10} : S),
  ({0,1,2,4,5,6,8,10} : S),
  ({0,1,2,4,5,7,8,10} : S),
  ({0,1,3,4,6,7,9,10} : S),
  ({0,2,3,4,6,7,9,10} : S),
  ({1,2,3,4,6,7,9,10} : S),
  ({0,2,3,5,6,7,9,10} : S),
  ({1,2,3,5,6,7,9,10} : S),
  ({1,2,4,5,6,7,9,10} : S),
  ({1,2,4,5,6,8,9,10} : S),
  ({1,2,4,5,7,8,9,10} : S),
  ({1,2,4,5,7,8,10,11} : S)}
private def forward : Fin 75 → Nat := ![
  205163983024656,171143312192016,186601419584016,171147840934416,186605193351696,205155677196816,186609722278416,205159451148816,171139535290896,171147842040066,186605194457346,205155678302466,186609723199746,205159452070146,171139536212226,205163980996866,171143310164226,186601417556226,186609724305441,205159453175841,171139537317921,205163981918241,171143311085601,186601418477601,171147840012321,186605192429601,205155676274721,205163983024656,188667281092896,148896472117776,132399770186016,205150245839376,188653543907616,92615224025616,76118522093856,148868997747216,132372295815456,92601486840336,76104784908576,205163979670851,188667277739091,148896468763971,132399766832211,205136505300291,188639803368531,36333972579651,19837270647891,148855257208131,132358555276371,36320235394371,19823533462611,205150239131766,188653537200006,92615217318006,76118515386246,205136501946486,188639800014726,36333969225846,19837267294086,92574005762166,76077303830406,36306494855286,19809792923526,148868987685801,132372285754041,92601476778921,76104774847161,148855250500521,132358548568761,36320228686761,19823526755001,92574002408361,76077300476601,36306491501481,19809789569721]
private def backward : Fin 75 → Nat := ![
  205163983024656,186601419584016,171143312192016,186609722278416,171139535290896,205159451148816,171147840934416,205155677196816,186605193351696,186609724305441,171139537317921,205159453175841,171147840012321,205155676274721,186605192429601,205163981918241,186601418477601,171143311085601,171147842040066,205155678302466,186605194457346,205163980996866,186601417556226,171143310164226,186609723199746,171139536212226,205159452070146,205163983024656,188667281092896,148896472117776,132399770186016,205150245839376,188653543907616,148868997747216,132372295815456,92615224025616,76118522093856,92601486840336,76104784908576,205163979670851,188667277739091,148896468763971,132399766832211,205150239131766,188653537200006,148868987685801,132372285754041,92615217318006,76118515386246,92601476778921,76104774847161,205136505300291,188639803368531,148855257208131,132358555276371,205136501946486,188639800014726,148855250500521,132358548568761,92574005762166,76077303830406,92574002408361,76077300476601,36333972579651,19837270647891,36320235394371,19823533462611,36333969225846,19837267294086,36320228686761,19823526755001,36306494855286,19809792923526,36306491501481,19809789569721]

private def atIndex (t : Fin 75 → Nat) (a : Fin 75) (i : V) : V :=
  ⟨((t a >>> (4*i.val)) % 16) % 12, Nat.mod_lt _ (by decide)⟩
private theorem permutationTable : ∀ (a : Fin 75) (i : V),
    atIndex backward a (atIndex forward a i) = i ∧
    atIndex forward a (atIndex backward a i) = i := by
  set_option maxHeartbeats 0 in decide +kernel

def action (a : Fin 75) : V ≃ V where
  toFun := atIndex forward a
  invFun := atIndex backward a
  left_inv i := (permutationTable a i).1
  right_inv i := (permutationTable a i).2

theorem catalogue_size : legalWords.card = 27 ∧ representatives.card = 25 := by decide +kernel

private theorem drawnWords : (Finset.univ.filter (fun s : Pick => (∑ b,(s b : ℕ)) % 3 = 0)).image word = legalWords := by
  set_option maxRecDepth 20000 in decide +kernel

theorem word_iff (w : S) :
    w ∈ legalWords ↔ ∃ s : Pick, legal s ∧ word s = w := by
  rw [← drawnWords]
  simp [legal]

private def wordList : List S := [
  ({0,3,6,9} : S),
  ({0,3,7,11} : S),
  ({0,3,8,10} : S),
  ({0,4,6,11} : S),
  ({0,4,7,10} : S),
  ({0,4,8,9} : S),
  ({0,5,6,10} : S),
  ({0,5,7,9} : S),
  ({0,5,8,11} : S),
  ({1,3,6,11} : S),
  ({1,3,7,10} : S),
  ({1,3,8,9} : S),
  ({1,4,6,10} : S),
  ({1,4,7,9} : S),
  ({1,4,8,11} : S),
  ({1,5,6,9} : S),
  ({1,5,7,11} : S),
  ({1,5,8,10} : S),
  ({2,3,6,10} : S),
  ({2,3,7,9} : S),
  ({2,3,8,11} : S),
  ({2,4,6,9} : S),
  ({2,4,7,11} : S),
  ({2,4,8,10} : S),
  ({2,5,6,11} : S),
  ({2,5,7,10} : S),
  ({2,5,8,9} : S)]
private theorem list_word (w : S) : w ∈ wordList ↔ w ∈ legalWords := by
  have h : wordList.toFinset = legalWords := by decide +kernel
  rw [← h]; simp
private def carries (f : V ≃ V) : Bool :=
  wordList.all fun w => decide (move f w ∈ legalWords)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem carriesAll : ∀ a : Fin 75, carries (action a) = true ∧ carries (action a).symm = true := by
  decide +kernel

private theorem from_carries {f : V ≃ V} (h : carries f=true) (w : S) (hw : w ∈ legalWords) :
    move f w ∈ legalWords :=
  of_decide_eq_true (List.all_eq_true.mp h w ((list_word _).mpr hw))

private theorem action_word (a : Fin 75) (w : S) (hw : w ∈ legalWords) :
    move (action a) w ∈ legalWords ∧ move (action a).symm w ∈ legalWords :=
  ⟨from_carries (carriesAll a).1 w hw,from_carries (carriesAll a).2 w hw⟩

private theorem toZero : wordList.all (fun w =>
    (List.finRange 75).any fun a => decide (move (action a) w = zeroWord)) = true := by
  set_option maxRecDepth 20000 in decide +kernel

private theorem bring_zero (w : S) (hw : w ∈ legalWords) : ∃ a : Fin 75, move (action a) w = zeroWord := by
  obtain ⟨a,_,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp toZero w ((list_word _).mpr hw))
  exact ⟨a,of_decide_eq_true hit⟩
private def choices : Fin 128 → Nat := ![
  5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5942266788164415747065201467568364708639387823939645127940098149787,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,6574140538175758867252709633670387302552758396342939795465964015003,5771455720643167334588248455155460306718261681066544110830979829147,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5751542534983057312321698216506260936482732219167086178599900204443,5731642204827301373669365412201023844001597633138546905431476194715,5942266788164415747065201467568364708639387823939645127940098149787,5942266788164415747065201467568364708639387823939645127940098149787,5753200895829370310132395891526836571161682307405371338570303196571,6574140538175758867252709633670387302552758396342939795465964015003,5751709665955312850390375726317548755028990188948676995223336177051,5758175978368309303564488916588563475198532572120226818481512172955,5731644715816264472290995180674748802655184826870858516308555124123,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,6152891371501530120461037522935705573277178014740743350448720104859,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5751542534983057312321698216506260936482732219167086178599900204443,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,6574140538175758867252709633670387302552758396342939795465964015003,5751542544398709915401719362259945071294231843320619345295951973787,6574140538175758867252709633670387302552758396342939795465964015003,5751696810450958778468171390620809985163350804021385884986151194011,5758175978368309303564488916588563637457809401333590210059522461083,5731644615383211391931749261662414166163184381568220541403961675163,5731642204827301373669365412201023844001597633138546905431476194715,6152891371501530120461037522935705573277178014740743350448720104859,6152891371501530120461037522935705573277178014740743350448720104859,5754859256675683307943093566547412205840632395643656498540706188699,6152891371501530120461037522935705573277178014740743350448720104859,5754859256675683307943093566547412205840632395643656498540706188699,5731642204827301397053391609495470859779108615025802003082417458587,5731645921093932137954680725765105332717263798284397528243713265051,6363515954838644493856873578303046437914968205541841572957342059931,5756671883574245168820243269928852754388701444582708198201308401051,5738275657628205979684190356684234025417653101188848260834610564507,5731646121961187670331141388602619450045372886001948578094598507931,5738429923680454842750642385045098777027495232676251408946799496603,5731645921093932137956821727972593171528578257847124753645675400603,5731646322853154693756858665567555823788441418876566853757358755227,5731642204827314842868512202891297473008769557955474268124764097947,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,5731642204827301373669365412201023844001597633138546905431476194715,6363515954838644493856873578303046437914968205541841572957342059931,5731642204827301373669365412201023844001597633138546905431476194715,5942266788164415747065201467568364708639387823939645127940098149787,5942266788164415747065201467568364708639387823939645127940098149787,5753355161881619173198847919887701485030801268106137878260502416795,5731642204827301373669365412201023844001597633138546905431476194715,5942266788164415747065201467568364708639387823939645127940098149787,5942266788164415747065201467568364708639387823939645127940098149787,5753200895829370310132395891526836571161682307405371338570303196571,6784765121512873240648545689037728167190548587144038017974585970075,5753355171297271776278869065641385619842300892259671044956554186139,5759988605266871164441638619970004023746601621059278518142114385307,5731644715823017030790771477429221368810529283050357945564383333787,5731642204827301373669365412201023844001597633138546905431476194715,6363515954838644493856873578303046437914968205541841572957342059931,6363515954838644493856873578303046437914968205541841572957342059931,5756517617521996305753791241567987840519582483881941658511109180827,6995389704849987614044381744405069031828338777945136240483207925147,5754859266091335911023114712301096340652132019797189665236757958043,5741592379320831975305585706725385254210734070362077732880913976731,5731645921106239992792415288689238732389800794529604526446576323995,6363515954838644493856873578303046437914968205541841572957342059931,5756517617521996305753791241567987840519582483881941658511109180827,5733454831725863255007538038215105409660531169318924271853144296859,5731645921093980028463347164725848375933344805394372301540894887323,5740242562348582454554815245956838495423292317161290136087591046555,5731645921093980028465488166933336214702569303621396597596286799259,5731646322877722512896365076996541972527203464163660144811432136091,5731642204827315217012931359603109147149901820017147238930991992219,5731642204827301373669365412201023844001597633138546905431476194715,6152891371501530120461037522935705573277178014740743350448720104859,6995389704849987614044381744405069031828338777945136240483207925147,5755026387647938846011771076358700024386890365425247315164142161307,6995389704849987614044381744405069031828338777945136240483207925147,5755013532143584774089566740661961254521250980497956204926957178267,5741746645373080838372037735086250046385395409152821728887605480859,5731646121973543415674866159506207576823271687588858405854042836379,7206014288187101987440217799772409896466128968746234462991829880219,5756671892989897771900264415682536889200201068736241364897360170395,5743559284041208450176210595997989764781192493637860456028397030811,5731646121973591306183532598466950619997262733363130249804654235035,5745217642533608288447893160594726694275881850326700814811181534619,5731645921093932137959141136141669255560231948347253448055403761051,5731646724612377249103031011106595092386036438313340273395484773787,5731642204827314842868512202891297473008769562723957611178708356507,6995389704849987614044381744405069031828338777945136240483207925147,5774772442335793330209643805196611576076161857543114430771785813403,5761492700060935299185884266629714744556432748596797138422318157211,5731644916695875750009039612208363207949878256612592168516922559899,5761492700060935299185884266629714906815709577810160530000328445339,5731644816262822669649793693196028571457877811309954193612329110939,5731646523732765971474903097101170229083134848618300505965726191003,5731642204827315591157353304078211821079589436267613186290518248859,5763305326959497160063033970011155293104501797535848838082920369563,5731644916702628308508815908962835774105222712792091597772750769563,5731646523757333790614409508530156377821896893905393797019799571867,5731642204827315965301772460790023495220721698329286157096746143131,5731646925491988526821075442640209497680729868055073925603852209563,5731642204827315591157353304078211821079589441036096529344462507419,5731642204827317836023852911733393502829250628604742655571151736219,5731642204827301373669365412201252305063373165557444839010527552539]

private def chooseAction (u : S) : Fin 75 :=
  let m := mask u
  ⟨((choices ⟨(m/32)%128, by omega⟩ >>> (7 * (m%32))) % 128) % 75, by omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem normalize_support : ∀ u : S, u.card=8 →
    move (action (chooseAction u)) zeroWord = zeroWord ∧
    move (action (chooseAction u)) u ∈ representatives := by
  decide +kernel

theorem move_trans (f g : V ≃ V) (x : S) :
    move (f.trans g) x = move g (move f x) := by simp [move, Finset.image_image, Function.comp_def]

theorem move_card (f : V ≃ V) (x : S) : (move f x).card = x.card :=
  Finset.card_image_of_injective _ f.injective

theorem geometry (e u : S) (he : e ∈ legalWords) (hu : u.card=8) :
    ∃ f : V ≃ V, move f e = zeroWord ∧ move f u ∈ representatives ∧
      (∀ w ∈ legalWords, move f w ∈ legalWords) ∧
      (∀ w ∈ legalWords, move f.symm w ∈ legalWords) := by
  obtain ⟨a,ha⟩ := bring_zero e he
  let v := move (action a) u
  let b := chooseAction v
  have h := normalize_support v ((move_card _ _).trans hu)
  refine ⟨(action a).trans (action b), ?_, ?_, ?_, ?_⟩
  · rw [move_trans, ha]
    exact h.1
  · rw [move_trans]
    exact h.2
  · intro w hw
    rw [move_trans]
    exact (action_word b _ (action_word a w hw).1).1
  · intro w hw
    change move ((action b).symm.trans (action a).symm) w ∈ legalWords
    rw [move_trans]
    exact (action_word a _ (action_word b w hw).2).2

end Choice805.Orbit

namespace PEqualNP.MetaComplexity

/-- A de Morgan formula on `n` inputs: a literal `lit i b` (the input `i` when `b` is true, its
negation when `b` is false), or the AND or the OR of two formulas. -/
inductive DMFormula (n : ℕ) : Type
  | lit : Fin n → Bool → DMFormula n
  | and : DMFormula n → DMFormula n → DMFormula n
  | or : DMFormula n → DMFormula n → DMFormula n

/-- The value of a formula at the input `x`. -/
def DMFormula.eval {n : ℕ} : DMFormula n → (Fin n → Bool) → Bool
  | DMFormula.lit i b, x => if b then x i else !x i
  | DMFormula.and φ ψ, x => φ.eval x && ψ.eval x
  | DMFormula.or φ ψ, x => φ.eval x || ψ.eval x

/-- The number of leaves of a formula, every occurrence of a literal counted. -/
def DMFormula.leaves {n : ℕ} : DMFormula n → ℕ
  | DMFormula.lit _ _ => 1
  | DMFormula.and φ ψ => φ.leaves + ψ.leaves
  | DMFormula.or φ ψ => φ.leaves + ψ.leaves

end PEqualNP.MetaComplexity
namespace PEqualNP.ReadOnceFormula

/-- The operation of an inner node: AND or OR. -/
inductive Op where
  | and
  | or
  deriving DecidableEq, Repr

/-- A monotone formula on `n` variables: a leaf reads variable `i`; a node applies AND or OR to
two subformulas. No constants. -/
inductive Formula (n : ℕ) where
  | leaf (i : Fin n)
  | node (o : Op) (l r : Formula n)
  deriving DecidableEq, Repr

namespace Formula

variable {n : ℕ}

/-- The value of `φ` at the point `y`. -/
def eval : Formula n → (Fin n → Bool) → Bool
  | leaf i, y => y i
  | node Op.and l r, y => l.eval y && r.eval y
  | node Op.or l r, y => l.eval y || r.eval y

/-- The variables of the leaves of `φ`, left to right, with repetitions. -/
def leaves : Formula n → List (Fin n)
  | leaf i => [i]
  | node _ l r => l.leaves ++ r.leaves

end Formula
end PEqualNP.ReadOnceFormula

namespace Choice805.Orbit
open PEqualNP.MetaComplexity PEqualNP.ReadOnceFormula
abbrev D := DMFormula 12
abbrev M := Formula 12
def input (x : S) (i : V) := decide (i ∈ x)
def band (x : S) := 4 ≤ x.card ∧ x.card ≤ 6
def good (x : S) := ∃ w ∈ legalWords, w ⊆ x

theorem moved_mem (f : V ≃ V) (x : S) (i : V) :
    f i ∈ move f x ↔ i ∈ x := by
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    exact f.injective eq ▸ hj
  · exact fun h => Finset.mem_image.mpr ⟨i,h,rfl⟩

theorem undo (f : V ≃ V) (x : S) : move f.symm (move f x) = x := by
  simp [move, Finset.image_image, Function.comp_def]

theorem move_surj (f : V ≃ V) (y : S) : ∃ x, move f x = y :=
  ⟨move f.symm y, undo f.symm y⟩

theorem moved_band (f : V ≃ V) (x : S) : band (move f x) ↔ band x := by
  simp [band, move_card]

theorem moved_compl (f : V ≃ V) (x : S) :
    move f (Finset.univ \ x) = Finset.univ \ move f x := by
  ext j
  obtain ⟨i,rfl⟩ := f.surjective j
  simp only [moved_mem, Finset.mem_sdiff, Finset.mem_univ, true_and]

theorem moved_erase (f : V ≃ V) (x : S) (i : V) :
    move f (x.erase i) = (move f x).erase (f i) := by
  ext j
  obtain ⟨k,rfl⟩ := f.surjective j
  simp [moved_mem, Finset.mem_erase]

def Hom (f : V ≃ V) := ∀ w ∈ legalWords, move f w ∈ legalWords

theorem move_good (f : V ≃ V) (h : Hom f) {x : S} (hx : good x) : good (move f x) := by
  obtain ⟨w,hw,sub⟩ := hx
  exact ⟨move f w,h w hw,Finset.image_subset_image sub⟩

def dmMap (f : V ≃ V) : D → D
  | .lit i s => .lit (f i) s
  | .and a b => .and (dmMap f a) (dmMap f b)
  | .or a b => .or (dmMap f a) (dmMap f b)

def mMap (f : V ≃ V) : M → M
  | .leaf i => .leaf (f i)
  | .node op a b => .node op (mMap f a) (mMap f b)

theorem dm_size (f : V ≃ V) (t : D) : (dmMap f t).leaves = t.leaves := by
  induction t <;> simp_all [dmMap, DMFormula.leaves]

theorem m_size (f : V ≃ V) (t : M) : (mMap f t).leaves.length = t.leaves.length := by
  induction t <;> simp_all [mMap, Formula.leaves]

theorem dm_undo (f : V ≃ V) (t : D) : dmMap f.symm (dmMap f t) = t := by
  induction t <;> simp_all [dmMap]

theorem dm_eval (f : V ≃ V) (t : D) (x : S) :
    (dmMap f t).eval (input (move f x)) = t.eval (input x) := by
  induction t <;> simp_all [dmMap, DMFormula.eval, input, moved_mem]

theorem m_eval (f : V ≃ V) (t : M) (x : S) :
    (mMap f t).eval (input (move f x)) = t.eval (input x) := by
  induction t with
  | leaf i => simp [mMap, Formula.eval, input, moved_mem]
  | node op a b ha hb => cases op <;> simp [mMap, Formula.eval, ha, hb]

def pool (s : Bool) : D → S
  | .lit i b => if b=s then {i} else ∅
  | .and a b | .or a b => pool s a ∪ pool s b

theorem pool_map (f : V ≃ V) (s : Bool) (t : D) :
    pool s (dmMap f t) = move f (pool s t) := by
  induction t with
  | lit i b => by_cases h : b=s <;> simp [pool, dmMap, move, h]
  | and a b ha hb => simp [pool, dmMap, ha, hb, move, Finset.image_union]
  | or a b ha hb => simp [pool, dmMap, ha, hb, move, Finset.image_union]

def splitEval : D → S → S → Bool
  | .lit i true, p, _ => decide (i ∈ p)
  | .lit i false, _, n => decide (i ∈ n)
  | .and a b, p, n => splitEval a p n && splitEval b p n
  | .or a b, p, n => splitEval a p n || splitEval b p n

theorem split_map (f : V ≃ V) (t : D) (p n : S) :
    splitEval (dmMap f t) (move f p) (move f n) = splitEval t p n := by
  induction t with
  | lit i b => cases b <;> simp [dmMap, splitEval, moved_mem]
  | and a b ha hb => simp [dmMap, splitEval, ha, hb]
  | or a b ha hb => simp [dmMap, splitEval, ha, hb]

def Sound (t : D) := ∀ x, band x → t.eval (input x) = true → good x
def HasFive (t : D) := ∃ x : S, x.card = 5 ∧ t.eval (input x) = true
def Covers (t : D) (r : M) := ∀ x, band x →
  (t.eval (input x) = true → r.eval (input x) = true) ∧
  (r.eval (input x) = true → good x)

def ExceptionalAt (t : D) (e : S) :=
  ∃ i ∈ e, splitEval t (e.erase i) (Finset.univ \ e) = true

structure Branch (e u : S) (t : D) : Prop where
  size : t.leaves = 16
  positives : pool true t = u
  negatives : pool false t = Finset.univ \ e
  sound : Sound t
  five : HasFive t
  exceptional : ExceptionalAt t e

def LocalCase (e u : S) (k : ℕ) := ∀ t : D, Branch e u t →
  ∃ r : M, Covers t r ∧ r.leaves.length ≤ k

theorem branch_map (f : V ≃ V) (h : Hom f) {e u : S} {t : D} (ht : Branch e u t) :
    Branch (move f e) (move f u) (dmMap f t) := by
  constructor
  · exact (dm_size f t).trans ht.size
  · rw [pool_map, ht.positives]
  · rw [pool_map, ht.negatives, moved_compl]
  · intro y hy why
    obtain ⟨x,rfl⟩ := move_surj f y
    have ok := ht.sound x ((moved_band f x).mp hy) (by simpa only [dm_eval] using why)
    exact move_good f h ok
  · obtain ⟨x,cx,ok⟩ := ht.five
    exact ⟨move f x,(move_card f x).trans cx,(dm_eval f t x).trans ok⟩
  · obtain ⟨i, hi, hit⟩ := ht.exceptional
    refine ⟨f i,(moved_mem f e i).mpr hi,?_⟩
    rw [← moved_erase, ← moved_compl, split_map]
    exact hit

theorem cover_map (f : V ≃ V) (h : Hom f) {t : D} {r : M} (hc : Covers t r) :
    Covers (dmMap f t) (mMap f r) := by
  intro y hy
  obtain ⟨x,rfl⟩ := move_surj f y
  obtain ⟨yes,no⟩ := hc x ((moved_band f x).mp hy)
  rw [dm_eval, m_eval]
  exact ⟨yes,fun hr => move_good f h (no hr)⟩

theorem transfer (f : V ≃ V) (hf : Hom f) (hb : Hom f.symm)
    (e u : S) (k : ℕ) (h : LocalCase (move f e) (move f u) k) :
    LocalCase e u k := by
  intro t ht
  obtain ⟨r,hc,sz⟩ := h (dmMap f t) (branch_map f hf ht)
  refine ⟨mMap f.symm r,?_,(m_size f.symm r).le.trans sz⟩
  simpa only [dm_undo] using cover_map f.symm hb hc

end Choice805.Orbit

namespace Choice805.Orbit
open PEqualNP.MetaComplexity PEqualNP.ReadOnceFormula

theorem all_eight (k : ℕ) (hc : ∀ v ∈ representatives, LocalCase zeroWord v k)
    (e u : S) (he : e ∈ legalWords) (hu : u.card = 8) : LocalCase e u k := by
  obtain ⟨f,h0,hr,fw,bw⟩ := geometry e u he hu
  apply transfer f fw bw e u k
  rw [h0]
  exact hc _ hr

theorem good_encoding (a : S) : good a ↔
    ∃ s : Pick, (∑ b,(s b : ℕ))%3=0 ∧ ∀ b, input a (finProdFinEquiv (b,s b))=true := by
  constructor
  · rintro ⟨w, hw, sub⟩
    obtain ⟨s, hs, rfl⟩ := (word_iff w).mp hw
    refine ⟨s, hs, ?_⟩
    intro b
    have hb : finProdFinEquiv (b,s b) ∈ word s := Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩
    simpa [input] using sub hb
  · rintro ⟨s, hs, all⟩
    refine ⟨word s,(word_iff _).mpr ⟨s,hs,rfl⟩,?_⟩
    intro i hi
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hi
    simpa [input] using all b

def active (x : V → Bool) : S := Finset.univ.filter (fun i => x i = true)

theorem input_active (x : V → Bool) : input (active x) = x := by
  funext i
  cases h : x i <;> simp [active, input, h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem board_weight : ∀ a : S, (∑ i, ((input a i).toNat)) = a.card := by
  decide +kernel

theorem at_posted_inputs
    (catalogue : ∀ v ∈ representatives, LocalCase zeroWord v 15)
    (e u : S) (he : e ∈ legalWords) (hu : u.card = 8) (t : D) (ht : Branch e u t) :
    ∃ r : PEqualNP.ReadOnceFormula.Formula (4*3), r.leaves.length ≤ 15 ∧
      ∀ x : Fin (4*3) → Bool, (∑ i, (x i).toNat) ∈ Finset.Icc 4 6 →
        (t.eval x=true → r.eval x=true) ∧ (r.eval x=true →
          ∃ s : Fin 4 → Fin 3, (∑ b,(s b:ℕ))%3=0 ∧
            ∀ b : Fin 4, x (finProdFinEquiv (b,s b))=true) := by
  obtain ⟨r,cost,cap⟩ := all_eight 15 catalogue e u he hu t ht
  refine ⟨r,cap,?_⟩
  intro x hx
  have c := board_weight (active x)
  rw [input_active] at c
  have b : band (active x) := by
    simpa only [band, ← c, Finset.mem_Icc] using hx
  obtain ⟨first,second⟩ := cost (active x) b
  rw [input_active] at first second
  refine ⟨first,?_⟩
  intro h
  simpa only [input_active] using (good_encoding _).mp (second h)

def Trace : D → S → S → Prop
  | .lit i true,p,q => p={i} ∧ q=∅
  | .lit i false,p,q => p=∅ ∧ q={i}
  | .and l r,p,q => ∃ a b c d, Trace l a b ∧ Trace r c d ∧ p=a∪c ∧ q=b∪d
  | .or l r,p,q => Trace l p q ∨ Trace r p q

theorem trace_iff (f : D) (A B : S) :
    splitEval f A B=true ↔ ∃ p q, Trace f p q ∧ p⊆A ∧ q⊆B := by
  induction f with
  | lit i sign => cases sign <;> simp [splitEval,Trace]
  | and l r il ir =>
    rw [splitEval,Bool.and_eq_true,il,ir]
    constructor
    · rintro ⟨⟨a,b,hl,ha,hb⟩,c,d,hr,hc,hd⟩
      exact ⟨a∪c,b∪d,⟨a,b,c,d,hl,hr,rfl,rfl⟩,Finset.union_subset ha hc,Finset.union_subset hb hd⟩
    · rintro ⟨p,q,⟨a,b,c,d,l,r,rfl,rfl⟩,h1,h2⟩
      exact ⟨⟨a,b,l,Finset.subset_union_left.trans h1,Finset.subset_union_left.trans h2⟩,
             ⟨c,d,r,Finset.subset_union_right.trans h1,Finset.subset_union_right.trans h2⟩⟩
  | or l r il ir =>
    rw [splitEval,Bool.or_eq_true,il,ir]
    constructor
    · rintro (⟨p,q,h,a,b⟩|⟨p,q,h,a,b⟩)
      · exact ⟨p,q,Or.inl h,a,b⟩
      · exact ⟨p,q,Or.inr h,a,b⟩
    · rintro ⟨p,q,(h|h),a,b⟩
      · exact Or.inl ⟨p,q,h,a,b⟩
      · exact Or.inr ⟨p,q,h,a,b⟩


private theorem ordinary_eval (t : D) (x : S) :
    t.eval (input x) = splitEval t x (Finset.univ \ x) := by
  induction t with
  | lit i b => cases b <;> simp [DMFormula.eval,splitEval,input]
  | and a b ha hb => simp [DMFormula.eval,splitEval,ha,hb]
  | or a b ha hb => simp [DMFormula.eval,splitEval,ha,hb]

end Choice805.Orbit


namespace PEqualNP.Outside.L_clb_805_aux.TraceBand
abbrev V := Fin 12
abbrev S := Finset V
abbrev Pick := Fin 4 → Fin 3
def word (s : Pick) : S := Finset.univ.image (fun b => finProdFinEquiv (b,s b))
def legal (s : Pick) : Prop := (∑ b, (s b : ℕ))%3=0
def Good (A : S) : Prop := ∃ s : Pick, legal s ∧ word s ⊆ A
def input (A : S) (v : V) := decide (v∈A)

theorem encoding (A : S) : Good A ↔
    ∃ s : Fin 4 → Fin 3, (∑ b,(s b : ℕ))%3=0 ∧ ∀ b,input A (finProdFinEquiv (b,s b))=true := by
  simp [Good,legal,word,input,Finset.image_subset_iff]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem weights : ∀ s : Pick, (word s).card=4 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem separated : ∀ s t : Pick, (∑ b,(s b:ℕ))%3=0 → (∑ b,(t b:ℕ))%3=0 →
    3 ≤ ((word s) ∩ (word t)).card → word s = word t := by decide

theorem four {A : S} (ha : A.card=4) (g : Good A) :
    ∃ s, legal s ∧ word s=A := by
  obtain ⟨s,hs,h⟩:=g
  exact ⟨s,hs,Finset.eq_of_subset_of_card_le h (by rw [ha,weights])⟩

theorem near {A B : S} (ha : A.card=4) (hb : B.card=4) (hc : 3 ≤ (A∩B).card)
    (ga : Good A) (gb : Good B) : A=B := by
  obtain ⟨s,ls,rfl⟩:=four ha ga
  obtain ⟨t,lt,rfl⟩:=four hb gb
  exact separated s t ls lt hc

theorem enlarge {A U : S} (sub : A ⊆ U) {k : ℕ} (lo : A.card ≤ k) (hi : k ≤ U.card) :
    ∃ B, A ⊆ B ∧ B ⊆ U ∧ B.card=k := by
  have eq := Finset.card_sdiff_add_card_eq_card sub
  obtain ⟨E,he,ce⟩:=Finset.exists_subset_card_eq (show k-A.card ≤ (U \ A).card by omega)
  have dis : Disjoint A E := Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp (he hb)).2 ha)
  exact ⟨A∪E,Finset.subset_union_left,Finset.union_subset sub (he.trans Finset.sdiff_subset),
    by rw [Finset.card_union_of_disjoint dis,ce];omega⟩

theorem smallEscape {A U : S} (sub : A⊆U) (ha : A.card≤3) (hu : 5≤U.card) :
    ∃ B, A⊆B ∧ B⊆U ∧ B.card=4 ∧ ¬Good B := by
  obtain ⟨T,at',tu,ct⟩:=enlarge sub ha (by omega : 3≤U.card)
  obtain ⟨X,tx,xu,cx⟩:=enlarge tu (by omega : T.card≤4) (by omega : 4≤U.card)
  obtain ⟨j,ju,jx⟩:=Finset.exists_mem_notMem_of_card_lt_card (show X.card<U.card by omega)
  have jt : j∉T:=fun h=> jx (tx h)
  let Y:=insert j T
  have cy : Y.card=4 := by simp [Y,jt,ct]
  by_cases gx : Good X
  · refine ⟨Y,at'.trans (Finset.subset_insert j T),Finset.insert_subset ju tu,cy,?_⟩
    intro gy
    have mid : T⊆X∩Y:=Finset.subset_inter tx (Finset.subset_insert j T)
    have eq:=near cx cy (by have h:=Finset.card_le_card mid;omega) gx gy
    apply jx
    rw [eq]
    exact Finset.mem_insert_self j T
  · exact ⟨X,at'.trans tx,xu,cx,gx⟩

theorem forcePositive {A N X : S} (an : Disjoint A N) (hn : N.card≤7)
    (sub : A⊆X) (hx : X.card≤6)
    (sound : ∀ B : S, A⊆B → Disjoint B N → 4≤B.card → B.card≤6 → Good B) :
    Good X := by
  have small : 4≤A.card := by
    by_contra! h
    let U : S := Finset.univ \ N
    have au : A⊆U := fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp an hi⟩
    have hu : 5≤U.card := by
      have hcard:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
      have hf : (Finset.univ : S).card=12 := by decide
      change 5≤(Finset.univ \ N).card
      omega
    obtain ⟨B,ab,bu,cb,ng⟩:=smallEscape au (by omega) hu
    have bn : Disjoint B N:=Finset.disjoint_left.mpr (fun _ hi => (Finset.mem_sdiff.mp (bu hi)).2)
    exact ng (sound B ab bn (by omega) (by omega))
  obtain ⟨s,hs,sa⟩:=sound A (Finset.Subset.refl _) an small ((Finset.card_le_card sub).trans hx)
  exact ⟨s,hs,sa.trans sub⟩

end PEqualNP.Outside.L_clb_805_aux.TraceBand
namespace PEqualNP.Outside.L_clb_805_aux.TraceBand

def inhabited (p q : S) := ∃ X : S, p⊆X ∧ Disjoint X q ∧ 4≤X.card ∧ X.card≤6
def implicant (p q : S) := ∀ X : S, p⊆X → Disjoint X q → 4≤X.card → X.card≤6 → Good X

theorem classify {p q : S} (real : inhabited p q) :
  implicant p q ↔ Good p ∨ ((Finset.univ \ q).card=4 ∧ Good (Finset.univ \ q)) := by
  obtain ⟨X,px,xq,x4,x6⟩:=real
  have pq : Disjoint p q := xq.mono_left px
  have xu : X⊆Finset.univ \ q := fun i hi => Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _,Finset.disjoint_left.mp xq hi⟩
  constructor
  · intro h
    by_cases hp : 4≤p.card
    · exact Or.inl (h p (Finset.Subset.refl _) pq hp ((Finset.card_le_card px).trans x6))
    · have hn : 8≤q.card := by
        by_contra! small
        have force:=forcePositive (X:=p) pq (by omega) (Finset.Subset.refl p)
          (by omega) h
        obtain ⟨s,_,sub⟩:=force
        have lb:=Finset.card_le_card sub
        rw [weights] at lb
        omega
      have c:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ q)
      have hf : (Finset.univ : S).card=12 := by decide
      have le:=Finset.card_le_card xu
      have eq : X=Finset.univ \ q := Finset.eq_of_subset_of_card_le xu (by omega)
      exact Or.inr ⟨by omega,eq ▸ h X px xq x4 x6⟩
  · intro h Y py yq y4 y6
    rcases h with ⟨s,hs,sp⟩|⟨c,g⟩
    · exact ⟨s,hs,sp.trans py⟩
    · have yu : Y⊆Finset.univ \ q := fun i hi => Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _,Finset.disjoint_left.mp yq hi⟩
      have eq := Finset.eq_of_subset_of_card_le yu (by omega)
      rw [eq]
      exact g

end PEqualNP.Outside.L_clb_805_aux.TraceBand

namespace Choice805.Orbit
open PEqualNP.MetaComplexity PEqualNP.ReadOnceFormula
def SupportCover (e u : S) (r : M) : Prop :=
  r.leaves.length ≤ 15 ∧ r.eval (input e)=true ∧
  (∀ w ∈ legalWords, w⊆u → r.eval (input w)=true) ∧
  (∀ x : S, r.eval (input x)=true → good x)


private theorem words_image : (Finset.univ.filter (fun s : Fin 4 → Fin 3 => (∑ b, (s b : ℕ))%3=0)).image
    PEqualNP.Outside.L_clb_805_aux.TraceBand.word = legalWords := by
  set_option maxRecDepth 20000 in decide +kernel

theorem true_good (x : S) : good x ↔ PEqualNP.Outside.L_clb_805_aux.TraceBand.Good x := by
  unfold good PEqualNP.Outside.L_clb_805_aux.TraceBand.Good PEqualNP.Outside.L_clb_805_aux.TraceBand.legal
  rw [← words_image]
  constructor
  · rintro ⟨w,hw,sub⟩
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨s,(Finset.mem_filter.mp hs).2,sub⟩
  · rintro ⟨s,hs,sub⟩
    exact ⟨PEqualNP.Outside.L_clb_805_aux.TraceBand.word s,Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩,sub⟩

private theorem tracePools {t : D} {p n : S} (tr : Trace t p n) : p⊆pool true t ∧ n⊆pool false t := by
  induction t generalizing p n with
  | lit i b => cases b <;> simp_all [Trace,pool]
  | and a b ha hb =>
    obtain ⟨p1,n1,p2,n2,l,r,rfl,rfl⟩ := tr
    exact ⟨Finset.union_subset_union (ha l).1 (hb r).1,Finset.union_subset_union (ha l).2 (hb r).2⟩
  | or a b ha hb =>
    rcases tr with h | h
    · exact ⟨(ha h).1.trans Finset.subset_union_left,(ha h).2.trans Finset.subset_union_left⟩
    · exact ⟨(hb h).1.trans Finset.subset_union_right,(hb h).2.trans Finset.subset_union_right⟩

private theorem from_dis {a n : S} (h : Disjoint a n) : n ⊆ Finset.univ \ a := by
  intro i hi
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h' => Finset.disjoint_left.mp h h' hi⟩

theorem physical_projection {t : D} {e u x : S} (he : e.card=4) (ht : Branch e u t)
    (hx : band x) (yes : t.eval (input x)=true) :
    x = e ∨ (band (x∩u) ∧ good (x∩u) ∧ t.eval (input (x∩u))=true) := by
  rw [ordinary_eval] at yes
  obtain ⟨p,n,tr,hp,hn⟩ := (trace_iff t x _).mp yes
  have pools := tracePools tr
  rw [ht.positives,ht.negatives] at pools
  have xn : Disjoint x n := Finset.disjoint_left.mpr (fun i hi h => (Finset.mem_sdiff.mp (hn h)).2 hi)
  have inhabited : PEqualNP.Outside.L_clb_805_aux.TraceBand.inhabited p n := ⟨x,hp,xn,hx.1,hx.2⟩
  have imp : PEqualNP.Outside.L_clb_805_aux.TraceBand.implicant p n := by
    intro y py dy lo hi
    apply (true_good _).mp
    apply ht.sound y ⟨lo,hi⟩
    rw [ordinary_eval]
    exact (trace_iff t y _).mpr ⟨p,n,tr,py,from_dis dy⟩
  rcases (PEqualNP.Outside.L_clb_805_aux.TraceBand.classify inhabited).mp imp with norm | ex
  · right
    have pst := Finset.subset_inter hp pools.1
    have gg := (true_good p).mpr norm
    obtain ⟨s,_,sw⟩ := norm
    have lo := Finset.card_le_card (sw.trans pst)
    rw [PEqualNP.Outside.L_clb_805_aux.TraceBand.weights] at lo
    obtain ⟨w,hw,wp⟩ := gg
    refine ⟨⟨lo,(Finset.card_le_card Finset.inter_subset_left).trans hx.2⟩,⟨w,hw,wp.trans pst⟩,?_⟩
    rw [ordinary_eval]
    apply (trace_iff t _ _).mpr
    exact ⟨p,n,tr,pst,from_dis (xn.mono_left Finset.inter_subset_left)⟩
  · left
    have eSub : e ⊆ Finset.univ \ n := by
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun iN => (Finset.mem_sdiff.mp (pools.2 iN)).2 hi⟩
    have xSub := from_dis xn.symm
    have eqE := Finset.eq_of_subset_of_card_le eSub (by rw [he,ex.1])
    have eqX := Finset.eq_of_subset_of_card_le xSub (ex.1 ▸ hx.1)
    exact eqX.trans eqE.symm

theorem positive_up (r : M) {x y : S} (sub : x ⊆ y) (h : r.eval (input x)=true) :
    r.eval (input y)=true := by
  induction r with
  | leaf i => simpa [Formula.eval,input] using sub (show i ∈ x by simpa [Formula.eval,input] using h)
  | node op a b ha hb =>
    cases op with
    | and =>
      obtain ⟨ah,bh⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨ha ah,hb bh⟩
    | or =>
      rcases Bool.or_eq_true_iff.mp h with ah | bh
      · exact Bool.or_eq_true_iff.mpr (Or.inl (ha ah))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (hb bh))

theorem support_cover_implies_case {u : S} {r : M} (H : SupportCover zeroWord u r) :
    LocalCase zeroWord u 15 := by
  intro t ht
  obtain ⟨price,zero,all,sound⟩ := H
  refine ⟨r,?_,price⟩
  intro x hx
  refine ⟨?_,sound x⟩
  intro yes
  rcases physical_projection (by decide : zeroWord.card=4) ht hx yes with rfl | ⟨_,⟨w,hw,sub⟩,_⟩
  · exact zero
  · exact positive_up r (sub.trans Finset.inter_subset_left) (all w hw (sub.trans Finset.inter_subset_right))

end Choice805.Orbit

namespace Choice805.Orbit
open PEqualNP.ReadOnceFormula
/-- The expansion into minimal requirements is used only for checking a
small concrete positive formula. It permits redundant terms. -/
def clauses : M → List S
  | .leaf i => [{i}]
  | .node .or a b => clauses a ++ clauses b
  | .node .and a b => (clauses a).flatMap (fun x => (clauses b).map (fun y => x∪y))

theorem clause_iff (r : M) (x : S) :
    r.eval (input x)=true ↔ ∃ w ∈ clauses r, w ⊆ x := by
  induction r with
  | leaf i => simp [Formula.eval,input,clauses]
  | node op a b ha hb =>
    cases op with
    | or =>
      simp only [Formula.eval,Bool.or_eq_true,ha,hb,clauses,List.mem_append]
      constructor
      · rintro (⟨w,hw,h⟩|⟨w,hw,h⟩)
        · exact ⟨w,Or.inl hw,h⟩
        · exact ⟨w,Or.inr hw,h⟩
      · rintro ⟨w,(hw|hw),h⟩
        · exact Or.inl ⟨w,hw,h⟩
        · exact Or.inr ⟨w,hw,h⟩
    | and =>
      simp only [Formula.eval,Bool.and_eq_true,ha,hb,clauses,List.mem_flatMap,List.mem_map]
      constructor
      · rintro ⟨⟨w,hw,h⟩,v,hv,k⟩
        exact ⟨w∪v,⟨w,hw,v,hv,rfl⟩,Finset.union_subset h k⟩
      · rintro ⟨_,⟨w,hw,v,hv,rfl⟩,h⟩
        exact ⟨⟨w,hw,Finset.subset_union_left.trans h⟩,v,hv,Finset.subset_union_right.trans h⟩

private def certify (u : S) (r : M) : Bool :=
  decide (r.leaves.length ≤ 15) && r.eval (input zeroWord) &&
  wordList.all (fun w => !(decide (w⊆u)) || r.eval (input w)) &&
  (clauses r).all (fun c => wordList.any (fun w => decide (w⊆c)))

private theorem certify_ok (u : S) (r : M) (h : certify u r=true) : SupportCover zeroWord u r := by
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨size,zero⟩,all⟩,sound⟩ := h
  refine ⟨size,zero,?_,?_⟩
  · intro w hw sub
    have a := all w ((list_word _).mpr hw)
    simpa [sub] using a
  · intro x hx
    obtain ⟨c,hc,sub⟩ := (clause_iff _ _).mp hx
    obtain ⟨w,hw,goodw⟩ := List.any_eq_true.mp (sound c hc)
    exact ⟨w,(list_word _).mp hw,(of_decide_eq_true goodw).trans sub⟩

def easyTable : List (S × M) := [
  ({0,1,2,3,4,5,6,7}, (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9))),
  ({0,1,2,3,4,5,7,8}, (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9))),
  ({0,1,2,3,4,5,6,9}, (.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))))),
  ({0,1,2,3,4,5,7,9}, (.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5)))))))),
  ({0,1,2,3,4,6,7,9}, (.node .and (.leaf 9) (.node .or (.node .and (.leaf 6) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4)))) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4))))))),
  ({0,1,2,3,5,6,7,9}, (.node .and (.leaf 9) (.node .or (.node .and (.leaf 6) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5)))) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 0) (.leaf 5))))))),
  ({0,1,2,4,5,6,7,9}, (.node .and (.leaf 9) (.node .or (.node .and (.leaf 6) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5))))) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5))))))),
  ({0,1,2,4,5,7,8,9}, (.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .or (.node .and (.leaf 7) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5)))) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5)))))))),
  ({0,1,2,3,4,5,7,10}, (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 7) (.leaf 10)) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5))))))),
  ({0,1,2,3,4,6,7,10}, (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 6) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4)))) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 0) (.leaf 4)))))))),
  ({0,1,2,3,5,6,7,10}, (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7))) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 5) (.leaf 10)))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 1) (.leaf 7))) (.node .and (.leaf 3) (.leaf 10))))),
  ({0,1,2,4,5,6,7,10}, (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7))) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 5) (.leaf 10)))) (.node .and (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 0) (.leaf 7))) (.node .and (.leaf 4) (.leaf 10))))),
  ({0,1,2,3,4,5,8,10}, (.node .and (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .and (.leaf 8) (.leaf 10))))),
  ({0,1,2,3,5,6,8,10}, (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5))) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .and (.leaf 8) (.leaf 10)))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 0) (.leaf 5))) (.node .and (.leaf 6) (.leaf 10))))),
  ({0,1,2,4,5,6,8,10}, (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 1) (.leaf 8))) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 5) (.leaf 10)))) (.node .and (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 2) (.leaf 8))) (.node .and (.leaf 4) (.leaf 10))))),
  ({0,1,2,4,5,7,8,10}, (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 7) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5)))) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5))))))))]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem easy_ok : easyTable.all (fun z => certify z.1 z.2) = true := by decide +kernel

theorem easy_covers {u : S} (h : u ∈ easyTable.map Prod.fst) :
    ∃ r : M, SupportCover zeroWord u r := by
  obtain ⟨⟨s,r⟩,mem,eqn⟩ := List.mem_map.mp h
  subst u
  exact ⟨r,certify_ok s r (List.all_eq_true.mp easy_ok (s,r) mem)⟩
end Choice805.Orbit

namespace Choice805.Orbit
theorem sixteen_cases {u : S} (h : u ∈ easyTable.map Prod.fst) : LocalCase zeroWord u 15 := by
  obtain ⟨r,hr⟩ := easy_covers h
  exact support_cover_implies_case hr

theorem count_sixteen : (easyTable.map Prod.fst).toFinset.card=16 := by decide +kernel
end Choice805.Orbit

namespace Choice805.Orbit
open PEqualNP.MetaComplexity PEqualNP.ReadOnceFormula
def Dom (u n x y : S) := (∀ i ∈ u, i ∈ x → i ∈ y) ∧ (∀ i ∈ n, i ∉ x → i ∉ y)

private theorem signed_up (t : D) {x y : S}
    (h : Dom (pool true t) (pool false t) x y) (a : t.eval (input x) = true) :
    t.eval (input y)=true := by
  induction t with
  | lit i b =>
    cases b with
    | false =>
      have z : i ∉ x := by simpa [DMFormula.eval,input] using a
      have k := h.2 i (by simp [pool]) z
      simpa [DMFormula.eval,input] using k
    | true =>
      have z : i ∈ x := by simpa [DMFormula.eval,input] using a
      have k := h.1 i (by simp [pool]) z
      simpa [DMFormula.eval,input] using k
  | and l r il ir =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp a
    exact Bool.and_eq_true_iff.mpr
      ⟨il ⟨fun i hi => h.1 i (Finset.mem_union_left _ hi),fun i hi => h.2 i (Finset.mem_union_left _ hi)⟩ a,
       ir ⟨fun i hi => h.1 i (Finset.mem_union_right _ hi),fun i hi => h.2 i (Finset.mem_union_right _ hi)⟩ b⟩
  | or l r il ir =>
    rcases Bool.or_eq_true_iff.mp a with a | b
    · exact Bool.or_eq_true_iff.mpr (Or.inl (il
         ⟨fun i hi => h.1 i (Finset.mem_union_left _ hi),fun i hi => h.2 i (Finset.mem_union_left _ hi)⟩ a))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (ir
         ⟨fun i hi => h.1 i (Finset.mem_union_right _ hi),fun i hi => h.2 i (Finset.mem_union_right _ hi)⟩ b))

def Requirement (req : Finset S) (t : D) := ∀ w ∈ req, t.eval (input w)=true
def Priced (e u : S) (k : ℕ) (req : Finset S) := ∀ t : D, Branch e u t → Requirement req t →
    ∃ r : M, Covers t r ∧ r.leaves.length ≤ k

theorem upward_subsumption {e u : S} {k : ℕ} {p q : Finset S} (sub : p ⊆ q)
    (h : Priced e u k p) : Priced e u k q := fun t ht hq => h t ht (fun w hw => hq w (sub hw))

theorem impossible_node {e u : S} {k : ℕ} {p : Finset S}
    (none : ∀ t : D, Branch e u t → ¬ Requirement p t) : Priced e u k p :=
  fun t ht h => False.elim (none t ht h)

/-- A finite row split certifies one exhaustive search node. A child
may use a larger row in the signed coordinate order. -/
theorem search_node {e u : S} {k : ℕ} {p next : Finset S} (r : M)
    (budget : r.leaves.length ≤ k) (zero : r.eval (input e)=true)
    (sound : ∀ x, band x → r.eval (input x)=true → good x)
    (project : ∀ t : D, Branch e u t → ∀ x, band x → t.eval (input x)=true →
      x=e ∨ (band (x∩u) ∧ good (x∩u) ∧ t.eval (input (x∩u))=true))
    (all : ∀ y, y⊆u → band y → good y → r.eval (input y)≠true →
      ∃ z ∈ next, Dom u (Finset.univ \ e) y z)
    (child : ∀ z ∈ next, Priced e u k (insert z p)) :
    Priced e u k p := by
  classical
  intro t ht accepts
  by_cases cov : Covers t r
  · exact ⟨r,cov,budget⟩
  have miss : ∃ x, band x ∧ t.eval (input x)=true ∧ r.eval (input x)≠true := by
    by_contra! h
    apply cov
    intro x hx
    exact ⟨fun yes => h x hx yes,sound x hx⟩
  obtain ⟨x,b,yes,no⟩ := miss
  rcases project t ht x b yes with rfl | ⟨byy,gy,ty⟩
  · exact False.elim (no zero)
  have nY : r.eval (input (x∩u))≠true := fun h => no (positive_up r Finset.inter_subset_left h)
  obtain ⟨z,hz,dom⟩ := all _ Finset.inter_subset_right byy gy nY
  have dh : Dom (pool true t) (pool false t) (x∩u) z := by
    simpa only [ht.positives,ht.negatives] using dom
  have hit := signed_up t dh ty
  apply child z hz t ht
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | old
  · exact hit
  · exact accepts w old

theorem root_case {e u : S} {k : ℕ} (h : Priced e u k ∅) : LocalCase e u k :=
  fun t ht => h t ht (by simp [Requirement])

end Choice805.Orbit

namespace Choice805.Orbit
def outstanding : Finset S := {({0,1,3,4,6,7,9,10} : S),
({0,2,3,4,6,7,9,10} : S),
({1,2,3,4,6,7,9,10} : S),
({0,2,3,5,6,7,9,10} : S),
({1,2,3,5,6,7,9,10} : S),
({1,2,4,5,6,7,9,10} : S),
({1,2,4,5,6,8,9,10} : S),
({1,2,4,5,7,8,9,10} : S),
({1,2,4,5,7,8,10,11} : S)}

theorem counted_cases : representatives = (easyTable.map Prod.fst).toFinset ∪ outstanding ∧
    Disjoint (easyTable.map Prod.fst).toFinset outstanding ∧ outstanding.card=9 := by decide +kernel

/-- The 16 easy orbits are discharged by kernel-checked trees. The remaining
nine finite statements suffice for all formulas in the eight-plus-eight case. -/
theorem nine_cases_suffice
    (nine : ∀ v ∈ outstanding, LocalCase zeroWord v 15)
    (e u : S) (he : e ∈ legalWords) (hu : u.card=8) : LocalCase e u 15 := by
  apply all_eight 15 _ e u he hu
  intro v hv
  rw [counted_cases.1] at hv
  rcases Finset.mem_union.mp hv with h | h
  · exact sixteen_cases (List.mem_toFinset.mp h)
  · exact nine v h

theorem recursive_pricing {e u : S} (he : e.card=4) (k : ℕ) {p next : Finset S} (r : M)
    (budget : r.leaves.length ≤ k) (zero : r.eval (input e)=true)
    (sound : ∀ x, band x → r.eval (input x)=true → good x)
    (all : ∀ y, y⊆u → band y → good y → r.eval (input y)≠true →
      ∃ z ∈ next, Dom u (Finset.univ \ e) y z)
    (child : ∀ z ∈ next, Priced e u k (insert z p)) :
    Priced e u k p :=
  search_node r budget zero sound (fun _ ht _ hx yes => physical_projection he ht hx yes) all child
end Choice805.Orbit
namespace Choice805.Orbit
open PEqualNP.MetaComplexity PEqualNP.ReadOnceFormula

def liftPositive : M → D
  | .leaf i => .lit i true
  | .node .and a b => .and (liftPositive a) (liftPositive b)
  | .node .or a b => .or (liftPositive a) (liftPositive b)

theorem lift_eval (r : M) (x : V → Bool) : (liftPositive r).eval x = r.eval x := by
  induction r with
  | leaf => rfl
  | node op a b ha hb => cases op <;> simp [liftPositive,DMFormula.eval,Formula.eval,ha,hb]

theorem lift_leaves (r : M) : (liftPositive r).leaves = r.leaves.length := by
  induction r with
  | leaf => rfl
  | node op a b ha hb => cases op <;> simp [liftPositive,Formula.leaves,DMFormula.leaves,ha,hb]

inductive Context where
  | hole
  | andL (next : Context) (side : D)
  | andR (side : D) (next : Context)
  | orL (next : Context) (side : D)
  | orR (side : D) (next : Context)

def Context.plug : Context → D → D
  | .hole,t => t
  | .andL c a,t => .and (c.plug t) a
  | .andR a c,t => .and a (c.plug t)
  | .orL c a,t => .or (c.plug t) a
  | .orR a c,t => .or a (c.plug t)

def Context.base : Context → ℕ
  | .hole => 0
  | .andL c a | .andR a c | .orL c a | .orR a c => c.base+a.leaves

theorem plug_count (c : Context) (t : D) : (c.plug t).leaves = c.base+t.leaves := by
  induction c <;> simp_all [Context.plug,Context.base,DMFormula.leaves] <;> omega

def Context.run (x : V → Bool) : Context → Bool → Bool
  | .hole,v => v
  | .andL c a,v => c.run x v && a.eval x
  | .andR a c,v => a.eval x && c.run x v
  | .orL c a,v => c.run x v || a.eval x
  | .orR a c,v => a.eval x || c.run x v

theorem run_plug (c : Context) (t : D) (x : V → Bool) : (c.plug t).eval x = c.run x (t.eval x) := by
  induction c <;> simp_all [Context.plug,Context.run,DMFormula.eval]

theorem run_mono (c : Context) (x : V → Bool) (a b : Bool) (sub : a=true → b=true)
    (yes : c.run x a=true) : c.run x b=true := by
  induction c with
  | hole => exact sub yes
  | andL c f ih =>
    simp only [Context.run,Bool.and_eq_true] at yes ⊢
    exact ⟨ih yes.1,yes.2⟩
  | andR f c ih =>
    simp only [Context.run,Bool.and_eq_true] at yes ⊢
    exact ⟨yes.1,ih yes.2⟩
  | orL c f ih =>
    simp only [Context.run,Bool.or_eq_true] at yes ⊢
    exact yes.imp ih id
  | orR f c ih =>
    simp only [Context.run,Bool.or_eq_true] at yes ⊢
    exact yes.imp id ih

def ComputesBand (t : D) := ∀ x, band x → (t.eval (input x)=true ↔ good x)

/-- Replacing a covered subtree only increases its truth value. If the whole
context becomes true at a previously false board, the new subtree is true
there and its own soundness forces the board to be good. -/
theorem replacement_preserves (c : Context) (t : D) (r : M) (h : Covers t r)
    (real : ComputesBand (c.plug t)) : ComputesBand (c.plug (liftPositive r)) := by
  intro x bandx
  obtain ⟨grows,safe⟩ := h x bandx
  have old := real x bandx
  rw [run_plug] at old
  rw [run_plug,lift_eval]
  constructor
  · intro yes
    by_cases mr : r.eval (input x)=true
    · exact safe mr
    · exact old.mp (run_mono c _ _ _ (fun acc => False.elim (mr acc)) yes)
  · intro goodx
    exact run_mono c _ _ _ grows (old.mpr goodx)

theorem remove_branch (c : Context) {t : D} {e u : S} (h : Branch e u t)
    (bound : LocalCase e u 15) (real : ComputesBand (c.plug t)) :
    ∃ r : M, r.leaves.length ≤ 15 ∧ ComputesBand (c.plug (liftPositive r)) ∧
      (c.plug (liftPositive r)).leaves < (c.plug t).leaves := by
  obtain ⟨r,cover,price⟩ := bound t h
  refine ⟨r,price,replacement_preserves c t r cover real,?_⟩
  rw [plug_count,plug_count,lift_leaves,h.size]
  omega

end Choice805.Orbit

namespace Choice805.Orbit
/-- The disjoint list of nine finite obligations is sufficient to shorten
any correct signed formula having an eligible subtree at any position. -/
theorem shorten_from_nine
    (nine : ∀ v ∈ outstanding, LocalCase zeroWord v 15) (e u : S)
    (he : e ∈ legalWords) (hu : u.card=8) (t : D) (ht : Branch e u t)
    (c : Context) (correct : ComputesBand (c.plug t)) :
    ∃ z : D, ComputesBand z ∧ z.leaves < (c.plug t).leaves := by
  obtain ⟨r,_,h,price⟩ := remove_branch c ht (nine_cases_suffice nine e u he hu) correct
  exact ⟨c.plug (liftPositive r),h,price⟩
end Choice805.Orbit

namespace Choice805.Orbit
def board (m:Nat) : S := Finset.univ.filter (fun i=>m.testBit i.val=true)
end Choice805.Orbit

namespace Choice805.Orbit
open PEqualNP.ReadOnceFormula PEqualNP.MetaComplexity
def usedChart : S := board 1974
private def knownGood (x : S) := wordList.any (fun w => decide (w⊆x))
private theorem knownGood_iff (x : S) : knownGood x=true ↔ good x := by
  simp only [knownGood, List.any_eq_true, decide_eq_true_eq, list_word, good]

private def bandB (x:S) := decide (4≤x.card ∧ x.card≤6)
private theorem bandB_ok {x:S} : bandB x=true ↔ band x := by simp [bandB,band]
def NoTemplate (P : List Nat) := ∀ t : D, Branch zeroWord usedChart t →
    ¬ (∀ m ∈ P, t.eval (input (board m))=true)

end Choice805.Orbit
namespace Choice805.Orbit
open PEqualNP.MetaComplexity
private theorem four_word (w : S) (hw : w ∈ legalWords) : w.card=4 := by
  obtain ⟨s,_,rfl⟩ := (word_iff w).mp hw
  exact (by decide +kernel : ∀ a : Pick, (word a).card=4) s

def slots : D → List (V × Bool)
  | .lit i b => [(i,b)]
  | .and a b | .or a b => slots a ++ slots b

private theorem slots_len (t : D) : (slots t).length = t.leaves := by
  induction t <;> simp_all [slots, DMFormula.leaves]

private theorem slot_mem (t : D) (j : V) (sign : Bool) :
    (j,sign) ∈ slots t ↔ j ∈ pool sign t := by
  induction t with
  | lit i b =>
    cases sign <;> cases b <;> simp [slots, pool]
  | and a b ha hb => simp [slots, pool, ha, hb]
  | or a b ha hb => simp [slots, pool, ha, hb]

private def tag (s : Bool) (x : S) := x.image (fun i => (i,s))
private theorem tag_card (s : Bool) (x : S) : (tag s x).card = x.card :=
  Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

private theorem slot_count (t : D) :
    (slots t).toFinset.card = (pool true t).card + (pool false t).card := by
  have q : (slots t).toFinset = tag true (pool true t) ∪ tag false (pool false t) := by
    ext ⟨j,b⟩
    cases b <;> simp [tag,slot_mem]
  have dis : Disjoint (tag true (pool true t)) (tag false (pool false t)) := by
    apply Finset.disjoint_left.mpr
    intro z hp hn
    obtain ⟨i, _, e⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, f⟩ := Finset.mem_image.mp hn
    have impossible := congrArg Prod.snd (e.trans f.symm)
    cases impossible
  rw [q, Finset.card_union_of_disjoint dis, tag_card, tag_card]

private theorem no_repeat {α : Type} [DecidableEq α] (l : List α)
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hm : a ∈ l
    · have seen : a ∈ l.toFinset := by simpa using hm
      have e : (a::l).toFinset = l.toFinset := by simp [seen]
      rw [e, List.length_cons] at h
      have le := List.toFinset_card_le l
      omega
    · have absent : a ∉ l.toFinset := by simpa using hm
      apply List.nodup_cons.mpr
      refine ⟨hm,ih ?_⟩
      simpa [List.toFinset_cons, Finset.card_insert_of_notMem absent] using h

theorem physical_read_once {e u : S} {t : D}
    (he : e ∈ legalWords) (hu : u.card = 8) (ht : Branch e u t) :
    (slots t).Nodup := by
  have ce := four_word e he
  have bc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ e)
  simp only [Finset.card_univ, Fintype.card_fin] at bc
  apply no_repeat
  rw [slot_count, slots_len, ht.size, ht.positives, ht.negatives, hu]
  omega


end Choice805.Orbit

namespace Choice805.Orbit
open PEqualNP.MetaComplexity
abbrev Atom := V × Bool

/-- At AND consult the false input; at OR consult the true input. -/
def pickAtom (p n : S) : D → Atom
  | .lit i b => (i,b)
  | .and a b => if a.eval (input n) then pickAtom p n b else pickAtom p n a
  | .or a b => if a.eval (input p) then pickAtom p n a else pickAtom p n b

private theorem pick_mem (t : D) (p n : S) : pickAtom p n t ∈ slots t := by
  induction t with
  | lit => simp [pickAtom,slots]
  | and a b ha hb => cases h : a.eval (input n) <;> simp [pickAtom,slots,h,ha,hb]
  | or a b ha hb => cases h : a.eval (input p) <;> simp [pickAtom,slots,h,ha,hb]

def value (x : S) (z : Atom) : Bool := if z.2 then input x z.1 else !(input x z.1)

theorem picked_diff (t : D) (p n : S) (yes : t.eval (input p)=true)
    (no : t.eval (input n)=false) : value p (pickAtom p n t)=true ∧ value n (pickAtom p n t)=false := by
  induction t with
  | lit i b => exact ⟨yes,no⟩
  | and a b ha hb =>
    have hp := Bool.and_eq_true_iff.mp yes
    cases hn : a.eval (input n)
    · simpa only [pickAtom,hn,Bool.false_eq_true,if_false] using ha hp.1 hn
    · have bn : b.eval (input n)=false := by simpa [DMFormula.eval,hn] using no
      simpa only [pickAtom,hn,if_true] using hb hp.2 bn
  | or a b ha hb =>
    have hn : a.eval (input n)=false ∧ b.eval (input n)=false := by
      cases e : a.eval (input n) <;> cases f : b.eval (input n) <;> simp_all [DMFormula.eval]
    cases hp : a.eval (input p)
    · have bp : b.eval (input p)=true := by simpa [DMFormula.eval,hp] using yes
      simpa [pickAtom,hp] using hb bp hn.2
    · simpa [pickAtom,hp] using ha hp hn.1

theorem pick_rectangle (t : D) (nd : (slots t).Nodup) (p n q m : S)
    (same : pickAtom p n t=pickAtom q m t) : pickAtom p m t=pickAtom p n t := by
  induction t with
  | lit => rfl
  | and a b ha hb =>
    obtain ⟨na,nb,dis⟩ := List.nodup_append.mp nd
    cases hn : a.eval (input n) <;> cases hm : a.eval (input m) <;> simp [pickAtom,hn,hm] at same ⊢
    · exact ha na same
    · exact False.elim (dis _ (pick_mem a p n) _ (pick_mem b q m) same)
    · exact False.elim (dis _ (pick_mem a q m) _ (pick_mem b p n) same.symm)
    · exact hb nb same
  | or a b ha hb =>
    obtain ⟨na,nb,dis⟩ := List.nodup_append.mp nd
    cases hp : a.eval (input p) <;> cases hq : a.eval (input q) <;> simp [pickAtom,hp,hq] at same ⊢
    · exact hb nb same
    · exact False.elim (dis _ (pick_mem a q m) _ (pick_mem b p n) same.symm)
    · exact False.elim (dis _ (pick_mem a p n) _ (pick_mem b q m) same)
    · exact ha na same
end Choice805.Orbit

namespace Choice805.Orbit
def atoms : List Atom := [(1,true),(1,false),(2,true),(2,false),(4,true),(4,false),(5,true),(5,false),(7,true),(7,false),(8,true),(8,false),(9,true),(10,true),(10,false),(11,false)]
def code (a : Atom) : BitVec 4 := BitVec.ofNat 4 (atoms.idxOf a)
set_option maxRecDepth 10000 in
private theorem injective_on : ∀ a ∈ atoms, ∀ b ∈ atoms, code a = code b → a = b := by decide +kernel

def Inside (t : D) := ∀ z ∈ slots t, z ∈ atoms
def Hit (t : D) (P : List S) := ∀ p ∈ P, t.eval (input p)=true
def Miss (t : D) (N : List S) := ∀ n ∈ N, t.eval (input n)=false
def Forced (P N : List S) := ∀ t : D, (slots t).Nodup → Inside t → Hit t P → Miss t N → False
private def cell (t : D) (p n : S) := code (pickAtom p n t)
private theorem makes (t : D) (allow : Inside t) (p n : S) (hp : t.eval (input p)=true)
    (hn : t.eval (input n)=false) (pred : BitVec 4 → Prop)
    (close : ∀ z ∈ atoms, value p z=true → value n z=false → pred (code z)) :
    pred (cell t p n) := by
  obtain ⟨a,b⟩ := picked_diff t p n hp hn
  exact close _ (allow _ (pick_mem t p n)) a b

private theorem linked (t : D) (nd : (slots t).Nodup) (allow : Inside t) (p n q m : S)
    (eqn : cell t p n=cell t q m) : cell t p m=cell t p n ∧ cell t q n=cell t p n := by
  have h := injective_on _ (allow _ (pick_mem t p n)) _ (allow _ (pick_mem t q m)) eqn
  exact ⟨congrArg code (pick_rectangle t nd p n q m h),
         congrArg code ((pick_rectangle t nd q m p n h.symm).trans h.symm)⟩

end Choice805.Orbit


namespace Choice805.Orbit

private def joinRel {α} (side : α → Bool) (cut : Bool) (a b : α → α → Bool) (x y : α) :=
  if side x then (if side y then a x y else cut)
  else if side y then cut else b x y

def P4Free {α} (e : α → α → Bool) : Prop := ∀ a b c d,
  ¬(e a b=true ∧ e b c=true ∧ e c d=true ∧ e a c=false ∧ e a d=false ∧ e b d=false)

private theorem joinP4 {α} (side : α → Bool) (cut : Bool) (x y : α → α → Bool)
    (hx : P4Free x) (hy : P4Free y) : P4Free (joinRel side cut x y) := by
  intro a b c d pat
  have nx := hx a b c d
  have ny := hy a b c d
  cases a0 : side a <;> cases a1 : side b <;> cases a2 : side c <;> cases a3 : side d <;>
    cases cut <;> simp [joinRel,a0,a1,a2,a3] at pat <;> tauto

def relation : D → Atom → Atom → Bool
  | .lit _ _ => fun _ _ => false
  | .and a b => joinRel (fun x => decide (x ∈ slots a)) true (relation a) (relation b)
  | .or a b => joinRel (fun x => decide (x ∈ slots a)) false (relation a) (relation b)

theorem relation_p4_free (t : D) : P4Free (relation t) := by
  induction t with
  | lit => intro a b c d; simp [relation]
  | and a b ha hb => exact joinP4 _ _ _ _ ha hb
  | or a b ha hb => exact joinP4 _ _ _ _ ha hb

private theorem outsidePick (a b : D) (nd : (slots a ++ slots b).Nodup) (p n : S) :
    pickAtom p n b ∉ slots a := by
  intro h
  exact (List.nodup_append.mp nd).2.2 _ h _ (pick_mem b p n) rfl

/-- Every two distinct answers in one accepted row lie at an AND split. -/
theorem rowJoined (t : D) (nd : (slots t).Nodup) (p n m : S)
    (h : pickAtom p n t ≠ pickAtom p m t) : relation t (pickAtom p n t) (pickAtom p m t)=true := by
  induction t with
  | lit => exact (h rfl).elim
  | and a b ha hb =>
    have ⟨na,nb,_⟩ := List.nodup_append.mp nd
    have oa := outsidePick a b nd
    cases hn : a.eval (input n) <;> cases hm : a.eval (input m) <;>
      simp only [pickAtom,hn,hm,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
      simp [relation,joinRel,pick_mem,oa,ha,hb,na,nb,h]
  | or a b ha hb =>
    have ⟨na,nb,_⟩ := List.nodup_append.mp nd
    have oa := outsidePick a b nd
    cases hp : a.eval (input p) <;>
      simp only [pickAtom,hp,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
      simp [relation,joinRel,pick_mem,oa,ha,hb,na,nb,h]

/-- Every two distinct answers in one rejected column lie at an OR split. -/
theorem columnSeparate (t : D) (nd : (slots t).Nodup) (p q n : S)
    (h : pickAtom p n t ≠ pickAtom q n t) : relation t (pickAtom p n t) (pickAtom q n t)=false := by
  induction t with
  | lit => exact (h rfl).elim
  | and a b ha hb =>
    have ⟨na,nb,_⟩ := List.nodup_append.mp nd
    have oa := outsidePick a b nd
    cases hn : a.eval (input n) <;>
      simp only [pickAtom,hn,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
      simp [relation,joinRel,pick_mem,oa,ha,hb,na,nb,h]
  | or a b ha hb =>
    have ⟨na,nb,_⟩ := List.nodup_append.mp nd
    have oa := outsidePick a b nd
    cases hp : a.eval (input p) <;> cases hq : a.eval (input q) <;>
      simp only [pickAtom,hp,hq,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
      simp [relation,joinRel,pick_mem,oa,ha,hb,na,nb,h]

end Choice805.Orbit

namespace Choice805.Orbit
private def lbl : Fin 16 → Atom := ![(1,true),(1,false),(2,true),(2,false),(4,true),(4,false),(5,true),(5,false),(7,true),(7,false),(8,true),(8,false),(9,true),(10,true),(10,false),(11,false)]
private theorem relSym (t : D) : ∀ x y, relation t x y = relation t y x := by
  induction t with
  | lit => intro _ _; rfl
  | and a b ha hb =>
    intro x y
    by_cases hx : x ∈ slots a <;> by_cases hy : y ∈ slots a <;> simp [relation,joinRel,hx,hy,ha x y,hb x y]
  | or a b ha hb =>
    intro x y
    by_cases hx : x ∈ slots a <;> by_cases hy : y ∈ slots a <;> simp [relation,joinRel,hx,hy,ha x y,hb x y]

private theorem labelInj : ∀ i j, lbl i=lbl j → i=j := by decide +kernel
private theorem labelHit : ∀ z∈atoms, ∃ i, lbl i=z := by decide +kernel

private def rowSeen {a b} (ps : Fin a → Nat) (ns : Fin b → Nat) (t : D) (i : Fin a) (l : Fin 16) :=
  decide (∃ j : Fin b, pickAtom (board (ps i)) (board (ns j)) t = lbl l)
private def colSeen {a b} (ps : Fin a → Nat) (ns : Fin b → Nat) (t : D) (j : Fin b) (l : Fin 16) :=
  decide (∃ i : Fin a, pickAtom (board (ps i)) (board (ns j)) t = lbl l)

private theorem rowEdge {a b} (ps : Fin a → Nat) (ns : Fin b → Nat) (t : D) (nd : (slots t).Nodup)
    (i : Fin a) (l k : Fin 16) (different : l<k)
    (hl : rowSeen ps ns t i l=true) (hk : rowSeen ps ns t i k=true) :
    relation t (lbl l) (lbl k)=true := by
  obtain ⟨j,hj⟩ := of_decide_eq_true hl
  obtain ⟨h,hh⟩ := of_decide_eq_true hk
  have diff := fun e : lbl l=lbl k => (ne_of_lt different) (labelInj _ _ e)
  have answer := rowJoined t nd (board (ps i)) (board (ns j)) (board (ns h)) (by simpa only [hj,hh] using diff)
  simpa only [hj,hh] using answer

private theorem colEdge {a b} (ps : Fin a → Nat) (ns : Fin b → Nat) (t : D) (nd : (slots t).Nodup)
    (j : Fin b) (l k : Fin 16) (different : l<k)
    (hl : colSeen ps ns t j l=true) (hk : colSeen ps ns t j k=true) :
    relation t (lbl l) (lbl k)=false := by
  obtain ⟨i,hi⟩ := of_decide_eq_true hl
  obtain ⟨h,hh⟩ := of_decide_eq_true hk
  have diff := fun e : lbl l=lbl k => (ne_of_lt different) (labelInj _ _ e)
  have answer := columnSeparate t nd (board (ps i)) (board (ps h)) (board (ns j)) (by simpa only [hi,hh] using diff)
  simpa only [hi,hh] using answer

private theorem coverCell {a b} (ps : Fin a → Nat) (ns : Fin b → Nat) (t : D)
    (allow : Inside t) (ph : Hit t ((List.ofFn ps).map board)) (nh : Miss t ((List.ofFn ns).map board))
    (i : Fin a) (j : Fin b) (choice : List (Fin 16))
    (choices : ∀ l, value (board (ps i)) (lbl l)=true → value (board (ns j)) (lbl l)=false → l∈choice) :
    choice.any (fun k => rowSeen ps ns t i k && colSeen ps ns t j k)=true := by
  obtain ⟨l,el⟩ := labelHit _ (allow _ (pick_mem t (board (ps i)) (board (ns j))))
  obtain ⟨pos,neg⟩ := picked_diff t (board (ps i)) (board (ns j))
    (ph _ (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩))
    (nh _ (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩))
  apply List.any_eq_true.mpr
  refine ⟨l,choices l (by simpa only [el] using pos) (by simpa only [el] using neg),Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · exact decide_eq_true ⟨j,el.symm⟩
  · exact decide_eq_true ⟨i,el.symm⟩

open PEqualNP.ReadOnceFormula PEqualNP.MetaComplexity
private theorem hitE {e u:S} {t : D} (h : Branch e u t) : t.eval (input e)=true := by
  obtain ⟨i,_,hit⟩ := h.exceptional
  obtain ⟨p,n,tr,sp,sn⟩ := (trace_iff t _ _).mp hit
  rw [ordinary_eval]
  exact (trace_iff t _ _).mpr ⟨p,n,tr,sp.trans (Finset.erase_subset _ _),sn⟩


private abbrev Mask := Fin 4096
private def natOf (i : Mask) : Nat := i.val
private theorem oneCell (t : D) (allow : Inside t) (p n : Mask) (choices : List (Fin 16))
    (options : ∀ l, value (board p.val) (lbl l)=true → value (board n.val) (lbl l)=false → l∈choices)
    (yes : t.eval (input (board p.val))=true) (no : t.eval (input (board n.val))=false) :
    choices.any (fun k => rowSeen natOf natOf t p k && colSeen natOf natOf t n k)=true := by
  obtain ⟨l,el⟩ := labelHit _ (allow _ (pick_mem t (board p.val) (board n.val)))
  obtain ⟨pos,neg⟩ := picked_diff t (board p.val) (board n.val) yes no
  apply List.any_eq_true.mpr
  refine ⟨l,options l (by simpa only [el] using pos) (by simpa only [el] using neg),
    Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · exact decide_eq_true ⟨n,el.symm⟩
  · exact decide_eq_true ⟨p,el.symm⟩

private def rowsU : List S := (([1,2,4,5,7,8,9,10] : List V).sublists).map List.toFinset
private theorem rowsU_complete : rowsU.toFinset=usedChart.powerset := by
  set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in decide +kernel

private def domB (x y:S) : Bool :=
  decide (x∩usedChart ⊆ y) && decide (y∩(Finset.univ \ zeroWord) ⊆ x)
private theorem getDom {x y:S} (h : domB x y=true) : Dom usedChart (Finset.univ \ zeroWord) x y := by
  simp only [domB,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨fun i iu ix => h.1 (Finset.mem_inter.mpr ⟨ix,iu⟩),
         fun i off nx iy => nx (h.2 (Finset.mem_inter.mpr ⟨iy,off⟩))⟩

private def checkedCover {m : Nat} (r:M) (g : Fin m → Nat) :=
  decide (r.leaves.length ≤ 15) && r.eval (input zeroWord) &&
  (clauses r).all knownGood && rowsU.all (fun y =>
      !(bandB y && knownGood y && !(r.eval (input y))) ||
      (List.finRange m).any (fun a => domB y (board (g a))))

private theorem escape {m : Nat} (r:M) (g : Fin m → Nat) (h : checkedCover r g=true)
    (t : D) (ht : Branch zeroWord usedChart t)
    (no : ¬∃ r : M, Covers t r ∧ r.leaves.length ≤15) :
    ∃ a : Fin m, t.eval (input (board (g a)))=true := by
  simp only [checkedCover,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨price,zero⟩,sound⟩,all⟩ := h
  have miss : ∃ x : S, band x ∧ t.eval (input x)=true ∧ r.eval (input x)≠true := by
    by_contra! noMiss
    apply no
    refine ⟨r,?_,price⟩
    intro x hx
    refine ⟨noMiss x hx,?_⟩
    intro hit
    obtain ⟨c,hc,sub⟩ := (clause_iff r _).mp hit
    obtain ⟨w,hw,sw⟩ := (knownGood_iff _).mp (sound c hc)
    exact ⟨w,hw,sw.trans sub⟩
  obtain ⟨x,hx,hit,lost⟩ := miss
  rcases physical_projection (by decide : zeroWord.card=4) ht hx hit with rfl | ⟨b,goodY,yes⟩
  · exact False.elim (lost zero)
  let y := x∩usedChart
  have present : y∈rowsU.toFinset := by
    rw [rowsU_complete,Finset.mem_powerset]
    exact Finset.inter_subset_right
  have neg : r.eval (input y)=false := by
    cases h : r.eval (input y)
    · rfl
    · exact False.elim (lost (positive_up r Finset.inter_subset_left h))
  have hitall := all y (List.mem_toFinset.mp present)
  have vb : bandB y=true := bandB_ok.mpr b
  have vg : knownGood y=true := (knownGood_iff _).mpr goodY
  simp only [vb,vg,neg,Bool.not_false,Bool.and_self,Bool.not_true,Bool.false_or] at hitall
  obtain ⟨j,_,sel⟩ := List.any_eq_true.mp hitall
  have dom : Dom (pool true t) (pool false t) y (board (g j)) := by
    rw [ht.positives,ht.negatives]
    exact getDom sel
  exact ⟨j,signed_up t dom yes⟩

private theorem allneg : ∀ i ∈ (Finset.univ \ zeroWord : S), (i,false)∈atoms := by decide +kernel
private theorem allpos : ∀ i ∈ usedChart, (i,true)∈atoms := by decide +kernel
private theorem narrow_bank (t:D) (ht : Branch zeroWord usedChart t) : Inside t := by
  rintro ⟨i,b⟩ hi
  have v := (slot_mem t i b).mp hi
  cases b
  · rw [ht.negatives] at v
    exact allneg i v
  · rw [ht.positives] at v
    exact allpos i v

private theorem rejected (t : D) (ht : Branch zeroWord usedChart t) (n : Mask)
    (h : (bandB (board n.val) && !(knownGood (board n.val)))=true) :
    t.eval (input (board n.val))=false := by
  obtain ⟨inband,wrong⟩ := Bool.and_eq_true_iff.mp h
  cases val : t.eval (input (board n.val))
  · rfl
  · have good := ht.sound _ (bandB_ok.mp inband) val
    have yes := (knownGood_iff _).mpr good
    simp [yes] at wrong

private abbrev RowJoin (r : Mask → Fin 16 → Bool) (e : Fin 16 → Fin 16 → Bool)
    (p : Mask) (i j : Fin 16) := r p i=true → r p j=true → e i j=true
private abbrev ColSep (c : Mask → Fin 16 → Bool) (e : Fin 16 → Fin 16 → Bool)
    (n : Mask) (i j : Fin 16) := c n i=true → c n j=true → e i j=false
private abbrev AtCell (a : Nat → Bool) (r c : Mask → Fin 16 → Bool) (p n : Mask) (ks : List (Fin 16)) :=
  a p.val=true → ks.any (fun k => r p k && c n k)=true
private def orderedEdge (e : Fin 16 → Fin 16 → Bool) (i j : Fin 16) := e (min i j) (max i j)
private theorem orderedPhys (t : D) (i j : Fin 16) :
    orderedEdge (fun a b => relation t (lbl a) (lbl b)) i j=relation t (lbl i) (lbl j) := by
  by_cases h : i ≤ j
  · simp only [orderedEdge,min_eq_left h,max_eq_right h]
  · have h' := le_of_lt (lt_of_not_ge h)
    simp only [orderedEdge,min_eq_right h',max_eq_left h']
    exact relSym t _ _
private theorem physPath (t : D) (a b c d : Fin 16) :
    let e := orderedEdge (fun i j => relation t (lbl i) (lbl j))
    ¬(e a b=true ∧ e b c=true ∧ e c d=true ∧ e a c=false ∧ e a d=false ∧ e b d=false) := by
  simpa only [orderedPhys] using (relation_p4_free t (lbl a) (lbl b) (lbl c) (lbl d))
private theorem finiteOr11 (a : Fin 11 → Bool) (i : Fin 11) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))))))))
private theorem finiteOr13 (a : Fin 13 → Bool) (i : Fin 13) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))))))))))
private theorem finiteOr16 (a : Fin 16 → Bool) (i : Fin 16) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true ∨ a 13=true ∨ a 14=true ∨ a 15=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi)))))))))))))))
private theorem finiteOr18 (a : Fin 18 → Bool) (i : Fin 18) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true ∨ a 13=true ∨ a 14=true ∨ a 15=true ∨ a 16=true ∨ a 17=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi)))))))))))))))))
private theorem finiteOr19 (a : Fin 19 → Bool) (i : Fin 19) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true ∨ a 13=true ∨ a 14=true ∨ a 15=true ∨ a 16=true ∨ a 17=true ∨ a 18=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))))))))))))))))
private theorem finiteOr21 (a : Fin 21 → Bool) (i : Fin 21) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true ∨ a 13=true ∨ a 14=true ∨ a 15=true ∨ a 16=true ∨ a 17=true ∨ a 18=true ∨ a 19=true ∨ a 20=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))))))))))))))))))
private theorem finiteOr23 (a : Fin 23 → Bool) (i : Fin 23) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true ∨ a 13=true ∨ a 14=true ∨ a 15=true ∨ a 16=true ∨ a 17=true ∨ a 18=true ∨ a 19=true ∨ a 20=true ∨ a 21=true ∨ a 22=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))))))))))))))))))))
private theorem finiteOr24 (a : Fin 24 → Bool) (i : Fin 24) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true ∨ a 13=true ∨ a 14=true ∨ a 15=true ∨ a 16=true ∨ a 17=true ∨ a 18=true ∨ a 19=true ∨ a 20=true ∨ a 21=true ∨ a 22=true ∨ a 23=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi)))))))))))))))))))))))
private theorem finiteOr25 (a : Fin 25 → Bool) (i : Fin 25) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true ∨ a 13=true ∨ a 14=true ∨ a 15=true ∨ a 16=true ∨ a 17=true ∨ a 18=true ∨ a 19=true ∨ a 20=true ∨ a 21=true ∨ a 22=true ∨ a 23=true ∨ a 24=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))))))))))))))))))))))
private theorem finiteOr27 (a : Fin 27 → Bool) (i : Fin 27) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true ∨ a 13=true ∨ a 14=true ∨ a 15=true ∨ a 16=true ∨ a 17=true ∨ a 18=true ∨ a 19=true ∨ a 20=true ∨ a 21=true ∨ a 22=true ∨ a 23=true ∨ a 24=true ∨ a 25=true ∨ a 26=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))))))))))))))))))))))))
private theorem finiteOr31 (a : Fin 31 → Bool) (i : Fin 31) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true ∨ a 13=true ∨ a 14=true ∨ a 15=true ∨ a 16=true ∨ a 17=true ∨ a 18=true ∨ a 19=true ∨ a 20=true ∨ a 21=true ∨ a 22=true ∨ a 23=true ∨ a 24=true ∨ a 25=true ∨ a 26=true ∨ a 27=true ∨ a 28=true ∨ a 29=true ∨ a 30=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))))))))))))))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))))))))))))))))))))))))))))
private def g0 : Fin 11 → Nat := ![1318,1332,1334,1430,1458,1812,1814,1826,1842,1940,1954]
private def cover0 : M := (.node .or (.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 7)))) (.node .and (.node .and (.leaf 2) (.leaf 5)) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 7) (.leaf 10)))))
private theorem cert0 : checkedCover cover0 g0=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g1 : Fin 11 → Nat := ![1206,1318,1444,1446,1458,1700,1702,1716,1826,1842,1954]
private def cover1 : M := (.node .or (.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 7)))) (.node .and (.node .and (.leaf 2) (.leaf 8)) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 4) (.leaf 10)))))
private theorem cert1 : checkedCover cover1 g1=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g2 : Fin 11 → Nat := ![1206,1332,1430,1444,1460,1700,1702,1716,1812,1814,1940]
private def cover2 : M := (.node .or (.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 7)))) (.node .and (.node .and (.leaf 5) (.leaf 8)) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 1) (.leaf 10)))))
private theorem cert2 : checkedCover cover2 g2=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g3 : Fin 13 → Nat := ![804,806,820,822,932,934,948,1458,1826,1828,1830,1842,1954]
private def cover3 : M := (.node .or (.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 7)))) (.node .and (.node .and (.leaf 2) (.leaf 10)) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))))
private theorem cert3 : checkedCover cover3 g3=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g4 : Fin 13 → Nat := ![804,806,820,822,932,934,948,1430,1812,1814,1828,1844,1940]
private def cover4 : M := (.node .or (.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 7)))) (.node .and (.node .and (.leaf 5) (.leaf 10)) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8)))))
private theorem cert4 : checkedCover cover4 g4=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g5 : Fin 13 → Nat := ![804,806,820,822,932,934,948,1206,1700,1702,1716,1828,1956]
private def cover5 : M := (.node .or (.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 7)))) (.node .and (.node .and (.leaf 8) (.leaf 10)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))))
private theorem cert5 : checkedCover cover5 g5=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g6 : Fin 16 → Nat := ![658,662,690,694,914,918,946,1318,1458,1682,1686,1714,1826,1842,1938,1954]
private def cover6 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 8)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))))))
private theorem cert6 : checkedCover cover6 g6=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g7 : Fin 16 → Nat := ![658,662,690,694,914,918,946,1332,1430,1682,1686,1714,1812,1814,1938,1940]
private def cover7 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 8)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8)))))))
private theorem cert7 : checkedCover cover7 g7=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g8 : Fin 16 → Nat := ![658,662,690,694,914,918,946,1206,1444,1682,1686,1700,1702,1714,1716,1938]
private def cover8 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))))))
private theorem cert8 : checkedCover cover8 g8=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g9 : Fin 19 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1682,1686,1714,1828,1938]
private def cover9 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 7)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))))))
private theorem cert9 : checkedCover cover9 g9=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g10 : Fin 23 → Nat := ![658,662,690,914,918,946,1332,1430,1444,1458,1460,1682,1686,1700,1714,1716,1812,1814,1826,1842,1938,1940,1954]
private def cover10 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 9) (.leaf 8)) (.node .and (.node .and (.node .or (.node .and (.leaf 9) (.leaf 4)) (.leaf 10)) (.node .or (.leaf 8) (.leaf 7))) (.leaf 1))) (.leaf 5)) (.leaf 2)))
private theorem cert10 : checkedCover cover10 g10=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g11 : Fin 23 → Nat := ![658,662,690,694,914,946,1206,1332,1444,1458,1460,1682,1686,1700,1702,1714,1716,1812,1826,1842,1938,1940,1954]
private def cover11 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 9) (.leaf 5)) (.node .and (.node .and (.node .or (.node .and (.leaf 9) (.leaf 7)) (.leaf 10)) (.node .or (.leaf 5) (.leaf 4))) (.leaf 1))) (.leaf 8)) (.leaf 2)))
private theorem cert11 : checkedCover cover11 g11=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g12 : Fin 23 → Nat := ![658,662,690,914,918,946,1318,1430,1444,1446,1458,1682,1686,1700,1702,1714,1812,1814,1826,1842,1938,1940,1954]
private def cover12 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 9) (.leaf 8)) (.node .and (.node .and (.node .or (.node .and (.leaf 9) (.leaf 1)) (.leaf 10)) (.node .or (.leaf 8) (.leaf 7))) (.leaf 4))) (.leaf 2)) (.leaf 5)))
private theorem cert12 : checkedCover cover12 g12=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g13 : Fin 23 → Nat := ![658,662,690,694,914,918,1206,1318,1430,1444,1446,1682,1686,1700,1702,1714,1716,1812,1814,1826,1938,1940,1954]
private def cover13 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 9) (.leaf 2)) (.node .and (.node .and (.node .or (.node .and (.leaf 9) (.leaf 7)) (.leaf 10)) (.node .or (.leaf 2) (.leaf 1))) (.leaf 4))) (.leaf 8)) (.leaf 5)))
private theorem cert13 : checkedCover cover13 g13=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g14 : Fin 23 → Nat := ![658,662,690,694,914,946,1206,1318,1332,1334,1458,1682,1686,1700,1702,1714,1716,1812,1814,1826,1842,1938,1954]
private def cover14 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 9) (.leaf 5)) (.node .and (.node .and (.node .or (.node .and (.leaf 9) (.leaf 1)) (.leaf 10)) (.node .or (.leaf 5) (.leaf 4))) (.leaf 7))) (.leaf 2)) (.leaf 8)))
private theorem cert14 : checkedCover cover14 g14=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g15 : Fin 23 → Nat := ![658,662,690,694,914,918,1206,1318,1332,1334,1430,1682,1686,1700,1702,1714,1716,1812,1814,1826,1842,1938,1940]
private def cover15 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 9) (.leaf 2)) (.node .and (.node .and (.node .or (.node .and (.leaf 9) (.leaf 4)) (.leaf 10)) (.node .or (.leaf 2) (.leaf 1))) (.leaf 7))) (.leaf 5)) (.leaf 8)))
private theorem cert15 : checkedCover cover15 g15=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g16 : Fin 19 → Nat := ![658,662,690,694,914,918,946,1430,1458,1682,1686,1714,1812,1814,1826,1842,1938,1940,1954]
private def cover16 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 10) (.leaf 7)) (.node .and (.node .or (.leaf 9) (.node .and (.leaf 10) (.node .or (.leaf 1) (.leaf 4)))) (.leaf 8))) (.leaf 5)) (.leaf 2)))
private theorem cert16 : checkedCover cover16 g16=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g17 : Fin 19 → Nat := ![658,662,690,694,914,918,946,1206,1458,1682,1686,1700,1702,1714,1716,1826,1842,1938,1954]
private def cover17 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 10) (.leaf 4)) (.node .and (.node .or (.leaf 9) (.node .and (.leaf 10) (.node .or (.leaf 1) (.leaf 7)))) (.leaf 5))) (.leaf 8)) (.leaf 2)))
private theorem cert17 : checkedCover cover17 g17=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g18 : Fin 19 → Nat := ![658,662,690,694,914,918,946,1206,1430,1682,1686,1700,1702,1714,1716,1812,1814,1938,1940]
private def cover18 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 10) (.leaf 1)) (.node .and (.node .or (.leaf 9) (.node .and (.leaf 10) (.node .or (.leaf 4) (.leaf 7)))) (.leaf 2))) (.leaf 8)) (.leaf 5)))
private theorem cert18 : checkedCover cover18 g18=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g19 : Fin 18 → Nat := ![804,820,932,948,1430,1458,1460,1700,1716,1812,1814,1826,1828,1842,1844,1940,1954,1956]
private def cover19 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .or (.node .and (.node .and (.leaf 9) (.leaf 7)) (.leaf 4)) (.node .and (.node .and (.node .or (.node .and (.node .or (.leaf 9) (.leaf 10)) (.leaf 8)) (.node .and (.leaf 10) (.leaf 7))) (.leaf 2)) (.leaf 5))) (.leaf 1)))
private theorem cert19 : checkedCover cover19 g19=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g20 : Fin 18 → Nat := ![804,820,932,948,1206,1458,1460,1700,1702,1716,1812,1826,1828,1842,1844,1940,1954,1956]
private def cover20 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .or (.node .and (.node .and (.leaf 9) (.leaf 4)) (.leaf 7)) (.node .and (.node .and (.node .or (.node .and (.node .or (.leaf 9) (.leaf 10)) (.leaf 5)) (.node .and (.leaf 10) (.leaf 4))) (.leaf 2)) (.leaf 8))) (.leaf 1)))
private theorem cert20 : checkedCover cover20 g20=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g21 : Fin 18 → Nat := ![804,806,932,934,1430,1446,1458,1700,1702,1812,1814,1826,1828,1830,1842,1940,1954,1956]
private def cover21 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .or (.node .and (.node .and (.leaf 9) (.leaf 7)) (.leaf 1)) (.node .and (.node .and (.node .or (.node .and (.node .or (.leaf 9) (.leaf 10)) (.leaf 8)) (.node .and (.leaf 10) (.leaf 7))) (.leaf 5)) (.leaf 2))) (.leaf 4)))
private theorem cert21 : checkedCover cover21 g21=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g22 : Fin 18 → Nat := ![804,806,932,934,1206,1430,1446,1700,1702,1716,1812,1814,1826,1828,1830,1940,1954,1956]
private def cover22 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .or (.node .and (.node .and (.leaf 9) (.leaf 1)) (.leaf 7)) (.node .and (.node .and (.node .or (.node .and (.node .or (.leaf 9) (.leaf 10)) (.leaf 2)) (.node .and (.leaf 10) (.leaf 1))) (.leaf 5)) (.leaf 8))) (.leaf 4)))
private theorem cert22 : checkedCover cover22 g22=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g23 : Fin 18 → Nat := ![804,806,820,822,1206,1334,1458,1700,1702,1716,1812,1814,1826,1828,1830,1842,1844,1954]
private def cover23 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 3)) (.leaf 9)) (.node .and (.node .or (.node .and (.node .and (.leaf 9) (.leaf 4)) (.leaf 1)) (.node .and (.node .and (.node .or (.node .and (.node .or (.leaf 9) (.leaf 10)) (.leaf 5)) (.node .and (.leaf 10) (.leaf 4))) (.leaf 8)) (.leaf 2))) (.leaf 7)))
private theorem cert23 : checkedCover cover23 g23=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g24 : Fin 18 → Nat := ![804,806,820,822,1206,1334,1430,1700,1702,1716,1812,1814,1826,1828,1830,1842,1844,1940]
private def cover24 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 0)) (.leaf 9)) (.node .and (.node .or (.node .and (.node .and (.leaf 9) (.leaf 1)) (.leaf 4)) (.node .and (.node .and (.node .or (.node .and (.node .or (.leaf 9) (.leaf 10)) (.leaf 2)) (.node .and (.leaf 10) (.leaf 1))) (.leaf 8)) (.leaf 5))) (.leaf 7)))
private theorem cert24 : checkedCover cover24 g24=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g25 : Fin 24 → Nat := ![658,662,690,804,820,914,918,932,946,948,1430,1458,1682,1686,1714,1812,1814,1826,1828,1842,1844,1938,1940,1954]
private def cover25 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.node .or (.leaf 9) (.leaf 10)) (.leaf 1)) (.node .or (.node .and (.leaf 4) (.leaf 7)) (.leaf 8))) (.node .and (.leaf 10) (.leaf 7))) (.leaf 5)) (.leaf 2)))
private theorem cert25 : checkedCover cover25 g25=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g26 : Fin 24 → Nat := ![658,662,690,694,804,820,914,932,946,948,1206,1458,1682,1686,1700,1702,1714,1716,1826,1828,1842,1938,1954,1956]
private def cover26 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.node .or (.leaf 9) (.leaf 10)) (.leaf 1)) (.node .or (.node .and (.leaf 7) (.leaf 4)) (.leaf 5))) (.node .and (.leaf 10) (.leaf 4))) (.leaf 8)) (.leaf 2)))
private theorem cert26 : checkedCover cover26 g26=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g27 : Fin 24 → Nat := ![658,662,690,804,806,914,918,932,934,946,1430,1458,1682,1686,1714,1812,1814,1826,1828,1830,1842,1938,1940,1954]
private def cover27 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.node .or (.leaf 9) (.leaf 10)) (.leaf 4)) (.node .or (.node .and (.leaf 1) (.leaf 7)) (.leaf 8))) (.node .and (.leaf 10) (.leaf 7))) (.leaf 2)) (.leaf 5)))
private theorem cert27 : checkedCover cover27 g27=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g28 : Fin 24 → Nat := ![658,662,690,694,804,806,914,918,932,934,1206,1430,1682,1686,1700,1702,1714,1716,1812,1814,1828,1938,1940,1956]
private def cover28 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.node .or (.leaf 9) (.leaf 10)) (.leaf 4)) (.node .or (.node .and (.leaf 7) (.leaf 1)) (.leaf 2))) (.node .and (.leaf 10) (.leaf 1))) (.leaf 8)) (.leaf 5)))
private theorem cert28 : checkedCover cover28 g28=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g29 : Fin 24 → Nat := ![658,662,690,694,804,806,820,822,914,946,1206,1458,1682,1686,1700,1702,1714,1716,1826,1828,1830,1842,1938,1954]
private def cover29 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.node .or (.leaf 9) (.leaf 10)) (.leaf 7)) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.leaf 5))) (.node .and (.leaf 10) (.leaf 4))) (.leaf 2)) (.leaf 8)))
private theorem cert29 : checkedCover cover29 g29=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g30 : Fin 24 → Nat := ![658,662,690,694,804,806,820,822,914,918,1206,1430,1682,1686,1700,1702,1714,1716,1812,1814,1828,1844,1938,1940]
private def cover30 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.node .or (.leaf 9) (.leaf 10)) (.leaf 7)) (.node .or (.node .and (.leaf 4) (.leaf 1)) (.leaf 2))) (.node .and (.leaf 10) (.leaf 1))) (.leaf 5)) (.leaf 8)))
private theorem cert30 : checkedCover cover30 g30=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g31 : Fin 23 → Nat := ![658,662,690,694,804,806,820,822,932,948,1334,1458,1682,1686,1714,1812,1814,1826,1828,1830,1842,1844,1954]
private def cover31 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 7) (.node .or (.node .and (.leaf 8) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5)))) (.node .or (.node .and (.node .and (.leaf 8) (.leaf 9)) (.leaf 1)) (.node .and (.leaf 10) (.leaf 2)))))
private theorem cert31 : checkedCover cover31 g31=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g32 : Fin 23 → Nat := ![658,662,804,806,820,914,918,932,934,948,1446,1458,1682,1686,1700,1702,1826,1828,1830,1842,1938,1954,1956]
private def cover32 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.leaf 4) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 2) (.leaf 8)))) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 9)) (.leaf 1)) (.node .and (.leaf 10) (.leaf 2)))))
private theorem cert32 : checkedCover cover32 g32=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g33 : Fin 23 → Nat := ![658,662,690,694,804,806,820,822,932,934,1334,1430,1682,1686,1714,1812,1814,1826,1828,1830,1842,1844,1940]
private def cover33 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 7) (.node .or (.node .and (.leaf 8) (.leaf 1)) (.node .and (.leaf 5) (.leaf 2)))) (.node .or (.node .and (.node .and (.leaf 8) (.leaf 9)) (.leaf 4)) (.node .and (.leaf 10) (.leaf 5)))))
private theorem cert33 : checkedCover cover33 g33=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g34 : Fin 23 → Nat := ![658,690,804,806,820,914,932,934,946,948,1430,1460,1682,1700,1714,1716,1812,1814,1828,1844,1938,1940,1956]
private def cover34 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 5) (.leaf 8)))) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 9)) (.leaf 4)) (.node .and (.leaf 10) (.leaf 5)))))
private theorem cert34 : checkedCover cover34 g34=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g35 : Fin 23 → Nat := ![658,662,804,806,820,822,914,918,932,934,1206,1446,1682,1686,1700,1702,1716,1826,1828,1830,1938,1954,1956]
private def cover35 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.leaf 4) (.node .or (.node .and (.leaf 5) (.leaf 1)) (.node .and (.leaf 8) (.leaf 2)))) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 9)) (.leaf 7)) (.node .and (.leaf 10) (.leaf 8)))))
private theorem cert35 : checkedCover cover35 g35=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g36 : Fin 23 → Nat := ![658,690,804,806,820,822,914,932,946,948,1206,1460,1682,1700,1702,1714,1716,1812,1828,1844,1938,1940,1956]
private def cover36 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 8) (.leaf 5)))) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 9)) (.leaf 7)) (.node .and (.leaf 10) (.leaf 8)))))
private theorem cert36 : checkedCover cover36 g36=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g37 : Fin 31 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1188,1190,1204,1206,1444,1458,1460,1682,1714,1812,1826,1828,1842,1844,1938,1940,1954]
private def cover37 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 1) (.leaf 8)) (.node .and (.leaf 9) (.leaf 7)))) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.leaf 5))) (.leaf 2)))
private theorem cert37 : checkedCover cover37 g37=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g38 : Fin 31 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1300,1302,1332,1428,1430,1458,1460,1682,1700,1714,1716,1826,1828,1842,1938,1954,1956]
private def cover38 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 1) (.leaf 5)) (.node .and (.leaf 9) (.leaf 4)))) (.node .or (.node .and (.leaf 1) (.leaf 7)) (.leaf 8))) (.leaf 2)))
private theorem cert38 : checkedCover cover38 g38=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g39 : Fin 31 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1188,1190,1204,1206,1430,1444,1446,1682,1686,1812,1814,1826,1828,1830,1938,1940,1954]
private def cover39 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 4) (.leaf 8)) (.node .and (.leaf 9) (.leaf 7)))) (.node .or (.node .and (.leaf 4) (.leaf 1)) (.leaf 2))) (.leaf 5)))
private theorem cert39 : checkedCover cover39 g39=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g40 : Fin 31 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1314,1318,1330,1430,1442,1446,1458,1682,1686,1700,1702,1812,1814,1828,1938,1940,1956]
private def cover40 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 4) (.leaf 2)) (.node .and (.leaf 9) (.leaf 1)))) (.node .or (.node .and (.leaf 4) (.leaf 7)) (.leaf 8))) (.leaf 5)))
private theorem cert40 : checkedCover cover40 g40=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g41 : Fin 31 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1206,1300,1302,1332,1334,1428,1430,1682,1686,1700,1702,1714,1716,1826,1828,1830,1842]
private def cover41 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 7) (.leaf 5)) (.node .and (.leaf 9) (.leaf 4)))) (.node .or (.node .and (.leaf 7) (.leaf 1)) (.leaf 2))) (.leaf 8)))
private theorem cert41 : checkedCover cover41 g41=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g42 : Fin 31 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1206,1314,1318,1330,1334,1442,1458,1682,1686,1700,1702,1714,1716,1812,1814,1828,1844]
private def cover42 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 7) (.leaf 2)) (.node .and (.leaf 9) (.leaf 1)))) (.node .or (.node .and (.leaf 7) (.leaf 4)) (.leaf 5))) (.leaf 8)))
private theorem cert42 : checkedCover cover42 g42=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g43 : Fin 25 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1300,1332,1428,1458,1682,1686,1714,1826,1842,1938,1954]
private def cover43 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 7) (.leaf 5)) (.node .and (.node .or (.leaf 1) (.leaf 9)) (.leaf 8)))) (.node .or (.leaf 4) (.leaf 5))) (.leaf 2)))
private theorem cert43 : checkedCover cover43 g43=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g44 : Fin 25 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1188,1204,1444,1458,1682,1686,1714,1826,1842,1938,1954]
private def cover44 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 4) (.leaf 8)) (.node .and (.node .or (.leaf 1) (.leaf 9)) (.leaf 5)))) (.node .or (.leaf 7) (.leaf 8))) (.leaf 2)))
private theorem cert44 : checkedCover cover44 g44=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g45 : Fin 25 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1314,1318,1430,1442,1682,1686,1714,1812,1814,1938,1940]
private def cover45 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 7) (.leaf 2)) (.node .and (.node .or (.leaf 4) (.leaf 9)) (.leaf 8)))) (.node .or (.leaf 1) (.leaf 2))) (.leaf 5)))
private theorem cert45 : checkedCover cover45 g45=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g46 : Fin 25 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1188,1190,1430,1444,1682,1686,1714,1812,1814,1938,1940]
private def cover46 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 1) (.leaf 8)) (.node .and (.node .or (.leaf 4) (.leaf 9)) (.leaf 2)))) (.node .or (.leaf 7) (.leaf 8))) (.leaf 5)))
private theorem cert46 : checkedCover cover46 g46=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g47 : Fin 25 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1206,1314,1318,1330,1682,1686,1700,1702,1714,1716,1938]
private def cover47 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 4) (.leaf 2)) (.node .and (.node .or (.leaf 7) (.leaf 9)) (.leaf 5)))) (.node .or (.leaf 1) (.leaf 2))) (.leaf 8)))
private theorem cert47 : checkedCover cover47 g47=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g48 : Fin 25 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1206,1300,1302,1332,1682,1686,1700,1702,1714,1716,1938]
private def cover48 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 1) (.leaf 5)) (.node .and (.node .or (.leaf 7) (.leaf 9)) (.leaf 2)))) (.node .or (.leaf 4) (.leaf 5))) (.leaf 8)))
private theorem cert48 : checkedCover cover48 g48=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g49 : Fin 21 → Nat := ![804,806,820,822,932,934,948,1190,1206,1458,1460,1700,1716,1812,1826,1828,1842,1844,1940,1954,1956]
private def cover49 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.leaf 10) (.leaf 8)) (.leaf 2)) (.node .and (.leaf 9) (.leaf 7))) (.node .or (.leaf 4) (.node .and (.node .and (.leaf 10) (.leaf 2)) (.leaf 5)))) (.leaf 1)))
private theorem cert49 : checkedCover cover49 g49=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g50 : Fin 21 → Nat := ![804,806,820,822,932,934,948,1302,1430,1458,1460,1700,1716,1812,1826,1828,1842,1844,1940,1954,1956]
private def cover50 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.leaf 10) (.leaf 5)) (.leaf 2)) (.node .and (.leaf 9) (.leaf 4))) (.node .or (.leaf 7) (.node .and (.node .and (.leaf 10) (.leaf 2)) (.leaf 8)))) (.leaf 1)))
private theorem cert50 : checkedCover cover50 g50=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g51 : Fin 21 → Nat := ![804,806,820,822,932,934,948,1204,1206,1430,1446,1700,1702,1812,1814,1826,1828,1830,1940,1954,1956]
private def cover51 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.leaf 10) (.leaf 8)) (.leaf 5)) (.node .and (.leaf 9) (.leaf 7))) (.node .or (.leaf 1) (.node .and (.node .and (.leaf 10) (.leaf 5)) (.leaf 2)))) (.leaf 4)))
private theorem cert51 : checkedCover cover51 g51=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g52 : Fin 21 → Nat := ![804,806,820,822,932,934,948,1330,1430,1446,1458,1700,1702,1812,1814,1826,1828,1830,1940,1954,1956]
private def cover52 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.leaf 10) (.leaf 2)) (.leaf 5)) (.node .and (.leaf 9) (.leaf 1))) (.node .or (.leaf 7) (.node .and (.node .and (.leaf 10) (.leaf 5)) (.leaf 8)))) (.leaf 4)))
private theorem cert52 : checkedCover cover52 g52=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g53 : Fin 21 → Nat := ![804,806,820,822,932,934,948,1206,1334,1428,1430,1700,1702,1716,1812,1814,1826,1828,1830,1842,1844]
private def cover53 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.leaf 10) (.leaf 5)) (.leaf 8)) (.node .and (.leaf 9) (.leaf 4))) (.node .or (.leaf 1) (.node .and (.node .and (.leaf 10) (.leaf 8)) (.leaf 2)))) (.leaf 7)))
private theorem cert53 : checkedCover cover53 g53=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g54 : Fin 21 → Nat := ![804,806,820,822,932,934,948,1206,1334,1442,1458,1700,1702,1716,1812,1814,1826,1828,1830,1842,1844]
private def cover54 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.leaf 10) (.leaf 2)) (.leaf 8)) (.node .and (.leaf 9) (.leaf 1))) (.node .or (.leaf 4) (.node .and (.node .and (.leaf 10) (.leaf 8)) (.leaf 5)))) (.leaf 7)))
private theorem cert54 : checkedCover cover54 g54=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g55 : Fin 24 → Nat := ![658,662,804,806,820,822,914,918,932,934,948,1204,1206,1446,1682,1686,1700,1702,1826,1828,1830,1938,1954,1956]
private def cover55 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.leaf 9) (.leaf 7)) (.leaf 5)) (.node .and (.leaf 10) (.leaf 8))) (.leaf 4)) (.node .or (.node .and (.leaf 5) (.leaf 1)) (.node .and (.leaf 10) (.leaf 2)))))
private theorem cert55 : checkedCover cover55 g55=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g56 : Fin 24 → Nat := ![658,662,690,694,804,806,820,822,932,934,948,1334,1428,1430,1682,1686,1714,1812,1814,1826,1828,1830,1842,1844]
private def cover56 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.leaf 9) (.leaf 4)) (.leaf 8)) (.node .and (.leaf 10) (.leaf 5))) (.leaf 7)) (.node .or (.node .and (.leaf 8) (.leaf 1)) (.node .and (.leaf 10) (.leaf 2)))))
private theorem cert56 : checkedCover cover56 g56=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g57 : Fin 24 → Nat := ![658,690,804,806,820,822,914,932,934,946,948,1190,1206,1460,1682,1700,1714,1716,1812,1828,1844,1938,1940,1956]
private def cover57 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.leaf 9) (.leaf 7)) (.leaf 2)) (.node .and (.leaf 10) (.leaf 8))) (.leaf 1)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 10) (.leaf 5)))))
private theorem cert57 : checkedCover cover57 g57=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g58 : Fin 24 → Nat := ![658,662,690,694,804,806,820,822,932,934,948,1334,1442,1458,1682,1686,1714,1812,1814,1826,1828,1830,1842,1844]
private def cover58 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.leaf 9) (.leaf 1)) (.leaf 8)) (.node .and (.leaf 10) (.leaf 2))) (.leaf 7)) (.node .or (.node .and (.leaf 8) (.leaf 4)) (.node .and (.leaf 10) (.leaf 5)))))
private theorem cert58 : checkedCover cover58 g58=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g59 : Fin 24 → Nat := ![658,690,804,806,820,822,914,932,934,946,948,1302,1430,1460,1682,1700,1714,1716,1812,1828,1844,1938,1940,1956]
private def cover59 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.leaf 9) (.leaf 4)) (.leaf 2)) (.node .and (.leaf 10) (.leaf 5))) (.leaf 1)) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 10) (.leaf 8)))))
private theorem cert59 : checkedCover cover59 g59=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g60 : Fin 24 → Nat := ![658,662,804,806,820,822,914,918,932,934,948,1330,1446,1458,1682,1686,1700,1702,1826,1828,1830,1938,1954,1956]
private def cover60 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.node .and (.leaf 9) (.leaf 1)) (.leaf 5)) (.node .and (.leaf 10) (.leaf 2))) (.leaf 4)) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 10) (.leaf 8)))))
private theorem cert60 : checkedCover cover60 g60=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g61 : Fin 27 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1190,1206,1458,1682,1700,1714,1716,1826,1828,1842,1938,1954,1956]
private def cover61 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 9) (.leaf 7)) (.leaf 1)) (.leaf 8))) (.node .or (.node .and (.leaf 1) (.leaf 5)) (.leaf 4))) (.leaf 2)))
private theorem cert61 : checkedCover cover61 g61=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g62 : Fin 27 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1302,1430,1458,1682,1714,1812,1826,1828,1842,1844,1938,1940,1954]
private def cover62 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 9) (.leaf 4)) (.leaf 1)) (.leaf 5))) (.node .or (.node .and (.leaf 1) (.leaf 8)) (.leaf 7))) (.leaf 2)))
private theorem cert62 : checkedCover cover62 g62=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g63 : Fin 27 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1204,1206,1430,1682,1686,1700,1702,1812,1814,1828,1938,1940,1956]
private def cover63 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 9) (.leaf 7)) (.leaf 4)) (.leaf 8))) (.node .or (.node .and (.leaf 4) (.leaf 2)) (.leaf 1))) (.leaf 5)))
private theorem cert63 : checkedCover cover63 g63=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g64 : Fin 27 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1330,1430,1458,1682,1686,1812,1814,1826,1828,1830,1938,1940,1954]
private def cover64 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 9) (.leaf 1)) (.leaf 4)) (.leaf 2))) (.node .or (.node .and (.leaf 4) (.leaf 8)) (.leaf 7))) (.leaf 5)))
private theorem cert64 : checkedCover cover64 g64=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g65 : Fin 27 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1206,1428,1430,1682,1686,1700,1702,1714,1716,1812,1814,1828,1844]
private def cover65 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 9) (.leaf 4)) (.leaf 7)) (.leaf 5))) (.node .or (.node .and (.leaf 7) (.leaf 2)) (.leaf 1))) (.leaf 8)))
private theorem cert65 : checkedCover cover65 g65=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g66 : Fin 27 → Nat := ![658,662,690,694,804,806,820,822,914,918,932,934,946,948,1206,1442,1458,1682,1686,1700,1702,1714,1716,1826,1828,1830,1842]
private def cover66 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 9) (.leaf 1)) (.leaf 7)) (.leaf 2))) (.node .or (.node .and (.leaf 7) (.leaf 5)) (.leaf 4))) (.leaf 8)))
private theorem cert66 : checkedCover cover66 g66=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g67 : Fin 25 → Nat := ![804,806,820,822,932,934,948,1188,1190,1204,1206,1300,1302,1318,1332,1334,1428,1430,1444,1446,1458,1460,1826,1842,1954]
private def cover67 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 9) (.node .or (.leaf 4) (.leaf 5))) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 7)) (.leaf 1)) (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 7) (.leaf 5)) (.leaf 8))) (.leaf 2)))))
private theorem cert67 : checkedCover cover67 g67=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g68 : Fin 25 → Nat := ![804,806,820,822,932,934,948,1188,1190,1204,1206,1314,1318,1330,1332,1334,1430,1442,1444,1446,1458,1460,1812,1814,1940]
private def cover68 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 9) (.node .or (.leaf 1) (.leaf 2))) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 4)) (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 7) (.leaf 2)) (.leaf 8))) (.leaf 5)))))
private theorem cert68 : checkedCover cover68 g68=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g69 : Fin 25 → Nat := ![804,806,820,822,932,934,948,1206,1300,1302,1314,1318,1330,1332,1334,1428,1430,1442,1444,1446,1458,1460,1700,1702,1716]
private def cover69 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.leaf 9) (.node .or (.leaf 1) (.leaf 2))) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 7)) (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 4) (.leaf 2)) (.leaf 5))) (.leaf 8)))))
private theorem cert69 : checkedCover cover69 g69=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g70 : Fin 25 → Nat := ![658,662,690,694,914,918,946,1190,1206,1300,1302,1318,1332,1334,1428,1430,1444,1446,1458,1460,1700,1716,1826,1842,1954]
private def cover70 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 9) (.node .or (.node .and (.leaf 2) (.leaf 5)) (.node .and (.leaf 10) (.leaf 4)))) (.node .or (.node .and (.node .and (.leaf 10) (.leaf 7)) (.leaf 1)) (.node .and (.leaf 8) (.leaf 2)))))
private theorem cert70 : checkedCover cover70 g70=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g71 : Fin 25 → Nat := ![658,662,690,694,914,918,946,1188,1190,1204,1206,1302,1318,1332,1334,1430,1444,1446,1458,1460,1812,1826,1842,1940,1954]
private def cover71 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.leaf 9) (.node .or (.node .and (.leaf 2) (.leaf 8)) (.node .and (.leaf 10) (.leaf 7)))) (.node .or (.node .and (.node .and (.leaf 10) (.leaf 4)) (.leaf 1)) (.node .and (.leaf 5) (.leaf 2)))))
private theorem cert71 : checkedCover cover71 g71=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g72 : Fin 25 → Nat := ![658,662,690,694,914,918,946,1204,1206,1314,1318,1330,1332,1334,1430,1442,1444,1446,1458,1460,1700,1702,1812,1814,1940]
private def cover72 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 9) (.node .or (.node .and (.leaf 5) (.leaf 2)) (.node .and (.leaf 10) (.leaf 1)))) (.node .or (.node .and (.node .and (.leaf 10) (.leaf 7)) (.leaf 4)) (.node .and (.leaf 8) (.leaf 5)))))
private theorem cert72 : checkedCover cover72 g72=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g73 : Fin 25 → Nat := ![658,662,690,694,914,918,946,1188,1190,1204,1206,1318,1330,1332,1334,1430,1444,1446,1458,1460,1812,1814,1826,1940,1954]
private def cover73 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.leaf 9) (.node .or (.node .and (.leaf 5) (.leaf 8)) (.node .and (.leaf 10) (.leaf 7)))) (.node .or (.node .and (.node .and (.leaf 10) (.leaf 1)) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5)))))
private theorem cert73 : checkedCover cover73 g73=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g74 : Fin 25 → Nat := ![658,662,690,694,914,918,946,1206,1314,1318,1330,1332,1334,1428,1430,1442,1444,1446,1458,1460,1700,1702,1716,1812,1814]
private def cover74 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.leaf 9) (.node .or (.node .and (.leaf 8) (.leaf 2)) (.node .and (.leaf 10) (.leaf 1)))) (.node .or (.node .and (.node .and (.leaf 10) (.leaf 4)) (.leaf 7)) (.node .and (.leaf 5) (.leaf 8)))))
private theorem cert74 : checkedCover cover74 g74=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g75 : Fin 25 → Nat := ![658,662,690,694,914,918,946,1206,1300,1302,1318,1332,1334,1428,1430,1442,1444,1446,1458,1460,1700,1702,1716,1826,1842]
private def cover75 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.leaf 9) (.node .or (.node .and (.leaf 8) (.leaf 5)) (.node .and (.leaf 10) (.leaf 4)))) (.node .or (.node .and (.node .and (.leaf 10) (.leaf 1)) (.leaf 7)) (.node .and (.leaf 2) (.leaf 8)))))
private theorem cert75 : checkedCover cover75 g75=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem sat (a : Nat → Bool) (r c : Mask → Fin 16 → Bool) (edge : Fin 16 → Fin 16 → Bool)
  (v0 : a 585=true)
  (v1 : a 1318=true ∨ a 1332=true ∨ a 1334=true ∨ a 1430=true ∨ a 1458=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1842=true ∨ a 1940=true ∨ a 1954=true)
  (v2 : a 1206=true ∨ a 1318=true ∨ a 1444=true ∨ a 1446=true ∨ a 1458=true ∨ a 1700=true ∨ a 1702=true ∨ a 1716=true ∨ a 1826=true ∨ a 1842=true ∨ a 1954=true)
  (v3 : a 1206=true ∨ a 1332=true ∨ a 1430=true ∨ a 1444=true ∨ a 1460=true ∨ a 1700=true ∨ a 1702=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1940=true)
  (v4 : a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1458=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1842=true ∨ a 1954=true)
  (v5 : a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1430=true ∨ a 1812=true ∨ a 1814=true ∨ a 1828=true ∨ a 1844=true ∨ a 1940=true)
  (v6 : a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1206=true ∨ a 1700=true ∨ a 1702=true ∨ a 1716=true ∨ a 1828=true ∨ a 1956=true)
  (v7 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 918=true ∨ a 946=true ∨ a 1318=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true ∨ a 1826=true ∨ a 1842=true ∨ a 1938=true ∨ a 1954=true)
  (v8 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 918=true ∨ a 946=true ∨ a 1332=true ∨ a 1430=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true ∨ a 1812=true ∨ a 1814=true ∨ a 1938=true ∨ a 1940=true)
  (v9 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 918=true ∨ a 946=true ∨ a 1206=true ∨ a 1444=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1938=true)
  (v10 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true ∨ a 1828=true ∨ a 1938=true)
  (v11 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 914=true ∨ a 918=true ∨ a 946=true ∨ a 1332=true ∨ a 1430=true ∨ a 1444=true ∨ a 1458=true ∨ a 1460=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1714=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1842=true ∨ a 1938=true ∨ a 1940=true ∨ a 1954=true)
  (v12 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 946=true ∨ a 1206=true ∨ a 1332=true ∨ a 1444=true ∨ a 1458=true ∨ a 1460=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1812=true ∨ a 1826=true ∨ a 1842=true ∨ a 1938=true ∨ a 1940=true ∨ a 1954=true)
  (v13 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 914=true ∨ a 918=true ∨ a 946=true ∨ a 1318=true ∨ a 1430=true ∨ a 1444=true ∨ a 1446=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1842=true ∨ a 1938=true ∨ a 1940=true ∨ a 1954=true)
  (v14 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 918=true ∨ a 1206=true ∨ a 1318=true ∨ a 1430=true ∨ a 1444=true ∨ a 1446=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1938=true ∨ a 1940=true ∨ a 1954=true)
  (v15 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 946=true ∨ a 1206=true ∨ a 1318=true ∨ a 1332=true ∨ a 1334=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1842=true ∨ a 1938=true ∨ a 1954=true)
  (v16 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 918=true ∨ a 1206=true ∨ a 1318=true ∨ a 1332=true ∨ a 1334=true ∨ a 1430=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1842=true ∨ a 1938=true ∨ a 1940=true)
  (v17 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 918=true ∨ a 946=true ∨ a 1430=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1842=true ∨ a 1938=true ∨ a 1940=true ∨ a 1954=true)
  (v18 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 918=true ∨ a 946=true ∨ a 1206=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1826=true ∨ a 1842=true ∨ a 1938=true ∨ a 1954=true)
  (v19 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 918=true ∨ a 946=true ∨ a 1206=true ∨ a 1430=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1938=true ∨ a 1940=true)
  (v20 : a 804=true ∨ a 820=true ∨ a 932=true ∨ a 948=true ∨ a 1430=true ∨ a 1458=true ∨ a 1460=true ∨ a 1700=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1842=true ∨ a 1844=true ∨ a 1940=true ∨ a 1954=true ∨ a 1956=true)
  (v21 : a 804=true ∨ a 820=true ∨ a 932=true ∨ a 948=true ∨ a 1206=true ∨ a 1458=true ∨ a 1460=true ∨ a 1700=true ∨ a 1702=true ∨ a 1716=true ∨ a 1812=true ∨ a 1826=true ∨ a 1828=true ∨ a 1842=true ∨ a 1844=true ∨ a 1940=true ∨ a 1954=true ∨ a 1956=true)
  (v22 : a 804=true ∨ a 806=true ∨ a 932=true ∨ a 934=true ∨ a 1430=true ∨ a 1446=true ∨ a 1458=true ∨ a 1700=true ∨ a 1702=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1842=true ∨ a 1940=true ∨ a 1954=true ∨ a 1956=true)
  (v23 : a 804=true ∨ a 806=true ∨ a 932=true ∨ a 934=true ∨ a 1206=true ∨ a 1430=true ∨ a 1446=true ∨ a 1700=true ∨ a 1702=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1940=true ∨ a 1954=true ∨ a 1956=true)
  (v24 : a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 1206=true ∨ a 1334=true ∨ a 1458=true ∨ a 1700=true ∨ a 1702=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1842=true ∨ a 1844=true ∨ a 1954=true)
  (v25 : a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 1206=true ∨ a 1334=true ∨ a 1430=true ∨ a 1700=true ∨ a 1702=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1842=true ∨ a 1844=true ∨ a 1940=true)
  (v26 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 804=true ∨ a 820=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 946=true ∨ a 948=true ∨ a 1430=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1842=true ∨ a 1844=true ∨ a 1938=true ∨ a 1940=true ∨ a 1954=true)
  (v27 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 820=true ∨ a 914=true ∨ a 932=true ∨ a 946=true ∨ a 948=true ∨ a 1206=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1826=true ∨ a 1828=true ∨ a 1842=true ∨ a 1938=true ∨ a 1954=true ∨ a 1956=true)
  (v28 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 804=true ∨ a 806=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 1430=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1842=true ∨ a 1938=true ∨ a 1940=true ∨ a 1954=true)
  (v29 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 1206=true ∨ a 1430=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1828=true ∨ a 1938=true ∨ a 1940=true ∨ a 1956=true)
  (v30 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 946=true ∨ a 1206=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1842=true ∨ a 1938=true ∨ a 1954=true)
  (v31 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 1206=true ∨ a 1430=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1828=true ∨ a 1844=true ∨ a 1938=true ∨ a 1940=true)
  (v32 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 948=true ∨ a 1334=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1842=true ∨ a 1844=true ∨ a 1954=true)
  (v33 : a 658=true ∨ a 662=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1446=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1842=true ∨ a 1938=true ∨ a 1954=true ∨ a 1956=true)
  (v34 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 934=true ∨ a 1334=true ∨ a 1430=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1842=true ∨ a 1844=true ∨ a 1940=true)
  (v35 : a 658=true ∨ a 690=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 914=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1430=true ∨ a 1460=true ∨ a 1682=true ∨ a 1700=true ∨ a 1714=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1828=true ∨ a 1844=true ∨ a 1938=true ∨ a 1940=true ∨ a 1956=true)
  (v36 : a 658=true ∨ a 662=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 1206=true ∨ a 1446=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1716=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1938=true ∨ a 1954=true ∨ a 1956=true)
  (v37 : a 658=true ∨ a 690=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 932=true ∨ a 946=true ∨ a 948=true ∨ a 1206=true ∨ a 1460=true ∨ a 1682=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1812=true ∨ a 1828=true ∨ a 1844=true ∨ a 1938=true ∨ a 1940=true ∨ a 1956=true)
  (v38 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1188=true ∨ a 1190=true ∨ a 1204=true ∨ a 1206=true ∨ a 1444=true ∨ a 1458=true ∨ a 1460=true ∨ a 1682=true ∨ a 1714=true ∨ a 1812=true ∨ a 1826=true ∨ a 1828=true ∨ a 1842=true ∨ a 1844=true ∨ a 1938=true ∨ a 1940=true ∨ a 1954=true)
  (v39 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1300=true ∨ a 1302=true ∨ a 1332=true ∨ a 1428=true ∨ a 1430=true ∨ a 1458=true ∨ a 1460=true ∨ a 1682=true ∨ a 1700=true ∨ a 1714=true ∨ a 1716=true ∨ a 1826=true ∨ a 1828=true ∨ a 1842=true ∨ a 1938=true ∨ a 1954=true ∨ a 1956=true)
  (v40 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1188=true ∨ a 1190=true ∨ a 1204=true ∨ a 1206=true ∨ a 1430=true ∨ a 1444=true ∨ a 1446=true ∨ a 1682=true ∨ a 1686=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1938=true ∨ a 1940=true ∨ a 1954=true)
  (v41 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1314=true ∨ a 1318=true ∨ a 1330=true ∨ a 1430=true ∨ a 1442=true ∨ a 1446=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1812=true ∨ a 1814=true ∨ a 1828=true ∨ a 1938=true ∨ a 1940=true ∨ a 1956=true)
  (v42 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1206=true ∨ a 1300=true ∨ a 1302=true ∨ a 1332=true ∨ a 1334=true ∨ a 1428=true ∨ a 1430=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1842=true)
  (v43 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1206=true ∨ a 1314=true ∨ a 1318=true ∨ a 1330=true ∨ a 1334=true ∨ a 1442=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1828=true ∨ a 1844=true)
  (v44 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1300=true ∨ a 1332=true ∨ a 1428=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true ∨ a 1826=true ∨ a 1842=true ∨ a 1938=true ∨ a 1954=true)
  (v45 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1188=true ∨ a 1204=true ∨ a 1444=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true ∨ a 1826=true ∨ a 1842=true ∨ a 1938=true ∨ a 1954=true)
  (v46 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1314=true ∨ a 1318=true ∨ a 1430=true ∨ a 1442=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true ∨ a 1812=true ∨ a 1814=true ∨ a 1938=true ∨ a 1940=true)
  (v47 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1188=true ∨ a 1190=true ∨ a 1430=true ∨ a 1444=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true ∨ a 1812=true ∨ a 1814=true ∨ a 1938=true ∨ a 1940=true)
  (v48 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1206=true ∨ a 1314=true ∨ a 1318=true ∨ a 1330=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1938=true)
  (v49 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1206=true ∨ a 1300=true ∨ a 1302=true ∨ a 1332=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1938=true)
  (v50 : a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1190=true ∨ a 1206=true ∨ a 1458=true ∨ a 1460=true ∨ a 1700=true ∨ a 1716=true ∨ a 1812=true ∨ a 1826=true ∨ a 1828=true ∨ a 1842=true ∨ a 1844=true ∨ a 1940=true ∨ a 1954=true ∨ a 1956=true)
  (v51 : a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1302=true ∨ a 1430=true ∨ a 1458=true ∨ a 1460=true ∨ a 1700=true ∨ a 1716=true ∨ a 1812=true ∨ a 1826=true ∨ a 1828=true ∨ a 1842=true ∨ a 1844=true ∨ a 1940=true ∨ a 1954=true ∨ a 1956=true)
  (v52 : a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1204=true ∨ a 1206=true ∨ a 1430=true ∨ a 1446=true ∨ a 1700=true ∨ a 1702=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1940=true ∨ a 1954=true ∨ a 1956=true)
  (v53 : a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1330=true ∨ a 1430=true ∨ a 1446=true ∨ a 1458=true ∨ a 1700=true ∨ a 1702=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1940=true ∨ a 1954=true ∨ a 1956=true)
  (v54 : a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1206=true ∨ a 1334=true ∨ a 1428=true ∨ a 1430=true ∨ a 1700=true ∨ a 1702=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1842=true ∨ a 1844=true)
  (v55 : a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1206=true ∨ a 1334=true ∨ a 1442=true ∨ a 1458=true ∨ a 1700=true ∨ a 1702=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1842=true ∨ a 1844=true)
  (v56 : a 658=true ∨ a 662=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1204=true ∨ a 1206=true ∨ a 1446=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1938=true ∨ a 1954=true ∨ a 1956=true)
  (v57 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1334=true ∨ a 1428=true ∨ a 1430=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1842=true ∨ a 1844=true)
  (v58 : a 658=true ∨ a 690=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1190=true ∨ a 1206=true ∨ a 1460=true ∨ a 1682=true ∨ a 1700=true ∨ a 1714=true ∨ a 1716=true ∨ a 1812=true ∨ a 1828=true ∨ a 1844=true ∨ a 1938=true ∨ a 1940=true ∨ a 1956=true)
  (v59 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1334=true ∨ a 1442=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1842=true ∨ a 1844=true)
  (v60 : a 658=true ∨ a 690=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1302=true ∨ a 1430=true ∨ a 1460=true ∨ a 1682=true ∨ a 1700=true ∨ a 1714=true ∨ a 1716=true ∨ a 1812=true ∨ a 1828=true ∨ a 1844=true ∨ a 1938=true ∨ a 1940=true ∨ a 1956=true)
  (v61 : a 658=true ∨ a 662=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1330=true ∨ a 1446=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1938=true ∨ a 1954=true ∨ a 1956=true)
  (v62 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1190=true ∨ a 1206=true ∨ a 1458=true ∨ a 1682=true ∨ a 1700=true ∨ a 1714=true ∨ a 1716=true ∨ a 1826=true ∨ a 1828=true ∨ a 1842=true ∨ a 1938=true ∨ a 1954=true ∨ a 1956=true)
  (v63 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1302=true ∨ a 1430=true ∨ a 1458=true ∨ a 1682=true ∨ a 1714=true ∨ a 1812=true ∨ a 1826=true ∨ a 1828=true ∨ a 1842=true ∨ a 1844=true ∨ a 1938=true ∨ a 1940=true ∨ a 1954=true)
  (v64 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1204=true ∨ a 1206=true ∨ a 1430=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1812=true ∨ a 1814=true ∨ a 1828=true ∨ a 1938=true ∨ a 1940=true ∨ a 1956=true)
  (v65 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1330=true ∨ a 1430=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1938=true ∨ a 1940=true ∨ a 1954=true)
  (v66 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1206=true ∨ a 1428=true ∨ a 1430=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true ∨ a 1828=true ∨ a 1844=true)
  (v67 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 914=true ∨ a 918=true ∨ a 932=true ∨ a 934=true ∨ a 946=true ∨ a 948=true ∨ a 1206=true ∨ a 1442=true ∨ a 1458=true ∨ a 1682=true ∨ a 1686=true ∨ a 1700=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1826=true ∨ a 1828=true ∨ a 1830=true ∨ a 1842=true)
  (v68 : a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1188=true ∨ a 1190=true ∨ a 1204=true ∨ a 1206=true ∨ a 1300=true ∨ a 1302=true ∨ a 1318=true ∨ a 1332=true ∨ a 1334=true ∨ a 1428=true ∨ a 1430=true ∨ a 1444=true ∨ a 1446=true ∨ a 1458=true ∨ a 1460=true ∨ a 1826=true ∨ a 1842=true ∨ a 1954=true)
  (v69 : a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1188=true ∨ a 1190=true ∨ a 1204=true ∨ a 1206=true ∨ a 1314=true ∨ a 1318=true ∨ a 1330=true ∨ a 1332=true ∨ a 1334=true ∨ a 1430=true ∨ a 1442=true ∨ a 1444=true ∨ a 1446=true ∨ a 1458=true ∨ a 1460=true ∨ a 1812=true ∨ a 1814=true ∨ a 1940=true)
  (v70 : a 804=true ∨ a 806=true ∨ a 820=true ∨ a 822=true ∨ a 932=true ∨ a 934=true ∨ a 948=true ∨ a 1206=true ∨ a 1300=true ∨ a 1302=true ∨ a 1314=true ∨ a 1318=true ∨ a 1330=true ∨ a 1332=true ∨ a 1334=true ∨ a 1428=true ∨ a 1430=true ∨ a 1442=true ∨ a 1444=true ∨ a 1446=true ∨ a 1458=true ∨ a 1460=true ∨ a 1700=true ∨ a 1702=true ∨ a 1716=true)
  (v71 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 918=true ∨ a 946=true ∨ a 1190=true ∨ a 1206=true ∨ a 1300=true ∨ a 1302=true ∨ a 1318=true ∨ a 1332=true ∨ a 1334=true ∨ a 1428=true ∨ a 1430=true ∨ a 1444=true ∨ a 1446=true ∨ a 1458=true ∨ a 1460=true ∨ a 1700=true ∨ a 1716=true ∨ a 1826=true ∨ a 1842=true ∨ a 1954=true)
  (v72 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 918=true ∨ a 946=true ∨ a 1188=true ∨ a 1190=true ∨ a 1204=true ∨ a 1206=true ∨ a 1302=true ∨ a 1318=true ∨ a 1332=true ∨ a 1334=true ∨ a 1430=true ∨ a 1444=true ∨ a 1446=true ∨ a 1458=true ∨ a 1460=true ∨ a 1812=true ∨ a 1826=true ∨ a 1842=true ∨ a 1940=true ∨ a 1954=true)
  (v73 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 918=true ∨ a 946=true ∨ a 1204=true ∨ a 1206=true ∨ a 1314=true ∨ a 1318=true ∨ a 1330=true ∨ a 1332=true ∨ a 1334=true ∨ a 1430=true ∨ a 1442=true ∨ a 1444=true ∨ a 1446=true ∨ a 1458=true ∨ a 1460=true ∨ a 1700=true ∨ a 1702=true ∨ a 1812=true ∨ a 1814=true ∨ a 1940=true)
  (v74 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 918=true ∨ a 946=true ∨ a 1188=true ∨ a 1190=true ∨ a 1204=true ∨ a 1206=true ∨ a 1318=true ∨ a 1330=true ∨ a 1332=true ∨ a 1334=true ∨ a 1430=true ∨ a 1444=true ∨ a 1446=true ∨ a 1458=true ∨ a 1460=true ∨ a 1812=true ∨ a 1814=true ∨ a 1826=true ∨ a 1940=true ∨ a 1954=true)
  (v75 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 918=true ∨ a 946=true ∨ a 1206=true ∨ a 1314=true ∨ a 1318=true ∨ a 1330=true ∨ a 1332=true ∨ a 1334=true ∨ a 1428=true ∨ a 1430=true ∨ a 1442=true ∨ a 1444=true ∨ a 1446=true ∨ a 1458=true ∨ a 1460=true ∨ a 1700=true ∨ a 1702=true ∨ a 1716=true ∨ a 1812=true ∨ a 1814=true)
  (v76 : a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 914=true ∨ a 918=true ∨ a 946=true ∨ a 1206=true ∨ a 1300=true ∨ a 1302=true ∨ a 1318=true ∨ a 1332=true ∨ a 1334=true ∨ a 1428=true ∨ a 1430=true ∨ a 1442=true ∨ a 1444=true ∨ a 1446=true ∨ a 1458=true ∨ a 1460=true ∨ a 1700=true ∨ a 1702=true ∨ a 1716=true ∨ a 1826=true ∨ a 1842=true)
  (v77 : RowJoin r edge 585 1 3)
  (v78 : RowJoin r edge 585 1 5)
  (v79 : RowJoin r edge 585 1 7)
  (v80 : RowJoin r edge 585 1 9)
  (v81 : RowJoin r edge 585 1 11)
  (v82 : RowJoin r edge 585 1 14)
  (v83 : RowJoin r edge 585 3 5)
  (v84 : RowJoin r edge 585 3 7)
  (v85 : RowJoin r edge 585 3 9)
  (v86 : RowJoin r edge 585 3 11)
  (v87 : RowJoin r edge 585 3 14)
  (v88 : RowJoin r edge 585 5 7)
  (v89 : RowJoin r edge 585 5 9)
  (v90 : RowJoin r edge 585 5 11)
  (v91 : RowJoin r edge 585 5 14)
  (v92 : RowJoin r edge 585 7 9)
  (v93 : RowJoin r edge 585 7 11)
  (v94 : RowJoin r edge 585 7 14)
  (v95 : RowJoin r edge 585 9 11)
  (v96 : RowJoin r edge 585 9 14)
  (v97 : RowJoin r edge 585 11 14)
  (v98 : RowJoin r edge 658 0 4)
  (v99 : RowJoin r edge 658 0 7)
  (v100 : RowJoin r edge 658 0 8)
  (v101 : RowJoin r edge 658 0 11)
  (v102 : RowJoin r edge 658 0 12)
  (v103 : RowJoin r edge 658 0 14)
  (v104 : RowJoin r edge 658 3 4)
  (v105 : RowJoin r edge 658 3 8)
  (v106 : RowJoin r edge 658 3 12)
  (v107 : RowJoin r edge 658 4 8)
  (v108 : RowJoin r edge 658 4 11)
  (v109 : RowJoin r edge 658 4 12)
  (v110 : RowJoin r edge 658 4 14)
  (v111 : RowJoin r edge 658 7 8)
  (v112 : RowJoin r edge 658 7 12)
  (v113 : RowJoin r edge 658 8 12)
  (v114 : RowJoin r edge 658 8 14)
  (v115 : RowJoin r edge 658 11 12)
  (v116 : RowJoin r edge 662 0 2)
  (v117 : RowJoin r edge 662 0 4)
  (v118 : RowJoin r edge 662 0 7)
  (v119 : RowJoin r edge 662 0 8)
  (v120 : RowJoin r edge 662 0 11)
  (v121 : RowJoin r edge 662 0 12)
  (v122 : RowJoin r edge 662 0 14)
  (v123 : RowJoin r edge 662 4 8)
  (v124 : RowJoin r edge 662 4 11)
  (v125 : RowJoin r edge 662 4 12)
  (v126 : RowJoin r edge 662 4 14)
  (v127 : RowJoin r edge 662 7 8)
  (v128 : RowJoin r edge 662 7 12)
  (v129 : RowJoin r edge 662 8 12)
  (v130 : RowJoin r edge 662 8 14)
  (v131 : RowJoin r edge 662 11 12)
  (v132 : RowJoin r edge 690 0 4)
  (v133 : RowJoin r edge 690 0 8)
  (v134 : RowJoin r edge 690 0 11)
  (v135 : RowJoin r edge 690 0 12)
  (v136 : RowJoin r edge 690 0 14)
  (v137 : RowJoin r edge 690 3 4)
  (v138 : RowJoin r edge 690 3 8)
  (v139 : RowJoin r edge 690 3 12)
  (v140 : RowJoin r edge 690 4 6)
  (v141 : RowJoin r edge 690 4 8)
  (v142 : RowJoin r edge 690 4 11)
  (v143 : RowJoin r edge 690 4 12)
  (v144 : RowJoin r edge 690 4 14)
  (v145 : RowJoin r edge 690 8 12)
  (v146 : RowJoin r edge 690 8 14)
  (v147 : RowJoin r edge 690 11 12)
  (v148 : RowJoin r edge 694 0 2)
  (v149 : RowJoin r edge 694 0 4)
  (v150 : RowJoin r edge 694 0 8)
  (v151 : RowJoin r edge 694 0 12)
  (v152 : RowJoin r edge 694 4 6)
  (v153 : RowJoin r edge 694 4 8)
  (v154 : RowJoin r edge 694 4 12)
  (v155 : RowJoin r edge 694 6 8)
  (v156 : RowJoin r edge 694 8 12)
  (v157 : RowJoin r edge 694 8 14)
  (v158 : RowJoin r edge 804 1 6)
  (v159 : RowJoin r edge 804 1 10)
  (v160 : RowJoin r edge 804 1 12)
  (v161 : RowJoin r edge 804 2 5)
  (v162 : RowJoin r edge 804 2 6)
  (v163 : RowJoin r edge 804 2 9)
  (v164 : RowJoin r edge 804 2 10)
  (v165 : RowJoin r edge 804 2 12)
  (v166 : RowJoin r edge 804 2 14)
  (v167 : RowJoin r edge 804 5 10)
  (v168 : RowJoin r edge 804 5 12)
  (v169 : RowJoin r edge 804 6 9)
  (v170 : RowJoin r edge 804 6 10)
  (v171 : RowJoin r edge 804 6 12)
  (v172 : RowJoin r edge 804 6 14)
  (v173 : RowJoin r edge 804 9 12)
  (v174 : RowJoin r edge 804 10 12)
  (v175 : RowJoin r edge 804 10 14)
  (v176 : RowJoin r edge 806 0 2)
  (v177 : RowJoin r edge 806 0 6)
  (v178 : RowJoin r edge 806 0 10)
  (v179 : RowJoin r edge 806 2 6)
  (v180 : RowJoin r edge 806 2 9)
  (v181 : RowJoin r edge 806 2 10)
  (v182 : RowJoin r edge 806 2 12)
  (v183 : RowJoin r edge 806 2 14)
  (v184 : RowJoin r edge 806 5 10)
  (v185 : RowJoin r edge 806 5 12)
  (v186 : RowJoin r edge 806 6 9)
  (v187 : RowJoin r edge 806 6 10)
  (v188 : RowJoin r edge 806 6 12)
  (v189 : RowJoin r edge 806 6 14)
  (v190 : RowJoin r edge 806 9 12)
  (v191 : RowJoin r edge 806 10 12)
  (v192 : RowJoin r edge 806 10 14)
  (v193 : RowJoin r edge 820 1 10)
  (v194 : RowJoin r edge 820 1 12)
  (v195 : RowJoin r edge 820 2 4)
  (v196 : RowJoin r edge 820 2 6)
  (v197 : RowJoin r edge 820 2 9)
  (v198 : RowJoin r edge 820 2 10)
  (v199 : RowJoin r edge 820 2 12)
  (v200 : RowJoin r edge 820 2 14)
  (v201 : RowJoin r edge 820 4 6)
  (v202 : RowJoin r edge 820 4 10)
  (v203 : RowJoin r edge 820 6 9)
  (v204 : RowJoin r edge 820 6 10)
  (v205 : RowJoin r edge 820 6 12)
  (v206 : RowJoin r edge 820 6 14)
  (v207 : RowJoin r edge 820 9 12)
  (v208 : RowJoin r edge 820 10 12)
  (v209 : RowJoin r edge 820 10 14)
  (v210 : RowJoin r edge 822 0 2)
  (v211 : RowJoin r edge 822 0 6)
  (v212 : RowJoin r edge 822 0 10)
  (v213 : RowJoin r edge 822 2 4)
  (v214 : RowJoin r edge 822 2 6)
  (v215 : RowJoin r edge 822 2 10)
  (v216 : RowJoin r edge 822 2 12)
  (v217 : RowJoin r edge 822 4 6)
  (v218 : RowJoin r edge 822 4 10)
  (v219 : RowJoin r edge 822 6 10)
  (v220 : RowJoin r edge 822 6 12)
  (v221 : RowJoin r edge 822 10 12)
  (v222 : RowJoin r edge 914 0 4)
  (v223 : RowJoin r edge 914 0 7)
  (v224 : RowJoin r edge 914 0 8)
  (v225 : RowJoin r edge 914 0 12)
  (v226 : RowJoin r edge 914 0 14)
  (v227 : RowJoin r edge 914 3 4)
  (v228 : RowJoin r edge 914 3 8)
  (v229 : RowJoin r edge 914 3 12)
  (v230 : RowJoin r edge 914 4 8)
  (v231 : RowJoin r edge 914 4 12)
  (v232 : RowJoin r edge 914 4 14)
  (v233 : RowJoin r edge 914 7 8)
  (v234 : RowJoin r edge 914 7 12)
  (v235 : RowJoin r edge 914 8 10)
  (v236 : RowJoin r edge 914 8 12)
  (v237 : RowJoin r edge 914 8 14)
  (v238 : RowJoin r edge 918 0 2)
  (v239 : RowJoin r edge 918 0 4)
  (v240 : RowJoin r edge 918 0 8)
  (v241 : RowJoin r edge 918 0 12)
  (v242 : RowJoin r edge 918 0 14)
  (v243 : RowJoin r edge 918 4 8)
  (v244 : RowJoin r edge 918 4 12)
  (v245 : RowJoin r edge 918 8 10)
  (v246 : RowJoin r edge 918 8 12)
  (v247 : RowJoin r edge 932 1 6)
  (v248 : RowJoin r edge 932 1 12)
  (v249 : RowJoin r edge 932 2 5)
  (v250 : RowJoin r edge 932 2 6)
  (v251 : RowJoin r edge 932 2 8)
  (v252 : RowJoin r edge 932 2 10)
  (v253 : RowJoin r edge 932 2 12)
  (v254 : RowJoin r edge 932 2 14)
  (v255 : RowJoin r edge 932 5 12)
  (v256 : RowJoin r edge 932 6 8)
  (v257 : RowJoin r edge 932 6 10)
  (v258 : RowJoin r edge 932 6 12)
  (v259 : RowJoin r edge 932 6 14)
  (v260 : RowJoin r edge 932 8 10)
  (v261 : RowJoin r edge 932 10 12)
  (v262 : RowJoin r edge 934 0 2)
  (v263 : RowJoin r edge 934 0 6)
  (v264 : RowJoin r edge 934 0 10)
  (v265 : RowJoin r edge 934 2 6)
  (v266 : RowJoin r edge 934 2 8)
  (v267 : RowJoin r edge 934 2 10)
  (v268 : RowJoin r edge 934 2 12)
  (v269 : RowJoin r edge 934 6 8)
  (v270 : RowJoin r edge 934 6 10)
  (v271 : RowJoin r edge 934 6 12)
  (v272 : RowJoin r edge 934 8 10)
  (v273 : RowJoin r edge 934 10 12)
  (v274 : RowJoin r edge 946 0 4)
  (v275 : RowJoin r edge 946 0 8)
  (v276 : RowJoin r edge 946 0 12)
  (v277 : RowJoin r edge 946 0 14)
  (v278 : RowJoin r edge 946 4 6)
  (v279 : RowJoin r edge 946 4 8)
  (v280 : RowJoin r edge 946 4 12)
  (v281 : RowJoin r edge 946 4 14)
  (v282 : RowJoin r edge 946 8 10)
  (v283 : RowJoin r edge 946 8 12)
  (v284 : RowJoin r edge 948 1 6)
  (v285 : RowJoin r edge 948 2 4)
  (v286 : RowJoin r edge 948 2 6)
  (v287 : RowJoin r edge 948 2 8)
  (v288 : RowJoin r edge 948 2 10)
  (v289 : RowJoin r edge 948 2 12)
  (v290 : RowJoin r edge 948 4 6)
  (v291 : RowJoin r edge 948 4 10)
  (v292 : RowJoin r edge 948 6 10)
  (v293 : RowJoin r edge 948 6 12)
  (v294 : RowJoin r edge 948 8 10)
  (v295 : RowJoin r edge 948 10 12)
  (v296 : RowJoin r edge 1188 1 2)
  (v297 : RowJoin r edge 1188 1 6)
  (v298 : RowJoin r edge 1188 1 8)
  (v299 : RowJoin r edge 1188 1 13)
  (v300 : RowJoin r edge 1188 2 5)
  (v301 : RowJoin r edge 1188 2 11)
  (v302 : RowJoin r edge 1188 5 6)
  (v303 : RowJoin r edge 1188 5 8)
  (v304 : RowJoin r edge 1188 5 13)
  (v305 : RowJoin r edge 1188 6 11)
  (v306 : RowJoin r edge 1188 11 13)
  (v307 : RowJoin r edge 1190 0 2)
  (v308 : RowJoin r edge 1190 2 5)
  (v309 : RowJoin r edge 1190 2 11)
  (v310 : RowJoin r edge 1190 5 6)
  (v311 : RowJoin r edge 1190 5 8)
  (v312 : RowJoin r edge 1190 5 13)
  (v313 : RowJoin r edge 1190 6 11)
  (v314 : RowJoin r edge 1190 8 11)
  (v315 : RowJoin r edge 1190 11 13)
  (v316 : RowJoin r edge 1204 1 2)
  (v317 : RowJoin r edge 1204 1 4)
  (v318 : RowJoin r edge 1204 1 6)
  (v319 : RowJoin r edge 1204 1 8)
  (v320 : RowJoin r edge 1204 1 13)
  (v321 : RowJoin r edge 1204 2 11)
  (v322 : RowJoin r edge 1204 4 6)
  (v323 : RowJoin r edge 1204 6 11)
  (v324 : RowJoin r edge 1204 11 13)
  (v325 : RowJoin r edge 1206 0 2)
  (v326 : RowJoin r edge 1206 0 6)
  (v327 : RowJoin r edge 1206 0 13)
  (v328 : RowJoin r edge 1206 2 4)
  (v329 : RowJoin r edge 1206 2 6)
  (v330 : RowJoin r edge 1206 2 8)
  (v331 : RowJoin r edge 1206 2 11)
  (v332 : RowJoin r edge 1206 2 13)
  (v333 : RowJoin r edge 1206 4 6)
  (v334 : RowJoin r edge 1206 4 13)
  (v335 : RowJoin r edge 1206 6 8)
  (v336 : RowJoin r edge 1206 6 11)
  (v337 : RowJoin r edge 1206 6 13)
  (v338 : RowJoin r edge 1206 8 13)
  (v339 : RowJoin r edge 1206 11 13)
  (v340 : RowJoin r edge 1300 1 2)
  (v341 : RowJoin r edge 1300 1 4)
  (v342 : RowJoin r edge 1300 1 10)
  (v343 : RowJoin r edge 1300 1 13)
  (v344 : RowJoin r edge 1300 2 7)
  (v345 : RowJoin r edge 1300 2 9)
  (v346 : RowJoin r edge 1300 4 9)
  (v347 : RowJoin r edge 1300 7 10)
  (v348 : RowJoin r edge 1300 7 13)
  (v349 : RowJoin r edge 1300 9 10)
  (v350 : RowJoin r edge 1300 9 13)
  (v351 : RowJoin r edge 1302 0 2)
  (v352 : RowJoin r edge 1302 0 9)
  (v353 : RowJoin r edge 1302 2 7)
  (v354 : RowJoin r edge 1302 2 9)
  (v355 : RowJoin r edge 1302 4 9)
  (v356 : RowJoin r edge 1302 7 10)
  (v357 : RowJoin r edge 1302 7 13)
  (v358 : RowJoin r edge 1302 9 10)
  (v359 : RowJoin r edge 1302 9 13)
  (v360 : RowJoin r edge 1314 0 5)
  (v361 : RowJoin r edge 1314 0 9)
  (v362 : RowJoin r edge 1314 3 6)
  (v363 : RowJoin r edge 1314 3 10)
  (v364 : RowJoin r edge 1314 3 13)
  (v365 : RowJoin r edge 1314 5 6)
  (v366 : RowJoin r edge 1314 5 10)
  (v367 : RowJoin r edge 1314 5 13)
  (v368 : RowJoin r edge 1314 6 9)
  (v369 : RowJoin r edge 1314 9 10)
  (v370 : RowJoin r edge 1314 9 13)
  (v371 : RowJoin r edge 1318 0 2)
  (v372 : RowJoin r edge 1318 0 5)
  (v373 : RowJoin r edge 1318 0 6)
  (v374 : RowJoin r edge 1318 0 9)
  (v375 : RowJoin r edge 1318 0 10)
  (v376 : RowJoin r edge 1318 0 13)
  (v377 : RowJoin r edge 1318 2 5)
  (v378 : RowJoin r edge 1318 2 9)
  (v379 : RowJoin r edge 1318 5 6)
  (v380 : RowJoin r edge 1318 5 10)
  (v381 : RowJoin r edge 1318 5 13)
  (v382 : RowJoin r edge 1318 6 9)
  (v383 : RowJoin r edge 1318 6 10)
  (v384 : RowJoin r edge 1318 6 13)
  (v385 : RowJoin r edge 1318 9 10)
  (v386 : RowJoin r edge 1318 9 13)
  (v387 : RowJoin r edge 1318 10 13)
  (v388 : RowJoin r edge 1330 0 9)
  (v389 : RowJoin r edge 1330 3 6)
  (v390 : RowJoin r edge 1330 3 10)
  (v391 : RowJoin r edge 1330 3 13)
  (v392 : RowJoin r edge 1330 4 6)
  (v393 : RowJoin r edge 1330 4 9)
  (v394 : RowJoin r edge 1330 6 9)
  (v395 : RowJoin r edge 1330 9 10)
  (v396 : RowJoin r edge 1330 9 13)
  (v397 : RowJoin r edge 1332 1 2)
  (v398 : RowJoin r edge 1332 1 4)
  (v399 : RowJoin r edge 1332 1 6)
  (v400 : RowJoin r edge 1332 1 10)
  (v401 : RowJoin r edge 1332 1 13)
  (v402 : RowJoin r edge 1332 2 4)
  (v403 : RowJoin r edge 1332 2 9)
  (v404 : RowJoin r edge 1332 2 13)
  (v405 : RowJoin r edge 1332 4 6)
  (v406 : RowJoin r edge 1332 4 9)
  (v407 : RowJoin r edge 1332 4 10)
  (v408 : RowJoin r edge 1332 4 13)
  (v409 : RowJoin r edge 1332 6 9)
  (v410 : RowJoin r edge 1332 9 10)
  (v411 : RowJoin r edge 1332 9 13)
  (v412 : RowJoin r edge 1332 10 13)
  (v413 : RowJoin r edge 1334 0 10)
  (v414 : RowJoin r edge 1334 0 13)
  (v415 : RowJoin r edge 1334 4 10)
  (v416 : RowJoin r edge 1334 4 13)
  (v417 : RowJoin r edge 1334 10 13)
  (v418 : RowJoin r edge 1428 1 2)
  (v419 : RowJoin r edge 1428 1 4)
  (v420 : RowJoin r edge 1428 1 8)
  (v421 : RowJoin r edge 1428 1 10)
  (v422 : RowJoin r edge 1428 1 13)
  (v423 : RowJoin r edge 1428 2 7)
  (v424 : RowJoin r edge 1428 4 7)
  (v425 : RowJoin r edge 1428 7 10)
  (v426 : RowJoin r edge 1428 7 13)
  (v427 : RowJoin r edge 1428 8 10)
  (v428 : RowJoin r edge 1430 0 2)
  (v429 : RowJoin r edge 1430 0 10)
  (v430 : RowJoin r edge 1430 0 13)
  (v431 : RowJoin r edge 1430 2 4)
  (v432 : RowJoin r edge 1430 2 7)
  (v433 : RowJoin r edge 1430 2 8)
  (v434 : RowJoin r edge 1430 2 10)
  (v435 : RowJoin r edge 1430 2 13)
  (v436 : RowJoin r edge 1430 4 10)
  (v437 : RowJoin r edge 1430 4 13)
  (v438 : RowJoin r edge 1430 7 10)
  (v439 : RowJoin r edge 1430 7 13)
  (v440 : RowJoin r edge 1430 8 10)
  (v441 : RowJoin r edge 1430 8 13)
  (v442 : RowJoin r edge 1430 10 13)
  (v443 : RowJoin r edge 1442 0 5)
  (v444 : RowJoin r edge 1442 3 6)
  (v445 : RowJoin r edge 1442 3 10)
  (v446 : RowJoin r edge 1442 3 13)
  (v447 : RowJoin r edge 1442 5 6)
  (v448 : RowJoin r edge 1442 5 8)
  (v449 : RowJoin r edge 1442 5 10)
  (v450 : RowJoin r edge 1442 5 13)
  (v451 : RowJoin r edge 1442 8 10)
  (v452 : RowJoin r edge 1444 1 6)
  (v453 : RowJoin r edge 1444 1 8)
  (v454 : RowJoin r edge 1444 1 13)
  (v455 : RowJoin r edge 1444 2 5)
  (v456 : RowJoin r edge 1444 2 8)
  (v457 : RowJoin r edge 1444 2 13)
  (v458 : RowJoin r edge 1444 5 6)
  (v459 : RowJoin r edge 1444 5 8)
  (v460 : RowJoin r edge 1444 5 10)
  (v461 : RowJoin r edge 1444 5 13)
  (v462 : RowJoin r edge 1444 6 8)
  (v463 : RowJoin r edge 1444 6 13)
  (v464 : RowJoin r edge 1444 8 10)
  (v465 : RowJoin r edge 1444 8 13)
  (v466 : RowJoin r edge 1446 0 6)
  (v467 : RowJoin r edge 1446 0 13)
  (v468 : RowJoin r edge 1446 6 8)
  (v469 : RowJoin r edge 1446 6 13)
  (v470 : RowJoin r edge 1446 8 10)
  (v471 : RowJoin r edge 1446 8 13)
  (v472 : RowJoin r edge 1458 0 6)
  (v473 : RowJoin r edge 1458 0 10)
  (v474 : RowJoin r edge 1458 0 13)
  (v475 : RowJoin r edge 1458 3 6)
  (v476 : RowJoin r edge 1458 3 10)
  (v477 : RowJoin r edge 1458 3 13)
  (v478 : RowJoin r edge 1458 4 6)
  (v479 : RowJoin r edge 1458 4 10)
  (v480 : RowJoin r edge 1458 4 13)
  (v481 : RowJoin r edge 1458 6 8)
  (v482 : RowJoin r edge 1458 6 10)
  (v483 : RowJoin r edge 1458 6 13)
  (v484 : RowJoin r edge 1458 8 10)
  (v485 : RowJoin r edge 1458 8 13)
  (v486 : RowJoin r edge 1458 10 13)
  (v487 : RowJoin r edge 1460 1 13)
  (v488 : RowJoin r edge 1460 2 4)
  (v489 : RowJoin r edge 1460 2 8)
  (v490 : RowJoin r edge 1460 2 13)
  (v491 : RowJoin r edge 1460 4 6)
  (v492 : RowJoin r edge 1460 4 13)
  (v493 : RowJoin r edge 1460 8 13)
  (v494 : RowJoin r edge 1682 0 4)
  (v495 : RowJoin r edge 1682 0 7)
  (v496 : RowJoin r edge 1682 0 8)
  (v497 : RowJoin r edge 1682 0 11)
  (v498 : RowJoin r edge 1682 0 12)
  (v499 : RowJoin r edge 1682 0 13)
  (v500 : RowJoin r edge 1682 3 4)
  (v501 : RowJoin r edge 1682 3 8)
  (v502 : RowJoin r edge 1682 3 12)
  (v503 : RowJoin r edge 1682 4 8)
  (v504 : RowJoin r edge 1682 4 11)
  (v505 : RowJoin r edge 1682 4 12)
  (v506 : RowJoin r edge 1682 4 13)
  (v507 : RowJoin r edge 1682 7 8)
  (v508 : RowJoin r edge 1682 7 12)
  (v509 : RowJoin r edge 1682 8 12)
  (v510 : RowJoin r edge 1682 11 12)
  (v511 : RowJoin r edge 1682 12 13)
  (v512 : RowJoin r edge 1686 0 2)
  (v513 : RowJoin r edge 1686 0 4)
  (v514 : RowJoin r edge 1686 0 8)
  (v515 : RowJoin r edge 1686 0 11)
  (v516 : RowJoin r edge 1686 0 12)
  (v517 : RowJoin r edge 1686 0 13)
  (v518 : RowJoin r edge 1686 4 8)
  (v519 : RowJoin r edge 1686 4 11)
  (v520 : RowJoin r edge 1686 4 12)
  (v521 : RowJoin r edge 1686 7 8)
  (v522 : RowJoin r edge 1686 8 12)
  (v523 : RowJoin r edge 1686 12 13)
  (v524 : RowJoin r edge 1700 1 2)
  (v525 : RowJoin r edge 1700 1 6)
  (v526 : RowJoin r edge 1700 1 8)
  (v527 : RowJoin r edge 1700 1 13)
  (v528 : RowJoin r edge 1700 2 5)
  (v529 : RowJoin r edge 1700 2 6)
  (v530 : RowJoin r edge 1700 2 8)
  (v531 : RowJoin r edge 1700 2 13)
  (v532 : RowJoin r edge 1700 5 6)
  (v533 : RowJoin r edge 1700 5 8)
  (v534 : RowJoin r edge 1700 5 13)
  (v535 : RowJoin r edge 1700 6 8)
  (v536 : RowJoin r edge 1700 6 11)
  (v537 : RowJoin r edge 1700 6 13)
  (v538 : RowJoin r edge 1700 8 13)
  (v539 : RowJoin r edge 1700 11 13)
  (v540 : RowJoin r edge 1700 12 13)
  (v541 : RowJoin r edge 1702 0 2)
  (v542 : RowJoin r edge 1702 0 6)
  (v543 : RowJoin r edge 1702 0 13)
  (v544 : RowJoin r edge 1702 2 5)
  (v545 : RowJoin r edge 1702 2 6)
  (v546 : RowJoin r edge 1702 2 8)
  (v547 : RowJoin r edge 1702 2 13)
  (v548 : RowJoin r edge 1702 5 6)
  (v549 : RowJoin r edge 1702 5 8)
  (v550 : RowJoin r edge 1702 5 13)
  (v551 : RowJoin r edge 1702 6 8)
  (v552 : RowJoin r edge 1702 6 13)
  (v553 : RowJoin r edge 1702 8 13)
  (v554 : RowJoin r edge 1702 12 13)
  (v555 : RowJoin r edge 1714 0 4)
  (v556 : RowJoin r edge 1714 0 8)
  (v557 : RowJoin r edge 1714 0 11)
  (v558 : RowJoin r edge 1714 0 12)
  (v559 : RowJoin r edge 1714 4 6)
  (v560 : RowJoin r edge 1714 4 8)
  (v561 : RowJoin r edge 1714 4 11)
  (v562 : RowJoin r edge 1714 4 12)
  (v563 : RowJoin r edge 1714 8 12)
  (v564 : RowJoin r edge 1714 12 13)
  (v565 : RowJoin r edge 1716 1 2)
  (v566 : RowJoin r edge 1716 1 6)
  (v567 : RowJoin r edge 1716 1 8)
  (v568 : RowJoin r edge 1716 1 13)
  (v569 : RowJoin r edge 1716 2 4)
  (v570 : RowJoin r edge 1716 2 6)
  (v571 : RowJoin r edge 1716 2 8)
  (v572 : RowJoin r edge 1716 2 11)
  (v573 : RowJoin r edge 1716 2 13)
  (v574 : RowJoin r edge 1716 4 6)
  (v575 : RowJoin r edge 1716 4 13)
  (v576 : RowJoin r edge 1716 6 8)
  (v577 : RowJoin r edge 1716 6 13)
  (v578 : RowJoin r edge 1716 8 13)
  (v579 : RowJoin r edge 1716 12 13)
  (v580 : RowJoin r edge 1812 1 4)
  (v581 : RowJoin r edge 1812 1 10)
  (v582 : RowJoin r edge 1812 1 13)
  (v583 : RowJoin r edge 1812 2 4)
  (v584 : RowJoin r edge 1812 2 7)
  (v585 : RowJoin r edge 1812 2 9)
  (v586 : RowJoin r edge 1812 2 10)
  (v587 : RowJoin r edge 1812 2 13)
  (v588 : RowJoin r edge 1812 4 9)
  (v589 : RowJoin r edge 1812 4 10)
  (v590 : RowJoin r edge 1812 4 13)
  (v591 : RowJoin r edge 1812 7 10)
  (v592 : RowJoin r edge 1812 7 13)
  (v593 : RowJoin r edge 1812 9 10)
  (v594 : RowJoin r edge 1812 9 13)
  (v595 : RowJoin r edge 1812 10 13)
  (v596 : RowJoin r edge 1812 12 13)
  (v597 : RowJoin r edge 1814 0 2)
  (v598 : RowJoin r edge 1814 0 4)
  (v599 : RowJoin r edge 1814 0 10)
  (v600 : RowJoin r edge 1814 0 13)
  (v601 : RowJoin r edge 1814 2 4)
  (v602 : RowJoin r edge 1814 2 7)
  (v603 : RowJoin r edge 1814 2 9)
  (v604 : RowJoin r edge 1814 2 10)
  (v605 : RowJoin r edge 1814 2 13)
  (v606 : RowJoin r edge 1814 4 9)
  (v607 : RowJoin r edge 1814 4 10)
  (v608 : RowJoin r edge 1814 4 13)
  (v609 : RowJoin r edge 1814 7 10)
  (v610 : RowJoin r edge 1814 9 10)
  (v611 : RowJoin r edge 1814 9 13)
  (v612 : RowJoin r edge 1814 10 13)
  (v613 : RowJoin r edge 1814 12 13)
  (v614 : RowJoin r edge 1826 0 5)
  (v615 : RowJoin r edge 1826 0 6)
  (v616 : RowJoin r edge 1826 0 9)
  (v617 : RowJoin r edge 1826 0 10)
  (v618 : RowJoin r edge 1826 0 13)
  (v619 : RowJoin r edge 1826 3 6)
  (v620 : RowJoin r edge 1826 3 10)
  (v621 : RowJoin r edge 1826 3 13)
  (v622 : RowJoin r edge 1826 5 6)
  (v623 : RowJoin r edge 1826 5 10)
  (v624 : RowJoin r edge 1826 5 13)
  (v625 : RowJoin r edge 1826 6 9)
  (v626 : RowJoin r edge 1826 6 10)
  (v627 : RowJoin r edge 1826 6 13)
  (v628 : RowJoin r edge 1826 9 10)
  (v629 : RowJoin r edge 1826 9 13)
  (v630 : RowJoin r edge 1826 10 13)
  (v631 : RowJoin r edge 1826 12 13)
  (v632 : RowJoin r edge 1828 2 6)
  (v633 : RowJoin r edge 1828 2 10)
  (v634 : RowJoin r edge 1828 2 12)
  (v635 : RowJoin r edge 1828 6 10)
  (v636 : RowJoin r edge 1828 6 12)
  (v637 : RowJoin r edge 1828 10 12)
  (v638 : RowJoin r edge 1830 0 6)
  (v639 : RowJoin r edge 1830 0 10)
  (v640 : RowJoin r edge 1830 6 9)
  (v641 : RowJoin r edge 1830 6 10)
  (v642 : RowJoin r edge 1830 6 12)
  (v643 : RowJoin r edge 1830 10 12)
  (v644 : RowJoin r edge 1842 0 6)
  (v645 : RowJoin r edge 1842 0 9)
  (v646 : RowJoin r edge 1842 0 10)
  (v647 : RowJoin r edge 1842 0 13)
  (v648 : RowJoin r edge 1842 3 6)
  (v649 : RowJoin r edge 1842 3 10)
  (v650 : RowJoin r edge 1842 4 6)
  (v651 : RowJoin r edge 1842 4 10)
  (v652 : RowJoin r edge 1842 4 13)
  (v653 : RowJoin r edge 1842 6 9)
  (v654 : RowJoin r edge 1842 6 10)
  (v655 : RowJoin r edge 1842 6 13)
  (v656 : RowJoin r edge 1842 9 10)
  (v657 : RowJoin r edge 1842 9 13)
  (v658 : RowJoin r edge 1842 10 13)
  (v659 : RowJoin r edge 1842 12 13)
  (v660 : RowJoin r edge 1844 2 4)
  (v661 : RowJoin r edge 1844 2 9)
  (v662 : RowJoin r edge 1844 2 10)
  (v663 : RowJoin r edge 1844 2 12)
  (v664 : RowJoin r edge 1844 4 10)
  (v665 : RowJoin r edge 1844 4 13)
  (v666 : RowJoin r edge 1844 6 12)
  (v667 : RowJoin r edge 1844 10 12)
  (v668 : RowJoin r edge 1938 0 4)
  (v669 : RowJoin r edge 1938 0 8)
  (v670 : RowJoin r edge 1938 0 12)
  (v671 : RowJoin r edge 1938 3 12)
  (v672 : RowJoin r edge 1938 4 8)
  (v673 : RowJoin r edge 1938 4 12)
  (v674 : RowJoin r edge 1938 8 10)
  (v675 : RowJoin r edge 1938 8 12)
  (v676 : RowJoin r edge 1938 12 13)
  (v677 : RowJoin r edge 1940 1 2)
  (v678 : RowJoin r edge 1940 1 4)
  (v679 : RowJoin r edge 1940 1 10)
  (v680 : RowJoin r edge 1940 1 13)
  (v681 : RowJoin r edge 1940 2 4)
  (v682 : RowJoin r edge 1940 2 7)
  (v683 : RowJoin r edge 1940 2 8)
  (v684 : RowJoin r edge 1940 2 10)
  (v685 : RowJoin r edge 1940 2 13)
  (v686 : RowJoin r edge 1940 4 10)
  (v687 : RowJoin r edge 1940 4 13)
  (v688 : RowJoin r edge 1940 7 10)
  (v689 : RowJoin r edge 1940 8 10)
  (v690 : RowJoin r edge 1940 8 13)
  (v691 : RowJoin r edge 1940 10 13)
  (v692 : RowJoin r edge 1940 12 13)
  (v693 : RowJoin r edge 1954 0 5)
  (v694 : RowJoin r edge 1954 0 6)
  (v695 : RowJoin r edge 1954 0 10)
  (v696 : RowJoin r edge 1954 0 13)
  (v697 : RowJoin r edge 1954 3 6)
  (v698 : RowJoin r edge 1954 3 10)
  (v699 : RowJoin r edge 1954 3 13)
  (v700 : RowJoin r edge 1954 5 6)
  (v701 : RowJoin r edge 1954 5 10)
  (v702 : RowJoin r edge 1954 5 13)
  (v703 : RowJoin r edge 1954 6 8)
  (v704 : RowJoin r edge 1954 6 10)
  (v705 : RowJoin r edge 1954 6 13)
  (v706 : RowJoin r edge 1954 8 10)
  (v707 : RowJoin r edge 1954 10 13)
  (v708 : RowJoin r edge 1954 12 13)
  (v709 : RowJoin r edge 1956 1 6)
  (v710 : RowJoin r edge 1956 2 6)
  (v711 : RowJoin r edge 1956 2 8)
  (v712 : RowJoin r edge 1956 2 12)
  (v713 : RowJoin r edge 1956 6 8)
  (v714 : RowJoin r edge 1956 6 12)
  (v715 : RowJoin r edge 1956 8 13)
  (v716 : RowJoin r edge 1956 10 12)
  (v717 : ColSep c edge 840 0 4)
  (v718 : ColSep c edge 840 0 11)
  (v719 : ColSep c edge 840 2 11)
  (v720 : ColSep c edge 840 4 11)
  (v721 : ColSep c edge 840 4 13)
  (v722 : ColSep c edge 840 6 11)
  (v723 : ColSep c edge 840 8 11)
  (v724 : ColSep c edge 840 11 13)
  (v725 : ColSep c edge 712 0 6)
  (v726 : ColSep c edge 712 0 9)
  (v727 : ColSep c edge 712 0 13)
  (v728 : ColSep c edge 712 2 4)
  (v729 : ColSep c edge 712 2 9)
  (v730 : ColSep c edge 712 4 9)
  (v731 : ColSep c edge 712 4 13)
  (v732 : ColSep c edge 712 6 9)
  (v733 : ColSep c edge 712 9 10)
  (v734 : ColSep c edge 712 9 13)
  (v735 : ColSep c edge 616 0 7)
  (v736 : ColSep c edge 616 0 8)
  (v737 : ColSep c edge 616 2 7)
  (v738 : ColSep c edge 616 4 7)
  (v739 : ColSep c edge 616 7 8)
  (v740 : ColSep c edge 616 7 10)
  (v741 : ColSep c edge 616 7 13)
  (v742 : ColSep c edge 872 0 2)
  (v743 : ColSep c edge 872 2 4)
  (v744 : ColSep c edge 872 2 8)
  (v745 : ColSep c edge 872 2 13)
  (v746 : ColSep c edge 1896 0 2)
  (v747 : ColSep c edge 1896 0 4)
  (v748 : ColSep c edge 1896 0 8)
  (v749 : ColSep c edge 1896 2 4)
  (v750 : ColSep c edge 1896 2 8)
  (v751 : ColSep c edge 1768 0 2)
  (v752 : ColSep c edge 1768 0 14)
  (v753 : ColSep c edge 1768 2 4)
  (v754 : ColSep c edge 1768 2 7)
  (v755 : ColSep c edge 1768 2 9)
  (v756 : ColSep c edge 1768 2 10)
  (v757 : ColSep c edge 1000 0 2)
  (v758 : ColSep c edge 1000 2 4)
  (v759 : ColSep c edge 1000 2 13)
  (v760 : ColSep c edge 2016 0 2)
  (v761 : ColSep c edge 2016 2 4)
  (v762 : ColSep c edge 600 0 5)
  (v763 : ColSep c edge 600 0 10)
  (v764 : ColSep c edge 600 2 5)
  (v765 : ColSep c edge 600 2 8)
  (v766 : ColSep c edge 600 5 6)
  (v767 : ColSep c edge 600 5 8)
  (v768 : ColSep c edge 600 5 10)
  (v769 : ColSep c edge 600 5 13)
  (v770 : ColSep c edge 1880 0 2)
  (v771 : ColSep c edge 1880 2 5)
  (v772 : ColSep c edge 1880 2 6)
  (v773 : ColSep c edge 1880 2 8)
  (v774 : ColSep c edge 1880 2 11)
  (v775 : ColSep c edge 1880 2 14)
  (v776 : ColSep c edge 728 0 2)
  (v777 : ColSep c edge 728 0 5)
  (v778 : ColSep c edge 728 0 6)
  (v779 : ColSep c edge 728 0 9)
  (v780 : ColSep c edge 728 0 10)
  (v781 : ColSep c edge 728 0 13)
  (v782 : ColSep c edge 1752 0 2)
  (v783 : ColSep c edge 1752 0 6)
  (v784 : ColSep c edge 1752 0 10)
  (v785 : ColSep c edge 984 0 2)
  (v786 : ColSep c edge 984 0 6)
  (v787 : ColSep c edge 984 0 13)
  (v788 : ColSep c edge 2000 0 2)
  (v789 : ColSep c edge 2000 2 6)
  (v790 : ColSep c edge 888 0 2)
  (v791 : ColSep c edge 888 2 8)
  (v792 : ColSep c edge 888 2 13)
  (v793 : ColSep c edge 1904 0 2)
  (v794 : ColSep c edge 1904 2 8)
  (v795 : ColSep c edge 760 0 2)
  (v796 : ColSep c edge 760 0 10)
  (v797 : ColSep c edge 760 0 13)
  (v798 : ColSep c edge 1776 0 2)
  (v799 : ColSep c edge 1776 2 10)
  (v800 : ColSep c edge 1776 2 14)
  (v801 : ColSep c edge 1008 0 2)
  (v802 : ColSep c edge 588 3 4)
  (v803 : ColSep c edge 588 3 6)
  (v804 : ColSep c edge 588 3 8)
  (v805 : ColSep c edge 588 3 10)
  (v806 : ColSep c edge 588 3 13)
  (v807 : ColSep c edge 844 0 6)
  (v808 : ColSep c edge 844 4 6)
  (v809 : ColSep c edge 844 6 8)
  (v810 : ColSep c edge 844 6 13)
  (v811 : ColSep c edge 1861 0 4)
  (v812 : ColSep c edge 1861 0 6)
  (v813 : ColSep c edge 1861 4 6)
  (v814 : ColSep c edge 1861 4 8)
  (v815 : ColSep c edge 1861 6 8)
  (v816 : ColSep c edge 1733 0 6)
  (v817 : ColSep c edge 1733 3 6)
  (v818 : ColSep c edge 1733 4 6)
  (v819 : ColSep c edge 1733 6 9)
  (v820 : ColSep c edge 1733 6 10)
  (v821 : ColSep c edge 1733 6 14)
  (v822 : ColSep c edge 965 0 6)
  (v823 : ColSep c edge 965 4 6)
  (v824 : ColSep c edge 965 6 13)
  (v825 : ColSep c edge 1988 0 4)
  (v826 : ColSep c edge 1988 0 6)
  (v827 : ColSep c edge 1988 4 6)
  (v828 : ColSep c edge 620 0 10)
  (v829 : ColSep c edge 620 4 10)
  (v830 : ColSep c edge 620 8 10)
  (v831 : ColSep c edge 620 10 13)
  (v832 : ColSep c edge 1636 0 8)
  (v833 : ColSep c edge 1636 0 10)
  (v834 : ColSep c edge 1636 4 8)
  (v835 : ColSep c edge 1636 8 10)
  (v836 : ColSep c edge 365 0 12)
  (v837 : ColSep c edge 365 3 12)
  (v838 : ColSep c edge 365 4 12)
  (v839 : ColSep c edge 365 7 12)
  (v840 : ColSep c edge 365 8 12)
  (v841 : ColSep c edge 365 11 12)
  (v842 : ColSep c edge 365 12 13)
  (v843 : ColSep c edge 1380 0 4)
  (v844 : ColSep c edge 1380 0 7)
  (v845 : ColSep c edge 1380 0 8)
  (v846 : ColSep c edge 1380 0 11)
  (v847 : ColSep c edge 1380 0 12)
  (v848 : ColSep c edge 1380 0 14)
  (v849 : ColSep c edge 1380 3 4)
  (v850 : ColSep c edge 1380 3 7)
  (v851 : ColSep c edge 1380 3 8)
  (v852 : ColSep c edge 1380 3 11)
  (v853 : ColSep c edge 1380 3 12)
  (v854 : ColSep c edge 1380 3 14)
  (v855 : ColSep c edge 1380 4 8)
  (v856 : ColSep c edge 1380 4 11)
  (v857 : ColSep c edge 1380 4 12)
  (v858 : ColSep c edge 1380 4 14)
  (v859 : ColSep c edge 1380 7 8)
  (v860 : ColSep c edge 1380 7 11)
  (v861 : ColSep c edge 1380 7 12)
  (v862 : ColSep c edge 1380 7 14)
  (v863 : ColSep c edge 1380 8 12)
  (v864 : ColSep c edge 1380 8 14)
  (v865 : ColSep c edge 1380 11 12)
  (v866 : ColSep c edge 1380 11 14)
  (v867 : ColSep c edge 740 0 4)
  (v868 : ColSep c edge 740 0 10)
  (v869 : ColSep c edge 740 0 13)
  (v870 : ColSep c edge 740 3 9)
  (v871 : ColSep c edge 740 3 13)
  (v872 : ColSep c edge 740 4 10)
  (v873 : ColSep c edge 740 4 13)
  (v874 : ColSep c edge 740 7 9)
  (v875 : ColSep c edge 740 7 13)
  (v876 : ColSep c edge 740 9 13)
  (v877 : ColSep c edge 740 10 13)
  (v878 : ColSep c edge 492 0 12)
  (v879 : ColSep c edge 492 0 13)
  (v880 : ColSep c edge 492 4 12)
  (v881 : ColSep c edge 492 12 13)
  (v882 : ColSep c edge 1565 0 10)
  (v883 : ColSep c edge 1565 3 10)
  (v884 : ColSep c edge 1565 5 10)
  (v885 : ColSep c edge 1565 6 10)
  (v886 : ColSep c edge 1565 8 10)
  (v887 : ColSep c edge 1565 8 14)
  (v888 : ColSep c edge 1565 10 14)
  (v889 : ColSep c edge 796 0 6)
  (v890 : ColSep c edge 796 0 13)
  (v891 : ColSep c edge 796 3 5)
  (v892 : ColSep c edge 796 3 13)
  (v893 : ColSep c edge 796 5 11)
  (v894 : ColSep c edge 796 5 13)
  (v895 : ColSep c edge 796 6 8)
  (v896 : ColSep c edge 796 6 13)
  (v897 : ColSep c edge 796 8 13)
  (v898 : ColSep c edge 796 11 13)
  (v899 : ColSep c edge 661 0 5)
  (v900 : ColSep c edge 661 0 6)
  (v901 : ColSep c edge 661 0 9)
  (v902 : ColSep c edge 661 0 10)
  (v903 : ColSep c edge 661 0 13)
  (v904 : ColSep c edge 661 5 9)
  (v905 : ColSep c edge 1684 0 5)
  (v906 : ColSep c edge 1684 0 6)
  (v907 : ColSep c edge 1684 0 9)
  (v908 : ColSep c edge 1684 0 10)
  (v909 : ColSep c edge 1684 3 5)
  (v910 : ColSep c edge 1684 3 6)
  (v911 : ColSep c edge 1684 3 9)
  (v912 : ColSep c edge 1684 3 10)
  (v913 : ColSep c edge 1684 5 9)
  (v914 : ColSep c edge 1684 5 10)
  (v915 : ColSep c edge 1684 5 14)
  (v916 : ColSep c edge 1684 6 9)
  (v917 : ColSep c edge 1684 6 10)
  (v918 : ColSep c edge 1684 6 14)
  (v919 : ColSep c edge 1684 9 14)
  (v920 : ColSep c edge 916 0 5)
  (v921 : ColSep c edge 916 0 6)
  (v922 : ColSep c edge 916 0 9)
  (v923 : ColSep c edge 916 0 13)
  (v924 : ColSep c edge 916 3 5)
  (v925 : ColSep c edge 916 3 6)
  (v926 : ColSep c edge 916 3 9)
  (v927 : ColSep c edge 916 3 13)
  (v928 : ColSep c edge 916 5 9)
  (v929 : ColSep c edge 916 5 11)
  (v930 : ColSep c edge 916 5 13)
  (v931 : ColSep c edge 916 6 9)
  (v932 : ColSep c edge 916 6 13)
  (v933 : ColSep c edge 916 9 11)
  (v934 : ColSep c edge 916 9 13)
  (v935 : ColSep c edge 573 0 10)
  (v936 : ColSep c edge 573 8 10)
  (v937 : ColSep c edge 573 10 13)
  (v938 : ColSep c edge 1596 0 10)
  (v939 : ColSep c edge 1596 8 10)
  (v940 : ColSep c edge 380 0 12)
  (v941 : ColSep c edge 380 5 12)
  (v942 : ColSep c edge 380 8 12)
  (v943 : ColSep c edge 380 12 13)
  (v944 : ColSep c edge 692 0 5)
  (v945 : ColSep c edge 692 0 9)
  (v946 : ColSep c edge 692 0 10)
  (v947 : ColSep c edge 692 0 13)
  (v948 : ColSep c edge 692 3 5)
  (v949 : ColSep c edge 692 3 9)
  (v950 : ColSep c edge 692 3 10)
  (v951 : ColSep c edge 692 3 13)
  (v952 : ColSep c edge 692 5 7)
  (v953 : ColSep c edge 692 5 9)
  (v954 : ColSep c edge 692 5 10)
  (v955 : ColSep c edge 692 5 13)
  (v956 : ColSep c edge 692 7 9)
  (v957 : ColSep c edge 692 7 13)
  (v958 : ColSep c edge 692 9 13)
  (v959 : ColSep c edge 692 10 13)
  (v960 : ColSep c edge 586 1 2)
  (v961 : ColSep c edge 586 1 4)
  (v962 : ColSep c edge 586 1 6)
  (v963 : ColSep c edge 586 1 8)
  (v964 : ColSep c edge 586 1 10)
  (v965 : ColSep c edge 586 1 13)
  (v966 : ColSep c edge 586 4 10)
  (v967 : ColSep c edge 586 6 8)
  (v968 : ColSep c edge 1859 1 6)
  (v969 : ColSep c edge 1859 2 6)
  (v970 : ColSep c edge 1859 4 6)
  (v971 : ColSep c edge 1859 6 8)
  (v972 : ColSep c edge 1859 6 11)
  (v973 : ColSep c edge 1859 6 14)
  (v974 : ColSep c edge 714 1 4)
  (v975 : ColSep c edge 714 2 4)
  (v976 : ColSep c edge 714 4 6)
  (v977 : ColSep c edge 714 4 9)
  (v978 : ColSep c edge 714 4 10)
  (v979 : ColSep c edge 714 4 13)
  (v980 : ColSep c edge 1731 2 4)
  (v981 : ColSep c edge 1731 4 6)
  (v982 : ColSep c edge 1731 4 10)
  (v983 : ColSep c edge 963 2 4)
  (v984 : ColSep c edge 963 4 6)
  (v985 : ColSep c edge 963 4 13)
  (v986 : ColSep c edge 1986 2 6)
  (v987 : ColSep c edge 1986 4 6)
  (v988 : ColSep c edge 1986 6 14)
  (v989 : ColSep c edge 1579 1 10)
  (v990 : ColSep c edge 1579 2 10)
  (v991 : ColSep c edge 1579 4 10)
  (v992 : ColSep c edge 1579 7 10)
  (v993 : ColSep c edge 1579 8 10)
  (v994 : ColSep c edge 1579 10 14)
  (v995 : ColSep c edge 803 1 7)
  (v996 : ColSep c edge 803 1 11)
  (v997 : ColSep c edge 803 1 13)
  (v998 : ColSep c edge 803 2 4)
  (v999 : ColSep c edge 803 2 7)
  (v1000 : ColSep c edge 803 2 8)
  (v1001 : ColSep c edge 803 2 13)
  (v1002 : ColSep c edge 803 4 8)
  (v1003 : ColSep c edge 803 4 13)
  (v1004 : ColSep c edge 803 7 13)
  (v1005 : ColSep c edge 803 8 13)
  (v1006 : ColSep c edge 803 11 13)
  (v1007 : ColSep c edge 682 1 4)
  (v1008 : ColSep c edge 682 1 9)
  (v1009 : ColSep c edge 682 2 4)
  (v1010 : ColSep c edge 682 2 10)
  (v1011 : ColSep c edge 682 4 9)
  (v1012 : ColSep c edge 682 4 10)
  (v1013 : ColSep c edge 682 4 13)
  (v1014 : ColSep c edge 682 10 13)
  (v1015 : ColSep c edge 1698 1 4)
  (v1016 : ColSep c edge 1698 1 7)
  (v1017 : ColSep c edge 1698 1 9)
  (v1018 : ColSep c edge 1698 1 10)
  (v1019 : ColSep c edge 1698 1 14)
  (v1020 : ColSep c edge 1698 2 4)
  (v1021 : ColSep c edge 1698 2 7)
  (v1022 : ColSep c edge 1698 2 9)
  (v1023 : ColSep c edge 1698 2 10)
  (v1024 : ColSep c edge 1698 4 9)
  (v1025 : ColSep c edge 1698 4 10)
  (v1026 : ColSep c edge 1698 7 9)
  (v1027 : ColSep c edge 1698 7 10)
  (v1028 : ColSep c edge 1698 9 14)
  (v1029 : ColSep c edge 930 1 4)
  (v1030 : ColSep c edge 930 1 7)
  (v1031 : ColSep c edge 930 1 9)
  (v1032 : ColSep c edge 930 1 11)
  (v1033 : ColSep c edge 930 1 13)
  (v1034 : ColSep c edge 930 2 4)
  (v1035 : ColSep c edge 930 2 7)
  (v1036 : ColSep c edge 930 2 9)
  (v1037 : ColSep c edge 930 2 13)
  (v1038 : ColSep c edge 930 4 9)
  (v1039 : ColSep c edge 930 4 13)
  (v1040 : ColSep c edge 930 7 9)
  (v1041 : ColSep c edge 930 7 13)
  (v1042 : ColSep c edge 930 9 11)
  (v1043 : ColSep c edge 930 9 13)
  (v1044 : ColSep c edge 602 1 8)
  (v1045 : ColSep c edge 602 2 8)
  (v1046 : ColSep c edge 602 5 8)
  (v1047 : ColSep c edge 602 6 8)
  (v1048 : ColSep c edge 602 8 10)
  (v1049 : ColSep c edge 602 8 13)
  (v1050 : ColSep c edge 1563 2 8)
  (v1051 : ColSep c edge 1563 5 8)
  (v1052 : ColSep c edge 1563 6 8)
  (v1053 : ColSep c edge 1563 8 10)
  (v1054 : ColSep c edge 850 1 5)
  (v1055 : ColSep c edge 850 1 8)
  (v1056 : ColSep c edge 850 2 6)
  (v1057 : ColSep c edge 850 2 8)
  (v1058 : ColSep c edge 850 2 13)
  (v1059 : ColSep c edge 850 5 8)
  (v1060 : ColSep c edge 850 6 8)
  (v1061 : ColSep c edge 850 6 13)
  (v1062 : ColSep c edge 850 8 13)
  (v1063 : ColSep c edge 1810 1 5)
  (v1064 : ColSep c edge 1810 1 6)
  (v1065 : ColSep c edge 1810 1 8)
  (v1066 : ColSep c edge 1810 1 11)
  (v1067 : ColSep c edge 1810 1 14)
  (v1068 : ColSep c edge 1810 2 5)
  (v1069 : ColSep c edge 1810 2 6)
  (v1070 : ColSep c edge 1810 2 8)
  (v1071 : ColSep c edge 1810 2 11)
  (v1072 : ColSep c edge 1810 2 14)
  (v1073 : ColSep c edge 1810 5 8)
  (v1074 : ColSep c edge 1810 5 11)
  (v1075 : ColSep c edge 1810 5 14)
  (v1076 : ColSep c edge 1810 6 8)
  (v1077 : ColSep c edge 1810 6 11)
  (v1078 : ColSep c edge 219 6 12)
  (v1079 : ColSep c edge 219 10 12)
  (v1080 : ColSep c edge 219 12 13)
  (v1081 : ColSep c edge 1170 1 5)
  (v1082 : ColSep c edge 1170 1 9)
  (v1083 : ColSep c edge 1170 1 12)
  (v1084 : ColSep c edge 1170 2 6)
  (v1085 : ColSep c edge 1170 2 10)
  (v1086 : ColSep c edge 1170 2 12)
  (v1087 : ColSep c edge 1170 5 9)
  (v1088 : ColSep c edge 1170 5 12)
  (v1089 : ColSep c edge 1170 6 10)
  (v1090 : ColSep c edge 1170 6 12)
  (v1091 : ColSep c edge 1170 9 12)
  (v1092 : ColSep c edge 1170 10 12)
  (v1093 : ColSep c edge 474 6 12)
  (v1094 : ColSep c edge 474 12 13)
  (v1095 : ColSep c edge 1426 1 5)
  (v1096 : ColSep c edge 1426 1 6)
  (v1097 : ColSep c edge 1426 1 9)
  (v1098 : ColSep c edge 1426 1 11)
  (v1099 : ColSep c edge 1426 1 12)
  (v1100 : ColSep c edge 1426 1 14)
  (v1101 : ColSep c edge 1426 2 5)
  (v1102 : ColSep c edge 1426 2 6)
  (v1103 : ColSep c edge 1426 2 9)
  (v1104 : ColSep c edge 1426 2 12)
  (v1105 : ColSep c edge 1426 2 14)
  (v1106 : ColSep c edge 1426 5 9)
  (v1107 : ColSep c edge 1426 5 11)
  (v1108 : ColSep c edge 1426 5 12)
  (v1109 : ColSep c edge 1426 5 14)
  (v1110 : ColSep c edge 1426 6 9)
  (v1111 : ColSep c edge 1426 6 12)
  (v1112 : ColSep c edge 1426 6 14)
  (v1113 : ColSep c edge 1426 9 11)
  (v1114 : ColSep c edge 1426 9 12)
  (v1115 : ColSep c edge 1426 9 14)
  (v1116 : ColSep c edge 571 8 10)
  (v1117 : ColSep c edge 571 8 13)
  (v1118 : ColSep c edge 1594 2 10)
  (v1119 : ColSep c edge 1594 8 10)
  (v1120 : ColSep c edge 818 1 5)
  (v1121 : ColSep c edge 818 1 7)
  (v1122 : ColSep c edge 818 1 8)
  (v1123 : ColSep c edge 818 1 11)
  (v1124 : ColSep c edge 818 1 13)
  (v1125 : ColSep c edge 818 2 5)
  (v1126 : ColSep c edge 818 2 8)
  (v1127 : ColSep c edge 818 2 13)
  (v1128 : ColSep c edge 818 5 7)
  (v1129 : ColSep c edge 818 5 8)
  (v1130 : ColSep c edge 818 5 11)
  (v1131 : ColSep c edge 818 5 13)
  (v1132 : ColSep c edge 818 8 13)
  (v1133 : ColSep c edge 818 11 13)
  (v1134 : ColSep c edge 1202 1 5)
  (v1135 : ColSep c edge 1202 1 7)
  (v1136 : ColSep c edge 1202 1 9)
  (v1137 : ColSep c edge 1202 1 10)
  (v1138 : ColSep c edge 1202 1 12)
  (v1139 : ColSep c edge 1202 1 14)
  (v1140 : ColSep c edge 1202 2 5)
  (v1141 : ColSep c edge 1202 2 9)
  (v1142 : ColSep c edge 1202 2 10)
  (v1143 : ColSep c edge 1202 2 12)
  (v1144 : ColSep c edge 1202 2 14)
  (v1145 : ColSep c edge 1202 5 7)
  (v1146 : ColSep c edge 1202 5 9)
  (v1147 : ColSep c edge 1202 5 10)
  (v1148 : ColSep c edge 1202 5 12)
  (v1149 : ColSep c edge 1202 5 14)
  (v1150 : ColSep c edge 1202 7 9)
  (v1151 : ColSep c edge 1202 9 12)
  (v1152 : ColSep c edge 1202 9 14)
  (v1153 : ColSep c edge 1202 10 12)
  (v1154 : ColSep c edge 1202 10 14)
  (v1155 : ColSep c edge 498 12 13)
  (v1156 : ColSep c edge 839 4 6)
  (v1157 : ColSep c edge 839 6 8)
  (v1158 : ColSep c edge 839 6 13)
  (v1159 : ColSep c edge 1862 4 6)
  (v1160 : ColSep c edge 1862 4 8)
  (v1161 : ColSep c edge 1862 6 8)
  (v1162 : ColSep c edge 711 4 6)
  (v1163 : ColSep c edge 711 4 13)
  (v1164 : ColSep c edge 1734 4 6)
  (v1165 : ColSep c edge 1734 6 10)
  (v1166 : ColSep c edge 966 4 6)
  (v1167 : ColSep c edge 559 4 10)
  (v1168 : ColSep c edge 559 8 10)
  (v1169 : ColSep c edge 559 10 13)
  (v1170 : ColSep c edge 1582 8 10)
  (v1171 : ColSep c edge 366 4 12)
  (v1172 : ColSep c edge 366 4 13)
  (v1173 : ColSep c edge 366 8 12)
  (v1174 : ColSep c edge 366 12 13)
  (v1175 : ColSep c edge 678 1 3)
  (v1176 : ColSep c edge 678 1 4)
  (v1177 : ColSep c edge 678 1 7)
  (v1178 : ColSep c edge 678 1 9)
  (v1179 : ColSep c edge 678 1 10)
  (v1180 : ColSep c edge 678 1 13)
  (v1181 : ColSep c edge 678 3 9)
  (v1182 : ColSep c edge 678 4 9)
  (v1183 : ColSep c edge 678 4 10)
  (v1184 : ColSep c edge 678 4 13)
  (v1185 : ColSep c edge 678 7 9)
  (v1186 : ColSep c edge 678 7 10)
  (v1187 : ColSep c edge 678 7 13)
  (v1188 : ColSep c edge 678 9 13)
  (v1189 : ColSep c edge 678 10 13)
  (v1190 : ColSep c edge 486 12 13)
  (v1191 : ColSep c edge 1566 6 10)
  (v1192 : ColSep c edge 1566 8 10)
  (v1193 : ColSep c edge 790 1 3)
  (v1194 : ColSep c edge 790 1 5)
  (v1195 : ColSep c edge 790 1 6)
  (v1196 : ColSep c edge 790 1 8)
  (v1197 : ColSep c edge 790 1 11)
  (v1198 : ColSep c edge 790 1 13)
  (v1199 : ColSep c edge 790 3 5)
  (v1200 : ColSep c edge 790 3 13)
  (v1201 : ColSep c edge 790 5 8)
  (v1202 : ColSep c edge 790 5 11)
  (v1203 : ColSep c edge 790 5 13)
  (v1204 : ColSep c edge 790 6 8)
  (v1205 : ColSep c edge 790 6 13)
  (v1206 : ColSep c edge 790 8 13)
  (v1207 : ColSep c edge 790 11 13)
  (v1208 : ColSep c edge 1174 1 3)
  (v1209 : ColSep c edge 1174 1 5)
  (v1210 : ColSep c edge 1174 1 6)
  (v1211 : ColSep c edge 1174 1 10)
  (v1212 : ColSep c edge 1174 1 12)
  (v1213 : ColSep c edge 1174 1 14)
  (v1214 : ColSep c edge 1174 3 5)
  (v1215 : ColSep c edge 1174 3 9)
  (v1216 : ColSep c edge 1174 5 9)
  (v1217 : ColSep c edge 1174 5 10)
  (v1218 : ColSep c edge 1174 5 12)
  (v1219 : ColSep c edge 1174 5 14)
  (v1220 : ColSep c edge 1174 6 9)
  (v1221 : ColSep c edge 1174 6 10)
  (v1222 : ColSep c edge 1174 6 12)
  (v1223 : ColSep c edge 1174 6 14)
  (v1224 : ColSep c edge 1174 9 12)
  (v1225 : ColSep c edge 1174 9 14)
  (v1226 : ColSep c edge 1174 10 12)
  (v1227 : ColSep c edge 1174 10 14)
  (v1228 : ColSep c edge 470 12 13)
  (v1229 : ColSep c edge 574 8 10)
  (v1230 : ColSep c edge 374 12 13)
  (v1231 : ColSep c edge 246 12 13)
  (v1232 : AtCell a r c 585 1608 [14])
  (v1233 : AtCell a r c 585 840 [11])
  (v1234 : AtCell a r c 585 712 [9])
  (v1235 : AtCell a r c 585 616 [7])
  (v1236 : AtCell a r c 585 1768 [9,14,7])
  (v1237 : AtCell a r c 585 600 [5])
  (v1238 : AtCell a r c 585 1880 [11,5,14])
  (v1239 : AtCell a r c 585 728 [9,5])
  (v1240 : AtCell a r c 585 588 [3])
  (v1241 : AtCell a r c 585 1733 [9,3,14])
  (v1242 : AtCell a r c 585 740 [9,3,7])
  (v1243 : AtCell a r c 585 1565 [3,5,14])
  (v1244 : AtCell a r c 585 796 [11,3,5])
  (v1245 : AtCell a r c 585 692 [9,3,5,7])
  (v1246 : AtCell a r c 585 586 [1])
  (v1247 : AtCell a r c 585 1859 [1,11,14])
  (v1248 : AtCell a r c 585 714 [1,9])
  (v1249 : AtCell a r c 585 1579 [1,14,7])
  (v1250 : AtCell a r c 585 803 [1,11,7])
  (v1251 : AtCell a r c 585 602 [1,5])
  (v1252 : AtCell a r c 658 712 [0,4])
  (v1253 : AtCell a r c 658 600 [0,8])
  (v1254 : AtCell a r c 658 728 [0])
  (v1255 : AtCell a r c 658 1752 [0,14])
  (v1256 : AtCell a r c 658 740 [0,3,4,7])
  (v1257 : AtCell a r c 658 796 [0,8,3,11])
  (v1258 : AtCell a r c 658 661 [0,3])
  (v1259 : AtCell a r c 658 1684 [0,3,14])
  (v1260 : AtCell a r c 658 916 [0,11,3])
  (v1261 : AtCell a r c 658 692 [0,3,7])
  (v1262 : AtCell a r c 658 586 [8,4])
  (v1263 : AtCell a r c 658 714 [4])
  (v1264 : AtCell a r c 658 1731 [4,14])
  (v1265 : AtCell a r c 658 803 [8,11,4,7])
  (v1266 : AtCell a r c 658 682 [4,7])
  (v1267 : AtCell a r c 658 1698 [4,14,7])
  (v1268 : AtCell a r c 658 930 [11,4,7])
  (v1269 : AtCell a r c 658 602 [8])
  (v1270 : AtCell a r c 658 850 [8,11])
  (v1271 : AtCell a r c 658 1810 [8,11,14])
  (v1272 : AtCell a r c 658 219 [12])
  (v1273 : AtCell a r c 658 1170 [12,14])
  (v1274 : AtCell a r c 658 1426 [11,12,14])
  (v1275 : AtCell a r c 658 818 [8,11,7])
  (v1276 : AtCell a r c 658 1202 [12,14,7])
  (v1277 : AtCell a r c 658 678 [3,4,7])
  (v1278 : AtCell a r c 658 790 [8,11,3])
  (v1279 : AtCell a r c 658 1174 [3,12,14])
  (v1280 : AtCell a r c 662 712 [0,2,4])
  (v1281 : AtCell a r c 662 600 [0,8,2])
  (v1282 : AtCell a r c 662 740 [0,4,7])
  (v1283 : AtCell a r c 662 661 [0])
  (v1284 : AtCell a r c 662 1684 [0,14])
  (v1285 : AtCell a r c 662 916 [0,11])
  (v1286 : AtCell a r c 662 692 [0,7])
  (v1287 : AtCell a r c 662 586 [8,2,4])
  (v1288 : AtCell a r c 662 714 [2,4])
  (v1289 : AtCell a r c 662 803 [2,4,7,8,11])
  (v1290 : AtCell a r c 662 930 [2,11,4,7])
  (v1291 : AtCell a r c 662 602 [8,2])
  (v1292 : AtCell a r c 662 1170 [2,12,14])
  (v1293 : AtCell a r c 662 818 [8,2,11,7])
  (v1294 : AtCell a r c 662 1202 [2,12,14,7])
  (v1295 : AtCell a r c 662 711 [4])
  (v1296 : AtCell a r c 662 1734 [4,14])
  (v1297 : AtCell a r c 662 678 [4,7])
  (v1298 : AtCell a r c 662 543 [8])
  (v1299 : AtCell a r c 662 1566 [8,14])
  (v1300 : AtCell a r c 662 790 [8,11])
  (v1301 : AtCell a r c 662 222 [12])
  (v1302 : AtCell a r c 662 1174 [12,14])
  (v1303 : AtCell a r c 690 712 [0,4,6])
  (v1304 : AtCell a r c 690 760 [0])
  (v1305 : AtCell a r c 690 1776 [0,14])
  (v1306 : AtCell a r c 690 740 [0,3,4])
  (v1307 : AtCell a r c 690 796 [0,3,6,8,11])
  (v1308 : AtCell a r c 690 1684 [0,3,6,14])
  (v1309 : AtCell a r c 690 916 [0,11,3,6])
  (v1310 : AtCell a r c 690 692 [0,3])
  (v1311 : AtCell a r c 690 586 [8,4,6])
  (v1312 : AtCell a r c 690 803 [8,11,4])
  (v1313 : AtCell a r c 690 682 [4])
  (v1314 : AtCell a r c 690 1698 [4,14])
  (v1315 : AtCell a r c 690 930 [11,4])
  (v1316 : AtCell a r c 690 602 [8,6])
  (v1317 : AtCell a r c 690 1810 [8,11,6,14])
  (v1318 : AtCell a r c 690 1170 [12,6,14])
  (v1319 : AtCell a r c 690 1426 [11,12,6,14])
  (v1320 : AtCell a r c 690 571 [8])
  (v1321 : AtCell a r c 690 818 [8,11])
  (v1322 : AtCell a r c 690 250 [12])
  (v1323 : AtCell a r c 690 1202 [12,14])
  (v1324 : AtCell a r c 690 678 [3,4])
  (v1325 : AtCell a r c 690 790 [8,11,3,6])
  (v1326 : AtCell a r c 694 600 [0,8,2,6])
  (v1327 : AtCell a r c 694 620 [0,8,4])
  (v1328 : AtCell a r c 694 740 [0,4])
  (v1329 : AtCell a r c 694 796 [0,8,11,6])
  (v1330 : AtCell a r c 694 661 [0,6])
  (v1331 : AtCell a r c 694 1684 [0,6,14])
  (v1332 : AtCell a r c 694 916 [0,11,6])
  (v1333 : AtCell a r c 694 573 [0,8])
  (v1334 : AtCell a r c 694 692 [0])
  (v1335 : AtCell a r c 694 586 [8,2,4,6])
  (v1336 : AtCell a r c 694 803 [8,2,11,4])
  (v1337 : AtCell a r c 694 682 [2,4])
  (v1338 : AtCell a r c 694 1698 [2,4,14])
  (v1339 : AtCell a r c 694 930 [2,11,4])
  (v1340 : AtCell a r c 694 818 [8,2,11])
  (v1341 : AtCell a r c 694 1202 [2,12,14])
  (v1342 : AtCell a r c 694 559 [8,4])
  (v1343 : AtCell a r c 694 678 [4])
  (v1344 : AtCell a r c 694 790 [8,11,6])
  (v1345 : AtCell a r c 694 1174 [12,6,14])
  (v1346 : AtCell a r c 694 574 [8])
  (v1347 : AtCell a r c 694 246 [12])
  (v1348 : AtCell a r c 804 840 [2,6])
  (v1349 : AtCell a r c 804 712 [9,2,10,6])
  (v1350 : AtCell a r c 804 616 [2,10])
  (v1351 : AtCell a r c 804 872 [2])
  (v1352 : AtCell a r c 804 600 [2,10,5,6])
  (v1353 : AtCell a r c 804 588 [10,6])
  (v1354 : AtCell a r c 804 844 [6])
  (v1355 : AtCell a r c 804 620 [10])
  (v1356 : AtCell a r c 804 365 [12])
  (v1357 : AtCell a r c 804 1380 [12,14])
  (v1358 : AtCell a r c 804 740 [9,10])
  (v1359 : AtCell a r c 804 796 [5,6])
  (v1360 : AtCell a r c 804 916 [9,5,6])
  (v1361 : AtCell a r c 804 692 [9,10,5])
  (v1362 : AtCell a r c 804 586 [1,2,10,6])
  (v1363 : AtCell a r c 804 803 [1,2])
  (v1364 : AtCell a r c 804 930 [1,2,9])
  (v1365 : AtCell a r c 804 818 [1,2,5])
  (v1366 : AtCell a r c 804 678 [1,10,9])
  (v1367 : AtCell a r c 804 790 [1,5,6])
  (v1368 : AtCell a r c 806 616 [0,2,10])
  (v1369 : AtCell a r c 806 620 [0,10])
  (v1370 : AtCell a r c 806 1636 [0,10,14])
  (v1371 : AtCell a r c 806 365 [0,12])
  (v1372 : AtCell a r c 806 1380 [0,12,14])
  (v1373 : AtCell a r c 806 740 [0,9,10])
  (v1374 : AtCell a r c 806 796 [0,5,6])
  (v1375 : AtCell a r c 806 916 [0,9,5,6])
  (v1376 : AtCell a r c 806 692 [0,9,10,5])
  (v1377 : AtCell a r c 806 586 [2,10,6])
  (v1378 : AtCell a r c 806 803 [2])
  (v1379 : AtCell a r c 806 682 [9,2,10])
  (v1380 : AtCell a r c 806 1698 [9,2,10,14])
  (v1381 : AtCell a r c 806 930 [9,2])
  (v1382 : AtCell a r c 806 850 [2,5,6])
  (v1383 : AtCell a r c 806 1810 [2,5,6,14])
  (v1384 : AtCell a r c 806 818 [2,5])
  (v1385 : AtCell a r c 806 839 [6])
  (v1386 : AtCell a r c 806 559 [10])
  (v1387 : AtCell a r c 806 366 [12])
  (v1388 : AtCell a r c 806 678 [9,10])
  (v1389 : AtCell a r c 806 790 [5,6])
  (v1390 : AtCell a r c 820 840 [2,4,6])
  (v1391 : AtCell a r c 820 872 [2,4])
  (v1392 : AtCell a r c 820 600 [2,10,6])
  (v1393 : AtCell a r c 820 888 [2])
  (v1394 : AtCell a r c 820 588 [10,4,6])
  (v1395 : AtCell a r c 820 365 [4,12])
  (v1396 : AtCell a r c 820 1380 [4,12,14])
  (v1397 : AtCell a r c 820 740 [9,10,4])
  (v1398 : AtCell a r c 820 796 [6])
  (v1399 : AtCell a r c 820 661 [9,10,6])
  (v1400 : AtCell a r c 820 916 [9,6])
  (v1401 : AtCell a r c 820 573 [10])
  (v1402 : AtCell a r c 820 380 [12])
  (v1403 : AtCell a r c 820 692 [9,10])
  (v1404 : AtCell a r c 820 803 [1,2,4])
  (v1405 : AtCell a r c 820 930 [1,2,4,9])
  (v1406 : AtCell a r c 820 850 [1,2,6])
  (v1407 : AtCell a r c 820 1810 [1,2,6,14])
  (v1408 : AtCell a r c 820 818 [1,2])
  (v1409 : AtCell a r c 820 678 [1,10,4,9])
  (v1410 : AtCell a r c 820 790 [1,6])
  (v1411 : AtCell a r c 822 600 [0,2,10,6])
  (v1412 : AtCell a r c 822 1380 [0,4,12,14])
  (v1413 : AtCell a r c 822 796 [0,6])
  (v1414 : AtCell a r c 822 916 [0,9,6])
  (v1415 : AtCell a r c 822 692 [0,9,10])
  (v1416 : AtCell a r c 822 803 [2,4])
  (v1417 : AtCell a r c 822 930 [9,2,4])
  (v1418 : AtCell a r c 822 850 [2,6])
  (v1419 : AtCell a r c 822 818 [2])
  (v1420 : AtCell a r c 822 366 [4,12])
  (v1421 : AtCell a r c 822 678 [9,10,4])
  (v1422 : AtCell a r c 822 790 [6])
  (v1423 : AtCell a r c 822 574 [10])
  (v1424 : AtCell a r c 822 374 [12])
  (v1425 : AtCell a r c 914 712 [0,10,4])
  (v1426 : AtCell a r c 914 600 [0,8,10])
  (v1427 : AtCell a r c 914 984 [0])
  (v1428 : AtCell a r c 914 2000 [0,14])
  (v1429 : AtCell a r c 914 740 [0,3,4,7,10])
  (v1430 : AtCell a r c 914 796 [0,8,3])
  (v1431 : AtCell a r c 914 1684 [0,10,3,14])
  (v1432 : AtCell a r c 914 916 [0,3])
  (v1433 : AtCell a r c 914 692 [0,10,3,7])
  (v1434 : AtCell a r c 914 586 [8,10,4])
  (v1435 : AtCell a r c 914 963 [4])
  (v1436 : AtCell a r c 914 1986 [4,14])
  (v1437 : AtCell a r c 914 803 [8,4,7])
  (v1438 : AtCell a r c 914 1698 [10,4,14,7])
  (v1439 : AtCell a r c 914 930 [4,7])
  (v1440 : AtCell a r c 914 850 [8])
  (v1441 : AtCell a r c 914 1810 [8,14])
  (v1442 : AtCell a r c 914 1170 [10,12,14])
  (v1443 : AtCell a r c 914 474 [12])
  (v1444 : AtCell a r c 914 1426 [12,14])
  (v1445 : AtCell a r c 914 818 [8,7])
  (v1446 : AtCell a r c 914 1202 [10,12,14,7])
  (v1447 : AtCell a r c 914 678 [10,3,4,7])
  (v1448 : AtCell a r c 918 965 [0,4])
  (v1449 : AtCell a r c 918 740 [0,10,4,7])
  (v1450 : AtCell a r c 918 796 [0,8])
  (v1451 : AtCell a r c 918 661 [0,10])
  (v1452 : AtCell a r c 918 1684 [0,10,14])
  (v1453 : AtCell a r c 918 916 [0])
  (v1454 : AtCell a r c 918 692 [0,10,7])
  (v1455 : AtCell a r c 918 803 [8,2,4,7])
  (v1456 : AtCell a r c 918 930 [2,4,7])
  (v1457 : AtCell a r c 918 850 [8,2])
  (v1458 : AtCell a r c 918 1810 [8,2,14])
  (v1459 : AtCell a r c 918 1426 [2,12,14])
  (v1460 : AtCell a r c 918 818 [8,2,7])
  (v1461 : AtCell a r c 918 839 [8,4])
  (v1462 : AtCell a r c 918 966 [4])
  (v1463 : AtCell a r c 918 678 [10,4,7])
  (v1464 : AtCell a r c 918 790 [8])
  (v1465 : AtCell a r c 918 1174 [10,12,14])
  (v1466 : AtCell a r c 918 470 [12])
  (v1467 : AtCell a r c 932 712 [2,10,6])
  (v1468 : AtCell a r c 932 616 [8,2,10])
  (v1469 : AtCell a r c 932 872 [8,2])
  (v1470 : AtCell a r c 932 1000 [2])
  (v1471 : AtCell a r c 932 728 [2,10,5,6])
  (v1472 : AtCell a r c 932 984 [2,5,6])
  (v1473 : AtCell a r c 932 1861 [8,6,14])
  (v1474 : AtCell a r c 932 965 [6])
  (v1475 : AtCell a r c 932 365 [8,12])
  (v1476 : AtCell a r c 932 1380 [8,12,14])
  (v1477 : AtCell a r c 932 740 [10])
  (v1478 : AtCell a r c 932 492 [12])
  (v1479 : AtCell a r c 932 796 [8,5,6])
  (v1480 : AtCell a r c 932 661 [10,5,6])
  (v1481 : AtCell a r c 932 1684 [10,5,6,14])
  (v1482 : AtCell a r c 932 916 [5,6])
  (v1483 : AtCell a r c 932 692 [10,5])
  (v1484 : AtCell a r c 932 803 [8,1,2])
  (v1485 : AtCell a r c 932 682 [1,2,10])
  (v1486 : AtCell a r c 932 1698 [1,2,10,14])
  (v1487 : AtCell a r c 932 930 [1,2])
  (v1488 : AtCell a r c 932 818 [8,1,2,5])
  (v1489 : AtCell a r c 932 678 [1,10])
  (v1490 : AtCell a r c 932 790 [8,1,5,6])
  (v1491 : AtCell a r c 934 1380 [0,8,12,14])
  (v1492 : AtCell a r c 934 740 [0,10])
  (v1493 : AtCell a r c 934 492 [0,12])
  (v1494 : AtCell a r c 934 916 [0,5,6])
  (v1495 : AtCell a r c 934 692 [0,10,5])
  (v1496 : AtCell a r c 934 963 [2,6])
  (v1497 : AtCell a r c 934 803 [8,2])
  (v1498 : AtCell a r c 934 682 [2,10])
  (v1499 : AtCell a r c 934 1698 [2,10,14])
  (v1500 : AtCell a r c 934 930 [2])
  (v1501 : AtCell a r c 934 818 [8,2,5])
  (v1502 : AtCell a r c 934 966 [6])
  (v1503 : AtCell a r c 934 678 [10])
  (v1504 : AtCell a r c 934 486 [12])
  (v1505 : AtCell a r c 934 790 [8,5,6])
  (v1506 : AtCell a r c 946 872 [0,8,4])
  (v1507 : AtCell a r c 946 1000 [0,4])
  (v1508 : AtCell a r c 946 888 [0,8])
  (v1509 : AtCell a r c 946 1008 [0])
  (v1510 : AtCell a r c 946 740 [0,10,3,4])
  (v1511 : AtCell a r c 946 796 [0,8,3,6])
  (v1512 : AtCell a r c 946 916 [0,3,6])
  (v1513 : AtCell a r c 946 692 [0,10,3])
  (v1514 : AtCell a r c 946 803 [8,4])
  (v1515 : AtCell a r c 946 682 [10,4])
  (v1516 : AtCell a r c 946 1698 [10,4,14])
  (v1517 : AtCell a r c 946 930 [4])
  (v1518 : AtCell a r c 946 850 [8,6])
  (v1519 : AtCell a r c 946 1810 [8,6,14])
  (v1520 : AtCell a r c 946 1426 [12,6,14])
  (v1521 : AtCell a r c 946 818 [8])
  (v1522 : AtCell a r c 946 1202 [10,12,14])
  (v1523 : AtCell a r c 946 498 [12])
  (v1524 : AtCell a r c 946 678 [10,3,4])
  (v1525 : AtCell a r c 946 790 [8,3,6])
  (v1526 : AtCell a r c 948 760 [2,10])
  (v1527 : AtCell a r c 948 1008 [2])
  (v1528 : AtCell a r c 948 1380 [8,4,12,14])
  (v1529 : AtCell a r c 948 740 [10,4])
  (v1530 : AtCell a r c 948 492 [4,12])
  (v1531 : AtCell a r c 948 796 [8,6])
  (v1532 : AtCell a r c 948 661 [10,6])
  (v1533 : AtCell a r c 948 1684 [10,6,14])
  (v1534 : AtCell a r c 948 916 [6])
  (v1535 : AtCell a r c 948 692 [10])
  (v1536 : AtCell a r c 948 500 [12])
  (v1537 : AtCell a r c 948 930 [1,2,4])
  (v1538 : AtCell a r c 948 818 [8,1,2])
  (v1539 : AtCell a r c 948 678 [1,10,4])
  (v1540 : AtCell a r c 948 790 [8,1,6])
  (v1541 : AtCell a r c 1188 1768 [2])
  (v1542 : AtCell a r c 1188 1733 [6])
  (v1543 : AtCell a r c 1188 1636 [8])
  (v1544 : AtCell a r c 1188 365 [8,11,13])
  (v1545 : AtCell a r c 1188 1380 [8,11])
  (v1546 : AtCell a r c 1188 740 [13])
  (v1547 : AtCell a r c 1188 1202 [1,2,5])
  (v1548 : AtCell a r c 1188 1174 [1,5,6])
  (v1549 : AtCell a r c 1190 365 [0,8,11,13])
  (v1550 : AtCell a r c 1190 1380 [0,8,11])
  (v1551 : AtCell a r c 1190 1698 [2])
  (v1552 : AtCell a r c 1190 1170 [2,5,6])
  (v1553 : AtCell a r c 1190 1202 [2,5])
  (v1554 : AtCell a r c 1190 1734 [6])
  (v1555 : AtCell a r c 1190 1582 [8])
  (v1556 : AtCell a r c 1190 678 [13])
  (v1557 : AtCell a r c 1190 1174 [5,6])
  (v1558 : AtCell a r c 1204 1776 [2])
  (v1559 : AtCell a r c 1204 365 [8,11,4,13])
  (v1560 : AtCell a r c 1204 1380 [8,11,4])
  (v1561 : AtCell a r c 1204 740 [4,13])
  (v1562 : AtCell a r c 1204 1684 [6])
  (v1563 : AtCell a r c 1204 1596 [8])
  (v1564 : AtCell a r c 1204 692 [13])
  (v1565 : AtCell a r c 1204 1170 [1,2,6])
  (v1566 : AtCell a r c 1204 1202 [1,2])
  (v1567 : AtCell a r c 1204 1174 [1,6])
  (v1568 : AtCell a r c 1206 1380 [0,8,11,4])
  (v1569 : AtCell a r c 1206 740 [0,4,13])
  (v1570 : AtCell a r c 1206 661 [0,13,6])
  (v1571 : AtCell a r c 1206 1684 [0,6])
  (v1572 : AtCell a r c 1206 573 [0,8,13])
  (v1573 : AtCell a r c 1206 1596 [0,8])
  (v1574 : AtCell a r c 1206 692 [0,13])
  (v1575 : AtCell a r c 1206 682 [2,4,13])
  (v1576 : AtCell a r c 1206 1698 [2,4])
  (v1577 : AtCell a r c 1206 1170 [2,6])
  (v1578 : AtCell a r c 1206 1594 [8,2])
  (v1579 : AtCell a r c 1206 1202 [2])
  (v1580 : AtCell a r c 1206 1582 [8,4])
  (v1581 : AtCell a r c 1206 678 [4,13])
  (v1582 : AtCell a r c 1206 1174 [6])
  (v1583 : AtCell a r c 1206 1590 [8])
  (v1584 : AtCell a r c 1206 246 [13])
  (v1585 : AtCell a r c 1300 1880 [2])
  (v1586 : AtCell a r c 1300 1861 [4])
  (v1587 : AtCell a r c 1300 365 [4,13,7])
  (v1588 : AtCell a r c 1300 1380 [4,7])
  (v1589 : AtCell a r c 1300 1565 [10])
  (v1590 : AtCell a r c 1300 796 [13])
  (v1591 : AtCell a r c 1300 1426 [1,2,9])
  (v1592 : AtCell a r c 1300 1174 [1,10,9])
  (v1593 : AtCell a r c 1302 365 [0,4,13,7])
  (v1594 : AtCell a r c 1302 1380 [0,4,7])
  (v1595 : AtCell a r c 1302 796 [0,13])
  (v1596 : AtCell a r c 1302 850 [2,13])
  (v1597 : AtCell a r c 1302 1810 [2])
  (v1598 : AtCell a r c 1302 1170 [9,2,10])
  (v1599 : AtCell a r c 1302 1426 [9,2])
  (v1600 : AtCell a r c 1302 1862 [4])
  (v1601 : AtCell a r c 1302 1566 [10])
  (v1602 : AtCell a r c 1302 790 [13])
  (v1603 : AtCell a r c 1302 1174 [9,10])
  (v1604 : AtCell a r c 1314 1896 [0])
  (v1605 : AtCell a r c 1314 365 [0,3,13])
  (v1606 : AtCell a r c 1314 1380 [0,3])
  (v1607 : AtCell a r c 1314 1859 [6])
  (v1608 : AtCell a r c 1314 1579 [10])
  (v1609 : AtCell a r c 1314 803 [13])
  (v1610 : AtCell a r c 1314 1426 [9,5,6])
  (v1611 : AtCell a r c 1314 1202 [9,10,5])
  (v1612 : AtCell a r c 1318 872 [0,2,13])
  (v1613 : AtCell a r c 1318 365 [0,13])
  (v1614 : AtCell a r c 1318 1380 [0])
  (v1615 : AtCell a r c 1318 380 [0,13,5])
  (v1616 : AtCell a r c 1318 803 [2,13])
  (v1617 : AtCell a r c 1318 682 [9,2,10,13])
  (v1618 : AtCell a r c 1318 1698 [9,2,10])
  (v1619 : AtCell a r c 1318 930 [9,2,13])
  (v1620 : AtCell a r c 1318 850 [2,13,5,6])
  (v1621 : AtCell a r c 1318 1810 [2,5,6])
  (v1622 : AtCell a r c 1318 1170 [2,5,6,9,10])
  (v1623 : AtCell a r c 1318 1426 [9,2,5,6])
  (v1624 : AtCell a r c 1318 818 [2,13,5])
  (v1625 : AtCell a r c 1318 1202 [9,2,10,5])
  (v1626 : AtCell a r c 1318 1862 [6])
  (v1627 : AtCell a r c 1318 1582 [10])
  (v1628 : AtCell a r c 1318 366 [13])
  (v1629 : AtCell a r c 1318 678 [9,10,13])
  (v1630 : AtCell a r c 1318 790 [13,5,6])
  (v1631 : AtCell a r c 1318 1174 [9,10,5,6])
  (v1632 : AtCell a r c 1330 1904 [0])
  (v1633 : AtCell a r c 1330 365 [0,3,4,13])
  (v1634 : AtCell a r c 1330 1380 [0,3,4])
  (v1635 : AtCell a r c 1330 1810 [6])
  (v1636 : AtCell a r c 1330 1170 [9,10,6])
  (v1637 : AtCell a r c 1330 1426 [9,6])
  (v1638 : AtCell a r c 1330 1594 [10])
  (v1639 : AtCell a r c 1330 818 [13])
  (v1640 : AtCell a r c 1330 1202 [9,10])
  (v1641 : AtCell a r c 1332 1896 [2,4])
  (v1642 : AtCell a r c 1332 1904 [2])
  (v1643 : AtCell a r c 1332 365 [4,13])
  (v1644 : AtCell a r c 1332 1380 [4])
  (v1645 : AtCell a r c 1332 796 [13,6])
  (v1646 : AtCell a r c 1332 661 [9,10,13,6])
  (v1647 : AtCell a r c 1332 1684 [9,10,6])
  (v1648 : AtCell a r c 1332 916 [9,13,6])
  (v1649 : AtCell a r c 1332 1596 [10])
  (v1650 : AtCell a r c 1332 380 [13])
  (v1651 : AtCell a r c 1332 692 [9,10,13])
  (v1652 : AtCell a r c 1332 850 [1,2,13,6])
  (v1653 : AtCell a r c 1332 1810 [1,2,6])
  (v1654 : AtCell a r c 1332 1170 [1,2,6,9,10])
  (v1655 : AtCell a r c 1332 1426 [1,2,6,9])
  (v1656 : AtCell a r c 1332 818 [1,2,13])
  (v1657 : AtCell a r c 1332 1202 [1,2,10,9])
  (v1658 : AtCell a r c 1332 790 [1,13,6])
  (v1659 : AtCell a r c 1332 1174 [1,10,6,9])
  (v1660 : AtCell a r c 1334 365 [0,4,13])
  (v1661 : AtCell a r c 1334 1380 [0,4])
  (v1662 : AtCell a r c 1334 380 [0,13])
  (v1663 : AtCell a r c 1334 850 [2,13,6])
  (v1664 : AtCell a r c 1334 1810 [2,6])
  (v1665 : AtCell a r c 1334 1170 [9,2,10,6])
  (v1666 : AtCell a r c 1334 1426 [9,2,6])
  (v1667 : AtCell a r c 1334 818 [2,13])
  (v1668 : AtCell a r c 1334 1202 [9,2,10])
  (v1669 : AtCell a r c 1334 366 [4,13])
  (v1670 : AtCell a r c 1334 790 [13,6])
  (v1671 : AtCell a r c 1334 1174 [9,10,6])
  (v1672 : AtCell a r c 1334 1590 [10])
  (v1673 : AtCell a r c 1334 374 [13])
  (v1674 : AtCell a r c 1428 2000 [2])
  (v1675 : AtCell a r c 1428 1988 [4])
  (v1676 : AtCell a r c 1428 365 [8,4,13,7])
  (v1677 : AtCell a r c 1428 1380 [8,4,7])
  (v1678 : AtCell a r c 1428 1684 [10])
  (v1679 : AtCell a r c 1428 916 [13])
  (v1680 : AtCell a r c 1428 1170 [1,2,10])
  (v1681 : AtCell a r c 1428 1426 [1,2])
  (v1682 : AtCell a r c 1428 1174 [1,10])
  (v1683 : AtCell a r c 1430 1861 [0,8,4])
  (v1684 : AtCell a r c 1430 1988 [0,4])
  (v1685 : AtCell a r c 1430 1380 [0,8,4,7])
  (v1686 : AtCell a r c 1430 796 [0,8,13])
  (v1687 : AtCell a r c 1430 661 [0,10,13])
  (v1688 : AtCell a r c 1430 1684 [0,10])
  (v1689 : AtCell a r c 1430 916 [0,13])
  (v1690 : AtCell a r c 1430 850 [8,2,13])
  (v1691 : AtCell a r c 1430 1810 [8,2])
  (v1692 : AtCell a r c 1430 1170 [2,10])
  (v1693 : AtCell a r c 1430 1426 [2])
  (v1694 : AtCell a r c 1430 1862 [8,4])
  (v1695 : AtCell a r c 1430 1734 [10,4])
  (v1696 : AtCell a r c 1430 1926 [4])
  (v1697 : AtCell a r c 1430 790 [8,13])
  (v1698 : AtCell a r c 1430 1174 [10])
  (v1699 : AtCell a r c 1430 470 [13])
  (v1700 : AtCell a r c 1442 2016 [0])
  (v1701 : AtCell a r c 1442 365 [0,8,3,13])
  (v1702 : AtCell a r c 1442 1380 [0,8,3])
  (v1703 : AtCell a r c 1442 1986 [6])
  (v1704 : AtCell a r c 1442 803 [8,13])
  (v1705 : AtCell a r c 1442 1698 [10])
  (v1706 : AtCell a r c 1442 930 [13])
  (v1707 : AtCell a r c 1442 1810 [8,5,6])
  (v1708 : AtCell a r c 1442 1170 [10,5,6])
  (v1709 : AtCell a r c 1442 1426 [5,6])
  (v1710 : AtCell a r c 1442 1202 [10,5])
  (v1711 : AtCell a r c 1444 1896 [8,2])
  (v1712 : AtCell a r c 1444 2016 [2])
  (v1713 : AtCell a r c 1444 1861 [8,6])
  (v1714 : AtCell a r c 1444 1988 [6])
  (v1715 : AtCell a r c 1444 365 [8,13])
  (v1716 : AtCell a r c 1444 1380 [8])
  (v1717 : AtCell a r c 1444 740 [10,13])
  (v1718 : AtCell a r c 1444 492 [13])
  (v1719 : AtCell a r c 1444 661 [10,13,5,6])
  (v1720 : AtCell a r c 1444 1684 [10,5,6])
  (v1721 : AtCell a r c 1444 916 [13,5,6])
  (v1722 : AtCell a r c 1444 692 [10,13,5])
  (v1723 : AtCell a r c 1444 682 [1,2,10,13])
  (v1724 : AtCell a r c 1444 1698 [1,2,10])
  (v1725 : AtCell a r c 1444 930 [1,2,13])
  (v1726 : AtCell a r c 1444 1170 [1,2,5,6,10])
  (v1727 : AtCell a r c 1444 1426 [1,2,5,6])
  (v1728 : AtCell a r c 1444 1202 [1,2,10,5])
  (v1729 : AtCell a r c 1444 678 [1,10,13])
  (v1730 : AtCell a r c 1444 1174 [1,10,5,6])
  (v1731 : AtCell a r c 1446 1988 [0,6])
  (v1732 : AtCell a r c 1446 365 [0,8,13])
  (v1733 : AtCell a r c 1446 1380 [0,8])
  (v1734 : AtCell a r c 1446 492 [0,13])
  (v1735 : AtCell a r c 1446 682 [2,10,13])
  (v1736 : AtCell a r c 1446 1698 [2,10])
  (v1737 : AtCell a r c 1446 930 [2,13])
  (v1738 : AtCell a r c 1446 1170 [2,10,5,6])
  (v1739 : AtCell a r c 1446 1426 [2,5,6])
  (v1740 : AtCell a r c 1446 1202 [2,10,5])
  (v1741 : AtCell a r c 1446 1862 [8,6])
  (v1742 : AtCell a r c 1446 1926 [6])
  (v1743 : AtCell a r c 1446 366 [8,13])
  (v1744 : AtCell a r c 1446 678 [10,13])
  (v1745 : AtCell a r c 1446 486 [13])
  (v1746 : AtCell a r c 1446 1174 [10,5,6])
  (v1747 : AtCell a r c 1458 1000 [0,4,13])
  (v1748 : AtCell a r c 1458 2016 [0,4])
  (v1749 : AtCell a r c 1458 888 [0,8,13])
  (v1750 : AtCell a r c 1458 1904 [0,8])
  (v1751 : AtCell a r c 1458 1776 [0,10])
  (v1752 : AtCell a r c 1458 1968 [0])
  (v1753 : AtCell a r c 1458 1380 [0,8,3,4])
  (v1754 : AtCell a r c 1458 803 [8,4,13])
  (v1755 : AtCell a r c 1458 682 [10,4,13])
  (v1756 : AtCell a r c 1458 1698 [10,4])
  (v1757 : AtCell a r c 1458 930 [4,13])
  (v1758 : AtCell a r c 1458 850 [8,13,6])
  (v1759 : AtCell a r c 1458 1810 [8,6])
  (v1760 : AtCell a r c 1458 219 [10,13,6])
  (v1761 : AtCell a r c 1458 1170 [10,6])
  (v1762 : AtCell a r c 1458 474 [13,6])
  (v1763 : AtCell a r c 1458 1426 [6])
  (v1764 : AtCell a r c 1458 818 [8,13])
  (v1765 : AtCell a r c 1458 1202 [10])
  (v1766 : AtCell a r c 1458 498 [13])
  (v1767 : AtCell a r c 1460 1968 [2])
  (v1768 : AtCell a r c 1460 365 [8,4,13])
  (v1769 : AtCell a r c 1460 1380 [8,4])
  (v1770 : AtCell a r c 1460 492 [4,13])
  (v1771 : AtCell a r c 1460 661 [10,13,6])
  (v1772 : AtCell a r c 1460 1684 [10,6])
  (v1773 : AtCell a r c 1460 916 [13,6])
  (v1774 : AtCell a r c 1460 380 [8,13])
  (v1775 : AtCell a r c 1460 692 [10,13])
  (v1776 : AtCell a r c 1460 500 [13])
  (v1777 : AtCell a r c 1460 1170 [1,2,10,6])
  (v1778 : AtCell a r c 1460 1426 [1,2,6])
  (v1779 : AtCell a r c 1460 1202 [1,2,10])
  (v1780 : AtCell a r c 1460 1174 [1,10,6])
  (v1781 : AtCell a r c 1682 712 [0,4,13])
  (v1782 : AtCell a r c 1682 600 [0,8,13])
  (v1783 : AtCell a r c 1682 1752 [0])
  (v1784 : AtCell a r c 1682 1776 [0,7])
  (v1785 : AtCell a r c 1682 796 [0,3,8,11,13])
  (v1786 : AtCell a r c 1682 1684 [0,3])
  (v1787 : AtCell a r c 1682 916 [0,11,3,13])
  (v1788 : AtCell a r c 1682 692 [0,3,13,7])
  (v1789 : AtCell a r c 1682 586 [8,4,13])
  (v1790 : AtCell a r c 1682 1731 [4])
  (v1791 : AtCell a r c 1682 1698 [4,7])
  (v1792 : AtCell a r c 1682 930 [11,4,13,7])
  (v1793 : AtCell a r c 1682 1563 [8])
  (v1794 : AtCell a r c 1682 1810 [8,11])
  (v1795 : AtCell a r c 1682 1170 [12])
  (v1796 : AtCell a r c 1682 1426 [11,12])
  (v1797 : AtCell a r c 1682 1594 [8,7])
  (v1798 : AtCell a r c 1682 818 [8,11,13,7])
  (v1799 : AtCell a r c 1682 1202 [12,7])
  (v1800 : AtCell a r c 1682 678 [3,4,13,7])
  (v1801 : AtCell a r c 1682 790 [8,11,3,13])
  (v1802 : AtCell a r c 1682 1174 [3,12])
  (v1803 : AtCell a r c 1686 712 [0,2,4,13])
  (v1804 : AtCell a r c 1686 600 [0,8,2,13])
  (v1805 : AtCell a r c 1686 1733 [0,4])
  (v1806 : AtCell a r c 1686 740 [0,4,13,7])
  (v1807 : AtCell a r c 1686 1565 [0,8])
  (v1808 : AtCell a r c 1686 1684 [0])
  (v1809 : AtCell a r c 1686 916 [0,11,13])
  (v1810 : AtCell a r c 1686 692 [0,13,7])
  (v1811 : AtCell a r c 1686 586 [8,2,4,13])
  (v1812 : AtCell a r c 1686 1698 [2,4,7])
  (v1813 : AtCell a r c 1686 1810 [8,2,11])
  (v1814 : AtCell a r c 1686 1170 [2,12])
  (v1815 : AtCell a r c 1686 818 [2,7,8,11,13])
  (v1816 : AtCell a r c 1686 1734 [4])
  (v1817 : AtCell a r c 1686 678 [4,13,7])
  (v1818 : AtCell a r c 1686 1566 [8])
  (v1819 : AtCell a r c 1686 790 [8,11,13])
  (v1820 : AtCell a r c 1686 1174 [12])
  (v1821 : AtCell a r c 1700 712 [2,13,6])
  (v1822 : AtCell a r c 1700 616 [8,2,13])
  (v1823 : AtCell a r c 1700 1768 [2])
  (v1824 : AtCell a r c 1700 728 [2,13,5,6])
  (v1825 : AtCell a r c 1700 1752 [2,5,6])
  (v1826 : AtCell a r c 1700 1776 [2,5])
  (v1827 : AtCell a r c 1700 1733 [6])
  (v1828 : AtCell a r c 1700 620 [8,13])
  (v1829 : AtCell a r c 1700 1636 [8])
  (v1830 : AtCell a r c 1700 1380 [8,11,12])
  (v1831 : AtCell a r c 1700 740 [13])
  (v1832 : AtCell a r c 1700 1565 [8,5,6])
  (v1833 : AtCell a r c 1700 661 [13,5,6])
  (v1834 : AtCell a r c 1700 1684 [5,6])
  (v1835 : AtCell a r c 1700 1596 [8,5])
  (v1836 : AtCell a r c 1700 692 [13,5])
  (v1837 : AtCell a r c 1700 714 [1,2,13,6])
  (v1838 : AtCell a r c 1700 1731 [1,2,6])
  (v1839 : AtCell a r c 1700 682 [1,2,13])
  (v1840 : AtCell a r c 1700 1698 [1,2])
  (v1841 : AtCell a r c 1700 1202 [1,2,12,5])
  (v1842 : AtCell a r c 1700 711 [1,13,6])
  (v1843 : AtCell a r c 1700 1734 [1,6])
  (v1844 : AtCell a r c 1700 1582 [8,1])
  (v1845 : AtCell a r c 1700 678 [1,13])
  (v1846 : AtCell a r c 1700 1174 [1,12,5,6])
  (v1847 : AtCell a r c 1702 712 [0,2,13,6])
  (v1848 : AtCell a r c 1702 1733 [0,6])
  (v1849 : AtCell a r c 1702 620 [0,8,13])
  (v1850 : AtCell a r c 1702 1636 [0,8])
  (v1851 : AtCell a r c 1702 1380 [0,8,11,12])
  (v1852 : AtCell a r c 1702 740 [0,13])
  (v1853 : AtCell a r c 1702 1684 [0,5,6])
  (v1854 : AtCell a r c 1702 692 [0,13,5])
  (v1855 : AtCell a r c 1702 586 [8,2,13,6])
  (v1856 : AtCell a r c 1702 1731 [2,6])
  (v1857 : AtCell a r c 1702 1579 [8,2])
  (v1858 : AtCell a r c 1702 682 [2,13])
  (v1859 : AtCell a r c 1702 1698 [2])
  (v1860 : AtCell a r c 1702 1170 [2,12,5,6])
  (v1861 : AtCell a r c 1702 1202 [2,12,5])
  (v1862 : AtCell a r c 1702 711 [13,6])
  (v1863 : AtCell a r c 1702 1734 [6])
  (v1864 : AtCell a r c 1702 559 [8,13])
  (v1865 : AtCell a r c 1702 1582 [8])
  (v1866 : AtCell a r c 1702 678 [13])
  (v1867 : AtCell a r c 1702 1566 [8,5,6])
  (v1868 : AtCell a r c 1702 1174 [12,5,6])
  (v1869 : AtCell a r c 1714 712 [0,4,13,6])
  (v1870 : AtCell a r c 1714 1768 [0,4])
  (v1871 : AtCell a r c 1714 600 [0,8,13,6])
  (v1872 : AtCell a r c 1714 1776 [0])
  (v1873 : AtCell a r c 1714 1684 [0,3,6])
  (v1874 : AtCell a r c 1714 692 [0,3,13])
  (v1875 : AtCell a r c 1714 586 [8,4,13,6])
  (v1876 : AtCell a r c 1714 1579 [8,4])
  (v1877 : AtCell a r c 1714 682 [4,13])
  (v1878 : AtCell a r c 1714 1698 [4])
  (v1879 : AtCell a r c 1714 930 [11,4,13])
  (v1880 : AtCell a r c 1714 1810 [8,11,6])
  (v1881 : AtCell a r c 1714 1170 [12,6])
  (v1882 : AtCell a r c 1714 1594 [8])
  (v1883 : AtCell a r c 1714 818 [8,11,13])
  (v1884 : AtCell a r c 1714 1202 [12])
  (v1885 : AtCell a r c 1714 678 [3,4,13])
  (v1886 : AtCell a r c 1716 712 [2,4,13,6])
  (v1887 : AtCell a r c 1716 1768 [2,4])
  (v1888 : AtCell a r c 1716 728 [2,13,6])
  (v1889 : AtCell a r c 1716 1752 [2,6])
  (v1890 : AtCell a r c 1716 760 [2,13])
  (v1891 : AtCell a r c 1716 1776 [2])
  (v1892 : AtCell a r c 1716 620 [8,4,13])
  (v1893 : AtCell a r c 1716 1636 [8,4])
  (v1894 : AtCell a r c 1716 1380 [8,11,4,12])
  (v1895 : AtCell a r c 1716 740 [4,13])
  (v1896 : AtCell a r c 1716 1565 [8,6])
  (v1897 : AtCell a r c 1716 661 [13,6])
  (v1898 : AtCell a r c 1716 1684 [6])
  (v1899 : AtCell a r c 1716 573 [8,13])
  (v1900 : AtCell a r c 1716 1596 [8])
  (v1901 : AtCell a r c 1716 692 [13])
  (v1902 : AtCell a r c 1716 682 [1,2,4,13])
  (v1903 : AtCell a r c 1716 1698 [1,2,4])
  (v1904 : AtCell a r c 1716 1170 [1,2,12,6])
  (v1905 : AtCell a r c 1716 1594 [8,1,2])
  (v1906 : AtCell a r c 1716 1202 [1,2,12])
  (v1907 : AtCell a r c 1716 678 [1,4,13])
  (v1908 : AtCell a r c 1716 1174 [1,12,6])
  (v1909 : AtCell a r c 1812 840 [2,4,13])
  (v1910 : AtCell a r c 1812 600 [2,10,13])
  (v1911 : AtCell a r c 1812 1880 [2])
  (v1912 : AtCell a r c 1812 728 [9,2,10,13])
  (v1913 : AtCell a r c 1812 1752 [9,2,10])
  (v1914 : AtCell a r c 1812 2000 [9,2])
  (v1915 : AtCell a r c 1812 844 [4,13])
  (v1916 : AtCell a r c 1812 1861 [4])
  (v1917 : AtCell a r c 1812 1988 [9,4])
  (v1918 : AtCell a r c 1812 1380 [4,12,7])
  (v1919 : AtCell a r c 1812 1565 [10])
  (v1920 : AtCell a r c 1812 796 [13])
  (v1921 : AtCell a r c 1812 661 [9,10,13])
  (v1922 : AtCell a r c 1812 1684 [9,10])
  (v1923 : AtCell a r c 1812 916 [9,13])
  (v1924 : AtCell a r c 1812 602 [1,2,10,13])
  (v1925 : AtCell a r c 1812 850 [1,2,13])
  (v1926 : AtCell a r c 1812 1810 [1,2])
  (v1927 : AtCell a r c 1812 1426 [1,2,12,9])
  (v1928 : AtCell a r c 1812 1862 [1,4])
  (v1929 : AtCell a r c 1812 1566 [1,10])
  (v1930 : AtCell a r c 1812 790 [1,13])
  (v1931 : AtCell a r c 1812 1174 [1,10,12,9])
  (v1932 : AtCell a r c 1814 600 [0,2,10,13])
  (v1933 : AtCell a r c 1814 844 [0,4,13])
  (v1934 : AtCell a r c 1814 1861 [0,4])
  (v1935 : AtCell a r c 1814 1380 [0,4,12,7])
  (v1936 : AtCell a r c 1814 1565 [0,10])
  (v1937 : AtCell a r c 1814 796 [0,13])
  (v1938 : AtCell a r c 1814 661 [0,9,10,13])
  (v1939 : AtCell a r c 1814 1684 [0,9,10])
  (v1940 : AtCell a r c 1814 916 [0,9,13])
  (v1941 : AtCell a r c 1814 1859 [2,4])
  (v1942 : AtCell a r c 1814 1563 [2,10])
  (v1943 : AtCell a r c 1814 850 [2,13])
  (v1944 : AtCell a r c 1814 1810 [2])
  (v1945 : AtCell a r c 1814 1170 [9,2,10,12])
  (v1946 : AtCell a r c 1814 1426 [9,2,12])
  (v1947 : AtCell a r c 1814 839 [4,13])
  (v1948 : AtCell a r c 1814 1862 [4])
  (v1949 : AtCell a r c 1814 1566 [10])
  (v1950 : AtCell a r c 1814 790 [13])
  (v1951 : AtCell a r c 1814 1174 [9,10,12])
  (v1952 : AtCell a r c 1826 840 [0,13,6])
  (v1953 : AtCell a r c 1826 616 [0,10,13])
  (v1954 : AtCell a r c 1826 872 [0,13])
  (v1955 : AtCell a r c 1826 1896 [0])
  (v1956 : AtCell a r c 1826 1768 [0,9,10])
  (v1957 : AtCell a r c 1826 2016 [0,9])
  (v1958 : AtCell a r c 1826 1904 [0,5])
  (v1959 : AtCell a r c 1826 1380 [0,3,12])
  (v1960 : AtCell a r c 1826 1859 [6])
  (v1961 : AtCell a r c 1826 714 [9,10,13,6])
  (v1962 : AtCell a r c 1826 1731 [9,10,6])
  (v1963 : AtCell a r c 1826 1986 [9,6])
  (v1964 : AtCell a r c 1826 1579 [10])
  (v1965 : AtCell a r c 1826 803 [13])
  (v1966 : AtCell a r c 1826 682 [9,10,13])
  (v1967 : AtCell a r c 1826 1698 [9,10])
  (v1968 : AtCell a r c 1826 930 [9,13])
  (v1969 : AtCell a r c 1826 602 [10,13,5,6])
  (v1970 : AtCell a r c 1826 1563 [10,5,6])
  (v1971 : AtCell a r c 1826 850 [13,5,6])
  (v1972 : AtCell a r c 1826 1810 [5,6])
  (v1973 : AtCell a r c 1826 1426 [9,12,5,6])
  (v1974 : AtCell a r c 1826 1594 [10,5])
  (v1975 : AtCell a r c 1826 818 [13,5])
  (v1976 : AtCell a r c 1826 1202 [9,10,12,5])
  (v1977 : AtCell a r c 1828 840 [2,13,6])
  (v1978 : AtCell a r c 1828 616 [2,10,13])
  (v1979 : AtCell a r c 1828 1896 [2])
  (v1980 : AtCell a r c 1828 588 [10,13,6])
  (v1981 : AtCell a r c 1828 1861 [6])
  (v1982 : AtCell a r c 1828 1636 [10])
  (v1983 : AtCell a r c 1828 1380 [12])
  (v1984 : AtCell a r c 1830 840 [0,2,13,6])
  (v1985 : AtCell a r c 1830 616 [0,2,10,13])
  (v1986 : AtCell a r c 1830 1861 [0,6])
  (v1987 : AtCell a r c 1830 1636 [0,10])
  (v1988 : AtCell a r c 1830 1380 [0,12])
  (v1989 : AtCell a r c 1830 682 [9,2,10,13])
  (v1990 : AtCell a r c 1830 1698 [9,2,10])
  (v1991 : AtCell a r c 1830 930 [9,2,13])
  (v1992 : AtCell a r c 1830 850 [2,13,5,6])
  (v1993 : AtCell a r c 1830 1810 [2,5,6])
  (v1994 : AtCell a r c 1830 818 [2,13,5])
  (v1995 : AtCell a r c 1830 1862 [6])
  (v1996 : AtCell a r c 1830 1582 [10])
  (v1997 : AtCell a r c 1830 678 [9,10,13])
  (v1998 : AtCell a r c 1830 790 [13,5,6])
  (v1999 : AtCell a r c 1842 872 [0,4,13])
  (v2000 : AtCell a r c 1842 1896 [0,4])
  (v2001 : AtCell a r c 1842 600 [0,10,13,6])
  (v2002 : AtCell a r c 1842 1880 [0,6])
  (v2003 : AtCell a r c 1842 888 [0,13])
  (v2004 : AtCell a r c 1842 1904 [0])
  (v2005 : AtCell a r c 1842 1776 [0,9,10])
  (v2006 : AtCell a r c 1842 1380 [0,3,4,12])
  (v2007 : AtCell a r c 1842 586 [10,4,13,6])
  (v2008 : AtCell a r c 1842 1579 [10,4])
  (v2009 : AtCell a r c 1842 803 [4,13])
  (v2010 : AtCell a r c 1842 682 [9,10,4,13])
  (v2011 : AtCell a r c 1842 1698 [9,10,4])
  (v2012 : AtCell a r c 1842 930 [9,4,13])
  (v2013 : AtCell a r c 1842 1563 [10,6])
  (v2014 : AtCell a r c 1842 850 [13,6])
  (v2015 : AtCell a r c 1842 1810 [6])
  (v2016 : AtCell a r c 1842 1170 [9,10,12,6])
  (v2017 : AtCell a r c 1842 1426 [9,12,6])
  (v2018 : AtCell a r c 1842 571 [10,13])
  (v2019 : AtCell a r c 1842 1594 [10])
  (v2020 : AtCell a r c 1842 818 [13])
  (v2021 : AtCell a r c 1842 1202 [9,10,12])
  (v2022 : AtCell a r c 1844 840 [2,4,13,6])
  (v2023 : AtCell a r c 1844 616 [2,10,4,13])
  (v2024 : AtCell a r c 1844 1896 [2,4])
  (v2025 : AtCell a r c 1844 600 [2,10,13,6])
  (v2026 : AtCell a r c 1844 1904 [2])
  (v2027 : AtCell a r c 1844 588 [10,4,13,6])
  (v2028 : AtCell a r c 1844 1636 [10,4])
  (v2029 : AtCell a r c 1844 1380 [4,12])
  (v2030 : AtCell a r c 1844 661 [9,10,13,6])
  (v2031 : AtCell a r c 1844 1684 [9,10,6])
  (v2032 : AtCell a r c 1844 916 [9,13,6])
  (v2033 : AtCell a r c 1844 1596 [10])
  (v2034 : AtCell a r c 1844 692 [9,10,13])
  (v2035 : AtCell a r c 1844 850 [1,2,13,6])
  (v2036 : AtCell a r c 1844 1810 [1,2,6])
  (v2037 : AtCell a r c 1844 818 [1,2,13])
  (v2038 : AtCell a r c 1844 790 [1,13,6])
  (v2039 : AtCell a r c 1938 712 [0,10,4,13])
  (v2040 : AtCell a r c 1938 600 [0,8,10,13])
  (v2041 : AtCell a r c 1938 1880 [0,8])
  (v2042 : AtCell a r c 1938 2000 [0])
  (v2043 : AtCell a r c 1938 796 [0,8,3,13])
  (v2044 : AtCell a r c 1938 1684 [0,10,3])
  (v2045 : AtCell a r c 1938 916 [0,3,13])
  (v2046 : AtCell a r c 1938 586 [8,10,4,13])
  (v2047 : AtCell a r c 1938 1859 [8,4])
  (v2048 : AtCell a r c 1938 1986 [4])
  (v2049 : AtCell a r c 1938 1698 [10,4,7])
  (v2050 : AtCell a r c 1938 930 [4,13,7])
  (v2051 : AtCell a r c 1938 850 [8,13])
  (v2052 : AtCell a r c 1938 1810 [8])
  (v2053 : AtCell a r c 1938 1170 [10,12])
  (v2054 : AtCell a r c 1938 1426 [12])
  (v2055 : AtCell a r c 1938 790 [8,3,13])
  (v2056 : AtCell a r c 1940 712 [2,10,4,13])
  (v2057 : AtCell a r c 1940 600 [8,2,10,13])
  (v2058 : AtCell a r c 1940 1880 [8,2])
  (v2059 : AtCell a r c 1940 728 [2,10,13])
  (v2060 : AtCell a r c 1940 1752 [2,10])
  (v2061 : AtCell a r c 1940 984 [2,13])
  (v2062 : AtCell a r c 1940 2000 [2])
  (v2063 : AtCell a r c 1940 844 [8,4,13])
  (v2064 : AtCell a r c 1940 1861 [8,4])
  (v2065 : AtCell a r c 1940 1733 [10,4])
  (v2066 : AtCell a r c 1940 965 [4,13])
  (v2067 : AtCell a r c 1940 1988 [4])
  (v2068 : AtCell a r c 1940 1380 [8,4,12,7])
  (v2069 : AtCell a r c 1940 796 [8,13])
  (v2070 : AtCell a r c 1940 661 [10,13])
  (v2071 : AtCell a r c 1940 1684 [10])
  (v2072 : AtCell a r c 1940 916 [13])
  (v2073 : AtCell a r c 1940 1986 [1,2,4])
  (v2074 : AtCell a r c 1940 850 [8,1,2,13])
  (v2075 : AtCell a r c 1940 1810 [8,1,2])
  (v2076 : AtCell a r c 1940 1170 [1,2,10,12])
  (v2077 : AtCell a r c 1940 1426 [1,2,12])
  (v2078 : AtCell a r c 1940 790 [8,1,13])
  (v2079 : AtCell a r c 1940 1174 [1,10,12])
  (v2080 : AtCell a r c 1954 872 [0,8,13])
  (v2081 : AtCell a r c 1954 1896 [0,8])
  (v2082 : AtCell a r c 1954 1768 [0,10])
  (v2083 : AtCell a r c 1954 1000 [0,13])
  (v2084 : AtCell a r c 1954 2016 [0])
  (v2085 : AtCell a r c 1954 2000 [0,5,6])
  (v2086 : AtCell a r c 1954 1380 [0,8,3,12])
  (v2087 : AtCell a r c 1954 586 [8,10,13,6])
  (v2088 : AtCell a r c 1954 1859 [8,6])
  (v2089 : AtCell a r c 1954 714 [10,13,6])
  (v2090 : AtCell a r c 1954 1731 [10,6])
  (v2091 : AtCell a r c 1954 963 [13,6])
  (v2092 : AtCell a r c 1954 1986 [6])
  (v2093 : AtCell a r c 1954 803 [8,13])
  (v2094 : AtCell a r c 1954 682 [10,13])
  (v2095 : AtCell a r c 1954 1698 [10])
  (v2096 : AtCell a r c 1954 930 [13])
  (v2097 : AtCell a r c 1954 850 [8,13,5,6])
  (v2098 : AtCell a r c 1954 1810 [8,5,6])
  (v2099 : AtCell a r c 1954 1170 [10,12,5,6])
  (v2100 : AtCell a r c 1954 1426 [12,5,6])
  (v2101 : AtCell a r c 1954 818 [8,13,5])
  (v2102 : AtCell a r c 1954 1202 [10,12,5])
  (v2103 : AtCell a r c 1956 840 [8,2,13,6])
  (v2104 : AtCell a r c 1956 616 [8,2,10,13])
  (v2105 : AtCell a r c 1956 1896 [8,2])
  (v2106 : AtCell a r c 1956 2016 [2])
  (v2107 : AtCell a r c 1956 588 [8,10,13,6])
  (v2108 : AtCell a r c 1956 1861 [8,6])
  (v2109 : AtCell a r c 1956 1988 [6])
  (v2110 : AtCell a r c 1956 1380 [8,12])
  (v2111 : AtCell a r c 1956 661 [10,13,5,6])
  (v2112 : AtCell a r c 1956 1684 [10,5,6])
  (v2113 : AtCell a r c 1956 916 [13,5,6])
  (v2114 : AtCell a r c 1956 692 [10,13,5])
  (v2115 : AtCell a r c 1956 682 [1,2,10,13])
  (v2116 : AtCell a r c 1956 1698 [1,2,10])
  (v2117 : AtCell a r c 1956 930 [1,2,13])
  (v2118 : ¬(edge 0 4=true ∧ edge 4 10=true ∧ edge 6 10=true ∧ edge 0 10=false ∧ edge 0 6=false ∧ edge 4 6=false))
  (v2119 : ¬(edge 0 4=true ∧ edge 4 13=true ∧ edge 6 13=true ∧ edge 0 13=false ∧ edge 0 6=false ∧ edge 4 6=false))
  (v2120 : ¬(edge 0 5=true ∧ edge 5 9=true ∧ edge 2 9=true ∧ edge 0 9=false ∧ edge 0 2=false ∧ edge 2 5=false))
  (v2121 : ¬(edge 0 6=true ∧ edge 2 6=true ∧ edge 2 4=true ∧ edge 0 2=false ∧ edge 0 4=false ∧ edge 4 6=false))
  (v2122 : ¬(edge 0 6=true ∧ edge 2 6=true ∧ edge 2 9=true ∧ edge 0 2=false ∧ edge 0 9=false ∧ edge 6 9=false))
  (v2123 : ¬(edge 0 8=true ∧ edge 2 8=true ∧ edge 2 10=true ∧ edge 0 2=false ∧ edge 0 10=false ∧ edge 8 10=false))
  (v2124 : ¬(edge 0 8=true ∧ edge 8 13=true ∧ edge 10 13=true ∧ edge 0 13=false ∧ edge 0 10=false ∧ edge 8 10=false))
  (v2125 : ¬(edge 0 9=true ∧ edge 5 9=true ∧ edge 2 5=true ∧ edge 0 5=false ∧ edge 0 2=false ∧ edge 2 9=false))
  (v2126 : ¬(edge 0 10=true ∧ edge 2 10=true ∧ edge 1 2=true ∧ edge 0 2=false ∧ edge 0 1=false ∧ edge 1 10=false))
  (v2127 : ¬(edge 0 10=true ∧ edge 2 10=true ∧ edge 2 8=true ∧ edge 0 2=false ∧ edge 0 8=false ∧ edge 8 10=false))
  (v2128 : ¬(edge 0 12=true ∧ edge 2 12=true ∧ edge 2 5=true ∧ edge 0 2=false ∧ edge 0 5=false ∧ edge 5 12=false))
  (v2129 : ¬(edge 0 12=true ∧ edge 2 12=true ∧ edge 2 9=true ∧ edge 0 2=false ∧ edge 0 9=false ∧ edge 9 12=false))
  (v2130 : ¬(edge 0 12=true ∧ edge 2 12=true ∧ edge 2 13=true ∧ edge 0 2=false ∧ edge 0 13=false ∧ edge 12 13=false))
  (v2131 : ¬(edge 0 12=true ∧ edge 6 12=true ∧ edge 6 13=true ∧ edge 0 6=false ∧ edge 0 13=false ∧ edge 12 13=false))
  (v2132 : ¬(edge 0 12=true ∧ edge 10 12=true ∧ edge 10 13=true ∧ edge 0 10=false ∧ edge 0 13=false ∧ edge 12 13=false))
  (v2133 : ¬(edge 0 13=true ∧ edge 2 13=true ∧ edge 2 12=true ∧ edge 0 2=false ∧ edge 0 12=false ∧ edge 12 13=false))
  (v2134 : ¬(edge 1 4=true ∧ edge 4 8=true ∧ edge 6 8=true ∧ edge 1 8=false ∧ edge 1 6=false ∧ edge 4 6=false))
  (v2135 : ¬(edge 1 4=true ∧ edge 4 12=true ∧ edge 6 12=true ∧ edge 1 12=false ∧ edge 1 6=false ∧ edge 4 6=false))
  (v2136 : ¬(edge 1 6=true ∧ edge 6 12=true ∧ edge 4 12=true ∧ edge 1 12=false ∧ edge 1 4=false ∧ edge 4 6=false))
  (v2137 : ¬(edge 1 8=true ∧ edge 0 8=true ∧ edge 0 10=true ∧ edge 0 1=false ∧ edge 1 10=false ∧ edge 8 10=false))
  (v2138 : ¬(edge 1 8=true ∧ edge 4 8=true ∧ edge 4 10=true ∧ edge 1 4=false ∧ edge 1 10=false ∧ edge 8 10=false))
  (v2139 : ¬(edge 1 8=true ∧ edge 8 12=true ∧ edge 10 12=true ∧ edge 1 12=false ∧ edge 1 10=false ∧ edge 8 10=false))
  (v2140 : ¬(edge 1 10=true ∧ edge 10 12=true ∧ edge 8 12=true ∧ edge 1 12=false ∧ edge 1 8=false ∧ edge 8 10=false))
  (v2141 : ¬(edge 1 13=true ∧ edge 4 13=true ∧ edge 4 12=true ∧ edge 1 4=false ∧ edge 1 12=false ∧ edge 12 13=false))
  (v2142 : ¬(edge 2 4=true ∧ edge 0 4=true ∧ edge 0 9=true ∧ edge 0 2=false ∧ edge 2 9=false ∧ edge 4 9=false))
  (v2143 : ¬(edge 2 6=true ∧ edge 0 6=true ∧ edge 0 4=true ∧ edge 0 2=false ∧ edge 2 4=false ∧ edge 4 6=false))
  (v2144 : ¬(edge 2 6=true ∧ edge 0 6=true ∧ edge 0 8=true ∧ edge 0 2=false ∧ edge 2 8=false ∧ edge 6 8=false))
  (v2145 : ¬(edge 2 6=true ∧ edge 6 9=true ∧ edge 9 14=true ∧ edge 2 9=false ∧ edge 2 14=false ∧ edge 6 14=false))
  (v2146 : ¬(edge 2 8=true ∧ edge 0 8=true ∧ edge 0 5=true ∧ edge 0 2=false ∧ edge 2 5=false ∧ edge 5 8=false))
  (v2147 : ¬(edge 2 10=true ∧ edge 0 10=true ∧ edge 0 4=true ∧ edge 0 2=false ∧ edge 2 4=false ∧ edge 4 10=false))
  (v2148 : ¬(edge 2 10=true ∧ edge 0 10=true ∧ edge 0 8=true ∧ edge 0 2=false ∧ edge 2 8=false ∧ edge 8 10=false))
  (v2149 : ¬(edge 2 10=true ∧ edge 9 10=true ∧ edge 9 14=true ∧ edge 2 9=false ∧ edge 2 14=false ∧ edge 10 14=false))
  (v2150 : ¬(edge 2 12=true ∧ edge 0 12=true ∧ edge 0 5=true ∧ edge 0 2=false ∧ edge 2 5=false ∧ edge 5 12=false))
  (v2151 : ¬(edge 2 12=true ∧ edge 0 12=true ∧ edge 0 9=true ∧ edge 0 2=false ∧ edge 2 9=false ∧ edge 9 12=false))
  (v2152 : ¬(edge 2 13=true ∧ edge 0 13=true ∧ edge 0 4=true ∧ edge 0 2=false ∧ edge 2 4=false ∧ edge 4 13=false))
  (v2153 : ¬(edge 2 13=true ∧ edge 0 13=true ∧ edge 0 8=true ∧ edge 0 2=false ∧ edge 2 8=false ∧ edge 8 13=false))
  (v2154 : ¬(edge 2 13=true ∧ edge 5 13=true ∧ edge 5 7=true ∧ edge 2 5=false ∧ edge 2 7=false ∧ edge 7 13=false))
  (v2155 : ¬(edge 2 13=true ∧ edge 9 13=true ∧ edge 9 11=true ∧ edge 2 9=false ∧ edge 2 11=false ∧ edge 11 13=false))
  (v2156 : ¬(edge 1 3=true ∧ edge 1 13=true ∧ edge 6 13=true ∧ edge 3 13=false ∧ edge 3 6=false ∧ edge 1 6=false))
  (v2157 : ¬(edge 1 3=true ∧ edge 1 13=true ∧ edge 10 13=true ∧ edge 3 13=false ∧ edge 3 10=false ∧ edge 1 10=false))
  (v2158 : ¬(edge 3 6=true ∧ edge 6 12=true ∧ edge 4 12=true ∧ edge 3 12=false ∧ edge 3 4=false ∧ edge 4 6=false))
  (v2159 : ¬(edge 4 8=true ∧ edge 6 8=true ∧ edge 6 10=true ∧ edge 4 6=false ∧ edge 4 10=false ∧ edge 8 10=false))
  (v2160 : ¬(edge 4 10=true ∧ edge 6 10=true ∧ edge 6 8=true ∧ edge 4 6=false ∧ edge 4 8=false ∧ edge 8 10=false))
  (v2161 : ¬(edge 4 12=true ∧ edge 2 12=true ∧ edge 2 13=true ∧ edge 2 4=false ∧ edge 4 13=false ∧ edge 12 13=false))
  (v2162 : ¬(edge 4 12=true ∧ edge 6 12=true ∧ edge 6 9=true ∧ edge 4 6=false ∧ edge 4 9=false ∧ edge 9 12=false))
  (v2163 : ¬(edge 4 12=true ∧ edge 6 12=true ∧ edge 6 13=true ∧ edge 4 6=false ∧ edge 4 13=false ∧ edge 12 13=false))
  (v2164 : ¬(edge 4 12=true ∧ edge 10 12=true ∧ edge 10 13=true ∧ edge 4 10=false ∧ edge 4 13=false ∧ edge 12 13=false))
  (v2165 : ¬(edge 4 13=true ∧ edge 6 13=true ∧ edge 6 12=true ∧ edge 4 6=false ∧ edge 4 12=false ∧ edge 12 13=false))
  (v2166 : ¬(edge 5 8=true ∧ edge 0 8=true ∧ edge 0 10=true ∧ edge 0 5=false ∧ edge 5 10=false ∧ edge 8 10=false))
  (v2167 : ¬(edge 5 8=true ∧ edge 8 12=true ∧ edge 10 12=true ∧ edge 5 12=false ∧ edge 5 10=false ∧ edge 8 10=false))
  (v2168 : ¬(edge 5 10=true ∧ edge 10 12=true ∧ edge 8 12=true ∧ edge 5 12=false ∧ edge 5 8=false ∧ edge 8 10=false))
  (v2169 : ¬(edge 0 6=true ∧ edge 0 4=true ∧ edge 4 9=true ∧ edge 4 6=false ∧ edge 6 9=false ∧ edge 0 9=false))
  (v2170 : ¬(edge 0 6=true ∧ edge 0 9=true ∧ edge 9 14=true ∧ edge 6 9=false ∧ edge 6 14=false ∧ edge 0 14=false))
  (v2171 : ¬(edge 2 6=true ∧ edge 2 4=true ∧ edge 4 12=true ∧ edge 4 6=false ∧ edge 6 12=false ∧ edge 2 12=false))
  (v2172 : ¬(edge 6 8=true ∧ edge 8 9=true ∧ edge 9 14=true ∧ edge 6 9=false ∧ edge 6 14=false ∧ edge 8 14=false))
  (v2173 : ¬(edge 6 10=true ∧ edge 4 10=true ∧ edge 4 12=true ∧ edge 4 6=false ∧ edge 6 12=false ∧ edge 10 12=false))
  (v2174 : ¬(edge 6 12=true ∧ edge 4 12=true ∧ edge 4 9=true ∧ edge 4 6=false ∧ edge 6 9=false ∧ edge 9 12=false))
  (v2175 : ¬(edge 6 13=true ∧ edge 4 13=true ∧ edge 4 8=true ∧ edge 4 6=false ∧ edge 6 8=false ∧ edge 8 13=false))
  (v2176 : ¬(edge 6 13=true ∧ edge 9 13=true ∧ edge 9 11=true ∧ edge 6 9=false ∧ edge 6 11=false ∧ edge 11 13=false))
  (v2177 : ¬(edge 5 7=true ∧ edge 5 13=true ∧ edge 10 13=true ∧ edge 7 13=false ∧ edge 7 10=false ∧ edge 5 10=false))
  (v2178 : ¬(edge 7 10=true ∧ edge 10 12=true ∧ edge 8 12=true ∧ edge 7 12=false ∧ edge 7 8=false ∧ edge 8 10=false))
  (v2179 : ¬(edge 6 8=true ∧ edge 6 10=true ∧ edge 9 10=true ∧ edge 8 10=false ∧ edge 8 9=false ∧ edge 6 9=false))
  (v2180 : ¬(edge 8 12=true ∧ edge 2 12=true ∧ edge 2 13=true ∧ edge 2 8=false ∧ edge 8 13=false ∧ edge 12 13=false))
  (v2181 : ¬(edge 8 12=true ∧ edge 6 12=true ∧ edge 6 13=true ∧ edge 6 8=false ∧ edge 8 13=false ∧ edge 12 13=false))
  (v2182 : ¬(edge 8 12=true ∧ edge 10 12=true ∧ edge 10 13=true ∧ edge 8 10=false ∧ edge 8 13=false ∧ edge 12 13=false))
  (v2183 : ¬(edge 9 13=true ∧ edge 4 13=true ∧ edge 4 12=true ∧ edge 4 9=false ∧ edge 9 12=false ∧ edge 12 13=false))
  (v2184 : ¬(edge 0 10=true ∧ edge 0 1=true ∧ edge 1 14=true ∧ edge 1 10=false ∧ edge 10 14=false ∧ edge 0 14=false))
  (v2185 : ¬(edge 2 10=true ∧ edge 2 8=true ∧ edge 8 12=true ∧ edge 8 10=false ∧ edge 10 12=false ∧ edge 2 12=false))
  (v2186 : ¬(edge 6 10=true ∧ edge 5 6=true ∧ edge 5 14=true ∧ edge 5 10=false ∧ edge 10 14=false ∧ edge 6 14=false))
  (v2187 : ¬(edge 6 10=true ∧ edge 6 8=true ∧ edge 8 12=true ∧ edge 8 10=false ∧ edge 10 12=false ∧ edge 6 12=false))
  (v2188 : ¬(edge 1 12=true ∧ edge 1 9=true ∧ edge 9 13=true ∧ edge 9 12=false ∧ edge 12 13=false ∧ edge 1 13=false))
  (v2189 : ¬(edge 3 12=true ∧ edge 3 9=true ∧ edge 9 13=true ∧ edge 9 12=false ∧ edge 12 13=false ∧ edge 3 13=false))
    : False := by
  simp only [AtCell,RowJoin,ColSep,List.any_cons,List.any_nil,Bool.or_false] at *
  bv_decide
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem price1974 : LocalCase zeroWord usedChart 15 := by
  classical
  intro t ht
  by_contra no
  have inside := narrow_bank t ht
  have nd := physical_read_once (by decide +kernel : zeroWord∈legalWords)
    (by decide +kernel : usedChart.card=8) ht

  have red := rowEdge natOf natOf t nd
  have blue := colEdge natOf natOf t nd
  have cell := oneCell t inside
  have path := physPath t
  have off219 := rejected t ht 219 (by decide +kernel)
  have off222 := rejected t ht 222 (by decide +kernel)
  have off246 := rejected t ht 246 (by decide +kernel)
  have off250 := rejected t ht 250 (by decide +kernel)
  have off365 := rejected t ht 365 (by decide +kernel)
  have off366 := rejected t ht 366 (by decide +kernel)
  have off374 := rejected t ht 374 (by decide +kernel)
  have off380 := rejected t ht 380 (by decide +kernel)
  have off470 := rejected t ht 470 (by decide +kernel)
  have off474 := rejected t ht 474 (by decide +kernel)
  have off486 := rejected t ht 486 (by decide +kernel)
  have off492 := rejected t ht 492 (by decide +kernel)
  have off498 := rejected t ht 498 (by decide +kernel)
  have off500 := rejected t ht 500 (by decide +kernel)
  have off543 := rejected t ht 543 (by decide +kernel)
  have off559 := rejected t ht 559 (by decide +kernel)
  have off571 := rejected t ht 571 (by decide +kernel)
  have off573 := rejected t ht 573 (by decide +kernel)
  have off574 := rejected t ht 574 (by decide +kernel)
  have off586 := rejected t ht 586 (by decide +kernel)
  have off588 := rejected t ht 588 (by decide +kernel)
  have off600 := rejected t ht 600 (by decide +kernel)
  have off602 := rejected t ht 602 (by decide +kernel)
  have off616 := rejected t ht 616 (by decide +kernel)
  have off620 := rejected t ht 620 (by decide +kernel)
  have off661 := rejected t ht 661 (by decide +kernel)
  have off678 := rejected t ht 678 (by decide +kernel)
  have off682 := rejected t ht 682 (by decide +kernel)
  have off692 := rejected t ht 692 (by decide +kernel)
  have off711 := rejected t ht 711 (by decide +kernel)
  have off712 := rejected t ht 712 (by decide +kernel)
  have off714 := rejected t ht 714 (by decide +kernel)
  have off728 := rejected t ht 728 (by decide +kernel)
  have off740 := rejected t ht 740 (by decide +kernel)
  have off760 := rejected t ht 760 (by decide +kernel)
  have off790 := rejected t ht 790 (by decide +kernel)
  have off796 := rejected t ht 796 (by decide +kernel)
  have off803 := rejected t ht 803 (by decide +kernel)
  have off818 := rejected t ht 818 (by decide +kernel)
  have off839 := rejected t ht 839 (by decide +kernel)
  have off840 := rejected t ht 840 (by decide +kernel)
  have off844 := rejected t ht 844 (by decide +kernel)
  have off850 := rejected t ht 850 (by decide +kernel)
  have off872 := rejected t ht 872 (by decide +kernel)
  have off888 := rejected t ht 888 (by decide +kernel)
  have off916 := rejected t ht 916 (by decide +kernel)
  have off930 := rejected t ht 930 (by decide +kernel)
  have off963 := rejected t ht 963 (by decide +kernel)
  have off965 := rejected t ht 965 (by decide +kernel)
  have off966 := rejected t ht 966 (by decide +kernel)
  have off984 := rejected t ht 984 (by decide +kernel)
  have off1000 := rejected t ht 1000 (by decide +kernel)
  have off1008 := rejected t ht 1008 (by decide +kernel)
  have off1170 := rejected t ht 1170 (by decide +kernel)
  have off1174 := rejected t ht 1174 (by decide +kernel)
  have off1202 := rejected t ht 1202 (by decide +kernel)
  have off1380 := rejected t ht 1380 (by decide +kernel)
  have off1426 := rejected t ht 1426 (by decide +kernel)
  have off1563 := rejected t ht 1563 (by decide +kernel)
  have off1565 := rejected t ht 1565 (by decide +kernel)
  have off1566 := rejected t ht 1566 (by decide +kernel)
  have off1579 := rejected t ht 1579 (by decide +kernel)
  have off1582 := rejected t ht 1582 (by decide +kernel)
  have off1590 := rejected t ht 1590 (by decide +kernel)
  have off1594 := rejected t ht 1594 (by decide +kernel)
  have off1596 := rejected t ht 1596 (by decide +kernel)
  have off1608 := rejected t ht 1608 (by decide +kernel)
  have off1636 := rejected t ht 1636 (by decide +kernel)
  have off1684 := rejected t ht 1684 (by decide +kernel)
  have off1698 := rejected t ht 1698 (by decide +kernel)
  have off1731 := rejected t ht 1731 (by decide +kernel)
  have off1733 := rejected t ht 1733 (by decide +kernel)
  have off1734 := rejected t ht 1734 (by decide +kernel)
  have off1752 := rejected t ht 1752 (by decide +kernel)
  have off1768 := rejected t ht 1768 (by decide +kernel)
  have off1776 := rejected t ht 1776 (by decide +kernel)
  have off1810 := rejected t ht 1810 (by decide +kernel)
  have off1859 := rejected t ht 1859 (by decide +kernel)
  have off1861 := rejected t ht 1861 (by decide +kernel)
  have off1862 := rejected t ht 1862 (by decide +kernel)
  have off1880 := rejected t ht 1880 (by decide +kernel)
  have off1896 := rejected t ht 1896 (by decide +kernel)
  have off1904 := rejected t ht 1904 (by decide +kernel)
  have off1926 := rejected t ht 1926 (by decide +kernel)
  have off1968 := rejected t ht 1968 (by decide +kernel)
  have off1986 := rejected t ht 1986 (by decide +kernel)
  have off1988 := rejected t ht 1988 (by decide +kernel)
  have off2000 := rejected t ht 2000 (by decide +kernel)
  have off2016 := rejected t ht 2016 (by decide +kernel)
  obtain ⟨v0,dv0⟩ := escape cover0 g0 cert0 t ht no
  have alt0 := finiteOr11 (fun i => t.eval (input (board (g0 i)))) v0 dv0
  obtain ⟨v1,dv1⟩ := escape cover1 g1 cert1 t ht no
  have alt1 := finiteOr11 (fun i => t.eval (input (board (g1 i)))) v1 dv1
  obtain ⟨v2,dv2⟩ := escape cover2 g2 cert2 t ht no
  have alt2 := finiteOr11 (fun i => t.eval (input (board (g2 i)))) v2 dv2
  obtain ⟨v3,dv3⟩ := escape cover3 g3 cert3 t ht no
  have alt3 := finiteOr13 (fun i => t.eval (input (board (g3 i)))) v3 dv3
  obtain ⟨v4,dv4⟩ := escape cover4 g4 cert4 t ht no
  have alt4 := finiteOr13 (fun i => t.eval (input (board (g4 i)))) v4 dv4
  obtain ⟨v5,dv5⟩ := escape cover5 g5 cert5 t ht no
  have alt5 := finiteOr13 (fun i => t.eval (input (board (g5 i)))) v5 dv5
  obtain ⟨v6,dv6⟩ := escape cover6 g6 cert6 t ht no
  have alt6 := finiteOr16 (fun i => t.eval (input (board (g6 i)))) v6 dv6
  obtain ⟨v7,dv7⟩ := escape cover7 g7 cert7 t ht no
  have alt7 := finiteOr16 (fun i => t.eval (input (board (g7 i)))) v7 dv7
  obtain ⟨v8,dv8⟩ := escape cover8 g8 cert8 t ht no
  have alt8 := finiteOr16 (fun i => t.eval (input (board (g8 i)))) v8 dv8
  obtain ⟨v9,dv9⟩ := escape cover9 g9 cert9 t ht no
  have alt9 := finiteOr19 (fun i => t.eval (input (board (g9 i)))) v9 dv9
  obtain ⟨v10,dv10⟩ := escape cover10 g10 cert10 t ht no
  have alt10 := finiteOr23 (fun i => t.eval (input (board (g10 i)))) v10 dv10
  obtain ⟨v11,dv11⟩ := escape cover11 g11 cert11 t ht no
  have alt11 := finiteOr23 (fun i => t.eval (input (board (g11 i)))) v11 dv11
  obtain ⟨v12,dv12⟩ := escape cover12 g12 cert12 t ht no
  have alt12 := finiteOr23 (fun i => t.eval (input (board (g12 i)))) v12 dv12
  obtain ⟨v13,dv13⟩ := escape cover13 g13 cert13 t ht no
  have alt13 := finiteOr23 (fun i => t.eval (input (board (g13 i)))) v13 dv13
  obtain ⟨v14,dv14⟩ := escape cover14 g14 cert14 t ht no
  have alt14 := finiteOr23 (fun i => t.eval (input (board (g14 i)))) v14 dv14
  obtain ⟨v15,dv15⟩ := escape cover15 g15 cert15 t ht no
  have alt15 := finiteOr23 (fun i => t.eval (input (board (g15 i)))) v15 dv15
  obtain ⟨v16,dv16⟩ := escape cover16 g16 cert16 t ht no
  have alt16 := finiteOr19 (fun i => t.eval (input (board (g16 i)))) v16 dv16
  obtain ⟨v17,dv17⟩ := escape cover17 g17 cert17 t ht no
  have alt17 := finiteOr19 (fun i => t.eval (input (board (g17 i)))) v17 dv17
  obtain ⟨v18,dv18⟩ := escape cover18 g18 cert18 t ht no
  have alt18 := finiteOr19 (fun i => t.eval (input (board (g18 i)))) v18 dv18
  obtain ⟨v19,dv19⟩ := escape cover19 g19 cert19 t ht no
  have alt19 := finiteOr18 (fun i => t.eval (input (board (g19 i)))) v19 dv19
  obtain ⟨v20,dv20⟩ := escape cover20 g20 cert20 t ht no
  have alt20 := finiteOr18 (fun i => t.eval (input (board (g20 i)))) v20 dv20
  obtain ⟨v21,dv21⟩ := escape cover21 g21 cert21 t ht no
  have alt21 := finiteOr18 (fun i => t.eval (input (board (g21 i)))) v21 dv21
  obtain ⟨v22,dv22⟩ := escape cover22 g22 cert22 t ht no
  have alt22 := finiteOr18 (fun i => t.eval (input (board (g22 i)))) v22 dv22
  obtain ⟨v23,dv23⟩ := escape cover23 g23 cert23 t ht no
  have alt23 := finiteOr18 (fun i => t.eval (input (board (g23 i)))) v23 dv23
  obtain ⟨v24,dv24⟩ := escape cover24 g24 cert24 t ht no
  have alt24 := finiteOr18 (fun i => t.eval (input (board (g24 i)))) v24 dv24
  obtain ⟨v25,dv25⟩ := escape cover25 g25 cert25 t ht no
  have alt25 := finiteOr24 (fun i => t.eval (input (board (g25 i)))) v25 dv25
  obtain ⟨v26,dv26⟩ := escape cover26 g26 cert26 t ht no
  have alt26 := finiteOr24 (fun i => t.eval (input (board (g26 i)))) v26 dv26
  obtain ⟨v27,dv27⟩ := escape cover27 g27 cert27 t ht no
  have alt27 := finiteOr24 (fun i => t.eval (input (board (g27 i)))) v27 dv27
  obtain ⟨v28,dv28⟩ := escape cover28 g28 cert28 t ht no
  have alt28 := finiteOr24 (fun i => t.eval (input (board (g28 i)))) v28 dv28
  obtain ⟨v29,dv29⟩ := escape cover29 g29 cert29 t ht no
  have alt29 := finiteOr24 (fun i => t.eval (input (board (g29 i)))) v29 dv29
  obtain ⟨v30,dv30⟩ := escape cover30 g30 cert30 t ht no
  have alt30 := finiteOr24 (fun i => t.eval (input (board (g30 i)))) v30 dv30
  obtain ⟨v31,dv31⟩ := escape cover31 g31 cert31 t ht no
  have alt31 := finiteOr23 (fun i => t.eval (input (board (g31 i)))) v31 dv31
  obtain ⟨v32,dv32⟩ := escape cover32 g32 cert32 t ht no
  have alt32 := finiteOr23 (fun i => t.eval (input (board (g32 i)))) v32 dv32
  obtain ⟨v33,dv33⟩ := escape cover33 g33 cert33 t ht no
  have alt33 := finiteOr23 (fun i => t.eval (input (board (g33 i)))) v33 dv33
  obtain ⟨v34,dv34⟩ := escape cover34 g34 cert34 t ht no
  have alt34 := finiteOr23 (fun i => t.eval (input (board (g34 i)))) v34 dv34
  obtain ⟨v35,dv35⟩ := escape cover35 g35 cert35 t ht no
  have alt35 := finiteOr23 (fun i => t.eval (input (board (g35 i)))) v35 dv35
  obtain ⟨v36,dv36⟩ := escape cover36 g36 cert36 t ht no
  have alt36 := finiteOr23 (fun i => t.eval (input (board (g36 i)))) v36 dv36
  obtain ⟨v37,dv37⟩ := escape cover37 g37 cert37 t ht no
  have alt37 := finiteOr31 (fun i => t.eval (input (board (g37 i)))) v37 dv37
  obtain ⟨v38,dv38⟩ := escape cover38 g38 cert38 t ht no
  have alt38 := finiteOr31 (fun i => t.eval (input (board (g38 i)))) v38 dv38
  obtain ⟨v39,dv39⟩ := escape cover39 g39 cert39 t ht no
  have alt39 := finiteOr31 (fun i => t.eval (input (board (g39 i)))) v39 dv39
  obtain ⟨v40,dv40⟩ := escape cover40 g40 cert40 t ht no
  have alt40 := finiteOr31 (fun i => t.eval (input (board (g40 i)))) v40 dv40
  obtain ⟨v41,dv41⟩ := escape cover41 g41 cert41 t ht no
  have alt41 := finiteOr31 (fun i => t.eval (input (board (g41 i)))) v41 dv41
  obtain ⟨v42,dv42⟩ := escape cover42 g42 cert42 t ht no
  have alt42 := finiteOr31 (fun i => t.eval (input (board (g42 i)))) v42 dv42
  obtain ⟨v43,dv43⟩ := escape cover43 g43 cert43 t ht no
  have alt43 := finiteOr25 (fun i => t.eval (input (board (g43 i)))) v43 dv43
  obtain ⟨v44,dv44⟩ := escape cover44 g44 cert44 t ht no
  have alt44 := finiteOr25 (fun i => t.eval (input (board (g44 i)))) v44 dv44
  obtain ⟨v45,dv45⟩ := escape cover45 g45 cert45 t ht no
  have alt45 := finiteOr25 (fun i => t.eval (input (board (g45 i)))) v45 dv45
  obtain ⟨v46,dv46⟩ := escape cover46 g46 cert46 t ht no
  have alt46 := finiteOr25 (fun i => t.eval (input (board (g46 i)))) v46 dv46
  obtain ⟨v47,dv47⟩ := escape cover47 g47 cert47 t ht no
  have alt47 := finiteOr25 (fun i => t.eval (input (board (g47 i)))) v47 dv47
  obtain ⟨v48,dv48⟩ := escape cover48 g48 cert48 t ht no
  have alt48 := finiteOr25 (fun i => t.eval (input (board (g48 i)))) v48 dv48
  obtain ⟨v49,dv49⟩ := escape cover49 g49 cert49 t ht no
  have alt49 := finiteOr21 (fun i => t.eval (input (board (g49 i)))) v49 dv49
  obtain ⟨v50,dv50⟩ := escape cover50 g50 cert50 t ht no
  have alt50 := finiteOr21 (fun i => t.eval (input (board (g50 i)))) v50 dv50
  obtain ⟨v51,dv51⟩ := escape cover51 g51 cert51 t ht no
  have alt51 := finiteOr21 (fun i => t.eval (input (board (g51 i)))) v51 dv51
  obtain ⟨v52,dv52⟩ := escape cover52 g52 cert52 t ht no
  have alt52 := finiteOr21 (fun i => t.eval (input (board (g52 i)))) v52 dv52
  obtain ⟨v53,dv53⟩ := escape cover53 g53 cert53 t ht no
  have alt53 := finiteOr21 (fun i => t.eval (input (board (g53 i)))) v53 dv53
  obtain ⟨v54,dv54⟩ := escape cover54 g54 cert54 t ht no
  have alt54 := finiteOr21 (fun i => t.eval (input (board (g54 i)))) v54 dv54
  obtain ⟨v55,dv55⟩ := escape cover55 g55 cert55 t ht no
  have alt55 := finiteOr24 (fun i => t.eval (input (board (g55 i)))) v55 dv55
  obtain ⟨v56,dv56⟩ := escape cover56 g56 cert56 t ht no
  have alt56 := finiteOr24 (fun i => t.eval (input (board (g56 i)))) v56 dv56
  obtain ⟨v57,dv57⟩ := escape cover57 g57 cert57 t ht no
  have alt57 := finiteOr24 (fun i => t.eval (input (board (g57 i)))) v57 dv57
  obtain ⟨v58,dv58⟩ := escape cover58 g58 cert58 t ht no
  have alt58 := finiteOr24 (fun i => t.eval (input (board (g58 i)))) v58 dv58
  obtain ⟨v59,dv59⟩ := escape cover59 g59 cert59 t ht no
  have alt59 := finiteOr24 (fun i => t.eval (input (board (g59 i)))) v59 dv59
  obtain ⟨v60,dv60⟩ := escape cover60 g60 cert60 t ht no
  have alt60 := finiteOr24 (fun i => t.eval (input (board (g60 i)))) v60 dv60
  obtain ⟨v61,dv61⟩ := escape cover61 g61 cert61 t ht no
  have alt61 := finiteOr27 (fun i => t.eval (input (board (g61 i)))) v61 dv61
  obtain ⟨v62,dv62⟩ := escape cover62 g62 cert62 t ht no
  have alt62 := finiteOr27 (fun i => t.eval (input (board (g62 i)))) v62 dv62
  obtain ⟨v63,dv63⟩ := escape cover63 g63 cert63 t ht no
  have alt63 := finiteOr27 (fun i => t.eval (input (board (g63 i)))) v63 dv63
  obtain ⟨v64,dv64⟩ := escape cover64 g64 cert64 t ht no
  have alt64 := finiteOr27 (fun i => t.eval (input (board (g64 i)))) v64 dv64
  obtain ⟨v65,dv65⟩ := escape cover65 g65 cert65 t ht no
  have alt65 := finiteOr27 (fun i => t.eval (input (board (g65 i)))) v65 dv65
  obtain ⟨v66,dv66⟩ := escape cover66 g66 cert66 t ht no
  have alt66 := finiteOr27 (fun i => t.eval (input (board (g66 i)))) v66 dv66
  obtain ⟨v67,dv67⟩ := escape cover67 g67 cert67 t ht no
  have alt67 := finiteOr25 (fun i => t.eval (input (board (g67 i)))) v67 dv67
  obtain ⟨v68,dv68⟩ := escape cover68 g68 cert68 t ht no
  have alt68 := finiteOr25 (fun i => t.eval (input (board (g68 i)))) v68 dv68
  obtain ⟨v69,dv69⟩ := escape cover69 g69 cert69 t ht no
  have alt69 := finiteOr25 (fun i => t.eval (input (board (g69 i)))) v69 dv69
  obtain ⟨v70,dv70⟩ := escape cover70 g70 cert70 t ht no
  have alt70 := finiteOr25 (fun i => t.eval (input (board (g70 i)))) v70 dv70
  obtain ⟨v71,dv71⟩ := escape cover71 g71 cert71 t ht no
  have alt71 := finiteOr25 (fun i => t.eval (input (board (g71 i)))) v71 dv71
  obtain ⟨v72,dv72⟩ := escape cover72 g72 cert72 t ht no
  have alt72 := finiteOr25 (fun i => t.eval (input (board (g72 i)))) v72 dv72
  obtain ⟨v73,dv73⟩ := escape cover73 g73 cert73 t ht no
  have alt73 := finiteOr25 (fun i => t.eval (input (board (g73 i)))) v73 dv73
  obtain ⟨v74,dv74⟩ := escape cover74 g74 cert74 t ht no
  have alt74 := finiteOr25 (fun i => t.eval (input (board (g74 i)))) v74 dv74
  obtain ⟨v75,dv75⟩ := escape cover75 g75 cert75 t ht no
  have alt75 := finiteOr25 (fun i => t.eval (input (board (g75 i)))) v75 dv75
  apply sat (fun n => t.eval (input (board n))) (rowSeen natOf natOf t) (colSeen natOf natOf t) (fun i j => relation t (lbl i) (lbl j))
  · change t.eval (input (board 585))=true
    rw [show board 585 = zeroWord by decide +kernel]
    exact hitE ht
  · exact alt0
  · exact alt1
  · exact alt2
  · exact alt3
  · exact alt4
  · exact alt5
  · exact alt6
  · exact alt7
  · exact alt8
  · exact alt9
  · exact alt10
  · exact alt11
  · exact alt12
  · exact alt13
  · exact alt14
  · exact alt15
  · exact alt16
  · exact alt17
  · exact alt18
  · exact alt19
  · exact alt20
  · exact alt21
  · exact alt22
  · exact alt23
  · exact alt24
  · exact alt25
  · exact alt26
  · exact alt27
  · exact alt28
  · exact alt29
  · exact alt30
  · exact alt31
  · exact alt32
  · exact alt33
  · exact alt34
  · exact alt35
  · exact alt36
  · exact alt37
  · exact alt38
  · exact alt39
  · exact alt40
  · exact alt41
  · exact alt42
  · exact alt43
  · exact alt44
  · exact alt45
  · exact alt46
  · exact alt47
  · exact alt48
  · exact alt49
  · exact alt50
  · exact alt51
  · exact alt52
  · exact alt53
  · exact alt54
  · exact alt55
  · exact alt56
  · exact alt57
  · exact alt58
  · exact alt59
  · exact alt60
  · exact alt61
  · exact alt62
  · exact alt63
  · exact alt64
  · exact alt65
  · exact alt66
  · exact alt67
  · exact alt68
  · exact alt69
  · exact alt70
  · exact alt71
  · exact alt72
  · exact alt73
  · exact alt74
  · exact alt75
  · exact red 585 1 3 (by decide)
  · exact red 585 1 5 (by decide)
  · exact red 585 1 7 (by decide)
  · exact red 585 1 9 (by decide)
  · exact red 585 1 11 (by decide)
  · exact red 585 1 14 (by decide)
  · exact red 585 3 5 (by decide)
  · exact red 585 3 7 (by decide)
  · exact red 585 3 9 (by decide)
  · exact red 585 3 11 (by decide)
  · exact red 585 3 14 (by decide)
  · exact red 585 5 7 (by decide)
  · exact red 585 5 9 (by decide)
  · exact red 585 5 11 (by decide)
  · exact red 585 5 14 (by decide)
  · exact red 585 7 9 (by decide)
  · exact red 585 7 11 (by decide)
  · exact red 585 7 14 (by decide)
  · exact red 585 9 11 (by decide)
  · exact red 585 9 14 (by decide)
  · exact red 585 11 14 (by decide)
  · exact red 658 0 4 (by decide)
  · exact red 658 0 7 (by decide)
  · exact red 658 0 8 (by decide)
  · exact red 658 0 11 (by decide)
  · exact red 658 0 12 (by decide)
  · exact red 658 0 14 (by decide)
  · exact red 658 3 4 (by decide)
  · exact red 658 3 8 (by decide)
  · exact red 658 3 12 (by decide)
  · exact red 658 4 8 (by decide)
  · exact red 658 4 11 (by decide)
  · exact red 658 4 12 (by decide)
  · exact red 658 4 14 (by decide)
  · exact red 658 7 8 (by decide)
  · exact red 658 7 12 (by decide)
  · exact red 658 8 12 (by decide)
  · exact red 658 8 14 (by decide)
  · exact red 658 11 12 (by decide)
  · exact red 662 0 2 (by decide)
  · exact red 662 0 4 (by decide)
  · exact red 662 0 7 (by decide)
  · exact red 662 0 8 (by decide)
  · exact red 662 0 11 (by decide)
  · exact red 662 0 12 (by decide)
  · exact red 662 0 14 (by decide)
  · exact red 662 4 8 (by decide)
  · exact red 662 4 11 (by decide)
  · exact red 662 4 12 (by decide)
  · exact red 662 4 14 (by decide)
  · exact red 662 7 8 (by decide)
  · exact red 662 7 12 (by decide)
  · exact red 662 8 12 (by decide)
  · exact red 662 8 14 (by decide)
  · exact red 662 11 12 (by decide)
  · exact red 690 0 4 (by decide)
  · exact red 690 0 8 (by decide)
  · exact red 690 0 11 (by decide)
  · exact red 690 0 12 (by decide)
  · exact red 690 0 14 (by decide)
  · exact red 690 3 4 (by decide)
  · exact red 690 3 8 (by decide)
  · exact red 690 3 12 (by decide)
  · exact red 690 4 6 (by decide)
  · exact red 690 4 8 (by decide)
  · exact red 690 4 11 (by decide)
  · exact red 690 4 12 (by decide)
  · exact red 690 4 14 (by decide)
  · exact red 690 8 12 (by decide)
  · exact red 690 8 14 (by decide)
  · exact red 690 11 12 (by decide)
  · exact red 694 0 2 (by decide)
  · exact red 694 0 4 (by decide)
  · exact red 694 0 8 (by decide)
  · exact red 694 0 12 (by decide)
  · exact red 694 4 6 (by decide)
  · exact red 694 4 8 (by decide)
  · exact red 694 4 12 (by decide)
  · exact red 694 6 8 (by decide)
  · exact red 694 8 12 (by decide)
  · exact red 694 8 14 (by decide)
  · exact red 804 1 6 (by decide)
  · exact red 804 1 10 (by decide)
  · exact red 804 1 12 (by decide)
  · exact red 804 2 5 (by decide)
  · exact red 804 2 6 (by decide)
  · exact red 804 2 9 (by decide)
  · exact red 804 2 10 (by decide)
  · exact red 804 2 12 (by decide)
  · exact red 804 2 14 (by decide)
  · exact red 804 5 10 (by decide)
  · exact red 804 5 12 (by decide)
  · exact red 804 6 9 (by decide)
  · exact red 804 6 10 (by decide)
  · exact red 804 6 12 (by decide)
  · exact red 804 6 14 (by decide)
  · exact red 804 9 12 (by decide)
  · exact red 804 10 12 (by decide)
  · exact red 804 10 14 (by decide)
  · exact red 806 0 2 (by decide)
  · exact red 806 0 6 (by decide)
  · exact red 806 0 10 (by decide)
  · exact red 806 2 6 (by decide)
  · exact red 806 2 9 (by decide)
  · exact red 806 2 10 (by decide)
  · exact red 806 2 12 (by decide)
  · exact red 806 2 14 (by decide)
  · exact red 806 5 10 (by decide)
  · exact red 806 5 12 (by decide)
  · exact red 806 6 9 (by decide)
  · exact red 806 6 10 (by decide)
  · exact red 806 6 12 (by decide)
  · exact red 806 6 14 (by decide)
  · exact red 806 9 12 (by decide)
  · exact red 806 10 12 (by decide)
  · exact red 806 10 14 (by decide)
  · exact red 820 1 10 (by decide)
  · exact red 820 1 12 (by decide)
  · exact red 820 2 4 (by decide)
  · exact red 820 2 6 (by decide)
  · exact red 820 2 9 (by decide)
  · exact red 820 2 10 (by decide)
  · exact red 820 2 12 (by decide)
  · exact red 820 2 14 (by decide)
  · exact red 820 4 6 (by decide)
  · exact red 820 4 10 (by decide)
  · exact red 820 6 9 (by decide)
  · exact red 820 6 10 (by decide)
  · exact red 820 6 12 (by decide)
  · exact red 820 6 14 (by decide)
  · exact red 820 9 12 (by decide)
  · exact red 820 10 12 (by decide)
  · exact red 820 10 14 (by decide)
  · exact red 822 0 2 (by decide)
  · exact red 822 0 6 (by decide)
  · exact red 822 0 10 (by decide)
  · exact red 822 2 4 (by decide)
  · exact red 822 2 6 (by decide)
  · exact red 822 2 10 (by decide)
  · exact red 822 2 12 (by decide)
  · exact red 822 4 6 (by decide)
  · exact red 822 4 10 (by decide)
  · exact red 822 6 10 (by decide)
  · exact red 822 6 12 (by decide)
  · exact red 822 10 12 (by decide)
  · exact red 914 0 4 (by decide)
  · exact red 914 0 7 (by decide)
  · exact red 914 0 8 (by decide)
  · exact red 914 0 12 (by decide)
  · exact red 914 0 14 (by decide)
  · exact red 914 3 4 (by decide)
  · exact red 914 3 8 (by decide)
  · exact red 914 3 12 (by decide)
  · exact red 914 4 8 (by decide)
  · exact red 914 4 12 (by decide)
  · exact red 914 4 14 (by decide)
  · exact red 914 7 8 (by decide)
  · exact red 914 7 12 (by decide)
  · exact red 914 8 10 (by decide)
  · exact red 914 8 12 (by decide)
  · exact red 914 8 14 (by decide)
  · exact red 918 0 2 (by decide)
  · exact red 918 0 4 (by decide)
  · exact red 918 0 8 (by decide)
  · exact red 918 0 12 (by decide)
  · exact red 918 0 14 (by decide)
  · exact red 918 4 8 (by decide)
  · exact red 918 4 12 (by decide)
  · exact red 918 8 10 (by decide)
  · exact red 918 8 12 (by decide)
  · exact red 932 1 6 (by decide)
  · exact red 932 1 12 (by decide)
  · exact red 932 2 5 (by decide)
  · exact red 932 2 6 (by decide)
  · exact red 932 2 8 (by decide)
  · exact red 932 2 10 (by decide)
  · exact red 932 2 12 (by decide)
  · exact red 932 2 14 (by decide)
  · exact red 932 5 12 (by decide)
  · exact red 932 6 8 (by decide)
  · exact red 932 6 10 (by decide)
  · exact red 932 6 12 (by decide)
  · exact red 932 6 14 (by decide)
  · exact red 932 8 10 (by decide)
  · exact red 932 10 12 (by decide)
  · exact red 934 0 2 (by decide)
  · exact red 934 0 6 (by decide)
  · exact red 934 0 10 (by decide)
  · exact red 934 2 6 (by decide)
  · exact red 934 2 8 (by decide)
  · exact red 934 2 10 (by decide)
  · exact red 934 2 12 (by decide)
  · exact red 934 6 8 (by decide)
  · exact red 934 6 10 (by decide)
  · exact red 934 6 12 (by decide)
  · exact red 934 8 10 (by decide)
  · exact red 934 10 12 (by decide)
  · exact red 946 0 4 (by decide)
  · exact red 946 0 8 (by decide)
  · exact red 946 0 12 (by decide)
  · exact red 946 0 14 (by decide)
  · exact red 946 4 6 (by decide)
  · exact red 946 4 8 (by decide)
  · exact red 946 4 12 (by decide)
  · exact red 946 4 14 (by decide)
  · exact red 946 8 10 (by decide)
  · exact red 946 8 12 (by decide)
  · exact red 948 1 6 (by decide)
  · exact red 948 2 4 (by decide)
  · exact red 948 2 6 (by decide)
  · exact red 948 2 8 (by decide)
  · exact red 948 2 10 (by decide)
  · exact red 948 2 12 (by decide)
  · exact red 948 4 6 (by decide)
  · exact red 948 4 10 (by decide)
  · exact red 948 6 10 (by decide)
  · exact red 948 6 12 (by decide)
  · exact red 948 8 10 (by decide)
  · exact red 948 10 12 (by decide)
  · exact red 1188 1 2 (by decide)
  · exact red 1188 1 6 (by decide)
  · exact red 1188 1 8 (by decide)
  · exact red 1188 1 13 (by decide)
  · exact red 1188 2 5 (by decide)
  · exact red 1188 2 11 (by decide)
  · exact red 1188 5 6 (by decide)
  · exact red 1188 5 8 (by decide)
  · exact red 1188 5 13 (by decide)
  · exact red 1188 6 11 (by decide)
  · exact red 1188 11 13 (by decide)
  · exact red 1190 0 2 (by decide)
  · exact red 1190 2 5 (by decide)
  · exact red 1190 2 11 (by decide)
  · exact red 1190 5 6 (by decide)
  · exact red 1190 5 8 (by decide)
  · exact red 1190 5 13 (by decide)
  · exact red 1190 6 11 (by decide)
  · exact red 1190 8 11 (by decide)
  · exact red 1190 11 13 (by decide)
  · exact red 1204 1 2 (by decide)
  · exact red 1204 1 4 (by decide)
  · exact red 1204 1 6 (by decide)
  · exact red 1204 1 8 (by decide)
  · exact red 1204 1 13 (by decide)
  · exact red 1204 2 11 (by decide)
  · exact red 1204 4 6 (by decide)
  · exact red 1204 6 11 (by decide)
  · exact red 1204 11 13 (by decide)
  · exact red 1206 0 2 (by decide)
  · exact red 1206 0 6 (by decide)
  · exact red 1206 0 13 (by decide)
  · exact red 1206 2 4 (by decide)
  · exact red 1206 2 6 (by decide)
  · exact red 1206 2 8 (by decide)
  · exact red 1206 2 11 (by decide)
  · exact red 1206 2 13 (by decide)
  · exact red 1206 4 6 (by decide)
  · exact red 1206 4 13 (by decide)
  · exact red 1206 6 8 (by decide)
  · exact red 1206 6 11 (by decide)
  · exact red 1206 6 13 (by decide)
  · exact red 1206 8 13 (by decide)
  · exact red 1206 11 13 (by decide)
  · exact red 1300 1 2 (by decide)
  · exact red 1300 1 4 (by decide)
  · exact red 1300 1 10 (by decide)
  · exact red 1300 1 13 (by decide)
  · exact red 1300 2 7 (by decide)
  · exact red 1300 2 9 (by decide)
  · exact red 1300 4 9 (by decide)
  · exact red 1300 7 10 (by decide)
  · exact red 1300 7 13 (by decide)
  · exact red 1300 9 10 (by decide)
  · exact red 1300 9 13 (by decide)
  · exact red 1302 0 2 (by decide)
  · exact red 1302 0 9 (by decide)
  · exact red 1302 2 7 (by decide)
  · exact red 1302 2 9 (by decide)
  · exact red 1302 4 9 (by decide)
  · exact red 1302 7 10 (by decide)
  · exact red 1302 7 13 (by decide)
  · exact red 1302 9 10 (by decide)
  · exact red 1302 9 13 (by decide)
  · exact red 1314 0 5 (by decide)
  · exact red 1314 0 9 (by decide)
  · exact red 1314 3 6 (by decide)
  · exact red 1314 3 10 (by decide)
  · exact red 1314 3 13 (by decide)
  · exact red 1314 5 6 (by decide)
  · exact red 1314 5 10 (by decide)
  · exact red 1314 5 13 (by decide)
  · exact red 1314 6 9 (by decide)
  · exact red 1314 9 10 (by decide)
  · exact red 1314 9 13 (by decide)
  · exact red 1318 0 2 (by decide)
  · exact red 1318 0 5 (by decide)
  · exact red 1318 0 6 (by decide)
  · exact red 1318 0 9 (by decide)
  · exact red 1318 0 10 (by decide)
  · exact red 1318 0 13 (by decide)
  · exact red 1318 2 5 (by decide)
  · exact red 1318 2 9 (by decide)
  · exact red 1318 5 6 (by decide)
  · exact red 1318 5 10 (by decide)
  · exact red 1318 5 13 (by decide)
  · exact red 1318 6 9 (by decide)
  · exact red 1318 6 10 (by decide)
  · exact red 1318 6 13 (by decide)
  · exact red 1318 9 10 (by decide)
  · exact red 1318 9 13 (by decide)
  · exact red 1318 10 13 (by decide)
  · exact red 1330 0 9 (by decide)
  · exact red 1330 3 6 (by decide)
  · exact red 1330 3 10 (by decide)
  · exact red 1330 3 13 (by decide)
  · exact red 1330 4 6 (by decide)
  · exact red 1330 4 9 (by decide)
  · exact red 1330 6 9 (by decide)
  · exact red 1330 9 10 (by decide)
  · exact red 1330 9 13 (by decide)
  · exact red 1332 1 2 (by decide)
  · exact red 1332 1 4 (by decide)
  · exact red 1332 1 6 (by decide)
  · exact red 1332 1 10 (by decide)
  · exact red 1332 1 13 (by decide)
  · exact red 1332 2 4 (by decide)
  · exact red 1332 2 9 (by decide)
  · exact red 1332 2 13 (by decide)
  · exact red 1332 4 6 (by decide)
  · exact red 1332 4 9 (by decide)
  · exact red 1332 4 10 (by decide)
  · exact red 1332 4 13 (by decide)
  · exact red 1332 6 9 (by decide)
  · exact red 1332 9 10 (by decide)
  · exact red 1332 9 13 (by decide)
  · exact red 1332 10 13 (by decide)
  · exact red 1334 0 10 (by decide)
  · exact red 1334 0 13 (by decide)
  · exact red 1334 4 10 (by decide)
  · exact red 1334 4 13 (by decide)
  · exact red 1334 10 13 (by decide)
  · exact red 1428 1 2 (by decide)
  · exact red 1428 1 4 (by decide)
  · exact red 1428 1 8 (by decide)
  · exact red 1428 1 10 (by decide)
  · exact red 1428 1 13 (by decide)
  · exact red 1428 2 7 (by decide)
  · exact red 1428 4 7 (by decide)
  · exact red 1428 7 10 (by decide)
  · exact red 1428 7 13 (by decide)
  · exact red 1428 8 10 (by decide)
  · exact red 1430 0 2 (by decide)
  · exact red 1430 0 10 (by decide)
  · exact red 1430 0 13 (by decide)
  · exact red 1430 2 4 (by decide)
  · exact red 1430 2 7 (by decide)
  · exact red 1430 2 8 (by decide)
  · exact red 1430 2 10 (by decide)
  · exact red 1430 2 13 (by decide)
  · exact red 1430 4 10 (by decide)
  · exact red 1430 4 13 (by decide)
  · exact red 1430 7 10 (by decide)
  · exact red 1430 7 13 (by decide)
  · exact red 1430 8 10 (by decide)
  · exact red 1430 8 13 (by decide)
  · exact red 1430 10 13 (by decide)
  · exact red 1442 0 5 (by decide)
  · exact red 1442 3 6 (by decide)
  · exact red 1442 3 10 (by decide)
  · exact red 1442 3 13 (by decide)
  · exact red 1442 5 6 (by decide)
  · exact red 1442 5 8 (by decide)
  · exact red 1442 5 10 (by decide)
  · exact red 1442 5 13 (by decide)
  · exact red 1442 8 10 (by decide)
  · exact red 1444 1 6 (by decide)
  · exact red 1444 1 8 (by decide)
  · exact red 1444 1 13 (by decide)
  · exact red 1444 2 5 (by decide)
  · exact red 1444 2 8 (by decide)
  · exact red 1444 2 13 (by decide)
  · exact red 1444 5 6 (by decide)
  · exact red 1444 5 8 (by decide)
  · exact red 1444 5 10 (by decide)
  · exact red 1444 5 13 (by decide)
  · exact red 1444 6 8 (by decide)
  · exact red 1444 6 13 (by decide)
  · exact red 1444 8 10 (by decide)
  · exact red 1444 8 13 (by decide)
  · exact red 1446 0 6 (by decide)
  · exact red 1446 0 13 (by decide)
  · exact red 1446 6 8 (by decide)
  · exact red 1446 6 13 (by decide)
  · exact red 1446 8 10 (by decide)
  · exact red 1446 8 13 (by decide)
  · exact red 1458 0 6 (by decide)
  · exact red 1458 0 10 (by decide)
  · exact red 1458 0 13 (by decide)
  · exact red 1458 3 6 (by decide)
  · exact red 1458 3 10 (by decide)
  · exact red 1458 3 13 (by decide)
  · exact red 1458 4 6 (by decide)
  · exact red 1458 4 10 (by decide)
  · exact red 1458 4 13 (by decide)
  · exact red 1458 6 8 (by decide)
  · exact red 1458 6 10 (by decide)
  · exact red 1458 6 13 (by decide)
  · exact red 1458 8 10 (by decide)
  · exact red 1458 8 13 (by decide)
  · exact red 1458 10 13 (by decide)
  · exact red 1460 1 13 (by decide)
  · exact red 1460 2 4 (by decide)
  · exact red 1460 2 8 (by decide)
  · exact red 1460 2 13 (by decide)
  · exact red 1460 4 6 (by decide)
  · exact red 1460 4 13 (by decide)
  · exact red 1460 8 13 (by decide)
  · exact red 1682 0 4 (by decide)
  · exact red 1682 0 7 (by decide)
  · exact red 1682 0 8 (by decide)
  · exact red 1682 0 11 (by decide)
  · exact red 1682 0 12 (by decide)
  · exact red 1682 0 13 (by decide)
  · exact red 1682 3 4 (by decide)
  · exact red 1682 3 8 (by decide)
  · exact red 1682 3 12 (by decide)
  · exact red 1682 4 8 (by decide)
  · exact red 1682 4 11 (by decide)
  · exact red 1682 4 12 (by decide)
  · exact red 1682 4 13 (by decide)
  · exact red 1682 7 8 (by decide)
  · exact red 1682 7 12 (by decide)
  · exact red 1682 8 12 (by decide)
  · exact red 1682 11 12 (by decide)
  · exact red 1682 12 13 (by decide)
  · exact red 1686 0 2 (by decide)
  · exact red 1686 0 4 (by decide)
  · exact red 1686 0 8 (by decide)
  · exact red 1686 0 11 (by decide)
  · exact red 1686 0 12 (by decide)
  · exact red 1686 0 13 (by decide)
  · exact red 1686 4 8 (by decide)
  · exact red 1686 4 11 (by decide)
  · exact red 1686 4 12 (by decide)
  · exact red 1686 7 8 (by decide)
  · exact red 1686 8 12 (by decide)
  · exact red 1686 12 13 (by decide)
  · exact red 1700 1 2 (by decide)
  · exact red 1700 1 6 (by decide)
  · exact red 1700 1 8 (by decide)
  · exact red 1700 1 13 (by decide)
  · exact red 1700 2 5 (by decide)
  · exact red 1700 2 6 (by decide)
  · exact red 1700 2 8 (by decide)
  · exact red 1700 2 13 (by decide)
  · exact red 1700 5 6 (by decide)
  · exact red 1700 5 8 (by decide)
  · exact red 1700 5 13 (by decide)
  · exact red 1700 6 8 (by decide)
  · exact red 1700 6 11 (by decide)
  · exact red 1700 6 13 (by decide)
  · exact red 1700 8 13 (by decide)
  · exact red 1700 11 13 (by decide)
  · exact red 1700 12 13 (by decide)
  · exact red 1702 0 2 (by decide)
  · exact red 1702 0 6 (by decide)
  · exact red 1702 0 13 (by decide)
  · exact red 1702 2 5 (by decide)
  · exact red 1702 2 6 (by decide)
  · exact red 1702 2 8 (by decide)
  · exact red 1702 2 13 (by decide)
  · exact red 1702 5 6 (by decide)
  · exact red 1702 5 8 (by decide)
  · exact red 1702 5 13 (by decide)
  · exact red 1702 6 8 (by decide)
  · exact red 1702 6 13 (by decide)
  · exact red 1702 8 13 (by decide)
  · exact red 1702 12 13 (by decide)
  · exact red 1714 0 4 (by decide)
  · exact red 1714 0 8 (by decide)
  · exact red 1714 0 11 (by decide)
  · exact red 1714 0 12 (by decide)
  · exact red 1714 4 6 (by decide)
  · exact red 1714 4 8 (by decide)
  · exact red 1714 4 11 (by decide)
  · exact red 1714 4 12 (by decide)
  · exact red 1714 8 12 (by decide)
  · exact red 1714 12 13 (by decide)
  · exact red 1716 1 2 (by decide)
  · exact red 1716 1 6 (by decide)
  · exact red 1716 1 8 (by decide)
  · exact red 1716 1 13 (by decide)
  · exact red 1716 2 4 (by decide)
  · exact red 1716 2 6 (by decide)
  · exact red 1716 2 8 (by decide)
  · exact red 1716 2 11 (by decide)
  · exact red 1716 2 13 (by decide)
  · exact red 1716 4 6 (by decide)
  · exact red 1716 4 13 (by decide)
  · exact red 1716 6 8 (by decide)
  · exact red 1716 6 13 (by decide)
  · exact red 1716 8 13 (by decide)
  · exact red 1716 12 13 (by decide)
  · exact red 1812 1 4 (by decide)
  · exact red 1812 1 10 (by decide)
  · exact red 1812 1 13 (by decide)
  · exact red 1812 2 4 (by decide)
  · exact red 1812 2 7 (by decide)
  · exact red 1812 2 9 (by decide)
  · exact red 1812 2 10 (by decide)
  · exact red 1812 2 13 (by decide)
  · exact red 1812 4 9 (by decide)
  · exact red 1812 4 10 (by decide)
  · exact red 1812 4 13 (by decide)
  · exact red 1812 7 10 (by decide)
  · exact red 1812 7 13 (by decide)
  · exact red 1812 9 10 (by decide)
  · exact red 1812 9 13 (by decide)
  · exact red 1812 10 13 (by decide)
  · exact red 1812 12 13 (by decide)
  · exact red 1814 0 2 (by decide)
  · exact red 1814 0 4 (by decide)
  · exact red 1814 0 10 (by decide)
  · exact red 1814 0 13 (by decide)
  · exact red 1814 2 4 (by decide)
  · exact red 1814 2 7 (by decide)
  · exact red 1814 2 9 (by decide)
  · exact red 1814 2 10 (by decide)
  · exact red 1814 2 13 (by decide)
  · exact red 1814 4 9 (by decide)
  · exact red 1814 4 10 (by decide)
  · exact red 1814 4 13 (by decide)
  · exact red 1814 7 10 (by decide)
  · exact red 1814 9 10 (by decide)
  · exact red 1814 9 13 (by decide)
  · exact red 1814 10 13 (by decide)
  · exact red 1814 12 13 (by decide)
  · exact red 1826 0 5 (by decide)
  · exact red 1826 0 6 (by decide)
  · exact red 1826 0 9 (by decide)
  · exact red 1826 0 10 (by decide)
  · exact red 1826 0 13 (by decide)
  · exact red 1826 3 6 (by decide)
  · exact red 1826 3 10 (by decide)
  · exact red 1826 3 13 (by decide)
  · exact red 1826 5 6 (by decide)
  · exact red 1826 5 10 (by decide)
  · exact red 1826 5 13 (by decide)
  · exact red 1826 6 9 (by decide)
  · exact red 1826 6 10 (by decide)
  · exact red 1826 6 13 (by decide)
  · exact red 1826 9 10 (by decide)
  · exact red 1826 9 13 (by decide)
  · exact red 1826 10 13 (by decide)
  · exact red 1826 12 13 (by decide)
  · exact red 1828 2 6 (by decide)
  · exact red 1828 2 10 (by decide)
  · exact red 1828 2 12 (by decide)
  · exact red 1828 6 10 (by decide)
  · exact red 1828 6 12 (by decide)
  · exact red 1828 10 12 (by decide)
  · exact red 1830 0 6 (by decide)
  · exact red 1830 0 10 (by decide)
  · exact red 1830 6 9 (by decide)
  · exact red 1830 6 10 (by decide)
  · exact red 1830 6 12 (by decide)
  · exact red 1830 10 12 (by decide)
  · exact red 1842 0 6 (by decide)
  · exact red 1842 0 9 (by decide)
  · exact red 1842 0 10 (by decide)
  · exact red 1842 0 13 (by decide)
  · exact red 1842 3 6 (by decide)
  · exact red 1842 3 10 (by decide)
  · exact red 1842 4 6 (by decide)
  · exact red 1842 4 10 (by decide)
  · exact red 1842 4 13 (by decide)
  · exact red 1842 6 9 (by decide)
  · exact red 1842 6 10 (by decide)
  · exact red 1842 6 13 (by decide)
  · exact red 1842 9 10 (by decide)
  · exact red 1842 9 13 (by decide)
  · exact red 1842 10 13 (by decide)
  · exact red 1842 12 13 (by decide)
  · exact red 1844 2 4 (by decide)
  · exact red 1844 2 9 (by decide)
  · exact red 1844 2 10 (by decide)
  · exact red 1844 2 12 (by decide)
  · exact red 1844 4 10 (by decide)
  · exact red 1844 4 13 (by decide)
  · exact red 1844 6 12 (by decide)
  · exact red 1844 10 12 (by decide)
  · exact red 1938 0 4 (by decide)
  · exact red 1938 0 8 (by decide)
  · exact red 1938 0 12 (by decide)
  · exact red 1938 3 12 (by decide)
  · exact red 1938 4 8 (by decide)
  · exact red 1938 4 12 (by decide)
  · exact red 1938 8 10 (by decide)
  · exact red 1938 8 12 (by decide)
  · exact red 1938 12 13 (by decide)
  · exact red 1940 1 2 (by decide)
  · exact red 1940 1 4 (by decide)
  · exact red 1940 1 10 (by decide)
  · exact red 1940 1 13 (by decide)
  · exact red 1940 2 4 (by decide)
  · exact red 1940 2 7 (by decide)
  · exact red 1940 2 8 (by decide)
  · exact red 1940 2 10 (by decide)
  · exact red 1940 2 13 (by decide)
  · exact red 1940 4 10 (by decide)
  · exact red 1940 4 13 (by decide)
  · exact red 1940 7 10 (by decide)
  · exact red 1940 8 10 (by decide)
  · exact red 1940 8 13 (by decide)
  · exact red 1940 10 13 (by decide)
  · exact red 1940 12 13 (by decide)
  · exact red 1954 0 5 (by decide)
  · exact red 1954 0 6 (by decide)
  · exact red 1954 0 10 (by decide)
  · exact red 1954 0 13 (by decide)
  · exact red 1954 3 6 (by decide)
  · exact red 1954 3 10 (by decide)
  · exact red 1954 3 13 (by decide)
  · exact red 1954 5 6 (by decide)
  · exact red 1954 5 10 (by decide)
  · exact red 1954 5 13 (by decide)
  · exact red 1954 6 8 (by decide)
  · exact red 1954 6 10 (by decide)
  · exact red 1954 6 13 (by decide)
  · exact red 1954 8 10 (by decide)
  · exact red 1954 10 13 (by decide)
  · exact red 1954 12 13 (by decide)
  · exact red 1956 1 6 (by decide)
  · exact red 1956 2 6 (by decide)
  · exact red 1956 2 8 (by decide)
  · exact red 1956 2 12 (by decide)
  · exact red 1956 6 8 (by decide)
  · exact red 1956 6 12 (by decide)
  · exact red 1956 8 13 (by decide)
  · exact red 1956 10 12 (by decide)
  · exact blue 840 0 4 (by decide)
  · exact blue 840 0 11 (by decide)
  · exact blue 840 2 11 (by decide)
  · exact blue 840 4 11 (by decide)
  · exact blue 840 4 13 (by decide)
  · exact blue 840 6 11 (by decide)
  · exact blue 840 8 11 (by decide)
  · exact blue 840 11 13 (by decide)
  · exact blue 712 0 6 (by decide)
  · exact blue 712 0 9 (by decide)
  · exact blue 712 0 13 (by decide)
  · exact blue 712 2 4 (by decide)
  · exact blue 712 2 9 (by decide)
  · exact blue 712 4 9 (by decide)
  · exact blue 712 4 13 (by decide)
  · exact blue 712 6 9 (by decide)
  · exact blue 712 9 10 (by decide)
  · exact blue 712 9 13 (by decide)
  · exact blue 616 0 7 (by decide)
  · exact blue 616 0 8 (by decide)
  · exact blue 616 2 7 (by decide)
  · exact blue 616 4 7 (by decide)
  · exact blue 616 7 8 (by decide)
  · exact blue 616 7 10 (by decide)
  · exact blue 616 7 13 (by decide)
  · exact blue 872 0 2 (by decide)
  · exact blue 872 2 4 (by decide)
  · exact blue 872 2 8 (by decide)
  · exact blue 872 2 13 (by decide)
  · exact blue 1896 0 2 (by decide)
  · exact blue 1896 0 4 (by decide)
  · exact blue 1896 0 8 (by decide)
  · exact blue 1896 2 4 (by decide)
  · exact blue 1896 2 8 (by decide)
  · exact blue 1768 0 2 (by decide)
  · exact blue 1768 0 14 (by decide)
  · exact blue 1768 2 4 (by decide)
  · exact blue 1768 2 7 (by decide)
  · exact blue 1768 2 9 (by decide)
  · exact blue 1768 2 10 (by decide)
  · exact blue 1000 0 2 (by decide)
  · exact blue 1000 2 4 (by decide)
  · exact blue 1000 2 13 (by decide)
  · exact blue 2016 0 2 (by decide)
  · exact blue 2016 2 4 (by decide)
  · exact blue 600 0 5 (by decide)
  · exact blue 600 0 10 (by decide)
  · exact blue 600 2 5 (by decide)
  · exact blue 600 2 8 (by decide)
  · exact blue 600 5 6 (by decide)
  · exact blue 600 5 8 (by decide)
  · exact blue 600 5 10 (by decide)
  · exact blue 600 5 13 (by decide)
  · exact blue 1880 0 2 (by decide)
  · exact blue 1880 2 5 (by decide)
  · exact blue 1880 2 6 (by decide)
  · exact blue 1880 2 8 (by decide)
  · exact blue 1880 2 11 (by decide)
  · exact blue 1880 2 14 (by decide)
  · exact blue 728 0 2 (by decide)
  · exact blue 728 0 5 (by decide)
  · exact blue 728 0 6 (by decide)
  · exact blue 728 0 9 (by decide)
  · exact blue 728 0 10 (by decide)
  · exact blue 728 0 13 (by decide)
  · exact blue 1752 0 2 (by decide)
  · exact blue 1752 0 6 (by decide)
  · exact blue 1752 0 10 (by decide)
  · exact blue 984 0 2 (by decide)
  · exact blue 984 0 6 (by decide)
  · exact blue 984 0 13 (by decide)
  · exact blue 2000 0 2 (by decide)
  · exact blue 2000 2 6 (by decide)
  · exact blue 888 0 2 (by decide)
  · exact blue 888 2 8 (by decide)
  · exact blue 888 2 13 (by decide)
  · exact blue 1904 0 2 (by decide)
  · exact blue 1904 2 8 (by decide)
  · exact blue 760 0 2 (by decide)
  · exact blue 760 0 10 (by decide)
  · exact blue 760 0 13 (by decide)
  · exact blue 1776 0 2 (by decide)
  · exact blue 1776 2 10 (by decide)
  · exact blue 1776 2 14 (by decide)
  · exact blue 1008 0 2 (by decide)
  · exact blue 588 3 4 (by decide)
  · exact blue 588 3 6 (by decide)
  · exact blue 588 3 8 (by decide)
  · exact blue 588 3 10 (by decide)
  · exact blue 588 3 13 (by decide)
  · exact blue 844 0 6 (by decide)
  · exact blue 844 4 6 (by decide)
  · exact blue 844 6 8 (by decide)
  · exact blue 844 6 13 (by decide)
  · exact blue 1861 0 4 (by decide)
  · exact blue 1861 0 6 (by decide)
  · exact blue 1861 4 6 (by decide)
  · exact blue 1861 4 8 (by decide)
  · exact blue 1861 6 8 (by decide)
  · exact blue 1733 0 6 (by decide)
  · exact blue 1733 3 6 (by decide)
  · exact blue 1733 4 6 (by decide)
  · exact blue 1733 6 9 (by decide)
  · exact blue 1733 6 10 (by decide)
  · exact blue 1733 6 14 (by decide)
  · exact blue 965 0 6 (by decide)
  · exact blue 965 4 6 (by decide)
  · exact blue 965 6 13 (by decide)
  · exact blue 1988 0 4 (by decide)
  · exact blue 1988 0 6 (by decide)
  · exact blue 1988 4 6 (by decide)
  · exact blue 620 0 10 (by decide)
  · exact blue 620 4 10 (by decide)
  · exact blue 620 8 10 (by decide)
  · exact blue 620 10 13 (by decide)
  · exact blue 1636 0 8 (by decide)
  · exact blue 1636 0 10 (by decide)
  · exact blue 1636 4 8 (by decide)
  · exact blue 1636 8 10 (by decide)
  · exact blue 365 0 12 (by decide)
  · exact blue 365 3 12 (by decide)
  · exact blue 365 4 12 (by decide)
  · exact blue 365 7 12 (by decide)
  · exact blue 365 8 12 (by decide)
  · exact blue 365 11 12 (by decide)
  · exact blue 365 12 13 (by decide)
  · exact blue 1380 0 4 (by decide)
  · exact blue 1380 0 7 (by decide)
  · exact blue 1380 0 8 (by decide)
  · exact blue 1380 0 11 (by decide)
  · exact blue 1380 0 12 (by decide)
  · exact blue 1380 0 14 (by decide)
  · exact blue 1380 3 4 (by decide)
  · exact blue 1380 3 7 (by decide)
  · exact blue 1380 3 8 (by decide)
  · exact blue 1380 3 11 (by decide)
  · exact blue 1380 3 12 (by decide)
  · exact blue 1380 3 14 (by decide)
  · exact blue 1380 4 8 (by decide)
  · exact blue 1380 4 11 (by decide)
  · exact blue 1380 4 12 (by decide)
  · exact blue 1380 4 14 (by decide)
  · exact blue 1380 7 8 (by decide)
  · exact blue 1380 7 11 (by decide)
  · exact blue 1380 7 12 (by decide)
  · exact blue 1380 7 14 (by decide)
  · exact blue 1380 8 12 (by decide)
  · exact blue 1380 8 14 (by decide)
  · exact blue 1380 11 12 (by decide)
  · exact blue 1380 11 14 (by decide)
  · exact blue 740 0 4 (by decide)
  · exact blue 740 0 10 (by decide)
  · exact blue 740 0 13 (by decide)
  · exact blue 740 3 9 (by decide)
  · exact blue 740 3 13 (by decide)
  · exact blue 740 4 10 (by decide)
  · exact blue 740 4 13 (by decide)
  · exact blue 740 7 9 (by decide)
  · exact blue 740 7 13 (by decide)
  · exact blue 740 9 13 (by decide)
  · exact blue 740 10 13 (by decide)
  · exact blue 492 0 12 (by decide)
  · exact blue 492 0 13 (by decide)
  · exact blue 492 4 12 (by decide)
  · exact blue 492 12 13 (by decide)
  · exact blue 1565 0 10 (by decide)
  · exact blue 1565 3 10 (by decide)
  · exact blue 1565 5 10 (by decide)
  · exact blue 1565 6 10 (by decide)
  · exact blue 1565 8 10 (by decide)
  · exact blue 1565 8 14 (by decide)
  · exact blue 1565 10 14 (by decide)
  · exact blue 796 0 6 (by decide)
  · exact blue 796 0 13 (by decide)
  · exact blue 796 3 5 (by decide)
  · exact blue 796 3 13 (by decide)
  · exact blue 796 5 11 (by decide)
  · exact blue 796 5 13 (by decide)
  · exact blue 796 6 8 (by decide)
  · exact blue 796 6 13 (by decide)
  · exact blue 796 8 13 (by decide)
  · exact blue 796 11 13 (by decide)
  · exact blue 661 0 5 (by decide)
  · exact blue 661 0 6 (by decide)
  · exact blue 661 0 9 (by decide)
  · exact blue 661 0 10 (by decide)
  · exact blue 661 0 13 (by decide)
  · exact blue 661 5 9 (by decide)
  · exact blue 1684 0 5 (by decide)
  · exact blue 1684 0 6 (by decide)
  · exact blue 1684 0 9 (by decide)
  · exact blue 1684 0 10 (by decide)
  · exact blue 1684 3 5 (by decide)
  · exact blue 1684 3 6 (by decide)
  · exact blue 1684 3 9 (by decide)
  · exact blue 1684 3 10 (by decide)
  · exact blue 1684 5 9 (by decide)
  · exact blue 1684 5 10 (by decide)
  · exact blue 1684 5 14 (by decide)
  · exact blue 1684 6 9 (by decide)
  · exact blue 1684 6 10 (by decide)
  · exact blue 1684 6 14 (by decide)
  · exact blue 1684 9 14 (by decide)
  · exact blue 916 0 5 (by decide)
  · exact blue 916 0 6 (by decide)
  · exact blue 916 0 9 (by decide)
  · exact blue 916 0 13 (by decide)
  · exact blue 916 3 5 (by decide)
  · exact blue 916 3 6 (by decide)
  · exact blue 916 3 9 (by decide)
  · exact blue 916 3 13 (by decide)
  · exact blue 916 5 9 (by decide)
  · exact blue 916 5 11 (by decide)
  · exact blue 916 5 13 (by decide)
  · exact blue 916 6 9 (by decide)
  · exact blue 916 6 13 (by decide)
  · exact blue 916 9 11 (by decide)
  · exact blue 916 9 13 (by decide)
  · exact blue 573 0 10 (by decide)
  · exact blue 573 8 10 (by decide)
  · exact blue 573 10 13 (by decide)
  · exact blue 1596 0 10 (by decide)
  · exact blue 1596 8 10 (by decide)
  · exact blue 380 0 12 (by decide)
  · exact blue 380 5 12 (by decide)
  · exact blue 380 8 12 (by decide)
  · exact blue 380 12 13 (by decide)
  · exact blue 692 0 5 (by decide)
  · exact blue 692 0 9 (by decide)
  · exact blue 692 0 10 (by decide)
  · exact blue 692 0 13 (by decide)
  · exact blue 692 3 5 (by decide)
  · exact blue 692 3 9 (by decide)
  · exact blue 692 3 10 (by decide)
  · exact blue 692 3 13 (by decide)
  · exact blue 692 5 7 (by decide)
  · exact blue 692 5 9 (by decide)
  · exact blue 692 5 10 (by decide)
  · exact blue 692 5 13 (by decide)
  · exact blue 692 7 9 (by decide)
  · exact blue 692 7 13 (by decide)
  · exact blue 692 9 13 (by decide)
  · exact blue 692 10 13 (by decide)
  · exact blue 586 1 2 (by decide)
  · exact blue 586 1 4 (by decide)
  · exact blue 586 1 6 (by decide)
  · exact blue 586 1 8 (by decide)
  · exact blue 586 1 10 (by decide)
  · exact blue 586 1 13 (by decide)
  · exact blue 586 4 10 (by decide)
  · exact blue 586 6 8 (by decide)
  · exact blue 1859 1 6 (by decide)
  · exact blue 1859 2 6 (by decide)
  · exact blue 1859 4 6 (by decide)
  · exact blue 1859 6 8 (by decide)
  · exact blue 1859 6 11 (by decide)
  · exact blue 1859 6 14 (by decide)
  · exact blue 714 1 4 (by decide)
  · exact blue 714 2 4 (by decide)
  · exact blue 714 4 6 (by decide)
  · exact blue 714 4 9 (by decide)
  · exact blue 714 4 10 (by decide)
  · exact blue 714 4 13 (by decide)
  · exact blue 1731 2 4 (by decide)
  · exact blue 1731 4 6 (by decide)
  · exact blue 1731 4 10 (by decide)
  · exact blue 963 2 4 (by decide)
  · exact blue 963 4 6 (by decide)
  · exact blue 963 4 13 (by decide)
  · exact blue 1986 2 6 (by decide)
  · exact blue 1986 4 6 (by decide)
  · exact blue 1986 6 14 (by decide)
  · exact blue 1579 1 10 (by decide)
  · exact blue 1579 2 10 (by decide)
  · exact blue 1579 4 10 (by decide)
  · exact blue 1579 7 10 (by decide)
  · exact blue 1579 8 10 (by decide)
  · exact blue 1579 10 14 (by decide)
  · exact blue 803 1 7 (by decide)
  · exact blue 803 1 11 (by decide)
  · exact blue 803 1 13 (by decide)
  · exact blue 803 2 4 (by decide)
  · exact blue 803 2 7 (by decide)
  · exact blue 803 2 8 (by decide)
  · exact blue 803 2 13 (by decide)
  · exact blue 803 4 8 (by decide)
  · exact blue 803 4 13 (by decide)
  · exact blue 803 7 13 (by decide)
  · exact blue 803 8 13 (by decide)
  · exact blue 803 11 13 (by decide)
  · exact blue 682 1 4 (by decide)
  · exact blue 682 1 9 (by decide)
  · exact blue 682 2 4 (by decide)
  · exact blue 682 2 10 (by decide)
  · exact blue 682 4 9 (by decide)
  · exact blue 682 4 10 (by decide)
  · exact blue 682 4 13 (by decide)
  · exact blue 682 10 13 (by decide)
  · exact blue 1698 1 4 (by decide)
  · exact blue 1698 1 7 (by decide)
  · exact blue 1698 1 9 (by decide)
  · exact blue 1698 1 10 (by decide)
  · exact blue 1698 1 14 (by decide)
  · exact blue 1698 2 4 (by decide)
  · exact blue 1698 2 7 (by decide)
  · exact blue 1698 2 9 (by decide)
  · exact blue 1698 2 10 (by decide)
  · exact blue 1698 4 9 (by decide)
  · exact blue 1698 4 10 (by decide)
  · exact blue 1698 7 9 (by decide)
  · exact blue 1698 7 10 (by decide)
  · exact blue 1698 9 14 (by decide)
  · exact blue 930 1 4 (by decide)
  · exact blue 930 1 7 (by decide)
  · exact blue 930 1 9 (by decide)
  · exact blue 930 1 11 (by decide)
  · exact blue 930 1 13 (by decide)
  · exact blue 930 2 4 (by decide)
  · exact blue 930 2 7 (by decide)
  · exact blue 930 2 9 (by decide)
  · exact blue 930 2 13 (by decide)
  · exact blue 930 4 9 (by decide)
  · exact blue 930 4 13 (by decide)
  · exact blue 930 7 9 (by decide)
  · exact blue 930 7 13 (by decide)
  · exact blue 930 9 11 (by decide)
  · exact blue 930 9 13 (by decide)
  · exact blue 602 1 8 (by decide)
  · exact blue 602 2 8 (by decide)
  · exact blue 602 5 8 (by decide)
  · exact blue 602 6 8 (by decide)
  · exact blue 602 8 10 (by decide)
  · exact blue 602 8 13 (by decide)
  · exact blue 1563 2 8 (by decide)
  · exact blue 1563 5 8 (by decide)
  · exact blue 1563 6 8 (by decide)
  · exact blue 1563 8 10 (by decide)
  · exact blue 850 1 5 (by decide)
  · exact blue 850 1 8 (by decide)
  · exact blue 850 2 6 (by decide)
  · exact blue 850 2 8 (by decide)
  · exact blue 850 2 13 (by decide)
  · exact blue 850 5 8 (by decide)
  · exact blue 850 6 8 (by decide)
  · exact blue 850 6 13 (by decide)
  · exact blue 850 8 13 (by decide)
  · exact blue 1810 1 5 (by decide)
  · exact blue 1810 1 6 (by decide)
  · exact blue 1810 1 8 (by decide)
  · exact blue 1810 1 11 (by decide)
  · exact blue 1810 1 14 (by decide)
  · exact blue 1810 2 5 (by decide)
  · exact blue 1810 2 6 (by decide)
  · exact blue 1810 2 8 (by decide)
  · exact blue 1810 2 11 (by decide)
  · exact blue 1810 2 14 (by decide)
  · exact blue 1810 5 8 (by decide)
  · exact blue 1810 5 11 (by decide)
  · exact blue 1810 5 14 (by decide)
  · exact blue 1810 6 8 (by decide)
  · exact blue 1810 6 11 (by decide)
  · exact blue 219 6 12 (by decide)
  · exact blue 219 10 12 (by decide)
  · exact blue 219 12 13 (by decide)
  · exact blue 1170 1 5 (by decide)
  · exact blue 1170 1 9 (by decide)
  · exact blue 1170 1 12 (by decide)
  · exact blue 1170 2 6 (by decide)
  · exact blue 1170 2 10 (by decide)
  · exact blue 1170 2 12 (by decide)
  · exact blue 1170 5 9 (by decide)
  · exact blue 1170 5 12 (by decide)
  · exact blue 1170 6 10 (by decide)
  · exact blue 1170 6 12 (by decide)
  · exact blue 1170 9 12 (by decide)
  · exact blue 1170 10 12 (by decide)
  · exact blue 474 6 12 (by decide)
  · exact blue 474 12 13 (by decide)
  · exact blue 1426 1 5 (by decide)
  · exact blue 1426 1 6 (by decide)
  · exact blue 1426 1 9 (by decide)
  · exact blue 1426 1 11 (by decide)
  · exact blue 1426 1 12 (by decide)
  · exact blue 1426 1 14 (by decide)
  · exact blue 1426 2 5 (by decide)
  · exact blue 1426 2 6 (by decide)
  · exact blue 1426 2 9 (by decide)
  · exact blue 1426 2 12 (by decide)
  · exact blue 1426 2 14 (by decide)
  · exact blue 1426 5 9 (by decide)
  · exact blue 1426 5 11 (by decide)
  · exact blue 1426 5 12 (by decide)
  · exact blue 1426 5 14 (by decide)
  · exact blue 1426 6 9 (by decide)
  · exact blue 1426 6 12 (by decide)
  · exact blue 1426 6 14 (by decide)
  · exact blue 1426 9 11 (by decide)
  · exact blue 1426 9 12 (by decide)
  · exact blue 1426 9 14 (by decide)
  · exact blue 571 8 10 (by decide)
  · exact blue 571 8 13 (by decide)
  · exact blue 1594 2 10 (by decide)
  · exact blue 1594 8 10 (by decide)
  · exact blue 818 1 5 (by decide)
  · exact blue 818 1 7 (by decide)
  · exact blue 818 1 8 (by decide)
  · exact blue 818 1 11 (by decide)
  · exact blue 818 1 13 (by decide)
  · exact blue 818 2 5 (by decide)
  · exact blue 818 2 8 (by decide)
  · exact blue 818 2 13 (by decide)
  · exact blue 818 5 7 (by decide)
  · exact blue 818 5 8 (by decide)
  · exact blue 818 5 11 (by decide)
  · exact blue 818 5 13 (by decide)
  · exact blue 818 8 13 (by decide)
  · exact blue 818 11 13 (by decide)
  · exact blue 1202 1 5 (by decide)
  · exact blue 1202 1 7 (by decide)
  · exact blue 1202 1 9 (by decide)
  · exact blue 1202 1 10 (by decide)
  · exact blue 1202 1 12 (by decide)
  · exact blue 1202 1 14 (by decide)
  · exact blue 1202 2 5 (by decide)
  · exact blue 1202 2 9 (by decide)
  · exact blue 1202 2 10 (by decide)
  · exact blue 1202 2 12 (by decide)
  · exact blue 1202 2 14 (by decide)
  · exact blue 1202 5 7 (by decide)
  · exact blue 1202 5 9 (by decide)
  · exact blue 1202 5 10 (by decide)
  · exact blue 1202 5 12 (by decide)
  · exact blue 1202 5 14 (by decide)
  · exact blue 1202 7 9 (by decide)
  · exact blue 1202 9 12 (by decide)
  · exact blue 1202 9 14 (by decide)
  · exact blue 1202 10 12 (by decide)
  · exact blue 1202 10 14 (by decide)
  · exact blue 498 12 13 (by decide)
  · exact blue 839 4 6 (by decide)
  · exact blue 839 6 8 (by decide)
  · exact blue 839 6 13 (by decide)
  · exact blue 1862 4 6 (by decide)
  · exact blue 1862 4 8 (by decide)
  · exact blue 1862 6 8 (by decide)
  · exact blue 711 4 6 (by decide)
  · exact blue 711 4 13 (by decide)
  · exact blue 1734 4 6 (by decide)
  · exact blue 1734 6 10 (by decide)
  · exact blue 966 4 6 (by decide)
  · exact blue 559 4 10 (by decide)
  · exact blue 559 8 10 (by decide)
  · exact blue 559 10 13 (by decide)
  · exact blue 1582 8 10 (by decide)
  · exact blue 366 4 12 (by decide)
  · exact blue 366 4 13 (by decide)
  · exact blue 366 8 12 (by decide)
  · exact blue 366 12 13 (by decide)
  · exact blue 678 1 3 (by decide)
  · exact blue 678 1 4 (by decide)
  · exact blue 678 1 7 (by decide)
  · exact blue 678 1 9 (by decide)
  · exact blue 678 1 10 (by decide)
  · exact blue 678 1 13 (by decide)
  · exact blue 678 3 9 (by decide)
  · exact blue 678 4 9 (by decide)
  · exact blue 678 4 10 (by decide)
  · exact blue 678 4 13 (by decide)
  · exact blue 678 7 9 (by decide)
  · exact blue 678 7 10 (by decide)
  · exact blue 678 7 13 (by decide)
  · exact blue 678 9 13 (by decide)
  · exact blue 678 10 13 (by decide)
  · exact blue 486 12 13 (by decide)
  · exact blue 1566 6 10 (by decide)
  · exact blue 1566 8 10 (by decide)
  · exact blue 790 1 3 (by decide)
  · exact blue 790 1 5 (by decide)
  · exact blue 790 1 6 (by decide)
  · exact blue 790 1 8 (by decide)
  · exact blue 790 1 11 (by decide)
  · exact blue 790 1 13 (by decide)
  · exact blue 790 3 5 (by decide)
  · exact blue 790 3 13 (by decide)
  · exact blue 790 5 8 (by decide)
  · exact blue 790 5 11 (by decide)
  · exact blue 790 5 13 (by decide)
  · exact blue 790 6 8 (by decide)
  · exact blue 790 6 13 (by decide)
  · exact blue 790 8 13 (by decide)
  · exact blue 790 11 13 (by decide)
  · exact blue 1174 1 3 (by decide)
  · exact blue 1174 1 5 (by decide)
  · exact blue 1174 1 6 (by decide)
  · exact blue 1174 1 10 (by decide)
  · exact blue 1174 1 12 (by decide)
  · exact blue 1174 1 14 (by decide)
  · exact blue 1174 3 5 (by decide)
  · exact blue 1174 3 9 (by decide)
  · exact blue 1174 5 9 (by decide)
  · exact blue 1174 5 10 (by decide)
  · exact blue 1174 5 12 (by decide)
  · exact blue 1174 5 14 (by decide)
  · exact blue 1174 6 9 (by decide)
  · exact blue 1174 6 10 (by decide)
  · exact blue 1174 6 12 (by decide)
  · exact blue 1174 6 14 (by decide)
  · exact blue 1174 9 12 (by decide)
  · exact blue 1174 9 14 (by decide)
  · exact blue 1174 10 12 (by decide)
  · exact blue 1174 10 14 (by decide)
  · exact blue 470 12 13 (by decide)
  · exact blue 574 8 10 (by decide)
  · exact blue 374 12 13 (by decide)
  · exact blue 246 12 13 (by decide)
  · exact fun y => cell 585 1608 [14] (by decide +kernel) y off1608
  · exact fun y => cell 585 840 [11] (by decide +kernel) y off840
  · exact fun y => cell 585 712 [9] (by decide +kernel) y off712
  · exact fun y => cell 585 616 [7] (by decide +kernel) y off616
  · exact fun y => cell 585 1768 [9,14,7] (by decide +kernel) y off1768
  · exact fun y => cell 585 600 [5] (by decide +kernel) y off600
  · exact fun y => cell 585 1880 [11,5,14] (by decide +kernel) y off1880
  · exact fun y => cell 585 728 [9,5] (by decide +kernel) y off728
  · exact fun y => cell 585 588 [3] (by decide +kernel) y off588
  · exact fun y => cell 585 1733 [9,3,14] (by decide +kernel) y off1733
  · exact fun y => cell 585 740 [9,3,7] (by decide +kernel) y off740
  · exact fun y => cell 585 1565 [3,5,14] (by decide +kernel) y off1565
  · exact fun y => cell 585 796 [11,3,5] (by decide +kernel) y off796
  · exact fun y => cell 585 692 [9,3,5,7] (by decide +kernel) y off692
  · exact fun y => cell 585 586 [1] (by decide +kernel) y off586
  · exact fun y => cell 585 1859 [1,11,14] (by decide +kernel) y off1859
  · exact fun y => cell 585 714 [1,9] (by decide +kernel) y off714
  · exact fun y => cell 585 1579 [1,14,7] (by decide +kernel) y off1579
  · exact fun y => cell 585 803 [1,11,7] (by decide +kernel) y off803
  · exact fun y => cell 585 602 [1,5] (by decide +kernel) y off602
  · exact fun y => cell 658 712 [0,4] (by decide +kernel) y off712
  · exact fun y => cell 658 600 [0,8] (by decide +kernel) y off600
  · exact fun y => cell 658 728 [0] (by decide +kernel) y off728
  · exact fun y => cell 658 1752 [0,14] (by decide +kernel) y off1752
  · exact fun y => cell 658 740 [0,3,4,7] (by decide +kernel) y off740
  · exact fun y => cell 658 796 [0,8,3,11] (by decide +kernel) y off796
  · exact fun y => cell 658 661 [0,3] (by decide +kernel) y off661
  · exact fun y => cell 658 1684 [0,3,14] (by decide +kernel) y off1684
  · exact fun y => cell 658 916 [0,11,3] (by decide +kernel) y off916
  · exact fun y => cell 658 692 [0,3,7] (by decide +kernel) y off692
  · exact fun y => cell 658 586 [8,4] (by decide +kernel) y off586
  · exact fun y => cell 658 714 [4] (by decide +kernel) y off714
  · exact fun y => cell 658 1731 [4,14] (by decide +kernel) y off1731
  · exact fun y => cell 658 803 [8,11,4,7] (by decide +kernel) y off803
  · exact fun y => cell 658 682 [4,7] (by decide +kernel) y off682
  · exact fun y => cell 658 1698 [4,14,7] (by decide +kernel) y off1698
  · exact fun y => cell 658 930 [11,4,7] (by decide +kernel) y off930
  · exact fun y => cell 658 602 [8] (by decide +kernel) y off602
  · exact fun y => cell 658 850 [8,11] (by decide +kernel) y off850
  · exact fun y => cell 658 1810 [8,11,14] (by decide +kernel) y off1810
  · exact fun y => cell 658 219 [12] (by decide +kernel) y off219
  · exact fun y => cell 658 1170 [12,14] (by decide +kernel) y off1170
  · exact fun y => cell 658 1426 [11,12,14] (by decide +kernel) y off1426
  · exact fun y => cell 658 818 [8,11,7] (by decide +kernel) y off818
  · exact fun y => cell 658 1202 [12,14,7] (by decide +kernel) y off1202
  · exact fun y => cell 658 678 [3,4,7] (by decide +kernel) y off678
  · exact fun y => cell 658 790 [8,11,3] (by decide +kernel) y off790
  · exact fun y => cell 658 1174 [3,12,14] (by decide +kernel) y off1174
  · exact fun y => cell 662 712 [0,2,4] (by decide +kernel) y off712
  · exact fun y => cell 662 600 [0,8,2] (by decide +kernel) y off600
  · exact fun y => cell 662 740 [0,4,7] (by decide +kernel) y off740
  · exact fun y => cell 662 661 [0] (by decide +kernel) y off661
  · exact fun y => cell 662 1684 [0,14] (by decide +kernel) y off1684
  · exact fun y => cell 662 916 [0,11] (by decide +kernel) y off916
  · exact fun y => cell 662 692 [0,7] (by decide +kernel) y off692
  · exact fun y => cell 662 586 [8,2,4] (by decide +kernel) y off586
  · exact fun y => cell 662 714 [2,4] (by decide +kernel) y off714
  · exact fun y => cell 662 803 [2,4,7,8,11] (by decide +kernel) y off803
  · exact fun y => cell 662 930 [2,11,4,7] (by decide +kernel) y off930
  · exact fun y => cell 662 602 [8,2] (by decide +kernel) y off602
  · exact fun y => cell 662 1170 [2,12,14] (by decide +kernel) y off1170
  · exact fun y => cell 662 818 [8,2,11,7] (by decide +kernel) y off818
  · exact fun y => cell 662 1202 [2,12,14,7] (by decide +kernel) y off1202
  · exact fun y => cell 662 711 [4] (by decide +kernel) y off711
  · exact fun y => cell 662 1734 [4,14] (by decide +kernel) y off1734
  · exact fun y => cell 662 678 [4,7] (by decide +kernel) y off678
  · exact fun y => cell 662 543 [8] (by decide +kernel) y off543
  · exact fun y => cell 662 1566 [8,14] (by decide +kernel) y off1566
  · exact fun y => cell 662 790 [8,11] (by decide +kernel) y off790
  · exact fun y => cell 662 222 [12] (by decide +kernel) y off222
  · exact fun y => cell 662 1174 [12,14] (by decide +kernel) y off1174
  · exact fun y => cell 690 712 [0,4,6] (by decide +kernel) y off712
  · exact fun y => cell 690 760 [0] (by decide +kernel) y off760
  · exact fun y => cell 690 1776 [0,14] (by decide +kernel) y off1776
  · exact fun y => cell 690 740 [0,3,4] (by decide +kernel) y off740
  · exact fun y => cell 690 796 [0,3,6,8,11] (by decide +kernel) y off796
  · exact fun y => cell 690 1684 [0,3,6,14] (by decide +kernel) y off1684
  · exact fun y => cell 690 916 [0,11,3,6] (by decide +kernel) y off916
  · exact fun y => cell 690 692 [0,3] (by decide +kernel) y off692
  · exact fun y => cell 690 586 [8,4,6] (by decide +kernel) y off586
  · exact fun y => cell 690 803 [8,11,4] (by decide +kernel) y off803
  · exact fun y => cell 690 682 [4] (by decide +kernel) y off682
  · exact fun y => cell 690 1698 [4,14] (by decide +kernel) y off1698
  · exact fun y => cell 690 930 [11,4] (by decide +kernel) y off930
  · exact fun y => cell 690 602 [8,6] (by decide +kernel) y off602
  · exact fun y => cell 690 1810 [8,11,6,14] (by decide +kernel) y off1810
  · exact fun y => cell 690 1170 [12,6,14] (by decide +kernel) y off1170
  · exact fun y => cell 690 1426 [11,12,6,14] (by decide +kernel) y off1426
  · exact fun y => cell 690 571 [8] (by decide +kernel) y off571
  · exact fun y => cell 690 818 [8,11] (by decide +kernel) y off818
  · exact fun y => cell 690 250 [12] (by decide +kernel) y off250
  · exact fun y => cell 690 1202 [12,14] (by decide +kernel) y off1202
  · exact fun y => cell 690 678 [3,4] (by decide +kernel) y off678
  · exact fun y => cell 690 790 [8,11,3,6] (by decide +kernel) y off790
  · exact fun y => cell 694 600 [0,8,2,6] (by decide +kernel) y off600
  · exact fun y => cell 694 620 [0,8,4] (by decide +kernel) y off620
  · exact fun y => cell 694 740 [0,4] (by decide +kernel) y off740
  · exact fun y => cell 694 796 [0,8,11,6] (by decide +kernel) y off796
  · exact fun y => cell 694 661 [0,6] (by decide +kernel) y off661
  · exact fun y => cell 694 1684 [0,6,14] (by decide +kernel) y off1684
  · exact fun y => cell 694 916 [0,11,6] (by decide +kernel) y off916
  · exact fun y => cell 694 573 [0,8] (by decide +kernel) y off573
  · exact fun y => cell 694 692 [0] (by decide +kernel) y off692
  · exact fun y => cell 694 586 [8,2,4,6] (by decide +kernel) y off586
  · exact fun y => cell 694 803 [8,2,11,4] (by decide +kernel) y off803
  · exact fun y => cell 694 682 [2,4] (by decide +kernel) y off682
  · exact fun y => cell 694 1698 [2,4,14] (by decide +kernel) y off1698
  · exact fun y => cell 694 930 [2,11,4] (by decide +kernel) y off930
  · exact fun y => cell 694 818 [8,2,11] (by decide +kernel) y off818
  · exact fun y => cell 694 1202 [2,12,14] (by decide +kernel) y off1202
  · exact fun y => cell 694 559 [8,4] (by decide +kernel) y off559
  · exact fun y => cell 694 678 [4] (by decide +kernel) y off678
  · exact fun y => cell 694 790 [8,11,6] (by decide +kernel) y off790
  · exact fun y => cell 694 1174 [12,6,14] (by decide +kernel) y off1174
  · exact fun y => cell 694 574 [8] (by decide +kernel) y off574
  · exact fun y => cell 694 246 [12] (by decide +kernel) y off246
  · exact fun y => cell 804 840 [2,6] (by decide +kernel) y off840
  · exact fun y => cell 804 712 [9,2,10,6] (by decide +kernel) y off712
  · exact fun y => cell 804 616 [2,10] (by decide +kernel) y off616
  · exact fun y => cell 804 872 [2] (by decide +kernel) y off872
  · exact fun y => cell 804 600 [2,10,5,6] (by decide +kernel) y off600
  · exact fun y => cell 804 588 [10,6] (by decide +kernel) y off588
  · exact fun y => cell 804 844 [6] (by decide +kernel) y off844
  · exact fun y => cell 804 620 [10] (by decide +kernel) y off620
  · exact fun y => cell 804 365 [12] (by decide +kernel) y off365
  · exact fun y => cell 804 1380 [12,14] (by decide +kernel) y off1380
  · exact fun y => cell 804 740 [9,10] (by decide +kernel) y off740
  · exact fun y => cell 804 796 [5,6] (by decide +kernel) y off796
  · exact fun y => cell 804 916 [9,5,6] (by decide +kernel) y off916
  · exact fun y => cell 804 692 [9,10,5] (by decide +kernel) y off692
  · exact fun y => cell 804 586 [1,2,10,6] (by decide +kernel) y off586
  · exact fun y => cell 804 803 [1,2] (by decide +kernel) y off803
  · exact fun y => cell 804 930 [1,2,9] (by decide +kernel) y off930
  · exact fun y => cell 804 818 [1,2,5] (by decide +kernel) y off818
  · exact fun y => cell 804 678 [1,10,9] (by decide +kernel) y off678
  · exact fun y => cell 804 790 [1,5,6] (by decide +kernel) y off790
  · exact fun y => cell 806 616 [0,2,10] (by decide +kernel) y off616
  · exact fun y => cell 806 620 [0,10] (by decide +kernel) y off620
  · exact fun y => cell 806 1636 [0,10,14] (by decide +kernel) y off1636
  · exact fun y => cell 806 365 [0,12] (by decide +kernel) y off365
  · exact fun y => cell 806 1380 [0,12,14] (by decide +kernel) y off1380
  · exact fun y => cell 806 740 [0,9,10] (by decide +kernel) y off740
  · exact fun y => cell 806 796 [0,5,6] (by decide +kernel) y off796
  · exact fun y => cell 806 916 [0,9,5,6] (by decide +kernel) y off916
  · exact fun y => cell 806 692 [0,9,10,5] (by decide +kernel) y off692
  · exact fun y => cell 806 586 [2,10,6] (by decide +kernel) y off586
  · exact fun y => cell 806 803 [2] (by decide +kernel) y off803
  · exact fun y => cell 806 682 [9,2,10] (by decide +kernel) y off682
  · exact fun y => cell 806 1698 [9,2,10,14] (by decide +kernel) y off1698
  · exact fun y => cell 806 930 [9,2] (by decide +kernel) y off930
  · exact fun y => cell 806 850 [2,5,6] (by decide +kernel) y off850
  · exact fun y => cell 806 1810 [2,5,6,14] (by decide +kernel) y off1810
  · exact fun y => cell 806 818 [2,5] (by decide +kernel) y off818
  · exact fun y => cell 806 839 [6] (by decide +kernel) y off839
  · exact fun y => cell 806 559 [10] (by decide +kernel) y off559
  · exact fun y => cell 806 366 [12] (by decide +kernel) y off366
  · exact fun y => cell 806 678 [9,10] (by decide +kernel) y off678
  · exact fun y => cell 806 790 [5,6] (by decide +kernel) y off790
  · exact fun y => cell 820 840 [2,4,6] (by decide +kernel) y off840
  · exact fun y => cell 820 872 [2,4] (by decide +kernel) y off872
  · exact fun y => cell 820 600 [2,10,6] (by decide +kernel) y off600
  · exact fun y => cell 820 888 [2] (by decide +kernel) y off888
  · exact fun y => cell 820 588 [10,4,6] (by decide +kernel) y off588
  · exact fun y => cell 820 365 [4,12] (by decide +kernel) y off365
  · exact fun y => cell 820 1380 [4,12,14] (by decide +kernel) y off1380
  · exact fun y => cell 820 740 [9,10,4] (by decide +kernel) y off740
  · exact fun y => cell 820 796 [6] (by decide +kernel) y off796
  · exact fun y => cell 820 661 [9,10,6] (by decide +kernel) y off661
  · exact fun y => cell 820 916 [9,6] (by decide +kernel) y off916
  · exact fun y => cell 820 573 [10] (by decide +kernel) y off573
  · exact fun y => cell 820 380 [12] (by decide +kernel) y off380
  · exact fun y => cell 820 692 [9,10] (by decide +kernel) y off692
  · exact fun y => cell 820 803 [1,2,4] (by decide +kernel) y off803
  · exact fun y => cell 820 930 [1,2,4,9] (by decide +kernel) y off930
  · exact fun y => cell 820 850 [1,2,6] (by decide +kernel) y off850
  · exact fun y => cell 820 1810 [1,2,6,14] (by decide +kernel) y off1810
  · exact fun y => cell 820 818 [1,2] (by decide +kernel) y off818
  · exact fun y => cell 820 678 [1,10,4,9] (by decide +kernel) y off678
  · exact fun y => cell 820 790 [1,6] (by decide +kernel) y off790
  · exact fun y => cell 822 600 [0,2,10,6] (by decide +kernel) y off600
  · exact fun y => cell 822 1380 [0,4,12,14] (by decide +kernel) y off1380
  · exact fun y => cell 822 796 [0,6] (by decide +kernel) y off796
  · exact fun y => cell 822 916 [0,9,6] (by decide +kernel) y off916
  · exact fun y => cell 822 692 [0,9,10] (by decide +kernel) y off692
  · exact fun y => cell 822 803 [2,4] (by decide +kernel) y off803
  · exact fun y => cell 822 930 [9,2,4] (by decide +kernel) y off930
  · exact fun y => cell 822 850 [2,6] (by decide +kernel) y off850
  · exact fun y => cell 822 818 [2] (by decide +kernel) y off818
  · exact fun y => cell 822 366 [4,12] (by decide +kernel) y off366
  · exact fun y => cell 822 678 [9,10,4] (by decide +kernel) y off678
  · exact fun y => cell 822 790 [6] (by decide +kernel) y off790
  · exact fun y => cell 822 574 [10] (by decide +kernel) y off574
  · exact fun y => cell 822 374 [12] (by decide +kernel) y off374
  · exact fun y => cell 914 712 [0,10,4] (by decide +kernel) y off712
  · exact fun y => cell 914 600 [0,8,10] (by decide +kernel) y off600
  · exact fun y => cell 914 984 [0] (by decide +kernel) y off984
  · exact fun y => cell 914 2000 [0,14] (by decide +kernel) y off2000
  · exact fun y => cell 914 740 [0,3,4,7,10] (by decide +kernel) y off740
  · exact fun y => cell 914 796 [0,8,3] (by decide +kernel) y off796
  · exact fun y => cell 914 1684 [0,10,3,14] (by decide +kernel) y off1684
  · exact fun y => cell 914 916 [0,3] (by decide +kernel) y off916
  · exact fun y => cell 914 692 [0,10,3,7] (by decide +kernel) y off692
  · exact fun y => cell 914 586 [8,10,4] (by decide +kernel) y off586
  · exact fun y => cell 914 963 [4] (by decide +kernel) y off963
  · exact fun y => cell 914 1986 [4,14] (by decide +kernel) y off1986
  · exact fun y => cell 914 803 [8,4,7] (by decide +kernel) y off803
  · exact fun y => cell 914 1698 [10,4,14,7] (by decide +kernel) y off1698
  · exact fun y => cell 914 930 [4,7] (by decide +kernel) y off930
  · exact fun y => cell 914 850 [8] (by decide +kernel) y off850
  · exact fun y => cell 914 1810 [8,14] (by decide +kernel) y off1810
  · exact fun y => cell 914 1170 [10,12,14] (by decide +kernel) y off1170
  · exact fun y => cell 914 474 [12] (by decide +kernel) y off474
  · exact fun y => cell 914 1426 [12,14] (by decide +kernel) y off1426
  · exact fun y => cell 914 818 [8,7] (by decide +kernel) y off818
  · exact fun y => cell 914 1202 [10,12,14,7] (by decide +kernel) y off1202
  · exact fun y => cell 914 678 [10,3,4,7] (by decide +kernel) y off678
  · exact fun y => cell 918 965 [0,4] (by decide +kernel) y off965
  · exact fun y => cell 918 740 [0,10,4,7] (by decide +kernel) y off740
  · exact fun y => cell 918 796 [0,8] (by decide +kernel) y off796
  · exact fun y => cell 918 661 [0,10] (by decide +kernel) y off661
  · exact fun y => cell 918 1684 [0,10,14] (by decide +kernel) y off1684
  · exact fun y => cell 918 916 [0] (by decide +kernel) y off916
  · exact fun y => cell 918 692 [0,10,7] (by decide +kernel) y off692
  · exact fun y => cell 918 803 [8,2,4,7] (by decide +kernel) y off803
  · exact fun y => cell 918 930 [2,4,7] (by decide +kernel) y off930
  · exact fun y => cell 918 850 [8,2] (by decide +kernel) y off850
  · exact fun y => cell 918 1810 [8,2,14] (by decide +kernel) y off1810
  · exact fun y => cell 918 1426 [2,12,14] (by decide +kernel) y off1426
  · exact fun y => cell 918 818 [8,2,7] (by decide +kernel) y off818
  · exact fun y => cell 918 839 [8,4] (by decide +kernel) y off839
  · exact fun y => cell 918 966 [4] (by decide +kernel) y off966
  · exact fun y => cell 918 678 [10,4,7] (by decide +kernel) y off678
  · exact fun y => cell 918 790 [8] (by decide +kernel) y off790
  · exact fun y => cell 918 1174 [10,12,14] (by decide +kernel) y off1174
  · exact fun y => cell 918 470 [12] (by decide +kernel) y off470
  · exact fun y => cell 932 712 [2,10,6] (by decide +kernel) y off712
  · exact fun y => cell 932 616 [8,2,10] (by decide +kernel) y off616
  · exact fun y => cell 932 872 [8,2] (by decide +kernel) y off872
  · exact fun y => cell 932 1000 [2] (by decide +kernel) y off1000
  · exact fun y => cell 932 728 [2,10,5,6] (by decide +kernel) y off728
  · exact fun y => cell 932 984 [2,5,6] (by decide +kernel) y off984
  · exact fun y => cell 932 1861 [8,6,14] (by decide +kernel) y off1861
  · exact fun y => cell 932 965 [6] (by decide +kernel) y off965
  · exact fun y => cell 932 365 [8,12] (by decide +kernel) y off365
  · exact fun y => cell 932 1380 [8,12,14] (by decide +kernel) y off1380
  · exact fun y => cell 932 740 [10] (by decide +kernel) y off740
  · exact fun y => cell 932 492 [12] (by decide +kernel) y off492
  · exact fun y => cell 932 796 [8,5,6] (by decide +kernel) y off796
  · exact fun y => cell 932 661 [10,5,6] (by decide +kernel) y off661
  · exact fun y => cell 932 1684 [10,5,6,14] (by decide +kernel) y off1684
  · exact fun y => cell 932 916 [5,6] (by decide +kernel) y off916
  · exact fun y => cell 932 692 [10,5] (by decide +kernel) y off692
  · exact fun y => cell 932 803 [8,1,2] (by decide +kernel) y off803
  · exact fun y => cell 932 682 [1,2,10] (by decide +kernel) y off682
  · exact fun y => cell 932 1698 [1,2,10,14] (by decide +kernel) y off1698
  · exact fun y => cell 932 930 [1,2] (by decide +kernel) y off930
  · exact fun y => cell 932 818 [8,1,2,5] (by decide +kernel) y off818
  · exact fun y => cell 932 678 [1,10] (by decide +kernel) y off678
  · exact fun y => cell 932 790 [8,1,5,6] (by decide +kernel) y off790
  · exact fun y => cell 934 1380 [0,8,12,14] (by decide +kernel) y off1380
  · exact fun y => cell 934 740 [0,10] (by decide +kernel) y off740
  · exact fun y => cell 934 492 [0,12] (by decide +kernel) y off492
  · exact fun y => cell 934 916 [0,5,6] (by decide +kernel) y off916
  · exact fun y => cell 934 692 [0,10,5] (by decide +kernel) y off692
  · exact fun y => cell 934 963 [2,6] (by decide +kernel) y off963
  · exact fun y => cell 934 803 [8,2] (by decide +kernel) y off803
  · exact fun y => cell 934 682 [2,10] (by decide +kernel) y off682
  · exact fun y => cell 934 1698 [2,10,14] (by decide +kernel) y off1698
  · exact fun y => cell 934 930 [2] (by decide +kernel) y off930
  · exact fun y => cell 934 818 [8,2,5] (by decide +kernel) y off818
  · exact fun y => cell 934 966 [6] (by decide +kernel) y off966
  · exact fun y => cell 934 678 [10] (by decide +kernel) y off678
  · exact fun y => cell 934 486 [12] (by decide +kernel) y off486
  · exact fun y => cell 934 790 [8,5,6] (by decide +kernel) y off790
  · exact fun y => cell 946 872 [0,8,4] (by decide +kernel) y off872
  · exact fun y => cell 946 1000 [0,4] (by decide +kernel) y off1000
  · exact fun y => cell 946 888 [0,8] (by decide +kernel) y off888
  · exact fun y => cell 946 1008 [0] (by decide +kernel) y off1008
  · exact fun y => cell 946 740 [0,10,3,4] (by decide +kernel) y off740
  · exact fun y => cell 946 796 [0,8,3,6] (by decide +kernel) y off796
  · exact fun y => cell 946 916 [0,3,6] (by decide +kernel) y off916
  · exact fun y => cell 946 692 [0,10,3] (by decide +kernel) y off692
  · exact fun y => cell 946 803 [8,4] (by decide +kernel) y off803
  · exact fun y => cell 946 682 [10,4] (by decide +kernel) y off682
  · exact fun y => cell 946 1698 [10,4,14] (by decide +kernel) y off1698
  · exact fun y => cell 946 930 [4] (by decide +kernel) y off930
  · exact fun y => cell 946 850 [8,6] (by decide +kernel) y off850
  · exact fun y => cell 946 1810 [8,6,14] (by decide +kernel) y off1810
  · exact fun y => cell 946 1426 [12,6,14] (by decide +kernel) y off1426
  · exact fun y => cell 946 818 [8] (by decide +kernel) y off818
  · exact fun y => cell 946 1202 [10,12,14] (by decide +kernel) y off1202
  · exact fun y => cell 946 498 [12] (by decide +kernel) y off498
  · exact fun y => cell 946 678 [10,3,4] (by decide +kernel) y off678
  · exact fun y => cell 946 790 [8,3,6] (by decide +kernel) y off790
  · exact fun y => cell 948 760 [2,10] (by decide +kernel) y off760
  · exact fun y => cell 948 1008 [2] (by decide +kernel) y off1008
  · exact fun y => cell 948 1380 [8,4,12,14] (by decide +kernel) y off1380
  · exact fun y => cell 948 740 [10,4] (by decide +kernel) y off740
  · exact fun y => cell 948 492 [4,12] (by decide +kernel) y off492
  · exact fun y => cell 948 796 [8,6] (by decide +kernel) y off796
  · exact fun y => cell 948 661 [10,6] (by decide +kernel) y off661
  · exact fun y => cell 948 1684 [10,6,14] (by decide +kernel) y off1684
  · exact fun y => cell 948 916 [6] (by decide +kernel) y off916
  · exact fun y => cell 948 692 [10] (by decide +kernel) y off692
  · exact fun y => cell 948 500 [12] (by decide +kernel) y off500
  · exact fun y => cell 948 930 [1,2,4] (by decide +kernel) y off930
  · exact fun y => cell 948 818 [8,1,2] (by decide +kernel) y off818
  · exact fun y => cell 948 678 [1,10,4] (by decide +kernel) y off678
  · exact fun y => cell 948 790 [8,1,6] (by decide +kernel) y off790
  · exact fun y => cell 1188 1768 [2] (by decide +kernel) y off1768
  · exact fun y => cell 1188 1733 [6] (by decide +kernel) y off1733
  · exact fun y => cell 1188 1636 [8] (by decide +kernel) y off1636
  · exact fun y => cell 1188 365 [8,11,13] (by decide +kernel) y off365
  · exact fun y => cell 1188 1380 [8,11] (by decide +kernel) y off1380
  · exact fun y => cell 1188 740 [13] (by decide +kernel) y off740
  · exact fun y => cell 1188 1202 [1,2,5] (by decide +kernel) y off1202
  · exact fun y => cell 1188 1174 [1,5,6] (by decide +kernel) y off1174
  · exact fun y => cell 1190 365 [0,8,11,13] (by decide +kernel) y off365
  · exact fun y => cell 1190 1380 [0,8,11] (by decide +kernel) y off1380
  · exact fun y => cell 1190 1698 [2] (by decide +kernel) y off1698
  · exact fun y => cell 1190 1170 [2,5,6] (by decide +kernel) y off1170
  · exact fun y => cell 1190 1202 [2,5] (by decide +kernel) y off1202
  · exact fun y => cell 1190 1734 [6] (by decide +kernel) y off1734
  · exact fun y => cell 1190 1582 [8] (by decide +kernel) y off1582
  · exact fun y => cell 1190 678 [13] (by decide +kernel) y off678
  · exact fun y => cell 1190 1174 [5,6] (by decide +kernel) y off1174
  · exact fun y => cell 1204 1776 [2] (by decide +kernel) y off1776
  · exact fun y => cell 1204 365 [8,11,4,13] (by decide +kernel) y off365
  · exact fun y => cell 1204 1380 [8,11,4] (by decide +kernel) y off1380
  · exact fun y => cell 1204 740 [4,13] (by decide +kernel) y off740
  · exact fun y => cell 1204 1684 [6] (by decide +kernel) y off1684
  · exact fun y => cell 1204 1596 [8] (by decide +kernel) y off1596
  · exact fun y => cell 1204 692 [13] (by decide +kernel) y off692
  · exact fun y => cell 1204 1170 [1,2,6] (by decide +kernel) y off1170
  · exact fun y => cell 1204 1202 [1,2] (by decide +kernel) y off1202
  · exact fun y => cell 1204 1174 [1,6] (by decide +kernel) y off1174
  · exact fun y => cell 1206 1380 [0,8,11,4] (by decide +kernel) y off1380
  · exact fun y => cell 1206 740 [0,4,13] (by decide +kernel) y off740
  · exact fun y => cell 1206 661 [0,13,6] (by decide +kernel) y off661
  · exact fun y => cell 1206 1684 [0,6] (by decide +kernel) y off1684
  · exact fun y => cell 1206 573 [0,8,13] (by decide +kernel) y off573
  · exact fun y => cell 1206 1596 [0,8] (by decide +kernel) y off1596
  · exact fun y => cell 1206 692 [0,13] (by decide +kernel) y off692
  · exact fun y => cell 1206 682 [2,4,13] (by decide +kernel) y off682
  · exact fun y => cell 1206 1698 [2,4] (by decide +kernel) y off1698
  · exact fun y => cell 1206 1170 [2,6] (by decide +kernel) y off1170
  · exact fun y => cell 1206 1594 [8,2] (by decide +kernel) y off1594
  · exact fun y => cell 1206 1202 [2] (by decide +kernel) y off1202
  · exact fun y => cell 1206 1582 [8,4] (by decide +kernel) y off1582
  · exact fun y => cell 1206 678 [4,13] (by decide +kernel) y off678
  · exact fun y => cell 1206 1174 [6] (by decide +kernel) y off1174
  · exact fun y => cell 1206 1590 [8] (by decide +kernel) y off1590
  · exact fun y => cell 1206 246 [13] (by decide +kernel) y off246
  · exact fun y => cell 1300 1880 [2] (by decide +kernel) y off1880
  · exact fun y => cell 1300 1861 [4] (by decide +kernel) y off1861
  · exact fun y => cell 1300 365 [4,13,7] (by decide +kernel) y off365
  · exact fun y => cell 1300 1380 [4,7] (by decide +kernel) y off1380
  · exact fun y => cell 1300 1565 [10] (by decide +kernel) y off1565
  · exact fun y => cell 1300 796 [13] (by decide +kernel) y off796
  · exact fun y => cell 1300 1426 [1,2,9] (by decide +kernel) y off1426
  · exact fun y => cell 1300 1174 [1,10,9] (by decide +kernel) y off1174
  · exact fun y => cell 1302 365 [0,4,13,7] (by decide +kernel) y off365
  · exact fun y => cell 1302 1380 [0,4,7] (by decide +kernel) y off1380
  · exact fun y => cell 1302 796 [0,13] (by decide +kernel) y off796
  · exact fun y => cell 1302 850 [2,13] (by decide +kernel) y off850
  · exact fun y => cell 1302 1810 [2] (by decide +kernel) y off1810
  · exact fun y => cell 1302 1170 [9,2,10] (by decide +kernel) y off1170
  · exact fun y => cell 1302 1426 [9,2] (by decide +kernel) y off1426
  · exact fun y => cell 1302 1862 [4] (by decide +kernel) y off1862
  · exact fun y => cell 1302 1566 [10] (by decide +kernel) y off1566
  · exact fun y => cell 1302 790 [13] (by decide +kernel) y off790
  · exact fun y => cell 1302 1174 [9,10] (by decide +kernel) y off1174
  · exact fun y => cell 1314 1896 [0] (by decide +kernel) y off1896
  · exact fun y => cell 1314 365 [0,3,13] (by decide +kernel) y off365
  · exact fun y => cell 1314 1380 [0,3] (by decide +kernel) y off1380
  · exact fun y => cell 1314 1859 [6] (by decide +kernel) y off1859
  · exact fun y => cell 1314 1579 [10] (by decide +kernel) y off1579
  · exact fun y => cell 1314 803 [13] (by decide +kernel) y off803
  · exact fun y => cell 1314 1426 [9,5,6] (by decide +kernel) y off1426
  · exact fun y => cell 1314 1202 [9,10,5] (by decide +kernel) y off1202
  · exact fun y => cell 1318 872 [0,2,13] (by decide +kernel) y off872
  · exact fun y => cell 1318 365 [0,13] (by decide +kernel) y off365
  · exact fun y => cell 1318 1380 [0] (by decide +kernel) y off1380
  · exact fun y => cell 1318 380 [0,13,5] (by decide +kernel) y off380
  · exact fun y => cell 1318 803 [2,13] (by decide +kernel) y off803
  · exact fun y => cell 1318 682 [9,2,10,13] (by decide +kernel) y off682
  · exact fun y => cell 1318 1698 [9,2,10] (by decide +kernel) y off1698
  · exact fun y => cell 1318 930 [9,2,13] (by decide +kernel) y off930
  · exact fun y => cell 1318 850 [2,13,5,6] (by decide +kernel) y off850
  · exact fun y => cell 1318 1810 [2,5,6] (by decide +kernel) y off1810
  · exact fun y => cell 1318 1170 [2,5,6,9,10] (by decide +kernel) y off1170
  · exact fun y => cell 1318 1426 [9,2,5,6] (by decide +kernel) y off1426
  · exact fun y => cell 1318 818 [2,13,5] (by decide +kernel) y off818
  · exact fun y => cell 1318 1202 [9,2,10,5] (by decide +kernel) y off1202
  · exact fun y => cell 1318 1862 [6] (by decide +kernel) y off1862
  · exact fun y => cell 1318 1582 [10] (by decide +kernel) y off1582
  · exact fun y => cell 1318 366 [13] (by decide +kernel) y off366
  · exact fun y => cell 1318 678 [9,10,13] (by decide +kernel) y off678
  · exact fun y => cell 1318 790 [13,5,6] (by decide +kernel) y off790
  · exact fun y => cell 1318 1174 [9,10,5,6] (by decide +kernel) y off1174
  · exact fun y => cell 1330 1904 [0] (by decide +kernel) y off1904
  · exact fun y => cell 1330 365 [0,3,4,13] (by decide +kernel) y off365
  · exact fun y => cell 1330 1380 [0,3,4] (by decide +kernel) y off1380
  · exact fun y => cell 1330 1810 [6] (by decide +kernel) y off1810
  · exact fun y => cell 1330 1170 [9,10,6] (by decide +kernel) y off1170
  · exact fun y => cell 1330 1426 [9,6] (by decide +kernel) y off1426
  · exact fun y => cell 1330 1594 [10] (by decide +kernel) y off1594
  · exact fun y => cell 1330 818 [13] (by decide +kernel) y off818
  · exact fun y => cell 1330 1202 [9,10] (by decide +kernel) y off1202
  · exact fun y => cell 1332 1896 [2,4] (by decide +kernel) y off1896
  · exact fun y => cell 1332 1904 [2] (by decide +kernel) y off1904
  · exact fun y => cell 1332 365 [4,13] (by decide +kernel) y off365
  · exact fun y => cell 1332 1380 [4] (by decide +kernel) y off1380
  · exact fun y => cell 1332 796 [13,6] (by decide +kernel) y off796
  · exact fun y => cell 1332 661 [9,10,13,6] (by decide +kernel) y off661
  · exact fun y => cell 1332 1684 [9,10,6] (by decide +kernel) y off1684
  · exact fun y => cell 1332 916 [9,13,6] (by decide +kernel) y off916
  · exact fun y => cell 1332 1596 [10] (by decide +kernel) y off1596
  · exact fun y => cell 1332 380 [13] (by decide +kernel) y off380
  · exact fun y => cell 1332 692 [9,10,13] (by decide +kernel) y off692
  · exact fun y => cell 1332 850 [1,2,13,6] (by decide +kernel) y off850
  · exact fun y => cell 1332 1810 [1,2,6] (by decide +kernel) y off1810
  · exact fun y => cell 1332 1170 [1,2,6,9,10] (by decide +kernel) y off1170
  · exact fun y => cell 1332 1426 [1,2,6,9] (by decide +kernel) y off1426
  · exact fun y => cell 1332 818 [1,2,13] (by decide +kernel) y off818
  · exact fun y => cell 1332 1202 [1,2,10,9] (by decide +kernel) y off1202
  · exact fun y => cell 1332 790 [1,13,6] (by decide +kernel) y off790
  · exact fun y => cell 1332 1174 [1,10,6,9] (by decide +kernel) y off1174
  · exact fun y => cell 1334 365 [0,4,13] (by decide +kernel) y off365
  · exact fun y => cell 1334 1380 [0,4] (by decide +kernel) y off1380
  · exact fun y => cell 1334 380 [0,13] (by decide +kernel) y off380
  · exact fun y => cell 1334 850 [2,13,6] (by decide +kernel) y off850
  · exact fun y => cell 1334 1810 [2,6] (by decide +kernel) y off1810
  · exact fun y => cell 1334 1170 [9,2,10,6] (by decide +kernel) y off1170
  · exact fun y => cell 1334 1426 [9,2,6] (by decide +kernel) y off1426
  · exact fun y => cell 1334 818 [2,13] (by decide +kernel) y off818
  · exact fun y => cell 1334 1202 [9,2,10] (by decide +kernel) y off1202
  · exact fun y => cell 1334 366 [4,13] (by decide +kernel) y off366
  · exact fun y => cell 1334 790 [13,6] (by decide +kernel) y off790
  · exact fun y => cell 1334 1174 [9,10,6] (by decide +kernel) y off1174
  · exact fun y => cell 1334 1590 [10] (by decide +kernel) y off1590
  · exact fun y => cell 1334 374 [13] (by decide +kernel) y off374
  · exact fun y => cell 1428 2000 [2] (by decide +kernel) y off2000
  · exact fun y => cell 1428 1988 [4] (by decide +kernel) y off1988
  · exact fun y => cell 1428 365 [8,4,13,7] (by decide +kernel) y off365
  · exact fun y => cell 1428 1380 [8,4,7] (by decide +kernel) y off1380
  · exact fun y => cell 1428 1684 [10] (by decide +kernel) y off1684
  · exact fun y => cell 1428 916 [13] (by decide +kernel) y off916
  · exact fun y => cell 1428 1170 [1,2,10] (by decide +kernel) y off1170
  · exact fun y => cell 1428 1426 [1,2] (by decide +kernel) y off1426
  · exact fun y => cell 1428 1174 [1,10] (by decide +kernel) y off1174
  · exact fun y => cell 1430 1861 [0,8,4] (by decide +kernel) y off1861
  · exact fun y => cell 1430 1988 [0,4] (by decide +kernel) y off1988
  · exact fun y => cell 1430 1380 [0,8,4,7] (by decide +kernel) y off1380
  · exact fun y => cell 1430 796 [0,8,13] (by decide +kernel) y off796
  · exact fun y => cell 1430 661 [0,10,13] (by decide +kernel) y off661
  · exact fun y => cell 1430 1684 [0,10] (by decide +kernel) y off1684
  · exact fun y => cell 1430 916 [0,13] (by decide +kernel) y off916
  · exact fun y => cell 1430 850 [8,2,13] (by decide +kernel) y off850
  · exact fun y => cell 1430 1810 [8,2] (by decide +kernel) y off1810
  · exact fun y => cell 1430 1170 [2,10] (by decide +kernel) y off1170
  · exact fun y => cell 1430 1426 [2] (by decide +kernel) y off1426
  · exact fun y => cell 1430 1862 [8,4] (by decide +kernel) y off1862
  · exact fun y => cell 1430 1734 [10,4] (by decide +kernel) y off1734
  · exact fun y => cell 1430 1926 [4] (by decide +kernel) y off1926
  · exact fun y => cell 1430 790 [8,13] (by decide +kernel) y off790
  · exact fun y => cell 1430 1174 [10] (by decide +kernel) y off1174
  · exact fun y => cell 1430 470 [13] (by decide +kernel) y off470
  · exact fun y => cell 1442 2016 [0] (by decide +kernel) y off2016
  · exact fun y => cell 1442 365 [0,8,3,13] (by decide +kernel) y off365
  · exact fun y => cell 1442 1380 [0,8,3] (by decide +kernel) y off1380
  · exact fun y => cell 1442 1986 [6] (by decide +kernel) y off1986
  · exact fun y => cell 1442 803 [8,13] (by decide +kernel) y off803
  · exact fun y => cell 1442 1698 [10] (by decide +kernel) y off1698
  · exact fun y => cell 1442 930 [13] (by decide +kernel) y off930
  · exact fun y => cell 1442 1810 [8,5,6] (by decide +kernel) y off1810
  · exact fun y => cell 1442 1170 [10,5,6] (by decide +kernel) y off1170
  · exact fun y => cell 1442 1426 [5,6] (by decide +kernel) y off1426
  · exact fun y => cell 1442 1202 [10,5] (by decide +kernel) y off1202
  · exact fun y => cell 1444 1896 [8,2] (by decide +kernel) y off1896
  · exact fun y => cell 1444 2016 [2] (by decide +kernel) y off2016
  · exact fun y => cell 1444 1861 [8,6] (by decide +kernel) y off1861
  · exact fun y => cell 1444 1988 [6] (by decide +kernel) y off1988
  · exact fun y => cell 1444 365 [8,13] (by decide +kernel) y off365
  · exact fun y => cell 1444 1380 [8] (by decide +kernel) y off1380
  · exact fun y => cell 1444 740 [10,13] (by decide +kernel) y off740
  · exact fun y => cell 1444 492 [13] (by decide +kernel) y off492
  · exact fun y => cell 1444 661 [10,13,5,6] (by decide +kernel) y off661
  · exact fun y => cell 1444 1684 [10,5,6] (by decide +kernel) y off1684
  · exact fun y => cell 1444 916 [13,5,6] (by decide +kernel) y off916
  · exact fun y => cell 1444 692 [10,13,5] (by decide +kernel) y off692
  · exact fun y => cell 1444 682 [1,2,10,13] (by decide +kernel) y off682
  · exact fun y => cell 1444 1698 [1,2,10] (by decide +kernel) y off1698
  · exact fun y => cell 1444 930 [1,2,13] (by decide +kernel) y off930
  · exact fun y => cell 1444 1170 [1,2,5,6,10] (by decide +kernel) y off1170
  · exact fun y => cell 1444 1426 [1,2,5,6] (by decide +kernel) y off1426
  · exact fun y => cell 1444 1202 [1,2,10,5] (by decide +kernel) y off1202
  · exact fun y => cell 1444 678 [1,10,13] (by decide +kernel) y off678
  · exact fun y => cell 1444 1174 [1,10,5,6] (by decide +kernel) y off1174
  · exact fun y => cell 1446 1988 [0,6] (by decide +kernel) y off1988
  · exact fun y => cell 1446 365 [0,8,13] (by decide +kernel) y off365
  · exact fun y => cell 1446 1380 [0,8] (by decide +kernel) y off1380
  · exact fun y => cell 1446 492 [0,13] (by decide +kernel) y off492
  · exact fun y => cell 1446 682 [2,10,13] (by decide +kernel) y off682
  · exact fun y => cell 1446 1698 [2,10] (by decide +kernel) y off1698
  · exact fun y => cell 1446 930 [2,13] (by decide +kernel) y off930
  · exact fun y => cell 1446 1170 [2,10,5,6] (by decide +kernel) y off1170
  · exact fun y => cell 1446 1426 [2,5,6] (by decide +kernel) y off1426
  · exact fun y => cell 1446 1202 [2,10,5] (by decide +kernel) y off1202
  · exact fun y => cell 1446 1862 [8,6] (by decide +kernel) y off1862
  · exact fun y => cell 1446 1926 [6] (by decide +kernel) y off1926
  · exact fun y => cell 1446 366 [8,13] (by decide +kernel) y off366
  · exact fun y => cell 1446 678 [10,13] (by decide +kernel) y off678
  · exact fun y => cell 1446 486 [13] (by decide +kernel) y off486
  · exact fun y => cell 1446 1174 [10,5,6] (by decide +kernel) y off1174
  · exact fun y => cell 1458 1000 [0,4,13] (by decide +kernel) y off1000
  · exact fun y => cell 1458 2016 [0,4] (by decide +kernel) y off2016
  · exact fun y => cell 1458 888 [0,8,13] (by decide +kernel) y off888
  · exact fun y => cell 1458 1904 [0,8] (by decide +kernel) y off1904
  · exact fun y => cell 1458 1776 [0,10] (by decide +kernel) y off1776
  · exact fun y => cell 1458 1968 [0] (by decide +kernel) y off1968
  · exact fun y => cell 1458 1380 [0,8,3,4] (by decide +kernel) y off1380
  · exact fun y => cell 1458 803 [8,4,13] (by decide +kernel) y off803
  · exact fun y => cell 1458 682 [10,4,13] (by decide +kernel) y off682
  · exact fun y => cell 1458 1698 [10,4] (by decide +kernel) y off1698
  · exact fun y => cell 1458 930 [4,13] (by decide +kernel) y off930
  · exact fun y => cell 1458 850 [8,13,6] (by decide +kernel) y off850
  · exact fun y => cell 1458 1810 [8,6] (by decide +kernel) y off1810
  · exact fun y => cell 1458 219 [10,13,6] (by decide +kernel) y off219
  · exact fun y => cell 1458 1170 [10,6] (by decide +kernel) y off1170
  · exact fun y => cell 1458 474 [13,6] (by decide +kernel) y off474
  · exact fun y => cell 1458 1426 [6] (by decide +kernel) y off1426
  · exact fun y => cell 1458 818 [8,13] (by decide +kernel) y off818
  · exact fun y => cell 1458 1202 [10] (by decide +kernel) y off1202
  · exact fun y => cell 1458 498 [13] (by decide +kernel) y off498
  · exact fun y => cell 1460 1968 [2] (by decide +kernel) y off1968
  · exact fun y => cell 1460 365 [8,4,13] (by decide +kernel) y off365
  · exact fun y => cell 1460 1380 [8,4] (by decide +kernel) y off1380
  · exact fun y => cell 1460 492 [4,13] (by decide +kernel) y off492
  · exact fun y => cell 1460 661 [10,13,6] (by decide +kernel) y off661
  · exact fun y => cell 1460 1684 [10,6] (by decide +kernel) y off1684
  · exact fun y => cell 1460 916 [13,6] (by decide +kernel) y off916
  · exact fun y => cell 1460 380 [8,13] (by decide +kernel) y off380
  · exact fun y => cell 1460 692 [10,13] (by decide +kernel) y off692
  · exact fun y => cell 1460 500 [13] (by decide +kernel) y off500
  · exact fun y => cell 1460 1170 [1,2,10,6] (by decide +kernel) y off1170
  · exact fun y => cell 1460 1426 [1,2,6] (by decide +kernel) y off1426
  · exact fun y => cell 1460 1202 [1,2,10] (by decide +kernel) y off1202
  · exact fun y => cell 1460 1174 [1,10,6] (by decide +kernel) y off1174
  · exact fun y => cell 1682 712 [0,4,13] (by decide +kernel) y off712
  · exact fun y => cell 1682 600 [0,8,13] (by decide +kernel) y off600
  · exact fun y => cell 1682 1752 [0] (by decide +kernel) y off1752
  · exact fun y => cell 1682 1776 [0,7] (by decide +kernel) y off1776
  · exact fun y => cell 1682 796 [0,3,8,11,13] (by decide +kernel) y off796
  · exact fun y => cell 1682 1684 [0,3] (by decide +kernel) y off1684
  · exact fun y => cell 1682 916 [0,11,3,13] (by decide +kernel) y off916
  · exact fun y => cell 1682 692 [0,3,13,7] (by decide +kernel) y off692
  · exact fun y => cell 1682 586 [8,4,13] (by decide +kernel) y off586
  · exact fun y => cell 1682 1731 [4] (by decide +kernel) y off1731
  · exact fun y => cell 1682 1698 [4,7] (by decide +kernel) y off1698
  · exact fun y => cell 1682 930 [11,4,13,7] (by decide +kernel) y off930
  · exact fun y => cell 1682 1563 [8] (by decide +kernel) y off1563
  · exact fun y => cell 1682 1810 [8,11] (by decide +kernel) y off1810
  · exact fun y => cell 1682 1170 [12] (by decide +kernel) y off1170
  · exact fun y => cell 1682 1426 [11,12] (by decide +kernel) y off1426
  · exact fun y => cell 1682 1594 [8,7] (by decide +kernel) y off1594
  · exact fun y => cell 1682 818 [8,11,13,7] (by decide +kernel) y off818
  · exact fun y => cell 1682 1202 [12,7] (by decide +kernel) y off1202
  · exact fun y => cell 1682 678 [3,4,13,7] (by decide +kernel) y off678
  · exact fun y => cell 1682 790 [8,11,3,13] (by decide +kernel) y off790
  · exact fun y => cell 1682 1174 [3,12] (by decide +kernel) y off1174
  · exact fun y => cell 1686 712 [0,2,4,13] (by decide +kernel) y off712
  · exact fun y => cell 1686 600 [0,8,2,13] (by decide +kernel) y off600
  · exact fun y => cell 1686 1733 [0,4] (by decide +kernel) y off1733
  · exact fun y => cell 1686 740 [0,4,13,7] (by decide +kernel) y off740
  · exact fun y => cell 1686 1565 [0,8] (by decide +kernel) y off1565
  · exact fun y => cell 1686 1684 [0] (by decide +kernel) y off1684
  · exact fun y => cell 1686 916 [0,11,13] (by decide +kernel) y off916
  · exact fun y => cell 1686 692 [0,13,7] (by decide +kernel) y off692
  · exact fun y => cell 1686 586 [8,2,4,13] (by decide +kernel) y off586
  · exact fun y => cell 1686 1698 [2,4,7] (by decide +kernel) y off1698
  · exact fun y => cell 1686 1810 [8,2,11] (by decide +kernel) y off1810
  · exact fun y => cell 1686 1170 [2,12] (by decide +kernel) y off1170
  · exact fun y => cell 1686 818 [2,7,8,11,13] (by decide +kernel) y off818
  · exact fun y => cell 1686 1734 [4] (by decide +kernel) y off1734
  · exact fun y => cell 1686 678 [4,13,7] (by decide +kernel) y off678
  · exact fun y => cell 1686 1566 [8] (by decide +kernel) y off1566
  · exact fun y => cell 1686 790 [8,11,13] (by decide +kernel) y off790
  · exact fun y => cell 1686 1174 [12] (by decide +kernel) y off1174
  · exact fun y => cell 1700 712 [2,13,6] (by decide +kernel) y off712
  · exact fun y => cell 1700 616 [8,2,13] (by decide +kernel) y off616
  · exact fun y => cell 1700 1768 [2] (by decide +kernel) y off1768
  · exact fun y => cell 1700 728 [2,13,5,6] (by decide +kernel) y off728
  · exact fun y => cell 1700 1752 [2,5,6] (by decide +kernel) y off1752
  · exact fun y => cell 1700 1776 [2,5] (by decide +kernel) y off1776
  · exact fun y => cell 1700 1733 [6] (by decide +kernel) y off1733
  · exact fun y => cell 1700 620 [8,13] (by decide +kernel) y off620
  · exact fun y => cell 1700 1636 [8] (by decide +kernel) y off1636
  · exact fun y => cell 1700 1380 [8,11,12] (by decide +kernel) y off1380
  · exact fun y => cell 1700 740 [13] (by decide +kernel) y off740
  · exact fun y => cell 1700 1565 [8,5,6] (by decide +kernel) y off1565
  · exact fun y => cell 1700 661 [13,5,6] (by decide +kernel) y off661
  · exact fun y => cell 1700 1684 [5,6] (by decide +kernel) y off1684
  · exact fun y => cell 1700 1596 [8,5] (by decide +kernel) y off1596
  · exact fun y => cell 1700 692 [13,5] (by decide +kernel) y off692
  · exact fun y => cell 1700 714 [1,2,13,6] (by decide +kernel) y off714
  · exact fun y => cell 1700 1731 [1,2,6] (by decide +kernel) y off1731
  · exact fun y => cell 1700 682 [1,2,13] (by decide +kernel) y off682
  · exact fun y => cell 1700 1698 [1,2] (by decide +kernel) y off1698
  · exact fun y => cell 1700 1202 [1,2,12,5] (by decide +kernel) y off1202
  · exact fun y => cell 1700 711 [1,13,6] (by decide +kernel) y off711
  · exact fun y => cell 1700 1734 [1,6] (by decide +kernel) y off1734
  · exact fun y => cell 1700 1582 [8,1] (by decide +kernel) y off1582
  · exact fun y => cell 1700 678 [1,13] (by decide +kernel) y off678
  · exact fun y => cell 1700 1174 [1,12,5,6] (by decide +kernel) y off1174
  · exact fun y => cell 1702 712 [0,2,13,6] (by decide +kernel) y off712
  · exact fun y => cell 1702 1733 [0,6] (by decide +kernel) y off1733
  · exact fun y => cell 1702 620 [0,8,13] (by decide +kernel) y off620
  · exact fun y => cell 1702 1636 [0,8] (by decide +kernel) y off1636
  · exact fun y => cell 1702 1380 [0,8,11,12] (by decide +kernel) y off1380
  · exact fun y => cell 1702 740 [0,13] (by decide +kernel) y off740
  · exact fun y => cell 1702 1684 [0,5,6] (by decide +kernel) y off1684
  · exact fun y => cell 1702 692 [0,13,5] (by decide +kernel) y off692
  · exact fun y => cell 1702 586 [8,2,13,6] (by decide +kernel) y off586
  · exact fun y => cell 1702 1731 [2,6] (by decide +kernel) y off1731
  · exact fun y => cell 1702 1579 [8,2] (by decide +kernel) y off1579
  · exact fun y => cell 1702 682 [2,13] (by decide +kernel) y off682
  · exact fun y => cell 1702 1698 [2] (by decide +kernel) y off1698
  · exact fun y => cell 1702 1170 [2,12,5,6] (by decide +kernel) y off1170
  · exact fun y => cell 1702 1202 [2,12,5] (by decide +kernel) y off1202
  · exact fun y => cell 1702 711 [13,6] (by decide +kernel) y off711
  · exact fun y => cell 1702 1734 [6] (by decide +kernel) y off1734
  · exact fun y => cell 1702 559 [8,13] (by decide +kernel) y off559
  · exact fun y => cell 1702 1582 [8] (by decide +kernel) y off1582
  · exact fun y => cell 1702 678 [13] (by decide +kernel) y off678
  · exact fun y => cell 1702 1566 [8,5,6] (by decide +kernel) y off1566
  · exact fun y => cell 1702 1174 [12,5,6] (by decide +kernel) y off1174
  · exact fun y => cell 1714 712 [0,4,13,6] (by decide +kernel) y off712
  · exact fun y => cell 1714 1768 [0,4] (by decide +kernel) y off1768
  · exact fun y => cell 1714 600 [0,8,13,6] (by decide +kernel) y off600
  · exact fun y => cell 1714 1776 [0] (by decide +kernel) y off1776
  · exact fun y => cell 1714 1684 [0,3,6] (by decide +kernel) y off1684
  · exact fun y => cell 1714 692 [0,3,13] (by decide +kernel) y off692
  · exact fun y => cell 1714 586 [8,4,13,6] (by decide +kernel) y off586
  · exact fun y => cell 1714 1579 [8,4] (by decide +kernel) y off1579
  · exact fun y => cell 1714 682 [4,13] (by decide +kernel) y off682
  · exact fun y => cell 1714 1698 [4] (by decide +kernel) y off1698
  · exact fun y => cell 1714 930 [11,4,13] (by decide +kernel) y off930
  · exact fun y => cell 1714 1810 [8,11,6] (by decide +kernel) y off1810
  · exact fun y => cell 1714 1170 [12,6] (by decide +kernel) y off1170
  · exact fun y => cell 1714 1594 [8] (by decide +kernel) y off1594
  · exact fun y => cell 1714 818 [8,11,13] (by decide +kernel) y off818
  · exact fun y => cell 1714 1202 [12] (by decide +kernel) y off1202
  · exact fun y => cell 1714 678 [3,4,13] (by decide +kernel) y off678
  · exact fun y => cell 1716 712 [2,4,13,6] (by decide +kernel) y off712
  · exact fun y => cell 1716 1768 [2,4] (by decide +kernel) y off1768
  · exact fun y => cell 1716 728 [2,13,6] (by decide +kernel) y off728
  · exact fun y => cell 1716 1752 [2,6] (by decide +kernel) y off1752
  · exact fun y => cell 1716 760 [2,13] (by decide +kernel) y off760
  · exact fun y => cell 1716 1776 [2] (by decide +kernel) y off1776
  · exact fun y => cell 1716 620 [8,4,13] (by decide +kernel) y off620
  · exact fun y => cell 1716 1636 [8,4] (by decide +kernel) y off1636
  · exact fun y => cell 1716 1380 [8,11,4,12] (by decide +kernel) y off1380
  · exact fun y => cell 1716 740 [4,13] (by decide +kernel) y off740
  · exact fun y => cell 1716 1565 [8,6] (by decide +kernel) y off1565
  · exact fun y => cell 1716 661 [13,6] (by decide +kernel) y off661
  · exact fun y => cell 1716 1684 [6] (by decide +kernel) y off1684
  · exact fun y => cell 1716 573 [8,13] (by decide +kernel) y off573
  · exact fun y => cell 1716 1596 [8] (by decide +kernel) y off1596
  · exact fun y => cell 1716 692 [13] (by decide +kernel) y off692
  · exact fun y => cell 1716 682 [1,2,4,13] (by decide +kernel) y off682
  · exact fun y => cell 1716 1698 [1,2,4] (by decide +kernel) y off1698
  · exact fun y => cell 1716 1170 [1,2,12,6] (by decide +kernel) y off1170
  · exact fun y => cell 1716 1594 [8,1,2] (by decide +kernel) y off1594
  · exact fun y => cell 1716 1202 [1,2,12] (by decide +kernel) y off1202
  · exact fun y => cell 1716 678 [1,4,13] (by decide +kernel) y off678
  · exact fun y => cell 1716 1174 [1,12,6] (by decide +kernel) y off1174
  · exact fun y => cell 1812 840 [2,4,13] (by decide +kernel) y off840
  · exact fun y => cell 1812 600 [2,10,13] (by decide +kernel) y off600
  · exact fun y => cell 1812 1880 [2] (by decide +kernel) y off1880
  · exact fun y => cell 1812 728 [9,2,10,13] (by decide +kernel) y off728
  · exact fun y => cell 1812 1752 [9,2,10] (by decide +kernel) y off1752
  · exact fun y => cell 1812 2000 [9,2] (by decide +kernel) y off2000
  · exact fun y => cell 1812 844 [4,13] (by decide +kernel) y off844
  · exact fun y => cell 1812 1861 [4] (by decide +kernel) y off1861
  · exact fun y => cell 1812 1988 [9,4] (by decide +kernel) y off1988
  · exact fun y => cell 1812 1380 [4,12,7] (by decide +kernel) y off1380
  · exact fun y => cell 1812 1565 [10] (by decide +kernel) y off1565
  · exact fun y => cell 1812 796 [13] (by decide +kernel) y off796
  · exact fun y => cell 1812 661 [9,10,13] (by decide +kernel) y off661
  · exact fun y => cell 1812 1684 [9,10] (by decide +kernel) y off1684
  · exact fun y => cell 1812 916 [9,13] (by decide +kernel) y off916
  · exact fun y => cell 1812 602 [1,2,10,13] (by decide +kernel) y off602
  · exact fun y => cell 1812 850 [1,2,13] (by decide +kernel) y off850
  · exact fun y => cell 1812 1810 [1,2] (by decide +kernel) y off1810
  · exact fun y => cell 1812 1426 [1,2,12,9] (by decide +kernel) y off1426
  · exact fun y => cell 1812 1862 [1,4] (by decide +kernel) y off1862
  · exact fun y => cell 1812 1566 [1,10] (by decide +kernel) y off1566
  · exact fun y => cell 1812 790 [1,13] (by decide +kernel) y off790
  · exact fun y => cell 1812 1174 [1,10,12,9] (by decide +kernel) y off1174
  · exact fun y => cell 1814 600 [0,2,10,13] (by decide +kernel) y off600
  · exact fun y => cell 1814 844 [0,4,13] (by decide +kernel) y off844
  · exact fun y => cell 1814 1861 [0,4] (by decide +kernel) y off1861
  · exact fun y => cell 1814 1380 [0,4,12,7] (by decide +kernel) y off1380
  · exact fun y => cell 1814 1565 [0,10] (by decide +kernel) y off1565
  · exact fun y => cell 1814 796 [0,13] (by decide +kernel) y off796
  · exact fun y => cell 1814 661 [0,9,10,13] (by decide +kernel) y off661
  · exact fun y => cell 1814 1684 [0,9,10] (by decide +kernel) y off1684
  · exact fun y => cell 1814 916 [0,9,13] (by decide +kernel) y off916
  · exact fun y => cell 1814 1859 [2,4] (by decide +kernel) y off1859
  · exact fun y => cell 1814 1563 [2,10] (by decide +kernel) y off1563
  · exact fun y => cell 1814 850 [2,13] (by decide +kernel) y off850
  · exact fun y => cell 1814 1810 [2] (by decide +kernel) y off1810
  · exact fun y => cell 1814 1170 [9,2,10,12] (by decide +kernel) y off1170
  · exact fun y => cell 1814 1426 [9,2,12] (by decide +kernel) y off1426
  · exact fun y => cell 1814 839 [4,13] (by decide +kernel) y off839
  · exact fun y => cell 1814 1862 [4] (by decide +kernel) y off1862
  · exact fun y => cell 1814 1566 [10] (by decide +kernel) y off1566
  · exact fun y => cell 1814 790 [13] (by decide +kernel) y off790
  · exact fun y => cell 1814 1174 [9,10,12] (by decide +kernel) y off1174
  · exact fun y => cell 1826 840 [0,13,6] (by decide +kernel) y off840
  · exact fun y => cell 1826 616 [0,10,13] (by decide +kernel) y off616
  · exact fun y => cell 1826 872 [0,13] (by decide +kernel) y off872
  · exact fun y => cell 1826 1896 [0] (by decide +kernel) y off1896
  · exact fun y => cell 1826 1768 [0,9,10] (by decide +kernel) y off1768
  · exact fun y => cell 1826 2016 [0,9] (by decide +kernel) y off2016
  · exact fun y => cell 1826 1904 [0,5] (by decide +kernel) y off1904
  · exact fun y => cell 1826 1380 [0,3,12] (by decide +kernel) y off1380
  · exact fun y => cell 1826 1859 [6] (by decide +kernel) y off1859
  · exact fun y => cell 1826 714 [9,10,13,6] (by decide +kernel) y off714
  · exact fun y => cell 1826 1731 [9,10,6] (by decide +kernel) y off1731
  · exact fun y => cell 1826 1986 [9,6] (by decide +kernel) y off1986
  · exact fun y => cell 1826 1579 [10] (by decide +kernel) y off1579
  · exact fun y => cell 1826 803 [13] (by decide +kernel) y off803
  · exact fun y => cell 1826 682 [9,10,13] (by decide +kernel) y off682
  · exact fun y => cell 1826 1698 [9,10] (by decide +kernel) y off1698
  · exact fun y => cell 1826 930 [9,13] (by decide +kernel) y off930
  · exact fun y => cell 1826 602 [10,13,5,6] (by decide +kernel) y off602
  · exact fun y => cell 1826 1563 [10,5,6] (by decide +kernel) y off1563
  · exact fun y => cell 1826 850 [13,5,6] (by decide +kernel) y off850
  · exact fun y => cell 1826 1810 [5,6] (by decide +kernel) y off1810
  · exact fun y => cell 1826 1426 [9,12,5,6] (by decide +kernel) y off1426
  · exact fun y => cell 1826 1594 [10,5] (by decide +kernel) y off1594
  · exact fun y => cell 1826 818 [13,5] (by decide +kernel) y off818
  · exact fun y => cell 1826 1202 [9,10,12,5] (by decide +kernel) y off1202
  · exact fun y => cell 1828 840 [2,13,6] (by decide +kernel) y off840
  · exact fun y => cell 1828 616 [2,10,13] (by decide +kernel) y off616
  · exact fun y => cell 1828 1896 [2] (by decide +kernel) y off1896
  · exact fun y => cell 1828 588 [10,13,6] (by decide +kernel) y off588
  · exact fun y => cell 1828 1861 [6] (by decide +kernel) y off1861
  · exact fun y => cell 1828 1636 [10] (by decide +kernel) y off1636
  · exact fun y => cell 1828 1380 [12] (by decide +kernel) y off1380
  · exact fun y => cell 1830 840 [0,2,13,6] (by decide +kernel) y off840
  · exact fun y => cell 1830 616 [0,2,10,13] (by decide +kernel) y off616
  · exact fun y => cell 1830 1861 [0,6] (by decide +kernel) y off1861
  · exact fun y => cell 1830 1636 [0,10] (by decide +kernel) y off1636
  · exact fun y => cell 1830 1380 [0,12] (by decide +kernel) y off1380
  · exact fun y => cell 1830 682 [9,2,10,13] (by decide +kernel) y off682
  · exact fun y => cell 1830 1698 [9,2,10] (by decide +kernel) y off1698
  · exact fun y => cell 1830 930 [9,2,13] (by decide +kernel) y off930
  · exact fun y => cell 1830 850 [2,13,5,6] (by decide +kernel) y off850
  · exact fun y => cell 1830 1810 [2,5,6] (by decide +kernel) y off1810
  · exact fun y => cell 1830 818 [2,13,5] (by decide +kernel) y off818
  · exact fun y => cell 1830 1862 [6] (by decide +kernel) y off1862
  · exact fun y => cell 1830 1582 [10] (by decide +kernel) y off1582
  · exact fun y => cell 1830 678 [9,10,13] (by decide +kernel) y off678
  · exact fun y => cell 1830 790 [13,5,6] (by decide +kernel) y off790
  · exact fun y => cell 1842 872 [0,4,13] (by decide +kernel) y off872
  · exact fun y => cell 1842 1896 [0,4] (by decide +kernel) y off1896
  · exact fun y => cell 1842 600 [0,10,13,6] (by decide +kernel) y off600
  · exact fun y => cell 1842 1880 [0,6] (by decide +kernel) y off1880
  · exact fun y => cell 1842 888 [0,13] (by decide +kernel) y off888
  · exact fun y => cell 1842 1904 [0] (by decide +kernel) y off1904
  · exact fun y => cell 1842 1776 [0,9,10] (by decide +kernel) y off1776
  · exact fun y => cell 1842 1380 [0,3,4,12] (by decide +kernel) y off1380
  · exact fun y => cell 1842 586 [10,4,13,6] (by decide +kernel) y off586
  · exact fun y => cell 1842 1579 [10,4] (by decide +kernel) y off1579
  · exact fun y => cell 1842 803 [4,13] (by decide +kernel) y off803
  · exact fun y => cell 1842 682 [9,10,4,13] (by decide +kernel) y off682
  · exact fun y => cell 1842 1698 [9,10,4] (by decide +kernel) y off1698
  · exact fun y => cell 1842 930 [9,4,13] (by decide +kernel) y off930
  · exact fun y => cell 1842 1563 [10,6] (by decide +kernel) y off1563
  · exact fun y => cell 1842 850 [13,6] (by decide +kernel) y off850
  · exact fun y => cell 1842 1810 [6] (by decide +kernel) y off1810
  · exact fun y => cell 1842 1170 [9,10,12,6] (by decide +kernel) y off1170
  · exact fun y => cell 1842 1426 [9,12,6] (by decide +kernel) y off1426
  · exact fun y => cell 1842 571 [10,13] (by decide +kernel) y off571
  · exact fun y => cell 1842 1594 [10] (by decide +kernel) y off1594
  · exact fun y => cell 1842 818 [13] (by decide +kernel) y off818
  · exact fun y => cell 1842 1202 [9,10,12] (by decide +kernel) y off1202
  · exact fun y => cell 1844 840 [2,4,13,6] (by decide +kernel) y off840
  · exact fun y => cell 1844 616 [2,10,4,13] (by decide +kernel) y off616
  · exact fun y => cell 1844 1896 [2,4] (by decide +kernel) y off1896
  · exact fun y => cell 1844 600 [2,10,13,6] (by decide +kernel) y off600
  · exact fun y => cell 1844 1904 [2] (by decide +kernel) y off1904
  · exact fun y => cell 1844 588 [10,4,13,6] (by decide +kernel) y off588
  · exact fun y => cell 1844 1636 [10,4] (by decide +kernel) y off1636
  · exact fun y => cell 1844 1380 [4,12] (by decide +kernel) y off1380
  · exact fun y => cell 1844 661 [9,10,13,6] (by decide +kernel) y off661
  · exact fun y => cell 1844 1684 [9,10,6] (by decide +kernel) y off1684
  · exact fun y => cell 1844 916 [9,13,6] (by decide +kernel) y off916
  · exact fun y => cell 1844 1596 [10] (by decide +kernel) y off1596
  · exact fun y => cell 1844 692 [9,10,13] (by decide +kernel) y off692
  · exact fun y => cell 1844 850 [1,2,13,6] (by decide +kernel) y off850
  · exact fun y => cell 1844 1810 [1,2,6] (by decide +kernel) y off1810
  · exact fun y => cell 1844 818 [1,2,13] (by decide +kernel) y off818
  · exact fun y => cell 1844 790 [1,13,6] (by decide +kernel) y off790
  · exact fun y => cell 1938 712 [0,10,4,13] (by decide +kernel) y off712
  · exact fun y => cell 1938 600 [0,8,10,13] (by decide +kernel) y off600
  · exact fun y => cell 1938 1880 [0,8] (by decide +kernel) y off1880
  · exact fun y => cell 1938 2000 [0] (by decide +kernel) y off2000
  · exact fun y => cell 1938 796 [0,8,3,13] (by decide +kernel) y off796
  · exact fun y => cell 1938 1684 [0,10,3] (by decide +kernel) y off1684
  · exact fun y => cell 1938 916 [0,3,13] (by decide +kernel) y off916
  · exact fun y => cell 1938 586 [8,10,4,13] (by decide +kernel) y off586
  · exact fun y => cell 1938 1859 [8,4] (by decide +kernel) y off1859
  · exact fun y => cell 1938 1986 [4] (by decide +kernel) y off1986
  · exact fun y => cell 1938 1698 [10,4,7] (by decide +kernel) y off1698
  · exact fun y => cell 1938 930 [4,13,7] (by decide +kernel) y off930
  · exact fun y => cell 1938 850 [8,13] (by decide +kernel) y off850
  · exact fun y => cell 1938 1810 [8] (by decide +kernel) y off1810
  · exact fun y => cell 1938 1170 [10,12] (by decide +kernel) y off1170
  · exact fun y => cell 1938 1426 [12] (by decide +kernel) y off1426
  · exact fun y => cell 1938 790 [8,3,13] (by decide +kernel) y off790
  · exact fun y => cell 1940 712 [2,10,4,13] (by decide +kernel) y off712
  · exact fun y => cell 1940 600 [8,2,10,13] (by decide +kernel) y off600
  · exact fun y => cell 1940 1880 [8,2] (by decide +kernel) y off1880
  · exact fun y => cell 1940 728 [2,10,13] (by decide +kernel) y off728
  · exact fun y => cell 1940 1752 [2,10] (by decide +kernel) y off1752
  · exact fun y => cell 1940 984 [2,13] (by decide +kernel) y off984
  · exact fun y => cell 1940 2000 [2] (by decide +kernel) y off2000
  · exact fun y => cell 1940 844 [8,4,13] (by decide +kernel) y off844
  · exact fun y => cell 1940 1861 [8,4] (by decide +kernel) y off1861
  · exact fun y => cell 1940 1733 [10,4] (by decide +kernel) y off1733
  · exact fun y => cell 1940 965 [4,13] (by decide +kernel) y off965
  · exact fun y => cell 1940 1988 [4] (by decide +kernel) y off1988
  · exact fun y => cell 1940 1380 [8,4,12,7] (by decide +kernel) y off1380
  · exact fun y => cell 1940 796 [8,13] (by decide +kernel) y off796
  · exact fun y => cell 1940 661 [10,13] (by decide +kernel) y off661
  · exact fun y => cell 1940 1684 [10] (by decide +kernel) y off1684
  · exact fun y => cell 1940 916 [13] (by decide +kernel) y off916
  · exact fun y => cell 1940 1986 [1,2,4] (by decide +kernel) y off1986
  · exact fun y => cell 1940 850 [8,1,2,13] (by decide +kernel) y off850
  · exact fun y => cell 1940 1810 [8,1,2] (by decide +kernel) y off1810
  · exact fun y => cell 1940 1170 [1,2,10,12] (by decide +kernel) y off1170
  · exact fun y => cell 1940 1426 [1,2,12] (by decide +kernel) y off1426
  · exact fun y => cell 1940 790 [8,1,13] (by decide +kernel) y off790
  · exact fun y => cell 1940 1174 [1,10,12] (by decide +kernel) y off1174
  · exact fun y => cell 1954 872 [0,8,13] (by decide +kernel) y off872
  · exact fun y => cell 1954 1896 [0,8] (by decide +kernel) y off1896
  · exact fun y => cell 1954 1768 [0,10] (by decide +kernel) y off1768
  · exact fun y => cell 1954 1000 [0,13] (by decide +kernel) y off1000
  · exact fun y => cell 1954 2016 [0] (by decide +kernel) y off2016
  · exact fun y => cell 1954 2000 [0,5,6] (by decide +kernel) y off2000
  · exact fun y => cell 1954 1380 [0,8,3,12] (by decide +kernel) y off1380
  · exact fun y => cell 1954 586 [8,10,13,6] (by decide +kernel) y off586
  · exact fun y => cell 1954 1859 [8,6] (by decide +kernel) y off1859
  · exact fun y => cell 1954 714 [10,13,6] (by decide +kernel) y off714
  · exact fun y => cell 1954 1731 [10,6] (by decide +kernel) y off1731
  · exact fun y => cell 1954 963 [13,6] (by decide +kernel) y off963
  · exact fun y => cell 1954 1986 [6] (by decide +kernel) y off1986
  · exact fun y => cell 1954 803 [8,13] (by decide +kernel) y off803
  · exact fun y => cell 1954 682 [10,13] (by decide +kernel) y off682
  · exact fun y => cell 1954 1698 [10] (by decide +kernel) y off1698
  · exact fun y => cell 1954 930 [13] (by decide +kernel) y off930
  · exact fun y => cell 1954 850 [8,13,5,6] (by decide +kernel) y off850
  · exact fun y => cell 1954 1810 [8,5,6] (by decide +kernel) y off1810
  · exact fun y => cell 1954 1170 [10,12,5,6] (by decide +kernel) y off1170
  · exact fun y => cell 1954 1426 [12,5,6] (by decide +kernel) y off1426
  · exact fun y => cell 1954 818 [8,13,5] (by decide +kernel) y off818
  · exact fun y => cell 1954 1202 [10,12,5] (by decide +kernel) y off1202
  · exact fun y => cell 1956 840 [8,2,13,6] (by decide +kernel) y off840
  · exact fun y => cell 1956 616 [8,2,10,13] (by decide +kernel) y off616
  · exact fun y => cell 1956 1896 [8,2] (by decide +kernel) y off1896
  · exact fun y => cell 1956 2016 [2] (by decide +kernel) y off2016
  · exact fun y => cell 1956 588 [8,10,13,6] (by decide +kernel) y off588
  · exact fun y => cell 1956 1861 [8,6] (by decide +kernel) y off1861
  · exact fun y => cell 1956 1988 [6] (by decide +kernel) y off1988
  · exact fun y => cell 1956 1380 [8,12] (by decide +kernel) y off1380
  · exact fun y => cell 1956 661 [10,13,5,6] (by decide +kernel) y off661
  · exact fun y => cell 1956 1684 [10,5,6] (by decide +kernel) y off1684
  · exact fun y => cell 1956 916 [13,5,6] (by decide +kernel) y off916
  · exact fun y => cell 1956 692 [10,13,5] (by decide +kernel) y off692
  · exact fun y => cell 1956 682 [1,2,10,13] (by decide +kernel) y off682
  · exact fun y => cell 1956 1698 [1,2,10] (by decide +kernel) y off1698
  · exact fun y => cell 1956 930 [1,2,13] (by decide +kernel) y off930
  · exact path 0 4 10 6
  · exact path 0 4 13 6
  · exact path 0 5 9 2
  · exact path 0 6 2 4
  · exact path 0 6 2 9
  · exact path 0 8 2 10
  · exact path 0 8 13 10
  · exact path 0 9 5 2
  · exact path 0 10 2 1
  · exact path 0 10 2 8
  · exact path 0 12 2 5
  · exact path 0 12 2 9
  · exact path 0 12 2 13
  · exact path 0 12 6 13
  · exact path 0 12 10 13
  · exact path 0 13 2 12
  · exact path 1 4 8 6
  · exact path 1 4 12 6
  · exact path 1 6 12 4
  · exact path 1 8 0 10
  · exact path 1 8 4 10
  · exact path 1 8 12 10
  · exact path 1 10 12 8
  · exact path 1 13 4 12
  · exact path 2 4 0 9
  · exact path 2 6 0 4
  · exact path 2 6 0 8
  · exact path 2 6 9 14
  · exact path 2 8 0 5
  · exact path 2 10 0 4
  · exact path 2 10 0 8
  · exact path 2 10 9 14
  · exact path 2 12 0 5
  · exact path 2 12 0 9
  · exact path 2 13 0 4
  · exact path 2 13 0 8
  · exact path 2 13 5 7
  · exact path 2 13 9 11
  · exact path 3 1 13 6
  · exact path 3 1 13 10
  · exact path 3 6 12 4
  · exact path 4 8 6 10
  · exact path 4 10 6 8
  · exact path 4 12 2 13
  · exact path 4 12 6 9
  · exact path 4 12 6 13
  · exact path 4 12 10 13
  · exact path 4 13 6 12
  · exact path 5 8 0 10
  · exact path 5 8 12 10
  · exact path 5 10 12 8
  · exact path 6 0 4 9
  · exact path 6 0 9 14
  · exact path 6 2 4 12
  · exact path 6 8 9 14
  · exact path 6 10 4 12
  · exact path 6 12 4 9
  · exact path 6 13 4 8
  · exact path 6 13 9 11
  · exact path 7 5 13 10
  · exact path 7 10 12 8
  · exact path 8 6 10 9
  · exact path 8 12 2 13
  · exact path 8 12 6 13
  · exact path 8 12 10 13
  · exact path 9 13 4 12
  · exact path 10 0 1 14
  · exact path 10 2 8 12
  · exact path 10 6 5 14
  · exact path 10 6 8 12
  · exact path 12 1 9 13
  · exact path 12 3 9 13
end Choice805.Orbit
