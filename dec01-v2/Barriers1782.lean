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
  205163983024656, 171143312192016, 186601419584016, 171147840934416, 186605193351696, 205155677196816, 186609722278416, 205159451148816, 171139535290896, 171147842040066, 186605194457346, 205155678302466, 186609723199746, 205159452070146, 171139536212226, 205163980996866, 171143310164226, 186601417556226, 186609724305441, 205159453175841, 171139537317921, 205163981918241, 171143311085601, 186601418477601, 171147840012321, 186605192429601, 205155676274721, 205163983024656, 188667281092896, 148896472117776, 132399770186016, 205150245839376, 188653543907616, 92615224025616, 76118522093856, 148868997747216, 132372295815456, 92601486840336, 76104784908576, 205163979670851, 188667277739091, 148896468763971, 132399766832211, 205136505300291, 188639803368531, 36333972579651, 19837270647891, 148855257208131, 132358555276371, 36320235394371, 19823533462611, 205150239131766, 188653537200006, 92615217318006, 76118515386246, 205136501946486, 188639800014726, 36333969225846, 19837267294086, 92574005762166, 76077303830406, 36306494855286, 19809792923526, 148868987685801, 132372285754041, 92601476778921, 76104774847161, 148855250500521, 132358548568761, 36320228686761, 19823526755001, 92574002408361, 76077300476601, 36306491501481, 19809789569721]
private def backward : Fin 75 → Nat := ![
  205163983024656, 186601419584016, 171143312192016, 186609722278416, 171139535290896, 205159451148816, 171147840934416, 205155677196816, 186605193351696, 186609724305441, 171139537317921, 205159453175841, 171147840012321, 205155676274721, 186605192429601, 205163981918241, 186601418477601, 171143311085601, 171147842040066, 205155678302466, 186605194457346, 205163980996866, 186601417556226, 171143310164226, 186609723199746, 171139536212226, 205159452070146, 205163983024656, 188667281092896, 148896472117776, 132399770186016, 205150245839376, 188653543907616, 148868997747216, 132372295815456, 92615224025616, 76118522093856, 92601486840336, 76104784908576, 205163979670851, 188667277739091, 148896468763971, 132399766832211, 205150239131766, 188653537200006, 148868987685801, 132372285754041, 92615217318006, 76118515386246, 92601476778921, 76104774847161, 205136505300291, 188639803368531, 148855257208131, 132358555276371, 205136501946486, 188639800014726, 148855250500521, 132358548568761, 92574005762166, 76077303830406, 92574002408361, 76077300476601, 36333972579651, 19837270647891, 36320235394371, 19823533462611, 36333969225846, 19837267294086, 36320228686761, 19823526755001, 36306494855286, 19809792923526, 36306491501481, 19809789569721]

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
  5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5942266788164415747065201467568364708639387823939645127940098149787, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 6574140538175758867252709633670387302552758396342939795465964015003, 5771455720643167334588248455155460306718261681066544110830979829147, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5751542534983057312321698216506260936482732219167086178599900204443, 5731642204827301373669365412201023844001597633138546905431476194715, 5942266788164415747065201467568364708639387823939645127940098149787, 5942266788164415747065201467568364708639387823939645127940098149787, 5753200895829370310132395891526836571161682307405371338570303196571, 6574140538175758867252709633670387302552758396342939795465964015003, 5751709665955312850390375726317548755028990188948676995223336177051, 5758175978368309303564488916588563475198532572120226818481512172955, 5731644715816264472290995180674748802655184826870858516308555124123, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 6152891371501530120461037522935705573277178014740743350448720104859, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5751542534983057312321698216506260936482732219167086178599900204443, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 6574140538175758867252709633670387302552758396342939795465964015003, 5751542544398709915401719362259945071294231843320619345295951973787, 6574140538175758867252709633670387302552758396342939795465964015003, 5751696810450958778468171390620809985163350804021385884986151194011, 5758175978368309303564488916588563637457809401333590210059522461083, 5731644615383211391931749261662414166163184381568220541403961675163, 5731642204827301373669365412201023844001597633138546905431476194715, 6152891371501530120461037522935705573277178014740743350448720104859, 6152891371501530120461037522935705573277178014740743350448720104859, 5754859256675683307943093566547412205840632395643656498540706188699, 6152891371501530120461037522935705573277178014740743350448720104859, 5754859256675683307943093566547412205840632395643656498540706188699, 5731642204827301397053391609495470859779108615025802003082417458587, 5731645921093932137954680725765105332717263798284397528243713265051, 6363515954838644493856873578303046437914968205541841572957342059931, 5756671883574245168820243269928852754388701444582708198201308401051, 5738275657628205979684190356684234025417653101188848260834610564507, 5731646121961187670331141388602619450045372886001948578094598507931, 5738429923680454842750642385045098777027495232676251408946799496603, 5731645921093932137956821727972593171528578257847124753645675400603, 5731646322853154693756858665567555823788441418876566853757358755227, 5731642204827314842868512202891297473008769557955474268124764097947, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 5731642204827301373669365412201023844001597633138546905431476194715, 6363515954838644493856873578303046437914968205541841572957342059931, 5731642204827301373669365412201023844001597633138546905431476194715, 5942266788164415747065201467568364708639387823939645127940098149787, 5942266788164415747065201467568364708639387823939645127940098149787, 5753355161881619173198847919887701485030801268106137878260502416795, 5731642204827301373669365412201023844001597633138546905431476194715, 5942266788164415747065201467568364708639387823939645127940098149787, 5942266788164415747065201467568364708639387823939645127940098149787, 5753200895829370310132395891526836571161682307405371338570303196571, 6784765121512873240648545689037728167190548587144038017974585970075, 5753355171297271776278869065641385619842300892259671044956554186139, 5759988605266871164441638619970004023746601621059278518142114385307, 5731644715823017030790771477429221368810529283050357945564383333787, 5731642204827301373669365412201023844001597633138546905431476194715, 6363515954838644493856873578303046437914968205541841572957342059931, 6363515954838644493856873578303046437914968205541841572957342059931, 5756517617521996305753791241567987840519582483881941658511109180827, 6995389704849987614044381744405069031828338777945136240483207925147, 5754859266091335911023114712301096340652132019797189665236757958043, 5741592379320831975305585706725385254210734070362077732880913976731, 5731645921106239992792415288689238732389800794529604526446576323995, 6363515954838644493856873578303046437914968205541841572957342059931, 5756517617521996305753791241567987840519582483881941658511109180827, 5733454831725863255007538038215105409660531169318924271853144296859, 5731645921093980028463347164725848375933344805394372301540894887323, 5740242562348582454554815245956838495423292317161290136087591046555, 5731645921093980028465488166933336214702569303621396597596286799259, 5731646322877722512896365076996541972527203464163660144811432136091, 5731642204827315217012931359603109147149901820017147238930991992219, 5731642204827301373669365412201023844001597633138546905431476194715, 6152891371501530120461037522935705573277178014740743350448720104859, 6995389704849987614044381744405069031828338777945136240483207925147, 5755026387647938846011771076358700024386890365425247315164142161307, 6995389704849987614044381744405069031828338777945136240483207925147, 5755013532143584774089566740661961254521250980497956204926957178267, 5741746645373080838372037735086250046385395409152821728887605480859, 5731646121973543415674866159506207576823271687588858405854042836379, 7206014288187101987440217799772409896466128968746234462991829880219, 5756671892989897771900264415682536889200201068736241364897360170395, 5743559284041208450176210595997989764781192493637860456028397030811, 5731646121973591306183532598466950619997262733363130249804654235035, 5745217642533608288447893160594726694275881850326700814811181534619, 5731645921093932137959141136141669255560231948347253448055403761051, 5731646724612377249103031011106595092386036438313340273395484773787, 5731642204827314842868512202891297473008769562723957611178708356507, 6995389704849987614044381744405069031828338777945136240483207925147, 5774772442335793330209643805196611576076161857543114430771785813403, 5761492700060935299185884266629714744556432748596797138422318157211, 5731644916695875750009039612208363207949878256612592168516922559899, 5761492700060935299185884266629714906815709577810160530000328445339, 5731644816262822669649793693196028571457877811309954193612329110939, 5731646523732765971474903097101170229083134848618300505965726191003, 5731642204827315591157353304078211821079589436267613186290518248859, 5763305326959497160063033970011155293104501797535848838082920369563, 5731644916702628308508815908962835774105222712792091597772750769563, 5731646523757333790614409508530156377821896893905393797019799571867, 5731642204827315965301772460790023495220721698329286157096746143131, 5731646925491988526821075442640209497680729868055073925603852209563, 5731642204827315591157353304078211821079589441036096529344462507419, 5731642204827317836023852911733393502829250628604742655571151736219, 5731642204827301373669365412201252305063373165557444839010527552539]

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
def usedChart : S := board 1782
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
def atoms : List Atom := [(1,true), (1,false), (2,true), (2,false), (4,true), (4,false), (5,true), (5,false), (6,true), (7,true), (7,false), (8,false), (9,true), (10,true), (10,false), (11,false)]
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

private def flag (mask : BitVec 16) (x : BitVec 4) : Bool :=
  ((mask >>> (x.zeroExtend 16)) &&& 1) == 1

private theorem gridClosed {a b : Nat} (p : Fin a → Nat) (n : Fin b → Nat)
    (masks : Fin a → Fin b → BitVec 16)
    (cells : ∀ i j, ∀ z ∈ atoms, value (board (p i)) z=true →
      value (board (n j)) z=false → flag (masks i j) (code z)=true)
    (contra : ∀ f : Fin a → Fin b → BitVec 4, (∀ i j, flag (masks i j) (f i j)=true) →
      (∀ i j k h, f i j=f k h → f i h=f i j ∧ f k j=f i j) → False) :
    Forced ((List.ofFn p).map board) ((List.ofFn n).map board) := by
  intro t nd allow hit miss
  apply contra (fun i j => cell t (board (p i)) (board (n j)))
  · intro i j
    apply makes t allow _ _ (hit _ ?_) (miss _ ?_) (fun z => flag (masks i j) z=true) (cells i j)
    · exact List.mem_map.mpr ⟨p i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
    · exact List.mem_map.mpr ⟨n j,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩
  · intro i j k h
    exact linked t nd allow _ _ _ _
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def p0 : Fin 6 → Nat := ![585,596,610,694,1142,1206]
private def n0 : Fin 15 → Nat := ![95,115,116,118,182,231,586,588,600,609,1109,1122,1217,1575,1684]
private def bits0 : Fin 6 → Fin 15 → BitVec 16 := ![![4138,4258,4264,4266,5546,5258,2,8,32,128,20520,20610,21504,16778,17704],![4098,4230,4224,4226,5506,5266,22,16,4,148,20480,20630,21524,16786,17664],![4200,4128,4137,4136,5416,5128,64,73,97,1,20585,20480,21569,16648,17769],![4672,4612,4609,4608,4096,4112,596,593,581,533,21057,21012,20565,16912,16449],![8256,8196,8193,8192,9472,9232,8276,8273,8261,8213,65,20,1109,272,1345],![8768,8708,8705,8704,8192,8208,8788,8785,8773,8725,577,532,85,528,65]]
theorem force0 : Forced ((List.ofFn p0).map board) ((List.ofFn n0).map board) := by
  apply gridClosed p0 n0 bits0 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4138 (f 0 0)=true := hit 0 0
  have h0_1 : flag 4258 (f 0 1)=true := hit 0 1
  have h0_2 : flag 4264 (f 0 2)=true := hit 0 2
  have h0_3 : flag 4266 (f 0 3)=true := hit 0 3
  have h0_4 : flag 5546 (f 0 4)=true := hit 0 4
  have h0_5 : flag 5258 (f 0 5)=true := hit 0 5
  have h0_6 : flag 2 (f 0 6)=true := hit 0 6
  have h0_7 : flag 8 (f 0 7)=true := hit 0 7
  have h0_8 : flag 32 (f 0 8)=true := hit 0 8
  have h0_9 : flag 128 (f 0 9)=true := hit 0 9
  have h0_10 : flag 20520 (f 0 10)=true := hit 0 10
  have h0_11 : flag 20610 (f 0 11)=true := hit 0 11
  have h0_12 : flag 21504 (f 0 12)=true := hit 0 12
  have h0_13 : flag 16778 (f 0 13)=true := hit 0 13
  have h0_14 : flag 17704 (f 0 14)=true := hit 0 14
  have h1_0 : flag 4098 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4230 (f 1 1)=true := hit 1 1
  have h1_2 : flag 4224 (f 1 2)=true := hit 1 2
  have h1_3 : flag 4226 (f 1 3)=true := hit 1 3
  have h1_4 : flag 5506 (f 1 4)=true := hit 1 4
  have h1_5 : flag 5266 (f 1 5)=true := hit 1 5
  have h1_6 : flag 22 (f 1 6)=true := hit 1 6
  have h1_7 : flag 16 (f 1 7)=true := hit 1 7
  have h1_8 : flag 4 (f 1 8)=true := hit 1 8
  have h1_9 : flag 148 (f 1 9)=true := hit 1 9
  have h1_10 : flag 20480 (f 1 10)=true := hit 1 10
  have h1_11 : flag 20630 (f 1 11)=true := hit 1 11
  have h1_12 : flag 21524 (f 1 12)=true := hit 1 12
  have h1_13 : flag 16786 (f 1 13)=true := hit 1 13
  have h1_14 : flag 17664 (f 1 14)=true := hit 1 14
  have h2_0 : flag 4200 (f 2 0)=true := hit 2 0
  have h2_1 : flag 4128 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4137 (f 2 2)=true := hit 2 2
  have h2_3 : flag 4136 (f 2 3)=true := hit 2 3
  have h2_4 : flag 5416 (f 2 4)=true := hit 2 4
  have h2_5 : flag 5128 (f 2 5)=true := hit 2 5
  have h2_6 : flag 64 (f 2 6)=true := hit 2 6
  have h2_7 : flag 73 (f 2 7)=true := hit 2 7
  have h2_8 : flag 97 (f 2 8)=true := hit 2 8
  have h2_9 : flag 1 (f 2 9)=true := hit 2 9
  have h2_10 : flag 20585 (f 2 10)=true := hit 2 10
  have h2_11 : flag 20480 (f 2 11)=true := hit 2 11
  have h2_12 : flag 21569 (f 2 12)=true := hit 2 12
  have h2_13 : flag 16648 (f 2 13)=true := hit 2 13
  have h2_14 : flag 17769 (f 2 14)=true := hit 2 14
  have h3_0 : flag 4672 (f 3 0)=true := hit 3 0
  have h3_1 : flag 4612 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4609 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4608 (f 3 3)=true := hit 3 3
  have h3_4 : flag 4096 (f 3 4)=true := hit 3 4
  have h3_5 : flag 4112 (f 3 5)=true := hit 3 5
  have h3_6 : flag 596 (f 3 6)=true := hit 3 6
  have h3_7 : flag 593 (f 3 7)=true := hit 3 7
  have h3_8 : flag 581 (f 3 8)=true := hit 3 8
  have h3_9 : flag 533 (f 3 9)=true := hit 3 9
  have h3_10 : flag 21057 (f 3 10)=true := hit 3 10
  have h3_11 : flag 21012 (f 3 11)=true := hit 3 11
  have h3_12 : flag 20565 (f 3 12)=true := hit 3 12
  have h3_13 : flag 16912 (f 3 13)=true := hit 3 13
  have h3_14 : flag 16449 (f 3 14)=true := hit 3 14
  have h4_0 : flag 8256 (f 4 0)=true := hit 4 0
  have h4_1 : flag 8196 (f 4 1)=true := hit 4 1
  have h4_2 : flag 8193 (f 4 2)=true := hit 4 2
  have h4_3 : flag 8192 (f 4 3)=true := hit 4 3
  have h4_4 : flag 9472 (f 4 4)=true := hit 4 4
  have h4_5 : flag 9232 (f 4 5)=true := hit 4 5
  have h4_6 : flag 8276 (f 4 6)=true := hit 4 6
  have h4_7 : flag 8273 (f 4 7)=true := hit 4 7
  have h4_8 : flag 8261 (f 4 8)=true := hit 4 8
  have h4_9 : flag 8213 (f 4 9)=true := hit 4 9
  have h4_10 : flag 65 (f 4 10)=true := hit 4 10
  have h4_11 : flag 20 (f 4 11)=true := hit 4 11
  have h4_12 : flag 1109 (f 4 12)=true := hit 4 12
  have h4_13 : flag 272 (f 4 13)=true := hit 4 13
  have h4_14 : flag 1345 (f 4 14)=true := hit 4 14
  have h5_0 : flag 8768 (f 5 0)=true := hit 5 0
  have h5_1 : flag 8708 (f 5 1)=true := hit 5 1
  have h5_2 : flag 8705 (f 5 2)=true := hit 5 2
  have h5_3 : flag 8704 (f 5 3)=true := hit 5 3
  have h5_4 : flag 8192 (f 5 4)=true := hit 5 4
  have h5_5 : flag 8208 (f 5 5)=true := hit 5 5
  have h5_6 : flag 8788 (f 5 6)=true := hit 5 6
  have h5_7 : flag 8785 (f 5 7)=true := hit 5 7
  have h5_8 : flag 8773 (f 5 8)=true := hit 5 8
  have h5_9 : flag 8725 (f 5 9)=true := hit 5 9
  have h5_10 : flag 577 (f 5 10)=true := hit 5 10
  have h5_11 : flag 532 (f 5 11)=true := hit 5 11
  have h5_12 : flag 85 (f 5 12)=true := hit 5 12
  have h5_13 : flag 528 (f 5 13)=true := hit 5 13
  have h5_14 : flag 65 (f 5 14)=true := hit 5 14
  have r0_0_1_1 := rect 0 0 1 1
  have r0_1_1_0 := rect 0 1 1 0
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_0_1_4 := rect 0 0 1 4
  have r0_4_1_0 := rect 0 4 1 0
  have r0_0_1_5 := rect 0 0 1 5
  have r0_5_1_0 := rect 0 5 1 0
  have r0_0_1_6 := rect 0 0 1 6
  have r0_6_1_0 := rect 0 6 1 0
  have r0_0_1_10 := rect 0 0 1 10
  have r0_10_1_0 := rect 0 10 1 0
  have r0_0_1_11 := rect 0 0 1 11
  have r0_11_1_0 := rect 0 11 1 0
  have r0_0_1_12 := rect 0 0 1 12
  have r0_12_1_0 := rect 0 12 1 0
  have r0_0_1_13 := rect 0 0 1 13
  have r0_13_1_0 := rect 0 13 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_1_1_4 := rect 0 1 1 4
  have r0_4_1_1 := rect 0 4 1 1
  have r0_1_1_5 := rect 0 1 1 5
  have r0_5_1_1 := rect 0 5 1 1
  have r0_1_1_6 := rect 0 1 1 6
  have r0_6_1_1 := rect 0 6 1 1
  have r0_1_1_9 := rect 0 1 1 9
  have r0_9_1_1 := rect 0 9 1 1
  have r0_1_1_10 := rect 0 1 1 10
  have r0_10_1_1 := rect 0 10 1 1
  have r0_1_1_11 := rect 0 1 1 11
  have r0_11_1_1 := rect 0 11 1 1
  have r0_1_1_12 := rect 0 1 1 12
  have r0_12_1_1 := rect 0 12 1 1
  have r0_1_1_13 := rect 0 1 1 13
  have r0_13_1_1 := rect 0 13 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_2_1_4 := rect 0 2 1 4
  have r0_4_1_2 := rect 0 4 1 2
  have r0_2_1_5 := rect 0 2 1 5
  have r0_5_1_2 := rect 0 5 1 2
  have r0_2_1_9 := rect 0 2 1 9
  have r0_9_1_2 := rect 0 9 1 2
  have r0_2_1_10 := rect 0 2 1 10
  have r0_10_1_2 := rect 0 10 1 2
  have r0_2_1_11 := rect 0 2 1 11
  have r0_11_1_2 := rect 0 11 1 2
  have r0_2_1_12 := rect 0 2 1 12
  have r0_12_1_2 := rect 0 12 1 2
  have r0_2_1_13 := rect 0 2 1 13
  have r0_13_1_2 := rect 0 13 1 2
  have r0_3_1_4 := rect 0 3 1 4
  have r0_4_1_3 := rect 0 4 1 3
  have r0_3_1_5 := rect 0 3 1 5
  have r0_5_1_3 := rect 0 5 1 3
  have r0_3_1_6 := rect 0 3 1 6
  have r0_6_1_3 := rect 0 6 1 3
  have r0_3_1_9 := rect 0 3 1 9
  have r0_9_1_3 := rect 0 9 1 3
  have r0_3_1_10 := rect 0 3 1 10
  have r0_10_1_3 := rect 0 10 1 3
  have r0_3_1_11 := rect 0 3 1 11
  have r0_11_1_3 := rect 0 11 1 3
  have r0_3_1_12 := rect 0 3 1 12
  have r0_12_1_3 := rect 0 12 1 3
  have r0_3_1_13 := rect 0 3 1 13
  have r0_13_1_3 := rect 0 13 1 3
  have r0_4_1_5 := rect 0 4 1 5
  have r0_5_1_4 := rect 0 5 1 4
  have r0_4_1_6 := rect 0 4 1 6
  have r0_6_1_4 := rect 0 6 1 4
  have r0_4_1_9 := rect 0 4 1 9
  have r0_9_1_4 := rect 0 9 1 4
  have r0_4_1_10 := rect 0 4 1 10
  have r0_10_1_4 := rect 0 10 1 4
  have r0_4_1_11 := rect 0 4 1 11
  have r0_11_1_4 := rect 0 11 1 4
  have r0_4_1_12 := rect 0 4 1 12
  have r0_12_1_4 := rect 0 12 1 4
  have r0_4_1_13 := rect 0 4 1 13
  have r0_13_1_4 := rect 0 13 1 4
  have r0_4_1_14 := rect 0 4 1 14
  have r0_14_1_4 := rect 0 14 1 4
  have r0_5_1_6 := rect 0 5 1 6
  have r0_6_1_5 := rect 0 6 1 5
  have r0_5_1_9 := rect 0 5 1 9
  have r0_9_1_5 := rect 0 9 1 5
  have r0_5_1_10 := rect 0 5 1 10
  have r0_10_1_5 := rect 0 10 1 5
  have r0_5_1_11 := rect 0 5 1 11
  have r0_11_1_5 := rect 0 11 1 5
  have r0_5_1_12 := rect 0 5 1 12
  have r0_12_1_5 := rect 0 12 1 5
  have r0_5_1_13 := rect 0 5 1 13
  have r0_13_1_5 := rect 0 13 1 5
  have r0_5_1_14 := rect 0 5 1 14
  have r0_14_1_5 := rect 0 14 1 5
  have r0_6_1_11 := rect 0 6 1 11
  have r0_11_1_6 := rect 0 11 1 6
  have r0_6_1_13 := rect 0 6 1 13
  have r0_13_1_6 := rect 0 13 1 6
  have r0_9_1_11 := rect 0 9 1 11
  have r0_11_1_9 := rect 0 11 1 9
  have r0_9_1_13 := rect 0 9 1 13
  have r0_13_1_9 := rect 0 13 1 9
  have r0_10_1_11 := rect 0 10 1 11
  have r0_11_1_10 := rect 0 11 1 10
  have r0_10_1_12 := rect 0 10 1 12
  have r0_12_1_10 := rect 0 12 1 10
  have r0_10_1_13 := rect 0 10 1 13
  have r0_13_1_10 := rect 0 13 1 10
  have r0_10_1_14 := rect 0 10 1 14
  have r0_14_1_10 := rect 0 14 1 10
  have r0_11_1_12 := rect 0 11 1 12
  have r0_12_1_11 := rect 0 12 1 11
  have r0_11_1_13 := rect 0 11 1 13
  have r0_13_1_11 := rect 0 13 1 11
  have r0_11_1_14 := rect 0 11 1 14
  have r0_14_1_11 := rect 0 14 1 11
  have r0_12_1_13 := rect 0 12 1 13
  have r0_13_1_12 := rect 0 13 1 12
  have r0_12_1_14 := rect 0 12 1 14
  have r0_14_1_12 := rect 0 14 1 12
  have r0_13_1_14 := rect 0 13 1 14
  have r0_14_1_13 := rect 0 14 1 13
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_0_2_3 := rect 0 0 2 3
  have r0_3_2_0 := rect 0 3 2 0
  have r0_0_2_4 := rect 0 0 2 4
  have r0_4_2_0 := rect 0 4 2 0
  have r0_0_2_5 := rect 0 0 2 5
  have r0_5_2_0 := rect 0 5 2 0
  have r0_0_2_7 := rect 0 0 2 7
  have r0_7_2_0 := rect 0 7 2 0
  have r0_0_2_8 := rect 0 0 2 8
  have r0_8_2_0 := rect 0 8 2 0
  have r0_0_2_10 := rect 0 0 2 10
  have r0_10_2_0 := rect 0 10 2 0
  have r0_0_2_11 := rect 0 0 2 11
  have r0_11_2_0 := rect 0 11 2 0
  have r0_0_2_12 := rect 0 0 2 12
  have r0_12_2_0 := rect 0 12 2 0
  have r0_0_2_13 := rect 0 0 2 13
  have r0_13_2_0 := rect 0 13 2 0
  have r0_0_2_14 := rect 0 0 2 14
  have r0_14_2_0 := rect 0 14 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_1_2_4 := rect 0 1 2 4
  have r0_4_2_1 := rect 0 4 2 1
  have r0_1_2_5 := rect 0 1 2 5
  have r0_5_2_1 := rect 0 5 2 1
  have r0_1_2_8 := rect 0 1 2 8
  have r0_8_2_1 := rect 0 8 2 1
  have r0_1_2_10 := rect 0 1 2 10
  have r0_10_2_1 := rect 0 10 2 1
  have r0_1_2_11 := rect 0 1 2 11
  have r0_11_2_1 := rect 0 11 2 1
  have r0_1_2_12 := rect 0 1 2 12
  have r0_12_2_1 := rect 0 12 2 1
  have r0_1_2_14 := rect 0 1 2 14
  have r0_14_2_1 := rect 0 14 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_2_2_4 := rect 0 2 2 4
  have r0_4_2_2 := rect 0 4 2 2
  have r0_2_2_5 := rect 0 2 2 5
  have r0_5_2_2 := rect 0 5 2 2
  have r0_2_2_7 := rect 0 2 2 7
  have r0_7_2_2 := rect 0 7 2 2
  have r0_2_2_8 := rect 0 2 2 8
  have r0_8_2_2 := rect 0 8 2 2
  have r0_2_2_10 := rect 0 2 2 10
  have r0_10_2_2 := rect 0 10 2 2
  have r0_2_2_11 := rect 0 2 2 11
  have r0_11_2_2 := rect 0 11 2 2
  have r0_2_2_12 := rect 0 2 2 12
  have r0_12_2_2 := rect 0 12 2 2
  have r0_2_2_13 := rect 0 2 2 13
  have r0_13_2_2 := rect 0 13 2 2
  have r0_2_2_14 := rect 0 2 2 14
  have r0_14_2_2 := rect 0 14 2 2
  have r0_3_2_4 := rect 0 3 2 4
  have r0_4_2_3 := rect 0 4 2 3
  have r0_3_2_5 := rect 0 3 2 5
  have r0_5_2_3 := rect 0 5 2 3
  have r0_3_2_7 := rect 0 3 2 7
  have r0_7_2_3 := rect 0 7 2 3
  have r0_3_2_8 := rect 0 3 2 8
  have r0_8_2_3 := rect 0 8 2 3
  have r0_3_2_10 := rect 0 3 2 10
  have r0_10_2_3 := rect 0 10 2 3
  have r0_3_2_11 := rect 0 3 2 11
  have r0_11_2_3 := rect 0 11 2 3
  have r0_3_2_12 := rect 0 3 2 12
  have r0_12_2_3 := rect 0 12 2 3
  have r0_3_2_13 := rect 0 3 2 13
  have r0_13_2_3 := rect 0 13 2 3
  have r0_3_2_14 := rect 0 3 2 14
  have r0_14_2_3 := rect 0 14 2 3
  have r0_4_2_5 := rect 0 4 2 5
  have r0_5_2_4 := rect 0 5 2 4
  have r0_4_2_7 := rect 0 4 2 7
  have r0_7_2_4 := rect 0 7 2 4
  have r0_4_2_8 := rect 0 4 2 8
  have r0_8_2_4 := rect 0 8 2 4
  have r0_4_2_10 := rect 0 4 2 10
  have r0_10_2_4 := rect 0 10 2 4
  have r0_4_2_11 := rect 0 4 2 11
  have r0_11_2_4 := rect 0 11 2 4
  have r0_4_2_12 := rect 0 4 2 12
  have r0_12_2_4 := rect 0 12 2 4
  have r0_4_2_13 := rect 0 4 2 13
  have r0_13_2_4 := rect 0 13 2 4
  have r0_4_2_14 := rect 0 4 2 14
  have r0_14_2_4 := rect 0 14 2 4
  have r0_5_2_7 := rect 0 5 2 7
  have r0_7_2_5 := rect 0 7 2 5
  have r0_5_2_10 := rect 0 5 2 10
  have r0_10_2_5 := rect 0 10 2 5
  have r0_5_2_11 := rect 0 5 2 11
  have r0_11_2_5 := rect 0 11 2 5
  have r0_5_2_12 := rect 0 5 2 12
  have r0_12_2_5 := rect 0 12 2 5
  have r0_5_2_13 := rect 0 5 2 13
  have r0_13_2_5 := rect 0 13 2 5
  have r0_5_2_14 := rect 0 5 2 14
  have r0_14_2_5 := rect 0 14 2 5
  have r0_7_2_10 := rect 0 7 2 10
  have r0_10_2_7 := rect 0 10 2 7
  have r0_7_2_13 := rect 0 7 2 13
  have r0_13_2_7 := rect 0 13 2 7
  have r0_7_2_14 := rect 0 7 2 14
  have r0_14_2_7 := rect 0 14 2 7
  have r0_8_2_10 := rect 0 8 2 10
  have r0_10_2_8 := rect 0 10 2 8
  have r0_8_2_14 := rect 0 8 2 14
  have r0_14_2_8 := rect 0 14 2 8
  have r0_10_2_11 := rect 0 10 2 11
  have r0_11_2_10 := rect 0 11 2 10
  have r0_10_2_12 := rect 0 10 2 12
  have r0_12_2_10 := rect 0 12 2 10
  have r0_10_2_13 := rect 0 10 2 13
  have r0_13_2_10 := rect 0 13 2 10
  have r0_10_2_14 := rect 0 10 2 14
  have r0_14_2_10 := rect 0 14 2 10
  have r0_11_2_12 := rect 0 11 2 12
  have r0_12_2_11 := rect 0 12 2 11
  have r0_11_2_13 := rect 0 11 2 13
  have r0_13_2_11 := rect 0 13 2 11
  have r0_11_2_14 := rect 0 11 2 14
  have r0_14_2_11 := rect 0 14 2 11
  have r0_12_2_13 := rect 0 12 2 13
  have r0_13_2_12 := rect 0 13 2 12
  have r0_12_2_14 := rect 0 12 2 14
  have r0_14_2_12 := rect 0 14 2 12
  have r0_13_2_14 := rect 0 13 2 14
  have r0_14_2_13 := rect 0 14 2 13
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_0_3_4 := rect 0 0 3 4
  have r0_4_3_0 := rect 0 4 3 0
  have r0_0_3_5 := rect 0 0 3 5
  have r0_5_3_0 := rect 0 5 3 0
  have r0_0_3_10 := rect 0 0 3 10
  have r0_10_3_0 := rect 0 10 3 0
  have r0_0_3_11 := rect 0 0 3 11
  have r0_11_3_0 := rect 0 11 3 0
  have r0_0_3_12 := rect 0 0 3 12
  have r0_12_3_0 := rect 0 12 3 0
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r0_1_3_3 := rect 0 1 3 3
  have r0_3_3_1 := rect 0 3 3 1
  have r0_1_3_4 := rect 0 1 3 4
  have r0_4_3_1 := rect 0 4 3 1
  have r0_1_3_5 := rect 0 1 3 5
  have r0_5_3_1 := rect 0 5 3 1
  have r0_1_3_10 := rect 0 1 3 10
  have r0_10_3_1 := rect 0 10 3 1
  have r0_1_3_11 := rect 0 1 3 11
  have r0_11_3_1 := rect 0 11 3 1
  have r0_1_3_12 := rect 0 1 3 12
  have r0_12_3_1 := rect 0 12 3 1
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r0_2_3_4 := rect 0 2 3 4
  have r0_4_3_2 := rect 0 4 3 2
  have r0_2_3_5 := rect 0 2 3 5
  have r0_5_3_2 := rect 0 5 3 2
  have r0_2_3_10 := rect 0 2 3 10
  have r0_10_3_2 := rect 0 10 3 2
  have r0_2_3_11 := rect 0 2 3 11
  have r0_11_3_2 := rect 0 11 3 2
  have r0_2_3_12 := rect 0 2 3 12
  have r0_12_3_2 := rect 0 12 3 2
  have r0_3_3_4 := rect 0 3 3 4
  have r0_4_3_3 := rect 0 4 3 3
  have r0_3_3_5 := rect 0 3 3 5
  have r0_5_3_3 := rect 0 5 3 3
  have r0_3_3_10 := rect 0 3 3 10
  have r0_10_3_3 := rect 0 10 3 3
  have r0_3_3_11 := rect 0 3 3 11
  have r0_11_3_3 := rect 0 11 3 3
  have r0_3_3_12 := rect 0 3 3 12
  have r0_12_3_3 := rect 0 12 3 3
  have r0_4_3_5 := rect 0 4 3 5
  have r0_5_3_4 := rect 0 5 3 4
  have r0_4_3_10 := rect 0 4 3 10
  have r0_10_3_4 := rect 0 10 3 4
  have r0_4_3_11 := rect 0 4 3 11
  have r0_11_3_4 := rect 0 11 3 4
  have r0_4_3_12 := rect 0 4 3 12
  have r0_12_3_4 := rect 0 12 3 4
  have r0_5_3_10 := rect 0 5 3 10
  have r0_10_3_5 := rect 0 10 3 5
  have r0_5_3_11 := rect 0 5 3 11
  have r0_11_3_5 := rect 0 11 3 5
  have r0_5_3_12 := rect 0 5 3 12
  have r0_12_3_5 := rect 0 12 3 5
  have r0_10_3_11 := rect 0 10 3 11
  have r0_11_3_10 := rect 0 11 3 10
  have r0_10_3_12 := rect 0 10 3 12
  have r0_12_3_10 := rect 0 12 3 10
  have r0_10_3_13 := rect 0 10 3 13
  have r0_13_3_10 := rect 0 13 3 10
  have r0_10_3_14 := rect 0 10 3 14
  have r0_14_3_10 := rect 0 14 3 10
  have r0_11_3_12 := rect 0 11 3 12
  have r0_12_3_11 := rect 0 12 3 11
  have r0_11_3_13 := rect 0 11 3 13
  have r0_13_3_11 := rect 0 13 3 11
  have r0_11_3_14 := rect 0 11 3 14
  have r0_14_3_11 := rect 0 14 3 11
  have r0_12_3_13 := rect 0 12 3 13
  have r0_13_3_12 := rect 0 13 3 12
  have r0_12_3_14 := rect 0 12 3 14
  have r0_14_3_12 := rect 0 14 3 12
  have r0_13_3_14 := rect 0 13 3 14
  have r0_14_3_13 := rect 0 14 3 13
  have r0_4_4_5 := rect 0 4 4 5
  have r0_5_4_4 := rect 0 5 4 4
  have r0_4_4_12 := rect 0 4 4 12
  have r0_12_4_4 := rect 0 12 4 4
  have r0_4_4_13 := rect 0 4 4 13
  have r0_13_4_4 := rect 0 13 4 4
  have r0_4_4_14 := rect 0 4 4 14
  have r0_14_4_4 := rect 0 14 4 4
  have r0_5_4_12 := rect 0 5 4 12
  have r0_12_4_5 := rect 0 12 4 5
  have r0_5_4_14 := rect 0 5 4 14
  have r0_14_4_5 := rect 0 14 4 5
  have r0_12_4_14 := rect 0 12 4 14
  have r0_14_4_12 := rect 0 14 4 12
  have r0_13_4_14 := rect 0 13 4 14
  have r0_14_4_13 := rect 0 14 4 13
  have r1_0_2_1 := rect 1 0 2 1
  have r1_1_2_0 := rect 1 1 2 0
  have r1_0_2_2 := rect 1 0 2 2
  have r1_2_2_0 := rect 1 2 2 0
  have r1_0_2_3 := rect 1 0 2 3
  have r1_3_2_0 := rect 1 3 2 0
  have r1_0_2_4 := rect 1 0 2 4
  have r1_4_2_0 := rect 1 4 2 0
  have r1_0_2_5 := rect 1 0 2 5
  have r1_5_2_0 := rect 1 5 2 0
  have r1_0_2_10 := rect 1 0 2 10
  have r1_10_2_0 := rect 1 10 2 0
  have r1_0_2_11 := rect 1 0 2 11
  have r1_11_2_0 := rect 1 11 2 0
  have r1_0_2_12 := rect 1 0 2 12
  have r1_12_2_0 := rect 1 12 2 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_1_2_4 := rect 1 1 2 4
  have r1_4_2_1 := rect 1 4 2 1
  have r1_1_2_5 := rect 1 1 2 5
  have r1_5_2_1 := rect 1 5 2 1
  have r1_1_2_10 := rect 1 1 2 10
  have r1_10_2_1 := rect 1 10 2 1
  have r1_1_2_11 := rect 1 1 2 11
  have r1_11_2_1 := rect 1 11 2 1
  have r1_1_2_12 := rect 1 1 2 12
  have r1_12_2_1 := rect 1 12 2 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_2_2_4 := rect 1 2 2 4
  have r1_4_2_2 := rect 1 4 2 2
  have r1_2_2_5 := rect 1 2 2 5
  have r1_5_2_2 := rect 1 5 2 2
  have r1_2_2_10 := rect 1 2 2 10
  have r1_10_2_2 := rect 1 10 2 2
  have r1_2_2_11 := rect 1 2 2 11
  have r1_11_2_2 := rect 1 11 2 2
  have r1_2_2_12 := rect 1 2 2 12
  have r1_12_2_2 := rect 1 12 2 2
  have r1_3_2_4 := rect 1 3 2 4
  have r1_4_2_3 := rect 1 4 2 3
  have r1_3_2_5 := rect 1 3 2 5
  have r1_5_2_3 := rect 1 5 2 3
  have r1_3_2_10 := rect 1 3 2 10
  have r1_10_2_3 := rect 1 10 2 3
  have r1_3_2_11 := rect 1 3 2 11
  have r1_11_2_3 := rect 1 11 2 3
  have r1_3_2_12 := rect 1 3 2 12
  have r1_12_2_3 := rect 1 12 2 3
  have r1_4_2_5 := rect 1 4 2 5
  have r1_5_2_4 := rect 1 5 2 4
  have r1_4_2_10 := rect 1 4 2 10
  have r1_10_2_4 := rect 1 10 2 4
  have r1_4_2_11 := rect 1 4 2 11
  have r1_11_2_4 := rect 1 11 2 4
  have r1_4_2_12 := rect 1 4 2 12
  have r1_12_2_4 := rect 1 12 2 4
  have r1_4_2_13 := rect 1 4 2 13
  have r1_13_2_4 := rect 1 13 2 4
  have r1_4_2_14 := rect 1 4 2 14
  have r1_14_2_4 := rect 1 14 2 4
  have r1_5_2_10 := rect 1 5 2 10
  have r1_10_2_5 := rect 1 10 2 5
  have r1_5_2_11 := rect 1 5 2 11
  have r1_11_2_5 := rect 1 11 2 5
  have r1_5_2_12 := rect 1 5 2 12
  have r1_12_2_5 := rect 1 12 2 5
  have r1_5_2_14 := rect 1 5 2 14
  have r1_14_2_5 := rect 1 14 2 5
  have r1_10_2_11 := rect 1 10 2 11
  have r1_11_2_10 := rect 1 11 2 10
  have r1_10_2_12 := rect 1 10 2 12
  have r1_12_2_10 := rect 1 12 2 10
  have r1_10_2_13 := rect 1 10 2 13
  have r1_13_2_10 := rect 1 13 2 10
  have r1_10_2_14 := rect 1 10 2 14
  have r1_14_2_10 := rect 1 14 2 10
  have r1_11_2_12 := rect 1 11 2 12
  have r1_12_2_11 := rect 1 12 2 11
  have r1_11_2_13 := rect 1 11 2 13
  have r1_13_2_11 := rect 1 13 2 11
  have r1_11_2_14 := rect 1 11 2 14
  have r1_14_2_11 := rect 1 14 2 11
  have r1_12_2_13 := rect 1 12 2 13
  have r1_13_2_12 := rect 1 13 2 12
  have r1_12_2_14 := rect 1 12 2 14
  have r1_14_2_12 := rect 1 14 2 12
  have r1_13_2_14 := rect 1 13 2 14
  have r1_14_2_13 := rect 1 14 2 13
  have r1_0_3_1 := rect 1 0 3 1
  have r1_1_3_0 := rect 1 1 3 0
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r1_0_3_4 := rect 1 0 3 4
  have r1_4_3_0 := rect 1 4 3 0
  have r1_0_3_5 := rect 1 0 3 5
  have r1_5_3_0 := rect 1 5 3 0
  have r1_0_3_10 := rect 1 0 3 10
  have r1_10_3_0 := rect 1 10 3 0
  have r1_0_3_11 := rect 1 0 3 11
  have r1_11_3_0 := rect 1 11 3 0
  have r1_0_3_12 := rect 1 0 3 12
  have r1_12_3_0 := rect 1 12 3 0
  have r1_1_3_2 := rect 1 1 3 2
  have r1_2_3_1 := rect 1 2 3 1
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r1_1_3_4 := rect 1 1 3 4
  have r1_4_3_1 := rect 1 4 3 1
  have r1_1_3_5 := rect 1 1 3 5
  have r1_5_3_1 := rect 1 5 3 1
  have r1_1_3_6 := rect 1 1 3 6
  have r1_6_3_1 := rect 1 6 3 1
  have r1_1_3_8 := rect 1 1 3 8
  have r1_8_3_1 := rect 1 8 3 1
  have r1_1_3_9 := rect 1 1 3 9
  have r1_9_3_1 := rect 1 9 3 1
  have r1_1_3_10 := rect 1 1 3 10
  have r1_10_3_1 := rect 1 10 3 1
  have r1_1_3_11 := rect 1 1 3 11
  have r1_11_3_1 := rect 1 11 3 1
  have r1_1_3_12 := rect 1 1 3 12
  have r1_12_3_1 := rect 1 12 3 1
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r1_2_3_4 := rect 1 2 3 4
  have r1_4_3_2 := rect 1 4 3 2
  have r1_2_3_5 := rect 1 2 3 5
  have r1_5_3_2 := rect 1 5 3 2
  have r1_2_3_10 := rect 1 2 3 10
  have r1_10_3_2 := rect 1 10 3 2
  have r1_2_3_11 := rect 1 2 3 11
  have r1_11_3_2 := rect 1 11 3 2
  have r1_2_3_12 := rect 1 2 3 12
  have r1_12_3_2 := rect 1 12 3 2
  have r1_3_3_4 := rect 1 3 3 4
  have r1_4_3_3 := rect 1 4 3 3
  have r1_3_3_5 := rect 1 3 3 5
  have r1_5_3_3 := rect 1 5 3 3
  have r1_3_3_10 := rect 1 3 3 10
  have r1_10_3_3 := rect 1 10 3 3
  have r1_3_3_11 := rect 1 3 3 11
  have r1_11_3_3 := rect 1 11 3 3
  have r1_3_3_12 := rect 1 3 3 12
  have r1_12_3_3 := rect 1 12 3 3
  have r1_4_3_5 := rect 1 4 3 5
  have r1_5_3_4 := rect 1 5 3 4
  have r1_4_3_10 := rect 1 4 3 10
  have r1_10_3_4 := rect 1 10 3 4
  have r1_4_3_11 := rect 1 4 3 11
  have r1_11_3_4 := rect 1 11 3 4
  have r1_4_3_12 := rect 1 4 3 12
  have r1_12_3_4 := rect 1 12 3 4
  have r1_5_3_6 := rect 1 5 3 6
  have r1_6_3_5 := rect 1 6 3 5
  have r1_5_3_7 := rect 1 5 3 7
  have r1_7_3_5 := rect 1 7 3 5
  have r1_5_3_9 := rect 1 5 3 9
  have r1_9_3_5 := rect 1 9 3 5
  have r1_5_3_10 := rect 1 5 3 10
  have r1_10_3_5 := rect 1 10 3 5
  have r1_5_3_11 := rect 1 5 3 11
  have r1_11_3_5 := rect 1 11 3 5
  have r1_5_3_12 := rect 1 5 3 12
  have r1_12_3_5 := rect 1 12 3 5
  have r1_5_3_13 := rect 1 5 3 13
  have r1_13_3_5 := rect 1 13 3 5
  have r1_6_3_7 := rect 1 6 3 7
  have r1_7_3_6 := rect 1 7 3 6
  have r1_6_3_8 := rect 1 6 3 8
  have r1_8_3_6 := rect 1 8 3 6
  have r1_6_3_9 := rect 1 6 3 9
  have r1_9_3_6 := rect 1 9 3 6
  have r1_6_3_11 := rect 1 6 3 11
  have r1_11_3_6 := rect 1 11 3 6
  have r1_6_3_12 := rect 1 6 3 12
  have r1_12_3_6 := rect 1 12 3 6
  have r1_6_3_13 := rect 1 6 3 13
  have r1_13_3_6 := rect 1 13 3 6
  have r1_7_3_9 := rect 1 7 3 9
  have r1_9_3_7 := rect 1 9 3 7
  have r1_7_3_11 := rect 1 7 3 11
  have r1_11_3_7 := rect 1 11 3 7
  have r1_7_3_12 := rect 1 7 3 12
  have r1_12_3_7 := rect 1 12 3 7
  have r1_7_3_13 := rect 1 7 3 13
  have r1_13_3_7 := rect 1 13 3 7
  have r1_8_3_9 := rect 1 8 3 9
  have r1_9_3_8 := rect 1 9 3 8
  have r1_8_3_11 := rect 1 8 3 11
  have r1_11_3_8 := rect 1 11 3 8
  have r1_8_3_12 := rect 1 8 3 12
  have r1_12_3_8 := rect 1 12 3 8
  have r1_9_3_11 := rect 1 9 3 11
  have r1_11_3_9 := rect 1 11 3 9
  have r1_9_3_12 := rect 1 9 3 12
  have r1_12_3_9 := rect 1 12 3 9
  have r1_9_3_13 := rect 1 9 3 13
  have r1_13_3_9 := rect 1 13 3 9
  have r1_10_3_11 := rect 1 10 3 11
  have r1_11_3_10 := rect 1 11 3 10
  have r1_10_3_12 := rect 1 10 3 12
  have r1_12_3_10 := rect 1 12 3 10
  have r1_10_3_13 := rect 1 10 3 13
  have r1_13_3_10 := rect 1 13 3 10
  have r1_10_3_14 := rect 1 10 3 14
  have r1_14_3_10 := rect 1 14 3 10
  have r1_11_3_12 := rect 1 11 3 12
  have r1_12_3_11 := rect 1 12 3 11
  have r1_11_3_13 := rect 1 11 3 13
  have r1_13_3_11 := rect 1 13 3 11
  have r1_11_3_14 := rect 1 11 3 14
  have r1_14_3_11 := rect 1 14 3 11
  have r1_12_3_13 := rect 1 12 3 13
  have r1_13_3_12 := rect 1 13 3 12
  have r1_12_3_14 := rect 1 12 3 14
  have r1_14_3_12 := rect 1 14 3 12
  have r1_13_3_14 := rect 1 13 3 14
  have r1_14_3_13 := rect 1 14 3 13
  have r1_1_4_6 := rect 1 1 4 6
  have r1_6_4_1 := rect 1 6 4 1
  have r1_1_4_8 := rect 1 1 4 8
  have r1_8_4_1 := rect 1 8 4 1
  have r1_1_4_9 := rect 1 1 4 9
  have r1_9_4_1 := rect 1 9 4 1
  have r1_1_4_11 := rect 1 1 4 11
  have r1_11_4_1 := rect 1 11 4 1
  have r1_1_4_12 := rect 1 1 4 12
  have r1_12_4_1 := rect 1 12 4 1
  have r1_4_4_5 := rect 1 4 4 5
  have r1_5_4_4 := rect 1 5 4 4
  have r1_4_4_12 := rect 1 4 4 12
  have r1_12_4_4 := rect 1 12 4 4
  have r1_4_4_13 := rect 1 4 4 13
  have r1_13_4_4 := rect 1 13 4 4
  have r1_4_4_14 := rect 1 4 4 14
  have r1_14_4_4 := rect 1 14 4 4
  have r1_5_4_6 := rect 1 5 4 6
  have r1_6_4_5 := rect 1 6 4 5
  have r1_5_4_7 := rect 1 5 4 7
  have r1_7_4_5 := rect 1 7 4 5
  have r1_5_4_9 := rect 1 5 4 9
  have r1_9_4_5 := rect 1 9 4 5
  have r1_5_4_11 := rect 1 5 4 11
  have r1_11_4_5 := rect 1 11 4 5
  have r1_5_4_12 := rect 1 5 4 12
  have r1_12_4_5 := rect 1 12 4 5
  have r1_5_4_13 := rect 1 5 4 13
  have r1_13_4_5 := rect 1 13 4 5
  have r1_5_4_14 := rect 1 5 4 14
  have r1_14_4_5 := rect 1 14 4 5
  have r1_6_4_7 := rect 1 6 4 7
  have r1_7_4_6 := rect 1 7 4 6
  have r1_6_4_8 := rect 1 6 4 8
  have r1_8_4_6 := rect 1 8 4 6
  have r1_6_4_9 := rect 1 6 4 9
  have r1_9_4_6 := rect 1 9 4 6
  have r1_6_4_11 := rect 1 6 4 11
  have r1_11_4_6 := rect 1 11 4 6
  have r1_6_4_12 := rect 1 6 4 12
  have r1_12_4_6 := rect 1 12 4 6
  have r1_6_4_13 := rect 1 6 4 13
  have r1_13_4_6 := rect 1 13 4 6
  have r1_7_4_9 := rect 1 7 4 9
  have r1_9_4_7 := rect 1 9 4 7
  have r1_7_4_11 := rect 1 7 4 11
  have r1_11_4_7 := rect 1 11 4 7
  have r1_7_4_12 := rect 1 7 4 12
  have r1_12_4_7 := rect 1 12 4 7
  have r1_7_4_13 := rect 1 7 4 13
  have r1_13_4_7 := rect 1 13 4 7
  have r1_8_4_9 := rect 1 8 4 9
  have r1_9_4_8 := rect 1 9 4 8
  have r1_8_4_11 := rect 1 8 4 11
  have r1_11_4_8 := rect 1 11 4 8
  have r1_8_4_12 := rect 1 8 4 12
  have r1_12_4_8 := rect 1 12 4 8
  have r1_9_4_11 := rect 1 9 4 11
  have r1_11_4_9 := rect 1 11 4 9
  have r1_9_4_12 := rect 1 9 4 12
  have r1_12_4_9 := rect 1 12 4 9
  have r1_9_4_13 := rect 1 9 4 13
  have r1_13_4_9 := rect 1 13 4 9
  have r1_11_4_12 := rect 1 11 4 12
  have r1_12_4_11 := rect 1 12 4 11
  have r1_11_4_13 := rect 1 11 4 13
  have r1_13_4_11 := rect 1 13 4 11
  have r1_12_4_13 := rect 1 12 4 13
  have r1_13_4_12 := rect 1 13 4 12
  have r1_12_4_14 := rect 1 12 4 14
  have r1_14_4_12 := rect 1 14 4 12
  have r1_13_4_14 := rect 1 13 4 14
  have r1_14_4_13 := rect 1 14 4 13
  have r1_1_5_6 := rect 1 1 5 6
  have r1_6_5_1 := rect 1 6 5 1
  have r1_1_5_8 := rect 1 1 5 8
  have r1_8_5_1 := rect 1 8 5 1
  have r1_1_5_9 := rect 1 1 5 9
  have r1_9_5_1 := rect 1 9 5 1
  have r1_1_5_11 := rect 1 1 5 11
  have r1_11_5_1 := rect 1 11 5 1
  have r1_1_5_12 := rect 1 1 5 12
  have r1_12_5_1 := rect 1 12 5 1
  have r1_5_5_6 := rect 1 5 5 6
  have r1_6_5_5 := rect 1 6 5 5
  have r1_5_5_7 := rect 1 5 5 7
  have r1_7_5_5 := rect 1 7 5 5
  have r1_5_5_9 := rect 1 5 5 9
  have r1_9_5_5 := rect 1 9 5 5
  have r1_5_5_11 := rect 1 5 5 11
  have r1_11_5_5 := rect 1 11 5 5
  have r1_5_5_12 := rect 1 5 5 12
  have r1_12_5_5 := rect 1 12 5 5
  have r1_5_5_13 := rect 1 5 5 13
  have r1_13_5_5 := rect 1 13 5 5
  have r1_6_5_7 := rect 1 6 5 7
  have r1_7_5_6 := rect 1 7 5 6
  have r1_6_5_8 := rect 1 6 5 8
  have r1_8_5_6 := rect 1 8 5 6
  have r1_6_5_9 := rect 1 6 5 9
  have r1_9_5_6 := rect 1 9 5 6
  have r1_6_5_11 := rect 1 6 5 11
  have r1_11_5_6 := rect 1 11 5 6
  have r1_6_5_12 := rect 1 6 5 12
  have r1_12_5_6 := rect 1 12 5 6
  have r1_6_5_13 := rect 1 6 5 13
  have r1_13_5_6 := rect 1 13 5 6
  have r1_7_5_9 := rect 1 7 5 9
  have r1_9_5_7 := rect 1 9 5 7
  have r1_7_5_11 := rect 1 7 5 11
  have r1_11_5_7 := rect 1 11 5 7
  have r1_7_5_12 := rect 1 7 5 12
  have r1_12_5_7 := rect 1 12 5 7
  have r1_7_5_13 := rect 1 7 5 13
  have r1_13_5_7 := rect 1 13 5 7
  have r1_8_5_9 := rect 1 8 5 9
  have r1_9_5_8 := rect 1 9 5 8
  have r1_8_5_11 := rect 1 8 5 11
  have r1_11_5_8 := rect 1 11 5 8
  have r1_8_5_12 := rect 1 8 5 12
  have r1_12_5_8 := rect 1 12 5 8
  have r1_9_5_11 := rect 1 9 5 11
  have r1_11_5_9 := rect 1 11 5 9
  have r1_9_5_12 := rect 1 9 5 12
  have r1_12_5_9 := rect 1 12 5 9
  have r1_9_5_13 := rect 1 9 5 13
  have r1_13_5_9 := rect 1 13 5 9
  have r1_11_5_12 := rect 1 11 5 12
  have r1_12_5_11 := rect 1 12 5 11
  have r1_11_5_13 := rect 1 11 5 13
  have r1_13_5_11 := rect 1 13 5 11
  have r1_12_5_13 := rect 1 12 5 13
  have r1_13_5_12 := rect 1 13 5 12
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_0_3_3 := rect 2 0 3 3
  have r2_3_3_0 := rect 2 3 3 0
  have r2_0_3_4 := rect 2 0 3 4
  have r2_4_3_0 := rect 2 4 3 0
  have r2_0_3_5 := rect 2 0 3 5
  have r2_5_3_0 := rect 2 5 3 0
  have r2_0_3_6 := rect 2 0 3 6
  have r2_6_3_0 := rect 2 6 3 0
  have r2_0_3_7 := rect 2 0 3 7
  have r2_7_3_0 := rect 2 7 3 0
  have r2_0_3_8 := rect 2 0 3 8
  have r2_8_3_0 := rect 2 8 3 0
  have r2_0_3_10 := rect 2 0 3 10
  have r2_10_3_0 := rect 2 10 3 0
  have r2_0_3_11 := rect 2 0 3 11
  have r2_11_3_0 := rect 2 11 3 0
  have r2_0_3_12 := rect 2 0 3 12
  have r2_12_3_0 := rect 2 12 3 0
  have r2_0_3_14 := rect 2 0 3 14
  have r2_14_3_0 := rect 2 14 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  have r2_1_3_3 := rect 2 1 3 3
  have r2_3_3_1 := rect 2 3 3 1
  have r2_1_3_4 := rect 2 1 3 4
  have r2_4_3_1 := rect 2 4 3 1
  have r2_1_3_5 := rect 2 1 3 5
  have r2_5_3_1 := rect 2 5 3 1
  have r2_1_3_10 := rect 2 1 3 10
  have r2_10_3_1 := rect 2 10 3 1
  have r2_1_3_11 := rect 2 1 3 11
  have r2_11_3_1 := rect 2 11 3 1
  have r2_1_3_12 := rect 2 1 3 12
  have r2_12_3_1 := rect 2 12 3 1
  have r2_2_3_3 := rect 2 2 3 3
  have r2_3_3_2 := rect 2 3 3 2
  have r2_2_3_4 := rect 2 2 3 4
  have r2_4_3_2 := rect 2 4 3 2
  have r2_2_3_5 := rect 2 2 3 5
  have r2_5_3_2 := rect 2 5 3 2
  have r2_2_3_7 := rect 2 2 3 7
  have r2_7_3_2 := rect 2 7 3 2
  have r2_2_3_8 := rect 2 2 3 8
  have r2_8_3_2 := rect 2 8 3 2
  have r2_2_3_9 := rect 2 2 3 9
  have r2_9_3_2 := rect 2 9 3 2
  have r2_2_3_10 := rect 2 2 3 10
  have r2_10_3_2 := rect 2 10 3 2
  have r2_2_3_11 := rect 2 2 3 11
  have r2_11_3_2 := rect 2 11 3 2
  have r2_2_3_12 := rect 2 2 3 12
  have r2_12_3_2 := rect 2 12 3 2
  have r2_2_3_14 := rect 2 2 3 14
  have r2_14_3_2 := rect 2 14 3 2
  have r2_3_3_4 := rect 2 3 3 4
  have r2_4_3_3 := rect 2 4 3 3
  have r2_3_3_5 := rect 2 3 3 5
  have r2_5_3_3 := rect 2 5 3 3
  have r2_3_3_10 := rect 2 3 3 10
  have r2_10_3_3 := rect 2 10 3 3
  have r2_3_3_11 := rect 2 3 3 11
  have r2_11_3_3 := rect 2 11 3 3
  have r2_3_3_12 := rect 2 3 3 12
  have r2_12_3_3 := rect 2 12 3 3
  have r2_4_3_5 := rect 2 4 3 5
  have r2_5_3_4 := rect 2 5 3 4
  have r2_4_3_10 := rect 2 4 3 10
  have r2_10_3_4 := rect 2 10 3 4
  have r2_4_3_11 := rect 2 4 3 11
  have r2_11_3_4 := rect 2 11 3 4
  have r2_4_3_12 := rect 2 4 3 12
  have r2_12_3_4 := rect 2 12 3 4
  have r2_5_3_10 := rect 2 5 3 10
  have r2_10_3_5 := rect 2 10 3 5
  have r2_5_3_11 := rect 2 5 3 11
  have r2_11_3_5 := rect 2 11 3 5
  have r2_5_3_12 := rect 2 5 3 12
  have r2_12_3_5 := rect 2 12 3 5
  have r2_6_3_7 := rect 2 6 3 7
  have r2_7_3_6 := rect 2 7 3 6
  have r2_6_3_8 := rect 2 6 3 8
  have r2_8_3_6 := rect 2 8 3 6
  have r2_6_3_10 := rect 2 6 3 10
  have r2_10_3_6 := rect 2 10 3 6
  have r2_6_3_12 := rect 2 6 3 12
  have r2_12_3_6 := rect 2 12 3 6
  have r2_6_3_14 := rect 2 6 3 14
  have r2_14_3_6 := rect 2 14 3 6
  have r2_7_3_8 := rect 2 7 3 8
  have r2_8_3_7 := rect 2 8 3 7
  have r2_7_3_9 := rect 2 7 3 9
  have r2_9_3_7 := rect 2 9 3 7
  have r2_7_3_10 := rect 2 7 3 10
  have r2_10_3_7 := rect 2 10 3 7
  have r2_7_3_12 := rect 2 7 3 12
  have r2_12_3_7 := rect 2 12 3 7
  have r2_7_3_14 := rect 2 7 3 14
  have r2_14_3_7 := rect 2 14 3 7
  have r2_8_3_9 := rect 2 8 3 9
  have r2_9_3_8 := rect 2 9 3 8
  have r2_8_3_10 := rect 2 8 3 10
  have r2_10_3_8 := rect 2 10 3 8
  have r2_8_3_12 := rect 2 8 3 12
  have r2_12_3_8 := rect 2 12 3 8
  have r2_8_3_14 := rect 2 8 3 14
  have r2_14_3_8 := rect 2 14 3 8
  have r2_9_3_10 := rect 2 9 3 10
  have r2_10_3_9 := rect 2 10 3 9
  have r2_9_3_12 := rect 2 9 3 12
  have r2_12_3_9 := rect 2 12 3 9
  have r2_9_3_14 := rect 2 9 3 14
  have r2_14_3_9 := rect 2 14 3 9
  have r2_10_3_11 := rect 2 10 3 11
  have r2_11_3_10 := rect 2 11 3 10
  have r2_10_3_12 := rect 2 10 3 12
  have r2_12_3_10 := rect 2 12 3 10
  have r2_10_3_13 := rect 2 10 3 13
  have r2_13_3_10 := rect 2 13 3 10
  have r2_10_3_14 := rect 2 10 3 14
  have r2_14_3_10 := rect 2 14 3 10
  have r2_11_3_12 := rect 2 11 3 12
  have r2_12_3_11 := rect 2 12 3 11
  have r2_11_3_13 := rect 2 11 3 13
  have r2_13_3_11 := rect 2 13 3 11
  have r2_11_3_14 := rect 2 11 3 14
  have r2_14_3_11 := rect 2 14 3 11
  have r2_12_3_13 := rect 2 12 3 13
  have r2_13_3_12 := rect 2 13 3 12
  have r2_12_3_14 := rect 2 12 3 14
  have r2_14_3_12 := rect 2 14 3 12
  have r2_13_3_14 := rect 2 13 3 14
  have r2_14_3_13 := rect 2 14 3 13
  have r2_0_4_6 := rect 2 0 4 6
  have r2_6_4_0 := rect 2 6 4 0
  have r2_0_4_7 := rect 2 0 4 7
  have r2_7_4_0 := rect 2 7 4 0
  have r2_0_4_8 := rect 2 0 4 8
  have r2_8_4_0 := rect 2 8 4 0
  have r2_0_4_10 := rect 2 0 4 10
  have r2_10_4_0 := rect 2 10 4 0
  have r2_0_4_12 := rect 2 0 4 12
  have r2_12_4_0 := rect 2 12 4 0
  have r2_0_4_14 := rect 2 0 4 14
  have r2_14_4_0 := rect 2 14 4 0
  have r2_2_4_7 := rect 2 2 4 7
  have r2_7_4_2 := rect 2 7 4 2
  have r2_2_4_8 := rect 2 2 4 8
  have r2_8_4_2 := rect 2 8 4 2
  have r2_2_4_9 := rect 2 2 4 9
  have r2_9_4_2 := rect 2 9 4 2
  have r2_2_4_10 := rect 2 2 4 10
  have r2_10_4_2 := rect 2 10 4 2
  have r2_2_4_12 := rect 2 2 4 12
  have r2_12_4_2 := rect 2 12 4 2
  have r2_2_4_14 := rect 2 2 4 14
  have r2_14_4_2 := rect 2 14 4 2
  have r2_4_4_5 := rect 2 4 4 5
  have r2_5_4_4 := rect 2 5 4 4
  have r2_4_4_12 := rect 2 4 4 12
  have r2_12_4_4 := rect 2 12 4 4
  have r2_4_4_13 := rect 2 4 4 13
  have r2_13_4_4 := rect 2 13 4 4
  have r2_4_4_14 := rect 2 4 4 14
  have r2_14_4_4 := rect 2 14 4 4
  have r2_5_4_12 := rect 2 5 4 12
  have r2_12_4_5 := rect 2 12 4 5
  have r2_5_4_14 := rect 2 5 4 14
  have r2_14_4_5 := rect 2 14 4 5
  have r2_6_4_7 := rect 2 6 4 7
  have r2_7_4_6 := rect 2 7 4 6
  have r2_6_4_8 := rect 2 6 4 8
  have r2_8_4_6 := rect 2 8 4 6
  have r2_6_4_10 := rect 2 6 4 10
  have r2_10_4_6 := rect 2 10 4 6
  have r2_6_4_12 := rect 2 6 4 12
  have r2_12_4_6 := rect 2 12 4 6
  have r2_6_4_14 := rect 2 6 4 14
  have r2_14_4_6 := rect 2 14 4 6
  have r2_7_4_8 := rect 2 7 4 8
  have r2_8_4_7 := rect 2 8 4 7
  have r2_7_4_9 := rect 2 7 4 9
  have r2_9_4_7 := rect 2 9 4 7
  have r2_7_4_10 := rect 2 7 4 10
  have r2_10_4_7 := rect 2 10 4 7
  have r2_7_4_12 := rect 2 7 4 12
  have r2_12_4_7 := rect 2 12 4 7
  have r2_7_4_14 := rect 2 7 4 14
  have r2_14_4_7 := rect 2 14 4 7
  have r2_8_4_9 := rect 2 8 4 9
  have r2_9_4_8 := rect 2 9 4 8
  have r2_8_4_10 := rect 2 8 4 10
  have r2_10_4_8 := rect 2 10 4 8
  have r2_8_4_12 := rect 2 8 4 12
  have r2_12_4_8 := rect 2 12 4 8
  have r2_8_4_14 := rect 2 8 4 14
  have r2_14_4_8 := rect 2 14 4 8
  have r2_9_4_10 := rect 2 9 4 10
  have r2_10_4_9 := rect 2 10 4 9
  have r2_9_4_12 := rect 2 9 4 12
  have r2_12_4_9 := rect 2 12 4 9
  have r2_9_4_14 := rect 2 9 4 14
  have r2_14_4_9 := rect 2 14 4 9
  have r2_10_4_12 := rect 2 10 4 12
  have r2_12_4_10 := rect 2 12 4 10
  have r2_10_4_14 := rect 2 10 4 14
  have r2_14_4_10 := rect 2 14 4 10
  have r2_12_4_14 := rect 2 12 4 14
  have r2_14_4_12 := rect 2 14 4 12
  have r2_13_4_14 := rect 2 13 4 14
  have r2_14_4_13 := rect 2 14 4 13
  have r2_0_5_6 := rect 2 0 5 6
  have r2_6_5_0 := rect 2 6 5 0
  have r2_0_5_7 := rect 2 0 5 7
  have r2_7_5_0 := rect 2 7 5 0
  have r2_0_5_8 := rect 2 0 5 8
  have r2_8_5_0 := rect 2 8 5 0
  have r2_0_5_10 := rect 2 0 5 10
  have r2_10_5_0 := rect 2 10 5 0
  have r2_0_5_12 := rect 2 0 5 12
  have r2_12_5_0 := rect 2 12 5 0
  have r2_0_5_14 := rect 2 0 5 14
  have r2_14_5_0 := rect 2 14 5 0
  have r2_2_5_7 := rect 2 2 5 7
  have r2_7_5_2 := rect 2 7 5 2
  have r2_2_5_8 := rect 2 2 5 8
  have r2_8_5_2 := rect 2 8 5 2
  have r2_2_5_9 := rect 2 2 5 9
  have r2_9_5_2 := rect 2 9 5 2
  have r2_2_5_10 := rect 2 2 5 10
  have r2_10_5_2 := rect 2 10 5 2
  have r2_2_5_12 := rect 2 2 5 12
  have r2_12_5_2 := rect 2 12 5 2
  have r2_2_5_14 := rect 2 2 5 14
  have r2_14_5_2 := rect 2 14 5 2
  have r2_6_5_7 := rect 2 6 5 7
  have r2_7_5_6 := rect 2 7 5 6
  have r2_6_5_8 := rect 2 6 5 8
  have r2_8_5_6 := rect 2 8 5 6
  have r2_6_5_10 := rect 2 6 5 10
  have r2_10_5_6 := rect 2 10 5 6
  have r2_6_5_12 := rect 2 6 5 12
  have r2_12_5_6 := rect 2 12 5 6
  have r2_6_5_14 := rect 2 6 5 14
  have r2_14_5_6 := rect 2 14 5 6
  have r2_7_5_8 := rect 2 7 5 8
  have r2_8_5_7 := rect 2 8 5 7
  have r2_7_5_9 := rect 2 7 5 9
  have r2_9_5_7 := rect 2 9 5 7
  have r2_7_5_10 := rect 2 7 5 10
  have r2_10_5_7 := rect 2 10 5 7
  have r2_7_5_12 := rect 2 7 5 12
  have r2_12_5_7 := rect 2 12 5 7
  have r2_7_5_14 := rect 2 7 5 14
  have r2_14_5_7 := rect 2 14 5 7
  have r2_8_5_9 := rect 2 8 5 9
  have r2_9_5_8 := rect 2 9 5 8
  have r2_8_5_10 := rect 2 8 5 10
  have r2_10_5_8 := rect 2 10 5 8
  have r2_8_5_12 := rect 2 8 5 12
  have r2_12_5_8 := rect 2 12 5 8
  have r2_8_5_14 := rect 2 8 5 14
  have r2_14_5_8 := rect 2 14 5 8
  have r2_9_5_10 := rect 2 9 5 10
  have r2_10_5_9 := rect 2 10 5 9
  have r2_9_5_12 := rect 2 9 5 12
  have r2_12_5_9 := rect 2 12 5 9
  have r2_9_5_14 := rect 2 9 5 14
  have r2_14_5_9 := rect 2 14 5 9
  have r2_10_5_12 := rect 2 10 5 12
  have r2_12_5_10 := rect 2 12 5 10
  have r2_10_5_14 := rect 2 10 5 14
  have r2_14_5_10 := rect 2 14 5 10
  have r2_12_5_14 := rect 2 12 5 14
  have r2_14_5_12 := rect 2 14 5 12
  have r3_0_4_6 := rect 3 0 4 6
  have r3_6_4_0 := rect 3 6 4 0
  have r3_0_4_7 := rect 3 0 4 7
  have r3_7_4_0 := rect 3 7 4 0
  have r3_0_4_8 := rect 3 0 4 8
  have r3_8_4_0 := rect 3 8 4 0
  have r3_0_4_10 := rect 3 0 4 10
  have r3_10_4_0 := rect 3 10 4 0
  have r3_0_4_12 := rect 3 0 4 12
  have r3_12_4_0 := rect 3 12 4 0
  have r3_0_4_14 := rect 3 0 4 14
  have r3_14_4_0 := rect 3 14 4 0
  have r3_1_4_6 := rect 3 1 4 6
  have r3_6_4_1 := rect 3 6 4 1
  have r3_1_4_8 := rect 3 1 4 8
  have r3_8_4_1 := rect 3 8 4 1
  have r3_1_4_9 := rect 3 1 4 9
  have r3_9_4_1 := rect 3 9 4 1
  have r3_1_4_11 := rect 3 1 4 11
  have r3_11_4_1 := rect 3 11 4 1
  have r3_1_4_12 := rect 3 1 4 12
  have r3_12_4_1 := rect 3 12 4 1
  have r3_2_4_7 := rect 3 2 4 7
  have r3_7_4_2 := rect 3 7 4 2
  have r3_2_4_8 := rect 3 2 4 8
  have r3_8_4_2 := rect 3 8 4 2
  have r3_2_4_9 := rect 3 2 4 9
  have r3_9_4_2 := rect 3 9 4 2
  have r3_2_4_10 := rect 3 2 4 10
  have r3_10_4_2 := rect 3 10 4 2
  have r3_2_4_12 := rect 3 2 4 12
  have r3_12_4_2 := rect 3 12 4 2
  have r3_2_4_14 := rect 3 2 4 14
  have r3_14_4_2 := rect 3 14 4 2
  have r3_5_4_6 := rect 3 5 4 6
  have r3_6_4_5 := rect 3 6 4 5
  have r3_5_4_7 := rect 3 5 4 7
  have r3_7_4_5 := rect 3 7 4 5
  have r3_5_4_9 := rect 3 5 4 9
  have r3_9_4_5 := rect 3 9 4 5
  have r3_5_4_11 := rect 3 5 4 11
  have r3_11_4_5 := rect 3 11 4 5
  have r3_5_4_12 := rect 3 5 4 12
  have r3_12_4_5 := rect 3 12 4 5
  have r3_5_4_13 := rect 3 5 4 13
  have r3_13_4_5 := rect 3 13 4 5
  have r3_6_4_7 := rect 3 6 4 7
  have r3_7_4_6 := rect 3 7 4 6
  have r3_6_4_8 := rect 3 6 4 8
  have r3_8_4_6 := rect 3 8 4 6
  have r3_6_4_9 := rect 3 6 4 9
  have r3_9_4_6 := rect 3 9 4 6
  have r3_6_4_10 := rect 3 6 4 10
  have r3_10_4_6 := rect 3 10 4 6
  have r3_6_4_11 := rect 3 6 4 11
  have r3_11_4_6 := rect 3 11 4 6
  have r3_6_4_12 := rect 3 6 4 12
  have r3_12_4_6 := rect 3 12 4 6
  have r3_6_4_13 := rect 3 6 4 13
  have r3_13_4_6 := rect 3 13 4 6
  have r3_6_4_14 := rect 3 6 4 14
  have r3_14_4_6 := rect 3 14 4 6
  have r3_7_4_8 := rect 3 7 4 8
  have r3_8_4_7 := rect 3 8 4 7
  have r3_7_4_9 := rect 3 7 4 9
  have r3_9_4_7 := rect 3 9 4 7
  have r3_7_4_10 := rect 3 7 4 10
  have r3_10_4_7 := rect 3 10 4 7
  have r3_7_4_11 := rect 3 7 4 11
  have r3_11_4_7 := rect 3 11 4 7
  have r3_7_4_12 := rect 3 7 4 12
  have r3_12_4_7 := rect 3 12 4 7
  have r3_7_4_13 := rect 3 7 4 13
  have r3_13_4_7 := rect 3 13 4 7
  have r3_7_4_14 := rect 3 7 4 14
  have r3_14_4_7 := rect 3 14 4 7
  have r3_8_4_9 := rect 3 8 4 9
  have r3_9_4_8 := rect 3 9 4 8
  have r3_8_4_10 := rect 3 8 4 10
  have r3_10_4_8 := rect 3 10 4 8
  have r3_8_4_11 := rect 3 8 4 11
  have r3_11_4_8 := rect 3 11 4 8
  have r3_8_4_12 := rect 3 8 4 12
  have r3_12_4_8 := rect 3 12 4 8
  have r3_8_4_14 := rect 3 8 4 14
  have r3_14_4_8 := rect 3 14 4 8
  have r3_9_4_10 := rect 3 9 4 10
  have r3_10_4_9 := rect 3 10 4 9
  have r3_9_4_11 := rect 3 9 4 11
  have r3_11_4_9 := rect 3 11 4 9
  have r3_9_4_12 := rect 3 9 4 12
  have r3_12_4_9 := rect 3 12 4 9
  have r3_9_4_13 := rect 3 9 4 13
  have r3_13_4_9 := rect 3 13 4 9
  have r3_9_4_14 := rect 3 9 4 14
  have r3_14_4_9 := rect 3 14 4 9
  have r3_10_4_12 := rect 3 10 4 12
  have r3_12_4_10 := rect 3 12 4 10
  have r3_10_4_14 := rect 3 10 4 14
  have r3_14_4_10 := rect 3 14 4 10
  have r3_11_4_12 := rect 3 11 4 12
  have r3_12_4_11 := rect 3 12 4 11
  have r3_11_4_13 := rect 3 11 4 13
  have r3_13_4_11 := rect 3 13 4 11
  have r3_12_4_13 := rect 3 12 4 13
  have r3_13_4_12 := rect 3 13 4 12
  have r3_12_4_14 := rect 3 12 4 14
  have r3_14_4_12 := rect 3 14 4 12
  have r3_0_5_1 := rect 3 0 5 1
  have r3_1_5_0 := rect 3 1 5 0
  have r3_0_5_2 := rect 3 0 5 2
  have r3_2_5_0 := rect 3 2 5 0
  have r3_0_5_3 := rect 3 0 5 3
  have r3_3_5_0 := rect 3 3 5 0
  have r3_0_5_6 := rect 3 0 5 6
  have r3_6_5_0 := rect 3 6 5 0
  have r3_0_5_7 := rect 3 0 5 7
  have r3_7_5_0 := rect 3 7 5 0
  have r3_0_5_8 := rect 3 0 5 8
  have r3_8_5_0 := rect 3 8 5 0
  have r3_0_5_9 := rect 3 0 5 9
  have r3_9_5_0 := rect 3 9 5 0
  have r3_0_5_10 := rect 3 0 5 10
  have r3_10_5_0 := rect 3 10 5 0
  have r3_0_5_11 := rect 3 0 5 11
  have r3_11_5_0 := rect 3 11 5 0
  have r3_0_5_12 := rect 3 0 5 12
  have r3_12_5_0 := rect 3 12 5 0
  have r3_0_5_13 := rect 3 0 5 13
  have r3_13_5_0 := rect 3 13 5 0
  have r3_0_5_14 := rect 3 0 5 14
  have r3_14_5_0 := rect 3 14 5 0
  have r3_1_5_2 := rect 3 1 5 2
  have r3_2_5_1 := rect 3 2 5 1
  have r3_1_5_3 := rect 3 1 5 3
  have r3_3_5_1 := rect 3 3 5 1
  have r3_1_5_6 := rect 3 1 5 6
  have r3_6_5_1 := rect 3 6 5 1
  have r3_1_5_7 := rect 3 1 5 7
  have r3_7_5_1 := rect 3 7 5 1
  have r3_1_5_8 := rect 3 1 5 8
  have r3_8_5_1 := rect 3 8 5 1
  have r3_1_5_9 := rect 3 1 5 9
  have r3_9_5_1 := rect 3 9 5 1
  have r3_1_5_10 := rect 3 1 5 10
  have r3_10_5_1 := rect 3 10 5 1
  have r3_1_5_11 := rect 3 1 5 11
  have r3_11_5_1 := rect 3 11 5 1
  have r3_1_5_12 := rect 3 1 5 12
  have r3_12_5_1 := rect 3 12 5 1
  have r3_1_5_13 := rect 3 1 5 13
  have r3_13_5_1 := rect 3 13 5 1
  have r3_2_5_3 := rect 3 2 5 3
  have r3_3_5_2 := rect 3 3 5 2
  have r3_2_5_6 := rect 3 2 5 6
  have r3_6_5_2 := rect 3 6 5 2
  have r3_2_5_7 := rect 3 2 5 7
  have r3_7_5_2 := rect 3 7 5 2
  have r3_2_5_8 := rect 3 2 5 8
  have r3_8_5_2 := rect 3 8 5 2
  have r3_2_5_9 := rect 3 2 5 9
  have r3_9_5_2 := rect 3 9 5 2
  have r3_2_5_10 := rect 3 2 5 10
  have r3_10_5_2 := rect 3 10 5 2
  have r3_2_5_11 := rect 3 2 5 11
  have r3_11_5_2 := rect 3 11 5 2
  have r3_2_5_12 := rect 3 2 5 12
  have r3_12_5_2 := rect 3 12 5 2
  have r3_2_5_13 := rect 3 2 5 13
  have r3_13_5_2 := rect 3 13 5 2
  have r3_2_5_14 := rect 3 2 5 14
  have r3_14_5_2 := rect 3 14 5 2
  have r3_3_5_6 := rect 3 3 5 6
  have r3_6_5_3 := rect 3 6 5 3
  have r3_3_5_7 := rect 3 3 5 7
  have r3_7_5_3 := rect 3 7 5 3
  have r3_3_5_8 := rect 3 3 5 8
  have r3_8_5_3 := rect 3 8 5 3
  have r3_3_5_9 := rect 3 3 5 9
  have r3_9_5_3 := rect 3 9 5 3
  have r3_3_5_10 := rect 3 3 5 10
  have r3_10_5_3 := rect 3 10 5 3
  have r3_3_5_11 := rect 3 3 5 11
  have r3_11_5_3 := rect 3 11 5 3
  have r3_3_5_13 := rect 3 3 5 13
  have r3_13_5_3 := rect 3 13 5 3
  have r3_5_5_6 := rect 3 5 5 6
  have r3_6_5_5 := rect 3 6 5 5
  have r3_5_5_7 := rect 3 5 5 7
  have r3_7_5_5 := rect 3 7 5 5
  have r3_5_5_9 := rect 3 5 5 9
  have r3_9_5_5 := rect 3 9 5 5
  have r3_5_5_11 := rect 3 5 5 11
  have r3_11_5_5 := rect 3 11 5 5
  have r3_5_5_12 := rect 3 5 5 12
  have r3_12_5_5 := rect 3 12 5 5
  have r3_5_5_13 := rect 3 5 5 13
  have r3_13_5_5 := rect 3 13 5 5
  have r3_6_5_7 := rect 3 6 5 7
  have r3_7_5_6 := rect 3 7 5 6
  have r3_6_5_8 := rect 3 6 5 8
  have r3_8_5_6 := rect 3 8 5 6
  have r3_6_5_9 := rect 3 6 5 9
  have r3_9_5_6 := rect 3 9 5 6
  have r3_6_5_10 := rect 3 6 5 10
  have r3_10_5_6 := rect 3 10 5 6
  have r3_6_5_11 := rect 3 6 5 11
  have r3_11_5_6 := rect 3 11 5 6
  have r3_6_5_12 := rect 3 6 5 12
  have r3_12_5_6 := rect 3 12 5 6
  have r3_6_5_13 := rect 3 6 5 13
  have r3_13_5_6 := rect 3 13 5 6
  have r3_6_5_14 := rect 3 6 5 14
  have r3_14_5_6 := rect 3 14 5 6
  have r3_7_5_8 := rect 3 7 5 8
  have r3_8_5_7 := rect 3 8 5 7
  have r3_7_5_9 := rect 3 7 5 9
  have r3_9_5_7 := rect 3 9 5 7
  have r3_7_5_10 := rect 3 7 5 10
  have r3_10_5_7 := rect 3 10 5 7
  have r3_7_5_11 := rect 3 7 5 11
  have r3_11_5_7 := rect 3 11 5 7
  have r3_7_5_12 := rect 3 7 5 12
  have r3_12_5_7 := rect 3 12 5 7
  have r3_7_5_13 := rect 3 7 5 13
  have r3_13_5_7 := rect 3 13 5 7
  have r3_7_5_14 := rect 3 7 5 14
  have r3_14_5_7 := rect 3 14 5 7
  have r3_8_5_9 := rect 3 8 5 9
  have r3_9_5_8 := rect 3 9 5 8
  have r3_8_5_10 := rect 3 8 5 10
  have r3_10_5_8 := rect 3 10 5 8
  have r3_8_5_11 := rect 3 8 5 11
  have r3_11_5_8 := rect 3 11 5 8
  have r3_8_5_12 := rect 3 8 5 12
  have r3_12_5_8 := rect 3 12 5 8
  have r3_8_5_13 := rect 3 8 5 13
  have r3_13_5_8 := rect 3 13 5 8
  have r3_8_5_14 := rect 3 8 5 14
  have r3_14_5_8 := rect 3 14 5 8
  have r3_9_5_10 := rect 3 9 5 10
  have r3_10_5_9 := rect 3 10 5 9
  have r3_9_5_11 := rect 3 9 5 11
  have r3_11_5_9 := rect 3 11 5 9
  have r3_9_5_12 := rect 3 9 5 12
  have r3_12_5_9 := rect 3 12 5 9
  have r3_9_5_13 := rect 3 9 5 13
  have r3_13_5_9 := rect 3 13 5 9
  have r3_9_5_14 := rect 3 9 5 14
  have r3_14_5_9 := rect 3 14 5 9
  have r3_10_5_11 := rect 3 10 5 11
  have r3_11_5_10 := rect 3 11 5 10
  have r3_10_5_12 := rect 3 10 5 12
  have r3_12_5_10 := rect 3 12 5 10
  have r3_10_5_13 := rect 3 10 5 13
  have r3_13_5_10 := rect 3 13 5 10
  have r3_10_5_14 := rect 3 10 5 14
  have r3_14_5_10 := rect 3 14 5 10
  have r3_11_5_12 := rect 3 11 5 12
  have r3_12_5_11 := rect 3 12 5 11
  have r3_11_5_13 := rect 3 11 5 13
  have r3_13_5_11 := rect 3 13 5 11
  have r3_12_5_13 := rect 3 12 5 13
  have r3_13_5_12 := rect 3 13 5 12
  have r3_12_5_14 := rect 3 12 5 14
  have r3_14_5_12 := rect 3 14 5 12
  have r4_0_5_1 := rect 4 0 5 1
  have r4_1_5_0 := rect 4 1 5 0
  have r4_0_5_2 := rect 4 0 5 2
  have r4_2_5_0 := rect 4 2 5 0
  have r4_0_5_3 := rect 4 0 5 3
  have r4_3_5_0 := rect 4 3 5 0
  have r4_0_5_4 := rect 4 0 5 4
  have r4_4_5_0 := rect 4 4 5 0
  have r4_0_5_5 := rect 4 0 5 5
  have r4_5_5_0 := rect 4 5 5 0
  have r4_0_5_6 := rect 4 0 5 6
  have r4_6_5_0 := rect 4 6 5 0
  have r4_0_5_7 := rect 4 0 5 7
  have r4_7_5_0 := rect 4 7 5 0
  have r4_0_5_8 := rect 4 0 5 8
  have r4_8_5_0 := rect 4 8 5 0
  have r4_0_5_9 := rect 4 0 5 9
  have r4_9_5_0 := rect 4 9 5 0
  have r4_0_5_10 := rect 4 0 5 10
  have r4_10_5_0 := rect 4 10 5 0
  have r4_0_5_12 := rect 4 0 5 12
  have r4_12_5_0 := rect 4 12 5 0
  have r4_0_5_14 := rect 4 0 5 14
  have r4_14_5_0 := rect 4 14 5 0
  have r4_1_5_2 := rect 4 1 5 2
  have r4_2_5_1 := rect 4 2 5 1
  have r4_1_5_3 := rect 4 1 5 3
  have r4_3_5_1 := rect 4 3 5 1
  have r4_1_5_4 := rect 4 1 5 4
  have r4_4_5_1 := rect 4 4 5 1
  have r4_1_5_5 := rect 4 1 5 5
  have r4_5_5_1 := rect 4 5 5 1
  have r4_1_5_6 := rect 4 1 5 6
  have r4_6_5_1 := rect 4 6 5 1
  have r4_1_5_7 := rect 4 1 5 7
  have r4_7_5_1 := rect 4 7 5 1
  have r4_1_5_8 := rect 4 1 5 8
  have r4_8_5_1 := rect 4 8 5 1
  have r4_1_5_9 := rect 4 1 5 9
  have r4_9_5_1 := rect 4 9 5 1
  have r4_1_5_11 := rect 4 1 5 11
  have r4_11_5_1 := rect 4 11 5 1
  have r4_1_5_12 := rect 4 1 5 12
  have r4_12_5_1 := rect 4 12 5 1
  have r4_2_5_3 := rect 4 2 5 3
  have r4_3_5_2 := rect 4 3 5 2
  have r4_2_5_4 := rect 4 2 5 4
  have r4_4_5_2 := rect 4 4 5 2
  have r4_2_5_5 := rect 4 2 5 5
  have r4_5_5_2 := rect 4 5 5 2
  have r4_2_5_6 := rect 4 2 5 6
  have r4_6_5_2 := rect 4 6 5 2
  have r4_2_5_7 := rect 4 2 5 7
  have r4_7_5_2 := rect 4 7 5 2
  have r4_2_5_8 := rect 4 2 5 8
  have r4_8_5_2 := rect 4 8 5 2
  have r4_2_5_9 := rect 4 2 5 9
  have r4_9_5_2 := rect 4 9 5 2
  have r4_2_5_10 := rect 4 2 5 10
  have r4_10_5_2 := rect 4 10 5 2
  have r4_2_5_12 := rect 4 2 5 12
  have r4_12_5_2 := rect 4 12 5 2
  have r4_2_5_14 := rect 4 2 5 14
  have r4_14_5_2 := rect 4 14 5 2
  have r4_3_5_4 := rect 4 3 5 4
  have r4_4_5_3 := rect 4 4 5 3
  have r4_3_5_5 := rect 4 3 5 5
  have r4_5_5_3 := rect 4 5 5 3
  have r4_3_5_6 := rect 4 3 5 6
  have r4_6_5_3 := rect 4 6 5 3
  have r4_3_5_7 := rect 4 3 5 7
  have r4_7_5_3 := rect 4 7 5 3
  have r4_3_5_8 := rect 4 3 5 8
  have r4_8_5_3 := rect 4 8 5 3
  have r4_3_5_9 := rect 4 3 5 9
  have r4_9_5_3 := rect 4 9 5 3
  have r4_4_5_5 := rect 4 4 5 5
  have r4_5_5_4 := rect 4 5 5 4
  have r4_4_5_6 := rect 4 4 5 6
  have r4_6_5_4 := rect 4 6 5 4
  have r4_4_5_7 := rect 4 4 5 7
  have r4_7_5_4 := rect 4 7 5 4
  have r4_4_5_8 := rect 4 4 5 8
  have r4_8_5_4 := rect 4 8 5 4
  have r4_4_5_9 := rect 4 4 5 9
  have r4_9_5_4 := rect 4 9 5 4
  have r4_5_5_6 := rect 4 5 5 6
  have r4_6_5_5 := rect 4 6 5 5
  have r4_5_5_7 := rect 4 5 5 7
  have r4_7_5_5 := rect 4 7 5 5
  have r4_5_5_8 := rect 4 5 5 8
  have r4_8_5_5 := rect 4 8 5 5
  have r4_5_5_9 := rect 4 5 5 9
  have r4_9_5_5 := rect 4 9 5 5
  have r4_5_5_11 := rect 4 5 5 11
  have r4_11_5_5 := rect 4 11 5 5
  have r4_5_5_12 := rect 4 5 5 12
  have r4_12_5_5 := rect 4 12 5 5
  have r4_5_5_13 := rect 4 5 5 13
  have r4_13_5_5 := rect 4 13 5 5
  have r4_6_5_7 := rect 4 6 5 7
  have r4_7_5_6 := rect 4 7 5 6
  have r4_6_5_8 := rect 4 6 5 8
  have r4_8_5_6 := rect 4 8 5 6
  have r4_6_5_9 := rect 4 6 5 9
  have r4_9_5_6 := rect 4 9 5 6
  have r4_6_5_10 := rect 4 6 5 10
  have r4_10_5_6 := rect 4 10 5 6
  have r4_6_5_11 := rect 4 6 5 11
  have r4_11_5_6 := rect 4 11 5 6
  have r4_6_5_12 := rect 4 6 5 12
  have r4_12_5_6 := rect 4 12 5 6
  have r4_6_5_13 := rect 4 6 5 13
  have r4_13_5_6 := rect 4 13 5 6
  have r4_6_5_14 := rect 4 6 5 14
  have r4_14_5_6 := rect 4 14 5 6
  have r4_7_5_8 := rect 4 7 5 8
  have r4_8_5_7 := rect 4 8 5 7
  have r4_7_5_9 := rect 4 7 5 9
  have r4_9_5_7 := rect 4 9 5 7
  have r4_7_5_10 := rect 4 7 5 10
  have r4_10_5_7 := rect 4 10 5 7
  have r4_7_5_11 := rect 4 7 5 11
  have r4_11_5_7 := rect 4 11 5 7
  have r4_7_5_12 := rect 4 7 5 12
  have r4_12_5_7 := rect 4 12 5 7
  have r4_7_5_13 := rect 4 7 5 13
  have r4_13_5_7 := rect 4 13 5 7
  have r4_7_5_14 := rect 4 7 5 14
  have r4_14_5_7 := rect 4 14 5 7
  have r4_8_5_9 := rect 4 8 5 9
  have r4_9_5_8 := rect 4 9 5 8
  have r4_8_5_10 := rect 4 8 5 10
  have r4_10_5_8 := rect 4 10 5 8
  have r4_8_5_11 := rect 4 8 5 11
  have r4_11_5_8 := rect 4 11 5 8
  have r4_8_5_12 := rect 4 8 5 12
  have r4_12_5_8 := rect 4 12 5 8
  have r4_8_5_14 := rect 4 8 5 14
  have r4_14_5_8 := rect 4 14 5 8
  have r4_9_5_10 := rect 4 9 5 10
  have r4_10_5_9 := rect 4 10 5 9
  have r4_9_5_11 := rect 4 9 5 11
  have r4_11_5_9 := rect 4 11 5 9
  have r4_9_5_12 := rect 4 9 5 12
  have r4_12_5_9 := rect 4 12 5 9
  have r4_9_5_13 := rect 4 9 5 13
  have r4_13_5_9 := rect 4 13 5 9
  have r4_9_5_14 := rect 4 9 5 14
  have r4_14_5_9 := rect 4 14 5 9
  have r4_10_5_12 := rect 4 10 5 12
  have r4_12_5_10 := rect 4 12 5 10
  have r4_10_5_14 := rect 4 10 5 14
  have r4_14_5_10 := rect 4 14 5 10
  have r4_11_5_12 := rect 4 11 5 12
  have r4_12_5_11 := rect 4 12 5 11
  have r4_11_5_13 := rect 4 11 5 13
  have r4_13_5_11 := rect 4 13 5 11
  have r4_12_5_13 := rect 4 12 5 13
  have r4_13_5_12 := rect 4 13 5 12
  have r4_12_5_14 := rect 4 12 5 14
  have r4_14_5_12 := rect 4 14 5 12
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p1 : Fin 5 → Nat := ![585,596,662,1110,1254]
private def n1 : Fin 15 → Nat := ![87,93,182,533,542,581,674,676,711,721,1094,1108,1126,1174,1555]
private def bits1 : Fin 5 → Fin 15 → BitVec 16 := ![![4138,4136,5546,296,298,8,1410,1416,1034,1056,20490,20520,20618,21802,16674],![4098,4096,5506,256,258,16,1430,1424,1042,1028,20498,20480,20626,21762,16646],![4608,4609,4224,513,512,529,148,145,16,5,21008,20993,21136,20480,16900],![8192,8193,9600,8449,8448,8209,9620,9617,9232,9221,16,1,144,1280,260],![8800,8801,8480,9057,9056,8769,8452,8449,8256,8293,576,609,512,352,868]]
theorem force1 : Forced ((List.ofFn p1).map board) ((List.ofFn n1).map board) := by
  apply gridClosed p1 n1 bits1 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4138 (f 0 0)=true := hit 0 0
  have h0_1 : flag 4136 (f 0 1)=true := hit 0 1
  have h0_2 : flag 5546 (f 0 2)=true := hit 0 2
  have h0_3 : flag 296 (f 0 3)=true := hit 0 3
  have h0_4 : flag 298 (f 0 4)=true := hit 0 4
  have h0_5 : flag 8 (f 0 5)=true := hit 0 5
  have h0_6 : flag 1410 (f 0 6)=true := hit 0 6
  have h0_7 : flag 1416 (f 0 7)=true := hit 0 7
  have h0_8 : flag 1034 (f 0 8)=true := hit 0 8
  have h0_9 : flag 1056 (f 0 9)=true := hit 0 9
  have h0_10 : flag 20490 (f 0 10)=true := hit 0 10
  have h0_11 : flag 20520 (f 0 11)=true := hit 0 11
  have h0_12 : flag 20618 (f 0 12)=true := hit 0 12
  have h0_13 : flag 21802 (f 0 13)=true := hit 0 13
  have h0_14 : flag 16674 (f 0 14)=true := hit 0 14
  have h1_0 : flag 4098 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4096 (f 1 1)=true := hit 1 1
  have h1_2 : flag 5506 (f 1 2)=true := hit 1 2
  have h1_3 : flag 256 (f 1 3)=true := hit 1 3
  have h1_4 : flag 258 (f 1 4)=true := hit 1 4
  have h1_5 : flag 16 (f 1 5)=true := hit 1 5
  have h1_6 : flag 1430 (f 1 6)=true := hit 1 6
  have h1_7 : flag 1424 (f 1 7)=true := hit 1 7
  have h1_8 : flag 1042 (f 1 8)=true := hit 1 8
  have h1_9 : flag 1028 (f 1 9)=true := hit 1 9
  have h1_10 : flag 20498 (f 1 10)=true := hit 1 10
  have h1_11 : flag 20480 (f 1 11)=true := hit 1 11
  have h1_12 : flag 20626 (f 1 12)=true := hit 1 12
  have h1_13 : flag 21762 (f 1 13)=true := hit 1 13
  have h1_14 : flag 16646 (f 1 14)=true := hit 1 14
  have h2_0 : flag 4608 (f 2 0)=true := hit 2 0
  have h2_1 : flag 4609 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4224 (f 2 2)=true := hit 2 2
  have h2_3 : flag 513 (f 2 3)=true := hit 2 3
  have h2_4 : flag 512 (f 2 4)=true := hit 2 4
  have h2_5 : flag 529 (f 2 5)=true := hit 2 5
  have h2_6 : flag 148 (f 2 6)=true := hit 2 6
  have h2_7 : flag 145 (f 2 7)=true := hit 2 7
  have h2_8 : flag 16 (f 2 8)=true := hit 2 8
  have h2_9 : flag 5 (f 2 9)=true := hit 2 9
  have h2_10 : flag 21008 (f 2 10)=true := hit 2 10
  have h2_11 : flag 20993 (f 2 11)=true := hit 2 11
  have h2_12 : flag 21136 (f 2 12)=true := hit 2 12
  have h2_13 : flag 20480 (f 2 13)=true := hit 2 13
  have h2_14 : flag 16900 (f 2 14)=true := hit 2 14
  have h3_0 : flag 8192 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8193 (f 3 1)=true := hit 3 1
  have h3_2 : flag 9600 (f 3 2)=true := hit 3 2
  have h3_3 : flag 8449 (f 3 3)=true := hit 3 3
  have h3_4 : flag 8448 (f 3 4)=true := hit 3 4
  have h3_5 : flag 8209 (f 3 5)=true := hit 3 5
  have h3_6 : flag 9620 (f 3 6)=true := hit 3 6
  have h3_7 : flag 9617 (f 3 7)=true := hit 3 7
  have h3_8 : flag 9232 (f 3 8)=true := hit 3 8
  have h3_9 : flag 9221 (f 3 9)=true := hit 3 9
  have h3_10 : flag 16 (f 3 10)=true := hit 3 10
  have h3_11 : flag 1 (f 3 11)=true := hit 3 11
  have h3_12 : flag 144 (f 3 12)=true := hit 3 12
  have h3_13 : flag 1280 (f 3 13)=true := hit 3 13
  have h3_14 : flag 260 (f 3 14)=true := hit 3 14
  have h4_0 : flag 8800 (f 4 0)=true := hit 4 0
  have h4_1 : flag 8801 (f 4 1)=true := hit 4 1
  have h4_2 : flag 8480 (f 4 2)=true := hit 4 2
  have h4_3 : flag 9057 (f 4 3)=true := hit 4 3
  have h4_4 : flag 9056 (f 4 4)=true := hit 4 4
  have h4_5 : flag 8769 (f 4 5)=true := hit 4 5
  have h4_6 : flag 8452 (f 4 6)=true := hit 4 6
  have h4_7 : flag 8449 (f 4 7)=true := hit 4 7
  have h4_8 : flag 8256 (f 4 8)=true := hit 4 8
  have h4_9 : flag 8293 (f 4 9)=true := hit 4 9
  have h4_10 : flag 576 (f 4 10)=true := hit 4 10
  have h4_11 : flag 609 (f 4 11)=true := hit 4 11
  have h4_12 : flag 512 (f 4 12)=true := hit 4 12
  have h4_13 : flag 352 (f 4 13)=true := hit 4 13
  have h4_14 : flag 868 (f 4 14)=true := hit 4 14
  have r0_0_1_1 := rect 0 0 1 1
  have r0_1_1_0 := rect 0 1 1 0
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_1_4 := rect 0 0 1 4
  have r0_4_1_0 := rect 0 4 1 0
  have r0_0_1_6 := rect 0 0 1 6
  have r0_6_1_0 := rect 0 6 1 0
  have r0_0_1_8 := rect 0 0 1 8
  have r0_8_1_0 := rect 0 8 1 0
  have r0_0_1_10 := rect 0 0 1 10
  have r0_10_1_0 := rect 0 10 1 0
  have r0_0_1_11 := rect 0 0 1 11
  have r0_11_1_0 := rect 0 11 1 0
  have r0_0_1_12 := rect 0 0 1 12
  have r0_12_1_0 := rect 0 12 1 0
  have r0_0_1_13 := rect 0 0 1 13
  have r0_13_1_0 := rect 0 13 1 0
  have r0_0_1_14 := rect 0 0 1 14
  have r0_14_1_0 := rect 0 14 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_1_10 := rect 0 1 1 10
  have r0_10_1_1 := rect 0 10 1 1
  have r0_1_1_11 := rect 0 1 1 11
  have r0_11_1_1 := rect 0 11 1 1
  have r0_1_1_12 := rect 0 1 1 12
  have r0_12_1_1 := rect 0 12 1 1
  have r0_1_1_13 := rect 0 1 1 13
  have r0_13_1_1 := rect 0 13 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_2_1_4 := rect 0 2 1 4
  have r0_4_1_2 := rect 0 4 1 2
  have r0_2_1_6 := rect 0 2 1 6
  have r0_6_1_2 := rect 0 6 1 2
  have r0_2_1_7 := rect 0 2 1 7
  have r0_7_1_2 := rect 0 7 1 2
  have r0_2_1_8 := rect 0 2 1 8
  have r0_8_1_2 := rect 0 8 1 2
  have r0_2_1_9 := rect 0 2 1 9
  have r0_9_1_2 := rect 0 9 1 2
  have r0_2_1_10 := rect 0 2 1 10
  have r0_10_1_2 := rect 0 10 1 2
  have r0_2_1_11 := rect 0 2 1 11
  have r0_11_1_2 := rect 0 11 1 2
  have r0_2_1_12 := rect 0 2 1 12
  have r0_12_1_2 := rect 0 12 1 2
  have r0_2_1_13 := rect 0 2 1 13
  have r0_13_1_2 := rect 0 13 1 2
  have r0_2_1_14 := rect 0 2 1 14
  have r0_14_1_2 := rect 0 14 1 2
  have r0_3_1_4 := rect 0 3 1 4
  have r0_4_1_3 := rect 0 4 1 3
  have r0_3_1_6 := rect 0 3 1 6
  have r0_6_1_3 := rect 0 6 1 3
  have r0_3_1_7 := rect 0 3 1 7
  have r0_7_1_3 := rect 0 7 1 3
  have r0_3_1_13 := rect 0 3 1 13
  have r0_13_1_3 := rect 0 13 1 3
  have r0_3_1_14 := rect 0 3 1 14
  have r0_14_1_3 := rect 0 14 1 3
  have r0_4_1_6 := rect 0 4 1 6
  have r0_6_1_4 := rect 0 6 1 4
  have r0_4_1_7 := rect 0 4 1 7
  have r0_7_1_4 := rect 0 7 1 4
  have r0_4_1_8 := rect 0 4 1 8
  have r0_8_1_4 := rect 0 8 1 4
  have r0_4_1_10 := rect 0 4 1 10
  have r0_10_1_4 := rect 0 10 1 4
  have r0_4_1_12 := rect 0 4 1 12
  have r0_12_1_4 := rect 0 12 1 4
  have r0_4_1_13 := rect 0 4 1 13
  have r0_13_1_4 := rect 0 13 1 4
  have r0_4_1_14 := rect 0 4 1 14
  have r0_14_1_4 := rect 0 14 1 4
  have r0_6_1_7 := rect 0 6 1 7
  have r0_7_1_6 := rect 0 7 1 6
  have r0_6_1_8 := rect 0 6 1 8
  have r0_8_1_6 := rect 0 8 1 6
  have r0_6_1_9 := rect 0 6 1 9
  have r0_9_1_6 := rect 0 9 1 6
  have r0_6_1_10 := rect 0 6 1 10
  have r0_10_1_6 := rect 0 10 1 6
  have r0_6_1_12 := rect 0 6 1 12
  have r0_12_1_6 := rect 0 12 1 6
  have r0_6_1_13 := rect 0 6 1 13
  have r0_13_1_6 := rect 0 13 1 6
  have r0_6_1_14 := rect 0 6 1 14
  have r0_14_1_6 := rect 0 14 1 6
  have r0_7_1_8 := rect 0 7 1 8
  have r0_8_1_7 := rect 0 8 1 7
  have r0_7_1_9 := rect 0 7 1 9
  have r0_9_1_7 := rect 0 9 1 7
  have r0_7_1_12 := rect 0 7 1 12
  have r0_12_1_7 := rect 0 12 1 7
  have r0_7_1_13 := rect 0 7 1 13
  have r0_13_1_7 := rect 0 13 1 7
  have r0_7_1_14 := rect 0 7 1 14
  have r0_14_1_7 := rect 0 14 1 7
  have r0_8_1_9 := rect 0 8 1 9
  have r0_9_1_8 := rect 0 9 1 8
  have r0_8_1_10 := rect 0 8 1 10
  have r0_10_1_8 := rect 0 10 1 8
  have r0_8_1_12 := rect 0 8 1 12
  have r0_12_1_8 := rect 0 12 1 8
  have r0_8_1_13 := rect 0 8 1 13
  have r0_13_1_8 := rect 0 13 1 8
  have r0_8_1_14 := rect 0 8 1 14
  have r0_14_1_8 := rect 0 14 1 8
  have r0_9_1_13 := rect 0 9 1 13
  have r0_13_1_9 := rect 0 13 1 9
  have r0_10_1_11 := rect 0 10 1 11
  have r0_11_1_10 := rect 0 11 1 10
  have r0_10_1_12 := rect 0 10 1 12
  have r0_12_1_10 := rect 0 12 1 10
  have r0_10_1_13 := rect 0 10 1 13
  have r0_13_1_10 := rect 0 13 1 10
  have r0_10_1_14 := rect 0 10 1 14
  have r0_14_1_10 := rect 0 14 1 10
  have r0_11_1_12 := rect 0 11 1 12
  have r0_12_1_11 := rect 0 12 1 11
  have r0_11_1_13 := rect 0 11 1 13
  have r0_13_1_11 := rect 0 13 1 11
  have r0_11_1_14 := rect 0 11 1 14
  have r0_14_1_11 := rect 0 14 1 11
  have r0_12_1_13 := rect 0 12 1 13
  have r0_13_1_12 := rect 0 13 1 12
  have r0_12_1_14 := rect 0 12 1 14
  have r0_14_1_12 := rect 0 14 1 12
  have r0_13_1_14 := rect 0 13 1 14
  have r0_14_1_13 := rect 0 14 1 13
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_0_2_10 := rect 0 0 2 10
  have r0_10_2_0 := rect 0 10 2 0
  have r0_0_2_11 := rect 0 0 2 11
  have r0_11_2_0 := rect 0 11 2 0
  have r0_0_2_12 := rect 0 0 2 12
  have r0_12_2_0 := rect 0 12 2 0
  have r0_0_2_13 := rect 0 0 2 13
  have r0_13_2_0 := rect 0 13 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_2_10 := rect 0 1 2 10
  have r0_10_2_1 := rect 0 10 2 1
  have r0_1_2_11 := rect 0 1 2 11
  have r0_11_2_1 := rect 0 11 2 1
  have r0_1_2_12 := rect 0 1 2 12
  have r0_12_2_1 := rect 0 12 2 1
  have r0_1_2_13 := rect 0 1 2 13
  have r0_13_2_1 := rect 0 13 2 1
  have r0_2_2_6 := rect 0 2 2 6
  have r0_6_2_2 := rect 0 6 2 2
  have r0_2_2_7 := rect 0 2 2 7
  have r0_7_2_2 := rect 0 7 2 2
  have r0_2_2_10 := rect 0 2 2 10
  have r0_10_2_2 := rect 0 10 2 2
  have r0_2_2_11 := rect 0 2 2 11
  have r0_11_2_2 := rect 0 11 2 2
  have r0_2_2_12 := rect 0 2 2 12
  have r0_12_2_2 := rect 0 12 2 2
  have r0_2_2_13 := rect 0 2 2 13
  have r0_13_2_2 := rect 0 13 2 2
  have r0_6_2_7 := rect 0 6 2 7
  have r0_7_2_6 := rect 0 7 2 6
  have r0_6_2_12 := rect 0 6 2 12
  have r0_12_2_6 := rect 0 12 2 6
  have r0_7_2_12 := rect 0 7 2 12
  have r0_12_2_7 := rect 0 12 2 7
  have r0_10_2_11 := rect 0 10 2 11
  have r0_11_2_10 := rect 0 11 2 10
  have r0_10_2_12 := rect 0 10 2 12
  have r0_12_2_10 := rect 0 12 2 10
  have r0_10_2_13 := rect 0 10 2 13
  have r0_13_2_10 := rect 0 13 2 10
  have r0_10_2_14 := rect 0 10 2 14
  have r0_14_2_10 := rect 0 14 2 10
  have r0_11_2_12 := rect 0 11 2 12
  have r0_12_2_11 := rect 0 12 2 11
  have r0_11_2_13 := rect 0 11 2 13
  have r0_13_2_11 := rect 0 13 2 11
  have r0_11_2_14 := rect 0 11 2 14
  have r0_14_2_11 := rect 0 14 2 11
  have r0_12_2_13 := rect 0 12 2 13
  have r0_13_2_12 := rect 0 13 2 12
  have r0_12_2_14 := rect 0 12 2 14
  have r0_14_2_12 := rect 0 14 2 12
  have r0_13_2_14 := rect 0 13 2 14
  have r0_14_2_13 := rect 0 14 2 13
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r0_2_3_4 := rect 0 2 3 4
  have r0_4_3_2 := rect 0 4 3 2
  have r0_2_3_6 := rect 0 2 3 6
  have r0_6_3_2 := rect 0 6 3 2
  have r0_2_3_7 := rect 0 2 3 7
  have r0_7_3_2 := rect 0 7 3 2
  have r0_2_3_8 := rect 0 2 3 8
  have r0_8_3_2 := rect 0 8 3 2
  have r0_2_3_9 := rect 0 2 3 9
  have r0_9_3_2 := rect 0 9 3 2
  have r0_2_3_12 := rect 0 2 3 12
  have r0_12_3_2 := rect 0 12 3 2
  have r0_2_3_13 := rect 0 2 3 13
  have r0_13_3_2 := rect 0 13 3 2
  have r0_2_3_14 := rect 0 2 3 14
  have r0_14_3_2 := rect 0 14 3 2
  have r0_3_3_4 := rect 0 3 3 4
  have r0_4_3_3 := rect 0 4 3 3
  have r0_3_3_6 := rect 0 3 3 6
  have r0_6_3_3 := rect 0 6 3 3
  have r0_3_3_7 := rect 0 3 3 7
  have r0_7_3_3 := rect 0 7 3 3
  have r0_3_3_13 := rect 0 3 3 13
  have r0_13_3_3 := rect 0 13 3 3
  have r0_3_3_14 := rect 0 3 3 14
  have r0_14_3_3 := rect 0 14 3 3
  have r0_4_3_6 := rect 0 4 3 6
  have r0_6_3_4 := rect 0 6 3 4
  have r0_4_3_7 := rect 0 4 3 7
  have r0_7_3_4 := rect 0 7 3 4
  have r0_4_3_13 := rect 0 4 3 13
  have r0_13_3_4 := rect 0 13 3 4
  have r0_4_3_14 := rect 0 4 3 14
  have r0_14_3_4 := rect 0 14 3 4
  have r0_6_3_7 := rect 0 6 3 7
  have r0_7_3_6 := rect 0 7 3 6
  have r0_6_3_8 := rect 0 6 3 8
  have r0_8_3_6 := rect 0 8 3 6
  have r0_6_3_9 := rect 0 6 3 9
  have r0_9_3_6 := rect 0 9 3 6
  have r0_6_3_12 := rect 0 6 3 12
  have r0_12_3_6 := rect 0 12 3 6
  have r0_6_3_13 := rect 0 6 3 13
  have r0_13_3_6 := rect 0 13 3 6
  have r0_6_3_14 := rect 0 6 3 14
  have r0_14_3_6 := rect 0 14 3 6
  have r0_7_3_8 := rect 0 7 3 8
  have r0_8_3_7 := rect 0 8 3 7
  have r0_7_3_9 := rect 0 7 3 9
  have r0_9_3_7 := rect 0 9 3 7
  have r0_7_3_12 := rect 0 7 3 12
  have r0_12_3_7 := rect 0 12 3 7
  have r0_7_3_13 := rect 0 7 3 13
  have r0_13_3_7 := rect 0 13 3 7
  have r0_7_3_14 := rect 0 7 3 14
  have r0_14_3_7 := rect 0 14 3 7
  have r0_8_3_9 := rect 0 8 3 9
  have r0_9_3_8 := rect 0 9 3 8
  have r0_8_3_13 := rect 0 8 3 13
  have r0_13_3_8 := rect 0 13 3 8
  have r0_9_3_13 := rect 0 9 3 13
  have r0_13_3_9 := rect 0 13 3 9
  have r0_13_3_14 := rect 0 13 3 14
  have r0_14_3_13 := rect 0 14 3 13
  have r0_0_4_1 := rect 0 0 4 1
  have r0_1_4_0 := rect 0 1 4 0
  have r0_0_4_2 := rect 0 0 4 2
  have r0_2_4_0 := rect 0 2 4 0
  have r0_0_4_3 := rect 0 0 4 3
  have r0_3_4_0 := rect 0 3 4 0
  have r0_0_4_4 := rect 0 0 4 4
  have r0_4_4_0 := rect 0 4 4 0
  have r0_0_4_9 := rect 0 0 4 9
  have r0_9_4_0 := rect 0 9 4 0
  have r0_0_4_11 := rect 0 0 4 11
  have r0_11_4_0 := rect 0 11 4 0
  have r0_0_4_13 := rect 0 0 4 13
  have r0_13_4_0 := rect 0 13 4 0
  have r0_0_4_14 := rect 0 0 4 14
  have r0_14_4_0 := rect 0 14 4 0
  have r0_1_4_2 := rect 0 1 4 2
  have r0_2_4_1 := rect 0 2 4 1
  have r0_1_4_3 := rect 0 1 4 3
  have r0_3_4_1 := rect 0 3 4 1
  have r0_1_4_4 := rect 0 1 4 4
  have r0_4_4_1 := rect 0 4 4 1
  have r0_1_4_9 := rect 0 1 4 9
  have r0_9_4_1 := rect 0 9 4 1
  have r0_1_4_11 := rect 0 1 4 11
  have r0_11_4_1 := rect 0 11 4 1
  have r0_1_4_13 := rect 0 1 4 13
  have r0_13_4_1 := rect 0 13 4 1
  have r0_1_4_14 := rect 0 1 4 14
  have r0_14_4_1 := rect 0 14 4 1
  have r0_2_4_3 := rect 0 2 4 3
  have r0_3_4_2 := rect 0 3 4 2
  have r0_2_4_4 := rect 0 2 4 4
  have r0_4_4_2 := rect 0 4 4 2
  have r0_2_4_6 := rect 0 2 4 6
  have r0_6_4_2 := rect 0 6 4 2
  have r0_2_4_7 := rect 0 2 4 7
  have r0_7_4_2 := rect 0 7 4 2
  have r0_2_4_9 := rect 0 2 4 9
  have r0_9_4_2 := rect 0 9 4 2
  have r0_2_4_11 := rect 0 2 4 11
  have r0_11_4_2 := rect 0 11 4 2
  have r0_2_4_13 := rect 0 2 4 13
  have r0_13_4_2 := rect 0 13 4 2
  have r0_2_4_14 := rect 0 2 4 14
  have r0_14_4_2 := rect 0 14 4 2
  have r0_3_4_4 := rect 0 3 4 4
  have r0_4_4_3 := rect 0 4 4 3
  have r0_3_4_6 := rect 0 3 4 6
  have r0_6_4_3 := rect 0 6 4 3
  have r0_3_4_7 := rect 0 3 4 7
  have r0_7_4_3 := rect 0 7 4 3
  have r0_3_4_9 := rect 0 3 4 9
  have r0_9_4_3 := rect 0 9 4 3
  have r0_3_4_11 := rect 0 3 4 11
  have r0_11_4_3 := rect 0 11 4 3
  have r0_3_4_13 := rect 0 3 4 13
  have r0_13_4_3 := rect 0 13 4 3
  have r0_3_4_14 := rect 0 3 4 14
  have r0_14_4_3 := rect 0 14 4 3
  have r0_4_4_6 := rect 0 4 4 6
  have r0_6_4_4 := rect 0 6 4 4
  have r0_4_4_7 := rect 0 4 4 7
  have r0_7_4_4 := rect 0 7 4 4
  have r0_4_4_9 := rect 0 4 4 9
  have r0_9_4_4 := rect 0 9 4 4
  have r0_4_4_11 := rect 0 4 4 11
  have r0_11_4_4 := rect 0 11 4 4
  have r0_4_4_13 := rect 0 4 4 13
  have r0_13_4_4 := rect 0 13 4 4
  have r0_4_4_14 := rect 0 4 4 14
  have r0_14_4_4 := rect 0 14 4 4
  have r0_6_4_7 := rect 0 6 4 7
  have r0_7_4_6 := rect 0 7 4 6
  have r0_6_4_13 := rect 0 6 4 13
  have r0_13_4_6 := rect 0 13 4 6
  have r0_6_4_14 := rect 0 6 4 14
  have r0_14_4_6 := rect 0 14 4 6
  have r0_7_4_13 := rect 0 7 4 13
  have r0_13_4_7 := rect 0 13 4 7
  have r0_7_4_14 := rect 0 7 4 14
  have r0_14_4_7 := rect 0 14 4 7
  have r0_9_4_11 := rect 0 9 4 11
  have r0_11_4_9 := rect 0 11 4 9
  have r0_9_4_13 := rect 0 9 4 13
  have r0_13_4_9 := rect 0 13 4 9
  have r0_9_4_14 := rect 0 9 4 14
  have r0_14_4_9 := rect 0 14 4 9
  have r0_11_4_13 := rect 0 11 4 13
  have r0_13_4_11 := rect 0 13 4 11
  have r0_11_4_14 := rect 0 11 4 14
  have r0_14_4_11 := rect 0 14 4 11
  have r0_13_4_14 := rect 0 13 4 14
  have r0_14_4_13 := rect 0 14 4 13
  have r1_0_2_1 := rect 1 0 2 1
  have r1_1_2_0 := rect 1 1 2 0
  have r1_0_2_2 := rect 1 0 2 2
  have r1_2_2_0 := rect 1 2 2 0
  have r1_0_2_10 := rect 1 0 2 10
  have r1_10_2_0 := rect 1 10 2 0
  have r1_0_2_11 := rect 1 0 2 11
  have r1_11_2_0 := rect 1 11 2 0
  have r1_0_2_12 := rect 1 0 2 12
  have r1_12_2_0 := rect 1 12 2 0
  have r1_0_2_13 := rect 1 0 2 13
  have r1_13_2_0 := rect 1 13 2 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_10 := rect 1 1 2 10
  have r1_10_2_1 := rect 1 10 2 1
  have r1_1_2_11 := rect 1 1 2 11
  have r1_11_2_1 := rect 1 11 2 1
  have r1_1_2_12 := rect 1 1 2 12
  have r1_12_2_1 := rect 1 12 2 1
  have r1_1_2_13 := rect 1 1 2 13
  have r1_13_2_1 := rect 1 13 2 1
  have r1_2_2_6 := rect 1 2 2 6
  have r1_6_2_2 := rect 1 6 2 2
  have r1_2_2_7 := rect 1 2 2 7
  have r1_7_2_2 := rect 1 7 2 2
  have r1_2_2_10 := rect 1 2 2 10
  have r1_10_2_2 := rect 1 10 2 2
  have r1_2_2_11 := rect 1 2 2 11
  have r1_11_2_2 := rect 1 11 2 2
  have r1_2_2_12 := rect 1 2 2 12
  have r1_12_2_2 := rect 1 12 2 2
  have r1_2_2_13 := rect 1 2 2 13
  have r1_13_2_2 := rect 1 13 2 2
  have r1_5_2_6 := rect 1 5 2 6
  have r1_6_2_5 := rect 1 6 2 5
  have r1_5_2_7 := rect 1 5 2 7
  have r1_7_2_5 := rect 1 7 2 5
  have r1_5_2_8 := rect 1 5 2 8
  have r1_8_2_5 := rect 1 8 2 5
  have r1_5_2_10 := rect 1 5 2 10
  have r1_10_2_5 := rect 1 10 2 5
  have r1_5_2_12 := rect 1 5 2 12
  have r1_12_2_5 := rect 1 12 2 5
  have r1_6_2_7 := rect 1 6 2 7
  have r1_7_2_6 := rect 1 7 2 6
  have r1_6_2_8 := rect 1 6 2 8
  have r1_8_2_6 := rect 1 8 2 6
  have r1_6_2_9 := rect 1 6 2 9
  have r1_9_2_6 := rect 1 9 2 6
  have r1_6_2_10 := rect 1 6 2 10
  have r1_10_2_6 := rect 1 10 2 6
  have r1_6_2_12 := rect 1 6 2 12
  have r1_12_2_6 := rect 1 12 2 6
  have r1_6_2_14 := rect 1 6 2 14
  have r1_14_2_6 := rect 1 14 2 6
  have r1_7_2_8 := rect 1 7 2 8
  have r1_8_2_7 := rect 1 8 2 7
  have r1_7_2_10 := rect 1 7 2 10
  have r1_10_2_7 := rect 1 10 2 7
  have r1_7_2_12 := rect 1 7 2 12
  have r1_12_2_7 := rect 1 12 2 7
  have r1_8_2_10 := rect 1 8 2 10
  have r1_10_2_8 := rect 1 10 2 8
  have r1_8_2_12 := rect 1 8 2 12
  have r1_12_2_8 := rect 1 12 2 8
  have r1_9_2_14 := rect 1 9 2 14
  have r1_14_2_9 := rect 1 14 2 9
  have r1_10_2_11 := rect 1 10 2 11
  have r1_11_2_10 := rect 1 11 2 10
  have r1_10_2_12 := rect 1 10 2 12
  have r1_12_2_10 := rect 1 12 2 10
  have r1_10_2_13 := rect 1 10 2 13
  have r1_13_2_10 := rect 1 13 2 10
  have r1_10_2_14 := rect 1 10 2 14
  have r1_14_2_10 := rect 1 14 2 10
  have r1_11_2_12 := rect 1 11 2 12
  have r1_12_2_11 := rect 1 12 2 11
  have r1_11_2_13 := rect 1 11 2 13
  have r1_13_2_11 := rect 1 13 2 11
  have r1_11_2_14 := rect 1 11 2 14
  have r1_14_2_11 := rect 1 14 2 11
  have r1_12_2_13 := rect 1 12 2 13
  have r1_13_2_12 := rect 1 13 2 12
  have r1_12_2_14 := rect 1 12 2 14
  have r1_14_2_12 := rect 1 14 2 12
  have r1_13_2_14 := rect 1 13 2 14
  have r1_14_2_13 := rect 1 14 2 13
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r1_2_3_4 := rect 1 2 3 4
  have r1_4_3_2 := rect 1 4 3 2
  have r1_2_3_6 := rect 1 2 3 6
  have r1_6_3_2 := rect 1 6 3 2
  have r1_2_3_7 := rect 1 2 3 7
  have r1_7_3_2 := rect 1 7 3 2
  have r1_2_3_8 := rect 1 2 3 8
  have r1_8_3_2 := rect 1 8 3 2
  have r1_2_3_9 := rect 1 2 3 9
  have r1_9_3_2 := rect 1 9 3 2
  have r1_2_3_12 := rect 1 2 3 12
  have r1_12_3_2 := rect 1 12 3 2
  have r1_2_3_13 := rect 1 2 3 13
  have r1_13_3_2 := rect 1 13 3 2
  have r1_2_3_14 := rect 1 2 3 14
  have r1_14_3_2 := rect 1 14 3 2
  have r1_3_3_4 := rect 1 3 3 4
  have r1_4_3_3 := rect 1 4 3 3
  have r1_3_3_6 := rect 1 3 3 6
  have r1_6_3_3 := rect 1 6 3 3
  have r1_3_3_7 := rect 1 3 3 7
  have r1_7_3_3 := rect 1 7 3 3
  have r1_3_3_13 := rect 1 3 3 13
  have r1_13_3_3 := rect 1 13 3 3
  have r1_3_3_14 := rect 1 3 3 14
  have r1_14_3_3 := rect 1 14 3 3
  have r1_4_3_6 := rect 1 4 3 6
  have r1_6_3_4 := rect 1 6 3 4
  have r1_4_3_7 := rect 1 4 3 7
  have r1_7_3_4 := rect 1 7 3 4
  have r1_4_3_13 := rect 1 4 3 13
  have r1_13_3_4 := rect 1 13 3 4
  have r1_4_3_14 := rect 1 4 3 14
  have r1_14_3_4 := rect 1 14 3 4
  have r1_5_3_6 := rect 1 5 3 6
  have r1_6_3_5 := rect 1 6 3 5
  have r1_5_3_7 := rect 1 5 3 7
  have r1_7_3_5 := rect 1 7 3 5
  have r1_5_3_8 := rect 1 5 3 8
  have r1_8_3_5 := rect 1 8 3 5
  have r1_5_3_10 := rect 1 5 3 10
  have r1_10_3_5 := rect 1 10 3 5
  have r1_5_3_12 := rect 1 5 3 12
  have r1_12_3_5 := rect 1 12 3 5
  have r1_6_3_7 := rect 1 6 3 7
  have r1_7_3_6 := rect 1 7 3 6
  have r1_6_3_8 := rect 1 6 3 8
  have r1_8_3_6 := rect 1 8 3 6
  have r1_6_3_9 := rect 1 6 3 9
  have r1_9_3_6 := rect 1 9 3 6
  have r1_6_3_10 := rect 1 6 3 10
  have r1_10_3_6 := rect 1 10 3 6
  have r1_6_3_12 := rect 1 6 3 12
  have r1_12_3_6 := rect 1 12 3 6
  have r1_6_3_13 := rect 1 6 3 13
  have r1_13_3_6 := rect 1 13 3 6
  have r1_6_3_14 := rect 1 6 3 14
  have r1_14_3_6 := rect 1 14 3 6
  have r1_7_3_8 := rect 1 7 3 8
  have r1_8_3_7 := rect 1 8 3 7
  have r1_7_3_9 := rect 1 7 3 9
  have r1_9_3_7 := rect 1 9 3 7
  have r1_7_3_10 := rect 1 7 3 10
  have r1_10_3_7 := rect 1 10 3 7
  have r1_7_3_12 := rect 1 7 3 12
  have r1_12_3_7 := rect 1 12 3 7
  have r1_7_3_13 := rect 1 7 3 13
  have r1_13_3_7 := rect 1 13 3 7
  have r1_7_3_14 := rect 1 7 3 14
  have r1_14_3_7 := rect 1 14 3 7
  have r1_8_3_9 := rect 1 8 3 9
  have r1_9_3_8 := rect 1 9 3 8
  have r1_8_3_10 := rect 1 8 3 10
  have r1_10_3_8 := rect 1 10 3 8
  have r1_8_3_12 := rect 1 8 3 12
  have r1_12_3_8 := rect 1 12 3 8
  have r1_8_3_13 := rect 1 8 3 13
  have r1_13_3_8 := rect 1 13 3 8
  have r1_9_3_13 := rect 1 9 3 13
  have r1_13_3_9 := rect 1 13 3 9
  have r1_9_3_14 := rect 1 9 3 14
  have r1_14_3_9 := rect 1 14 3 9
  have r1_10_3_12 := rect 1 10 3 12
  have r1_12_3_10 := rect 1 12 3 10
  have r1_13_3_14 := rect 1 13 3 14
  have r1_14_3_13 := rect 1 14 3 13
  have r1_2_4_3 := rect 1 2 4 3
  have r1_3_4_2 := rect 1 3 4 2
  have r1_2_4_4 := rect 1 2 4 4
  have r1_4_4_2 := rect 1 4 4 2
  have r1_2_4_6 := rect 1 2 4 6
  have r1_6_4_2 := rect 1 6 4 2
  have r1_2_4_7 := rect 1 2 4 7
  have r1_7_4_2 := rect 1 7 4 2
  have r1_2_4_13 := rect 1 2 4 13
  have r1_13_4_2 := rect 1 13 4 2
  have r1_2_4_14 := rect 1 2 4 14
  have r1_14_4_2 := rect 1 14 4 2
  have r1_3_4_4 := rect 1 3 4 4
  have r1_4_4_3 := rect 1 4 4 3
  have r1_3_4_6 := rect 1 3 4 6
  have r1_6_4_3 := rect 1 6 4 3
  have r1_3_4_7 := rect 1 3 4 7
  have r1_7_4_3 := rect 1 7 4 3
  have r1_3_4_13 := rect 1 3 4 13
  have r1_13_4_3 := rect 1 13 4 3
  have r1_3_4_14 := rect 1 3 4 14
  have r1_14_4_3 := rect 1 14 4 3
  have r1_4_4_6 := rect 1 4 4 6
  have r1_6_4_4 := rect 1 6 4 4
  have r1_4_4_7 := rect 1 4 4 7
  have r1_7_4_4 := rect 1 7 4 4
  have r1_4_4_13 := rect 1 4 4 13
  have r1_13_4_4 := rect 1 13 4 4
  have r1_4_4_14 := rect 1 4 4 14
  have r1_14_4_4 := rect 1 14 4 4
  have r1_6_4_7 := rect 1 6 4 7
  have r1_7_4_6 := rect 1 7 4 6
  have r1_6_4_9 := rect 1 6 4 9
  have r1_9_4_6 := rect 1 9 4 6
  have r1_6_4_13 := rect 1 6 4 13
  have r1_13_4_6 := rect 1 13 4 6
  have r1_6_4_14 := rect 1 6 4 14
  have r1_14_4_6 := rect 1 14 4 6
  have r1_7_4_13 := rect 1 7 4 13
  have r1_13_4_7 := rect 1 13 4 7
  have r1_7_4_14 := rect 1 7 4 14
  have r1_14_4_7 := rect 1 14 4 7
  have r1_9_4_14 := rect 1 9 4 14
  have r1_14_4_9 := rect 1 14 4 9
  have r1_13_4_14 := rect 1 13 4 14
  have r1_14_4_13 := rect 1 14 4 13
  have r2_1_3_3 := rect 2 1 3 3
  have r2_3_3_1 := rect 2 3 3 1
  have r2_1_3_5 := rect 2 1 3 5
  have r2_5_3_1 := rect 2 5 3 1
  have r2_1_3_7 := rect 2 1 3 7
  have r2_7_3_1 := rect 2 7 3 1
  have r2_1_3_9 := rect 2 1 3 9
  have r2_9_3_1 := rect 2 9 3 1
  have r2_1_3_11 := rect 2 1 3 11
  have r2_11_3_1 := rect 2 11 3 1
  have r2_2_3_6 := rect 2 2 3 6
  have r2_6_3_2 := rect 2 6 3 2
  have r2_2_3_7 := rect 2 2 3 7
  have r2_7_3_2 := rect 2 7 3 2
  have r2_2_3_12 := rect 2 2 3 12
  have r2_12_3_2 := rect 2 12 3 2
  have r2_3_3_5 := rect 2 3 3 5
  have r2_5_3_3 := rect 2 5 3 3
  have r2_3_3_7 := rect 2 3 3 7
  have r2_7_3_3 := rect 2 7 3 3
  have r2_3_3_9 := rect 2 3 3 9
  have r2_9_3_3 := rect 2 9 3 3
  have r2_3_3_11 := rect 2 3 3 11
  have r2_11_3_3 := rect 2 11 3 3
  have r2_5_3_6 := rect 2 5 3 6
  have r2_6_3_5 := rect 2 6 3 5
  have r2_5_3_7 := rect 2 5 3 7
  have r2_7_3_5 := rect 2 7 3 5
  have r2_5_3_8 := rect 2 5 3 8
  have r2_8_3_5 := rect 2 8 3 5
  have r2_5_3_9 := rect 2 5 3 9
  have r2_9_3_5 := rect 2 9 3 5
  have r2_5_3_10 := rect 2 5 3 10
  have r2_10_3_5 := rect 2 10 3 5
  have r2_5_3_11 := rect 2 5 3 11
  have r2_11_3_5 := rect 2 11 3 5
  have r2_5_3_12 := rect 2 5 3 12
  have r2_12_3_5 := rect 2 12 3 5
  have r2_6_3_7 := rect 2 6 3 7
  have r2_7_3_6 := rect 2 7 3 6
  have r2_6_3_8 := rect 2 6 3 8
  have r2_8_3_6 := rect 2 8 3 6
  have r2_6_3_9 := rect 2 6 3 9
  have r2_9_3_6 := rect 2 9 3 6
  have r2_6_3_10 := rect 2 6 3 10
  have r2_10_3_6 := rect 2 10 3 6
  have r2_6_3_12 := rect 2 6 3 12
  have r2_12_3_6 := rect 2 12 3 6
  have r2_6_3_14 := rect 2 6 3 14
  have r2_14_3_6 := rect 2 14 3 6
  have r2_7_3_8 := rect 2 7 3 8
  have r2_8_3_7 := rect 2 8 3 7
  have r2_7_3_9 := rect 2 7 3 9
  have r2_9_3_7 := rect 2 9 3 7
  have r2_7_3_10 := rect 2 7 3 10
  have r2_10_3_7 := rect 2 10 3 7
  have r2_7_3_11 := rect 2 7 3 11
  have r2_11_3_7 := rect 2 11 3 7
  have r2_7_3_12 := rect 2 7 3 12
  have r2_12_3_7 := rect 2 12 3 7
  have r2_8_3_10 := rect 2 8 3 10
  have r2_10_3_8 := rect 2 10 3 8
  have r2_8_3_12 := rect 2 8 3 12
  have r2_12_3_8 := rect 2 12 3 8
  have r2_9_3_11 := rect 2 9 3 11
  have r2_11_3_9 := rect 2 11 3 9
  have r2_9_3_14 := rect 2 9 3 14
  have r2_14_3_9 := rect 2 14 3 9
  have r2_10_3_12 := rect 2 10 3 12
  have r2_12_3_10 := rect 2 12 3 10
  have r2_0_4_1 := rect 2 0 4 1
  have r2_1_4_0 := rect 2 1 4 0
  have r2_0_4_3 := rect 2 0 4 3
  have r2_3_4_0 := rect 2 3 4 0
  have r2_0_4_4 := rect 2 0 4 4
  have r2_4_4_0 := rect 2 4 4 0
  have r2_0_4_5 := rect 2 0 4 5
  have r2_5_4_0 := rect 2 5 4 0
  have r2_0_4_10 := rect 2 0 4 10
  have r2_10_4_0 := rect 2 10 4 0
  have r2_0_4_11 := rect 2 0 4 11
  have r2_11_4_0 := rect 2 11 4 0
  have r2_0_4_12 := rect 2 0 4 12
  have r2_12_4_0 := rect 2 12 4 0
  have r2_0_4_14 := rect 2 0 4 14
  have r2_14_4_0 := rect 2 14 4 0
  have r2_1_4_3 := rect 2 1 4 3
  have r2_3_4_1 := rect 2 3 4 1
  have r2_1_4_4 := rect 2 1 4 4
  have r2_4_4_1 := rect 2 4 4 1
  have r2_1_4_5 := rect 2 1 4 5
  have r2_5_4_1 := rect 2 5 4 1
  have r2_1_4_7 := rect 2 1 4 7
  have r2_7_4_1 := rect 2 7 4 1
  have r2_1_4_9 := rect 2 1 4 9
  have r2_9_4_1 := rect 2 9 4 1
  have r2_1_4_10 := rect 2 1 4 10
  have r2_10_4_1 := rect 2 10 4 1
  have r2_1_4_11 := rect 2 1 4 11
  have r2_11_4_1 := rect 2 11 4 1
  have r2_1_4_12 := rect 2 1 4 12
  have r2_12_4_1 := rect 2 12 4 1
  have r2_1_4_14 := rect 2 1 4 14
  have r2_14_4_1 := rect 2 14 4 1
  have r2_3_4_4 := rect 2 3 4 4
  have r2_4_4_3 := rect 2 4 4 3
  have r2_3_4_5 := rect 2 3 4 5
  have r2_5_4_3 := rect 2 5 4 3
  have r2_3_4_7 := rect 2 3 4 7
  have r2_7_4_3 := rect 2 7 4 3
  have r2_3_4_9 := rect 2 3 4 9
  have r2_9_4_3 := rect 2 9 4 3
  have r2_3_4_10 := rect 2 3 4 10
  have r2_10_4_3 := rect 2 10 4 3
  have r2_3_4_11 := rect 2 3 4 11
  have r2_11_4_3 := rect 2 11 4 3
  have r2_3_4_12 := rect 2 3 4 12
  have r2_12_4_3 := rect 2 12 4 3
  have r2_3_4_14 := rect 2 3 4 14
  have r2_14_4_3 := rect 2 14 4 3
  have r2_4_4_5 := rect 2 4 4 5
  have r2_5_4_4 := rect 2 5 4 4
  have r2_4_4_10 := rect 2 4 4 10
  have r2_10_4_4 := rect 2 10 4 4
  have r2_4_4_11 := rect 2 4 4 11
  have r2_11_4_4 := rect 2 11 4 4
  have r2_4_4_12 := rect 2 4 4 12
  have r2_12_4_4 := rect 2 12 4 4
  have r2_4_4_14 := rect 2 4 4 14
  have r2_14_4_4 := rect 2 14 4 4
  have r2_5_4_7 := rect 2 5 4 7
  have r2_7_4_5 := rect 2 7 4 5
  have r2_5_4_9 := rect 2 5 4 9
  have r2_9_4_5 := rect 2 9 4 5
  have r2_5_4_10 := rect 2 5 4 10
  have r2_10_4_5 := rect 2 10 4 5
  have r2_5_4_11 := rect 2 5 4 11
  have r2_11_4_5 := rect 2 11 4 5
  have r2_5_4_12 := rect 2 5 4 12
  have r2_12_4_5 := rect 2 12 4 5
  have r2_5_4_14 := rect 2 5 4 14
  have r2_14_4_5 := rect 2 14 4 5
  have r2_6_4_9 := rect 2 6 4 9
  have r2_9_4_6 := rect 2 9 4 6
  have r2_6_4_14 := rect 2 6 4 14
  have r2_14_4_6 := rect 2 14 4 6
  have r2_7_4_9 := rect 2 7 4 9
  have r2_9_4_7 := rect 2 9 4 7
  have r2_7_4_11 := rect 2 7 4 11
  have r2_11_4_7 := rect 2 11 4 7
  have r2_9_4_11 := rect 2 9 4 11
  have r2_11_4_9 := rect 2 11 4 9
  have r2_9_4_14 := rect 2 9 4 14
  have r2_14_4_9 := rect 2 14 4 9
  have r2_10_4_11 := rect 2 10 4 11
  have r2_11_4_10 := rect 2 11 4 10
  have r2_10_4_12 := rect 2 10 4 12
  have r2_12_4_10 := rect 2 12 4 10
  have r2_10_4_14 := rect 2 10 4 14
  have r2_14_4_10 := rect 2 14 4 10
  have r2_11_4_12 := rect 2 11 4 12
  have r2_12_4_11 := rect 2 12 4 11
  have r2_11_4_14 := rect 2 11 4 14
  have r2_14_4_11 := rect 2 14 4 11
  have r2_12_4_14 := rect 2 12 4 14
  have r2_14_4_12 := rect 2 14 4 12
  have r3_0_4_1 := rect 3 0 4 1
  have r3_1_4_0 := rect 3 1 4 0
  have r3_0_4_2 := rect 3 0 4 2
  have r3_2_4_0 := rect 3 2 4 0
  have r3_0_4_3 := rect 3 0 4 3
  have r3_3_4_0 := rect 3 3 4 0
  have r3_0_4_4 := rect 3 0 4 4
  have r3_4_4_0 := rect 3 4 4 0
  have r3_0_4_5 := rect 3 0 4 5
  have r3_5_4_0 := rect 3 5 4 0
  have r3_0_4_6 := rect 3 0 4 6
  have r3_6_4_0 := rect 3 6 4 0
  have r3_0_4_7 := rect 3 0 4 7
  have r3_7_4_0 := rect 3 7 4 0
  have r3_0_4_8 := rect 3 0 4 8
  have r3_8_4_0 := rect 3 8 4 0
  have r3_0_4_9 := rect 3 0 4 9
  have r3_9_4_0 := rect 3 9 4 0
  have r3_1_4_2 := rect 3 1 4 2
  have r3_2_4_1 := rect 3 2 4 1
  have r3_1_4_3 := rect 3 1 4 3
  have r3_3_4_1 := rect 3 3 4 1
  have r3_1_4_4 := rect 3 1 4 4
  have r3_4_4_1 := rect 3 4 4 1
  have r3_1_4_5 := rect 3 1 4 5
  have r3_5_4_1 := rect 3 5 4 1
  have r3_1_4_6 := rect 3 1 4 6
  have r3_6_4_1 := rect 3 6 4 1
  have r3_1_4_7 := rect 3 1 4 7
  have r3_7_4_1 := rect 3 7 4 1
  have r3_1_4_8 := rect 3 1 4 8
  have r3_8_4_1 := rect 3 8 4 1
  have r3_1_4_9 := rect 3 1 4 9
  have r3_9_4_1 := rect 3 9 4 1
  have r3_1_4_11 := rect 3 1 4 11
  have r3_11_4_1 := rect 3 11 4 1
  have r3_2_4_3 := rect 3 2 4 3
  have r3_3_4_2 := rect 3 3 4 2
  have r3_2_4_4 := rect 3 2 4 4
  have r3_4_4_2 := rect 3 4 4 2
  have r3_2_4_5 := rect 3 2 4 5
  have r3_5_4_2 := rect 3 5 4 2
  have r3_2_4_6 := rect 3 2 4 6
  have r3_6_4_2 := rect 3 6 4 2
  have r3_2_4_7 := rect 3 2 4 7
  have r3_7_4_2 := rect 3 7 4 2
  have r3_2_4_8 := rect 3 2 4 8
  have r3_8_4_2 := rect 3 8 4 2
  have r3_2_4_9 := rect 3 2 4 9
  have r3_9_4_2 := rect 3 9 4 2
  have r3_2_4_13 := rect 3 2 4 13
  have r3_13_4_2 := rect 3 13 4 2
  have r3_2_4_14 := rect 3 2 4 14
  have r3_14_4_2 := rect 3 14 4 2
  have r3_3_4_4 := rect 3 3 4 4
  have r3_4_4_3 := rect 3 4 4 3
  have r3_3_4_5 := rect 3 3 4 5
  have r3_5_4_3 := rect 3 5 4 3
  have r3_3_4_6 := rect 3 3 4 6
  have r3_6_4_3 := rect 3 6 4 3
  have r3_3_4_7 := rect 3 3 4 7
  have r3_7_4_3 := rect 3 7 4 3
  have r3_3_4_8 := rect 3 3 4 8
  have r3_8_4_3 := rect 3 8 4 3
  have r3_3_4_9 := rect 3 3 4 9
  have r3_9_4_3 := rect 3 9 4 3
  have r3_3_4_11 := rect 3 3 4 11
  have r3_11_4_3 := rect 3 11 4 3
  have r3_3_4_13 := rect 3 3 4 13
  have r3_13_4_3 := rect 3 13 4 3
  have r3_3_4_14 := rect 3 3 4 14
  have r3_14_4_3 := rect 3 14 4 3
  have r3_4_4_5 := rect 3 4 4 5
  have r3_5_4_4 := rect 3 5 4 4
  have r3_4_4_6 := rect 3 4 4 6
  have r3_6_4_4 := rect 3 6 4 4
  have r3_4_4_7 := rect 3 4 4 7
  have r3_7_4_4 := rect 3 7 4 4
  have r3_4_4_8 := rect 3 4 4 8
  have r3_8_4_4 := rect 3 8 4 4
  have r3_4_4_9 := rect 3 4 4 9
  have r3_9_4_4 := rect 3 9 4 4
  have r3_4_4_13 := rect 3 4 4 13
  have r3_13_4_4 := rect 3 13 4 4
  have r3_4_4_14 := rect 3 4 4 14
  have r3_14_4_4 := rect 3 14 4 4
  have r3_5_4_6 := rect 3 5 4 6
  have r3_6_4_5 := rect 3 6 4 5
  have r3_5_4_7 := rect 3 5 4 7
  have r3_7_4_5 := rect 3 7 4 5
  have r3_5_4_8 := rect 3 5 4 8
  have r3_8_4_5 := rect 3 8 4 5
  have r3_5_4_9 := rect 3 5 4 9
  have r3_9_4_5 := rect 3 9 4 5
  have r3_5_4_11 := rect 3 5 4 11
  have r3_11_4_5 := rect 3 11 4 5
  have r3_6_4_7 := rect 3 6 4 7
  have r3_7_4_6 := rect 3 7 4 6
  have r3_6_4_8 := rect 3 6 4 8
  have r3_8_4_6 := rect 3 8 4 6
  have r3_6_4_9 := rect 3 6 4 9
  have r3_9_4_6 := rect 3 9 4 6
  have r3_6_4_13 := rect 3 6 4 13
  have r3_13_4_6 := rect 3 13 4 6
  have r3_6_4_14 := rect 3 6 4 14
  have r3_14_4_6 := rect 3 14 4 6
  have r3_7_4_8 := rect 3 7 4 8
  have r3_8_4_7 := rect 3 8 4 7
  have r3_7_4_9 := rect 3 7 4 9
  have r3_9_4_7 := rect 3 9 4 7
  have r3_7_4_11 := rect 3 7 4 11
  have r3_11_4_7 := rect 3 11 4 7
  have r3_7_4_13 := rect 3 7 4 13
  have r3_13_4_7 := rect 3 13 4 7
  have r3_7_4_14 := rect 3 7 4 14
  have r3_14_4_7 := rect 3 14 4 7
  have r3_8_4_9 := rect 3 8 4 9
  have r3_9_4_8 := rect 3 9 4 8
  have r3_9_4_11 := rect 3 9 4 11
  have r3_11_4_9 := rect 3 11 4 9
  have r3_9_4_14 := rect 3 9 4 14
  have r3_14_4_9 := rect 3 14 4 9
  have r3_13_4_14 := rect 3 13 4 14
  have r3_14_4_13 := rect 3 14 4 13
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p2 : Fin 5 → Nat := ![585,596,722,1234,1716]
private def n2 : Fin 15 → Nat := ![213,215,541,564,588,602,714,721,1077,1098,1174,1202,1580,1667,1776]
private def bits2 : Fin 5 → Fin 15 → BitVec 16 := ![![5160,5162,296,424,8,34,1026,1056,20904,20482,21802,21922,16776,17666,17568],![5120,5122,256,384,16,6,1046,1028,20864,20502,21762,21894,16784,17686,17540],![4105,4104,777,905,537,512,16,1,21385,21008,20744,20864,17305,16656,16513],![8201,8200,8969,9097,8729,8704,8208,8193,905,528,264,384,921,272,129],![12352,12354,8768,8704,8784,8774,8278,8260,4608,4694,4162,4102,528,86,4]]
theorem force2 : Forced ((List.ofFn p2).map board) ((List.ofFn n2).map board) := by
  apply gridClosed p2 n2 bits2 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5160 (f 0 0)=true := hit 0 0
  have h0_1 : flag 5162 (f 0 1)=true := hit 0 1
  have h0_2 : flag 296 (f 0 2)=true := hit 0 2
  have h0_3 : flag 424 (f 0 3)=true := hit 0 3
  have h0_4 : flag 8 (f 0 4)=true := hit 0 4
  have h0_5 : flag 34 (f 0 5)=true := hit 0 5
  have h0_6 : flag 1026 (f 0 6)=true := hit 0 6
  have h0_7 : flag 1056 (f 0 7)=true := hit 0 7
  have h0_8 : flag 20904 (f 0 8)=true := hit 0 8
  have h0_9 : flag 20482 (f 0 9)=true := hit 0 9
  have h0_10 : flag 21802 (f 0 10)=true := hit 0 10
  have h0_11 : flag 21922 (f 0 11)=true := hit 0 11
  have h0_12 : flag 16776 (f 0 12)=true := hit 0 12
  have h0_13 : flag 17666 (f 0 13)=true := hit 0 13
  have h0_14 : flag 17568 (f 0 14)=true := hit 0 14
  have h1_0 : flag 5120 (f 1 0)=true := hit 1 0
  have h1_1 : flag 5122 (f 1 1)=true := hit 1 1
  have h1_2 : flag 256 (f 1 2)=true := hit 1 2
  have h1_3 : flag 384 (f 1 3)=true := hit 1 3
  have h1_4 : flag 16 (f 1 4)=true := hit 1 4
  have h1_5 : flag 6 (f 1 5)=true := hit 1 5
  have h1_6 : flag 1046 (f 1 6)=true := hit 1 6
  have h1_7 : flag 1028 (f 1 7)=true := hit 1 7
  have h1_8 : flag 20864 (f 1 8)=true := hit 1 8
  have h1_9 : flag 20502 (f 1 9)=true := hit 1 9
  have h1_10 : flag 21762 (f 1 10)=true := hit 1 10
  have h1_11 : flag 21894 (f 1 11)=true := hit 1 11
  have h1_12 : flag 16784 (f 1 12)=true := hit 1 12
  have h1_13 : flag 17686 (f 1 13)=true := hit 1 13
  have h1_14 : flag 17540 (f 1 14)=true := hit 1 14
  have h2_0 : flag 4105 (f 2 0)=true := hit 2 0
  have h2_1 : flag 4104 (f 2 1)=true := hit 2 1
  have h2_2 : flag 777 (f 2 2)=true := hit 2 2
  have h2_3 : flag 905 (f 2 3)=true := hit 2 3
  have h2_4 : flag 537 (f 2 4)=true := hit 2 4
  have h2_5 : flag 512 (f 2 5)=true := hit 2 5
  have h2_6 : flag 16 (f 2 6)=true := hit 2 6
  have h2_7 : flag 1 (f 2 7)=true := hit 2 7
  have h2_8 : flag 21385 (f 2 8)=true := hit 2 8
  have h2_9 : flag 21008 (f 2 9)=true := hit 2 9
  have h2_10 : flag 20744 (f 2 10)=true := hit 2 10
  have h2_11 : flag 20864 (f 2 11)=true := hit 2 11
  have h2_12 : flag 17305 (f 2 12)=true := hit 2 12
  have h2_13 : flag 16656 (f 2 13)=true := hit 2 13
  have h2_14 : flag 16513 (f 2 14)=true := hit 2 14
  have h3_0 : flag 8201 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8200 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8969 (f 3 2)=true := hit 3 2
  have h3_3 : flag 9097 (f 3 3)=true := hit 3 3
  have h3_4 : flag 8729 (f 3 4)=true := hit 3 4
  have h3_5 : flag 8704 (f 3 5)=true := hit 3 5
  have h3_6 : flag 8208 (f 3 6)=true := hit 3 6
  have h3_7 : flag 8193 (f 3 7)=true := hit 3 7
  have h3_8 : flag 905 (f 3 8)=true := hit 3 8
  have h3_9 : flag 528 (f 3 9)=true := hit 3 9
  have h3_10 : flag 264 (f 3 10)=true := hit 3 10
  have h3_11 : flag 384 (f 3 11)=true := hit 3 11
  have h3_12 : flag 921 (f 3 12)=true := hit 3 12
  have h3_13 : flag 272 (f 3 13)=true := hit 3 13
  have h3_14 : flag 129 (f 3 14)=true := hit 3 14
  have h4_0 : flag 12352 (f 4 0)=true := hit 4 0
  have h4_1 : flag 12354 (f 4 1)=true := hit 4 1
  have h4_2 : flag 8768 (f 4 2)=true := hit 4 2
  have h4_3 : flag 8704 (f 4 3)=true := hit 4 3
  have h4_4 : flag 8784 (f 4 4)=true := hit 4 4
  have h4_5 : flag 8774 (f 4 5)=true := hit 4 5
  have h4_6 : flag 8278 (f 4 6)=true := hit 4 6
  have h4_7 : flag 8260 (f 4 7)=true := hit 4 7
  have h4_8 : flag 4608 (f 4 8)=true := hit 4 8
  have h4_9 : flag 4694 (f 4 9)=true := hit 4 9
  have h4_10 : flag 4162 (f 4 10)=true := hit 4 10
  have h4_11 : flag 4102 (f 4 11)=true := hit 4 11
  have h4_12 : flag 528 (f 4 12)=true := hit 4 12
  have h4_13 : flag 86 (f 4 13)=true := hit 4 13
  have h4_14 : flag 4 (f 4 14)=true := hit 4 14
  have r0_0_1_1 := rect 0 0 1 1
  have r0_1_1_0 := rect 0 1 1 0
  have r0_0_1_6 := rect 0 0 1 6
  have r0_6_1_0 := rect 0 6 1 0
  have r0_0_1_7 := rect 0 0 1 7
  have r0_7_1_0 := rect 0 7 1 0
  have r0_0_1_8 := rect 0 0 1 8
  have r0_8_1_0 := rect 0 8 1 0
  have r0_0_1_9 := rect 0 0 1 9
  have r0_9_1_0 := rect 0 9 1 0
  have r0_0_1_10 := rect 0 0 1 10
  have r0_10_1_0 := rect 0 10 1 0
  have r0_0_1_11 := rect 0 0 1 11
  have r0_11_1_0 := rect 0 11 1 0
  have r0_0_1_13 := rect 0 0 1 13
  have r0_13_1_0 := rect 0 13 1 0
  have r0_0_1_14 := rect 0 0 1 14
  have r0_14_1_0 := rect 0 14 1 0
  have r0_1_1_5 := rect 0 1 1 5
  have r0_5_1_1 := rect 0 5 1 1
  have r0_1_1_6 := rect 0 1 1 6
  have r0_6_1_1 := rect 0 6 1 1
  have r0_1_1_7 := rect 0 1 1 7
  have r0_7_1_1 := rect 0 7 1 1
  have r0_1_1_8 := rect 0 1 1 8
  have r0_8_1_1 := rect 0 8 1 1
  have r0_1_1_9 := rect 0 1 1 9
  have r0_9_1_1 := rect 0 9 1 1
  have r0_1_1_10 := rect 0 1 1 10
  have r0_10_1_1 := rect 0 10 1 1
  have r0_1_1_11 := rect 0 1 1 11
  have r0_11_1_1 := rect 0 11 1 1
  have r0_1_1_13 := rect 0 1 1 13
  have r0_13_1_1 := rect 0 13 1 1
  have r0_1_1_14 := rect 0 1 1 14
  have r0_14_1_1 := rect 0 14 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_2_1_8 := rect 0 2 1 8
  have r0_8_1_2 := rect 0 8 1 2
  have r0_2_1_10 := rect 0 2 1 10
  have r0_10_1_2 := rect 0 10 1 2
  have r0_2_1_11 := rect 0 2 1 11
  have r0_11_1_2 := rect 0 11 1 2
  have r0_2_1_12 := rect 0 2 1 12
  have r0_12_1_2 := rect 0 12 1 2
  have r0_2_1_13 := rect 0 2 1 13
  have r0_13_1_2 := rect 0 13 1 2
  have r0_3_1_8 := rect 0 3 1 8
  have r0_8_1_3 := rect 0 8 1 3
  have r0_3_1_10 := rect 0 3 1 10
  have r0_10_1_3 := rect 0 10 1 3
  have r0_3_1_11 := rect 0 3 1 11
  have r0_11_1_3 := rect 0 11 1 3
  have r0_3_1_12 := rect 0 3 1 12
  have r0_12_1_3 := rect 0 12 1 3
  have r0_3_1_13 := rect 0 3 1 13
  have r0_13_1_3 := rect 0 13 1 3
  have r0_3_1_14 := rect 0 3 1 14
  have r0_14_1_3 := rect 0 14 1 3
  have r0_5_1_6 := rect 0 5 1 6
  have r0_6_1_5 := rect 0 6 1 5
  have r0_5_1_9 := rect 0 5 1 9
  have r0_9_1_5 := rect 0 9 1 5
  have r0_5_1_10 := rect 0 5 1 10
  have r0_10_1_5 := rect 0 10 1 5
  have r0_5_1_11 := rect 0 5 1 11
  have r0_11_1_5 := rect 0 11 1 5
  have r0_5_1_13 := rect 0 5 1 13
  have r0_13_1_5 := rect 0 13 1 5
  have r0_6_1_7 := rect 0 6 1 7
  have r0_7_1_6 := rect 0 7 1 6
  have r0_6_1_9 := rect 0 6 1 9
  have r0_9_1_6 := rect 0 9 1 6
  have r0_6_1_10 := rect 0 6 1 10
  have r0_10_1_6 := rect 0 10 1 6
  have r0_6_1_11 := rect 0 6 1 11
  have r0_11_1_6 := rect 0 11 1 6
  have r0_6_1_13 := rect 0 6 1 13
  have r0_13_1_6 := rect 0 13 1 6
  have r0_6_1_14 := rect 0 6 1 14
  have r0_14_1_6 := rect 0 14 1 6
  have r0_7_1_10 := rect 0 7 1 10
  have r0_10_1_7 := rect 0 10 1 7
  have r0_7_1_11 := rect 0 7 1 11
  have r0_11_1_7 := rect 0 11 1 7
  have r0_7_1_13 := rect 0 7 1 13
  have r0_13_1_7 := rect 0 13 1 7
  have r0_7_1_14 := rect 0 7 1 14
  have r0_14_1_7 := rect 0 14 1 7
  have r0_8_1_9 := rect 0 8 1 9
  have r0_9_1_8 := rect 0 9 1 8
  have r0_8_1_10 := rect 0 8 1 10
  have r0_10_1_8 := rect 0 10 1 8
  have r0_8_1_11 := rect 0 8 1 11
  have r0_11_1_8 := rect 0 11 1 8
  have r0_8_1_12 := rect 0 8 1 12
  have r0_12_1_8 := rect 0 12 1 8
  have r0_8_1_13 := rect 0 8 1 13
  have r0_13_1_8 := rect 0 13 1 8
  have r0_8_1_14 := rect 0 8 1 14
  have r0_14_1_8 := rect 0 14 1 8
  have r0_9_1_10 := rect 0 9 1 10
  have r0_10_1_9 := rect 0 10 1 9
  have r0_9_1_11 := rect 0 9 1 11
  have r0_11_1_9 := rect 0 11 1 9
  have r0_9_1_12 := rect 0 9 1 12
  have r0_12_1_9 := rect 0 12 1 9
  have r0_9_1_13 := rect 0 9 1 13
  have r0_13_1_9 := rect 0 13 1 9
  have r0_9_1_14 := rect 0 9 1 14
  have r0_14_1_9 := rect 0 14 1 9
  have r0_10_1_11 := rect 0 10 1 11
  have r0_11_1_10 := rect 0 11 1 10
  have r0_10_1_12 := rect 0 10 1 12
  have r0_12_1_10 := rect 0 12 1 10
  have r0_10_1_13 := rect 0 10 1 13
  have r0_13_1_10 := rect 0 13 1 10
  have r0_10_1_14 := rect 0 10 1 14
  have r0_14_1_10 := rect 0 14 1 10
  have r0_11_1_12 := rect 0 11 1 12
  have r0_12_1_11 := rect 0 12 1 11
  have r0_11_1_13 := rect 0 11 1 13
  have r0_13_1_11 := rect 0 13 1 11
  have r0_11_1_14 := rect 0 11 1 14
  have r0_14_1_11 := rect 0 14 1 11
  have r0_12_1_13 := rect 0 12 1 13
  have r0_13_1_12 := rect 0 13 1 12
  have r0_12_1_14 := rect 0 12 1 14
  have r0_14_1_12 := rect 0 14 1 12
  have r0_13_1_14 := rect 0 13 1 14
  have r0_14_1_13 := rect 0 14 1 13
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_0_2_3 := rect 0 0 2 3
  have r0_3_2_0 := rect 0 3 2 0
  have r0_0_2_4 := rect 0 0 2 4
  have r0_4_2_0 := rect 0 4 2 0
  have r0_0_2_8 := rect 0 0 2 8
  have r0_8_2_0 := rect 0 8 2 0
  have r0_0_2_9 := rect 0 0 2 9
  have r0_9_2_0 := rect 0 9 2 0
  have r0_0_2_10 := rect 0 0 2 10
  have r0_10_2_0 := rect 0 10 2 0
  have r0_0_2_11 := rect 0 0 2 11
  have r0_11_2_0 := rect 0 11 2 0
  have r0_0_2_12 := rect 0 0 2 12
  have r0_12_2_0 := rect 0 12 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_1_2_4 := rect 0 1 2 4
  have r0_4_2_1 := rect 0 4 2 1
  have r0_1_2_8 := rect 0 1 2 8
  have r0_8_2_1 := rect 0 8 2 1
  have r0_1_2_9 := rect 0 1 2 9
  have r0_9_2_1 := rect 0 9 2 1
  have r0_1_2_10 := rect 0 1 2 10
  have r0_10_2_1 := rect 0 10 2 1
  have r0_1_2_11 := rect 0 1 2 11
  have r0_11_2_1 := rect 0 11 2 1
  have r0_1_2_12 := rect 0 1 2 12
  have r0_12_2_1 := rect 0 12 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_2_2_4 := rect 0 2 2 4
  have r0_4_2_2 := rect 0 4 2 2
  have r0_2_2_8 := rect 0 2 2 8
  have r0_8_2_2 := rect 0 8 2 2
  have r0_2_2_10 := rect 0 2 2 10
  have r0_10_2_2 := rect 0 10 2 2
  have r0_2_2_11 := rect 0 2 2 11
  have r0_11_2_2 := rect 0 11 2 2
  have r0_2_2_12 := rect 0 2 2 12
  have r0_12_2_2 := rect 0 12 2 2
  have r0_2_2_13 := rect 0 2 2 13
  have r0_13_2_2 := rect 0 13 2 2
  have r0_3_2_4 := rect 0 3 2 4
  have r0_4_2_3 := rect 0 4 2 3
  have r0_3_2_8 := rect 0 3 2 8
  have r0_8_2_3 := rect 0 8 2 3
  have r0_3_2_10 := rect 0 3 2 10
  have r0_10_2_3 := rect 0 10 2 3
  have r0_3_2_11 := rect 0 3 2 11
  have r0_11_2_3 := rect 0 11 2 3
  have r0_3_2_12 := rect 0 3 2 12
  have r0_12_2_3 := rect 0 12 2 3
  have r0_3_2_13 := rect 0 3 2 13
  have r0_13_2_3 := rect 0 13 2 3
  have r0_3_2_14 := rect 0 3 2 14
  have r0_14_2_3 := rect 0 14 2 3
  have r0_4_2_8 := rect 0 4 2 8
  have r0_8_2_4 := rect 0 8 2 4
  have r0_4_2_10 := rect 0 4 2 10
  have r0_10_2_4 := rect 0 10 2 4
  have r0_4_2_12 := rect 0 4 2 12
  have r0_12_2_4 := rect 0 12 2 4
  have r0_8_2_9 := rect 0 8 2 9
  have r0_9_2_8 := rect 0 9 2 8
  have r0_8_2_10 := rect 0 8 2 10
  have r0_10_2_8 := rect 0 10 2 8
  have r0_8_2_11 := rect 0 8 2 11
  have r0_11_2_8 := rect 0 11 2 8
  have r0_8_2_12 := rect 0 8 2 12
  have r0_12_2_8 := rect 0 12 2 8
  have r0_8_2_13 := rect 0 8 2 13
  have r0_13_2_8 := rect 0 13 2 8
  have r0_8_2_14 := rect 0 8 2 14
  have r0_14_2_8 := rect 0 14 2 8
  have r0_9_2_10 := rect 0 9 2 10
  have r0_10_2_9 := rect 0 10 2 9
  have r0_9_2_11 := rect 0 9 2 11
  have r0_11_2_9 := rect 0 11 2 9
  have r0_9_2_12 := rect 0 9 2 12
  have r0_12_2_9 := rect 0 12 2 9
  have r0_9_2_13 := rect 0 9 2 13
  have r0_13_2_9 := rect 0 13 2 9
  have r0_9_2_14 := rect 0 9 2 14
  have r0_14_2_9 := rect 0 14 2 9
  have r0_10_2_11 := rect 0 10 2 11
  have r0_11_2_10 := rect 0 11 2 10
  have r0_10_2_12 := rect 0 10 2 12
  have r0_12_2_10 := rect 0 12 2 10
  have r0_10_2_13 := rect 0 10 2 13
  have r0_13_2_10 := rect 0 13 2 10
  have r0_10_2_14 := rect 0 10 2 14
  have r0_14_2_10 := rect 0 14 2 10
  have r0_11_2_12 := rect 0 11 2 12
  have r0_12_2_11 := rect 0 12 2 11
  have r0_11_2_13 := rect 0 11 2 13
  have r0_13_2_11 := rect 0 13 2 11
  have r0_11_2_14 := rect 0 11 2 14
  have r0_14_2_11 := rect 0 14 2 11
  have r0_12_2_13 := rect 0 12 2 13
  have r0_13_2_12 := rect 0 13 2 12
  have r0_12_2_14 := rect 0 12 2 14
  have r0_14_2_12 := rect 0 14 2 12
  have r0_13_2_14 := rect 0 13 2 14
  have r0_14_2_13 := rect 0 14 2 13
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_0_3_4 := rect 0 0 3 4
  have r0_4_3_0 := rect 0 4 3 0
  have r0_0_3_8 := rect 0 0 3 8
  have r0_8_3_0 := rect 0 8 3 0
  have r0_0_3_10 := rect 0 0 3 10
  have r0_10_3_0 := rect 0 10 3 0
  have r0_0_3_12 := rect 0 0 3 12
  have r0_12_3_0 := rect 0 12 3 0
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r0_1_3_3 := rect 0 1 3 3
  have r0_3_3_1 := rect 0 3 3 1
  have r0_1_3_4 := rect 0 1 3 4
  have r0_4_3_1 := rect 0 4 3 1
  have r0_1_3_8 := rect 0 1 3 8
  have r0_8_3_1 := rect 0 8 3 1
  have r0_1_3_10 := rect 0 1 3 10
  have r0_10_3_1 := rect 0 10 3 1
  have r0_1_3_12 := rect 0 1 3 12
  have r0_12_3_1 := rect 0 12 3 1
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r0_2_3_4 := rect 0 2 3 4
  have r0_4_3_2 := rect 0 4 3 2
  have r0_2_3_8 := rect 0 2 3 8
  have r0_8_3_2 := rect 0 8 3 2
  have r0_2_3_10 := rect 0 2 3 10
  have r0_10_3_2 := rect 0 10 3 2
  have r0_2_3_11 := rect 0 2 3 11
  have r0_11_3_2 := rect 0 11 3 2
  have r0_2_3_12 := rect 0 2 3 12
  have r0_12_3_2 := rect 0 12 3 2
  have r0_2_3_13 := rect 0 2 3 13
  have r0_13_3_2 := rect 0 13 3 2
  have r0_3_3_4 := rect 0 3 3 4
  have r0_4_3_3 := rect 0 4 3 3
  have r0_3_3_8 := rect 0 3 3 8
  have r0_8_3_3 := rect 0 8 3 3
  have r0_3_3_10 := rect 0 3 3 10
  have r0_10_3_3 := rect 0 10 3 3
  have r0_3_3_11 := rect 0 3 3 11
  have r0_11_3_3 := rect 0 11 3 3
  have r0_3_3_12 := rect 0 3 3 12
  have r0_12_3_3 := rect 0 12 3 3
  have r0_3_3_13 := rect 0 3 3 13
  have r0_13_3_3 := rect 0 13 3 3
  have r0_3_3_14 := rect 0 3 3 14
  have r0_14_3_3 := rect 0 14 3 3
  have r0_4_3_8 := rect 0 4 3 8
  have r0_8_3_4 := rect 0 8 3 4
  have r0_4_3_10 := rect 0 4 3 10
  have r0_10_3_4 := rect 0 10 3 4
  have r0_4_3_12 := rect 0 4 3 12
  have r0_12_3_4 := rect 0 12 3 4
  have r0_8_3_10 := rect 0 8 3 10
  have r0_10_3_8 := rect 0 10 3 8
  have r0_8_3_11 := rect 0 8 3 11
  have r0_11_3_8 := rect 0 11 3 8
  have r0_8_3_12 := rect 0 8 3 12
  have r0_12_3_8 := rect 0 12 3 8
  have r0_8_3_13 := rect 0 8 3 13
  have r0_13_3_8 := rect 0 13 3 8
  have r0_8_3_14 := rect 0 8 3 14
  have r0_14_3_8 := rect 0 14 3 8
  have r0_10_3_11 := rect 0 10 3 11
  have r0_11_3_10 := rect 0 11 3 10
  have r0_10_3_12 := rect 0 10 3 12
  have r0_12_3_10 := rect 0 12 3 10
  have r0_10_3_13 := rect 0 10 3 13
  have r0_13_3_10 := rect 0 13 3 10
  have r0_11_3_12 := rect 0 11 3 12
  have r0_12_3_11 := rect 0 12 3 11
  have r0_11_3_13 := rect 0 11 3 13
  have r0_13_3_11 := rect 0 13 3 11
  have r0_11_3_14 := rect 0 11 3 14
  have r0_14_3_11 := rect 0 14 3 11
  have r0_12_3_13 := rect 0 12 3 13
  have r0_13_3_12 := rect 0 13 3 12
  have r0_12_3_14 := rect 0 12 3 14
  have r0_14_3_12 := rect 0 14 3 12
  have r0_0_4_1 := rect 0 0 4 1
  have r0_1_4_0 := rect 0 1 4 0
  have r0_0_4_8 := rect 0 0 4 8
  have r0_8_4_0 := rect 0 8 4 0
  have r0_0_4_9 := rect 0 0 4 9
  have r0_9_4_0 := rect 0 9 4 0
  have r0_0_4_10 := rect 0 0 4 10
  have r0_10_4_0 := rect 0 10 4 0
  have r0_0_4_11 := rect 0 0 4 11
  have r0_11_4_0 := rect 0 11 4 0
  have r0_1_4_5 := rect 0 1 4 5
  have r0_5_4_1 := rect 0 5 4 1
  have r0_1_4_6 := rect 0 1 4 6
  have r0_6_4_1 := rect 0 6 4 1
  have r0_1_4_8 := rect 0 1 4 8
  have r0_8_4_1 := rect 0 8 4 1
  have r0_1_4_9 := rect 0 1 4 9
  have r0_9_4_1 := rect 0 9 4 1
  have r0_1_4_10 := rect 0 1 4 10
  have r0_10_4_1 := rect 0 10 4 1
  have r0_1_4_11 := rect 0 1 4 11
  have r0_11_4_1 := rect 0 11 4 1
  have r0_1_4_13 := rect 0 1 4 13
  have r0_13_4_1 := rect 0 13 4 1
  have r0_5_4_6 := rect 0 5 4 6
  have r0_6_4_5 := rect 0 6 4 5
  have r0_5_4_9 := rect 0 5 4 9
  have r0_9_4_5 := rect 0 9 4 5
  have r0_5_4_10 := rect 0 5 4 10
  have r0_10_4_5 := rect 0 10 4 5
  have r0_5_4_11 := rect 0 5 4 11
  have r0_11_4_5 := rect 0 11 4 5
  have r0_5_4_13 := rect 0 5 4 13
  have r0_13_4_5 := rect 0 13 4 5
  have r0_6_4_9 := rect 0 6 4 9
  have r0_9_4_6 := rect 0 9 4 6
  have r0_6_4_10 := rect 0 6 4 10
  have r0_10_4_6 := rect 0 10 4 6
  have r0_6_4_11 := rect 0 6 4 11
  have r0_11_4_6 := rect 0 11 4 6
  have r0_6_4_13 := rect 0 6 4 13
  have r0_13_4_6 := rect 0 13 4 6
  have r0_8_4_9 := rect 0 8 4 9
  have r0_9_4_8 := rect 0 9 4 8
  have r0_8_4_10 := rect 0 8 4 10
  have r0_10_4_8 := rect 0 10 4 8
  have r0_8_4_11 := rect 0 8 4 11
  have r0_11_4_8 := rect 0 11 4 8
  have r0_9_4_10 := rect 0 9 4 10
  have r0_10_4_9 := rect 0 10 4 9
  have r0_9_4_11 := rect 0 9 4 11
  have r0_11_4_9 := rect 0 11 4 9
  have r0_9_4_13 := rect 0 9 4 13
  have r0_13_4_9 := rect 0 13 4 9
  have r0_10_4_11 := rect 0 10 4 11
  have r0_11_4_10 := rect 0 11 4 10
  have r0_10_4_13 := rect 0 10 4 13
  have r0_13_4_10 := rect 0 13 4 10
  have r0_11_4_13 := rect 0 11 4 13
  have r0_13_4_11 := rect 0 13 4 11
  have r1_0_2_1 := rect 1 0 2 1
  have r1_1_2_0 := rect 1 1 2 0
  have r1_0_2_8 := rect 1 0 2 8
  have r1_8_2_0 := rect 1 8 2 0
  have r1_0_2_9 := rect 1 0 2 9
  have r1_9_2_0 := rect 1 9 2 0
  have r1_0_2_10 := rect 1 0 2 10
  have r1_10_2_0 := rect 1 10 2 0
  have r1_0_2_11 := rect 1 0 2 11
  have r1_11_2_0 := rect 1 11 2 0
  have r1_1_2_8 := rect 1 1 2 8
  have r1_8_2_1 := rect 1 8 2 1
  have r1_1_2_9 := rect 1 1 2 9
  have r1_9_2_1 := rect 1 9 2 1
  have r1_1_2_10 := rect 1 1 2 10
  have r1_10_2_1 := rect 1 10 2 1
  have r1_1_2_11 := rect 1 1 2 11
  have r1_11_2_1 := rect 1 11 2 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_2_2_8 := rect 1 2 2 8
  have r1_8_2_2 := rect 1 8 2 2
  have r1_2_2_10 := rect 1 2 2 10
  have r1_10_2_2 := rect 1 10 2 2
  have r1_2_2_11 := rect 1 2 2 11
  have r1_11_2_2 := rect 1 11 2 2
  have r1_2_2_12 := rect 1 2 2 12
  have r1_12_2_2 := rect 1 12 2 2
  have r1_2_2_13 := rect 1 2 2 13
  have r1_13_2_2 := rect 1 13 2 2
  have r1_3_2_8 := rect 1 3 2 8
  have r1_8_2_3 := rect 1 8 2 3
  have r1_3_2_10 := rect 1 3 2 10
  have r1_10_2_3 := rect 1 10 2 3
  have r1_3_2_11 := rect 1 3 2 11
  have r1_11_2_3 := rect 1 11 2 3
  have r1_3_2_12 := rect 1 3 2 12
  have r1_12_2_3 := rect 1 12 2 3
  have r1_3_2_13 := rect 1 3 2 13
  have r1_13_2_3 := rect 1 13 2 3
  have r1_3_2_14 := rect 1 3 2 14
  have r1_14_2_3 := rect 1 14 2 3
  have r1_4_2_6 := rect 1 4 2 6
  have r1_6_2_4 := rect 1 6 2 4
  have r1_4_2_9 := rect 1 4 2 9
  have r1_9_2_4 := rect 1 9 2 4
  have r1_4_2_12 := rect 1 4 2 12
  have r1_12_2_4 := rect 1 12 2 4
  have r1_4_2_13 := rect 1 4 2 13
  have r1_13_2_4 := rect 1 13 2 4
  have r1_6_2_9 := rect 1 6 2 9
  have r1_9_2_6 := rect 1 9 2 6
  have r1_6_2_12 := rect 1 6 2 12
  have r1_12_2_6 := rect 1 12 2 6
  have r1_6_2_13 := rect 1 6 2 13
  have r1_13_2_6 := rect 1 13 2 6
  have r1_8_2_9 := rect 1 8 2 9
  have r1_9_2_8 := rect 1 9 2 8
  have r1_8_2_10 := rect 1 8 2 10
  have r1_10_2_8 := rect 1 10 2 8
  have r1_8_2_11 := rect 1 8 2 11
  have r1_11_2_8 := rect 1 11 2 8
  have r1_8_2_12 := rect 1 8 2 12
  have r1_12_2_8 := rect 1 12 2 8
  have r1_8_2_13 := rect 1 8 2 13
  have r1_13_2_8 := rect 1 13 2 8
  have r1_8_2_14 := rect 1 8 2 14
  have r1_14_2_8 := rect 1 14 2 8
  have r1_9_2_10 := rect 1 9 2 10
  have r1_10_2_9 := rect 1 10 2 9
  have r1_9_2_11 := rect 1 9 2 11
  have r1_11_2_9 := rect 1 11 2 9
  have r1_9_2_12 := rect 1 9 2 12
  have r1_12_2_9 := rect 1 12 2 9
  have r1_9_2_13 := rect 1 9 2 13
  have r1_13_2_9 := rect 1 13 2 9
  have r1_9_2_14 := rect 1 9 2 14
  have r1_14_2_9 := rect 1 14 2 9
  have r1_10_2_11 := rect 1 10 2 11
  have r1_11_2_10 := rect 1 11 2 10
  have r1_10_2_12 := rect 1 10 2 12
  have r1_12_2_10 := rect 1 12 2 10
  have r1_10_2_13 := rect 1 10 2 13
  have r1_13_2_10 := rect 1 13 2 10
  have r1_10_2_14 := rect 1 10 2 14
  have r1_14_2_10 := rect 1 14 2 10
  have r1_11_2_12 := rect 1 11 2 12
  have r1_12_2_11 := rect 1 12 2 11
  have r1_11_2_13 := rect 1 11 2 13
  have r1_13_2_11 := rect 1 13 2 11
  have r1_11_2_14 := rect 1 11 2 14
  have r1_14_2_11 := rect 1 14 2 11
  have r1_12_2_13 := rect 1 12 2 13
  have r1_13_2_12 := rect 1 13 2 12
  have r1_12_2_14 := rect 1 12 2 14
  have r1_14_2_12 := rect 1 14 2 12
  have r1_13_2_14 := rect 1 13 2 14
  have r1_14_2_13 := rect 1 14 2 13
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r1_2_3_8 := rect 1 2 3 8
  have r1_8_3_2 := rect 1 8 3 2
  have r1_2_3_10 := rect 1 2 3 10
  have r1_10_3_2 := rect 1 10 3 2
  have r1_2_3_11 := rect 1 2 3 11
  have r1_11_3_2 := rect 1 11 3 2
  have r1_2_3_12 := rect 1 2 3 12
  have r1_12_3_2 := rect 1 12 3 2
  have r1_2_3_13 := rect 1 2 3 13
  have r1_13_3_2 := rect 1 13 3 2
  have r1_3_3_8 := rect 1 3 3 8
  have r1_8_3_3 := rect 1 8 3 3
  have r1_3_3_10 := rect 1 3 3 10
  have r1_10_3_3 := rect 1 10 3 3
  have r1_3_3_11 := rect 1 3 3 11
  have r1_11_3_3 := rect 1 11 3 3
  have r1_3_3_12 := rect 1 3 3 12
  have r1_12_3_3 := rect 1 12 3 3
  have r1_3_3_13 := rect 1 3 3 13
  have r1_13_3_3 := rect 1 13 3 3
  have r1_3_3_14 := rect 1 3 3 14
  have r1_14_3_3 := rect 1 14 3 3
  have r1_4_3_6 := rect 1 4 3 6
  have r1_6_3_4 := rect 1 6 3 4
  have r1_4_3_9 := rect 1 4 3 9
  have r1_9_3_4 := rect 1 9 3 4
  have r1_4_3_12 := rect 1 4 3 12
  have r1_12_3_4 := rect 1 12 3 4
  have r1_4_3_13 := rect 1 4 3 13
  have r1_13_3_4 := rect 1 13 3 4
  have r1_6_3_9 := rect 1 6 3 9
  have r1_9_3_6 := rect 1 9 3 6
  have r1_6_3_12 := rect 1 6 3 12
  have r1_12_3_6 := rect 1 12 3 6
  have r1_6_3_13 := rect 1 6 3 13
  have r1_13_3_6 := rect 1 13 3 6
  have r1_8_3_10 := rect 1 8 3 10
  have r1_10_3_8 := rect 1 10 3 8
  have r1_8_3_11 := rect 1 8 3 11
  have r1_11_3_8 := rect 1 11 3 8
  have r1_8_3_12 := rect 1 8 3 12
  have r1_12_3_8 := rect 1 12 3 8
  have r1_8_3_13 := rect 1 8 3 13
  have r1_13_3_8 := rect 1 13 3 8
  have r1_8_3_14 := rect 1 8 3 14
  have r1_14_3_8 := rect 1 14 3 8
  have r1_9_3_12 := rect 1 9 3 12
  have r1_12_3_9 := rect 1 12 3 9
  have r1_9_3_13 := rect 1 9 3 13
  have r1_13_3_9 := rect 1 13 3 9
  have r1_10_3_11 := rect 1 10 3 11
  have r1_11_3_10 := rect 1 11 3 10
  have r1_10_3_12 := rect 1 10 3 12
  have r1_12_3_10 := rect 1 12 3 10
  have r1_10_3_13 := rect 1 10 3 13
  have r1_13_3_10 := rect 1 13 3 10
  have r1_11_3_12 := rect 1 11 3 12
  have r1_12_3_11 := rect 1 12 3 11
  have r1_11_3_13 := rect 1 11 3 13
  have r1_13_3_11 := rect 1 13 3 11
  have r1_11_3_14 := rect 1 11 3 14
  have r1_14_3_11 := rect 1 14 3 11
  have r1_12_3_13 := rect 1 12 3 13
  have r1_13_3_12 := rect 1 13 3 12
  have r1_12_3_14 := rect 1 12 3 14
  have r1_14_3_12 := rect 1 14 3 12
  have r1_0_4_1 := rect 1 0 4 1
  have r1_1_4_0 := rect 1 1 4 0
  have r1_0_4_8 := rect 1 0 4 8
  have r1_8_4_0 := rect 1 8 4 0
  have r1_0_4_9 := rect 1 0 4 9
  have r1_9_4_0 := rect 1 9 4 0
  have r1_0_4_10 := rect 1 0 4 10
  have r1_10_4_0 := rect 1 10 4 0
  have r1_0_4_11 := rect 1 0 4 11
  have r1_11_4_0 := rect 1 11 4 0
  have r1_1_4_5 := rect 1 1 4 5
  have r1_5_4_1 := rect 1 5 4 1
  have r1_1_4_6 := rect 1 1 4 6
  have r1_6_4_1 := rect 1 6 4 1
  have r1_1_4_8 := rect 1 1 4 8
  have r1_8_4_1 := rect 1 8 4 1
  have r1_1_4_9 := rect 1 1 4 9
  have r1_9_4_1 := rect 1 9 4 1
  have r1_1_4_10 := rect 1 1 4 10
  have r1_10_4_1 := rect 1 10 4 1
  have r1_1_4_11 := rect 1 1 4 11
  have r1_11_4_1 := rect 1 11 4 1
  have r1_1_4_13 := rect 1 1 4 13
  have r1_13_4_1 := rect 1 13 4 1
  have r1_4_4_6 := rect 1 4 4 6
  have r1_6_4_4 := rect 1 6 4 4
  have r1_4_4_9 := rect 1 4 4 9
  have r1_9_4_4 := rect 1 9 4 4
  have r1_4_4_12 := rect 1 4 4 12
  have r1_12_4_4 := rect 1 12 4 4
  have r1_4_4_13 := rect 1 4 4 13
  have r1_13_4_4 := rect 1 13 4 4
  have r1_5_4_6 := rect 1 5 4 6
  have r1_6_4_5 := rect 1 6 4 5
  have r1_5_4_7 := rect 1 5 4 7
  have r1_7_4_5 := rect 1 7 4 5
  have r1_5_4_9 := rect 1 5 4 9
  have r1_9_4_5 := rect 1 9 4 5
  have r1_5_4_10 := rect 1 5 4 10
  have r1_10_4_5 := rect 1 10 4 5
  have r1_5_4_11 := rect 1 5 4 11
  have r1_11_4_5 := rect 1 11 4 5
  have r1_5_4_13 := rect 1 5 4 13
  have r1_13_4_5 := rect 1 13 4 5
  have r1_5_4_14 := rect 1 5 4 14
  have r1_14_4_5 := rect 1 14 4 5
  have r1_6_4_7 := rect 1 6 4 7
  have r1_7_4_6 := rect 1 7 4 6
  have r1_6_4_9 := rect 1 6 4 9
  have r1_9_4_6 := rect 1 9 4 6
  have r1_6_4_10 := rect 1 6 4 10
  have r1_10_4_6 := rect 1 10 4 6
  have r1_6_4_11 := rect 1 6 4 11
  have r1_11_4_6 := rect 1 11 4 6
  have r1_6_4_12 := rect 1 6 4 12
  have r1_12_4_6 := rect 1 12 4 6
  have r1_6_4_13 := rect 1 6 4 13
  have r1_13_4_6 := rect 1 13 4 6
  have r1_6_4_14 := rect 1 6 4 14
  have r1_14_4_6 := rect 1 14 4 6
  have r1_7_4_9 := rect 1 7 4 9
  have r1_9_4_7 := rect 1 9 4 7
  have r1_7_4_11 := rect 1 7 4 11
  have r1_11_4_7 := rect 1 11 4 7
  have r1_7_4_13 := rect 1 7 4 13
  have r1_13_4_7 := rect 1 13 4 7
  have r1_7_4_14 := rect 1 7 4 14
  have r1_14_4_7 := rect 1 14 4 7
  have r1_8_4_9 := rect 1 8 4 9
  have r1_9_4_8 := rect 1 9 4 8
  have r1_8_4_10 := rect 1 8 4 10
  have r1_10_4_8 := rect 1 10 4 8
  have r1_8_4_11 := rect 1 8 4 11
  have r1_11_4_8 := rect 1 11 4 8
  have r1_9_4_10 := rect 1 9 4 10
  have r1_10_4_9 := rect 1 10 4 9
  have r1_9_4_11 := rect 1 9 4 11
  have r1_11_4_9 := rect 1 11 4 9
  have r1_9_4_12 := rect 1 9 4 12
  have r1_12_4_9 := rect 1 12 4 9
  have r1_9_4_13 := rect 1 9 4 13
  have r1_13_4_9 := rect 1 13 4 9
  have r1_9_4_14 := rect 1 9 4 14
  have r1_14_4_9 := rect 1 14 4 9
  have r1_10_4_11 := rect 1 10 4 11
  have r1_11_4_10 := rect 1 11 4 10
  have r1_10_4_13 := rect 1 10 4 13
  have r1_13_4_10 := rect 1 13 4 10
  have r1_11_4_13 := rect 1 11 4 13
  have r1_13_4_11 := rect 1 13 4 11
  have r1_11_4_14 := rect 1 11 4 14
  have r1_14_4_11 := rect 1 14 4 11
  have r1_12_4_13 := rect 1 12 4 13
  have r1_13_4_12 := rect 1 13 4 12
  have r1_13_4_14 := rect 1 13 4 14
  have r1_14_4_13 := rect 1 14 4 13
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_0_3_3 := rect 2 0 3 3
  have r2_3_3_0 := rect 2 3 3 0
  have r2_0_3_4 := rect 2 0 3 4
  have r2_4_3_0 := rect 2 4 3 0
  have r2_0_3_7 := rect 2 0 3 7
  have r2_7_3_0 := rect 2 7 3 0
  have r2_0_3_8 := rect 2 0 3 8
  have r2_8_3_0 := rect 2 8 3 0
  have r2_0_3_10 := rect 2 0 3 10
  have r2_10_3_0 := rect 2 10 3 0
  have r2_0_3_12 := rect 2 0 3 12
  have r2_12_3_0 := rect 2 12 3 0
  have r2_0_3_14 := rect 2 0 3 14
  have r2_14_3_0 := rect 2 14 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  have r2_1_3_3 := rect 2 1 3 3
  have r2_3_3_1 := rect 2 3 3 1
  have r2_1_3_4 := rect 2 1 3 4
  have r2_4_3_1 := rect 2 4 3 1
  have r2_1_3_8 := rect 2 1 3 8
  have r2_8_3_1 := rect 2 8 3 1
  have r2_1_3_10 := rect 2 1 3 10
  have r2_10_3_1 := rect 2 10 3 1
  have r2_1_3_12 := rect 2 1 3 12
  have r2_12_3_1 := rect 2 12 3 1
  have r2_2_3_3 := rect 2 2 3 3
  have r2_3_3_2 := rect 2 3 3 2
  have r2_2_3_4 := rect 2 2 3 4
  have r2_4_3_2 := rect 2 4 3 2
  have r2_2_3_5 := rect 2 2 3 5
  have r2_5_3_2 := rect 2 5 3 2
  have r2_2_3_7 := rect 2 2 3 7
  have r2_7_3_2 := rect 2 7 3 2
  have r2_2_3_8 := rect 2 2 3 8
  have r2_8_3_2 := rect 2 8 3 2
  have r2_2_3_9 := rect 2 2 3 9
  have r2_9_3_2 := rect 2 9 3 2
  have r2_2_3_10 := rect 2 2 3 10
  have r2_10_3_2 := rect 2 10 3 2
  have r2_2_3_11 := rect 2 2 3 11
  have r2_11_3_2 := rect 2 11 3 2
  have r2_2_3_12 := rect 2 2 3 12
  have r2_12_3_2 := rect 2 12 3 2
  have r2_2_3_13 := rect 2 2 3 13
  have r2_13_3_2 := rect 2 13 3 2
  have r2_2_3_14 := rect 2 2 3 14
  have r2_14_3_2 := rect 2 14 3 2
  have r2_3_3_4 := rect 2 3 3 4
  have r2_4_3_3 := rect 2 4 3 3
  have r2_3_3_5 := rect 2 3 3 5
  have r2_5_3_3 := rect 2 5 3 3
  have r2_3_3_7 := rect 2 3 3 7
  have r2_7_3_3 := rect 2 7 3 3
  have r2_3_3_8 := rect 2 3 3 8
  have r2_8_3_3 := rect 2 8 3 3
  have r2_3_3_9 := rect 2 3 3 9
  have r2_9_3_3 := rect 2 9 3 3
  have r2_3_3_10 := rect 2 3 3 10
  have r2_10_3_3 := rect 2 10 3 3
  have r2_3_3_11 := rect 2 3 3 11
  have r2_11_3_3 := rect 2 11 3 3
  have r2_3_3_12 := rect 2 3 3 12
  have r2_12_3_3 := rect 2 12 3 3
  have r2_3_3_13 := rect 2 3 3 13
  have r2_13_3_3 := rect 2 13 3 3
  have r2_3_3_14 := rect 2 3 3 14
  have r2_14_3_3 := rect 2 14 3 3
  have r2_4_3_5 := rect 2 4 3 5
  have r2_5_3_4 := rect 2 5 3 4
  have r2_4_3_6 := rect 2 4 3 6
  have r2_6_3_4 := rect 2 6 3 4
  have r2_4_3_7 := rect 2 4 3 7
  have r2_7_3_4 := rect 2 7 3 4
  have r2_4_3_8 := rect 2 4 3 8
  have r2_8_3_4 := rect 2 8 3 4
  have r2_4_3_9 := rect 2 4 3 9
  have r2_9_3_4 := rect 2 9 3 4
  have r2_4_3_10 := rect 2 4 3 10
  have r2_10_3_4 := rect 2 10 3 4
  have r2_4_3_12 := rect 2 4 3 12
  have r2_12_3_4 := rect 2 12 3 4
  have r2_4_3_13 := rect 2 4 3 13
  have r2_13_3_4 := rect 2 13 3 4
  have r2_4_3_14 := rect 2 4 3 14
  have r2_14_3_4 := rect 2 14 3 4
  have r2_5_3_8 := rect 2 5 3 8
  have r2_8_3_5 := rect 2 8 3 5
  have r2_5_3_9 := rect 2 5 3 9
  have r2_9_3_5 := rect 2 9 3 5
  have r2_5_3_12 := rect 2 5 3 12
  have r2_12_3_5 := rect 2 12 3 5
  have r2_6_3_9 := rect 2 6 3 9
  have r2_9_3_6 := rect 2 9 3 6
  have r2_6_3_12 := rect 2 6 3 12
  have r2_12_3_6 := rect 2 12 3 6
  have r2_6_3_13 := rect 2 6 3 13
  have r2_13_3_6 := rect 2 13 3 6
  have r2_7_3_8 := rect 2 7 3 8
  have r2_8_3_7 := rect 2 8 3 7
  have r2_7_3_12 := rect 2 7 3 12
  have r2_12_3_7 := rect 2 12 3 7
  have r2_7_3_14 := rect 2 7 3 14
  have r2_14_3_7 := rect 2 14 3 7
  have r2_8_3_9 := rect 2 8 3 9
  have r2_9_3_8 := rect 2 9 3 8
  have r2_8_3_10 := rect 2 8 3 10
  have r2_10_3_8 := rect 2 10 3 8
  have r2_8_3_11 := rect 2 8 3 11
  have r2_11_3_8 := rect 2 11 3 8
  have r2_8_3_12 := rect 2 8 3 12
  have r2_12_3_8 := rect 2 12 3 8
  have r2_8_3_13 := rect 2 8 3 13
  have r2_13_3_8 := rect 2 13 3 8
  have r2_8_3_14 := rect 2 8 3 14
  have r2_14_3_8 := rect 2 14 3 8
  have r2_9_3_12 := rect 2 9 3 12
  have r2_12_3_9 := rect 2 12 3 9
  have r2_9_3_13 := rect 2 9 3 13
  have r2_13_3_9 := rect 2 13 3 9
  have r2_10_3_11 := rect 2 10 3 11
  have r2_11_3_10 := rect 2 11 3 10
  have r2_10_3_12 := rect 2 10 3 12
  have r2_12_3_10 := rect 2 12 3 10
  have r2_10_3_13 := rect 2 10 3 13
  have r2_13_3_10 := rect 2 13 3 10
  have r2_11_3_12 := rect 2 11 3 12
  have r2_12_3_11 := rect 2 12 3 11
  have r2_11_3_13 := rect 2 11 3 13
  have r2_13_3_11 := rect 2 13 3 11
  have r2_11_3_14 := rect 2 11 3 14
  have r2_14_3_11 := rect 2 14 3 11
  have r2_12_3_13 := rect 2 12 3 13
  have r2_13_3_12 := rect 2 13 3 12
  have r2_12_3_14 := rect 2 12 3 14
  have r2_14_3_12 := rect 2 14 3 12
  have r2_0_4_1 := rect 2 0 4 1
  have r2_1_4_0 := rect 2 1 4 0
  have r2_0_4_8 := rect 2 0 4 8
  have r2_8_4_0 := rect 2 8 4 0
  have r2_0_4_9 := rect 2 0 4 9
  have r2_9_4_0 := rect 2 9 4 0
  have r2_0_4_10 := rect 2 0 4 10
  have r2_10_4_0 := rect 2 10 4 0
  have r2_0_4_11 := rect 2 0 4 11
  have r2_11_4_0 := rect 2 11 4 0
  have r2_1_4_8 := rect 2 1 4 8
  have r2_8_4_1 := rect 2 8 4 1
  have r2_1_4_9 := rect 2 1 4 9
  have r2_9_4_1 := rect 2 9 4 1
  have r2_1_4_10 := rect 2 1 4 10
  have r2_10_4_1 := rect 2 10 4 1
  have r2_1_4_11 := rect 2 1 4 11
  have r2_11_4_1 := rect 2 11 4 1
  have r2_2_4_3 := rect 2 2 4 3
  have r2_3_4_2 := rect 2 3 4 2
  have r2_2_4_4 := rect 2 2 4 4
  have r2_4_4_2 := rect 2 4 4 2
  have r2_2_4_5 := rect 2 2 4 5
  have r2_5_4_2 := rect 2 5 4 2
  have r2_2_4_8 := rect 2 2 4 8
  have r2_8_4_2 := rect 2 8 4 2
  have r2_2_4_9 := rect 2 2 4 9
  have r2_9_4_2 := rect 2 9 4 2
  have r2_2_4_12 := rect 2 2 4 12
  have r2_12_4_2 := rect 2 12 4 2
  have r2_3_4_4 := rect 2 3 4 4
  have r2_4_4_3 := rect 2 4 4 3
  have r2_3_4_5 := rect 2 3 4 5
  have r2_5_4_3 := rect 2 5 4 3
  have r2_3_4_8 := rect 2 3 4 8
  have r2_8_4_3 := rect 2 8 4 3
  have r2_3_4_9 := rect 2 3 4 9
  have r2_9_4_3 := rect 2 9 4 3
  have r2_3_4_12 := rect 2 3 4 12
  have r2_12_4_3 := rect 2 12 4 3
  have r2_4_4_5 := rect 2 4 4 5
  have r2_5_4_4 := rect 2 5 4 4
  have r2_4_4_6 := rect 2 4 4 6
  have r2_6_4_4 := rect 2 6 4 4
  have r2_4_4_8 := rect 2 4 4 8
  have r2_8_4_4 := rect 2 8 4 4
  have r2_4_4_9 := rect 2 4 4 9
  have r2_9_4_4 := rect 2 9 4 4
  have r2_4_4_12 := rect 2 4 4 12
  have r2_12_4_4 := rect 2 12 4 4
  have r2_4_4_13 := rect 2 4 4 13
  have r2_13_4_4 := rect 2 13 4 4
  have r2_5_4_8 := rect 2 5 4 8
  have r2_8_4_5 := rect 2 8 4 5
  have r2_5_4_9 := rect 2 5 4 9
  have r2_9_4_5 := rect 2 9 4 5
  have r2_5_4_12 := rect 2 5 4 12
  have r2_12_4_5 := rect 2 12 4 5
  have r2_6_4_9 := rect 2 6 4 9
  have r2_9_4_6 := rect 2 9 4 6
  have r2_6_4_12 := rect 2 6 4 12
  have r2_12_4_6 := rect 2 12 4 6
  have r2_6_4_13 := rect 2 6 4 13
  have r2_13_4_6 := rect 2 13 4 6
  have r2_8_4_9 := rect 2 8 4 9
  have r2_9_4_8 := rect 2 9 4 8
  have r2_8_4_10 := rect 2 8 4 10
  have r2_10_4_8 := rect 2 10 4 8
  have r2_8_4_11 := rect 2 8 4 11
  have r2_11_4_8 := rect 2 11 4 8
  have r2_8_4_12 := rect 2 8 4 12
  have r2_12_4_8 := rect 2 12 4 8
  have r2_9_4_10 := rect 2 9 4 10
  have r2_10_4_9 := rect 2 10 4 9
  have r2_9_4_11 := rect 2 9 4 11
  have r2_11_4_9 := rect 2 11 4 9
  have r2_9_4_12 := rect 2 9 4 12
  have r2_12_4_9 := rect 2 12 4 9
  have r2_9_4_13 := rect 2 9 4 13
  have r2_13_4_9 := rect 2 13 4 9
  have r2_10_4_11 := rect 2 10 4 11
  have r2_11_4_10 := rect 2 11 4 10
  have r2_12_4_13 := rect 2 12 4 13
  have r2_13_4_12 := rect 2 13 4 12
  have r3_0_4_1 := rect 3 0 4 1
  have r3_1_4_0 := rect 3 1 4 0
  have r3_0_4_2 := rect 3 0 4 2
  have r3_2_4_0 := rect 3 2 4 0
  have r3_0_4_3 := rect 3 0 4 3
  have r3_3_4_0 := rect 3 3 4 0
  have r3_0_4_4 := rect 3 0 4 4
  have r3_4_4_0 := rect 3 4 4 0
  have r3_0_4_5 := rect 3 0 4 5
  have r3_5_4_0 := rect 3 5 4 0
  have r3_0_4_6 := rect 3 0 4 6
  have r3_6_4_0 := rect 3 6 4 0
  have r3_0_4_7 := rect 3 0 4 7
  have r3_7_4_0 := rect 3 7 4 0
  have r3_1_4_2 := rect 3 1 4 2
  have r3_2_4_1 := rect 3 2 4 1
  have r3_1_4_3 := rect 3 1 4 3
  have r3_3_4_1 := rect 3 3 4 1
  have r3_1_4_4 := rect 3 1 4 4
  have r3_4_4_1 := rect 3 4 4 1
  have r3_1_4_5 := rect 3 1 4 5
  have r3_5_4_1 := rect 3 5 4 1
  have r3_1_4_6 := rect 3 1 4 6
  have r3_6_4_1 := rect 3 6 4 1
  have r3_1_4_7 := rect 3 1 4 7
  have r3_7_4_1 := rect 3 7 4 1
  have r3_2_4_3 := rect 3 2 4 3
  have r3_3_4_2 := rect 3 3 4 2
  have r3_2_4_4 := rect 3 2 4 4
  have r3_4_4_2 := rect 3 4 4 2
  have r3_2_4_5 := rect 3 2 4 5
  have r3_5_4_2 := rect 3 5 4 2
  have r3_2_4_6 := rect 3 2 4 6
  have r3_6_4_2 := rect 3 6 4 2
  have r3_2_4_7 := rect 3 2 4 7
  have r3_7_4_2 := rect 3 7 4 2
  have r3_2_4_8 := rect 3 2 4 8
  have r3_8_4_2 := rect 3 8 4 2
  have r3_2_4_9 := rect 3 2 4 9
  have r3_9_4_2 := rect 3 9 4 2
  have r3_2_4_12 := rect 3 2 4 12
  have r3_12_4_2 := rect 3 12 4 2
  have r3_3_4_4 := rect 3 3 4 4
  have r3_4_4_3 := rect 3 4 4 3
  have r3_3_4_5 := rect 3 3 4 5
  have r3_5_4_3 := rect 3 5 4 3
  have r3_3_4_6 := rect 3 3 4 6
  have r3_6_4_3 := rect 3 6 4 3
  have r3_3_4_7 := rect 3 3 4 7
  have r3_7_4_3 := rect 3 7 4 3
  have r3_3_4_8 := rect 3 3 4 8
  have r3_8_4_3 := rect 3 8 4 3
  have r3_3_4_9 := rect 3 3 4 9
  have r3_9_4_3 := rect 3 9 4 3
  have r3_3_4_12 := rect 3 3 4 12
  have r3_12_4_3 := rect 3 12 4 3
  have r3_4_4_5 := rect 3 4 4 5
  have r3_5_4_4 := rect 3 5 4 4
  have r3_4_4_6 := rect 3 4 4 6
  have r3_6_4_4 := rect 3 6 4 4
  have r3_4_4_7 := rect 3 4 4 7
  have r3_7_4_4 := rect 3 7 4 4
  have r3_4_4_8 := rect 3 4 4 8
  have r3_8_4_4 := rect 3 8 4 4
  have r3_4_4_9 := rect 3 4 4 9
  have r3_9_4_4 := rect 3 9 4 4
  have r3_4_4_12 := rect 3 4 4 12
  have r3_12_4_4 := rect 3 12 4 4
  have r3_4_4_13 := rect 3 4 4 13
  have r3_13_4_4 := rect 3 13 4 4
  have r3_5_4_6 := rect 3 5 4 6
  have r3_6_4_5 := rect 3 6 4 5
  have r3_5_4_7 := rect 3 5 4 7
  have r3_7_4_5 := rect 3 7 4 5
  have r3_5_4_8 := rect 3 5 4 8
  have r3_8_4_5 := rect 3 8 4 5
  have r3_5_4_9 := rect 3 5 4 9
  have r3_9_4_5 := rect 3 9 4 5
  have r3_5_4_12 := rect 3 5 4 12
  have r3_12_4_5 := rect 3 12 4 5
  have r3_6_4_7 := rect 3 6 4 7
  have r3_7_4_6 := rect 3 7 4 6
  have r3_6_4_9 := rect 3 6 4 9
  have r3_9_4_6 := rect 3 9 4 6
  have r3_6_4_12 := rect 3 6 4 12
  have r3_12_4_6 := rect 3 12 4 6
  have r3_6_4_13 := rect 3 6 4 13
  have r3_13_4_6 := rect 3 13 4 6
  have r3_8_4_9 := rect 3 8 4 9
  have r3_9_4_8 := rect 3 9 4 8
  have r3_8_4_12 := rect 3 8 4 12
  have r3_12_4_8 := rect 3 12 4 8
  have r3_9_4_12 := rect 3 9 4 12
  have r3_12_4_9 := rect 3 12 4 9
  have r3_9_4_13 := rect 3 9 4 13
  have r3_13_4_9 := rect 3 13 4 9
  have r3_12_4_13 := rect 3 12 4 13
  have r3_13_4_12 := rect 3 13 4 12
  clear hit rect
  simp only [flag] at *
  bv_decide
end Choice805.Orbit

namespace Choice805.Orbit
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

private def badRows (ns : List Nat) :=
  ns.all (fun m => bandB (board m) && !(knownGood (board m)))

private theorem grid_excludes (ps ns : List Nat) (h : Forced (ps.map board) (ns.map board))
    (bad : badRows ns=true) : NoTemplate ps := by
  intro t ht pyes
  apply h t (physical_read_once (by decide +kernel : zeroWord∈legalWords) (by decide +kernel : usedChart.card=8) ht) (narrow_bank t ht)
  · intro x hx
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
    exact pyes m hm
  · intro x hx
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
    obtain ⟨inband,wrong⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp bad m hm)
    cases val : t.eval (input (board m))
    · rfl
    · have good := ht.sound _ (bandB_ok.mp inband) val
      have yes := (knownGood_iff _).mpr good
      simp [yes] at wrong
theorem barrier0 : NoTemplate [585, 596, 610, 694, 1142, 1206] := grid_excludes [585, 596, 610, 694, 1142, 1206] [95, 115, 116, 118, 182, 231, 586, 588, 600, 609, 1109, 1122, 1217, 1575, 1684] force0 (by decide +kernel)
theorem barrier1 : NoTemplate [585, 596, 662, 1110, 1254] := grid_excludes [585, 596, 662, 1110, 1254] [87, 93, 182, 533, 542, 581, 674, 676, 711, 721, 1094, 1108, 1126, 1174, 1555] force1 (by decide +kernel)
theorem barrier2 : NoTemplate [585, 596, 722, 1234, 1716] := grid_excludes [585, 596, 722, 1234, 1716] [213, 215, 541, 564, 588, 602, 714, 721, 1077, 1098, 1174, 1202, 1580, 1667, 1776] force2 (by decide +kernel)
end Choice805.Orbit
