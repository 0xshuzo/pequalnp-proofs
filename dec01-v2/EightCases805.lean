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
def board (m : Nat) : S := Finset.univ.filter (fun i => m.testBit i.val=true)
end Choice805.Orbit

namespace Choice805.Orbit
open PEqualNP.ReadOnceFormula PEqualNP.MetaComplexity
def used1758 : S := board 1758
def raw : Fin 27 → Nat := ![604, 606, 724, 1620, 1748, 1166, 1178, 1182, 1738, 668, 716, 718, 1676, 1692, 662, 730, 1682, 1686, 1110, 1234, 1238, 1626, 1116, 1228, 1244, 1612, 1614]
private def rowsU : List S := (([1,2,3,4,6,7,9,10] : List V).sublists).map List.toFinset
private theorem rowsU_complete : rowsU.toFinset=used1758.powerset := by
  set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in decide +kernel

private def knownGood (x : S) := wordList.any (fun w => decide (w⊆x))
private theorem knownGood_iff (x : S) : knownGood x=true ↔ good x := by
  simp only [knownGood, List.any_eq_true, decide_eq_true_eq, list_word, good]

private def domB (x y:S) : Bool :=
  decide (x∩used1758 ⊆ y) && decide (y∩(Finset.univ \ zeroWord) ⊆ x)
private theorem getDom {x y:S} (h : domB x y=true) : Dom used1758 (Finset.univ \ zeroWord) x y := by
  simp only [domB,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨fun i iu ix => h.1 (Finset.mem_inter.mpr ⟨ix,iu⟩),
         fun i off nx iy => nx (h.2 (Finset.mem_inter.mpr ⟨iy,off⟩))⟩

private def bandB (x:S) := decide (4≤x.card ∧ x.card≤6)
private theorem bandB_ok {x:S} : bandB x=true ↔ band x := by simp [bandB,band]

private def checkedCover {m : Nat} (r:M) (g : Fin m → Fin 27) :=
  decide (r.leaves.length ≤ 15) && r.eval (input zeroWord) &&
  (clauses r).all knownGood && rowsU.all (fun y =>
      !(bandB y && knownGood y && !(r.eval (input y))) ||
      (List.finRange m).any (fun a => domB y (board (raw (g a)))))

private theorem escape {m : Nat} (r:M) (g : Fin m → Fin 27) (h : checkedCover r g=true)
    (t : D) (ht : Branch zeroWord used1758 t)
    (no : ¬∃ r : M, Covers t r ∧ r.leaves.length ≤15) :
    ∃ a : Fin m, t.eval (input (board (raw (g a))))=true := by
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
  let y := x∩used1758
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
  have dom : Dom (pool true t) (pool false t) y (board (raw (g j))) := by
    rw [ht.positives,ht.negatives]
    exact getDom sel
  exact ⟨j,signed_up t dom yes⟩

def g0 : Fin 5 → Fin 27 := ![0, 1, 2, 3, 4]
private def cover0 : M := (.node .or (.node .and (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4))) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))) (.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 10)))))
private theorem certify0 : checkedCover cover0 g0=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel

def g1 : Fin 4 → Fin 27 := ![5, 6, 7, 8]
private def cover1 : M := (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4))) (.node .and (.leaf 6) (.leaf 9))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4))) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))))
private theorem certify1 : checkedCover cover1 g1=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel

def g2 : Fin 5 → Fin 27 := ![9, 10, 11, 12, 13]
private def cover2 : M := (.node .or (.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 10)))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 1) (.leaf 7))) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 3) (.leaf 10)))))
private theorem certify2 : checkedCover cover2 g2=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel

def g3 : Fin 4 → Fin 27 := ![14, 15, 16, 17]
private def cover3 : M := (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .and (.leaf 2) (.leaf 10))) (.node .and (.leaf 3) (.leaf 6))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 1) (.leaf 10))) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 3) (.leaf 7)))))
private theorem certify3 : checkedCover cover3 g3=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel

def g4 : Fin 4 → Fin 27 := ![18, 19, 20, 21]
private def cover4 : M := (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7))) (.node .and (.leaf 3) (.leaf 9))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 1) (.leaf 7))) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 3) (.leaf 10)))))
private theorem certify4 : checkedCover cover4 g4=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel

def g5 : Fin 5 → Fin 27 := ![22, 23, 24, 25, 26]
private def cover5 : M := (.node .or (.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 7)))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 1) (.leaf 10))) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 3) (.leaf 7)))))
private theorem certify5 : checkedCover cover5 g5=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel


def ChoiceRows (v0 : Fin 5) (v1 : Fin 4) (v2 : Fin 5) (v3 : Fin 4) (v4 : Fin 4) (v5 : Fin 5) : List (Fin 27) := [g0 v0, g1 v1, g2 v2, g3 v3, g4 v4, g5 v5]

theorem six_escape (t : D) (ht : Branch zeroWord used1758 t)
    (no : ¬∃ r : M, Covers t r ∧ r.leaves.length ≤15) :
    ∃ v0 : Fin 5, ∃ v1 : Fin 4, ∃ v2 : Fin 5, ∃ v3 : Fin 4, ∃ v4 : Fin 4, ∃ v5 : Fin 5, ∀ k ∈ ChoiceRows v0 v1 v2 v3 v4 v5, t.eval (input (board (raw k)))=true := by
  obtain ⟨v0,h0⟩ := escape _ _ certify0 t ht no
  obtain ⟨v1,h1⟩ := escape _ _ certify1 t ht no
  obtain ⟨v2,h2⟩ := escape _ _ certify2 t ht no
  obtain ⟨v3,h3⟩ := escape _ _ certify3 t ht no
  obtain ⟨v4,h4⟩ := escape _ _ certify4 t ht no
  obtain ⟨v5,h5⟩ := escape _ _ certify5 t ht no
  refine ⟨v0,v1,v2,v3,v4,v5,?_⟩
  intro k hk
  simp only [ChoiceRows,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h <;> subst k <;> assumption
end Choice805.Orbit

namespace Choice805.Orbit
open PEqualNP.MetaComplexity
def templates : Fin 37 → List Nat := ![
[585,662,668,1738],
[585,604,1234,1686],
[585,662,1626,1748],
[585,606,1234,1686],
[585,662,668,1166],
[585,668,1178,1682],
[585,668,1182,1686],
[585,668,1686,1738],
[585,668,1178,1686],
[585,730,1182,1692],
[585,604,662,1234],
[585,662,668,1182],
[585,606,662,1234],
[585,662,1182,1676],
[585,662,668,1178],
[585,730,1178,1626],
[585,662,1182,1692],
[585,662,1178,1676],
[585,668,1182,1682],
[585,604,662,718],
[585,730,1626,1738],
[585,730,1182,1626],
[585,662,1178,1692],
[585,662,1626,1738],
[585,1178,1238,1244],
[585,604,1234,1682],
[585,606,1234,1682],
[585,604,718,1686],
[585,1178,1234,1244],
[585,604,662,716],
[585,662,1110,1748],
[585,1182,1238,1244],
[585,606,662,718],
[585,604,716,1686],
[585,604,1228,1676],
[585,606,1228,1676],
[585,606,718,1686]]

private structure Rule where
  j : Fin 37
  a : Fin 75
  s : Fin 27
  t : Fin 27
  v : Fin 27
private def rules : Fin 175 → Rule := ![
⟨0,27,8,9,14⟩,
⟨0,29,8,18,22⟩,
⟨0,31,2,14,21⟩,
⟨0,33,3,15,18⟩,
⟨0,35,5,21,23⟩,
⟨0,37,5,12,15⟩,
⟨1,27,0,17,19⟩,
⟨1,29,0,16,20⟩,
⟨1,31,6,10,17⟩,
⟨1,33,6,20,25⟩,
⟨1,35,7,10,16⟩,
⟨1,37,7,19,25⟩,
⟨2,27,4,14,21⟩,
⟨2,29,4,15,18⟩,
⟨2,31,8,13,14⟩,
⟨2,33,8,18,24⟩,
⟨2,35,5,13,15⟩,
⟨2,37,5,21,24⟩,
⟨3,27,1,17,19⟩,
⟨3,29,1,16,20⟩,
⟨3,31,6,11,17⟩,
⟨3,33,6,20,26⟩,
⟨3,35,7,11,16⟩,
⟨3,37,7,19,26⟩,
⟨4,27,5,9,14⟩,
⟨4,29,5,18,22⟩,
⟨4,31,2,14,18⟩,
⟨4,33,3,14,18⟩,
⟨4,35,5,18,23⟩,
⟨4,37,5,12,14⟩,
⟨5,27,6,9,16⟩,
⟨5,29,6,19,22⟩,
⟨5,31,2,16,19⟩,
⟨5,33,3,16,19⟩,
⟨5,35,6,19,23⟩,
⟨5,37,6,12,16⟩,
⟨6,27,7,9,17⟩,
⟨6,29,7,20,22⟩,
⟨6,31,2,17,20⟩,
⟨6,33,3,17,20⟩,
⟨6,35,7,20,23⟩,
⟨6,37,7,12,17⟩,
⟨7,27,8,9,17⟩,
⟨7,29,8,20,22⟩,
⟨7,31,2,17,21⟩,
⟨7,33,3,15,20⟩,
⟨7,35,7,21,23⟩,
⟨7,37,7,12,15⟩,
⟨8,27,6,9,17⟩,
⟨8,29,6,20,22⟩,
⟨8,31,2,17,19⟩,
⟨8,33,3,16,20⟩,
⟨8,35,7,19,23⟩,
⟨8,37,7,12,16⟩,
⟨9,27,7,13,15⟩,
⟨9,29,7,21,24⟩,
⟨9,31,4,15,20⟩,
⟨9,33,4,17,21⟩,
⟨9,35,8,20,24⟩,
⟨9,37,8,13,17⟩,
⟨10,27,0,14,19⟩,
⟨10,29,0,16,18⟩,
⟨10,31,6,10,14⟩,
⟨10,33,6,18,25⟩,
⟨10,35,5,10,16⟩,
⟨10,37,5,19,25⟩,
⟨11,27,7,9,14⟩,
⟨11,29,7,18,22⟩,
⟨11,31,2,14,20⟩,
⟨11,33,3,17,18⟩,
⟨11,35,5,20,23⟩,
⟨11,37,5,12,17⟩,
⟨12,27,1,14,19⟩,
⟨12,29,1,16,18⟩,
⟨12,31,6,11,14⟩,
⟨12,33,6,18,26⟩,
⟨12,35,5,11,16⟩,
⟨12,37,5,19,26⟩,
⟨13,27,7,12,14⟩,
⟨13,29,7,18,23⟩,
⟨13,31,3,14,20⟩,
⟨13,33,2,17,18⟩,
⟨13,35,5,20,22⟩,
⟨13,37,5,9,17⟩,
⟨14,27,6,9,14⟩,
⟨14,29,6,18,22⟩,
⟨14,31,2,14,19⟩,
⟨14,33,3,16,18⟩,
⟨14,35,5,19,23⟩,
⟨14,37,5,12,16⟩,
⟨15,27,6,15,21⟩,
⟨15,31,8,15,19⟩,
⟨15,33,8,16,21⟩,
⟨16,27,7,13,14⟩,
⟨16,29,7,18,24⟩,
⟨16,31,4,14,20⟩,
⟨16,33,4,17,18⟩,
⟨16,35,5,20,24⟩,
⟨16,37,5,13,17⟩,
⟨17,27,6,12,14⟩,
⟨17,29,6,18,23⟩,
⟨17,31,3,14,19⟩,
⟨17,33,2,16,18⟩,
⟨17,35,5,19,22⟩,
⟨17,37,5,9,16⟩,
⟨18,27,7,9,16⟩,
⟨18,29,7,19,22⟩,
⟨18,31,2,16,20⟩,
⟨18,33,3,17,19⟩,
⟨18,35,6,20,23⟩,
⟨18,37,6,12,17⟩,
⟨19,27,0,11,14⟩,
⟨19,29,0,18,26⟩,
⟨19,31,1,10,14⟩,
⟨19,33,1,18,25⟩,
⟨19,35,5,10,26⟩,
⟨19,37,5,11,25⟩,
⟨20,27,8,15,21⟩,
⟨21,27,7,15,21⟩,
⟨21,31,8,15,20⟩,
⟨21,33,8,17,21⟩,
⟨22,27,6,13,14⟩,
⟨22,29,6,18,24⟩,
⟨22,31,4,14,19⟩,
⟨22,33,4,16,18⟩,
⟨22,35,5,19,24⟩,
⟨22,37,5,13,16⟩,
⟨23,27,8,14,21⟩,
⟨23,29,8,15,18⟩,
⟨23,35,5,15,21⟩,
⟨24,27,6,20,24⟩,
⟨24,29,6,13,17⟩,
⟨24,31,7,19,24⟩,
⟨24,33,7,13,16⟩,
⟨24,35,4,17,19⟩,
⟨24,37,4,16,20⟩,
⟨25,27,0,16,19⟩,
⟨25,31,6,10,16⟩,
⟨25,33,6,19,25⟩,
⟨26,27,1,16,19⟩,
⟨26,31,6,11,16⟩,
⟨26,33,6,19,26⟩,
⟨27,27,0,11,17⟩,
⟨27,29,0,20,26⟩,
⟨27,31,1,10,17⟩,
⟨27,33,1,20,25⟩,
⟨27,35,7,10,26⟩,
⟨27,37,7,11,25⟩,
⟨28,27,6,19,24⟩,
⟨28,29,6,13,16⟩,
⟨28,35,4,16,19⟩,
⟨29,27,0,10,14⟩,
⟨29,29,0,18,25⟩,
⟨29,35,5,10,25⟩,
⟨30,27,4,14,18⟩,
⟨30,31,5,13,14⟩,
⟨30,33,5,18,24⟩,
⟨31,27,7,20,24⟩,
⟨31,29,7,13,17⟩,
⟨31,35,4,17,20⟩,
⟨32,27,1,11,14⟩,
⟨32,29,1,18,26⟩,
⟨32,35,5,11,26⟩,
⟨33,27,0,10,17⟩,
⟨33,29,0,20,25⟩,
⟨33,35,7,10,25⟩,
⟨34,27,0,12,23⟩,
⟨34,31,3,10,22⟩,
⟨34,33,2,9,25⟩,
⟨35,27,1,12,23⟩,
⟨35,31,3,11,22⟩,
⟨35,33,2,9,26⟩,
⟨36,27,1,11,17⟩,
⟨36,29,1,20,26⟩,
⟨36,35,7,11,26⟩]
private def selectors : Fin 250 → Nat := ![
31807314060206114719588390147033298183108928182842756880614009418327822702616,37688808672679381746519565822329166355359835035611572264664753529500233344097,68503472334741620985627802778203438840521143214738225285277093401254661850707,29061543884246995635563573915924863723855801362080054015302429578028939415812,52286422642727867843667165871582338861199515066833914516919106434074902216768,31807314060206114718705672715993168562704562833853354106711897232083203857433,52719376649788834538977269989004466314389460348875596397277398611067203974241,13168512109341841832484543393144899236166766516429039228197911144200342472304,40411941972042006330192289446784843423706045295866701255311296805053212201220,32239775836045355924451950037540382559443167945033820170169238295616747425089,7265385991361016183439748079773145782970136838195466036384887961677509368857,44500004109725974029376140858663959051589652338328572560253212375700986662928,38031447458573850575377520468288996904868580695071636903242153311646928733794,13622598733801905345426492762288015309762663019828042806502226013053097628756,21796157974071878723973584219834805106427203568641260545677676186980877540894,49389652884057970944226409390958067478114309806670612000971542654750142905918,3632693009319069346854167932770784458910987790722511407512512591274821618050,33508318702088597103452309051276068837888541639672058673545069610979566159368,61574835812669433234264845962031959153047516878670491846908429130658327710282,9081732489201252552981192991264458844817849473930248164877079148683541842056,49389652884057970944226409391170128500001345992114259064943909112784603013973,28690755107801935344621753328801072858271542743375020879602567423553332119938,54767023856305540921478116465454256520329821745142962411912266201932696520267,61574835812669433234264845962031959153047516878670491846908429130659119331705,59485347804222872573320763476772251768583882221930961824766289085977221105800,18158046335375630378450569517204041096064075146740567652300024039595034427970,16347118487857250087766614674972886721037376342501469008040357214774472189085,68552945505214595332377715986972018913709616762868275484128999631099674363428,4540866244600635117308356078609882272558143807882115926115291939405603223342,66326052818147382765454728861297343639376113495191937613108243824259157658122,18158046335375630378327969874192678105676463870643058258424722670214256152387,64395055169516774612671782443824114833939621230863995479690012049442209764253,35418756703866131586548950157561851516690890149579670773730304936742970852976,24064824249318587723166885701226535960380361415760526806058466580882357368622,18617551602862603970039438253430374721350193409905672592885798156525210375947,18158046327161187701046113215459488668069628584641083344657184688968942047043,68918183667084818805408149513401937618672440693371798582121695844748315997750,210839525463761144159055431111591462512,61755778896624317766709359265183122348688369572889550195595171412625026187264,19071638227322667481529325185293824253817312131102829166630850110733167331464,53901833927087876102665753565976882204988527844862882628873335780928683742977,68779180711969366183112600401385451997802764599044996881237953380615410120506,50403613886161820560927016692355643327792731931783659283560618450925096666736,61755778896624317766709359265183122348688369572889550195595171412626895761263,54490394935216706614852063805233456339463323581564717748280864177609970780296,53901833927087876102665753565976882204988528108538849751492371468273838958081,68779201417208406554803962705653038828879121952371913392397618868188081518394,6357212742440889160509779569104434152367896744586994158205951730914393720432,61755778896624317766709359265183122348688369572889550195595171412625261989390,26791110843143747170155416902880717855944984303850030961815580036396246075528,31807314060206115026234617892134195185180734927511023285989232810777883711512,37688808672679381746520719701324640798700471978768921526121011317119600398689,51311788128086782732295828366547427994980975929793547902642018985851233636947,29061543965444006640439155764551278597954335238744936448086425563386568839428,52270521017143914380555935823242556263923071919655770614803349194462496768064,31807314060206115026234617892912669598752524951714907489800914904496805256217,51839486811529199142845941712629967336848010311388887417589096510442845664353,13168512109341841832484543393144899236193351076354046274467019943297068176033,40411942296830050349694616841290505707693330618854123678201656652938312749316,32239775836045355924451954544880208631487467308089300181825715882734700940609,7265385991361016183439748079773145782970198942933672474561225685171598728217,44500004109725974029377294737659433494930289281485921821709470163320351756304,38031447458573869934253511544658723235247964496727723526161141963434499379810,13622598733801905345426492762288015309762663019828042806502226013053097628756,21796157974071878723973588727174631178471502931696740557334153763103714778654,49389652884057970944226409390958067478114309806670612010453313223824928292414,3632693009319069346855318070322067422594051659120564148035963249364596754818,33508318702088616462328300127645795168267925441328145296464058251728902424584,62931774682154172860783325902652478249928186683712665935294882155675488242250,9081732489201252552981197498604284916862148836985728176533556724806379080586,49389652884057970944226409391170128500001345992114259121834532527233315332949,28690755107801935344622903466352355734500709084144732109975431324488065943938,54767023856305560280354107541823982850709205546799049034831254853720267166283,62931774682154172860783325902652478249928186683712665935294882155676279863673,59485347804222872573320767984112077840628181584986441836422766662100058344330,18158046335375630685096797262304938098135881891408834057675679784206392771138,16347118487857250087767768553968361164378013285658818326275693261271839117725,51311788556267969651449907891477120731930034524019045992583709927654191927844,4540866244600635117308356078609947519660306696306854248040470446301667997486,65387857024749507907457582658920179518199107698989001696814280237253539793418,18158046335375630685096797262843389591079840904189819818499264768500771475267,51730295409185315738219859837494349355828853600262441771931733018698757018013,35418756703866131586843193791141132058069360301879497224244825509384430949025,24064824249318587723166885701226535960380361415760526806058466580882357368622,18617551602862603970039442750539689332078172345535358775528294606051636090635,18158046327161187701046113215459488668069628584641083344658049393291536715587,51730295420920696047222985305170300740043314287723126675750046765071075784246,210839525463779216655585386459640763038,63118039013590619245596338826786003235452438376131273405490118882066207604736,19071638227322667481529329692633650325861611494158309178287327697851120847755,53901833927087876202756102330929576016509853786913968794518029353788904534273,51591161332624654404215474932792432118051749840094553723619670987390437521210,57727429634204336136855004772221458448848529656115611830474422096418760168080,63118039013590619245596338826786003235452438376131273405490118882068346666879,54490394935229052720581707994475897974911704873643819428489731625616005106571,53901833927087876202756102331009815322089044529320745239366669716979929032961,51591333876283324168310160801688989043688061117818857983283550050496032503610,6357212742440889160509779569104434152367896744587030336255793181294370886305,63118039013590619245596338826786003235452438376131273405490118882066443406862,26791110843143747170155421410220543927989283666905510973472057623514199591819,31807314060206115090329711393183041076413652121650466855056698512850411853848,36780649281383292201123078085068946293264443291752658037607479427937874978913,1025242456788751591033717334078803355624754808092379919853004078382943711825,14530772848823476615904919206253924555872916689434709857118577229607808926210,19979624050691086536936904912690472253233053580805772796929909424842931707936,31807314060206115032560759484702494671737631943179919897295920828928937826841,36780649278423029501812978038992318643464833005730742780634335748151337710689,956065197593649346404791063608147493871211903659897267659688360777998283345,14530773525465234987159027795331635209384603881525206698123204549702941016578,19979624050691086536936904912690472249816885708677721003683672471727273812000,7265385991361016183439748078896256873450097422914193146058652523192978643481,36780649283709212893436329721386957935245779754600206225383454029231292420112,941793441701902105409769711768062842846728790026524761494381715853174518353,13622598733801905345426492762288015309762663019828042806502226013051716502018,19979811476233276572612858050158589829823239673126400477911198585817158000158,49389652884057970944226409390614184739919115997209929677078400467764843780634,3632693009319069346855509761379870771350006365732907664639838177539648719234,941793441701885973013110481459957567482536309208670030680026678465070106632,14530766243546979241172748317818230926968861241019638969327687762655714607618,9081732489201252552981198249827589262202865397494974845142969654164493246496,49389652884057970944226409390614184739919115997687155676004161392635880806938,28639385301902986509750658985219702321275989227887009070792886639606881388930,941793441701905331889101557829683897909959974430037642458993320678649896779,14530766243546979241172748317818230926968861241019638969327687762655714607618,19979811476233276572612858801381849408656721653438334108735149858176376053792,18158046335375630749191890763113066421081307145966786579876304567103695493658,16347118487857250087776038019729993824111722752058614169916015809597838960797,1025242453827167650373736510330417042737143865800880190460252240098307089444,4540866244600635117308356078609949261906025331511787180522135434248975417858,19979811476240316568184651497910172008545665913445024300142442949132715428362,18158046335375630767508277467542170056180281239784274544476042313387348728346,36781002394095405925615868153457384404247671584348550513279171504592412119965,1025242453827167650177574087944230015188774490415831254353147010246341964369,14530772551101143278895876257344639831440756834931271329916621105697401209346,18617551602861365001926975876423413236336968179268881394738809877859360118539,18158046327161187701046113214937936508066924309336787968688145879529458113050,36781002405830786234627166930300549661516188076562105987320810475224999278134,58715388802037001891488151550255313489,14530773877283278383019981305280274370285456393729224608923022248316980166656,19071638227321015524012970685262688918426602015788803347465766479428655456288,53901833927087876203099381331447352055120780407412382744267022779871516367361,36664402519357015782385630964582062127094456985606046478532027602447210346298,1025242187179015110305596623677714529883913496726316816407163012059694772817,14530773877283278383019981305280274370285456393729224608923022248317013852674,19979811476240316568184757437779357213705155087716067879563279739904947068960,53901833927087876203099381331447352055120780407412382744267022779871516367361,36664402519357015782385630964582062127094456985606046478532027602447210346298,929458559441692500029889646822188471644448723636071843651059733961278370385,14530773877283278383019981305280274370285456393729224608923022248317013852674,19979811476240316568184757437779357206189699553335142253828405294240350543904,20434119504227654102188481733805604399033475498781300662743506363487088023576,31331692933606754928683092304306214650403937842080839148858962916468419538221,75678147782496128874537404185449367746615372425567867140480637175403702866757,14984859446217868179171614098699146413447148833546981976464936067095200338180,52286422643117668867979135807285123405152556051260504872983560406000423084321,20434119504227654102188481734595496794159789366729190638389198438231986346777,31331692930646492229375684632161506882438724814578631391373995686185443077421,13168512109341841832484543390210433291387214567890912570628581693110082889541,14984860068728285880508668122027483830979838806966642536894914362819244527876,32239775836032140264345550195777709767892672994525742189211264623131118215457,7265385991361016101517416411742267113321943642148263517313724581082505616153,31331692935932675620996055475277056468090890934430845127557649908420242837520,38031447350312853457852714625209838719908436307563696510102030032371948479045,13622598733801905345426492762288015280753570470630604655606503976033133548628,21796157974071878667258142990417330734632077719705851777535148221888659856926,20434563186469808097581374934273868030033307755038337031084533158059202779931,3632693009319069346855509679216075685107210651943311340881050117035722606893,33508318702088619688807631904810263355734019719188560396823829493365565032456,14984845939188832481591125885977497776585641553811716842534173418574750304842,9081732489201252552981198249827589262202865397494974845142969653923035554081,20434563186469808097581374934485929051920343938970768967512027173338232855323,28618099992650124405222532662136259017998964643144931088957702089178401278253,54767022747893737252740029243770541869879839102626707022870983763985617264453,14984845939188832481591125885977497776585641553811716842534173418575541926265,59485347804222872000387191053488330205173088623771635956372218742932509892897,18158046335375629690584266393730923357529852269733739198070263615162043538203,16347118487857250087770845564559848570945398939485853318855735999194236529965,75678147779318983836868153808236072234993693749241007981134809807280515851300,4540866244600635117308356078607686395055036832199786567561118182626549905198,66329586512655205581257766395264106270872797402149674072160601040933429578250,18158046335375629690584266394349300721278220607605962594746934108424507169563,31331977028855400747543104313607600931181186735294419942566586354563726257453,35418756703866131586990315533101888501210235530822466885643568794806288411205,14984859148495534842162571149791387390638338988928624280114495838455881152302,18617551602861777991305972100964762506164222833699800963948466760879438108427,18158046327161187379658504363953733887143322935488847893845897676461499423515,31331977040590781056549018322126171111091984664862816760730521069253127122221,210839525463634851735416208612763396677,14984860068698761459928057592397280149921786641524590954130755068462777761792,19071638227321428513392062690775342306307504066908919810999384274599085285665,20430683131926162675769489333315008860797451885554746916148858398328243559169,31236565515401657635134907128198750878309954755756014586339782367757332196653,57585633247084587454310682848570603464824379388437916596759053362089857674309,14984860068698761459928057592397280149921786641524590954130755068464916823935,54490394935174169236091653638458970834895183821930219739849115783327283618081,20430683131926162675769489333315008860797451885554746916148858398328243559169,31236565515401657635134907128198750878309954755756014586339782367757332196653,6357212742440889160509779569104434152367896744586867839265260985621358079045,14984860068698761459928057592397280149921786641524590954130755068463013563918,26791110843135487388852230930972761902550079905177555134578321965755268800801,25428996156356146664937641974514658086160327145512229733095771282157927405592,37688808672679381746528893000450810341777951676879546039813507185592770246712,5596262888656739060150417170853683157111246451544364775142433173001882260307,29061543965444006640439155764549955087023852769899846559555043608216015211524,25882660095516589505507332881664417362426028949229501254632746954088719073344,25428996156356146664937641974514658086160697244279773782836976441190105357337,43591844713143701092356589904356273366208397919330410001432989316989742233656,5479193683426313230138032669911717855172265872043688444329893252942702077792,40411942729880775709031053367298055419676377716170686908722136450118160485380,25882660095498357023251469422084890751512365538939219556748238575264817368385,7265385991361016164534594617100290967431517145535357719377231536611214892057,43591844718429884483981768533949654965697920308508564853159008858663075975184,5464922360578709330250163087334975481840453879161331148858184177186309169760,13622598733801905345426492762288015284511318783901995967801271499895079701516,21796157974071878723973599995523882667240611070687266093813231196415637462558,25417071909144851970023452092259928272823021009793049869664710281155642801726,3632693009319069346855509795005835594161671849141719078860274231887934064952,5464922089926103609661534041915813540117331663727668963644422731236056238088,63384087584677533476937530243570702710260233506229370002017312614556757658636,9081732489201252552981198249827589262202865397494974845142969654263311076490,25417071909144851970023452092259928272823021012417792413372293336949894374229,28665991641909650801753779147736840864835413912147930748661118906970859178296,5464922658296617567128969034490055783955736490087204483219299514722233229131,67002590373343664583924123525092199830674920527030637628250362114804042959884,25882937594208733938964811766158918146930829552850138383862358675663610809738,18158046335375629753601444599599028834847173935783310134652903743398200099394,16347118487857250087776038019729993824208861722542597734334762331061031024696,5596262885478771270202507358363493790721204871071777032444324555557014086692,4540866244600635117308356078607932665230471954547379671607323366674899143692,25882923494208290245091807516366143164511079257832863386915270338423189801482,18158046335375629753601444599599028834847325102879702863470346539694754254659,43588664134686520747500313423819849445730967039010310358921720198172868360248,5566108697370549954350921035378421085164147529467232099069402021140612016736,24064824249318587723166885701226535960380361415760526805428817716499199036428,18617551602862603970039444621393606824084998590127235155429882396437356287755,18158046327161187442675682569667094493492219216233561665682550830179125382979,43588664146421901056514112271670862417620643430328838495186324667441389909558,76063075875532771300627724105732614752,68112992965257215295149285901814949981125950890118304005096701892713479405568,19071638227322667481529338707313302469950210220269269201600308869005923030678,25406124466342093010893233286310541423170110917796367547213850384039230282241,43449198774301213466444997232172917137811617448217859566763902470697847896120,5596261893755550281082089116576435189854065798066811318041096402807925671520,68112992965257215295149285901814949981125950890118304005096701892713681521676,25882937594265744436173130149015595668944163224010961912972455928376771450518,25406124466342093010893233286310541423170110917796367547213850384039230282241,43449198774301213466444997232172917137811617448217859566763902470697847896120,5452587045274356383763131248724059872180155228147482352642294531236112533088,68112992965257215295149285901814949981125950890118304005096701892713681521676,25882937594224446125983653062674832106881139320220976158835184808684470113942]
private def chosen (v0 : Fin 5) (v1 : Fin 4) (v2 : Fin 5) (v3 : Fin 4) (v4 : Fin 4) (v5 : Fin 5) : Rule :=
  let offset := (((((v0.val*4+v1.val)*5+v2.val)*4+v3.val)*4+v4.val)*5+v5.val)
  rules ⟨((selectors ⟨(offset/32)%250, by omega⟩ >>> (8*(offset%32)))%256)%175,by omega⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem hits : ∀ (v0 : Fin 5) (v1 : Fin 4) (v2 : Fin 5) (v3 : Fin 4) (v4 : Fin 4) (v5 : Fin 5),
    let r := chosen v0 v1 v2 v3 v4 v5
    let v := ChoiceRows v0 v1 v2 v3 v4 v5
    r.s ∈ v ∧ r.t ∈ v ∧ r.v ∈ v := by decide +kernel

private def recognizes (k : Rule) : Bool :=
  let f := action k.a
  decide (move f zeroWord=zeroWord) && decide (move f used1758=used1758) &&
  (templates k.j).all fun w => decide (board w=zeroWord ∨ board w=move f (board (raw k.s)) ∨
    board w=move f (board (raw k.t)) ∨ board w=move f (board (raw k.v)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem genuine : ∀ i : Fin 175, recognizes (rules i)=true := by decide +kernel

private theorem chosen_genuine (v0 : Fin 5) (v1 : Fin 4) (v2 : Fin 5) (v3 : Fin 4) (v4 : Fin 4) (v5 : Fin 5) : recognizes (chosen v0 v1 v2 v3 v4 v5)=true := genuine _

def NoTemplate (P : List Nat) := ∀ t : D, Branch zeroWord used1758 t →
    ¬ (∀ m ∈ P, t.eval (input (board m))=true)

private theorem hitE {e u:S} {t : D} (h : Branch e u t) : t.eval (input e)=true := by
  obtain ⟨i,_,hit⟩ := h.exceptional
  obtain ⟨p,n,tr,sp,sn⟩ := (trace_iff t _ _).mp hit
  rw [ordinary_eval]
  exact (trace_iff t _ _).mpr ⟨p,n,tr,sp.trans (Finset.erase_subset _ _),sn⟩

theorem templates_suffice (blocked : ∀ j, NoTemplate (templates j)) :
    LocalCase zeroWord used1758 15 := by
  classical
  intro t ht
  by_contra no
  obtain ⟨v0,v1,v2,v3,v4,v5,took⟩ := six_escape t ht no
  let r := chosen v0 v1 v2 v3 v4 v5
  let f := action r.a
  have ⟨sa,sb,sc⟩ := hits v0 v1 v2 v3 v4 v5
  have valid := chosen_genuine v0 v1 v2 v3 v4 v5
  change recognizes r=true at valid
  simp only [recognizes,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨ez,uh⟩,entries⟩ := valid
  have transported := branch_map f (fun w hw => (action_word r.a w hw).1) ht
  change Branch (move (action r.a) zeroWord) (move (action r.a) used1758) (dmMap f t) at transported
  rw [ez,uh] at transported
  apply blocked r.j _ transported
  intro m hm
  rcases entries m hm with a|b|c|d
  · rw [a]
    exact hitE transported
  · rw [b]
    exact (dm_eval f t _).trans (took _ sa)
  · rw [c]
    exact (dm_eval f t _).trans (took _ sb)
  · rw [d]
    exact (dm_eval f t _).trans (took _ sc)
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
def atoms : List Atom := [(1,true), (1,false), (2,true), (2,false), (3,true), (4,true), (4,false), (5,false), (6,true), (7,true), (7,false), (8,false), (9,true), (10,true), (10,false), (11,false)]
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
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private theorem grid0 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=3 ∨ v0_0=4 ∨ v0_0=6 ∨ v0_0=8 ∨ v0_0=10)
    (hit0_1 : v0_1=1 ∨ v0_1=4 ∨ v0_1=10 ∨ v0_1=14)
    (hit0_2 : v0_2=10 ∨ v0_2=14)
    (hit1_0 : v1_0=0)
    (hit1_1 : v1_1=2 ∨ v1_1=5 ∨ v1_1=14)
    (hit1_2 : v1_2=0 ∨ v1_2=2 ∨ v1_2=5 ∨ v1_2=14)
    (hit2_0 : v2_0=4)
    (hit2_1 : v2_1=1 ∨ v2_1=2 ∨ v2_1=4 ∨ v2_1=5 ∨ v2_1=14)
    (hit2_2 : v2_2=2 ∨ v2_2=5 ∨ v2_2=14)
    (hit3_0 : v3_0=0 ∨ v3_0=3 ∨ v3_0=4 ∨ v3_0=6 ∨ v3_0=8 ∨ v3_0=13)
    (hit3_1 : v3_1=4)
    (hit3_2 : v3_2=0)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_0_2_1 : v0_0=v2_1 → v0_1=v0_0 ∧ v2_0=v0_0)
    (rel0_1_2_0 : v0_1=v2_0 → v0_0=v0_1 ∧ v2_1=v0_1)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force0 : Forced [(board 585), (board 662), (board 668), (board 1738)] [(board 661), (board 1731), (board 1736)] := by
  intro t nd allow hit miss
  exact grid0
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 1731))
    (cell t (board 585) (board 1736))
    (cell t (board 662) (board 661))
    (cell t (board 662) (board 1731))
    (cell t (board 662) (board 1736))
    (cell t (board 668) (board 661))
    (cell t (board 668) (board 1731))
    (cell t (board 668) (board 1736))
    (cell t (board 1738) (board 661))
    (cell t (board 1738) (board 1731))
    (cell t (board 1738) (board 1736))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 662) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 668) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=4 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1738) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1738) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 1738) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (linked t nd allow (board 585) (board 1731) (board 662) (board 1736))
    (linked t nd allow (board 585) (board 1736) (board 662) (board 1731))
    (linked t nd allow (board 585) (board 661) (board 668) (board 1731))
    (linked t nd allow (board 585) (board 1731) (board 668) (board 661))
    (linked t nd allow (board 585) (board 1731) (board 668) (board 1736))
    (linked t nd allow (board 585) (board 1736) (board 668) (board 1731))
    (linked t nd allow (board 585) (board 661) (board 1738) (board 1731))
    (linked t nd allow (board 585) (board 1731) (board 1738) (board 661))
    (linked t nd allow (board 662) (board 1731) (board 668) (board 1736))
    (linked t nd allow (board 662) (board 1736) (board 668) (board 1731))
    (linked t nd allow (board 662) (board 661) (board 1738) (board 1736))
    (linked t nd allow (board 662) (board 1736) (board 1738) (board 661))
    (linked t nd allow (board 668) (board 661) (board 1738) (board 1731))
    (linked t nd allow (board 668) (board 1731) (board 1738) (board 661))

private theorem grid1 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 : BitVec 4)
    (hit0_0 : v0_0=3 ∨ v0_0=6 ∨ v0_0=12)
    (hit0_1 : v0_1=3 ∨ v0_1=6 ∨ v0_1=8)
    (hit0_2 : v0_2=6)
    (hit0_3 : v0_3=1 ∨ v0_3=4 ∨ v0_3=6 ∨ v0_3=8 ∨ v0_3=10 ∨ v0_3=12 ∨ v0_3=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=8)
    (hit1_2 : v1_2=2)
    (hit1_3 : v1_3=1 ∨ v1_3=2 ∨ v1_3=4 ∨ v1_3=8 ∨ v1_3=10 ∨ v1_3=12 ∨ v1_3=14)
    (hit2_0 : v2_0=0 ∨ v2_0=3 ∨ v2_0=9 ∨ v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=3 ∨ v2_1=8 ∨ v2_1=9 ∨ v2_1=13)
    (hit2_2 : v2_2=0 ∨ v2_2=9 ∨ v2_2=13)
    (hit2_3 : v2_3=8)
    (hit3_0 : v3_0=0 ∨ v3_0=9 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=0 ∨ v3_1=9 ∨ v3_1=13)
    (hit3_2 : v3_2=0 ∨ v3_2=2 ∨ v3_2=9 ∨ v3_2=13)
    (hit3_3 : v3_3=2 ∨ v3_3=12)
    (rel0_0_1_3 : v0_0=v1_3 → v0_3=v0_0 ∧ v1_0=v0_0)
    (rel0_3_1_0 : v0_3=v1_0 → v0_0=v0_3 ∧ v1_3=v0_3)
    (rel0_1_1_3 : v0_1=v1_3 → v0_3=v0_1 ∧ v1_1=v0_1)
    (rel0_3_1_1 : v0_3=v1_1 → v0_1=v0_3 ∧ v1_3=v0_3)
    (rel0_0_2_1 : v0_0=v2_1 → v0_1=v0_0 ∧ v2_0=v0_0)
    (rel0_1_2_0 : v0_1=v2_0 → v0_0=v0_1 ∧ v2_1=v0_1)
    (rel0_1_2_3 : v0_1=v2_3 → v0_3=v0_1 ∧ v2_1=v0_1)
    (rel0_3_2_1 : v0_3=v2_1 → v0_1=v0_3 ∧ v2_3=v0_3)
    (rel0_0_3_3 : v0_0=v3_3 → v0_3=v0_0 ∧ v3_0=v0_0)
    (rel0_3_3_0 : v0_3=v3_0 → v0_0=v0_3 ∧ v3_3=v0_3)
    (rel1_1_2_3 : v1_1=v2_3 → v1_3=v1_1 ∧ v2_1=v1_1)
    (rel1_3_2_1 : v1_3=v2_1 → v1_1=v1_3 ∧ v2_3=v1_3)
    (rel1_0_3_3 : v1_0=v3_3 → v1_3=v1_0 ∧ v3_0=v1_0)
    (rel1_3_3_0 : v1_3=v3_0 → v1_0=v1_3 ∧ v3_3=v1_3)
    (rel1_2_3_3 : v1_2=v3_3 → v1_3=v1_2 ∧ v3_2=v1_2)
    (rel1_3_3_2 : v1_3=v3_2 → v1_2=v1_3 ∧ v3_3=v1_3)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_0_3_2 : v2_0=v3_2 → v2_2=v2_0 ∧ v3_0=v2_0)
    (rel2_2_3_0 : v2_2=v3_0 → v2_0=v2_2 ∧ v3_2=v2_2)
    (rel2_1_3_2 : v2_1=v3_2 → v2_2=v2_1 ∧ v3_1=v2_1)
    (rel2_2_3_1 : v2_2=v3_1 → v2_1=v2_2 ∧ v3_2=v2_2) : False := by
  bv_decide
theorem force1 : Forced [(board 585), (board 604), (board 1234), (board 1686)] [(board 93), (board 541), (board 600), (board 1170)] := by
  intro t nd allow hit miss
  exact grid1
    (cell t (board 585) (board 93))
    (cell t (board 585) (board 541))
    (cell t (board 585) (board 600))
    (cell t (board 585) (board 1170))
    (cell t (board 604) (board 93))
    (cell t (board 604) (board 541))
    (cell t (board 604) (board 600))
    (cell t (board 604) (board 1170))
    (cell t (board 1234) (board 93))
    (cell t (board 1234) (board 541))
    (cell t (board 1234) (board 600))
    (cell t (board 1234) (board 1170))
    (cell t (board 1686) (board 93))
    (cell t (board 1686) (board 541))
    (cell t (board 1686) (board 600))
    (cell t (board 1686) (board 1170))
    (makes t allow (board 585) (board 93) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 541) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 600) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6) (by decide +kernel))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 604) (board 93) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 604) (board 541) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 604) (board 600) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2) (by decide +kernel))
    (makes t allow (board 604) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=4 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1234) (board 93) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 541) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=8 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 600) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1686) (board 93) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1686) (board 541) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1686) (board 600) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1686) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=12) (by decide +kernel))
    (linked t nd allow (board 585) (board 93) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 93))
    (linked t nd allow (board 585) (board 541) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 541))
    (linked t nd allow (board 585) (board 93) (board 1234) (board 541))
    (linked t nd allow (board 585) (board 541) (board 1234) (board 93))
    (linked t nd allow (board 585) (board 541) (board 1234) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1234) (board 541))
    (linked t nd allow (board 585) (board 93) (board 1686) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1686) (board 93))
    (linked t nd allow (board 604) (board 541) (board 1234) (board 1170))
    (linked t nd allow (board 604) (board 1170) (board 1234) (board 541))
    (linked t nd allow (board 604) (board 93) (board 1686) (board 1170))
    (linked t nd allow (board 604) (board 1170) (board 1686) (board 93))
    (linked t nd allow (board 604) (board 600) (board 1686) (board 1170))
    (linked t nd allow (board 604) (board 1170) (board 1686) (board 600))
    (linked t nd allow (board 1234) (board 93) (board 1686) (board 541))
    (linked t nd allow (board 1234) (board 541) (board 1686) (board 93))
    (linked t nd allow (board 1234) (board 93) (board 1686) (board 600))
    (linked t nd allow (board 1234) (board 600) (board 1686) (board 93))
    (linked t nd allow (board 1234) (board 541) (board 1686) (board 600))
    (linked t nd allow (board 1234) (board 600) (board 1686) (board 541))

private theorem grid2 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=6)
    (hit0_1 : v0_1=3 ∨ v0_1=4 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=10)
    (hit0_2 : v0_2=1 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=14)
    (hit0_3 : v0_3=6 ∨ v0_3=14)
    (hit1_0 : v1_0=2 ∨ v1_0=9)
    (hit1_1 : v1_1=0)
    (hit1_2 : v1_2=2 ∨ v1_2=9 ∨ v1_2=14)
    (hit1_3 : v1_3=0 ∨ v1_3=2 ∨ v1_3=9 ∨ v1_3=14)
    (hit2_0 : v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=3 ∨ v2_1=4 ∨ v2_1=8 ∨ v2_1=10 ∨ v2_1=13)
    (hit2_2 : v2_2=8)
    (hit2_3 : v2_3=0)
    (hit3_0 : v3_0=1 ∨ v3_0=2 ∨ v3_0=9 ∨ v3_0=13)
    (hit3_1 : v3_1=8 ∨ v3_1=13)
    (hit3_2 : v3_2=1 ∨ v3_2=2 ∨ v3_2=8 ∨ v3_2=9)
    (hit3_3 : v3_3=2 ∨ v3_3=9)
    (rel0_2_1_3 : v0_2=v1_3 → v0_3=v0_2 ∧ v1_2=v0_2)
    (rel0_3_1_2 : v0_3=v1_2 → v0_2=v0_3 ∧ v1_3=v0_3)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel0_1_3_2 : v0_1=v3_2 → v0_2=v0_1 ∧ v3_1=v0_1)
    (rel0_2_3_1 : v0_2=v3_1 → v0_1=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_3 : v1_1=v2_3 → v1_3=v1_1 ∧ v2_1=v1_1)
    (rel1_3_2_1 : v1_3=v2_1 → v1_1=v1_3 ∧ v2_3=v1_3)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel1_0_3_3 : v1_0=v3_3 → v1_3=v1_0 ∧ v3_0=v1_0)
    (rel1_3_3_0 : v1_3=v3_0 → v1_0=v1_3 ∧ v3_3=v1_3)
    (rel1_2_3_3 : v1_2=v3_3 → v1_3=v1_2 ∧ v3_2=v1_2)
    (rel1_3_3_2 : v1_3=v3_2 → v1_2=v1_3 ∧ v3_3=v1_3)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_1_3_2 : v2_1=v3_2 → v2_2=v2_1 ∧ v3_1=v2_1)
    (rel2_2_3_1 : v2_2=v3_1 → v2_1=v2_2 ∧ v3_2=v2_2) : False := by
  bv_decide
theorem force2 : Forced [(board 585), (board 662), (board 1626), (board 1748)] [(board 602), (board 661), (board 1563), (board 1624)] := by
  intro t nd allow hit miss
  exact grid2
    (cell t (board 585) (board 602))
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 1563))
    (cell t (board 585) (board 1624))
    (cell t (board 662) (board 602))
    (cell t (board 662) (board 661))
    (cell t (board 662) (board 1563))
    (cell t (board 662) (board 1624))
    (cell t (board 1626) (board 602))
    (cell t (board 1626) (board 661))
    (cell t (board 1626) (board 1563))
    (cell t (board 1626) (board 1624))
    (cell t (board 1748) (board 602))
    (cell t (board 1748) (board 661))
    (cell t (board 1748) (board 1563))
    (cell t (board 1748) (board 1624))
    (makes t allow (board 585) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6) (by decide +kernel))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6 ∨ k=8 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1624) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=9) (by decide +kernel))
    (makes t allow (board 662) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 662) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 1624) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1626) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=4 ∨ k=8 ∨ k=10 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1626) (board 1624) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 1748) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1748) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1748) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=8 ∨ k=9) (by decide +kernel))
    (makes t allow (board 1748) (board 1624) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=9) (by decide +kernel))
    (linked t nd allow (board 585) (board 1563) (board 662) (board 1624))
    (linked t nd allow (board 585) (board 1624) (board 662) (board 1563))
    (linked t nd allow (board 585) (board 661) (board 1626) (board 1563))
    (linked t nd allow (board 585) (board 1563) (board 1626) (board 661))
    (linked t nd allow (board 585) (board 602) (board 1748) (board 1563))
    (linked t nd allow (board 585) (board 1563) (board 1748) (board 602))
    (linked t nd allow (board 585) (board 661) (board 1748) (board 1563))
    (linked t nd allow (board 585) (board 1563) (board 1748) (board 661))
    (linked t nd allow (board 662) (board 661) (board 1626) (board 1624))
    (linked t nd allow (board 662) (board 1624) (board 1626) (board 661))
    (linked t nd allow (board 662) (board 602) (board 1748) (board 1563))
    (linked t nd allow (board 662) (board 1563) (board 1748) (board 602))
    (linked t nd allow (board 662) (board 602) (board 1748) (board 1624))
    (linked t nd allow (board 662) (board 1624) (board 1748) (board 602))
    (linked t nd allow (board 662) (board 1563) (board 1748) (board 1624))
    (linked t nd allow (board 662) (board 1624) (board 1748) (board 1563))
    (linked t nd allow (board 1626) (board 602) (board 1748) (board 661))
    (linked t nd allow (board 1626) (board 661) (board 1748) (board 602))
    (linked t nd allow (board 1626) (board 661) (board 1748) (board 1563))
    (linked t nd allow (board 1626) (board 1563) (board 1748) (board 661))

private theorem grid3 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=3 ∨ v0_0=6 ∨ v0_0=12)
    (hit0_1 : v0_1=1 ∨ v0_1=3 ∨ v0_1=6 ∨ v0_1=8)
    (hit0_2 : v0_2=1 ∨ v0_2=6)
    (hit0_3 : v0_3=1 ∨ v0_3=4 ∨ v0_3=6 ∨ v0_3=8 ∨ v0_3=10 ∨ v0_3=12 ∨ v0_3=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=8)
    (hit1_2 : v1_2=2)
    (hit1_3 : v1_3=2 ∨ v1_3=4 ∨ v1_3=8 ∨ v1_3=10 ∨ v1_3=12 ∨ v1_3=14)
    (hit2_0 : v2_0=3 ∨ v2_0=9 ∨ v2_0=13)
    (hit2_1 : v2_1=3 ∨ v2_1=8 ∨ v2_1=9 ∨ v2_1=13)
    (hit2_2 : v2_2=9 ∨ v2_2=13)
    (hit2_3 : v2_3=8)
    (hit3_0 : v3_0=9 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=9 ∨ v3_1=13)
    (hit3_2 : v3_2=2 ∨ v3_2=9 ∨ v3_2=13)
    (hit3_3 : v3_3=2 ∨ v3_3=12)
    (rel0_0_1_3 : v0_0=v1_3 → v0_3=v0_0 ∧ v1_0=v0_0)
    (rel0_3_1_0 : v0_3=v1_0 → v0_0=v0_3 ∧ v1_3=v0_3)
    (rel0_1_1_3 : v0_1=v1_3 → v0_3=v0_1 ∧ v1_1=v0_1)
    (rel0_3_1_1 : v0_3=v1_1 → v0_1=v0_3 ∧ v1_3=v0_3)
    (rel0_0_2_1 : v0_0=v2_1 → v0_1=v0_0 ∧ v2_0=v0_0)
    (rel0_1_2_0 : v0_1=v2_0 → v0_0=v0_1 ∧ v2_1=v0_1)
    (rel0_1_2_3 : v0_1=v2_3 → v0_3=v0_1 ∧ v2_1=v0_1)
    (rel0_3_2_1 : v0_3=v2_1 → v0_1=v0_3 ∧ v2_3=v0_3)
    (rel0_0_3_3 : v0_0=v3_3 → v0_3=v0_0 ∧ v3_0=v0_0)
    (rel0_3_3_0 : v0_3=v3_0 → v0_0=v0_3 ∧ v3_3=v0_3)
    (rel1_1_2_3 : v1_1=v2_3 → v1_3=v1_1 ∧ v2_1=v1_1)
    (rel1_3_2_1 : v1_3=v2_1 → v1_1=v1_3 ∧ v2_3=v1_3)
    (rel1_0_3_3 : v1_0=v3_3 → v1_3=v1_0 ∧ v3_0=v1_0)
    (rel1_3_3_0 : v1_3=v3_0 → v1_0=v1_3 ∧ v3_3=v1_3)
    (rel1_2_3_3 : v1_2=v3_3 → v1_3=v1_2 ∧ v3_2=v1_2)
    (rel1_3_3_2 : v1_3=v3_2 → v1_2=v1_3 ∧ v3_3=v1_3)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_0_3_2 : v2_0=v3_2 → v2_2=v2_0 ∧ v3_0=v2_0)
    (rel2_2_3_0 : v2_2=v3_0 → v2_0=v2_2 ∧ v3_2=v2_2)
    (rel2_1_3_2 : v2_1=v3_2 → v2_2=v2_1 ∧ v3_1=v2_1)
    (rel2_2_3_1 : v2_2=v3_1 → v2_1=v2_2 ∧ v3_2=v2_2) : False := by
  bv_decide
theorem force3 : Forced [(board 585), (board 606), (board 1234), (board 1686)] [(board 95), (board 543), (board 602), (board 1170)] := by
  intro t nd allow hit miss
  exact grid3
    (cell t (board 585) (board 95))
    (cell t (board 585) (board 543))
    (cell t (board 585) (board 602))
    (cell t (board 585) (board 1170))
    (cell t (board 606) (board 95))
    (cell t (board 606) (board 543))
    (cell t (board 606) (board 602))
    (cell t (board 606) (board 1170))
    (cell t (board 1234) (board 95))
    (cell t (board 1234) (board 543))
    (cell t (board 1234) (board 602))
    (cell t (board 1234) (board 1170))
    (cell t (board 1686) (board 95))
    (cell t (board 1686) (board 543))
    (cell t (board 1686) (board 602))
    (cell t (board 1686) (board 1170))
    (makes t allow (board 585) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6) (by decide +kernel))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 606) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 606) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 606) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2) (by decide +kernel))
    (makes t allow (board 606) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=4 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1234) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=8 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1686) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1686) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1686) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1686) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=12) (by decide +kernel))
    (linked t nd allow (board 585) (board 95) (board 606) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 606) (board 95))
    (linked t nd allow (board 585) (board 543) (board 606) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 606) (board 543))
    (linked t nd allow (board 585) (board 95) (board 1234) (board 543))
    (linked t nd allow (board 585) (board 543) (board 1234) (board 95))
    (linked t nd allow (board 585) (board 543) (board 1234) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1234) (board 543))
    (linked t nd allow (board 585) (board 95) (board 1686) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1686) (board 95))
    (linked t nd allow (board 606) (board 543) (board 1234) (board 1170))
    (linked t nd allow (board 606) (board 1170) (board 1234) (board 543))
    (linked t nd allow (board 606) (board 95) (board 1686) (board 1170))
    (linked t nd allow (board 606) (board 1170) (board 1686) (board 95))
    (linked t nd allow (board 606) (board 602) (board 1686) (board 1170))
    (linked t nd allow (board 606) (board 1170) (board 1686) (board 602))
    (linked t nd allow (board 1234) (board 95) (board 1686) (board 543))
    (linked t nd allow (board 1234) (board 543) (board 1686) (board 95))
    (linked t nd allow (board 1234) (board 95) (board 1686) (board 602))
    (linked t nd allow (board 1234) (board 602) (board 1686) (board 95))
    (linked t nd allow (board 1234) (board 543) (board 1686) (board 602))
    (linked t nd allow (board 1234) (board 602) (board 1686) (board 543))

private theorem grid4 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=3 ∨ v0_0=4 ∨ v0_0=6 ∨ v0_0=8 ∨ v0_0=10)
    (hit0_1 : v0_1=3 ∨ v0_1=8 ∨ v0_1=10 ∨ v0_1=12 ∨ v0_1=14)
    (hit0_2 : v0_2=1 ∨ v0_2=3 ∨ v0_2=4 ∨ v0_2=10 ∨ v0_2=14)
    (hit1_0 : v1_0=0)
    (hit1_1 : v1_1=0 ∨ v1_1=5 ∨ v1_1=12 ∨ v1_1=14)
    (hit1_2 : v1_2=5 ∨ v1_2=14)
    (hit2_0 : v2_0=4)
    (hit2_1 : v2_1=5 ∨ v2_1=12 ∨ v2_1=14)
    (hit2_2 : v2_2=1 ∨ v2_2=4 ∨ v2_2=5 ∨ v2_2=14)
    (hit3_0 : v3_0=0 ∨ v3_0=4 ∨ v3_0=6 ∨ v3_0=13)
    (hit3_1 : v3_1=0)
    (hit3_2 : v3_2=4)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_0_2_2 : v0_0=v2_2 → v0_2=v0_0 ∧ v2_0=v0_0)
    (rel0_2_2_0 : v0_2=v2_0 → v0_0=v0_2 ∧ v2_2=v0_2)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_1 : v1_0=v3_1 → v1_1=v1_0 ∧ v3_0=v1_0)
    (rel1_1_3_0 : v1_1=v3_0 → v1_0=v1_1 ∧ v3_1=v1_1)
    (rel2_0_3_2 : v2_0=v3_2 → v2_2=v2_0 ∧ v3_0=v2_0)
    (rel2_2_3_0 : v2_2=v3_0 → v2_0=v2_2 ∧ v3_2=v2_2) : False := by
  bv_decide
theorem force4 : Forced [(board 585), (board 662), (board 668), (board 1166)] [(board 661), (board 1165), (board 1734)] := by
  intro t nd allow hit miss
  exact grid4
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 1165))
    (cell t (board 585) (board 1734))
    (cell t (board 662) (board 661))
    (cell t (board 662) (board 1165))
    (cell t (board 662) (board 1734))
    (cell t (board 668) (board 661))
    (cell t (board 668) (board 1165))
    (cell t (board 668) (board 1734))
    (cell t (board 1166) (board 661))
    (cell t (board 1166) (board 1165))
    (cell t (board 1166) (board 1734))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 662) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 668) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1166) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=4 ∨ k=6 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1166) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 1166) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (linked t nd allow (board 585) (board 1165) (board 662) (board 1734))
    (linked t nd allow (board 585) (board 1734) (board 662) (board 1165))
    (linked t nd allow (board 585) (board 661) (board 668) (board 1734))
    (linked t nd allow (board 585) (board 1734) (board 668) (board 661))
    (linked t nd allow (board 585) (board 1165) (board 668) (board 1734))
    (linked t nd allow (board 585) (board 1734) (board 668) (board 1165))
    (linked t nd allow (board 585) (board 661) (board 1166) (board 1734))
    (linked t nd allow (board 585) (board 1734) (board 1166) (board 661))
    (linked t nd allow (board 662) (board 1165) (board 668) (board 1734))
    (linked t nd allow (board 662) (board 1734) (board 668) (board 1165))
    (linked t nd allow (board 662) (board 661) (board 1166) (board 1165))
    (linked t nd allow (board 662) (board 1165) (board 1166) (board 661))
    (linked t nd allow (board 668) (board 661) (board 1166) (board 1734))
    (linked t nd allow (board 668) (board 1734) (board 1166) (board 661))

private theorem grid5 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=3 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=3 ∨ v0_1=4 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=10)
    (hit0_2 : v0_2=1 ∨ v0_2=4 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=4)
    (hit1_2 : v1_2=1 ∨ v1_2=2 ∨ v1_2=4 ∨ v1_2=12 ∨ v1_2=14)
    (hit2_0 : v2_0=0 ∨ v2_0=3 ∨ v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=3 ∨ v2_1=4 ∨ v2_1=13)
    (hit2_2 : v2_2=4)
    (hit3_0 : v3_0=0 ∨ v3_0=3 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=0 ∨ v3_1=3 ∨ v3_1=13)
    (hit3_2 : v3_2=12)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_0_2_1 : v0_0=v2_1 → v0_1=v0_0 ∧ v2_0=v0_0)
    (rel0_1_2_0 : v0_1=v2_0 → v0_0=v0_1 ∧ v2_1=v0_1)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force5 : Forced [(board 585), (board 668), (board 1178), (board 1682)] [(board 221), (board 661), (board 1170)] := by
  intro t nd allow hit miss
  exact grid5
    (cell t (board 585) (board 221))
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 1170))
    (cell t (board 668) (board 221))
    (cell t (board 668) (board 661))
    (cell t (board 668) (board 1170))
    (cell t (board 1178) (board 221))
    (cell t (board 1178) (board 661))
    (cell t (board 1178) (board 1170))
    (cell t (board 1682) (board 221))
    (cell t (board 1682) (board 661))
    (cell t (board 1682) (board 1170))
    (makes t allow (board 585) (board 221) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 221) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 668) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 668) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=4 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1178) (board 221) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1178) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=4 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1178) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 1682) (board 221) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1682) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1682) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (linked t nd allow (board 585) (board 221) (board 668) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 668) (board 221))
    (linked t nd allow (board 585) (board 661) (board 668) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 668) (board 661))
    (linked t nd allow (board 585) (board 221) (board 1178) (board 661))
    (linked t nd allow (board 585) (board 661) (board 1178) (board 221))
    (linked t nd allow (board 585) (board 661) (board 1178) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1178) (board 661))
    (linked t nd allow (board 585) (board 221) (board 1682) (board 661))
    (linked t nd allow (board 585) (board 661) (board 1682) (board 221))
    (linked t nd allow (board 585) (board 221) (board 1682) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1682) (board 221))
    (linked t nd allow (board 668) (board 661) (board 1178) (board 1170))
    (linked t nd allow (board 668) (board 1170) (board 1178) (board 661))
    (linked t nd allow (board 668) (board 221) (board 1682) (board 1170))
    (linked t nd allow (board 668) (board 1170) (board 1682) (board 221))
    (linked t nd allow (board 1178) (board 221) (board 1682) (board 661))
    (linked t nd allow (board 1178) (board 661) (board 1682) (board 221))

private theorem grid6 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=3 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=3 ∨ v0_1=4 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=10)
    (hit0_2 : v0_2=1 ∨ v0_2=3 ∨ v0_2=4 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=4)
    (hit1_2 : v1_2=1 ∨ v1_2=4 ∨ v1_2=12 ∨ v1_2=14)
    (hit2_0 : v2_0=0 ∨ v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=4 ∨ v2_1=13)
    (hit2_2 : v2_2=4)
    (hit3_0 : v3_0=0 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=0 ∨ v3_1=13)
    (hit3_2 : v3_2=12)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force6 : Forced [(board 585), (board 668), (board 1182), (board 1686)] [(board 221), (board 661), (board 1174)] := by
  intro t nd allow hit miss
  exact grid6
    (cell t (board 585) (board 221))
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 1174))
    (cell t (board 668) (board 221))
    (cell t (board 668) (board 661))
    (cell t (board 668) (board 1174))
    (cell t (board 1182) (board 221))
    (cell t (board 1182) (board 661))
    (cell t (board 1182) (board 1174))
    (cell t (board 1686) (board 221))
    (cell t (board 1686) (board 661))
    (cell t (board 1686) (board 1174))
    (makes t allow (board 585) (board 221) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1174) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 221) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 668) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 668) (board 1174) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1182) (board 221) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1182) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=4 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1182) (board 1174) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 1686) (board 221) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1686) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1686) (board 1174) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (linked t nd allow (board 585) (board 221) (board 668) (board 1174))
    (linked t nd allow (board 585) (board 1174) (board 668) (board 221))
    (linked t nd allow (board 585) (board 661) (board 668) (board 1174))
    (linked t nd allow (board 585) (board 1174) (board 668) (board 661))
    (linked t nd allow (board 585) (board 661) (board 1182) (board 1174))
    (linked t nd allow (board 585) (board 1174) (board 1182) (board 661))
    (linked t nd allow (board 585) (board 221) (board 1686) (board 1174))
    (linked t nd allow (board 585) (board 1174) (board 1686) (board 221))
    (linked t nd allow (board 668) (board 661) (board 1182) (board 1174))
    (linked t nd allow (board 668) (board 1174) (board 1182) (board 661))
    (linked t nd allow (board 668) (board 221) (board 1686) (board 1174))
    (linked t nd allow (board 668) (board 1174) (board 1686) (board 221))
    (linked t nd allow (board 1182) (board 221) (board 1686) (board 661))
    (linked t nd allow (board 1182) (board 661) (board 1686) (board 221))

private theorem grid7 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 : BitVec 4)
    (hit0_0 : v0_0=3 ∨ v0_0=4 ∨ v0_0=6 ∨ v0_0=8 ∨ v0_0=10)
    (hit0_1 : v0_1=1 ∨ v0_1=10)
    (hit0_2 : v0_2=1 ∨ v0_2=4 ∨ v0_2=10 ∨ v0_2=14)
    (hit0_3 : v0_3=10 ∨ v0_3=14)
    (hit1_0 : v1_0=4)
    (hit1_1 : v1_1=1 ∨ v1_1=2 ∨ v1_1=5)
    (hit1_2 : v1_2=1 ∨ v1_2=2 ∨ v1_2=4 ∨ v1_2=5 ∨ v1_2=14)
    (hit1_3 : v1_3=2 ∨ v1_3=5 ∨ v1_3=14)
    (hit2_0 : v2_0=0 ∨ v2_0=13)
    (hit2_1 : v2_1=2 ∨ v2_1=5 ∨ v2_1=13)
    (hit2_2 : v2_2=2 ∨ v2_2=5)
    (hit2_3 : v2_3=0 ∨ v2_3=2 ∨ v2_3=5)
    (hit3_0 : v3_0=0 ∨ v3_0=3 ∨ v3_0=4 ∨ v3_0=6 ∨ v3_0=8 ∨ v3_0=13)
    (hit3_1 : v3_1=13)
    (hit3_2 : v3_2=4)
    (hit3_3 : v3_3=0)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_2_1_3 : v0_2=v1_3 → v0_3=v0_2 ∧ v1_2=v0_2)
    (rel0_3_1_2 : v0_3=v1_2 → v0_2=v0_3 ∧ v1_3=v0_3)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_1_2_3 : v1_1=v2_3 → v1_3=v1_1 ∧ v2_1=v1_1)
    (rel1_3_2_1 : v1_3=v2_1 → v1_1=v1_3 ∧ v2_3=v1_3)
    (rel1_2_2_3 : v1_2=v2_3 → v1_3=v1_2 ∧ v2_2=v1_2)
    (rel1_3_2_2 : v1_3=v2_2 → v1_2=v1_3 ∧ v2_3=v1_3)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_0_3_3 : v2_0=v3_3 → v2_3=v2_0 ∧ v3_0=v2_0)
    (rel2_3_3_0 : v2_3=v3_0 → v2_0=v2_3 ∧ v3_3=v2_3) : False := by
  bv_decide
theorem force7 : Forced [(board 585), (board 668), (board 1686), (board 1738)] [(board 661), (board 714), (board 1731), (board 1736)] := by
  intro t nd allow hit miss
  exact grid7
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 714))
    (cell t (board 585) (board 1731))
    (cell t (board 585) (board 1736))
    (cell t (board 668) (board 661))
    (cell t (board 668) (board 714))
    (cell t (board 668) (board 1731))
    (cell t (board 668) (board 1736))
    (cell t (board 1686) (board 661))
    (cell t (board 1686) (board 714))
    (cell t (board 1686) (board 1731))
    (cell t (board 1686) (board 1736))
    (cell t (board 1738) (board 661))
    (cell t (board 1738) (board 714))
    (cell t (board 1738) (board 1731))
    (cell t (board 1738) (board 1736))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 714) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 668) (board 714) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=5) (by decide +kernel))
    (makes t allow (board 668) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=4 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1686) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1686) (board 714) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=5 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1686) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=5) (by decide +kernel))
    (makes t allow (board 1686) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=5) (by decide +kernel))
    (makes t allow (board 1738) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1738) (board 714) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1738) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 1738) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (linked t nd allow (board 585) (board 661) (board 668) (board 1731))
    (linked t nd allow (board 585) (board 1731) (board 668) (board 661))
    (linked t nd allow (board 585) (board 714) (board 668) (board 1731))
    (linked t nd allow (board 585) (board 1731) (board 668) (board 714))
    (linked t nd allow (board 585) (board 1731) (board 668) (board 1736))
    (linked t nd allow (board 585) (board 1736) (board 668) (board 1731))
    (linked t nd allow (board 585) (board 661) (board 1738) (board 1731))
    (linked t nd allow (board 585) (board 1731) (board 1738) (board 661))
    (linked t nd allow (board 668) (board 714) (board 1686) (board 1731))
    (linked t nd allow (board 668) (board 1731) (board 1686) (board 714))
    (linked t nd allow (board 668) (board 714) (board 1686) (board 1736))
    (linked t nd allow (board 668) (board 1736) (board 1686) (board 714))
    (linked t nd allow (board 668) (board 1731) (board 1686) (board 1736))
    (linked t nd allow (board 668) (board 1736) (board 1686) (board 1731))
    (linked t nd allow (board 668) (board 661) (board 1738) (board 1731))
    (linked t nd allow (board 668) (board 1731) (board 1738) (board 661))
    (linked t nd allow (board 1686) (board 661) (board 1738) (board 714))
    (linked t nd allow (board 1686) (board 714) (board 1738) (board 661))
    (linked t nd allow (board 1686) (board 661) (board 1738) (board 1736))
    (linked t nd allow (board 1686) (board 1736) (board 1738) (board 661))

private theorem grid8 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=3 ∨ v0_1=4 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=10)
    (hit0_2 : v0_2=1 ∨ v0_2=4 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit0_3 : v0_3=6 ∨ v0_3=10 ∨ v0_3=14)
    (hit1_0 : v1_0=1 ∨ v1_0=2 ∨ v1_0=12)
    (hit1_1 : v1_1=4)
    (hit1_2 : v1_2=1 ∨ v1_2=2 ∨ v1_2=4 ∨ v1_2=12 ∨ v1_2=14)
    (hit1_3 : v1_3=2 ∨ v1_3=14)
    (hit2_0 : v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=3 ∨ v2_1=4 ∨ v2_1=13)
    (hit2_2 : v2_2=4)
    (hit2_3 : v2_3=0)
    (hit3_0 : v3_0=2 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=0 ∨ v3_1=13)
    (hit3_2 : v3_2=2 ∨ v3_2=12)
    (hit3_3 : v3_3=0 ∨ v3_3=2)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_2_1_3 : v0_2=v1_3 → v0_3=v0_2 ∧ v1_2=v0_2)
    (rel0_3_1_2 : v0_3=v1_2 → v0_2=v0_3 ∧ v1_3=v0_3)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel1_0_3_3 : v1_0=v3_3 → v1_3=v1_0 ∧ v3_0=v1_0)
    (rel1_3_3_0 : v1_3=v3_0 → v1_0=v1_3 ∧ v3_3=v1_3)
    (rel1_2_3_3 : v1_2=v3_3 → v1_3=v1_2 ∧ v3_2=v1_2)
    (rel1_3_3_2 : v1_3=v3_2 → v1_2=v1_3 ∧ v3_3=v1_3)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_1_3_3 : v2_1=v3_3 → v2_3=v2_1 ∧ v3_1=v2_1)
    (rel2_3_3_1 : v2_3=v3_1 → v2_1=v2_3 ∧ v3_3=v2_3) : False := by
  bv_decide
theorem force8 : Forced [(board 585), (board 668), (board 1178), (board 1686)] [(board 219), (board 661), (board 1170), (board 1752)] := by
  intro t nd allow hit miss
  exact grid8
    (cell t (board 585) (board 219))
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 1170))
    (cell t (board 585) (board 1752))
    (cell t (board 668) (board 219))
    (cell t (board 668) (board 661))
    (cell t (board 668) (board 1170))
    (cell t (board 668) (board 1752))
    (cell t (board 1178) (board 219))
    (cell t (board 1178) (board 661))
    (cell t (board 1178) (board 1170))
    (cell t (board 1178) (board 1752))
    (cell t (board 1686) (board 219))
    (cell t (board 1686) (board 661))
    (cell t (board 1686) (board 1170))
    (cell t (board 1686) (board 1752))
    (makes t allow (board 585) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=12) (by decide +kernel))
    (makes t allow (board 668) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 668) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=4 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1178) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1178) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=4 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1178) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 1178) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 1686) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1686) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1686) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=12) (by decide +kernel))
    (makes t allow (board 1686) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2) (by decide +kernel))
    (linked t nd allow (board 585) (board 219) (board 668) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 668) (board 219))
    (linked t nd allow (board 585) (board 661) (board 668) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 668) (board 661))
    (linked t nd allow (board 585) (board 1170) (board 668) (board 1752))
    (linked t nd allow (board 585) (board 1752) (board 668) (board 1170))
    (linked t nd allow (board 585) (board 661) (board 1178) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1178) (board 661))
    (linked t nd allow (board 585) (board 219) (board 1686) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1686) (board 219))
    (linked t nd allow (board 668) (board 661) (board 1178) (board 1170))
    (linked t nd allow (board 668) (board 1170) (board 1178) (board 661))
    (linked t nd allow (board 668) (board 219) (board 1686) (board 1170))
    (linked t nd allow (board 668) (board 1170) (board 1686) (board 219))
    (linked t nd allow (board 668) (board 219) (board 1686) (board 1752))
    (linked t nd allow (board 668) (board 1752) (board 1686) (board 219))
    (linked t nd allow (board 668) (board 1170) (board 1686) (board 1752))
    (linked t nd allow (board 668) (board 1752) (board 1686) (board 1170))
    (linked t nd allow (board 1178) (board 219) (board 1686) (board 661))
    (linked t nd allow (board 1178) (board 661) (board 1686) (board 219))
    (linked t nd allow (board 1178) (board 661) (board 1686) (board 1752))
    (linked t nd allow (board 1178) (board 1752) (board 1686) (board 661))

private theorem grid9 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=6 ∨ v0_1=10)
    (hit0_2 : v0_2=3 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=0)
    (hit1_2 : v1_2=0 ∨ v1_2=3 ∨ v1_2=8 ∨ v1_2=12 ∨ v1_2=14)
    (hit2_0 : v2_0=2 ∨ v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=2 ∨ v2_1=13)
    (hit2_2 : v2_2=0)
    (hit3_0 : v3_0=1 ∨ v3_0=2 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=2 ∨ v3_1=13)
    (hit3_2 : v3_2=12)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force9 : Forced [(board 585), (board 730), (board 1182), (board 1692)] [(board 219), (board 728), (board 1180)] := by
  intro t nd allow hit miss
  exact grid9
    (cell t (board 585) (board 219))
    (cell t (board 585) (board 728))
    (cell t (board 585) (board 1180))
    (cell t (board 730) (board 219))
    (cell t (board 730) (board 728))
    (cell t (board 730) (board 1180))
    (cell t (board 1182) (board 219))
    (cell t (board 1182) (board 728))
    (cell t (board 1182) (board 1180))
    (cell t (board 1692) (board 219))
    (cell t (board 1692) (board 728))
    (cell t (board 1692) (board 1180))
    (makes t allow (board 585) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 730) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 730) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 730) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=8 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1182) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1182) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1182) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 1692) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1692) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1692) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (linked t nd allow (board 585) (board 219) (board 730) (board 1180))
    (linked t nd allow (board 585) (board 1180) (board 730) (board 219))
    (linked t nd allow (board 585) (board 219) (board 1692) (board 1180))
    (linked t nd allow (board 585) (board 1180) (board 1692) (board 219))
    (linked t nd allow (board 730) (board 728) (board 1182) (board 1180))
    (linked t nd allow (board 730) (board 1180) (board 1182) (board 728))
    (linked t nd allow (board 730) (board 219) (board 1692) (board 1180))
    (linked t nd allow (board 730) (board 1180) (board 1692) (board 219))
    (linked t nd allow (board 1182) (board 219) (board 1692) (board 728))
    (linked t nd allow (board 1182) (board 728) (board 1692) (board 219))

private theorem grid10 (v0_0 v0_1 v0_2 v0_3 v0_4 v0_5 v0_6 v0_7 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_7 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 v3_6 v3_7 : BitVec 4)
    (hit0_0 : v0_0=3 ∨ v0_0=6 ∨ v0_0=12)
    (hit0_1 : v0_1=1 ∨ v0_1=3 ∨ v0_1=4 ∨ v0_1=6 ∨ v0_1=8)
    (hit0_2 : v0_2=3 ∨ v0_2=6 ∨ v0_2=8)
    (hit0_3 : v0_3=6)
    (hit0_4 : v0_4=1 ∨ v0_4=3 ∨ v0_4=4 ∨ v0_4=10)
    (hit0_5 : v0_5=6 ∨ v0_5=10)
    (hit0_6 : v0_6=1 ∨ v0_6=4 ∨ v0_6=6 ∨ v0_6=8 ∨ v0_6=10 ∨ v0_6=12 ∨ v0_6=14)
    (hit0_7 : v0_7=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=1 ∨ v1_1=4 ∨ v1_1=8)
    (hit1_2 : v1_2=8)
    (hit1_3 : v1_3=2)
    (hit1_4 : v1_4=1 ∨ v1_4=4 ∨ v1_4=5 ∨ v1_4=10)
    (hit1_5 : v1_5=2 ∨ v1_5=10)
    (hit1_6 : v1_6=1 ∨ v1_6=2 ∨ v1_6=4 ∨ v1_6=8 ∨ v1_6=10 ∨ v1_6=12 ∨ v1_6=14)
    (hit1_7 : v1_7=2 ∨ v1_7=5 ∨ v1_7=14)
    (hit2_0 : v2_0=0 ∨ v2_0=9 ∨ v2_0=12)
    (hit2_1 : v2_1=9)
    (hit2_2 : v2_2=0 ∨ v2_2=9)
    (hit2_3 : v2_3=0 ∨ v2_3=2 ∨ v2_3=9)
    (hit2_4 : v2_4=5)
    (hit2_5 : v2_5=0 ∨ v2_5=2)
    (hit2_6 : v2_6=2 ∨ v2_6=12 ∨ v2_6=14)
    (hit2_7 : v2_7=0 ∨ v2_7=2 ∨ v2_7=5 ∨ v2_7=9 ∨ v2_7=14)
    (hit3_0 : v3_0=0 ∨ v3_0=3 ∨ v3_0=9 ∨ v3_0=13)
    (hit3_1 : v3_1=3 ∨ v3_1=8 ∨ v3_1=9 ∨ v3_1=13)
    (hit3_2 : v3_2=0 ∨ v3_2=3 ∨ v3_2=8 ∨ v3_2=9 ∨ v3_2=13)
    (hit3_3 : v3_3=0 ∨ v3_3=9 ∨ v3_3=13)
    (hit3_4 : v3_4=3 ∨ v3_4=5 ∨ v3_4=13)
    (hit3_5 : v3_5=0 ∨ v3_5=13)
    (hit3_6 : v3_6=8)
    (hit3_7 : v3_7=0 ∨ v3_7=5 ∨ v3_7=9)
    (rel0_0_1_6 : v0_0=v1_6 → v0_6=v0_0 ∧ v1_0=v0_0)
    (rel0_6_1_0 : v0_6=v1_0 → v0_0=v0_6 ∧ v1_6=v0_6)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_1_1_4 : v0_1=v1_4 → v0_4=v0_1 ∧ v1_1=v0_1)
    (rel0_4_1_1 : v0_4=v1_1 → v0_1=v0_4 ∧ v1_4=v0_4)
    (rel0_1_1_6 : v0_1=v1_6 → v0_6=v0_1 ∧ v1_1=v0_1)
    (rel0_6_1_1 : v0_6=v1_1 → v0_1=v0_6 ∧ v1_6=v0_6)
    (rel0_2_1_6 : v0_2=v1_6 → v0_6=v0_2 ∧ v1_2=v0_2)
    (rel0_6_1_2 : v0_6=v1_2 → v0_2=v0_6 ∧ v1_6=v0_6)
    (rel0_4_1_5 : v0_4=v1_5 → v0_5=v0_4 ∧ v1_4=v0_4)
    (rel0_5_1_4 : v0_5=v1_4 → v0_4=v0_5 ∧ v1_5=v0_5)
    (rel0_4_1_6 : v0_4=v1_6 → v0_6=v0_4 ∧ v1_4=v0_4)
    (rel0_6_1_4 : v0_6=v1_4 → v0_4=v0_6 ∧ v1_6=v0_6)
    (rel0_5_1_6 : v0_5=v1_6 → v0_6=v0_5 ∧ v1_5=v0_5)
    (rel0_6_1_5 : v0_6=v1_5 → v0_5=v0_6 ∧ v1_6=v0_6)
    (rel0_6_1_7 : v0_6=v1_7 → v0_7=v0_6 ∧ v1_6=v0_6)
    (rel0_7_1_6 : v0_7=v1_6 → v0_6=v0_7 ∧ v1_7=v0_7)
    (rel0_0_2_6 : v0_0=v2_6 → v0_6=v0_0 ∧ v2_0=v0_0)
    (rel0_6_2_0 : v0_6=v2_0 → v0_0=v0_6 ∧ v2_6=v0_6)
    (rel0_6_2_7 : v0_6=v2_7 → v0_7=v0_6 ∧ v2_6=v0_6)
    (rel0_7_2_6 : v0_7=v2_6 → v0_6=v0_7 ∧ v2_7=v0_7)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel0_0_3_4 : v0_0=v3_4 → v0_4=v0_0 ∧ v3_0=v0_0)
    (rel0_4_3_0 : v0_4=v3_0 → v0_0=v0_4 ∧ v3_4=v0_4)
    (rel0_1_3_2 : v0_1=v3_2 → v0_2=v0_1 ∧ v3_1=v0_1)
    (rel0_2_3_1 : v0_2=v3_1 → v0_1=v0_2 ∧ v3_2=v0_2)
    (rel0_1_3_4 : v0_1=v3_4 → v0_4=v0_1 ∧ v3_1=v0_1)
    (rel0_4_3_1 : v0_4=v3_1 → v0_1=v0_4 ∧ v3_4=v0_4)
    (rel0_1_3_6 : v0_1=v3_6 → v0_6=v0_1 ∧ v3_1=v0_1)
    (rel0_6_3_1 : v0_6=v3_1 → v0_1=v0_6 ∧ v3_6=v0_6)
    (rel0_2_3_4 : v0_2=v3_4 → v0_4=v0_2 ∧ v3_2=v0_2)
    (rel0_4_3_2 : v0_4=v3_2 → v0_2=v0_4 ∧ v3_4=v0_4)
    (rel0_2_3_6 : v0_2=v3_6 → v0_6=v0_2 ∧ v3_2=v0_2)
    (rel0_6_3_2 : v0_6=v3_2 → v0_2=v0_6 ∧ v3_6=v0_6)
    (rel1_0_2_6 : v1_0=v2_6 → v1_6=v1_0 ∧ v2_0=v1_0)
    (rel1_6_2_0 : v1_6=v2_0 → v1_0=v1_6 ∧ v2_6=v1_6)
    (rel1_3_2_5 : v1_3=v2_5 → v1_5=v1_3 ∧ v2_3=v1_3)
    (rel1_5_2_3 : v1_5=v2_3 → v1_3=v1_5 ∧ v2_5=v1_5)
    (rel1_3_2_6 : v1_3=v2_6 → v1_6=v1_3 ∧ v2_3=v1_3)
    (rel1_6_2_3 : v1_6=v2_3 → v1_3=v1_6 ∧ v2_6=v1_6)
    (rel1_3_2_7 : v1_3=v2_7 → v1_7=v1_3 ∧ v2_3=v1_3)
    (rel1_7_2_3 : v1_7=v2_3 → v1_3=v1_7 ∧ v2_7=v1_7)
    (rel1_4_2_7 : v1_4=v2_7 → v1_7=v1_4 ∧ v2_4=v1_4)
    (rel1_7_2_4 : v1_7=v2_4 → v1_4=v1_7 ∧ v2_7=v1_7)
    (rel1_5_2_6 : v1_5=v2_6 → v1_6=v1_5 ∧ v2_5=v1_5)
    (rel1_6_2_5 : v1_6=v2_5 → v1_5=v1_6 ∧ v2_6=v1_6)
    (rel1_5_2_7 : v1_5=v2_7 → v1_7=v1_5 ∧ v2_5=v1_5)
    (rel1_7_2_5 : v1_7=v2_5 → v1_5=v1_7 ∧ v2_7=v1_7)
    (rel1_6_2_7 : v1_6=v2_7 → v1_7=v1_6 ∧ v2_6=v1_6)
    (rel1_7_2_6 : v1_7=v2_6 → v1_6=v1_7 ∧ v2_7=v1_7)
    (rel1_1_3_2 : v1_1=v3_2 → v1_2=v1_1 ∧ v3_1=v1_1)
    (rel1_2_3_1 : v1_2=v3_1 → v1_1=v1_2 ∧ v3_2=v1_2)
    (rel1_1_3_6 : v1_1=v3_6 → v1_6=v1_1 ∧ v3_1=v1_1)
    (rel1_6_3_1 : v1_6=v3_1 → v1_1=v1_6 ∧ v3_6=v1_6)
    (rel1_2_3_6 : v1_2=v3_6 → v1_6=v1_2 ∧ v3_2=v1_2)
    (rel1_6_3_2 : v1_6=v3_2 → v1_2=v1_6 ∧ v3_6=v1_6)
    (rel1_4_3_7 : v1_4=v3_7 → v1_7=v1_4 ∧ v3_4=v1_4)
    (rel1_7_3_4 : v1_7=v3_4 → v1_4=v1_7 ∧ v3_7=v1_7)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_0_3_2 : v2_0=v3_2 → v2_2=v2_0 ∧ v3_0=v2_0)
    (rel2_2_3_0 : v2_2=v3_0 → v2_0=v2_2 ∧ v3_2=v2_2)
    (rel2_0_3_3 : v2_0=v3_3 → v2_3=v2_0 ∧ v3_0=v2_0)
    (rel2_3_3_0 : v2_3=v3_0 → v2_0=v2_3 ∧ v3_3=v2_3)
    (rel2_0_3_5 : v2_0=v3_5 → v2_5=v2_0 ∧ v3_0=v2_0)
    (rel2_5_3_0 : v2_5=v3_0 → v2_0=v2_5 ∧ v3_5=v2_5)
    (rel2_0_3_7 : v2_0=v3_7 → v2_7=v2_0 ∧ v3_0=v2_0)
    (rel2_7_3_0 : v2_7=v3_0 → v2_0=v2_7 ∧ v3_7=v2_7)
    (rel2_1_3_2 : v2_1=v3_2 → v2_2=v2_1 ∧ v3_1=v2_1)
    (rel2_2_3_1 : v2_2=v3_1 → v2_1=v2_2 ∧ v3_2=v2_2)
    (rel2_1_3_3 : v2_1=v3_3 → v2_3=v2_1 ∧ v3_1=v2_1)
    (rel2_3_3_1 : v2_3=v3_1 → v2_1=v2_3 ∧ v3_3=v2_3)
    (rel2_1_3_7 : v2_1=v3_7 → v2_7=v2_1 ∧ v3_1=v2_1)
    (rel2_7_3_1 : v2_7=v3_1 → v2_1=v2_7 ∧ v3_7=v2_7)
    (rel2_2_3_3 : v2_2=v3_3 → v2_3=v2_2 ∧ v3_2=v2_2)
    (rel2_3_3_2 : v2_3=v3_2 → v2_2=v2_3 ∧ v3_3=v2_3)
    (rel2_2_3_5 : v2_2=v3_5 → v2_5=v2_2 ∧ v3_2=v2_2)
    (rel2_5_3_2 : v2_5=v3_2 → v2_2=v2_5 ∧ v3_5=v2_5)
    (rel2_2_3_7 : v2_2=v3_7 → v2_7=v2_2 ∧ v3_2=v2_2)
    (rel2_7_3_2 : v2_7=v3_2 → v2_2=v2_7 ∧ v3_7=v2_7)
    (rel2_3_3_5 : v2_3=v3_5 → v2_5=v2_3 ∧ v3_3=v2_3)
    (rel2_5_3_3 : v2_5=v3_3 → v2_3=v2_5 ∧ v3_5=v2_5)
    (rel2_3_3_7 : v2_3=v3_7 → v2_7=v2_3 ∧ v3_3=v2_3)
    (rel2_7_3_3 : v2_7=v3_3 → v2_3=v2_7 ∧ v3_7=v2_7)
    (rel2_4_3_7 : v2_4=v3_7 → v2_7=v2_4 ∧ v3_4=v2_4)
    (rel2_7_3_4 : v2_7=v3_4 → v2_4=v2_7 ∧ v3_7=v2_7)
    (rel2_5_3_7 : v2_5=v3_7 → v2_7=v2_5 ∧ v3_5=v2_5)
    (rel2_7_3_5 : v2_7=v3_5 → v2_5=v2_7 ∧ v3_7=v2_7) : False := by
  bv_decide
theorem force10 : Forced [(board 585), (board 604), (board 662), (board 1234)] [(board 92), (board 534), (board 540), (board 600), (board 710), (board 728), (board 1170), (board 1608)] := by
  intro t nd allow hit miss
  exact grid10
    (cell t (board 585) (board 92))
    (cell t (board 585) (board 534))
    (cell t (board 585) (board 540))
    (cell t (board 585) (board 600))
    (cell t (board 585) (board 710))
    (cell t (board 585) (board 728))
    (cell t (board 585) (board 1170))
    (cell t (board 585) (board 1608))
    (cell t (board 604) (board 92))
    (cell t (board 604) (board 534))
    (cell t (board 604) (board 540))
    (cell t (board 604) (board 600))
    (cell t (board 604) (board 710))
    (cell t (board 604) (board 728))
    (cell t (board 604) (board 1170))
    (cell t (board 604) (board 1608))
    (cell t (board 662) (board 92))
    (cell t (board 662) (board 534))
    (cell t (board 662) (board 540))
    (cell t (board 662) (board 600))
    (cell t (board 662) (board 710))
    (cell t (board 662) (board 728))
    (cell t (board 662) (board 1170))
    (cell t (board 662) (board 1608))
    (cell t (board 1234) (board 92))
    (cell t (board 1234) (board 534))
    (cell t (board 1234) (board 540))
    (cell t (board 1234) (board 600))
    (cell t (board 1234) (board 710))
    (cell t (board 1234) (board 728))
    (cell t (board 1234) (board 1170))
    (cell t (board 1234) (board 1608))
    (makes t allow (board 585) (board 92) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 534) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 540) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 600) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6) (by decide +kernel))
    (makes t allow (board 585) (board 710) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1608) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=14) (by decide +kernel))
    (makes t allow (board 604) (board 92) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 604) (board 534) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=8) (by decide +kernel))
    (makes t allow (board 604) (board 540) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 604) (board 600) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2) (by decide +kernel))
    (makes t allow (board 604) (board 710) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=5 ∨ k=10) (by decide +kernel))
    (makes t allow (board 604) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=10) (by decide +kernel))
    (makes t allow (board 604) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=4 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 604) (board 1608) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 92) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9 ∨ k=12) (by decide +kernel))
    (makes t allow (board 662) (board 534) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 662) (board 540) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9) (by decide +kernel))
    (makes t allow (board 662) (board 600) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=9) (by decide +kernel))
    (makes t allow (board 662) (board 710) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 662) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2) (by decide +kernel))
    (makes t allow (board 662) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 1608) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=5 ∨ k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1234) (board 92) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 534) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=8 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 540) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=8 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 600) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 710) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=5 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1234) (board 1608) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5 ∨ k=9) (by decide +kernel))
    (linked t nd allow (board 585) (board 92) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 92))
    (linked t nd allow (board 585) (board 534) (board 604) (board 540))
    (linked t nd allow (board 585) (board 540) (board 604) (board 534))
    (linked t nd allow (board 585) (board 534) (board 604) (board 710))
    (linked t nd allow (board 585) (board 710) (board 604) (board 534))
    (linked t nd allow (board 585) (board 534) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 534))
    (linked t nd allow (board 585) (board 540) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 540))
    (linked t nd allow (board 585) (board 710) (board 604) (board 728))
    (linked t nd allow (board 585) (board 728) (board 604) (board 710))
    (linked t nd allow (board 585) (board 710) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 710))
    (linked t nd allow (board 585) (board 728) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 728))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 1608))
    (linked t nd allow (board 585) (board 1608) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 92) (board 662) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 662) (board 92))
    (linked t nd allow (board 585) (board 1170) (board 662) (board 1608))
    (linked t nd allow (board 585) (board 1608) (board 662) (board 1170))
    (linked t nd allow (board 585) (board 92) (board 1234) (board 534))
    (linked t nd allow (board 585) (board 534) (board 1234) (board 92))
    (linked t nd allow (board 585) (board 92) (board 1234) (board 540))
    (linked t nd allow (board 585) (board 540) (board 1234) (board 92))
    (linked t nd allow (board 585) (board 92) (board 1234) (board 710))
    (linked t nd allow (board 585) (board 710) (board 1234) (board 92))
    (linked t nd allow (board 585) (board 534) (board 1234) (board 540))
    (linked t nd allow (board 585) (board 540) (board 1234) (board 534))
    (linked t nd allow (board 585) (board 534) (board 1234) (board 710))
    (linked t nd allow (board 585) (board 710) (board 1234) (board 534))
    (linked t nd allow (board 585) (board 534) (board 1234) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1234) (board 534))
    (linked t nd allow (board 585) (board 540) (board 1234) (board 710))
    (linked t nd allow (board 585) (board 710) (board 1234) (board 540))
    (linked t nd allow (board 585) (board 540) (board 1234) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1234) (board 540))
    (linked t nd allow (board 604) (board 92) (board 662) (board 1170))
    (linked t nd allow (board 604) (board 1170) (board 662) (board 92))
    (linked t nd allow (board 604) (board 600) (board 662) (board 728))
    (linked t nd allow (board 604) (board 728) (board 662) (board 600))
    (linked t nd allow (board 604) (board 600) (board 662) (board 1170))
    (linked t nd allow (board 604) (board 1170) (board 662) (board 600))
    (linked t nd allow (board 604) (board 600) (board 662) (board 1608))
    (linked t nd allow (board 604) (board 1608) (board 662) (board 600))
    (linked t nd allow (board 604) (board 710) (board 662) (board 1608))
    (linked t nd allow (board 604) (board 1608) (board 662) (board 710))
    (linked t nd allow (board 604) (board 728) (board 662) (board 1170))
    (linked t nd allow (board 604) (board 1170) (board 662) (board 728))
    (linked t nd allow (board 604) (board 728) (board 662) (board 1608))
    (linked t nd allow (board 604) (board 1608) (board 662) (board 728))
    (linked t nd allow (board 604) (board 1170) (board 662) (board 1608))
    (linked t nd allow (board 604) (board 1608) (board 662) (board 1170))
    (linked t nd allow (board 604) (board 534) (board 1234) (board 540))
    (linked t nd allow (board 604) (board 540) (board 1234) (board 534))
    (linked t nd allow (board 604) (board 534) (board 1234) (board 1170))
    (linked t nd allow (board 604) (board 1170) (board 1234) (board 534))
    (linked t nd allow (board 604) (board 540) (board 1234) (board 1170))
    (linked t nd allow (board 604) (board 1170) (board 1234) (board 540))
    (linked t nd allow (board 604) (board 710) (board 1234) (board 1608))
    (linked t nd allow (board 604) (board 1608) (board 1234) (board 710))
    (linked t nd allow (board 662) (board 92) (board 1234) (board 534))
    (linked t nd allow (board 662) (board 534) (board 1234) (board 92))
    (linked t nd allow (board 662) (board 92) (board 1234) (board 540))
    (linked t nd allow (board 662) (board 540) (board 1234) (board 92))
    (linked t nd allow (board 662) (board 92) (board 1234) (board 600))
    (linked t nd allow (board 662) (board 600) (board 1234) (board 92))
    (linked t nd allow (board 662) (board 92) (board 1234) (board 728))
    (linked t nd allow (board 662) (board 728) (board 1234) (board 92))
    (linked t nd allow (board 662) (board 92) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 92))
    (linked t nd allow (board 662) (board 534) (board 1234) (board 540))
    (linked t nd allow (board 662) (board 540) (board 1234) (board 534))
    (linked t nd allow (board 662) (board 534) (board 1234) (board 600))
    (linked t nd allow (board 662) (board 600) (board 1234) (board 534))
    (linked t nd allow (board 662) (board 534) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 534))
    (linked t nd allow (board 662) (board 540) (board 1234) (board 600))
    (linked t nd allow (board 662) (board 600) (board 1234) (board 540))
    (linked t nd allow (board 662) (board 540) (board 1234) (board 728))
    (linked t nd allow (board 662) (board 728) (board 1234) (board 540))
    (linked t nd allow (board 662) (board 540) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 540))
    (linked t nd allow (board 662) (board 600) (board 1234) (board 728))
    (linked t nd allow (board 662) (board 728) (board 1234) (board 600))
    (linked t nd allow (board 662) (board 600) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 600))
    (linked t nd allow (board 662) (board 710) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 710))
    (linked t nd allow (board 662) (board 728) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 728))

private theorem grid11 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=3 ∨ v0_0=4 ∨ v0_0=6 ∨ v0_0=8 ∨ v0_0=10)
    (hit0_1 : v0_1=1 ∨ v0_1=3 ∨ v0_1=4 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=10 ∨ v0_1=12 ∨ v0_1=14)
    (hit0_2 : v0_2=3 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit1_0 : v1_0=0)
    (hit1_1 : v1_1=12 ∨ v1_1=14)
    (hit1_2 : v1_2=0 ∨ v1_2=12 ∨ v1_2=14)
    (hit2_0 : v2_0=4)
    (hit2_1 : v2_1=1 ∨ v2_1=4 ∨ v2_1=12 ∨ v2_1=14)
    (hit2_2 : v2_2=12 ∨ v2_2=14)
    (hit3_0 : v3_0=0 ∨ v3_0=4 ∨ v3_0=13)
    (hit3_1 : v3_1=4)
    (hit3_2 : v3_2=0)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_0_2_1 : v0_0=v2_1 → v0_1=v0_0 ∧ v2_0=v0_0)
    (rel0_1_2_0 : v0_1=v2_0 → v0_0=v0_1 ∧ v2_1=v0_1)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force11 : Forced [(board 585), (board 662), (board 668), (board 1182)] [(board 661), (board 1174), (board 1180)] := by
  intro t nd allow hit miss
  exact grid11
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 1174))
    (cell t (board 585) (board 1180))
    (cell t (board 662) (board 661))
    (cell t (board 662) (board 1174))
    (cell t (board 662) (board 1180))
    (cell t (board 668) (board 661))
    (cell t (board 668) (board 1174))
    (cell t (board 668) (board 1180))
    (cell t (board 1182) (board 661))
    (cell t (board 1182) (board 1174))
    (cell t (board 1182) (board 1180))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1174) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 662) (board 1174) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 668) (board 1174) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1182) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=4 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1182) (board 1174) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 1182) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (linked t nd allow (board 585) (board 1174) (board 662) (board 1180))
    (linked t nd allow (board 585) (board 1180) (board 662) (board 1174))
    (linked t nd allow (board 585) (board 661) (board 668) (board 1174))
    (linked t nd allow (board 585) (board 1174) (board 668) (board 661))
    (linked t nd allow (board 585) (board 1174) (board 668) (board 1180))
    (linked t nd allow (board 585) (board 1180) (board 668) (board 1174))
    (linked t nd allow (board 585) (board 661) (board 1182) (board 1174))
    (linked t nd allow (board 585) (board 1174) (board 1182) (board 661))
    (linked t nd allow (board 662) (board 1174) (board 668) (board 1180))
    (linked t nd allow (board 662) (board 1180) (board 668) (board 1174))
    (linked t nd allow (board 662) (board 661) (board 1182) (board 1180))
    (linked t nd allow (board 662) (board 1180) (board 1182) (board 661))
    (linked t nd allow (board 668) (board 661) (board 1182) (board 1174))
    (linked t nd allow (board 668) (board 1174) (board 1182) (board 661))

private theorem grid12 (v0_0 v0_1 v0_2 v0_3 v0_4 v0_5 v0_6 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 v3_6 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=3 ∨ v0_0=6 ∨ v0_0=12)
    (hit0_1 : v0_1=1 ∨ v0_1=3 ∨ v0_1=6 ∨ v0_1=8)
    (hit0_2 : v0_2=1 ∨ v0_2=6)
    (hit0_3 : v0_3=3 ∨ v0_3=4 ∨ v0_3=6 ∨ v0_3=8 ∨ v0_3=10)
    (hit0_4 : v0_4=1 ∨ v0_4=3 ∨ v0_4=4 ∨ v0_4=10)
    (hit0_5 : v0_5=1 ∨ v0_5=4 ∨ v0_5=6 ∨ v0_5=8 ∨ v0_5=10 ∨ v0_5=12 ∨ v0_5=14)
    (hit0_6 : v0_6=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=8)
    (hit1_2 : v1_2=2)
    (hit1_3 : v1_3=0 ∨ v1_3=4 ∨ v1_3=8 ∨ v1_3=10)
    (hit1_4 : v1_4=4 ∨ v1_4=5 ∨ v1_4=10)
    (hit1_5 : v1_5=2 ∨ v1_5=4 ∨ v1_5=8 ∨ v1_5=10 ∨ v1_5=12 ∨ v1_5=14)
    (hit1_6 : v1_6=0 ∨ v1_6=2 ∨ v1_6=5 ∨ v1_6=14)
    (hit2_0 : v2_0=9 ∨ v2_0=12)
    (hit2_1 : v2_1=9)
    (hit2_2 : v2_2=2 ∨ v2_2=9)
    (hit2_3 : v2_3=0)
    (hit2_4 : v2_4=5)
    (hit2_5 : v2_5=2 ∨ v2_5=12 ∨ v2_5=14)
    (hit2_6 : v2_6=0 ∨ v2_6=2 ∨ v2_6=5 ∨ v2_6=9 ∨ v2_6=14)
    (hit3_0 : v3_0=3 ∨ v3_0=9 ∨ v3_0=13)
    (hit3_1 : v3_1=3 ∨ v3_1=8 ∨ v3_1=9 ∨ v3_1=13)
    (hit3_2 : v3_2=9 ∨ v3_2=13)
    (hit3_3 : v3_3=0 ∨ v3_3=3 ∨ v3_3=8 ∨ v3_3=13)
    (hit3_4 : v3_4=3 ∨ v3_4=5 ∨ v3_4=13)
    (hit3_5 : v3_5=8)
    (hit3_6 : v3_6=0 ∨ v3_6=5 ∨ v3_6=9)
    (rel0_0_1_5 : v0_0=v1_5 → v0_5=v0_0 ∧ v1_0=v0_0)
    (rel0_5_1_0 : v0_5=v1_0 → v0_0=v0_5 ∧ v1_5=v0_5)
    (rel0_1_1_3 : v0_1=v1_3 → v0_3=v0_1 ∧ v1_1=v0_1)
    (rel0_3_1_1 : v0_3=v1_1 → v0_1=v0_3 ∧ v1_3=v0_3)
    (rel0_1_1_5 : v0_1=v1_5 → v0_5=v0_1 ∧ v1_1=v0_1)
    (rel0_5_1_1 : v0_5=v1_1 → v0_1=v0_5 ∧ v1_5=v0_5)
    (rel0_3_1_4 : v0_3=v1_4 → v0_4=v0_3 ∧ v1_3=v0_3)
    (rel0_4_1_3 : v0_4=v1_3 → v0_3=v0_4 ∧ v1_4=v0_4)
    (rel0_3_1_5 : v0_3=v1_5 → v0_5=v0_3 ∧ v1_3=v0_3)
    (rel0_5_1_3 : v0_5=v1_3 → v0_3=v0_5 ∧ v1_5=v0_5)
    (rel0_4_1_5 : v0_4=v1_5 → v0_5=v0_4 ∧ v1_4=v0_4)
    (rel0_5_1_4 : v0_5=v1_4 → v0_4=v0_5 ∧ v1_5=v0_5)
    (rel0_5_1_6 : v0_5=v1_6 → v0_6=v0_5 ∧ v1_5=v0_5)
    (rel0_6_1_5 : v0_6=v1_5 → v0_5=v0_6 ∧ v1_6=v0_6)
    (rel0_0_2_5 : v0_0=v2_5 → v0_5=v0_0 ∧ v2_0=v0_0)
    (rel0_5_2_0 : v0_5=v2_0 → v0_0=v0_5 ∧ v2_5=v0_5)
    (rel0_5_2_6 : v0_5=v2_6 → v0_6=v0_5 ∧ v2_5=v0_5)
    (rel0_6_2_5 : v0_6=v2_5 → v0_5=v0_6 ∧ v2_6=v0_6)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel0_0_3_3 : v0_0=v3_3 → v0_3=v0_0 ∧ v3_0=v0_0)
    (rel0_3_3_0 : v0_3=v3_0 → v0_0=v0_3 ∧ v3_3=v0_3)
    (rel0_0_3_4 : v0_0=v3_4 → v0_4=v0_0 ∧ v3_0=v0_0)
    (rel0_4_3_0 : v0_4=v3_0 → v0_0=v0_4 ∧ v3_4=v0_4)
    (rel0_1_3_3 : v0_1=v3_3 → v0_3=v0_1 ∧ v3_1=v0_1)
    (rel0_3_3_1 : v0_3=v3_1 → v0_1=v0_3 ∧ v3_3=v0_3)
    (rel0_1_3_4 : v0_1=v3_4 → v0_4=v0_1 ∧ v3_1=v0_1)
    (rel0_4_3_1 : v0_4=v3_1 → v0_1=v0_4 ∧ v3_4=v0_4)
    (rel0_1_3_5 : v0_1=v3_5 → v0_5=v0_1 ∧ v3_1=v0_1)
    (rel0_5_3_1 : v0_5=v3_1 → v0_1=v0_5 ∧ v3_5=v0_5)
    (rel0_3_3_4 : v0_3=v3_4 → v0_4=v0_3 ∧ v3_3=v0_3)
    (rel0_4_3_3 : v0_4=v3_3 → v0_3=v0_4 ∧ v3_4=v0_4)
    (rel0_3_3_5 : v0_3=v3_5 → v0_5=v0_3 ∧ v3_3=v0_3)
    (rel0_5_3_3 : v0_5=v3_3 → v0_3=v0_5 ∧ v3_5=v0_5)
    (rel1_0_2_5 : v1_0=v2_5 → v1_5=v1_0 ∧ v2_0=v1_0)
    (rel1_5_2_0 : v1_5=v2_0 → v1_0=v1_5 ∧ v2_5=v1_5)
    (rel1_2_2_5 : v1_2=v2_5 → v1_5=v1_2 ∧ v2_2=v1_2)
    (rel1_5_2_2 : v1_5=v2_2 → v1_2=v1_5 ∧ v2_5=v1_5)
    (rel1_2_2_6 : v1_2=v2_6 → v1_6=v1_2 ∧ v2_2=v1_2)
    (rel1_6_2_2 : v1_6=v2_2 → v1_2=v1_6 ∧ v2_6=v1_6)
    (rel1_3_2_6 : v1_3=v2_6 → v1_6=v1_3 ∧ v2_3=v1_3)
    (rel1_6_2_3 : v1_6=v2_3 → v1_3=v1_6 ∧ v2_6=v1_6)
    (rel1_4_2_6 : v1_4=v2_6 → v1_6=v1_4 ∧ v2_4=v1_4)
    (rel1_6_2_4 : v1_6=v2_4 → v1_4=v1_6 ∧ v2_6=v1_6)
    (rel1_5_2_6 : v1_5=v2_6 → v1_6=v1_5 ∧ v2_5=v1_5)
    (rel1_6_2_5 : v1_6=v2_5 → v1_5=v1_6 ∧ v2_6=v1_6)
    (rel1_1_3_3 : v1_1=v3_3 → v1_3=v1_1 ∧ v3_1=v1_1)
    (rel1_3_3_1 : v1_3=v3_1 → v1_1=v1_3 ∧ v3_3=v1_3)
    (rel1_1_3_5 : v1_1=v3_5 → v1_5=v1_1 ∧ v3_1=v1_1)
    (rel1_5_3_1 : v1_5=v3_1 → v1_1=v1_5 ∧ v3_5=v1_5)
    (rel1_3_3_5 : v1_3=v3_5 → v1_5=v1_3 ∧ v3_3=v1_3)
    (rel1_5_3_3 : v1_5=v3_3 → v1_3=v1_5 ∧ v3_5=v1_5)
    (rel1_3_3_6 : v1_3=v3_6 → v1_6=v1_3 ∧ v3_3=v1_3)
    (rel1_6_3_3 : v1_6=v3_3 → v1_3=v1_6 ∧ v3_6=v1_6)
    (rel1_4_3_6 : v1_4=v3_6 → v1_6=v1_4 ∧ v3_4=v1_4)
    (rel1_6_3_4 : v1_6=v3_4 → v1_4=v1_6 ∧ v3_6=v1_6)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_0_3_2 : v2_0=v3_2 → v2_2=v2_0 ∧ v3_0=v2_0)
    (rel2_2_3_0 : v2_2=v3_0 → v2_0=v2_2 ∧ v3_2=v2_2)
    (rel2_0_3_6 : v2_0=v3_6 → v2_6=v2_0 ∧ v3_0=v2_0)
    (rel2_6_3_0 : v2_6=v3_0 → v2_0=v2_6 ∧ v3_6=v2_6)
    (rel2_1_3_2 : v2_1=v3_2 → v2_2=v2_1 ∧ v3_1=v2_1)
    (rel2_2_3_1 : v2_2=v3_1 → v2_1=v2_2 ∧ v3_2=v2_2)
    (rel2_1_3_6 : v2_1=v3_6 → v2_6=v2_1 ∧ v3_1=v2_1)
    (rel2_6_3_1 : v2_6=v3_1 → v2_1=v2_6 ∧ v3_6=v2_6)
    (rel2_2_3_6 : v2_2=v3_6 → v2_6=v2_2 ∧ v3_2=v2_2)
    (rel2_6_3_2 : v2_6=v3_2 → v2_2=v2_6 ∧ v3_6=v2_6)
    (rel2_3_3_6 : v2_3=v3_6 → v2_6=v2_3 ∧ v3_3=v2_3)
    (rel2_6_3_3 : v2_6=v3_3 → v2_3=v2_6 ∧ v3_6=v2_6)
    (rel2_4_3_6 : v2_4=v3_6 → v2_6=v2_4 ∧ v3_4=v2_4)
    (rel2_6_3_4 : v2_6=v3_4 → v2_4=v2_6 ∧ v3_6=v2_6) : False := by
  bv_decide
theorem force12 : Forced [(board 585), (board 606), (board 662), (board 1234)] [(board 95), (board 543), (board 602), (board 661), (board 711), (board 1170), (board 1608)] := by
  intro t nd allow hit miss
  exact grid12
    (cell t (board 585) (board 95))
    (cell t (board 585) (board 543))
    (cell t (board 585) (board 602))
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 711))
    (cell t (board 585) (board 1170))
    (cell t (board 585) (board 1608))
    (cell t (board 606) (board 95))
    (cell t (board 606) (board 543))
    (cell t (board 606) (board 602))
    (cell t (board 606) (board 661))
    (cell t (board 606) (board 711))
    (cell t (board 606) (board 1170))
    (cell t (board 606) (board 1608))
    (cell t (board 662) (board 95))
    (cell t (board 662) (board 543))
    (cell t (board 662) (board 602))
    (cell t (board 662) (board 661))
    (cell t (board 662) (board 711))
    (cell t (board 662) (board 1170))
    (cell t (board 662) (board 1608))
    (cell t (board 1234) (board 95))
    (cell t (board 1234) (board 543))
    (cell t (board 1234) (board 602))
    (cell t (board 1234) (board 661))
    (cell t (board 1234) (board 711))
    (cell t (board 1234) (board 1170))
    (cell t (board 1234) (board 1608))
    (makes t allow (board 585) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6) (by decide +kernel))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1608) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=14) (by decide +kernel))
    (makes t allow (board 606) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 606) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 606) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2) (by decide +kernel))
    (makes t allow (board 606) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=4 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 606) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=5 ∨ k=10) (by decide +kernel))
    (makes t allow (board 606) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=4 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 606) (board 1608) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9 ∨ k=12) (by decide +kernel))
    (makes t allow (board 662) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 662) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=9) (by decide +kernel))
    (makes t allow (board 662) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 662) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 662) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 1608) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=5 ∨ k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1234) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=8 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=8 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=5 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1234) (board 1608) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5 ∨ k=9) (by decide +kernel))
    (linked t nd allow (board 585) (board 95) (board 606) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 606) (board 95))
    (linked t nd allow (board 585) (board 543) (board 606) (board 661))
    (linked t nd allow (board 585) (board 661) (board 606) (board 543))
    (linked t nd allow (board 585) (board 543) (board 606) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 606) (board 543))
    (linked t nd allow (board 585) (board 661) (board 606) (board 711))
    (linked t nd allow (board 585) (board 711) (board 606) (board 661))
    (linked t nd allow (board 585) (board 661) (board 606) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 606) (board 661))
    (linked t nd allow (board 585) (board 711) (board 606) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 606) (board 711))
    (linked t nd allow (board 585) (board 1170) (board 606) (board 1608))
    (linked t nd allow (board 585) (board 1608) (board 606) (board 1170))
    (linked t nd allow (board 585) (board 95) (board 662) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 662) (board 95))
    (linked t nd allow (board 585) (board 1170) (board 662) (board 1608))
    (linked t nd allow (board 585) (board 1608) (board 662) (board 1170))
    (linked t nd allow (board 585) (board 95) (board 1234) (board 543))
    (linked t nd allow (board 585) (board 543) (board 1234) (board 95))
    (linked t nd allow (board 585) (board 95) (board 1234) (board 661))
    (linked t nd allow (board 585) (board 661) (board 1234) (board 95))
    (linked t nd allow (board 585) (board 95) (board 1234) (board 711))
    (linked t nd allow (board 585) (board 711) (board 1234) (board 95))
    (linked t nd allow (board 585) (board 543) (board 1234) (board 661))
    (linked t nd allow (board 585) (board 661) (board 1234) (board 543))
    (linked t nd allow (board 585) (board 543) (board 1234) (board 711))
    (linked t nd allow (board 585) (board 711) (board 1234) (board 543))
    (linked t nd allow (board 585) (board 543) (board 1234) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1234) (board 543))
    (linked t nd allow (board 585) (board 661) (board 1234) (board 711))
    (linked t nd allow (board 585) (board 711) (board 1234) (board 661))
    (linked t nd allow (board 585) (board 661) (board 1234) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1234) (board 661))
    (linked t nd allow (board 606) (board 95) (board 662) (board 1170))
    (linked t nd allow (board 606) (board 1170) (board 662) (board 95))
    (linked t nd allow (board 606) (board 602) (board 662) (board 1170))
    (linked t nd allow (board 606) (board 1170) (board 662) (board 602))
    (linked t nd allow (board 606) (board 602) (board 662) (board 1608))
    (linked t nd allow (board 606) (board 1608) (board 662) (board 602))
    (linked t nd allow (board 606) (board 661) (board 662) (board 1608))
    (linked t nd allow (board 606) (board 1608) (board 662) (board 661))
    (linked t nd allow (board 606) (board 711) (board 662) (board 1608))
    (linked t nd allow (board 606) (board 1608) (board 662) (board 711))
    (linked t nd allow (board 606) (board 1170) (board 662) (board 1608))
    (linked t nd allow (board 606) (board 1608) (board 662) (board 1170))
    (linked t nd allow (board 606) (board 543) (board 1234) (board 661))
    (linked t nd allow (board 606) (board 661) (board 1234) (board 543))
    (linked t nd allow (board 606) (board 543) (board 1234) (board 1170))
    (linked t nd allow (board 606) (board 1170) (board 1234) (board 543))
    (linked t nd allow (board 606) (board 661) (board 1234) (board 1170))
    (linked t nd allow (board 606) (board 1170) (board 1234) (board 661))
    (linked t nd allow (board 606) (board 661) (board 1234) (board 1608))
    (linked t nd allow (board 606) (board 1608) (board 1234) (board 661))
    (linked t nd allow (board 606) (board 711) (board 1234) (board 1608))
    (linked t nd allow (board 606) (board 1608) (board 1234) (board 711))
    (linked t nd allow (board 662) (board 95) (board 1234) (board 543))
    (linked t nd allow (board 662) (board 543) (board 1234) (board 95))
    (linked t nd allow (board 662) (board 95) (board 1234) (board 602))
    (linked t nd allow (board 662) (board 602) (board 1234) (board 95))
    (linked t nd allow (board 662) (board 95) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 95))
    (linked t nd allow (board 662) (board 543) (board 1234) (board 602))
    (linked t nd allow (board 662) (board 602) (board 1234) (board 543))
    (linked t nd allow (board 662) (board 543) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 543))
    (linked t nd allow (board 662) (board 602) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 602))
    (linked t nd allow (board 662) (board 661) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 661))
    (linked t nd allow (board 662) (board 711) (board 1234) (board 1608))
    (linked t nd allow (board 662) (board 1608) (board 1234) (board 711))

private theorem grid13 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=3 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=3 ∨ v0_1=4 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=10)
    (hit0_2 : v0_2=1 ∨ v0_2=3 ∨ v0_2=4 ∨ v0_2=10)
    (hit0_3 : v0_3=3 ∨ v0_3=8 ∨ v0_3=10 ∨ v0_3=12 ∨ v0_3=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=0)
    (hit1_2 : v1_2=5)
    (hit1_3 : v1_3=0 ∨ v1_3=5 ∨ v1_3=12 ∨ v1_3=14)
    (hit2_0 : v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=4 ∨ v2_1=13)
    (hit2_2 : v2_2=4 ∨ v2_2=5 ∨ v2_2=13)
    (hit2_3 : v2_3=0 ∨ v2_3=5)
    (hit3_0 : v3_0=1 ∨ v3_0=6 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=4 ∨ v3_1=6 ∨ v3_1=13)
    (hit3_2 : v3_2=1 ∨ v3_2=4 ∨ v3_2=13)
    (hit3_3 : v3_3=12)
    (rel0_0_1_3 : v0_0=v1_3 → v0_3=v0_0 ∧ v1_0=v0_0)
    (rel0_3_1_0 : v0_3=v1_0 → v0_0=v0_3 ∧ v1_3=v0_3)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel0_0_3_3 : v0_0=v3_3 → v0_3=v0_0 ∧ v3_0=v0_0)
    (rel0_3_3_0 : v0_3=v3_0 → v0_0=v0_3 ∧ v3_3=v0_3)
    (rel0_1_3_2 : v0_1=v3_2 → v0_2=v0_1 ∧ v3_1=v0_1)
    (rel0_2_3_1 : v0_2=v3_1 → v0_1=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_3 : v1_1=v2_3 → v1_3=v1_1 ∧ v2_1=v1_1)
    (rel1_3_2_1 : v1_3=v2_1 → v1_1=v1_3 ∧ v2_3=v1_3)
    (rel1_2_2_3 : v1_2=v2_3 → v1_3=v1_2 ∧ v2_2=v1_2)
    (rel1_3_2_2 : v1_3=v2_2 → v1_2=v1_3 ∧ v2_3=v1_3)
    (rel1_0_3_3 : v1_0=v3_3 → v1_3=v1_0 ∧ v3_0=v1_0)
    (rel1_3_3_0 : v1_3=v3_0 → v1_0=v1_3 ∧ v3_3=v1_3)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_0_3_2 : v2_0=v3_2 → v2_2=v2_0 ∧ v3_0=v2_0)
    (rel2_2_3_0 : v2_2=v3_0 → v2_0=v2_2 ∧ v3_2=v2_2)
    (rel2_1_3_2 : v2_1=v3_2 → v2_2=v2_1 ∧ v3_1=v2_1)
    (rel2_2_3_1 : v2_2=v3_1 → v2_1=v2_2 ∧ v3_2=v2_2) : False := by
  bv_decide
theorem force13 : Forced [(board 585), (board 662), (board 1182), (board 1676)] [(board 222), (board 661), (board 711), (board 1165)] := by
  intro t nd allow hit miss
  exact grid13
    (cell t (board 585) (board 222))
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 711))
    (cell t (board 585) (board 1165))
    (cell t (board 662) (board 222))
    (cell t (board 662) (board 661))
    (cell t (board 662) (board 711))
    (cell t (board 662) (board 1165))
    (cell t (board 1182) (board 222))
    (cell t (board 1182) (board 661))
    (cell t (board 1182) (board 711))
    (cell t (board 1182) (board 1165))
    (cell t (board 1676) (board 222))
    (cell t (board 1676) (board 661))
    (cell t (board 1676) (board 711))
    (cell t (board 1676) (board 1165))
    (makes t allow (board 585) (board 222) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 222) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 662) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 662) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 662) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1182) (board 222) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1182) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=4 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1182) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=5 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1182) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5) (by decide +kernel))
    (makes t allow (board 1676) (board 222) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1676) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=6 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1676) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1676) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (linked t nd allow (board 585) (board 222) (board 662) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 662) (board 222))
    (linked t nd allow (board 585) (board 661) (board 1182) (board 711))
    (linked t nd allow (board 585) (board 711) (board 1182) (board 661))
    (linked t nd allow (board 585) (board 222) (board 1676) (board 661))
    (linked t nd allow (board 585) (board 661) (board 1676) (board 222))
    (linked t nd allow (board 585) (board 222) (board 1676) (board 711))
    (linked t nd allow (board 585) (board 711) (board 1676) (board 222))
    (linked t nd allow (board 585) (board 222) (board 1676) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 1676) (board 222))
    (linked t nd allow (board 585) (board 661) (board 1676) (board 711))
    (linked t nd allow (board 585) (board 711) (board 1676) (board 661))
    (linked t nd allow (board 662) (board 661) (board 1182) (board 1165))
    (linked t nd allow (board 662) (board 1165) (board 1182) (board 661))
    (linked t nd allow (board 662) (board 711) (board 1182) (board 1165))
    (linked t nd allow (board 662) (board 1165) (board 1182) (board 711))
    (linked t nd allow (board 662) (board 222) (board 1676) (board 1165))
    (linked t nd allow (board 662) (board 1165) (board 1676) (board 222))
    (linked t nd allow (board 1182) (board 222) (board 1676) (board 661))
    (linked t nd allow (board 1182) (board 661) (board 1676) (board 222))
    (linked t nd allow (board 1182) (board 222) (board 1676) (board 711))
    (linked t nd allow (board 1182) (board 711) (board 1676) (board 222))
    (linked t nd allow (board 1182) (board 661) (board 1676) (board 711))
    (linked t nd allow (board 1182) (board 711) (board 1676) (board 661))

private theorem grid14 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=3 ∨ v0_0=4 ∨ v0_0=6 ∨ v0_0=8 ∨ v0_0=10)
    (hit0_1 : v0_1=1 ∨ v0_1=4 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=10 ∨ v0_1=12 ∨ v0_1=14)
    (hit0_2 : v0_2=6 ∨ v0_2=10 ∨ v0_2=14)
    (hit1_0 : v1_0=0)
    (hit1_1 : v1_1=2 ∨ v1_1=12 ∨ v1_1=14)
    (hit1_2 : v1_2=0 ∨ v1_2=2 ∨ v1_2=14)
    (hit2_0 : v2_0=4)
    (hit2_1 : v2_1=1 ∨ v2_1=2 ∨ v2_1=4 ∨ v2_1=12 ∨ v2_1=14)
    (hit2_2 : v2_2=2 ∨ v2_2=14)
    (hit3_0 : v3_0=0 ∨ v3_0=3 ∨ v3_0=4 ∨ v3_0=13)
    (hit3_1 : v3_1=4)
    (hit3_2 : v3_2=0)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_0_2_1 : v0_0=v2_1 → v0_1=v0_0 ∧ v2_0=v0_0)
    (rel0_1_2_0 : v0_1=v2_0 → v0_0=v0_1 ∧ v2_1=v0_1)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force14 : Forced [(board 585), (board 662), (board 668), (board 1178)] [(board 661), (board 1170), (board 1752)] := by
  intro t nd allow hit miss
  exact grid14
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 1170))
    (cell t (board 585) (board 1752))
    (cell t (board 662) (board 661))
    (cell t (board 662) (board 1170))
    (cell t (board 662) (board 1752))
    (cell t (board 668) (board 661))
    (cell t (board 668) (board 1170))
    (cell t (board 668) (board 1752))
    (cell t (board 1178) (board 661))
    (cell t (board 1178) (board 1170))
    (cell t (board 1178) (board 1752))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 662) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 668) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=4 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1178) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=4 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1178) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 1178) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (linked t nd allow (board 585) (board 1170) (board 662) (board 1752))
    (linked t nd allow (board 585) (board 1752) (board 662) (board 1170))
    (linked t nd allow (board 585) (board 661) (board 668) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 668) (board 661))
    (linked t nd allow (board 585) (board 1170) (board 668) (board 1752))
    (linked t nd allow (board 585) (board 1752) (board 668) (board 1170))
    (linked t nd allow (board 585) (board 661) (board 1178) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1178) (board 661))
    (linked t nd allow (board 662) (board 1170) (board 668) (board 1752))
    (linked t nd allow (board 662) (board 1752) (board 668) (board 1170))
    (linked t nd allow (board 662) (board 661) (board 1178) (board 1752))
    (linked t nd allow (board 662) (board 1752) (board 1178) (board 661))
    (linked t nd allow (board 668) (board 661) (board 1178) (board 1170))
    (linked t nd allow (board 668) (board 1170) (board 1178) (board 661))

private theorem grid15 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=1 ∨ v0_1=6)
    (hit0_2 : v0_2=1 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=9)
    (hit1_2 : v1_2=8 ∨ v1_2=9 ∨ v1_2=14)
    (hit2_0 : v2_0=13)
    (hit2_1 : v2_1=9 ∨ v2_1=13)
    (hit2_2 : v2_2=9)
    (hit3_0 : v3_0=10 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=13)
    (hit3_2 : v3_2=8)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force15 : Forced [(board 585), (board 730), (board 1178), (board 1626)] [(board 219), (board 602), (board 1563)] := by
  intro t nd allow hit miss
  exact grid15
    (cell t (board 585) (board 219))
    (cell t (board 585) (board 602))
    (cell t (board 585) (board 1563))
    (cell t (board 730) (board 219))
    (cell t (board 730) (board 602))
    (cell t (board 730) (board 1563))
    (cell t (board 1178) (board 219))
    (cell t (board 1178) (board 602))
    (cell t (board 1178) (board 1563))
    (cell t (board 1626) (board 219))
    (cell t (board 1626) (board 602))
    (cell t (board 1626) (board 1563))
    (makes t allow (board 585) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6) (by decide +kernel))
    (makes t allow (board 585) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6 ∨ k=8 ∨ k=14) (by decide +kernel))
    (makes t allow (board 730) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 730) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 730) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8 ∨ k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1178) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1178) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1178) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 1626) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=10 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (linked t nd allow (board 730) (board 602) (board 1178) (board 1563))
    (linked t nd allow (board 730) (board 1563) (board 1178) (board 602))
    (linked t nd allow (board 1178) (board 219) (board 1626) (board 602))
    (linked t nd allow (board 1178) (board 602) (board 1626) (board 219))

private theorem grid16 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=3 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=3 ∨ v0_1=4 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=10)
    (hit0_2 : v0_2=3 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=0)
    (hit1_2 : v1_2=0 ∨ v1_2=12 ∨ v1_2=14)
    (hit2_0 : v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=4 ∨ v2_1=13)
    (hit2_2 : v2_2=0)
    (hit3_0 : v3_0=1 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=4 ∨ v3_1=13)
    (hit3_2 : v3_2=12)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force16 : Forced [(board 585), (board 662), (board 1182), (board 1692)] [(board 222), (board 661), (board 1180)] := by
  intro t nd allow hit miss
  exact grid16
    (cell t (board 585) (board 222))
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 1180))
    (cell t (board 662) (board 222))
    (cell t (board 662) (board 661))
    (cell t (board 662) (board 1180))
    (cell t (board 1182) (board 222))
    (cell t (board 1182) (board 661))
    (cell t (board 1182) (board 1180))
    (cell t (board 1692) (board 222))
    (cell t (board 1692) (board 661))
    (cell t (board 1692) (board 1180))
    (makes t allow (board 585) (board 222) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 222) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 662) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 662) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1182) (board 222) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1182) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=4 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1182) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 1692) (board 222) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1692) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1692) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (linked t nd allow (board 585) (board 222) (board 662) (board 1180))
    (linked t nd allow (board 585) (board 1180) (board 662) (board 222))
    (linked t nd allow (board 585) (board 222) (board 1692) (board 1180))
    (linked t nd allow (board 585) (board 1180) (board 1692) (board 222))
    (linked t nd allow (board 662) (board 661) (board 1182) (board 1180))
    (linked t nd allow (board 662) (board 1180) (board 1182) (board 661))
    (linked t nd allow (board 662) (board 222) (board 1692) (board 1180))
    (linked t nd allow (board 662) (board 1180) (board 1692) (board 222))
    (linked t nd allow (board 1182) (board 222) (board 1692) (board 661))
    (linked t nd allow (board 1182) (board 661) (board 1692) (board 222))

private theorem grid17 (v0_0 v0_1 v0_2 v0_3 v0_4 v0_5 v0_6 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 v3_6 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=3)
    (hit0_2 : v0_2=3 ∨ v0_2=4 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=10)
    (hit0_3 : v0_3=1 ∨ v0_3=3 ∨ v0_3=4 ∨ v0_3=10)
    (hit0_4 : v0_4=3 ∨ v0_4=8 ∨ v0_4=10 ∨ v0_4=12 ∨ v0_4=14)
    (hit0_5 : v0_5=1 ∨ v0_5=6 ∨ v0_5=8 ∨ v0_5=14)
    (hit0_6 : v0_6=10 ∨ v0_6=14)
    (hit1_0 : v1_0=2 ∨ v1_0=12)
    (hit1_1 : v1_1=0 ∨ v1_1=5 ∨ v1_1=9)
    (hit1_2 : v1_2=0)
    (hit1_3 : v1_3=5)
    (hit1_4 : v1_4=0 ∨ v1_4=5 ∨ v1_4=12 ∨ v1_4=14)
    (hit1_5 : v1_5=2 ∨ v1_5=9 ∨ v1_5=14)
    (hit1_6 : v1_6=0 ∨ v1_6=2 ∨ v1_6=5 ∨ v1_6=14)
    (hit2_0 : v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=3 ∨ v2_1=5 ∨ v2_1=9 ∨ v2_1=13)
    (hit2_2 : v2_2=0 ∨ v2_2=3 ∨ v2_2=4 ∨ v2_2=13)
    (hit2_3 : v2_3=3 ∨ v2_3=4 ∨ v2_3=5 ∨ v2_3=13)
    (hit2_4 : v2_4=0 ∨ v2_4=3 ∨ v2_4=5)
    (hit2_5 : v2_5=9)
    (hit2_6 : v2_6=0 ∨ v2_6=5)
    (hit3_0 : v3_0=1 ∨ v3_0=2 ∨ v3_0=6 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=9 ∨ v3_1=13)
    (hit3_2 : v3_2=4 ∨ v3_2=6 ∨ v3_2=13)
    (hit3_3 : v3_3=1 ∨ v3_3=4 ∨ v3_3=13)
    (hit3_4 : v3_4=12)
    (hit3_5 : v3_5=1 ∨ v3_5=2 ∨ v3_5=6 ∨ v3_5=9)
    (hit3_6 : v3_6=2)
    (rel0_0_1_4 : v0_0=v1_4 → v0_4=v0_0 ∧ v1_0=v0_0)
    (rel0_4_1_0 : v0_4=v1_0 → v0_0=v0_4 ∧ v1_4=v0_4)
    (rel0_4_1_5 : v0_4=v1_5 → v0_5=v0_4 ∧ v1_4=v0_4)
    (rel0_5_1_4 : v0_5=v1_4 → v0_4=v0_5 ∧ v1_5=v0_5)
    (rel0_4_1_6 : v0_4=v1_6 → v0_6=v0_4 ∧ v1_4=v0_4)
    (rel0_6_1_4 : v0_6=v1_4 → v0_4=v0_6 ∧ v1_6=v0_6)
    (rel0_5_1_6 : v0_5=v1_6 → v0_6=v0_5 ∧ v1_5=v0_5)
    (rel0_6_1_5 : v0_6=v1_5 → v0_5=v0_6 ∧ v1_6=v0_6)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_1_2_3 : v0_1=v2_3 → v0_3=v0_1 ∧ v2_1=v0_1)
    (rel0_3_2_1 : v0_3=v2_1 → v0_1=v0_3 ∧ v2_3=v0_3)
    (rel0_1_2_4 : v0_1=v2_4 → v0_4=v0_1 ∧ v2_1=v0_1)
    (rel0_4_2_1 : v0_4=v2_1 → v0_1=v0_4 ∧ v2_4=v0_4)
    (rel0_2_2_3 : v0_2=v2_3 → v0_3=v0_2 ∧ v2_2=v0_2)
    (rel0_3_2_2 : v0_3=v2_2 → v0_2=v0_3 ∧ v2_3=v0_3)
    (rel0_2_2_4 : v0_2=v2_4 → v0_4=v0_2 ∧ v2_2=v0_2)
    (rel0_4_2_2 : v0_4=v2_2 → v0_2=v0_4 ∧ v2_4=v0_4)
    (rel0_3_2_4 : v0_3=v2_4 → v0_4=v0_3 ∧ v2_3=v0_3)
    (rel0_4_2_3 : v0_4=v2_3 → v0_3=v0_4 ∧ v2_4=v0_4)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel0_0_3_3 : v0_0=v3_3 → v0_3=v0_0 ∧ v3_0=v0_0)
    (rel0_3_3_0 : v0_3=v3_0 → v0_0=v0_3 ∧ v3_3=v0_3)
    (rel0_0_3_4 : v0_0=v3_4 → v0_4=v0_0 ∧ v3_0=v0_0)
    (rel0_4_3_0 : v0_4=v3_0 → v0_0=v0_4 ∧ v3_4=v0_4)
    (rel0_0_3_5 : v0_0=v3_5 → v0_5=v0_0 ∧ v3_0=v0_0)
    (rel0_5_3_0 : v0_5=v3_0 → v0_0=v0_5 ∧ v3_5=v0_5)
    (rel0_2_3_3 : v0_2=v3_3 → v0_3=v0_2 ∧ v3_2=v0_2)
    (rel0_3_3_2 : v0_3=v3_2 → v0_2=v0_3 ∧ v3_3=v0_3)
    (rel0_2_3_5 : v0_2=v3_5 → v0_5=v0_2 ∧ v3_2=v0_2)
    (rel0_5_3_2 : v0_5=v3_2 → v0_2=v0_5 ∧ v3_5=v0_5)
    (rel0_3_3_5 : v0_3=v3_5 → v0_5=v0_3 ∧ v3_3=v0_3)
    (rel0_5_3_3 : v0_5=v3_3 → v0_3=v0_5 ∧ v3_5=v0_5)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_1_2_3 : v1_1=v2_3 → v1_3=v1_1 ∧ v2_1=v1_1)
    (rel1_3_2_1 : v1_3=v2_1 → v1_1=v1_3 ∧ v2_3=v1_3)
    (rel1_1_2_4 : v1_1=v2_4 → v1_4=v1_1 ∧ v2_1=v1_1)
    (rel1_4_2_1 : v1_4=v2_1 → v1_1=v1_4 ∧ v2_4=v1_4)
    (rel1_1_2_5 : v1_1=v2_5 → v1_5=v1_1 ∧ v2_1=v1_1)
    (rel1_5_2_1 : v1_5=v2_1 → v1_1=v1_5 ∧ v2_5=v1_5)
    (rel1_1_2_6 : v1_1=v2_6 → v1_6=v1_1 ∧ v2_1=v1_1)
    (rel1_6_2_1 : v1_6=v2_1 → v1_1=v1_6 ∧ v2_6=v1_6)
    (rel1_2_2_4 : v1_2=v2_4 → v1_4=v1_2 ∧ v2_2=v1_2)
    (rel1_4_2_2 : v1_4=v2_2 → v1_2=v1_4 ∧ v2_4=v1_4)
    (rel1_2_2_6 : v1_2=v2_6 → v1_6=v1_2 ∧ v2_2=v1_2)
    (rel1_6_2_2 : v1_6=v2_2 → v1_2=v1_6 ∧ v2_6=v1_6)
    (rel1_3_2_4 : v1_3=v2_4 → v1_4=v1_3 ∧ v2_3=v1_3)
    (rel1_4_2_3 : v1_4=v2_3 → v1_3=v1_4 ∧ v2_4=v1_4)
    (rel1_3_2_6 : v1_3=v2_6 → v1_6=v1_3 ∧ v2_3=v1_3)
    (rel1_6_2_3 : v1_6=v2_3 → v1_3=v1_6 ∧ v2_6=v1_6)
    (rel1_4_2_6 : v1_4=v2_6 → v1_6=v1_4 ∧ v2_4=v1_4)
    (rel1_6_2_4 : v1_6=v2_4 → v1_4=v1_6 ∧ v2_6=v1_6)
    (rel1_0_3_4 : v1_0=v3_4 → v1_4=v1_0 ∧ v3_0=v1_0)
    (rel1_4_3_0 : v1_4=v3_0 → v1_0=v1_4 ∧ v3_4=v1_4)
    (rel1_0_3_5 : v1_0=v3_5 → v1_5=v1_0 ∧ v3_0=v1_0)
    (rel1_5_3_0 : v1_5=v3_0 → v1_0=v1_5 ∧ v3_5=v1_5)
    (rel1_0_3_6 : v1_0=v3_6 → v1_6=v1_0 ∧ v3_0=v1_0)
    (rel1_6_3_0 : v1_6=v3_0 → v1_0=v1_6 ∧ v3_6=v1_6)
    (rel1_1_3_5 : v1_1=v3_5 → v1_5=v1_1 ∧ v3_1=v1_1)
    (rel1_5_3_1 : v1_5=v3_1 → v1_1=v1_5 ∧ v3_5=v1_5)
    (rel1_5_3_6 : v1_5=v3_6 → v1_6=v1_5 ∧ v3_5=v1_5)
    (rel1_6_3_5 : v1_6=v3_5 → v1_5=v1_6 ∧ v3_6=v1_6)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_0_3_2 : v2_0=v3_2 → v2_2=v2_0 ∧ v3_0=v2_0)
    (rel2_2_3_0 : v2_2=v3_0 → v2_0=v2_2 ∧ v3_2=v2_2)
    (rel2_0_3_3 : v2_0=v3_3 → v2_3=v2_0 ∧ v3_0=v2_0)
    (rel2_3_3_0 : v2_3=v3_0 → v2_0=v2_3 ∧ v3_3=v2_3)
    (rel2_1_3_2 : v2_1=v3_2 → v2_2=v2_1 ∧ v3_1=v2_1)
    (rel2_2_3_1 : v2_2=v3_1 → v2_1=v2_2 ∧ v3_2=v2_2)
    (rel2_1_3_3 : v2_1=v3_3 → v2_3=v2_1 ∧ v3_1=v2_1)
    (rel2_3_3_1 : v2_3=v3_1 → v2_1=v2_3 ∧ v3_3=v2_3)
    (rel2_1_3_5 : v2_1=v3_5 → v2_5=v2_1 ∧ v3_1=v2_1)
    (rel2_5_3_1 : v2_5=v3_1 → v2_1=v2_5 ∧ v3_5=v2_5)
    (rel2_2_3_3 : v2_2=v3_3 → v2_3=v2_2 ∧ v3_2=v2_2)
    (rel2_3_3_2 : v2_3=v3_2 → v2_2=v2_3 ∧ v3_3=v2_3) : False := by
  bv_decide
theorem force17 : Forced [(board 585), (board 662), (board 1178), (board 1676)] [(board 219), (board 588), (board 661), (board 711), (board 1165), (board 1563), (board 1736)] := by
  intro t nd allow hit miss
  exact grid17
    (cell t (board 585) (board 219))
    (cell t (board 585) (board 588))
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 711))
    (cell t (board 585) (board 1165))
    (cell t (board 585) (board 1563))
    (cell t (board 585) (board 1736))
    (cell t (board 662) (board 219))
    (cell t (board 662) (board 588))
    (cell t (board 662) (board 661))
    (cell t (board 662) (board 711))
    (cell t (board 662) (board 1165))
    (cell t (board 662) (board 1563))
    (cell t (board 662) (board 1736))
    (cell t (board 1178) (board 219))
    (cell t (board 1178) (board 588))
    (cell t (board 1178) (board 661))
    (cell t (board 1178) (board 711))
    (cell t (board 1178) (board 1165))
    (cell t (board 1178) (board 1563))
    (cell t (board 1178) (board 1736))
    (cell t (board 1676) (board 219))
    (cell t (board 1676) (board 588))
    (cell t (board 1676) (board 661))
    (cell t (board 1676) (board 711))
    (cell t (board 1676) (board 1165))
    (cell t (board 1676) (board 1563))
    (cell t (board 1676) (board 1736))
    (makes t allow (board 585) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3) (by decide +kernel))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6 ∨ k=8 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=12) (by decide +kernel))
    (makes t allow (board 662) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5 ∨ k=9) (by decide +kernel))
    (makes t allow (board 662) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 662) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 662) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1178) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1178) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=5 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1178) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=4 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1178) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=5 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1178) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=5) (by decide +kernel))
    (makes t allow (board 1178) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 1178) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5) (by decide +kernel))
    (makes t allow (board 1676) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=6 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1676) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1676) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=6 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1676) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1676) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 1676) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=6 ∨ k=9) (by decide +kernel))
    (makes t allow (board 1676) (board 1736) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2) (by decide +kernel))
    (linked t nd allow (board 585) (board 219) (board 662) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 662) (board 219))
    (linked t nd allow (board 585) (board 1165) (board 662) (board 1563))
    (linked t nd allow (board 585) (board 1563) (board 662) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 662) (board 1736))
    (linked t nd allow (board 585) (board 1736) (board 662) (board 1165))
    (linked t nd allow (board 585) (board 1563) (board 662) (board 1736))
    (linked t nd allow (board 585) (board 1736) (board 662) (board 1563))
    (linked t nd allow (board 585) (board 588) (board 1178) (board 661))
    (linked t nd allow (board 585) (board 661) (board 1178) (board 588))
    (linked t nd allow (board 585) (board 588) (board 1178) (board 711))
    (linked t nd allow (board 585) (board 711) (board 1178) (board 588))
    (linked t nd allow (board 585) (board 588) (board 1178) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 1178) (board 588))
    (linked t nd allow (board 585) (board 661) (board 1178) (board 711))
    (linked t nd allow (board 585) (board 711) (board 1178) (board 661))
    (linked t nd allow (board 585) (board 661) (board 1178) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 1178) (board 661))
    (linked t nd allow (board 585) (board 711) (board 1178) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 1178) (board 711))
    (linked t nd allow (board 585) (board 219) (board 1676) (board 661))
    (linked t nd allow (board 585) (board 661) (board 1676) (board 219))
    (linked t nd allow (board 585) (board 219) (board 1676) (board 711))
    (linked t nd allow (board 585) (board 711) (board 1676) (board 219))
    (linked t nd allow (board 585) (board 219) (board 1676) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 1676) (board 219))
    (linked t nd allow (board 585) (board 219) (board 1676) (board 1563))
    (linked t nd allow (board 585) (board 1563) (board 1676) (board 219))
    (linked t nd allow (board 585) (board 661) (board 1676) (board 711))
    (linked t nd allow (board 585) (board 711) (board 1676) (board 661))
    (linked t nd allow (board 585) (board 661) (board 1676) (board 1563))
    (linked t nd allow (board 585) (board 1563) (board 1676) (board 661))
    (linked t nd allow (board 585) (board 711) (board 1676) (board 1563))
    (linked t nd allow (board 585) (board 1563) (board 1676) (board 711))
    (linked t nd allow (board 662) (board 588) (board 1178) (board 661))
    (linked t nd allow (board 662) (board 661) (board 1178) (board 588))
    (linked t nd allow (board 662) (board 588) (board 1178) (board 711))
    (linked t nd allow (board 662) (board 711) (board 1178) (board 588))
    (linked t nd allow (board 662) (board 588) (board 1178) (board 1165))
    (linked t nd allow (board 662) (board 1165) (board 1178) (board 588))
    (linked t nd allow (board 662) (board 588) (board 1178) (board 1563))
    (linked t nd allow (board 662) (board 1563) (board 1178) (board 588))
    (linked t nd allow (board 662) (board 588) (board 1178) (board 1736))
    (linked t nd allow (board 662) (board 1736) (board 1178) (board 588))
    (linked t nd allow (board 662) (board 661) (board 1178) (board 1165))
    (linked t nd allow (board 662) (board 1165) (board 1178) (board 661))
    (linked t nd allow (board 662) (board 661) (board 1178) (board 1736))
    (linked t nd allow (board 662) (board 1736) (board 1178) (board 661))
    (linked t nd allow (board 662) (board 711) (board 1178) (board 1165))
    (linked t nd allow (board 662) (board 1165) (board 1178) (board 711))
    (linked t nd allow (board 662) (board 711) (board 1178) (board 1736))
    (linked t nd allow (board 662) (board 1736) (board 1178) (board 711))
    (linked t nd allow (board 662) (board 1165) (board 1178) (board 1736))
    (linked t nd allow (board 662) (board 1736) (board 1178) (board 1165))
    (linked t nd allow (board 662) (board 219) (board 1676) (board 1165))
    (linked t nd allow (board 662) (board 1165) (board 1676) (board 219))
    (linked t nd allow (board 662) (board 219) (board 1676) (board 1563))
    (linked t nd allow (board 662) (board 1563) (board 1676) (board 219))
    (linked t nd allow (board 662) (board 219) (board 1676) (board 1736))
    (linked t nd allow (board 662) (board 1736) (board 1676) (board 219))
    (linked t nd allow (board 662) (board 588) (board 1676) (board 1563))
    (linked t nd allow (board 662) (board 1563) (board 1676) (board 588))
    (linked t nd allow (board 662) (board 1563) (board 1676) (board 1736))
    (linked t nd allow (board 662) (board 1736) (board 1676) (board 1563))
    (linked t nd allow (board 1178) (board 219) (board 1676) (board 588))
    (linked t nd allow (board 1178) (board 588) (board 1676) (board 219))
    (linked t nd allow (board 1178) (board 219) (board 1676) (board 661))
    (linked t nd allow (board 1178) (board 661) (board 1676) (board 219))
    (linked t nd allow (board 1178) (board 219) (board 1676) (board 711))
    (linked t nd allow (board 1178) (board 711) (board 1676) (board 219))
    (linked t nd allow (board 1178) (board 588) (board 1676) (board 661))
    (linked t nd allow (board 1178) (board 661) (board 1676) (board 588))
    (linked t nd allow (board 1178) (board 588) (board 1676) (board 711))
    (linked t nd allow (board 1178) (board 711) (board 1676) (board 588))
    (linked t nd allow (board 1178) (board 588) (board 1676) (board 1563))
    (linked t nd allow (board 1178) (board 1563) (board 1676) (board 588))
    (linked t nd allow (board 1178) (board 661) (board 1676) (board 711))
    (linked t nd allow (board 1178) (board 711) (board 1676) (board 661))

private theorem grid18 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 : BitVec 4)
    (hit0_0 : v0_0=3 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=3 ∨ v0_1=4 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=10)
    (hit0_2 : v0_2=6 ∨ v0_2=10)
    (hit0_3 : v0_3=1 ∨ v0_3=4 ∨ v0_3=6 ∨ v0_3=8 ∨ v0_3=10 ∨ v0_3=12 ∨ v0_3=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=4)
    (hit1_2 : v1_2=2)
    (hit1_3 : v1_3=1 ∨ v1_3=2 ∨ v1_3=4 ∨ v1_3=12 ∨ v1_3=14)
    (hit2_0 : v2_0=0 ∨ v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=4 ∨ v2_1=13)
    (hit2_2 : v2_2=0 ∨ v2_2=2 ∨ v2_2=13)
    (hit2_3 : v2_3=2 ∨ v2_3=4)
    (hit3_0 : v3_0=0 ∨ v3_0=3 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=0 ∨ v3_1=3 ∨ v3_1=13)
    (hit3_2 : v3_2=0 ∨ v3_2=13)
    (hit3_3 : v3_3=12)
    (rel0_0_1_3 : v0_0=v1_3 → v0_3=v0_0 ∧ v1_0=v0_0)
    (rel0_3_1_0 : v0_3=v1_0 → v0_0=v0_3 ∧ v1_3=v0_3)
    (rel0_1_1_3 : v0_1=v1_3 → v0_3=v0_1 ∧ v1_1=v0_1)
    (rel0_3_1_1 : v0_3=v1_1 → v0_1=v0_3 ∧ v1_3=v0_3)
    (rel0_1_2_3 : v0_1=v2_3 → v0_3=v0_1 ∧ v2_1=v0_1)
    (rel0_3_2_1 : v0_3=v2_1 → v0_1=v0_3 ∧ v2_3=v0_3)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel0_0_3_3 : v0_0=v3_3 → v0_3=v0_0 ∧ v3_0=v0_0)
    (rel0_3_3_0 : v0_3=v3_0 → v0_0=v0_3 ∧ v3_3=v0_3)
    (rel1_1_2_3 : v1_1=v2_3 → v1_3=v1_1 ∧ v2_1=v1_1)
    (rel1_3_2_1 : v1_3=v2_1 → v1_1=v1_3 ∧ v2_3=v1_3)
    (rel1_2_2_3 : v1_2=v2_3 → v1_3=v1_2 ∧ v2_2=v1_2)
    (rel1_3_2_2 : v1_3=v2_2 → v1_2=v1_3 ∧ v2_3=v1_3)
    (rel1_0_3_3 : v1_0=v3_3 → v1_3=v1_0 ∧ v3_0=v1_0)
    (rel1_3_3_0 : v1_3=v3_0 → v1_0=v1_3 ∧ v3_3=v1_3)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_0_3_2 : v2_0=v3_2 → v2_2=v2_0 ∧ v3_0=v2_0)
    (rel2_2_3_0 : v2_2=v3_0 → v2_0=v2_2 ∧ v3_2=v2_2)
    (rel2_1_3_2 : v2_1=v3_2 → v2_2=v2_1 ∧ v3_1=v2_1)
    (rel2_2_3_1 : v2_2=v3_1 → v2_1=v2_2 ∧ v3_2=v2_2) : False := by
  bv_decide
theorem force18 : Forced [(board 585), (board 668), (board 1182), (board 1682)] [(board 221), (board 661), (board 728), (board 1170)] := by
  intro t nd allow hit miss
  exact grid18
    (cell t (board 585) (board 221))
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 728))
    (cell t (board 585) (board 1170))
    (cell t (board 668) (board 221))
    (cell t (board 668) (board 661))
    (cell t (board 668) (board 728))
    (cell t (board 668) (board 1170))
    (cell t (board 1182) (board 221))
    (cell t (board 1182) (board 661))
    (cell t (board 1182) (board 728))
    (cell t (board 1182) (board 1170))
    (cell t (board 1682) (board 221))
    (cell t (board 1682) (board 661))
    (cell t (board 1682) (board 728))
    (cell t (board 1682) (board 1170))
    (makes t allow (board 585) (board 221) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 668) (board 221) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 668) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 668) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2) (by decide +kernel))
    (makes t allow (board 668) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=4 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1182) (board 221) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1182) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=4 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1182) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1182) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=4) (by decide +kernel))
    (makes t allow (board 1682) (board 221) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1682) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1682) (board 728) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1682) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (linked t nd allow (board 585) (board 221) (board 668) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 668) (board 221))
    (linked t nd allow (board 585) (board 661) (board 668) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 668) (board 661))
    (linked t nd allow (board 585) (board 661) (board 1182) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1182) (board 661))
    (linked t nd allow (board 585) (board 221) (board 1682) (board 661))
    (linked t nd allow (board 585) (board 661) (board 1682) (board 221))
    (linked t nd allow (board 585) (board 221) (board 1682) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1682) (board 221))
    (linked t nd allow (board 668) (board 661) (board 1182) (board 1170))
    (linked t nd allow (board 668) (board 1170) (board 1182) (board 661))
    (linked t nd allow (board 668) (board 728) (board 1182) (board 1170))
    (linked t nd allow (board 668) (board 1170) (board 1182) (board 728))
    (linked t nd allow (board 668) (board 221) (board 1682) (board 1170))
    (linked t nd allow (board 668) (board 1170) (board 1682) (board 221))
    (linked t nd allow (board 1182) (board 221) (board 1682) (board 661))
    (linked t nd allow (board 1182) (board 661) (board 1682) (board 221))
    (linked t nd allow (board 1182) (board 221) (board 1682) (board 728))
    (linked t nd allow (board 1182) (board 728) (board 1682) (board 221))
    (linked t nd allow (board 1182) (board 661) (board 1682) (board 728))
    (linked t nd allow (board 1182) (board 728) (board 1682) (board 661))

private theorem grid19 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=3 ∨ v0_0=6 ∨ v0_0=8)
    (hit0_1 : v0_1=3)
    (hit0_2 : v0_2=3 ∨ v0_2=4 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=10)
    (hit0_3 : v0_3=1 ∨ v0_3=3 ∨ v0_3=4 ∨ v0_3=10)
    (hit1_0 : v1_0=1 ∨ v1_0=8)
    (hit1_1 : v1_1=5)
    (hit1_2 : v1_2=4 ∨ v1_2=8 ∨ v1_2=10)
    (hit1_3 : v1_3=1 ∨ v1_3=4 ∨ v1_3=5 ∨ v1_3=10)
    (hit2_0 : v2_0=9)
    (hit2_1 : v2_1=0 ∨ v2_1=5 ∨ v2_1=9)
    (hit2_2 : v2_2=0)
    (hit2_3 : v2_3=5)
    (hit3_0 : v3_0=6 ∨ v3_0=8 ∨ v3_0=9)
    (hit3_1 : v3_1=0 ∨ v3_1=9)
    (hit3_2 : v3_2=0 ∨ v3_2=4 ∨ v3_2=6 ∨ v3_2=8)
    (hit3_3 : v3_3=4)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_0_1_3 : v0_0=v1_3 → v0_3=v0_0 ∧ v1_0=v0_0)
    (rel0_3_1_0 : v0_3=v1_0 → v0_0=v0_3 ∧ v1_3=v0_3)
    (rel0_2_1_3 : v0_2=v1_3 → v0_3=v0_2 ∧ v1_2=v0_2)
    (rel0_3_1_2 : v0_3=v1_2 → v0_2=v0_3 ∧ v1_3=v0_3)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel0_2_3_3 : v0_2=v3_3 → v0_3=v0_2 ∧ v3_2=v0_2)
    (rel0_3_3_2 : v0_3=v3_2 → v0_2=v0_3 ∧ v3_3=v0_3)
    (rel1_1_2_3 : v1_1=v2_3 → v1_3=v1_1 ∧ v2_1=v1_1)
    (rel1_3_2_1 : v1_3=v2_1 → v1_1=v1_3 ∧ v2_3=v1_3)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel1_2_3_3 : v1_2=v3_3 → v1_3=v1_2 ∧ v3_2=v1_2)
    (rel1_3_3_2 : v1_3=v3_2 → v1_2=v1_3 ∧ v3_3=v1_3)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_1_3_2 : v2_1=v3_2 → v2_2=v2_1 ∧ v3_1=v2_1)
    (rel2_2_3_1 : v2_2=v3_1 → v2_1=v2_2 ∧ v3_2=v2_2) : False := by
  bv_decide
theorem force19 : Forced [(board 585), (board 604), (board 662), (board 718)] [(board 543), (board 588), (board 661), (board 711)] := by
  intro t nd allow hit miss
  exact grid19
    (cell t (board 585) (board 543))
    (cell t (board 585) (board 588))
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 711))
    (cell t (board 604) (board 543))
    (cell t (board 604) (board 588))
    (cell t (board 604) (board 661))
    (cell t (board 604) (board 711))
    (cell t (board 662) (board 543))
    (cell t (board 662) (board 588))
    (cell t (board 662) (board 661))
    (cell t (board 662) (board 711))
    (cell t (board 718) (board 543))
    (cell t (board 718) (board 588))
    (cell t (board 718) (board 661))
    (cell t (board 718) (board 711))
    (makes t allow (board 585) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3) (by decide +kernel))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=10) (by decide +kernel))
    (makes t allow (board 604) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=8) (by decide +kernel))
    (makes t allow (board 604) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 604) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 604) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=5 ∨ k=10) (by decide +kernel))
    (makes t allow (board 662) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 662) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5 ∨ k=9) (by decide +kernel))
    (makes t allow (board 662) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 662) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 718) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=8 ∨ k=9) (by decide +kernel))
    (makes t allow (board 718) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9) (by decide +kernel))
    (makes t allow (board 718) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=4 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 718) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (linked t nd allow (board 585) (board 543) (board 604) (board 661))
    (linked t nd allow (board 585) (board 661) (board 604) (board 543))
    (linked t nd allow (board 585) (board 543) (board 604) (board 711))
    (linked t nd allow (board 585) (board 711) (board 604) (board 543))
    (linked t nd allow (board 585) (board 661) (board 604) (board 711))
    (linked t nd allow (board 585) (board 711) (board 604) (board 661))
    (linked t nd allow (board 585) (board 543) (board 718) (board 661))
    (linked t nd allow (board 585) (board 661) (board 718) (board 543))
    (linked t nd allow (board 585) (board 661) (board 718) (board 711))
    (linked t nd allow (board 585) (board 711) (board 718) (board 661))
    (linked t nd allow (board 604) (board 588) (board 662) (board 711))
    (linked t nd allow (board 604) (board 711) (board 662) (board 588))
    (linked t nd allow (board 604) (board 543) (board 718) (board 661))
    (linked t nd allow (board 604) (board 661) (board 718) (board 543))
    (linked t nd allow (board 604) (board 661) (board 718) (board 711))
    (linked t nd allow (board 604) (board 711) (board 718) (board 661))
    (linked t nd allow (board 662) (board 543) (board 718) (board 588))
    (linked t nd allow (board 662) (board 588) (board 718) (board 543))
    (linked t nd allow (board 662) (board 588) (board 718) (board 661))
    (linked t nd allow (board 662) (board 661) (board 718) (board 588))

private theorem grid20 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=6)
    (hit0_1 : v0_1=1 ∨ v0_1=10)
    (hit0_2 : v0_2=1 ∨ v0_2=14)
    (hit1_0 : v1_0=9)
    (hit1_1 : v1_1=5)
    (hit1_2 : v1_2=5 ∨ v1_2=9 ∨ v1_2=14)
    (hit2_0 : v2_0=13)
    (hit2_1 : v2_1=5 ∨ v2_1=10 ∨ v2_1=13)
    (hit2_2 : v2_2=5)
    (hit3_0 : v3_0=6 ∨ v3_0=9 ∨ v3_0=13)
    (hit3_1 : v3_1=13)
    (hit3_2 : v3_2=9)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force20 : Forced [(board 585), (board 730), (board 1626), (board 1738)] [(board 602), (board 714), (board 1610)] := by
  intro t nd allow hit miss
  exact grid20
    (cell t (board 585) (board 602))
    (cell t (board 585) (board 714))
    (cell t (board 585) (board 1610))
    (cell t (board 730) (board 602))
    (cell t (board 730) (board 714))
    (cell t (board 730) (board 1610))
    (cell t (board 1626) (board 602))
    (cell t (board 1626) (board 714))
    (cell t (board 1626) (board 1610))
    (cell t (board 1738) (board 602))
    (cell t (board 1738) (board 714))
    (cell t (board 1738) (board 1610))
    (makes t allow (board 585) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6) (by decide +kernel))
    (makes t allow (board 585) (board 714) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1610) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=14) (by decide +kernel))
    (makes t allow (board 730) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 730) (board 714) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 730) (board 1610) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1626) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 714) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=10 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 1610) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 1738) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1738) (board 714) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1738) (board 1610) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (linked t nd allow (board 730) (board 714) (board 1626) (board 1610))
    (linked t nd allow (board 730) (board 1610) (board 1626) (board 714))
    (linked t nd allow (board 730) (board 602) (board 1738) (board 1610))
    (linked t nd allow (board 730) (board 1610) (board 1738) (board 602))
    (linked t nd allow (board 1626) (board 602) (board 1738) (board 714))
    (linked t nd allow (board 1626) (board 714) (board 1738) (board 602))

private theorem grid21 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=3 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=1 ∨ v0_1=6)
    (hit0_2 : v0_2=1 ∨ v0_2=3 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=14)
    (hit1_0 : v1_0=3 ∨ v1_0=12)
    (hit1_1 : v1_1=9)
    (hit1_2 : v1_2=3 ∨ v1_2=8 ∨ v1_2=9 ∨ v1_2=14)
    (hit2_0 : v2_0=13)
    (hit2_1 : v2_1=2 ∨ v2_1=9 ∨ v2_1=13)
    (hit2_2 : v2_2=9)
    (hit3_0 : v3_0=3 ∨ v3_0=10 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=13)
    (hit3_2 : v3_2=3 ∨ v3_2=8)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force21 : Forced [(board 585), (board 730), (board 1182), (board 1626)] [(board 222), (board 602), (board 1566)] := by
  intro t nd allow hit miss
  exact grid21
    (cell t (board 585) (board 222))
    (cell t (board 585) (board 602))
    (cell t (board 585) (board 1566))
    (cell t (board 730) (board 222))
    (cell t (board 730) (board 602))
    (cell t (board 730) (board 1566))
    (cell t (board 1182) (board 222))
    (cell t (board 1182) (board 602))
    (cell t (board 1182) (board 1566))
    (cell t (board 1626) (board 222))
    (cell t (board 1626) (board 602))
    (cell t (board 1626) (board 1566))
    (makes t allow (board 585) (board 222) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6) (by decide +kernel))
    (makes t allow (board 585) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=8 ∨ k=14) (by decide +kernel))
    (makes t allow (board 730) (board 222) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=12) (by decide +kernel))
    (makes t allow (board 730) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 730) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=8 ∨ k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1182) (board 222) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1182) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1182) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 1626) (board 222) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=10 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=8) (by decide +kernel))
    (linked t nd allow (board 585) (board 222) (board 730) (board 1566))
    (linked t nd allow (board 585) (board 1566) (board 730) (board 222))
    (linked t nd allow (board 585) (board 222) (board 1626) (board 1566))
    (linked t nd allow (board 585) (board 1566) (board 1626) (board 222))
    (linked t nd allow (board 730) (board 602) (board 1182) (board 1566))
    (linked t nd allow (board 730) (board 1566) (board 1182) (board 602))
    (linked t nd allow (board 730) (board 222) (board 1626) (board 1566))
    (linked t nd allow (board 730) (board 1566) (board 1626) (board 222))
    (linked t nd allow (board 1182) (board 222) (board 1626) (board 602))
    (linked t nd allow (board 1182) (board 602) (board 1626) (board 222))

private theorem grid22 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=3 ∨ v0_1=4 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=10)
    (hit0_2 : v0_2=1 ∨ v0_2=4 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit0_3 : v0_3=6 ∨ v0_3=10 ∨ v0_3=14)
    (hit1_0 : v1_0=2 ∨ v1_0=12)
    (hit1_1 : v1_1=0)
    (hit1_2 : v1_2=2 ∨ v1_2=12 ∨ v1_2=14)
    (hit1_3 : v1_3=0 ∨ v1_3=2 ∨ v1_3=14)
    (hit2_0 : v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=3 ∨ v2_1=4 ∨ v2_1=13)
    (hit2_2 : v2_2=4)
    (hit2_3 : v2_3=0)
    (hit3_0 : v3_0=1 ∨ v3_0=2 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=4 ∨ v3_1=13)
    (hit3_2 : v3_2=1 ∨ v3_2=2 ∨ v3_2=4 ∨ v3_2=12)
    (hit3_3 : v3_3=2)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_2_1_3 : v0_2=v1_3 → v0_3=v0_2 ∧ v1_2=v0_2)
    (rel0_3_1_2 : v0_3=v1_2 → v0_2=v0_3 ∧ v1_3=v0_3)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel0_1_3_2 : v0_1=v3_2 → v0_2=v0_1 ∧ v3_1=v0_1)
    (rel0_2_3_1 : v0_2=v3_1 → v0_1=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_3 : v1_1=v2_3 → v1_3=v1_1 ∧ v2_1=v1_1)
    (rel1_3_2_1 : v1_3=v2_1 → v1_1=v1_3 ∧ v2_3=v1_3)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel1_0_3_3 : v1_0=v3_3 → v1_3=v1_0 ∧ v3_0=v1_0)
    (rel1_3_3_0 : v1_3=v3_0 → v1_0=v1_3 ∧ v3_3=v1_3)
    (rel1_2_3_3 : v1_2=v3_3 → v1_3=v1_2 ∧ v3_2=v1_2)
    (rel1_3_3_2 : v1_3=v3_2 → v1_2=v1_3 ∧ v3_3=v1_3)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_1_3_2 : v2_1=v3_2 → v2_2=v2_1 ∧ v3_1=v2_1)
    (rel2_2_3_1 : v2_2=v3_1 → v2_1=v2_2 ∧ v3_2=v2_2) : False := by
  bv_decide
theorem force22 : Forced [(board 585), (board 662), (board 1178), (board 1692)] [(board 219), (board 661), (board 1170), (board 1752)] := by
  intro t nd allow hit miss
  exact grid22
    (cell t (board 585) (board 219))
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 1170))
    (cell t (board 585) (board 1752))
    (cell t (board 662) (board 219))
    (cell t (board 662) (board 661))
    (cell t (board 662) (board 1170))
    (cell t (board 662) (board 1752))
    (cell t (board 1178) (board 219))
    (cell t (board 1178) (board 661))
    (cell t (board 1178) (board 1170))
    (cell t (board 1178) (board 1752))
    (cell t (board 1692) (board 219))
    (cell t (board 1692) (board 661))
    (cell t (board 1692) (board 1170))
    (cell t (board 1692) (board 1752))
    (makes t allow (board 585) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=12) (by decide +kernel))
    (makes t allow (board 662) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 662) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1178) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1178) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=4 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1178) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 1178) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 1692) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1692) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1692) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=4 ∨ k=12) (by decide +kernel))
    (makes t allow (board 1692) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2) (by decide +kernel))
    (linked t nd allow (board 585) (board 219) (board 662) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 662) (board 219))
    (linked t nd allow (board 585) (board 1170) (board 662) (board 1752))
    (linked t nd allow (board 585) (board 1752) (board 662) (board 1170))
    (linked t nd allow (board 585) (board 661) (board 1178) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1178) (board 661))
    (linked t nd allow (board 585) (board 219) (board 1692) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1692) (board 219))
    (linked t nd allow (board 585) (board 661) (board 1692) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1692) (board 661))
    (linked t nd allow (board 662) (board 661) (board 1178) (board 1752))
    (linked t nd allow (board 662) (board 1752) (board 1178) (board 661))
    (linked t nd allow (board 662) (board 219) (board 1692) (board 1170))
    (linked t nd allow (board 662) (board 1170) (board 1692) (board 219))
    (linked t nd allow (board 662) (board 219) (board 1692) (board 1752))
    (linked t nd allow (board 662) (board 1752) (board 1692) (board 219))
    (linked t nd allow (board 662) (board 1170) (board 1692) (board 1752))
    (linked t nd allow (board 662) (board 1752) (board 1692) (board 1170))
    (linked t nd allow (board 1178) (board 219) (board 1692) (board 661))
    (linked t nd allow (board 1178) (board 661) (board 1692) (board 219))
    (linked t nd allow (board 1178) (board 661) (board 1692) (board 1170))
    (linked t nd allow (board 1178) (board 1170) (board 1692) (board 661))

private theorem grid23 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=3 ∨ v0_0=6 ∨ v0_0=8)
    (hit0_1 : v0_1=1 ∨ v0_1=3 ∨ v0_1=4 ∨ v0_1=10)
    (hit0_2 : v0_2=1 ∨ v0_2=14)
    (hit1_0 : v1_0=9)
    (hit1_1 : v1_1=5)
    (hit1_2 : v1_2=2 ∨ v1_2=5 ∨ v1_2=9 ∨ v1_2=14)
    (hit2_0 : v2_0=3 ∨ v2_0=8 ∨ v2_0=13)
    (hit2_1 : v2_1=3 ∨ v2_1=4 ∨ v2_1=5 ∨ v2_1=10 ∨ v2_1=13)
    (hit2_2 : v2_2=5)
    (hit3_0 : v3_0=3 ∨ v3_0=6 ∨ v3_0=8 ∨ v3_0=9 ∨ v3_0=13)
    (hit3_1 : v3_1=3 ∨ v3_1=4 ∨ v3_1=13)
    (hit3_2 : v3_2=9)
    (rel0_0_2_1 : v0_0=v2_1 → v0_1=v0_0 ∧ v2_0=v0_0)
    (rel0_1_2_0 : v0_1=v2_0 → v0_0=v0_1 ∧ v2_1=v0_1)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force23 : Forced [(board 585), (board 662), (board 1626), (board 1738)] [(board 543), (board 711), (board 1610)] := by
  intro t nd allow hit miss
  exact grid23
    (cell t (board 585) (board 543))
    (cell t (board 585) (board 711))
    (cell t (board 585) (board 1610))
    (cell t (board 662) (board 543))
    (cell t (board 662) (board 711))
    (cell t (board 662) (board 1610))
    (cell t (board 1626) (board 543))
    (cell t (board 1626) (board 711))
    (cell t (board 1626) (board 1610))
    (cell t (board 1738) (board 543))
    (cell t (board 1738) (board 711))
    (cell t (board 1738) (board 1610))
    (makes t allow (board 585) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1610) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 662) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 662) (board 1610) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=5 ∨ k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1626) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=8 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=5 ∨ k=10 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 1610) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 1738) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=8 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1738) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1738) (board 1610) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (linked t nd allow (board 585) (board 543) (board 1626) (board 711))
    (linked t nd allow (board 585) (board 711) (board 1626) (board 543))
    (linked t nd allow (board 585) (board 543) (board 1738) (board 711))
    (linked t nd allow (board 585) (board 711) (board 1738) (board 543))
    (linked t nd allow (board 662) (board 711) (board 1626) (board 1610))
    (linked t nd allow (board 662) (board 1610) (board 1626) (board 711))
    (linked t nd allow (board 662) (board 543) (board 1738) (board 1610))
    (linked t nd allow (board 662) (board 1610) (board 1738) (board 543))
    (linked t nd allow (board 1626) (board 543) (board 1738) (board 711))
    (linked t nd allow (board 1626) (board 711) (board 1738) (board 543))

private theorem grid24 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=4 ∨ v0_0=6 ∨ v0_0=8 ∨ v0_0=10 ∨ v0_0=12 ∨ v0_0=14)
    (hit0_1 : v0_1=3 ∨ v0_1=4 ∨ v0_1=6 ∨ v0_1=10 ∨ v0_1=12 ∨ v0_1=14)
    (hit0_2 : v0_2=6 ∨ v0_2=10 ∨ v0_2=14)
    (hit1_0 : v1_0=4)
    (hit1_1 : v1_1=0 ∨ v1_1=3 ∨ v1_1=4)
    (hit1_2 : v1_2=0)
    (hit2_0 : v2_0=2 ∨ v2_0=8)
    (hit2_1 : v2_1=0)
    (hit2_2 : v2_2=0 ∨ v2_2=2)
    (hit3_0 : v3_0=1 ∨ v3_0=2 ∨ v3_0=4 ∨ v3_0=8)
    (hit3_1 : v3_1=4)
    (hit3_2 : v3_2=2)
    (rel0_0_1_1 : v0_0=v1_1 → v0_1=v0_0 ∧ v1_0=v0_0)
    (rel0_1_1_0 : v0_1=v1_0 → v0_0=v0_1 ∧ v1_1=v0_1)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_1 : v1_0=v3_1 → v1_1=v1_0 ∧ v3_0=v1_0)
    (rel1_1_3_0 : v1_1=v3_0 → v1_0=v1_1 ∧ v3_1=v1_1)
    (rel2_0_3_2 : v2_0=v3_2 → v2_2=v2_0 ∧ v3_0=v2_0)
    (rel2_2_3_0 : v2_2=v3_0 → v2_0=v2_2 ∧ v3_2=v2_2) : False := by
  bv_decide
theorem force24 : Forced [(board 585), (board 1178), (board 1238), (board 1244)] [(board 1170), (board 1236), (board 1752)] := by
  intro t nd allow hit miss
  exact grid24
    (cell t (board 585) (board 1170))
    (cell t (board 585) (board 1236))
    (cell t (board 585) (board 1752))
    (cell t (board 1178) (board 1170))
    (cell t (board 1178) (board 1236))
    (cell t (board 1178) (board 1752))
    (cell t (board 1238) (board 1170))
    (cell t (board 1238) (board 1236))
    (cell t (board 1238) (board 1752))
    (cell t (board 1244) (board 1170))
    (cell t (board 1244) (board 1236))
    (cell t (board 1244) (board 1752))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1236) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1178) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 1178) (board 1236) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=4) (by decide +kernel))
    (makes t allow (board 1178) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 1238) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=8) (by decide +kernel))
    (makes t allow (board 1238) (board 1236) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 1238) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2) (by decide +kernel))
    (makes t allow (board 1244) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=4 ∨ k=8) (by decide +kernel))
    (makes t allow (board 1244) (board 1236) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 1244) (board 1752) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2) (by decide +kernel))
    (linked t nd allow (board 585) (board 1170) (board 1178) (board 1236))
    (linked t nd allow (board 585) (board 1236) (board 1178) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1244) (board 1236))
    (linked t nd allow (board 585) (board 1236) (board 1244) (board 1170))
    (linked t nd allow (board 1178) (board 1236) (board 1238) (board 1752))
    (linked t nd allow (board 1178) (board 1752) (board 1238) (board 1236))
    (linked t nd allow (board 1178) (board 1170) (board 1244) (board 1236))
    (linked t nd allow (board 1178) (board 1236) (board 1244) (board 1170))
    (linked t nd allow (board 1238) (board 1170) (board 1244) (board 1752))
    (linked t nd allow (board 1238) (board 1752) (board 1244) (board 1170))

private theorem grid25 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=3 ∨ v0_0=6 ∨ v0_0=12)
    (hit0_1 : v0_1=3 ∨ v0_1=6 ∨ v0_1=8)
    (hit0_2 : v0_2=1 ∨ v0_2=4 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=8)
    (hit1_2 : v1_2=1 ∨ v1_2=2 ∨ v1_2=4 ∨ v1_2=8 ∨ v1_2=10 ∨ v1_2=12 ∨ v1_2=14)
    (hit2_0 : v2_0=0 ∨ v2_0=3 ∨ v2_0=9 ∨ v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=3 ∨ v2_1=8 ∨ v2_1=9 ∨ v2_1=13)
    (hit2_2 : v2_2=8)
    (hit3_0 : v3_0=0 ∨ v3_0=3 ∨ v3_0=9 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=0 ∨ v3_1=3 ∨ v3_1=9 ∨ v3_1=13)
    (hit3_2 : v3_2=12)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_0_2_1 : v0_0=v2_1 → v0_1=v0_0 ∧ v2_0=v0_0)
    (rel0_1_2_0 : v0_1=v2_0 → v0_0=v0_1 ∧ v2_1=v0_1)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force25 : Forced [(board 585), (board 604), (board 1234), (board 1682)] [(board 93), (board 541), (board 1170)] := by
  intro t nd allow hit miss
  exact grid25
    (cell t (board 585) (board 93))
    (cell t (board 585) (board 541))
    (cell t (board 585) (board 1170))
    (cell t (board 604) (board 93))
    (cell t (board 604) (board 541))
    (cell t (board 604) (board 1170))
    (cell t (board 1234) (board 93))
    (cell t (board 1234) (board 541))
    (cell t (board 1234) (board 1170))
    (cell t (board 1682) (board 93))
    (cell t (board 1682) (board 541))
    (cell t (board 1682) (board 1170))
    (makes t allow (board 585) (board 93) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 541) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 604) (board 93) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 604) (board 541) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 604) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=4 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1234) (board 93) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 541) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=8 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1682) (board 93) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=9 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1682) (board 541) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1682) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (linked t nd allow (board 585) (board 93) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 93))
    (linked t nd allow (board 585) (board 541) (board 604) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 604) (board 541))
    (linked t nd allow (board 585) (board 93) (board 1234) (board 541))
    (linked t nd allow (board 585) (board 541) (board 1234) (board 93))
    (linked t nd allow (board 585) (board 541) (board 1234) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1234) (board 541))
    (linked t nd allow (board 585) (board 93) (board 1682) (board 541))
    (linked t nd allow (board 585) (board 541) (board 1682) (board 93))
    (linked t nd allow (board 585) (board 93) (board 1682) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1682) (board 93))
    (linked t nd allow (board 604) (board 541) (board 1234) (board 1170))
    (linked t nd allow (board 604) (board 1170) (board 1234) (board 541))
    (linked t nd allow (board 604) (board 93) (board 1682) (board 1170))
    (linked t nd allow (board 604) (board 1170) (board 1682) (board 93))
    (linked t nd allow (board 1234) (board 93) (board 1682) (board 541))
    (linked t nd allow (board 1234) (board 541) (board 1682) (board 93))

private theorem grid26 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=3 ∨ v0_0=6 ∨ v0_0=12)
    (hit0_1 : v0_1=1 ∨ v0_1=3 ∨ v0_1=6 ∨ v0_1=8)
    (hit0_2 : v0_2=1 ∨ v0_2=4 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=8)
    (hit1_2 : v1_2=2 ∨ v1_2=4 ∨ v1_2=8 ∨ v1_2=10 ∨ v1_2=12 ∨ v1_2=14)
    (hit2_0 : v2_0=3 ∨ v2_0=9 ∨ v2_0=13)
    (hit2_1 : v2_1=3 ∨ v2_1=8 ∨ v2_1=9 ∨ v2_1=13)
    (hit2_2 : v2_2=8)
    (hit3_0 : v3_0=3 ∨ v3_0=9 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=3 ∨ v3_1=9 ∨ v3_1=13)
    (hit3_2 : v3_2=12)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_0_2_1 : v0_0=v2_1 → v0_1=v0_0 ∧ v2_0=v0_0)
    (rel0_1_2_0 : v0_1=v2_0 → v0_0=v0_1 ∧ v2_1=v0_1)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force26 : Forced [(board 585), (board 606), (board 1234), (board 1682)] [(board 95), (board 543), (board 1170)] := by
  intro t nd allow hit miss
  exact grid26
    (cell t (board 585) (board 95))
    (cell t (board 585) (board 543))
    (cell t (board 585) (board 1170))
    (cell t (board 606) (board 95))
    (cell t (board 606) (board 543))
    (cell t (board 606) (board 1170))
    (cell t (board 1234) (board 95))
    (cell t (board 1234) (board 543))
    (cell t (board 1234) (board 1170))
    (cell t (board 1682) (board 95))
    (cell t (board 1682) (board 543))
    (cell t (board 1682) (board 1170))
    (makes t allow (board 585) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 606) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 606) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 606) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=4 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1234) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=8 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1682) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=9 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1682) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1682) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (linked t nd allow (board 585) (board 95) (board 606) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 606) (board 95))
    (linked t nd allow (board 585) (board 543) (board 606) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 606) (board 543))
    (linked t nd allow (board 585) (board 95) (board 1234) (board 543))
    (linked t nd allow (board 585) (board 543) (board 1234) (board 95))
    (linked t nd allow (board 585) (board 543) (board 1234) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1234) (board 543))
    (linked t nd allow (board 585) (board 95) (board 1682) (board 543))
    (linked t nd allow (board 585) (board 543) (board 1682) (board 95))
    (linked t nd allow (board 585) (board 95) (board 1682) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1682) (board 95))
    (linked t nd allow (board 606) (board 543) (board 1234) (board 1170))
    (linked t nd allow (board 606) (board 1170) (board 1234) (board 543))
    (linked t nd allow (board 606) (board 95) (board 1682) (board 1170))
    (linked t nd allow (board 606) (board 1170) (board 1682) (board 95))
    (linked t nd allow (board 1234) (board 95) (board 1682) (board 543))
    (linked t nd allow (board 1234) (board 543) (board 1682) (board 95))

private theorem grid27 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 : BitVec 4)
    (hit0_0 : v0_0=3)
    (hit0_1 : v0_1=1 ∨ v0_1=3 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=14)
    (hit0_2 : v0_2=3 ∨ v0_2=4 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=10 ∨ v0_2=14)
    (hit0_3 : v0_3=1 ∨ v0_3=3 ∨ v0_3=4 ∨ v0_3=10 ∨ v0_3=14)
    (hit1_0 : v1_0=5)
    (hit1_1 : v1_1=1 ∨ v1_1=8 ∨ v1_1=14)
    (hit1_2 : v1_2=4 ∨ v1_2=8 ∨ v1_2=10 ∨ v1_2=14)
    (hit1_3 : v1_3=1 ∨ v1_3=4 ∨ v1_3=5 ∨ v1_3=10 ∨ v1_3=14)
    (hit2_0 : v2_0=0 ∨ v2_0=9)
    (hit2_1 : v2_1=6 ∨ v2_1=8 ∨ v2_1=9 ∨ v2_1=14)
    (hit2_2 : v2_2=0 ∨ v2_2=4 ∨ v2_2=6 ∨ v2_2=8 ∨ v2_2=14)
    (hit2_3 : v2_3=4 ∨ v2_3=14)
    (hit3_0 : v3_0=0 ∨ v3_0=5 ∨ v3_0=9 ∨ v3_0=13)
    (hit3_1 : v3_1=9)
    (hit3_2 : v3_2=0)
    (hit3_3 : v3_3=5)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_1_1_3 : v0_1=v1_3 → v0_3=v0_1 ∧ v1_1=v0_1)
    (rel0_3_1_1 : v0_3=v1_1 → v0_1=v0_3 ∧ v1_3=v0_3)
    (rel0_2_1_3 : v0_2=v1_3 → v0_3=v0_2 ∧ v1_2=v0_2)
    (rel0_3_1_2 : v0_3=v1_2 → v0_2=v0_3 ∧ v1_3=v0_3)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_1_2_3 : v0_1=v2_3 → v0_3=v0_1 ∧ v2_1=v0_1)
    (rel0_3_2_1 : v0_3=v2_1 → v0_1=v0_3 ∧ v2_3=v0_3)
    (rel0_2_2_3 : v0_2=v2_3 → v0_3=v0_2 ∧ v2_2=v0_2)
    (rel0_3_2_2 : v0_3=v2_2 → v0_2=v0_3 ∧ v2_3=v0_3)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_1_2_3 : v1_1=v2_3 → v1_3=v1_1 ∧ v2_1=v1_1)
    (rel1_3_2_1 : v1_3=v2_1 → v1_1=v1_3 ∧ v2_3=v1_3)
    (rel1_2_2_3 : v1_2=v2_3 → v1_3=v1_2 ∧ v2_2=v1_2)
    (rel1_3_2_2 : v1_3=v2_2 → v1_2=v1_3 ∧ v2_3=v1_3)
    (rel1_0_3_3 : v1_0=v3_3 → v1_3=v1_0 ∧ v3_0=v1_0)
    (rel1_3_3_0 : v1_3=v3_0 → v1_0=v1_3 ∧ v3_3=v1_3)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_0_3_2 : v2_0=v3_2 → v2_2=v2_0 ∧ v3_0=v2_0)
    (rel2_2_3_0 : v2_2=v3_0 → v2_0=v2_2 ∧ v3_2=v2_2) : False := by
  bv_decide
theorem force27 : Forced [(board 585), (board 604), (board 718), (board 1686)] [(board 588), (board 1566), (board 1684), (board 1734)] := by
  intro t nd allow hit miss
  exact grid27
    (cell t (board 585) (board 588))
    (cell t (board 585) (board 1566))
    (cell t (board 585) (board 1684))
    (cell t (board 585) (board 1734))
    (cell t (board 604) (board 588))
    (cell t (board 604) (board 1566))
    (cell t (board 604) (board 1684))
    (cell t (board 604) (board 1734))
    (cell t (board 718) (board 588))
    (cell t (board 718) (board 1566))
    (cell t (board 718) (board 1684))
    (cell t (board 718) (board 1734))
    (cell t (board 1686) (board 588))
    (cell t (board 1686) (board 1566))
    (cell t (board 1686) (board 1684))
    (cell t (board 1686) (board 1734))
    (makes t allow (board 585) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3) (by decide +kernel))
    (makes t allow (board 585) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=8 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1684) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 604) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 604) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=8 ∨ k=14) (by decide +kernel))
    (makes t allow (board 604) (board 1684) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=8 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 604) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=5 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 718) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9) (by decide +kernel))
    (makes t allow (board 718) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=8 ∨ k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 718) (board 1684) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=14) (by decide +kernel))
    (makes t allow (board 718) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1686) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1686) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 1686) (board 1684) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 1686) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (linked t nd allow (board 585) (board 1566) (board 604) (board 1684))
    (linked t nd allow (board 585) (board 1684) (board 604) (board 1566))
    (linked t nd allow (board 585) (board 1566) (board 604) (board 1734))
    (linked t nd allow (board 585) (board 1734) (board 604) (board 1566))
    (linked t nd allow (board 585) (board 1684) (board 604) (board 1734))
    (linked t nd allow (board 585) (board 1734) (board 604) (board 1684))
    (linked t nd allow (board 585) (board 1566) (board 718) (board 1684))
    (linked t nd allow (board 585) (board 1684) (board 718) (board 1566))
    (linked t nd allow (board 585) (board 1566) (board 718) (board 1734))
    (linked t nd allow (board 585) (board 1734) (board 718) (board 1566))
    (linked t nd allow (board 585) (board 1684) (board 718) (board 1734))
    (linked t nd allow (board 585) (board 1734) (board 718) (board 1684))
    (linked t nd allow (board 604) (board 1566) (board 718) (board 1684))
    (linked t nd allow (board 604) (board 1684) (board 718) (board 1566))
    (linked t nd allow (board 604) (board 1566) (board 718) (board 1734))
    (linked t nd allow (board 604) (board 1734) (board 718) (board 1566))
    (linked t nd allow (board 604) (board 1684) (board 718) (board 1734))
    (linked t nd allow (board 604) (board 1734) (board 718) (board 1684))
    (linked t nd allow (board 604) (board 588) (board 1686) (board 1734))
    (linked t nd allow (board 604) (board 1734) (board 1686) (board 588))
    (linked t nd allow (board 718) (board 588) (board 1686) (board 1566))
    (linked t nd allow (board 718) (board 1566) (board 1686) (board 588))
    (linked t nd allow (board 718) (board 588) (board 1686) (board 1684))
    (linked t nd allow (board 718) (board 1684) (board 1686) (board 588))

private theorem grid28 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=4 ∨ v0_0=6 ∨ v0_0=8 ∨ v0_0=10 ∨ v0_0=12 ∨ v0_0=14)
    (hit0_1 : v0_1=3 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=10 ∨ v0_1=12 ∨ v0_1=14)
    (hit0_2 : v0_2=3 ∨ v0_2=4 ∨ v0_2=6 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit1_0 : v1_0=4)
    (hit1_1 : v1_1=0 ∨ v1_1=3)
    (hit1_2 : v1_2=0 ∨ v1_2=3 ∨ v1_2=4)
    (hit2_0 : v2_0=8)
    (hit2_1 : v2_1=0 ∨ v2_1=3 ∨ v2_1=8)
    (hit2_2 : v2_2=0 ∨ v2_2=3)
    (hit3_0 : v3_0=1 ∨ v3_0=2 ∨ v3_0=4 ∨ v3_0=8)
    (hit3_1 : v3_1=8)
    (hit3_2 : v3_2=4)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_0_2_1 : v0_0=v2_1 → v0_1=v0_0 ∧ v2_0=v0_0)
    (rel0_1_2_0 : v0_1=v2_0 → v0_0=v0_1 ∧ v2_1=v0_1)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force28 : Forced [(board 585), (board 1178), (board 1234), (board 1244)] [(board 1170), (board 1180), (board 1236)] := by
  intro t nd allow hit miss
  exact grid28
    (cell t (board 585) (board 1170))
    (cell t (board 585) (board 1180))
    (cell t (board 585) (board 1236))
    (cell t (board 1178) (board 1170))
    (cell t (board 1178) (board 1180))
    (cell t (board 1178) (board 1236))
    (cell t (board 1234) (board 1170))
    (cell t (board 1234) (board 1180))
    (cell t (board 1234) (board 1236))
    (cell t (board 1244) (board 1170))
    (cell t (board 1244) (board 1180))
    (cell t (board 1244) (board 1236))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1236) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1178) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 1178) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3) (by decide +kernel))
    (makes t allow (board 1178) (board 1236) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=4) (by decide +kernel))
    (makes t allow (board 1234) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1234) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3 ∨ k=8) (by decide +kernel))
    (makes t allow (board 1234) (board 1236) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=3) (by decide +kernel))
    (makes t allow (board 1244) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=2 ∨ k=4 ∨ k=8) (by decide +kernel))
    (makes t allow (board 1244) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1244) (board 1236) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (linked t nd allow (board 585) (board 1170) (board 1178) (board 1236))
    (linked t nd allow (board 585) (board 1236) (board 1178) (board 1170))
    (linked t nd allow (board 585) (board 1180) (board 1178) (board 1236))
    (linked t nd allow (board 585) (board 1236) (board 1178) (board 1180))
    (linked t nd allow (board 585) (board 1170) (board 1234) (board 1180))
    (linked t nd allow (board 585) (board 1180) (board 1234) (board 1170))
    (linked t nd allow (board 585) (board 1180) (board 1234) (board 1236))
    (linked t nd allow (board 585) (board 1236) (board 1234) (board 1180))
    (linked t nd allow (board 585) (board 1170) (board 1244) (board 1180))
    (linked t nd allow (board 585) (board 1180) (board 1244) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1244) (board 1236))
    (linked t nd allow (board 585) (board 1236) (board 1244) (board 1170))
    (linked t nd allow (board 1178) (board 1180) (board 1234) (board 1236))
    (linked t nd allow (board 1178) (board 1236) (board 1234) (board 1180))
    (linked t nd allow (board 1178) (board 1170) (board 1244) (board 1236))
    (linked t nd allow (board 1178) (board 1236) (board 1244) (board 1170))
    (linked t nd allow (board 1234) (board 1170) (board 1244) (board 1180))
    (linked t nd allow (board 1234) (board 1180) (board 1244) (board 1170))

private theorem grid29 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=3 ∨ v0_0=6 ∨ v0_0=8)
    (hit0_1 : v0_1=3)
    (hit0_2 : v0_2=1 ∨ v0_2=3 ∨ v0_2=4 ∨ v0_2=10)
    (hit1_0 : v1_0=1 ∨ v1_0=8)
    (hit1_1 : v1_1=5)
    (hit1_2 : v1_2=1 ∨ v1_2=4 ∨ v1_2=5 ∨ v1_2=10)
    (hit2_0 : v2_0=9)
    (hit2_1 : v2_1=0 ∨ v2_1=5 ∨ v2_1=9)
    (hit2_2 : v2_2=5)
    (hit3_0 : v3_0=1 ∨ v3_0=6 ∨ v3_0=8 ∨ v3_0=9)
    (hit3_1 : v3_1=9)
    (hit3_2 : v3_2=1 ∨ v3_2=4)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force29 : Forced [(board 585), (board 604), (board 662), (board 716)] [(board 543), (board 588), (board 711)] := by
  intro t nd allow hit miss
  exact grid29
    (cell t (board 585) (board 543))
    (cell t (board 585) (board 588))
    (cell t (board 585) (board 711))
    (cell t (board 604) (board 543))
    (cell t (board 604) (board 588))
    (cell t (board 604) (board 711))
    (cell t (board 662) (board 543))
    (cell t (board 662) (board 588))
    (cell t (board 662) (board 711))
    (cell t (board 716) (board 543))
    (cell t (board 716) (board 588))
    (cell t (board 716) (board 711))
    (makes t allow (board 585) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3) (by decide +kernel))
    (makes t allow (board 585) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=10) (by decide +kernel))
    (makes t allow (board 604) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=8) (by decide +kernel))
    (makes t allow (board 604) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 604) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=5 ∨ k=10) (by decide +kernel))
    (makes t allow (board 662) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 662) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5 ∨ k=9) (by decide +kernel))
    (makes t allow (board 662) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 716) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6 ∨ k=8 ∨ k=9) (by decide +kernel))
    (makes t allow (board 716) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 716) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4) (by decide +kernel))
    (linked t nd allow (board 585) (board 543) (board 604) (board 711))
    (linked t nd allow (board 585) (board 711) (board 604) (board 543))
    (linked t nd allow (board 585) (board 543) (board 716) (board 711))
    (linked t nd allow (board 585) (board 711) (board 716) (board 543))
    (linked t nd allow (board 604) (board 588) (board 662) (board 711))
    (linked t nd allow (board 604) (board 711) (board 662) (board 588))
    (linked t nd allow (board 604) (board 543) (board 716) (board 711))
    (linked t nd allow (board 604) (board 711) (board 716) (board 543))
    (linked t nd allow (board 662) (board 543) (board 716) (board 588))
    (linked t nd allow (board 662) (board 588) (board 716) (board 543))

private theorem grid30 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=3 ∨ v0_0=6 ∨ v0_0=12)
    (hit0_1 : v0_1=3 ∨ v0_1=4 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=10)
    (hit0_2 : v0_2=3 ∨ v0_2=4 ∨ v0_2=6 ∨ v0_2=12 ∨ v0_2=14)
    (hit0_3 : v0_3=1 ∨ v0_3=3 ∨ v0_3=6 ∨ v0_3=8 ∨ v0_3=14)
    (hit1_0 : v1_0=9 ∨ v1_0=12)
    (hit1_1 : v1_1=0)
    (hit1_2 : v1_2=0 ∨ v1_2=9 ∨ v1_2=12 ∨ v1_2=14)
    (hit1_3 : v1_3=9 ∨ v1_3=14)
    (hit2_0 : v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=8 ∨ v2_1=10 ∨ v2_1=13)
    (hit2_2 : v2_2=0)
    (hit2_3 : v2_3=8)
    (hit3_0 : v3_0=1 ∨ v3_0=9 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=8 ∨ v3_1=13)
    (hit3_2 : v3_2=9 ∨ v3_2=12)
    (hit3_3 : v3_3=1 ∨ v3_3=8 ∨ v3_3=9)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_2_1_3 : v0_2=v1_3 → v0_3=v0_2 ∧ v1_2=v0_2)
    (rel0_3_1_2 : v0_3=v1_2 → v0_2=v0_3 ∧ v1_3=v0_3)
    (rel0_1_2_3 : v0_1=v2_3 → v0_3=v0_1 ∧ v2_1=v0_1)
    (rel0_3_2_1 : v0_3=v2_1 → v0_1=v0_3 ∧ v2_3=v0_3)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel0_0_3_3 : v0_0=v3_3 → v0_3=v0_0 ∧ v3_0=v0_0)
    (rel0_3_3_0 : v0_3=v3_0 → v0_0=v0_3 ∧ v3_3=v0_3)
    (rel0_1_3_3 : v0_1=v3_3 → v0_3=v0_1 ∧ v3_1=v0_1)
    (rel0_3_3_1 : v0_3=v3_1 → v0_1=v0_3 ∧ v3_3=v0_3)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel1_0_3_3 : v1_0=v3_3 → v1_3=v1_0 ∧ v3_0=v1_0)
    (rel1_3_3_0 : v1_3=v3_0 → v1_0=v1_3 ∧ v3_3=v1_3)
    (rel1_2_3_3 : v1_2=v3_3 → v1_3=v1_2 ∧ v3_2=v1_2)
    (rel1_3_3_2 : v1_3=v3_2 → v1_2=v1_3 ∧ v3_3=v1_3)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_1_3_3 : v2_1=v3_3 → v2_3=v2_1 ∧ v3_1=v2_1)
    (rel2_3_3_1 : v2_3=v3_1 → v2_1=v2_3 ∧ v3_3=v2_3) : False := by
  bv_decide
theorem force30 : Forced [(board 585), (board 662), (board 1110), (board 1748)] [(board 95), (board 661), (board 1109), (board 1566)] := by
  intro t nd allow hit miss
  exact grid30
    (cell t (board 585) (board 95))
    (cell t (board 585) (board 661))
    (cell t (board 585) (board 1109))
    (cell t (board 585) (board 1566))
    (cell t (board 662) (board 95))
    (cell t (board 662) (board 661))
    (cell t (board 662) (board 1109))
    (cell t (board 662) (board 1566))
    (cell t (board 1110) (board 95))
    (cell t (board 1110) (board 661))
    (cell t (board 1110) (board 1109))
    (cell t (board 1110) (board 1566))
    (cell t (board 1748) (board 95))
    (cell t (board 1748) (board 661))
    (cell t (board 1748) (board 1109))
    (cell t (board 1748) (board 1566))
    (makes t allow (board 585) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1109) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=8 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9 ∨ k=12) (by decide +kernel))
    (makes t allow (board 662) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 662) (board 1109) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 662) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1110) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1110) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=8 ∨ k=10 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1110) (board 1109) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 1110) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1748) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=9 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1748) (board 661) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1748) (board 1109) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9 ∨ k=12) (by decide +kernel))
    (makes t allow (board 1748) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=8 ∨ k=9) (by decide +kernel))
    (linked t nd allow (board 585) (board 95) (board 662) (board 1109))
    (linked t nd allow (board 585) (board 1109) (board 662) (board 95))
    (linked t nd allow (board 585) (board 1109) (board 662) (board 1566))
    (linked t nd allow (board 585) (board 1566) (board 662) (board 1109))
    (linked t nd allow (board 585) (board 661) (board 1110) (board 1566))
    (linked t nd allow (board 585) (board 1566) (board 1110) (board 661))
    (linked t nd allow (board 585) (board 95) (board 1748) (board 1109))
    (linked t nd allow (board 585) (board 1109) (board 1748) (board 95))
    (linked t nd allow (board 585) (board 95) (board 1748) (board 1566))
    (linked t nd allow (board 585) (board 1566) (board 1748) (board 95))
    (linked t nd allow (board 585) (board 661) (board 1748) (board 1566))
    (linked t nd allow (board 585) (board 1566) (board 1748) (board 661))
    (linked t nd allow (board 662) (board 661) (board 1110) (board 1109))
    (linked t nd allow (board 662) (board 1109) (board 1110) (board 661))
    (linked t nd allow (board 662) (board 95) (board 1748) (board 1109))
    (linked t nd allow (board 662) (board 1109) (board 1748) (board 95))
    (linked t nd allow (board 662) (board 95) (board 1748) (board 1566))
    (linked t nd allow (board 662) (board 1566) (board 1748) (board 95))
    (linked t nd allow (board 662) (board 1109) (board 1748) (board 1566))
    (linked t nd allow (board 662) (board 1566) (board 1748) (board 1109))
    (linked t nd allow (board 1110) (board 95) (board 1748) (board 661))
    (linked t nd allow (board 1110) (board 661) (board 1748) (board 95))
    (linked t nd allow (board 1110) (board 661) (board 1748) (board 1566))
    (linked t nd allow (board 1110) (board 1566) (board 1748) (board 661))

private theorem grid31 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=3 ∨ v0_0=4 ∨ v0_0=6 ∨ v0_0=8 ∨ v0_0=10 ∨ v0_0=12 ∨ v0_0=14)
    (hit0_1 : v0_1=3 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=10 ∨ v0_1=12 ∨ v0_1=14)
    (hit0_2 : v0_2=3 ∨ v0_2=4 ∨ v0_2=6 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit1_0 : v1_0=4)
    (hit1_1 : v1_1=0)
    (hit1_2 : v1_2=0 ∨ v1_2=4)
    (hit2_0 : v2_0=8)
    (hit2_1 : v2_1=0 ∨ v2_1=8)
    (hit2_2 : v2_2=0)
    (hit3_0 : v3_0=1 ∨ v3_0=4 ∨ v3_0=8)
    (hit3_1 : v3_1=8)
    (hit3_2 : v3_2=4)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_0_2_1 : v0_0=v2_1 → v0_1=v0_0 ∧ v2_0=v0_0)
    (rel0_1_2_0 : v0_1=v2_0 → v0_0=v0_1 ∧ v2_1=v0_1)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force31 : Forced [(board 585), (board 1182), (board 1238), (board 1244)] [(board 1174), (board 1180), (board 1236)] := by
  intro t nd allow hit miss
  exact grid31
    (cell t (board 585) (board 1174))
    (cell t (board 585) (board 1180))
    (cell t (board 585) (board 1236))
    (cell t (board 1182) (board 1174))
    (cell t (board 1182) (board 1180))
    (cell t (board 1182) (board 1236))
    (cell t (board 1238) (board 1174))
    (cell t (board 1238) (board 1180))
    (cell t (board 1238) (board 1236))
    (cell t (board 1244) (board 1174))
    (cell t (board 1244) (board 1180))
    (cell t (board 1244) (board 1236))
    (makes t allow (board 585) (board 1174) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1236) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=4 ∨ k=6 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1182) (board 1174) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 1182) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 1182) (board 1236) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=4) (by decide +kernel))
    (makes t allow (board 1238) (board 1174) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1238) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=8) (by decide +kernel))
    (makes t allow (board 1238) (board 1236) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 1244) (board 1174) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=8) (by decide +kernel))
    (makes t allow (board 1244) (board 1180) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1244) (board 1236) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (linked t nd allow (board 585) (board 1174) (board 1182) (board 1236))
    (linked t nd allow (board 585) (board 1236) (board 1182) (board 1174))
    (linked t nd allow (board 585) (board 1174) (board 1238) (board 1180))
    (linked t nd allow (board 585) (board 1180) (board 1238) (board 1174))
    (linked t nd allow (board 585) (board 1174) (board 1244) (board 1180))
    (linked t nd allow (board 585) (board 1180) (board 1244) (board 1174))
    (linked t nd allow (board 585) (board 1174) (board 1244) (board 1236))
    (linked t nd allow (board 585) (board 1236) (board 1244) (board 1174))
    (linked t nd allow (board 1182) (board 1180) (board 1238) (board 1236))
    (linked t nd allow (board 1182) (board 1236) (board 1238) (board 1180))
    (linked t nd allow (board 1182) (board 1174) (board 1244) (board 1236))
    (linked t nd allow (board 1182) (board 1236) (board 1244) (board 1174))
    (linked t nd allow (board 1238) (board 1174) (board 1244) (board 1180))
    (linked t nd allow (board 1238) (board 1180) (board 1244) (board 1174))

private theorem grid32 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=3 ∨ v0_0=6 ∨ v0_0=8)
    (hit0_1 : v0_1=1 ∨ v0_1=3)
    (hit0_2 : v0_2=1 ∨ v0_2=3 ∨ v0_2=4 ∨ v0_2=10)
    (hit1_0 : v1_0=8)
    (hit1_1 : v1_1=5)
    (hit1_2 : v1_2=4 ∨ v1_2=5 ∨ v1_2=10)
    (hit2_0 : v2_0=9)
    (hit2_1 : v2_1=5 ∨ v2_1=9)
    (hit2_2 : v2_2=5)
    (hit3_0 : v3_0=6 ∨ v3_0=8 ∨ v3_0=9)
    (hit3_1 : v3_1=9)
    (hit3_2 : v3_2=4)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force32 : Forced [(board 585), (board 606), (board 662), (board 718)] [(board 543), (board 590), (board 711)] := by
  intro t nd allow hit miss
  exact grid32
    (cell t (board 585) (board 543))
    (cell t (board 585) (board 590))
    (cell t (board 585) (board 711))
    (cell t (board 606) (board 543))
    (cell t (board 606) (board 590))
    (cell t (board 606) (board 711))
    (cell t (board 662) (board 543))
    (cell t (board 662) (board 590))
    (cell t (board 662) (board 711))
    (cell t (board 718) (board 543))
    (cell t (board 718) (board 590))
    (cell t (board 718) (board 711))
    (makes t allow (board 585) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 590) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3) (by decide +kernel))
    (makes t allow (board 585) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=10) (by decide +kernel))
    (makes t allow (board 606) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 606) (board 590) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 606) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=5 ∨ k=10) (by decide +kernel))
    (makes t allow (board 662) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 662) (board 590) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=9) (by decide +kernel))
    (makes t allow (board 662) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 718) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=8 ∨ k=9) (by decide +kernel))
    (makes t allow (board 718) (board 590) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 718) (board 711) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (linked t nd allow (board 606) (board 590) (board 662) (board 711))
    (linked t nd allow (board 606) (board 711) (board 662) (board 590))
    (linked t nd allow (board 662) (board 543) (board 718) (board 590))
    (linked t nd allow (board 662) (board 590) (board 718) (board 543))

private theorem grid33 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=3)
    (hit0_1 : v0_1=1 ∨ v0_1=3 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=14)
    (hit0_2 : v0_2=1 ∨ v0_2=3 ∨ v0_2=4 ∨ v0_2=10 ∨ v0_2=14)
    (hit1_0 : v1_0=5)
    (hit1_1 : v1_1=1 ∨ v1_1=8 ∨ v1_1=14)
    (hit1_2 : v1_2=1 ∨ v1_2=4 ∨ v1_2=5 ∨ v1_2=10 ∨ v1_2=14)
    (hit2_0 : v2_0=9)
    (hit2_1 : v2_1=1 ∨ v2_1=6 ∨ v2_1=8 ∨ v2_1=9 ∨ v2_1=14)
    (hit2_2 : v2_2=1 ∨ v2_2=4 ∨ v2_2=14)
    (hit3_0 : v3_0=0 ∨ v3_0=5 ∨ v3_0=9 ∨ v3_0=13)
    (hit3_1 : v3_1=9)
    (hit3_2 : v3_2=5)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force33 : Forced [(board 585), (board 604), (board 716), (board 1686)] [(board 588), (board 1566), (board 1734)] := by
  intro t nd allow hit miss
  exact grid33
    (cell t (board 585) (board 588))
    (cell t (board 585) (board 1566))
    (cell t (board 585) (board 1734))
    (cell t (board 604) (board 588))
    (cell t (board 604) (board 1566))
    (cell t (board 604) (board 1734))
    (cell t (board 716) (board 588))
    (cell t (board 716) (board 1566))
    (cell t (board 716) (board 1734))
    (cell t (board 1686) (board 588))
    (cell t (board 1686) (board 1566))
    (cell t (board 1686) (board 1734))
    (makes t allow (board 585) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3) (by decide +kernel))
    (makes t allow (board 585) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=8 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 604) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 604) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=8 ∨ k=14) (by decide +kernel))
    (makes t allow (board 604) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=5 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 716) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 716) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6 ∨ k=8 ∨ k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 716) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=4 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1686) (board 588) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1686) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 1686) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (linked t nd allow (board 585) (board 1566) (board 604) (board 1734))
    (linked t nd allow (board 585) (board 1734) (board 604) (board 1566))
    (linked t nd allow (board 585) (board 1566) (board 716) (board 1734))
    (linked t nd allow (board 585) (board 1734) (board 716) (board 1566))
    (linked t nd allow (board 604) (board 1566) (board 716) (board 1734))
    (linked t nd allow (board 604) (board 1734) (board 716) (board 1566))
    (linked t nd allow (board 604) (board 588) (board 1686) (board 1734))
    (linked t nd allow (board 604) (board 1734) (board 1686) (board 588))
    (linked t nd allow (board 716) (board 588) (board 1686) (board 1566))
    (linked t nd allow (board 716) (board 1566) (board 1686) (board 588))

private theorem grid34 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=3 ∨ v0_0=6 ∨ v0_0=12)
    (hit0_1 : v0_1=3 ∨ v0_1=6 ∨ v0_1=8)
    (hit0_2 : v0_2=3 ∨ v0_2=8 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=8)
    (hit1_2 : v1_2=5 ∨ v1_2=8 ∨ v1_2=10 ∨ v1_2=12 ∨ v1_2=14)
    (hit2_0 : v2_0=6 ∨ v2_0=9 ∨ v2_0=13)
    (hit2_1 : v2_1=6 ∨ v2_1=8 ∨ v2_1=9 ∨ v2_1=13)
    (hit2_2 : v2_2=8)
    (hit3_0 : v3_0=6 ∨ v3_0=9 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=6 ∨ v3_1=9 ∨ v3_1=13)
    (hit3_2 : v3_2=12)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_0_2_1 : v0_0=v2_1 → v0_1=v0_0 ∧ v2_0=v0_0)
    (rel0_1_2_0 : v0_1=v2_0 → v0_0=v0_1 ∧ v2_1=v0_1)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force34 : Forced [(board 585), (board 604), (board 1228), (board 1676)] [(board 93), (board 541), (board 1165)] := by
  intro t nd allow hit miss
  exact grid34
    (cell t (board 585) (board 93))
    (cell t (board 585) (board 541))
    (cell t (board 585) (board 1165))
    (cell t (board 604) (board 93))
    (cell t (board 604) (board 541))
    (cell t (board 604) (board 1165))
    (cell t (board 1228) (board 93))
    (cell t (board 1228) (board 541))
    (cell t (board 1228) (board 1165))
    (cell t (board 1676) (board 93))
    (cell t (board 1676) (board 541))
    (cell t (board 1676) (board 1165))
    (makes t allow (board 585) (board 93) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 541) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 604) (board 93) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 604) (board 541) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 604) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1228) (board 93) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1228) (board 541) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=8 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1228) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1676) (board 93) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=9 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1676) (board 541) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1676) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (linked t nd allow (board 585) (board 93) (board 604) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 604) (board 93))
    (linked t nd allow (board 585) (board 541) (board 604) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 604) (board 541))
    (linked t nd allow (board 585) (board 93) (board 1228) (board 541))
    (linked t nd allow (board 585) (board 541) (board 1228) (board 93))
    (linked t nd allow (board 585) (board 541) (board 1228) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 1228) (board 541))
    (linked t nd allow (board 585) (board 93) (board 1676) (board 541))
    (linked t nd allow (board 585) (board 541) (board 1676) (board 93))
    (linked t nd allow (board 585) (board 93) (board 1676) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 1676) (board 93))
    (linked t nd allow (board 604) (board 541) (board 1228) (board 1165))
    (linked t nd allow (board 604) (board 1165) (board 1228) (board 541))
    (linked t nd allow (board 604) (board 93) (board 1676) (board 1165))
    (linked t nd allow (board 604) (board 1165) (board 1676) (board 93))
    (linked t nd allow (board 1228) (board 93) (board 1676) (board 541))
    (linked t nd allow (board 1228) (board 541) (board 1676) (board 93))

private theorem grid35 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=3 ∨ v0_0=6 ∨ v0_0=12)
    (hit0_1 : v0_1=1 ∨ v0_1=3 ∨ v0_1=6 ∨ v0_1=8)
    (hit0_2 : v0_2=3 ∨ v0_2=8 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=8)
    (hit1_2 : v1_2=0 ∨ v1_2=5 ∨ v1_2=8 ∨ v1_2=10 ∨ v1_2=12 ∨ v1_2=14)
    (hit2_0 : v2_0=1 ∨ v2_0=6 ∨ v2_0=9 ∨ v2_0=13)
    (hit2_1 : v2_1=1 ∨ v2_1=6 ∨ v2_1=8 ∨ v2_1=9 ∨ v2_1=13)
    (hit2_2 : v2_2=8)
    (hit3_0 : v3_0=1 ∨ v3_0=6 ∨ v3_0=9 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=1 ∨ v3_1=6 ∨ v3_1=9 ∨ v3_1=13)
    (hit3_2 : v3_2=12)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_0_2_1 : v0_0=v2_1 → v0_1=v0_0 ∧ v2_0=v0_0)
    (rel0_1_2_0 : v0_1=v2_0 → v0_0=v0_1 ∧ v2_1=v0_1)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel0_0_3_2 : v0_0=v3_2 → v0_2=v0_0 ∧ v3_0=v0_0)
    (rel0_2_3_0 : v0_2=v3_0 → v0_0=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force35 : Forced [(board 585), (board 606), (board 1228), (board 1676)] [(board 95), (board 543), (board 1165)] := by
  intro t nd allow hit miss
  exact grid35
    (cell t (board 585) (board 95))
    (cell t (board 585) (board 543))
    (cell t (board 585) (board 1165))
    (cell t (board 606) (board 95))
    (cell t (board 606) (board 543))
    (cell t (board 606) (board 1165))
    (cell t (board 1228) (board 95))
    (cell t (board 1228) (board 543))
    (cell t (board 1228) (board 1165))
    (cell t (board 1676) (board 95))
    (cell t (board 1676) (board 543))
    (cell t (board 1676) (board 1165))
    (makes t allow (board 585) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=3 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 606) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 606) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 606) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1228) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1228) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6 ∨ k=8 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1228) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1676) (board 95) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6 ∨ k=9 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1676) (board 543) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=6 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1676) (board 1165) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (linked t nd allow (board 585) (board 95) (board 606) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 606) (board 95))
    (linked t nd allow (board 585) (board 543) (board 606) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 606) (board 543))
    (linked t nd allow (board 585) (board 95) (board 1228) (board 543))
    (linked t nd allow (board 585) (board 543) (board 1228) (board 95))
    (linked t nd allow (board 585) (board 543) (board 1228) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 1228) (board 543))
    (linked t nd allow (board 585) (board 95) (board 1676) (board 543))
    (linked t nd allow (board 585) (board 543) (board 1676) (board 95))
    (linked t nd allow (board 585) (board 95) (board 1676) (board 1165))
    (linked t nd allow (board 585) (board 1165) (board 1676) (board 95))
    (linked t nd allow (board 606) (board 543) (board 1228) (board 1165))
    (linked t nd allow (board 606) (board 1165) (board 1228) (board 543))
    (linked t nd allow (board 606) (board 95) (board 1676) (board 1165))
    (linked t nd allow (board 606) (board 1165) (board 1676) (board 95))
    (linked t nd allow (board 1228) (board 95) (board 1676) (board 543))
    (linked t nd allow (board 1228) (board 543) (board 1676) (board 95))

private theorem grid36 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=1 ∨ v0_0=3)
    (hit0_1 : v0_1=1 ∨ v0_1=3 ∨ v0_1=6 ∨ v0_1=8 ∨ v0_1=14)
    (hit0_2 : v0_2=1 ∨ v0_2=3 ∨ v0_2=4 ∨ v0_2=10 ∨ v0_2=14)
    (hit1_0 : v1_0=5)
    (hit1_1 : v1_1=8 ∨ v1_1=14)
    (hit1_2 : v1_2=4 ∨ v1_2=5 ∨ v1_2=10 ∨ v1_2=14)
    (hit2_0 : v2_0=9)
    (hit2_1 : v2_1=6 ∨ v2_1=8 ∨ v2_1=9 ∨ v2_1=14)
    (hit2_2 : v2_2=4 ∨ v2_2=14)
    (hit3_0 : v3_0=5 ∨ v3_0=9 ∨ v3_0=13)
    (hit3_1 : v3_1=9)
    (hit3_2 : v3_2=5)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force36 : Forced [(board 585), (board 606), (board 718), (board 1686)] [(board 590), (board 1566), (board 1734)] := by
  intro t nd allow hit miss
  exact grid36
    (cell t (board 585) (board 590))
    (cell t (board 585) (board 1566))
    (cell t (board 585) (board 1734))
    (cell t (board 606) (board 590))
    (cell t (board 606) (board 1566))
    (cell t (board 606) (board 1734))
    (cell t (board 718) (board 590))
    (cell t (board 718) (board 1566))
    (cell t (board 718) (board 1734))
    (cell t (board 1686) (board 590))
    (cell t (board 1686) (board 1566))
    (cell t (board 1686) (board 1734))
    (makes t allow (board 585) (board 590) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3) (by decide +kernel))
    (makes t allow (board 585) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=6 ∨ k=8 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=1 ∨ k=3 ∨ k=4 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 606) (board 590) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 606) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8 ∨ k=14) (by decide +kernel))
    (makes t allow (board 606) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=5 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 718) (board 590) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 718) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=8 ∨ k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 718) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1686) (board 590) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1686) (board 1566) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 1686) (board 1734) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (linked t nd allow (board 585) (board 1566) (board 606) (board 1734))
    (linked t nd allow (board 585) (board 1734) (board 606) (board 1566))
    (linked t nd allow (board 585) (board 1566) (board 718) (board 1734))
    (linked t nd allow (board 585) (board 1734) (board 718) (board 1566))
    (linked t nd allow (board 606) (board 1566) (board 718) (board 1734))
    (linked t nd allow (board 606) (board 1734) (board 718) (board 1566))
    (linked t nd allow (board 606) (board 590) (board 1686) (board 1734))
    (linked t nd allow (board 606) (board 1734) (board 1686) (board 590))
    (linked t nd allow (board 718) (board 590) (board 1686) (board 1566))
    (linked t nd allow (board 718) (board 1566) (board 1686) (board 590))

end Choice805.Orbit

namespace Choice805.Orbit
private theorem allneg : ∀ i ∈ (Finset.univ \ zeroWord : S), (i,false)∈atoms := by decide +kernel
private theorem allpos : ∀ i ∈ used1758, (i,true)∈atoms := by decide +kernel
private theorem narrow_bank (t:D) (ht : Branch zeroWord used1758 t) : Inside t := by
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
  apply h t (physical_read_once (by decide +kernel : zeroWord∈legalWords) (by decide +kernel : used1758.card=8) ht) (narrow_bank t ht)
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
private theorem excluded0 : NoTemplate [585,662,668,1738] := grid_excludes [585,662,668,1738] [661,1731,1736] force0 (by decide +kernel)
private theorem excluded1 : NoTemplate [585,604,1234,1686] := grid_excludes [585,604,1234,1686] [93,541,600,1170] force1 (by decide +kernel)
private theorem excluded2 : NoTemplate [585,662,1626,1748] := grid_excludes [585,662,1626,1748] [602,661,1563,1624] force2 (by decide +kernel)
private theorem excluded3 : NoTemplate [585,606,1234,1686] := grid_excludes [585,606,1234,1686] [95,543,602,1170] force3 (by decide +kernel)
private theorem excluded4 : NoTemplate [585,662,668,1166] := grid_excludes [585,662,668,1166] [661,1165,1734] force4 (by decide +kernel)
private theorem excluded5 : NoTemplate [585,668,1178,1682] := grid_excludes [585,668,1178,1682] [221,661,1170] force5 (by decide +kernel)
private theorem excluded6 : NoTemplate [585,668,1182,1686] := grid_excludes [585,668,1182,1686] [221,661,1174] force6 (by decide +kernel)
private theorem excluded7 : NoTemplate [585,668,1686,1738] := grid_excludes [585,668,1686,1738] [661,714,1731,1736] force7 (by decide +kernel)
private theorem excluded8 : NoTemplate [585,668,1178,1686] := grid_excludes [585,668,1178,1686] [219,661,1170,1752] force8 (by decide +kernel)
private theorem excluded9 : NoTemplate [585,730,1182,1692] := grid_excludes [585,730,1182,1692] [219,728,1180] force9 (by decide +kernel)
private theorem excluded10 : NoTemplate [585,604,662,1234] := grid_excludes [585,604,662,1234] [92,534,540,600,710,728,1170,1608] force10 (by decide +kernel)
private theorem excluded11 : NoTemplate [585,662,668,1182] := grid_excludes [585,662,668,1182] [661,1174,1180] force11 (by decide +kernel)
private theorem excluded12 : NoTemplate [585,606,662,1234] := grid_excludes [585,606,662,1234] [95,543,602,661,711,1170,1608] force12 (by decide +kernel)
private theorem excluded13 : NoTemplate [585,662,1182,1676] := grid_excludes [585,662,1182,1676] [222,661,711,1165] force13 (by decide +kernel)
private theorem excluded14 : NoTemplate [585,662,668,1178] := grid_excludes [585,662,668,1178] [661,1170,1752] force14 (by decide +kernel)
private theorem excluded15 : NoTemplate [585,730,1178,1626] := grid_excludes [585,730,1178,1626] [219,602,1563] force15 (by decide +kernel)
private theorem excluded16 : NoTemplate [585,662,1182,1692] := grid_excludes [585,662,1182,1692] [222,661,1180] force16 (by decide +kernel)
private theorem excluded17 : NoTemplate [585,662,1178,1676] := grid_excludes [585,662,1178,1676] [219,588,661,711,1165,1563,1736] force17 (by decide +kernel)
private theorem excluded18 : NoTemplate [585,668,1182,1682] := grid_excludes [585,668,1182,1682] [221,661,728,1170] force18 (by decide +kernel)
private theorem excluded19 : NoTemplate [585,604,662,718] := grid_excludes [585,604,662,718] [543,588,661,711] force19 (by decide +kernel)
private theorem excluded20 : NoTemplate [585,730,1626,1738] := grid_excludes [585,730,1626,1738] [602,714,1610] force20 (by decide +kernel)
private theorem excluded21 : NoTemplate [585,730,1182,1626] := grid_excludes [585,730,1182,1626] [222,602,1566] force21 (by decide +kernel)
private theorem excluded22 : NoTemplate [585,662,1178,1692] := grid_excludes [585,662,1178,1692] [219,661,1170,1752] force22 (by decide +kernel)
private theorem excluded23 : NoTemplate [585,662,1626,1738] := grid_excludes [585,662,1626,1738] [543,711,1610] force23 (by decide +kernel)
private theorem excluded24 : NoTemplate [585,1178,1238,1244] := grid_excludes [585,1178,1238,1244] [1170,1236,1752] force24 (by decide +kernel)
private theorem excluded25 : NoTemplate [585,604,1234,1682] := grid_excludes [585,604,1234,1682] [93,541,1170] force25 (by decide +kernel)
private theorem excluded26 : NoTemplate [585,606,1234,1682] := grid_excludes [585,606,1234,1682] [95,543,1170] force26 (by decide +kernel)
private theorem excluded27 : NoTemplate [585,604,718,1686] := grid_excludes [585,604,718,1686] [588,1566,1684,1734] force27 (by decide +kernel)
private theorem excluded28 : NoTemplate [585,1178,1234,1244] := grid_excludes [585,1178,1234,1244] [1170,1180,1236] force28 (by decide +kernel)
private theorem excluded29 : NoTemplate [585,604,662,716] := grid_excludes [585,604,662,716] [543,588,711] force29 (by decide +kernel)
private theorem excluded30 : NoTemplate [585,662,1110,1748] := grid_excludes [585,662,1110,1748] [95,661,1109,1566] force30 (by decide +kernel)
private theorem excluded31 : NoTemplate [585,1182,1238,1244] := grid_excludes [585,1182,1238,1244] [1174,1180,1236] force31 (by decide +kernel)
private theorem excluded32 : NoTemplate [585,606,662,718] := grid_excludes [585,606,662,718] [543,590,711] force32 (by decide +kernel)
private theorem excluded33 : NoTemplate [585,604,716,1686] := grid_excludes [585,604,716,1686] [588,1566,1734] force33 (by decide +kernel)
private theorem excluded34 : NoTemplate [585,604,1228,1676] := grid_excludes [585,604,1228,1676] [93,541,1165] force34 (by decide +kernel)
private theorem excluded35 : NoTemplate [585,606,1228,1676] := grid_excludes [585,606,1228,1676] [95,543,1165] force35 (by decide +kernel)
private theorem excluded36 : NoTemplate [585,606,718,1686] := grid_excludes [585,606,718,1686] [590,1566,1734] force36 (by decide +kernel)

private theorem blockedTemplates : ∀ j, NoTemplate (templates j) := by
  intro j
  fin_cases j
  · exact excluded0
  · exact excluded1
  · exact excluded2
  · exact excluded3
  · exact excluded4
  · exact excluded5
  · exact excluded6
  · exact excluded7
  · exact excluded8
  · exact excluded9
  · exact excluded10
  · exact excluded11
  · exact excluded12
  · exact excluded13
  · exact excluded14
  · exact excluded15
  · exact excluded16
  · exact excluded17
  · exact excluded18
  · exact excluded19
  · exact excluded20
  · exact excluded21
  · exact excluded22
  · exact excluded23
  · exact excluded24
  · exact excluded25
  · exact excluded26
  · exact excluded27
  · exact excluded28
  · exact excluded29
  · exact excluded30
  · exact excluded31
  · exact excluded32
  · exact excluded33
  · exact excluded34
  · exact excluded35
  · exact excluded36

theorem price1758 : LocalCase zeroWord used1758 15 := templates_suffice blockedTemplates

def remainingEight := outstanding.erase used1758

theorem eight_distinct : remainingEight.card=8 := by decide +kernel

theorem eight_cases_suffice (eight : ∀ v ∈ remainingEight, LocalCase zeroWord v 15)
    (e u : S) (he : e ∈ legalWords) (hu : u.card=8) : LocalCase e u 15 := by
  apply nine_cases_suffice _ e u he hu
  intro v hv
  by_cases eqn : v=used1758
  · rw [eqn]
    exact price1758
  · exact eight v (Finset.mem_erase.mpr ⟨eqn,hv⟩)

theorem shorten_from_eight (eight : ∀ v ∈ remainingEight, LocalCase zeroWord v 15)
    (e u : S) (he : e ∈ legalWords) (hu : u.card=8) (t : D) (ht : Branch e u t)
    (c : Context) (correct : ComputesBand (c.plug t)) :
    ∃ z : D, ComputesBand z ∧ z.leaves < (c.plug t).leaves := by
  obtain ⟨r,_,h,price⟩ := remove_branch c ht (eight_cases_suffice eight e u he hu) correct
  exact ⟨c.plug (liftPositive r),h,price⟩
end Choice805.Orbit
