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
private def lbl : Fin 16 → Atom := ![(1,true),(1,false),(2,true),(2,false),(4,true),(4,false),(5,true),(5,false),(6,true),(7,true),(7,false),(8,false),(9,true),(10,true),(10,false),(11,false)]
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

private def rowsU : List S := (([1, 2, 4, 5, 6, 7, 9, 10] : List V).sublists).map List.toFinset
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
private theorem finiteOr6 (a : Fin 6 → Bool) (i : Fin 6) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi)))))
private theorem finiteOr7 (a : Fin 7 → Bool) (i : Fin 7) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))))
private theorem finiteOr17 (a : Fin 17 → Bool) (i : Fin 17) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true ∨ a 13=true ∨ a 14=true ∨ a 15=true ∨ a 16=true := by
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
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))))))))))))))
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
private theorem finiteOr29 (a : Fin 29 → Bool) (i : Fin 29) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true ∨ a 13=true ∨ a 14=true ∨ a 15=true ∨ a 16=true ∨ a 17=true ∨ a 18=true ∨ a 19=true ∨ a 20=true ∨ a 21=true ∨ a 22=true ∨ a 23=true ∨ a 24=true ∨ a 25=true ∨ a 26=true ∨ a 27=true ∨ a 28=true := by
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
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))))))))))))))))))))))))))
private theorem finiteOr30 (a : Fin 30 → Bool) (i : Fin 30) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true ∨ a 13=true ∨ a 14=true ∨ a 15=true ∨ a 16=true ∨ a 17=true ∨ a 18=true ∨ a 19=true ∨ a 20=true ∨ a 21=true ∨ a 22=true ∨ a 23=true ∨ a 24=true ∨ a 25=true ∨ a 26=true ∨ a 27=true ∨ a 28=true ∨ a 29=true := by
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
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi)))))))))))))))))))))))))))))
private def g0 : Fin 17 → Nat := ![596, 598, 610, 614, 626, 628, 630, 724, 738, 742, 756, 1620, 1634, 1638, 1652, 1748, 1762]
private def cover0 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))) (.node .and (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 7)) (.leaf 10))))
private theorem cert0 : checkedCover cover0 g0=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g1 : Fin 6 → Nat := ![1206, 1254, 1268, 1702, 1716, 1764]
private def cover1 : M := (.node .or (.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5))))) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))))
private theorem cert1 : checkedCover cover1 g1=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g2 : Fin 7 → Nat := ![1110, 1138, 1142, 1234, 1238, 1266, 1618]
private def cover2 : M := (.node .or (.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5))))) (.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 9)) (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 10)))))
private theorem cert2 : checkedCover cover2 g2=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g3 : Fin 7 → Nat := ![662, 690, 694, 722, 1682, 1686, 1714]
private def cover3 : M := (.node .or (.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5))))) (.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 6)) (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 7)))))
private theorem cert3 : checkedCover cover3 g3=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g4 : Fin 25 → Nat := ![596, 598, 610, 614, 626, 628, 630, 724, 756, 1142, 1206, 1234, 1266, 1268, 1618, 1620, 1622, 1634, 1638, 1650, 1652, 1702, 1716, 1748, 1764]
private def cover4 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.node .or (.leaf 9) (.node .and (.node .and (.leaf 10) (.leaf 6)) (.leaf 2))) (.leaf 7)) (.node .or (.leaf 4) (.node .and (.leaf 6) (.leaf 5)))) (.leaf 1)))
private theorem cert4 : checkedCover cover4 g4=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g5 : Fin 25 → Nat := ![596, 598, 610, 614, 626, 628, 630, 694, 722, 724, 726, 738, 742, 754, 756, 1206, 1254, 1268, 1620, 1652, 1682, 1714, 1716, 1748, 1764]
private def cover5 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .and (.node .or (.leaf 6) (.node .and (.node .and (.leaf 7) (.leaf 9)) (.leaf 2))) (.leaf 10)) (.node .or (.leaf 4) (.node .and (.leaf 9) (.leaf 5)))) (.leaf 1)))
private theorem cert5 : checkedCover cover5 g5=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g6 : Fin 25 → Nat := ![596, 598, 610, 614, 626, 628, 630, 738, 742, 1142, 1206, 1234, 1238, 1254, 1618, 1620, 1622, 1634, 1638, 1650, 1652, 1702, 1716, 1762, 1764]
private def cover6 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.node .or (.leaf 9) (.node .and (.node .and (.leaf 10) (.leaf 6)) (.leaf 5))) (.leaf 7)) (.node .or (.leaf 1) (.node .and (.leaf 6) (.leaf 2)))) (.leaf 4)))
private theorem cert6 : checkedCover cover6 g6=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g7 : Fin 25 → Nat := ![596, 598, 610, 614, 626, 628, 630, 694, 722, 724, 726, 738, 742, 754, 756, 1206, 1254, 1268, 1634, 1638, 1682, 1686, 1702, 1762, 1764]
private def cover7 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .and (.node .or (.leaf 6) (.node .and (.node .and (.leaf 7) (.leaf 9)) (.leaf 5))) (.leaf 10)) (.node .or (.leaf 1) (.node .and (.leaf 9) (.leaf 2)))) (.leaf 4)))
private theorem cert7 : checkedCover cover7 g7=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g8 : Fin 25 → Nat := ![596, 598, 610, 614, 626, 628, 630, 724, 738, 756, 1142, 1206, 1268, 1618, 1620, 1622, 1634, 1638, 1650, 1652, 1702, 1716, 1748, 1762, 1764]
private def cover8 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.node .or (.leaf 9) (.node .and (.leaf 10) (.leaf 6))) (.leaf 7)) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 5)) (.leaf 4))) (.leaf 1)))
private theorem cert8 : checkedCover cover8 g8=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g9 : Fin 25 → Nat := ![596, 598, 610, 614, 626, 628, 630, 694, 722, 724, 726, 738, 742, 754, 756, 1206, 1254, 1268, 1620, 1634, 1652, 1716, 1748, 1762, 1764]
private def cover9 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .and (.node .or (.leaf 6) (.node .and (.leaf 7) (.leaf 9))) (.leaf 10)) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 9)) (.leaf 5)) (.leaf 4))) (.leaf 1)))
private theorem cert9 : checkedCover cover9 g9=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g10 : Fin 25 → Nat := ![596, 598, 610, 614, 626, 628, 630, 724, 738, 742, 1142, 1206, 1254, 1618, 1620, 1622, 1634, 1638, 1650, 1652, 1702, 1716, 1748, 1762, 1764]
private def cover10 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.node .or (.leaf 9) (.node .and (.leaf 10) (.leaf 6))) (.leaf 7)) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 2)) (.leaf 1))) (.leaf 4)))
private theorem cert10 : checkedCover cover10 g10=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g11 : Fin 25 → Nat := ![596, 598, 610, 614, 626, 628, 630, 694, 722, 724, 726, 738, 742, 754, 756, 1206, 1254, 1268, 1620, 1634, 1638, 1702, 1748, 1762, 1764]
private def cover11 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .and (.node .or (.leaf 6) (.node .and (.leaf 7) (.leaf 9))) (.leaf 10)) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 9)) (.leaf 2)) (.leaf 1))) (.leaf 4)))
private theorem cert11 : checkedCover cover11 g11=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g12 : Fin 24 → Nat := ![596, 598, 628, 658, 662, 690, 694, 724, 756, 1138, 1142, 1206, 1268, 1618, 1620, 1622, 1652, 1682, 1686, 1702, 1714, 1716, 1748, 1764]
private def cover12 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.node .or (.leaf 9) (.node .and (.node .and (.leaf 10) (.leaf 7)) (.node .or (.leaf 4) (.leaf 2)))) (.leaf 6)) (.node .or (.node .and (.leaf 7) (.leaf 4)) (.leaf 5))) (.leaf 1)))
private theorem cert12 : checkedCover cover12 g12=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g13 : Fin 24 → Nat := ![596, 598, 628, 690, 694, 722, 724, 726, 756, 1106, 1110, 1138, 1142, 1206, 1234, 1238, 1254, 1266, 1268, 1620, 1652, 1716, 1748, 1764]
private def cover13 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .and (.node .or (.leaf 6) (.node .and (.node .and (.leaf 7) (.leaf 10)) (.node .or (.leaf 4) (.leaf 2)))) (.leaf 9)) (.node .or (.node .and (.leaf 10) (.leaf 4)) (.leaf 5))) (.leaf 1)))
private theorem cert13 : checkedCover cover13 g13=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g14 : Fin 24 → Nat := ![610, 614, 626, 658, 662, 690, 694, 738, 742, 1110, 1142, 1206, 1254, 1618, 1634, 1638, 1650, 1682, 1686, 1702, 1714, 1716, 1762, 1764]
private def cover14 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.node .or (.leaf 9) (.node .and (.node .and (.leaf 10) (.leaf 7)) (.node .or (.leaf 1) (.leaf 5)))) (.leaf 6)) (.node .or (.node .and (.leaf 7) (.leaf 1)) (.leaf 2))) (.leaf 4)))
private theorem cert14 : checkedCover cover14 g14=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g15 : Fin 24 → Nat := ![610, 614, 626, 662, 694, 722, 738, 742, 754, 1106, 1110, 1138, 1142, 1206, 1234, 1238, 1254, 1266, 1268, 1634, 1638, 1702, 1762, 1764]
private def cover15 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .and (.node .or (.leaf 6) (.node .and (.node .and (.leaf 7) (.leaf 10)) (.node .or (.leaf 1) (.leaf 5)))) (.leaf 9)) (.node .or (.node .and (.leaf 10) (.leaf 1)) (.leaf 2))) (.leaf 4)))
private theorem cert15 : checkedCover cover15 g15=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g16 : Fin 21 → Nat := ![610, 614, 626, 658, 662, 690, 738, 742, 1254, 1268, 1618, 1634, 1638, 1650, 1682, 1686, 1702, 1714, 1716, 1762, 1764]
private def cover16 : M := (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 6) (.leaf 9))) (.node .and (.node .and (.node .and (.node .or (.leaf 9) (.node .and (.leaf 10) (.leaf 1))) (.node .or (.leaf 6) (.node .and (.leaf 5) (.leaf 2)))) (.leaf 4)) (.node .or (.node .and (.leaf 6) (.leaf 2)) (.node .and (.leaf 7) (.leaf 1)))))
private theorem cert16 : checkedCover cover16 g16=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g17 : Fin 21 → Nat := ![610, 614, 626, 722, 738, 742, 754, 1106, 1110, 1138, 1234, 1238, 1254, 1266, 1268, 1634, 1638, 1702, 1716, 1762, 1764]
private def cover17 : M := (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 9) (.leaf 6))) (.node .and (.node .and (.node .and (.node .or (.leaf 6) (.node .and (.leaf 7) (.leaf 1))) (.node .or (.leaf 9) (.node .and (.leaf 5) (.leaf 2)))) (.leaf 4)) (.node .or (.node .and (.leaf 9) (.leaf 2)) (.node .and (.leaf 10) (.leaf 1)))))
private theorem cert17 : checkedCover cover17 g17=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g18 : Fin 21 → Nat := ![596, 598, 628, 658, 662, 690, 724, 756, 1254, 1268, 1618, 1620, 1622, 1652, 1682, 1686, 1702, 1714, 1716, 1748, 1764]
private def cover18 : M := (.node .or (.node .and (.node .and (.leaf 3) (.leaf 0)) (.node .and (.leaf 6) (.leaf 9))) (.node .and (.node .and (.node .and (.node .or (.leaf 9) (.node .and (.leaf 10) (.leaf 4))) (.node .or (.leaf 6) (.node .and (.leaf 2) (.leaf 5)))) (.leaf 1)) (.node .or (.node .and (.leaf 6) (.leaf 5)) (.node .and (.leaf 7) (.leaf 4)))))
private theorem cert18 : checkedCover cover18 g18=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g19 : Fin 21 → Nat := ![596, 598, 628, 722, 724, 726, 756, 1106, 1110, 1138, 1234, 1238, 1254, 1266, 1268, 1620, 1652, 1702, 1716, 1748, 1764]
private def cover19 : M := (.node .or (.node .and (.node .and (.leaf 3) (.leaf 0)) (.node .and (.leaf 9) (.leaf 6))) (.node .and (.node .and (.node .and (.node .or (.leaf 6) (.node .and (.leaf 7) (.leaf 4))) (.node .or (.leaf 9) (.node .and (.leaf 2) (.leaf 5)))) (.leaf 1)) (.node .or (.node .and (.leaf 9) (.leaf 5)) (.node .and (.leaf 10) (.leaf 4)))))
private theorem cert19 : checkedCover cover19 g19=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g41 : Fin 29 → Nat := ![596, 598, 610, 614, 626, 628, 630, 694, 722, 724, 726, 738, 742, 754, 756, 1106, 1110, 1138, 1142, 1234, 1238, 1254, 1266, 1634, 1638, 1702, 1716, 1762, 1764]
private def cover41 : M := (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 9) (.leaf 6))) (.node .and (.node .and (.node .and (.node .and (.node .or (.node .and (.leaf 7) (.leaf 1)) (.leaf 6)) (.leaf 10)) (.node .or (.leaf 9) (.node .and (.node .and (.leaf 7) (.leaf 5)) (.leaf 2)))) (.leaf 4)) (.node .or (.leaf 1) (.leaf 2))))
private theorem cert41 : checkedCover cover41 g41=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g43 : Fin 29 → Nat := ![596, 598, 610, 614, 626, 628, 630, 694, 722, 724, 726, 738, 742, 754, 756, 1106, 1110, 1138, 1142, 1234, 1238, 1266, 1268, 1620, 1652, 1702, 1716, 1748, 1764]
private def cover43 : M := (.node .or (.node .and (.node .and (.leaf 3) (.leaf 0)) (.node .and (.leaf 9) (.leaf 6))) (.node .and (.node .and (.node .and (.node .and (.node .or (.node .and (.leaf 7) (.leaf 4)) (.leaf 6)) (.leaf 10)) (.node .or (.leaf 9) (.node .and (.node .and (.leaf 7) (.leaf 2)) (.leaf 5)))) (.leaf 1)) (.node .or (.leaf 4) (.leaf 5))))
private theorem cert43 : checkedCover cover43 g43=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g50 : Fin 30 → Nat := ![596, 598, 610, 614, 626, 628, 630, 658, 662, 690, 694, 724, 756, 1142, 1234, 1266, 1268, 1618, 1620, 1622, 1634, 1638, 1650, 1652, 1682, 1686, 1714, 1716, 1748, 1764]
private def cover50 : M := (.node .or (.node .and (.node .and (.leaf 3) (.leaf 0)) (.node .and (.leaf 6) (.leaf 9))) (.node .and (.node .and (.node .and (.leaf 7) (.node .or (.node .and (.leaf 9) (.leaf 6)) (.node .and (.leaf 10) (.leaf 2)))) (.leaf 1)) (.node .or (.leaf 5) (.node .and (.leaf 6) (.leaf 4)))))
private theorem cert50 : checkedCover cover50 g50=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g51 : Fin 30 → Nat := ![596, 598, 610, 614, 626, 628, 630, 694, 722, 724, 726, 738, 742, 754, 756, 1106, 1110, 1138, 1142, 1234, 1238, 1266, 1268, 1620, 1652, 1682, 1714, 1716, 1748, 1764]
private def cover51 : M := (.node .or (.node .and (.node .and (.leaf 3) (.leaf 0)) (.node .and (.leaf 9) (.leaf 6))) (.node .and (.node .and (.node .and (.leaf 10) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .and (.leaf 7) (.leaf 2)))) (.leaf 1)) (.node .or (.leaf 5) (.node .and (.leaf 9) (.leaf 4)))))
private theorem cert51 : checkedCover cover51 g51=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem sat (a : Nat → Bool) (r c : Mask → Fin 16 → Bool) (edge : Fin 16 → Fin 16 → Bool)
    (v0 : a 585=true)
    (v1 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 630=true ∨ a 724=true ∨ a 738=true ∨ a 742=true ∨ a 756=true ∨ a 1620=true ∨ a 1634=true ∨ a 1638=true ∨ a 1652=true ∨ a 1748=true ∨ a 1762=true)
    (v2 : a 1206=true ∨ a 1254=true ∨ a 1268=true ∨ a 1702=true ∨ a 1716=true ∨ a 1764=true)
    (v3 : a 1110=true ∨ a 1138=true ∨ a 1142=true ∨ a 1234=true ∨ a 1238=true ∨ a 1266=true ∨ a 1618=true)
    (v4 : a 662=true ∨ a 690=true ∨ a 694=true ∨ a 722=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true)
    (v5 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 630=true ∨ a 724=true ∨ a 756=true ∨ a 1142=true ∨ a 1206=true ∨ a 1234=true ∨ a 1266=true ∨ a 1268=true ∨ a 1618=true ∨ a 1620=true ∨ a 1622=true ∨ a 1634=true ∨ a 1638=true ∨ a 1650=true ∨ a 1652=true ∨ a 1702=true ∨ a 1716=true ∨ a 1748=true ∨ a 1764=true)
    (v6 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 630=true ∨ a 694=true ∨ a 722=true ∨ a 724=true ∨ a 726=true ∨ a 738=true ∨ a 742=true ∨ a 754=true ∨ a 756=true ∨ a 1206=true ∨ a 1254=true ∨ a 1268=true ∨ a 1620=true ∨ a 1652=true ∨ a 1682=true ∨ a 1714=true ∨ a 1716=true ∨ a 1748=true ∨ a 1764=true)
    (v7 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 630=true ∨ a 738=true ∨ a 742=true ∨ a 1142=true ∨ a 1206=true ∨ a 1234=true ∨ a 1238=true ∨ a 1254=true ∨ a 1618=true ∨ a 1620=true ∨ a 1622=true ∨ a 1634=true ∨ a 1638=true ∨ a 1650=true ∨ a 1652=true ∨ a 1702=true ∨ a 1716=true ∨ a 1762=true ∨ a 1764=true)
    (v8 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 630=true ∨ a 694=true ∨ a 722=true ∨ a 724=true ∨ a 726=true ∨ a 738=true ∨ a 742=true ∨ a 754=true ∨ a 756=true ∨ a 1206=true ∨ a 1254=true ∨ a 1268=true ∨ a 1634=true ∨ a 1638=true ∨ a 1682=true ∨ a 1686=true ∨ a 1702=true ∨ a 1762=true ∨ a 1764=true)
    (v9 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 630=true ∨ a 724=true ∨ a 738=true ∨ a 756=true ∨ a 1142=true ∨ a 1206=true ∨ a 1268=true ∨ a 1618=true ∨ a 1620=true ∨ a 1622=true ∨ a 1634=true ∨ a 1638=true ∨ a 1650=true ∨ a 1652=true ∨ a 1702=true ∨ a 1716=true ∨ a 1748=true ∨ a 1762=true ∨ a 1764=true)
    (v10 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 630=true ∨ a 694=true ∨ a 722=true ∨ a 724=true ∨ a 726=true ∨ a 738=true ∨ a 742=true ∨ a 754=true ∨ a 756=true ∨ a 1206=true ∨ a 1254=true ∨ a 1268=true ∨ a 1620=true ∨ a 1634=true ∨ a 1652=true ∨ a 1716=true ∨ a 1748=true ∨ a 1762=true ∨ a 1764=true)
    (v11 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 630=true ∨ a 724=true ∨ a 738=true ∨ a 742=true ∨ a 1142=true ∨ a 1206=true ∨ a 1254=true ∨ a 1618=true ∨ a 1620=true ∨ a 1622=true ∨ a 1634=true ∨ a 1638=true ∨ a 1650=true ∨ a 1652=true ∨ a 1702=true ∨ a 1716=true ∨ a 1748=true ∨ a 1762=true ∨ a 1764=true)
    (v12 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 630=true ∨ a 694=true ∨ a 722=true ∨ a 724=true ∨ a 726=true ∨ a 738=true ∨ a 742=true ∨ a 754=true ∨ a 756=true ∨ a 1206=true ∨ a 1254=true ∨ a 1268=true ∨ a 1620=true ∨ a 1634=true ∨ a 1638=true ∨ a 1702=true ∨ a 1748=true ∨ a 1762=true ∨ a 1764=true)
    (v13 : a 596=true ∨ a 598=true ∨ a 628=true ∨ a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 724=true ∨ a 756=true ∨ a 1138=true ∨ a 1142=true ∨ a 1206=true ∨ a 1268=true ∨ a 1618=true ∨ a 1620=true ∨ a 1622=true ∨ a 1652=true ∨ a 1682=true ∨ a 1686=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1748=true ∨ a 1764=true)
    (v14 : a 596=true ∨ a 598=true ∨ a 628=true ∨ a 690=true ∨ a 694=true ∨ a 722=true ∨ a 724=true ∨ a 726=true ∨ a 756=true ∨ a 1106=true ∨ a 1110=true ∨ a 1138=true ∨ a 1142=true ∨ a 1206=true ∨ a 1234=true ∨ a 1238=true ∨ a 1254=true ∨ a 1266=true ∨ a 1268=true ∨ a 1620=true ∨ a 1652=true ∨ a 1716=true ∨ a 1748=true ∨ a 1764=true)
    (v15 : a 610=true ∨ a 614=true ∨ a 626=true ∨ a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 738=true ∨ a 742=true ∨ a 1110=true ∨ a 1142=true ∨ a 1206=true ∨ a 1254=true ∨ a 1618=true ∨ a 1634=true ∨ a 1638=true ∨ a 1650=true ∨ a 1682=true ∨ a 1686=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1762=true ∨ a 1764=true)
    (v16 : a 610=true ∨ a 614=true ∨ a 626=true ∨ a 662=true ∨ a 694=true ∨ a 722=true ∨ a 738=true ∨ a 742=true ∨ a 754=true ∨ a 1106=true ∨ a 1110=true ∨ a 1138=true ∨ a 1142=true ∨ a 1206=true ∨ a 1234=true ∨ a 1238=true ∨ a 1254=true ∨ a 1266=true ∨ a 1268=true ∨ a 1634=true ∨ a 1638=true ∨ a 1702=true ∨ a 1762=true ∨ a 1764=true)
    (v17 : a 610=true ∨ a 614=true ∨ a 626=true ∨ a 658=true ∨ a 662=true ∨ a 690=true ∨ a 738=true ∨ a 742=true ∨ a 1254=true ∨ a 1268=true ∨ a 1618=true ∨ a 1634=true ∨ a 1638=true ∨ a 1650=true ∨ a 1682=true ∨ a 1686=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1762=true ∨ a 1764=true)
    (v18 : a 610=true ∨ a 614=true ∨ a 626=true ∨ a 722=true ∨ a 738=true ∨ a 742=true ∨ a 754=true ∨ a 1106=true ∨ a 1110=true ∨ a 1138=true ∨ a 1234=true ∨ a 1238=true ∨ a 1254=true ∨ a 1266=true ∨ a 1268=true ∨ a 1634=true ∨ a 1638=true ∨ a 1702=true ∨ a 1716=true ∨ a 1762=true ∨ a 1764=true)
    (v19 : a 596=true ∨ a 598=true ∨ a 628=true ∨ a 658=true ∨ a 662=true ∨ a 690=true ∨ a 724=true ∨ a 756=true ∨ a 1254=true ∨ a 1268=true ∨ a 1618=true ∨ a 1620=true ∨ a 1622=true ∨ a 1652=true ∨ a 1682=true ∨ a 1686=true ∨ a 1702=true ∨ a 1714=true ∨ a 1716=true ∨ a 1748=true ∨ a 1764=true)
    (v20 : a 596=true ∨ a 598=true ∨ a 628=true ∨ a 722=true ∨ a 724=true ∨ a 726=true ∨ a 756=true ∨ a 1106=true ∨ a 1110=true ∨ a 1138=true ∨ a 1234=true ∨ a 1238=true ∨ a 1254=true ∨ a 1266=true ∨ a 1268=true ∨ a 1620=true ∨ a 1652=true ∨ a 1702=true ∨ a 1716=true ∨ a 1748=true ∨ a 1764=true)
    (v21 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 630=true ∨ a 694=true ∨ a 722=true ∨ a 724=true ∨ a 726=true ∨ a 738=true ∨ a 742=true ∨ a 754=true ∨ a 756=true ∨ a 1106=true ∨ a 1110=true ∨ a 1138=true ∨ a 1142=true ∨ a 1234=true ∨ a 1238=true ∨ a 1254=true ∨ a 1266=true ∨ a 1634=true ∨ a 1638=true ∨ a 1702=true ∨ a 1716=true ∨ a 1762=true ∨ a 1764=true)
    (v22 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 630=true ∨ a 694=true ∨ a 722=true ∨ a 724=true ∨ a 726=true ∨ a 738=true ∨ a 742=true ∨ a 754=true ∨ a 756=true ∨ a 1106=true ∨ a 1110=true ∨ a 1138=true ∨ a 1142=true ∨ a 1234=true ∨ a 1238=true ∨ a 1266=true ∨ a 1268=true ∨ a 1620=true ∨ a 1652=true ∨ a 1702=true ∨ a 1716=true ∨ a 1748=true ∨ a 1764=true)
    (v23 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 630=true ∨ a 658=true ∨ a 662=true ∨ a 690=true ∨ a 694=true ∨ a 724=true ∨ a 756=true ∨ a 1142=true ∨ a 1234=true ∨ a 1266=true ∨ a 1268=true ∨ a 1618=true ∨ a 1620=true ∨ a 1622=true ∨ a 1634=true ∨ a 1638=true ∨ a 1650=true ∨ a 1652=true ∨ a 1682=true ∨ a 1686=true ∨ a 1714=true ∨ a 1716=true ∨ a 1748=true ∨ a 1764=true)
    (v24 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 630=true ∨ a 694=true ∨ a 722=true ∨ a 724=true ∨ a 726=true ∨ a 738=true ∨ a 742=true ∨ a 754=true ∨ a 756=true ∨ a 1106=true ∨ a 1110=true ∨ a 1138=true ∨ a 1142=true ∨ a 1234=true ∨ a 1238=true ∨ a 1266=true ∨ a 1268=true ∨ a 1620=true ∨ a 1652=true ∨ a 1682=true ∨ a 1714=true ∨ a 1716=true ∨ a 1748=true ∨ a 1764=true)
    (v25 : r 585 3=true → r 585 5=true → edge 3 5=true)
    (v26 : r 585 3=true → r 585 7=true → edge 3 7=true)
    (v27 : r 585 3=true → r 585 14=true → edge 3 14=true)
    (v28 : r 585 5=true → r 585 10=true → edge 5 10=true)
    (v29 : r 585 5=true → r 585 14=true → edge 5 14=true)
    (v30 : r 585 7=true → r 585 14=true → edge 7 14=true)
    (v31 : r 596 1=true → r 596 4=true → edge 1 4=true)
    (v32 : r 596 2=true → r 596 4=true → edge 2 4=true)
    (v33 : r 596 2=true → r 596 7=true → edge 2 7=true)
    (v34 : r 596 2=true → r 596 8=true → edge 2 8=true)
    (v35 : r 596 2=true → r 596 10=true → edge 2 10=true)
    (v36 : r 596 2=true → r 596 12=true → edge 2 12=true)
    (v37 : r 596 2=true → r 596 14=true → edge 2 14=true)
    (v38 : r 596 4=true → r 596 14=true → edge 4 14=true)
    (v39 : r 596 8=true → r 596 12=true → edge 8 12=true)
    (v40 : r 598 8=true → r 598 12=true → edge 8 12=true)
    (v41 : r 610 0=true → r 610 5=true → edge 0 5=true)
    (v42 : r 610 0=true → r 610 6=true → edge 0 6=true)
    (v43 : r 610 0=true → r 610 10=true → edge 0 10=true)
    (v44 : r 610 0=true → r 610 14=true → edge 0 14=true)
    (v45 : r 610 3=true → r 610 6=true → edge 3 6=true)
    (v46 : r 610 6=true → r 610 8=true → edge 6 8=true)
    (v47 : r 610 6=true → r 610 12=true → edge 6 12=true)
    (v48 : r 610 8=true → r 610 12=true → edge 8 12=true)
    (v49 : r 614 0=true → r 614 5=true → edge 0 5=true)
    (v50 : r 614 0=true → r 614 14=true → edge 0 14=true)
    (v51 : r 614 6=true → r 614 8=true → edge 6 8=true)
    (v52 : r 614 6=true → r 614 10=true → edge 6 10=true)
    (v53 : r 614 6=true → r 614 12=true → edge 6 12=true)
    (v54 : r 614 8=true → r 614 12=true → edge 8 12=true)
    (v55 : r 626 8=true → r 626 12=true → edge 8 12=true)
    (v56 : r 628 2=true → r 628 8=true → edge 2 8=true)
    (v57 : r 628 2=true → r 628 12=true → edge 2 12=true)
    (v58 : r 628 2=true → r 628 14=true → edge 2 14=true)
    (v59 : r 628 8=true → r 628 12=true → edge 8 12=true)
    (v60 : r 628 10=true → r 628 12=true → edge 10 12=true)
    (v61 : r 630 8=true → r 630 12=true → edge 8 12=true)
    (v62 : r 658 0=true → r 658 3=true → edge 0 3=true)
    (v63 : r 658 0=true → r 658 7=true → edge 0 7=true)
    (v64 : r 658 0=true → r 658 14=true → edge 0 14=true)
    (v65 : r 658 3=true → r 658 4=true → edge 3 4=true)
    (v66 : r 658 4=true → r 658 7=true → edge 4 7=true)
    (v67 : r 658 4=true → r 658 14=true → edge 4 14=true)
    (v68 : r 658 9=true → r 658 14=true → edge 9 14=true)
    (v69 : r 662 0=true → r 662 4=true → edge 0 4=true)
    (v70 : r 662 0=true → r 662 7=true → edge 0 7=true)
    (v71 : r 662 0=true → r 662 9=true → edge 0 9=true)
    (v72 : r 662 0=true → r 662 12=true → edge 0 12=true)
    (v73 : r 662 0=true → r 662 14=true → edge 0 14=true)
    (v74 : r 662 2=true → r 662 12=true → edge 2 12=true)
    (v75 : r 662 2=true → r 662 14=true → edge 2 14=true)
    (v76 : r 662 4=true → r 662 9=true → edge 4 9=true)
    (v77 : r 662 4=true → r 662 12=true → edge 4 12=true)
    (v78 : r 662 4=true → r 662 14=true → edge 4 14=true)
    (v79 : r 662 9=true → r 662 12=true → edge 9 12=true)
    (v80 : r 662 9=true → r 662 14=true → edge 9 14=true)
    (v81 : r 690 0=true → r 690 4=true → edge 0 4=true)
    (v82 : r 690 0=true → r 690 6=true → edge 0 6=true)
    (v83 : r 690 0=true → r 690 9=true → edge 0 9=true)
    (v84 : r 690 0=true → r 690 12=true → edge 0 12=true)
    (v85 : r 690 0=true → r 690 14=true → edge 0 14=true)
    (v86 : r 690 3=true → r 690 4=true → edge 3 4=true)
    (v87 : r 690 4=true → r 690 9=true → edge 4 9=true)
    (v88 : r 690 4=true → r 690 12=true → edge 4 12=true)
    (v89 : r 690 4=true → r 690 14=true → edge 4 14=true)
    (v90 : r 690 6=true → r 690 12=true → edge 6 12=true)
    (v91 : r 690 6=true → r 690 14=true → edge 6 14=true)
    (v92 : r 690 9=true → r 690 12=true → edge 9 12=true)
    (v93 : r 690 9=true → r 690 14=true → edge 9 14=true)
    (v94 : r 694 0=true → r 694 4=true → edge 0 4=true)
    (v95 : r 694 0=true → r 694 12=true → edge 0 12=true)
    (v96 : r 694 2=true → r 694 12=true → edge 2 12=true)
    (v97 : r 694 4=true → r 694 12=true → edge 4 12=true)
    (v98 : r 694 6=true → r 694 12=true → edge 6 12=true)
    (v99 : r 694 9=true → r 694 12=true → edge 9 12=true)
    (v100 : r 722 0=true → r 722 4=true → edge 0 4=true)
    (v101 : r 722 0=true → r 722 9=true → edge 0 9=true)
    (v102 : r 722 0=true → r 722 12=true → edge 0 12=true)
    (v103 : r 722 3=true → r 722 4=true → edge 3 4=true)
    (v104 : r 722 3=true → r 722 9=true → edge 3 9=true)
    (v105 : r 722 3=true → r 722 12=true → edge 3 12=true)
    (v106 : r 722 4=true → r 722 9=true → edge 4 9=true)
    (v107 : r 722 4=true → r 722 12=true → edge 4 12=true)
    (v108 : r 722 7=true → r 722 9=true → edge 7 9=true)
    (v109 : r 722 7=true → r 722 12=true → edge 7 12=true)
    (v110 : r 722 9=true → r 722 12=true → edge 9 12=true)
    (v111 : r 724 1=true → r 724 4=true → edge 1 4=true)
    (v112 : r 724 2=true → r 724 4=true → edge 2 4=true)
    (v113 : r 724 2=true → r 724 7=true → edge 2 7=true)
    (v114 : r 724 2=true → r 724 8=true → edge 2 8=true)
    (v115 : r 724 2=true → r 724 12=true → edge 2 12=true)
    (v116 : r 724 2=true → r 724 14=true → edge 2 14=true)
    (v117 : r 724 8=true → r 724 9=true → edge 8 9=true)
    (v118 : r 724 8=true → r 724 12=true → edge 8 12=true)
    (v119 : r 724 9=true → r 724 14=true → edge 9 14=true)
    (v120 : r 738 0=true → r 738 6=true → edge 0 6=true)
    (v121 : r 738 3=true → r 738 6=true → edge 3 6=true)
    (v122 : r 738 6=true → r 738 8=true → edge 6 8=true)
    (v123 : r 738 6=true → r 738 12=true → edge 6 12=true)
    (v124 : r 738 6=true → r 738 14=true → edge 6 14=true)
    (v125 : r 738 8=true → r 738 12=true → edge 8 12=true)
    (v126 : r 738 9=true → r 738 14=true → edge 9 14=true)
    (v127 : r 742 8=true → r 742 12=true → edge 8 12=true)
    (v128 : r 756 8=true → r 756 12=true → edge 8 12=true)
    (v129 : r 1106 0=true → r 1106 3=true → edge 0 3=true)
    (v130 : r 1106 0=true → r 1106 7=true → edge 0 7=true)
    (v131 : r 1106 0=true → r 1106 10=true → edge 0 10=true)
    (v132 : r 1106 3=true → r 1106 4=true → edge 3 4=true)
    (v133 : r 1106 3=true → r 1106 13=true → edge 3 13=true)
    (v134 : r 1106 4=true → r 1106 7=true → edge 4 7=true)
    (v135 : r 1106 4=true → r 1106 10=true → edge 4 10=true)
    (v136 : r 1106 10=true → r 1106 13=true → edge 10 13=true)
    (v137 : r 1110 0=true → r 1110 7=true → edge 0 7=true)
    (v138 : r 1110 0=true → r 1110 8=true → edge 0 8=true)
    (v139 : r 1110 0=true → r 1110 10=true → edge 0 10=true)
    (v140 : r 1110 0=true → r 1110 13=true → edge 0 13=true)
    (v141 : r 1110 2=true → r 1110 4=true → edge 2 4=true)
    (v142 : r 1110 2=true → r 1110 8=true → edge 2 8=true)
    (v143 : r 1110 2=true → r 1110 10=true → edge 2 10=true)
    (v144 : r 1110 4=true → r 1110 8=true → edge 4 8=true)
    (v145 : r 1110 4=true → r 1110 10=true → edge 4 10=true)
    (v146 : r 1110 4=true → r 1110 13=true → edge 4 13=true)
    (v147 : r 1110 8=true → r 1110 13=true → edge 8 13=true)
    (v148 : r 1110 10=true → r 1110 13=true → edge 10 13=true)
    (v149 : r 1138 0=true → r 1138 8=true → edge 0 8=true)
    (v150 : r 1138 0=true → r 1138 10=true → edge 0 10=true)
    (v151 : r 1138 0=true → r 1138 13=true → edge 0 13=true)
    (v152 : r 1138 3=true → r 1138 4=true → edge 3 4=true)
    (v153 : r 1138 3=true → r 1138 13=true → edge 3 13=true)
    (v154 : r 1138 4=true → r 1138 8=true → edge 4 8=true)
    (v155 : r 1138 4=true → r 1138 10=true → edge 4 10=true)
    (v156 : r 1138 4=true → r 1138 13=true → edge 4 13=true)
    (v157 : r 1138 6=true → r 1138 8=true → edge 6 8=true)
    (v158 : r 1138 6=true → r 1138 10=true → edge 6 10=true)
    (v159 : r 1138 8=true → r 1138 13=true → edge 8 13=true)
    (v160 : r 1138 10=true → r 1138 13=true → edge 10 13=true)
    (v161 : r 1142 0=true → r 1142 8=true → edge 0 8=true)
    (v162 : r 1142 0=true → r 1142 13=true → edge 0 13=true)
    (v163 : r 1142 2=true → r 1142 8=true → edge 2 8=true)
    (v164 : r 1142 4=true → r 1142 8=true → edge 4 8=true)
    (v165 : r 1142 4=true → r 1142 13=true → edge 4 13=true)
    (v166 : r 1142 6=true → r 1142 8=true → edge 6 8=true)
    (v167 : r 1142 8=true → r 1142 13=true → edge 8 13=true)
    (v168 : r 1206 0=true → r 1206 2=true → edge 0 2=true)
    (v169 : r 1206 2=true → r 1206 6=true → edge 2 6=true)
    (v170 : r 1206 2=true → r 1206 9=true → edge 2 9=true)
    (v171 : r 1206 2=true → r 1206 13=true → edge 2 13=true)
    (v172 : r 1206 4=true → r 1206 6=true → edge 4 6=true)
    (v173 : r 1206 6=true → r 1206 9=true → edge 6 9=true)
    (v174 : r 1206 6=true → r 1206 13=true → edge 6 13=true)
    (v175 : r 1206 9=true → r 1206 13=true → edge 9 13=true)
    (v176 : r 1234 0=true → r 1234 3=true → edge 0 3=true)
    (v177 : r 1234 0=true → r 1234 7=true → edge 0 7=true)
    (v178 : r 1234 0=true → r 1234 8=true → edge 0 8=true)
    (v179 : r 1234 0=true → r 1234 13=true → edge 0 13=true)
    (v180 : r 1234 3=true → r 1234 4=true → edge 3 4=true)
    (v181 : r 1234 3=true → r 1234 9=true → edge 3 9=true)
    (v182 : r 1234 3=true → r 1234 13=true → edge 3 13=true)
    (v183 : r 1234 4=true → r 1234 7=true → edge 4 7=true)
    (v184 : r 1234 4=true → r 1234 8=true → edge 4 8=true)
    (v185 : r 1234 4=true → r 1234 13=true → edge 4 13=true)
    (v186 : r 1234 7=true → r 1234 9=true → edge 7 9=true)
    (v187 : r 1234 7=true → r 1234 13=true → edge 7 13=true)
    (v188 : r 1234 8=true → r 1234 9=true → edge 8 9=true)
    (v189 : r 1234 8=true → r 1234 13=true → edge 8 13=true)
    (v190 : r 1238 0=true → r 1238 2=true → edge 0 2=true)
    (v191 : r 1238 0=true → r 1238 7=true → edge 0 7=true)
    (v192 : r 1238 0=true → r 1238 8=true → edge 0 8=true)
    (v193 : r 1238 0=true → r 1238 13=true → edge 0 13=true)
    (v194 : r 1238 2=true → r 1238 4=true → edge 2 4=true)
    (v195 : r 1238 4=true → r 1238 7=true → edge 4 7=true)
    (v196 : r 1238 4=true → r 1238 8=true → edge 4 8=true)
    (v197 : r 1238 4=true → r 1238 13=true → edge 4 13=true)
    (v198 : r 1238 7=true → r 1238 9=true → edge 7 9=true)
    (v199 : r 1238 7=true → r 1238 13=true → edge 7 13=true)
    (v200 : r 1238 8=true → r 1238 9=true → edge 8 9=true)
    (v201 : r 1238 8=true → r 1238 13=true → edge 8 13=true)
    (v202 : r 1254 2=true → r 1254 6=true → edge 2 6=true)
    (v203 : r 1254 2=true → r 1254 9=true → edge 2 9=true)
    (v204 : r 1254 2=true → r 1254 13=true → edge 2 13=true)
    (v205 : r 1254 5=true → r 1254 13=true → edge 5 13=true)
    (v206 : r 1254 6=true → r 1254 9=true → edge 6 9=true)
    (v207 : r 1254 6=true → r 1254 13=true → edge 6 13=true)
    (v208 : r 1254 8=true → r 1254 9=true → edge 8 9=true)
    (v209 : r 1254 9=true → r 1254 13=true → edge 9 13=true)
    (v210 : r 1266 0=true → r 1266 3=true → edge 0 3=true)
    (v211 : r 1266 0=true → r 1266 6=true → edge 0 6=true)
    (v212 : r 1266 0=true → r 1266 8=true → edge 0 8=true)
    (v213 : r 1266 0=true → r 1266 13=true → edge 0 13=true)
    (v214 : r 1266 3=true → r 1266 4=true → edge 3 4=true)
    (v215 : r 1266 3=true → r 1266 9=true → edge 3 9=true)
    (v216 : r 1266 4=true → r 1266 6=true → edge 4 6=true)
    (v217 : r 1266 4=true → r 1266 8=true → edge 4 8=true)
    (v218 : r 1266 4=true → r 1266 13=true → edge 4 13=true)
    (v219 : r 1266 6=true → r 1266 8=true → edge 6 8=true)
    (v220 : r 1266 8=true → r 1266 9=true → edge 8 9=true)
    (v221 : r 1266 8=true → r 1266 13=true → edge 8 13=true)
    (v222 : r 1268 1=true → r 1268 13=true → edge 1 13=true)
    (v223 : r 1268 2=true → r 1268 6=true → edge 2 6=true)
    (v224 : r 1268 2=true → r 1268 9=true → edge 2 9=true)
    (v225 : r 1268 2=true → r 1268 13=true → edge 2 13=true)
    (v226 : r 1268 6=true → r 1268 8=true → edge 6 8=true)
    (v227 : r 1268 6=true → r 1268 9=true → edge 6 9=true)
    (v228 : r 1268 6=true → r 1268 13=true → edge 6 13=true)
    (v229 : r 1268 9=true → r 1268 13=true → edge 9 13=true)
    (v230 : r 1618 0=true → r 1618 8=true → edge 0 8=true)
    (v231 : r 1618 0=true → r 1618 13=true → edge 0 13=true)
    (v232 : r 1618 3=true → r 1618 4=true → edge 3 4=true)
    (v233 : r 1618 3=true → r 1618 8=true → edge 3 8=true)
    (v234 : r 1618 3=true → r 1618 13=true → edge 3 13=true)
    (v235 : r 1618 4=true → r 1618 8=true → edge 4 8=true)
    (v236 : r 1618 4=true → r 1618 13=true → edge 4 13=true)
    (v237 : r 1618 7=true → r 1618 8=true → edge 7 8=true)
    (v238 : r 1618 7=true → r 1618 13=true → edge 7 13=true)
    (v239 : r 1618 8=true → r 1618 13=true → edge 8 13=true)
    (v240 : r 1620 1=true → r 1620 4=true → edge 1 4=true)
    (v241 : r 1620 2=true → r 1620 4=true → edge 2 4=true)
    (v242 : r 1620 2=true → r 1620 7=true → edge 2 7=true)
    (v243 : r 1620 2=true → r 1620 8=true → edge 2 8=true)
    (v244 : r 1620 2=true → r 1620 10=true → edge 2 10=true)
    (v245 : r 1620 2=true → r 1620 12=true → edge 2 12=true)
    (v246 : r 1620 7=true → r 1620 8=true → edge 7 8=true)
    (v247 : r 1620 8=true → r 1620 12=true → edge 8 12=true)
    (v248 : r 1620 10=true → r 1620 13=true → edge 10 13=true)
    (v249 : r 1634 0=true → r 1634 6=true → edge 0 6=true)
    (v250 : r 1634 3=true → r 1634 6=true → edge 3 6=true)
    (v251 : r 1634 3=true → r 1634 8=true → edge 3 8=true)
    (v252 : r 1634 6=true → r 1634 8=true → edge 6 8=true)
    (v253 : r 1634 6=true → r 1634 10=true → edge 6 10=true)
    (v254 : r 1634 6=true → r 1634 12=true → edge 6 12=true)
    (v255 : r 1634 8=true → r 1634 12=true → edge 8 12=true)
    (v256 : r 1634 10=true → r 1634 13=true → edge 10 13=true)
    (v257 : r 1638 8=true → r 1638 12=true → edge 8 12=true)
    (v258 : r 1652 8=true → r 1652 12=true → edge 8 12=true)
    (v259 : r 1682 0=true → r 1682 3=true → edge 0 3=true)
    (v260 : r 1682 0=true → r 1682 4=true → edge 0 4=true)
    (v261 : r 1682 0=true → r 1682 7=true → edge 0 7=true)
    (v262 : r 1682 0=true → r 1682 9=true → edge 0 9=true)
    (v263 : r 1682 0=true → r 1682 12=true → edge 0 12=true)
    (v264 : r 1682 3=true → r 1682 4=true → edge 3 4=true)
    (v265 : r 1682 3=true → r 1682 9=true → edge 3 9=true)
    (v266 : r 1682 3=true → r 1682 13=true → edge 3 13=true)
    (v267 : r 1682 4=true → r 1682 7=true → edge 4 7=true)
    (v268 : r 1682 4=true → r 1682 9=true → edge 4 9=true)
    (v269 : r 1682 4=true → r 1682 12=true → edge 4 12=true)
    (v270 : r 1682 7=true → r 1682 9=true → edge 7 9=true)
    (v271 : r 1682 7=true → r 1682 13=true → edge 7 13=true)
    (v272 : r 1682 9=true → r 1682 12=true → edge 9 12=true)
    (v273 : r 1682 12=true → r 1682 13=true → edge 12 13=true)
    (v274 : r 1686 0=true → r 1686 2=true → edge 0 2=true)
    (v275 : r 1686 0=true → r 1686 4=true → edge 0 4=true)
    (v276 : r 1686 0=true → r 1686 7=true → edge 0 7=true)
    (v277 : r 1686 0=true → r 1686 9=true → edge 0 9=true)
    (v278 : r 1686 0=true → r 1686 12=true → edge 0 12=true)
    (v279 : r 1686 2=true → r 1686 4=true → edge 2 4=true)
    (v280 : r 1686 4=true → r 1686 7=true → edge 4 7=true)
    (v281 : r 1686 4=true → r 1686 9=true → edge 4 9=true)
    (v282 : r 1686 4=true → r 1686 12=true → edge 4 12=true)
    (v283 : r 1686 7=true → r 1686 9=true → edge 7 9=true)
    (v284 : r 1686 7=true → r 1686 13=true → edge 7 13=true)
    (v285 : r 1686 9=true → r 1686 12=true → edge 9 12=true)
    (v286 : r 1686 12=true → r 1686 13=true → edge 12 13=true)
    (v287 : r 1702 0=true → r 1702 5=true → edge 0 5=true)
    (v288 : r 1702 2=true → r 1702 6=true → edge 2 6=true)
    (v289 : r 1702 2=true → r 1702 9=true → edge 2 9=true)
    (v290 : r 1702 2=true → r 1702 12=true → edge 2 12=true)
    (v291 : r 1702 2=true → r 1702 13=true → edge 2 13=true)
    (v292 : r 1702 5=true → r 1702 9=true → edge 5 9=true)
    (v293 : r 1702 6=true → r 1702 9=true → edge 6 9=true)
    (v294 : r 1702 6=true → r 1702 13=true → edge 6 13=true)
    (v295 : r 1702 9=true → r 1702 13=true → edge 9 13=true)
    (v296 : r 1702 12=true → r 1702 13=true → edge 12 13=true)
    (v297 : r 1714 0=true → r 1714 3=true → edge 0 3=true)
    (v298 : r 1714 0=true → r 1714 4=true → edge 0 4=true)
    (v299 : r 1714 0=true → r 1714 6=true → edge 0 6=true)
    (v300 : r 1714 0=true → r 1714 9=true → edge 0 9=true)
    (v301 : r 1714 0=true → r 1714 12=true → edge 0 12=true)
    (v302 : r 1714 3=true → r 1714 4=true → edge 3 4=true)
    (v303 : r 1714 3=true → r 1714 13=true → edge 3 13=true)
    (v304 : r 1714 4=true → r 1714 6=true → edge 4 6=true)
    (v305 : r 1714 4=true → r 1714 9=true → edge 4 9=true)
    (v306 : r 1714 4=true → r 1714 12=true → edge 4 12=true)
    (v307 : r 1714 6=true → r 1714 12=true → edge 6 12=true)
    (v308 : r 1714 9=true → r 1714 12=true → edge 9 12=true)
    (v309 : r 1714 12=true → r 1714 13=true → edge 12 13=true)
    (v310 : r 1716 1=true → r 1716 4=true → edge 1 4=true)
    (v311 : r 1716 1=true → r 1716 9=true → edge 1 9=true)
    (v312 : r 1716 2=true → r 1716 6=true → edge 2 6=true)
    (v313 : r 1716 2=true → r 1716 9=true → edge 2 9=true)
    (v314 : r 1716 2=true → r 1716 13=true → edge 2 13=true)
    (v315 : r 1716 6=true → r 1716 9=true → edge 6 9=true)
    (v316 : r 1716 6=true → r 1716 12=true → edge 6 12=true)
    (v317 : r 1716 6=true → r 1716 13=true → edge 6 13=true)
    (v318 : r 1716 9=true → r 1716 13=true → edge 9 13=true)
    (v319 : r 1748 2=true → r 1748 4=true → edge 2 4=true)
    (v320 : r 1748 2=true → r 1748 12=true → edge 2 12=true)
    (v321 : r 1748 8=true → r 1748 12=true → edge 8 12=true)
    (v322 : r 1762 0=true → r 1762 6=true → edge 0 6=true)
    (v323 : r 1762 6=true → r 1762 8=true → edge 6 8=true)
    (v324 : r 1762 6=true → r 1762 12=true → edge 6 12=true)
    (v325 : r 1762 8=true → r 1762 12=true → edge 8 12=true)
    (v326 : r 1764 2=true → r 1764 6=true → edge 2 6=true)
    (v327 : r 1764 2=true → r 1764 9=true → edge 2 9=true)
    (v328 : r 1764 2=true → r 1764 13=true → edge 2 13=true)
    (v329 : r 1764 5=true → r 1764 9=true → edge 5 9=true)
    (v330 : r 1764 5=true → r 1764 13=true → edge 5 13=true)
    (v331 : r 1764 6=true → r 1764 9=true → edge 6 9=true)
    (v332 : r 1764 6=true → r 1764 13=true → edge 6 13=true)
    (v333 : r 1764 9=true → r 1764 13=true → edge 9 13=true)
    (v334 : c 1601 0=true → c 1601 14=true → edge 0 14=false)
    (v335 : c 1601 2=true → c 1601 6=true → edge 2 6=false)
    (v336 : c 1601 2=true → c 1601 14=true → edge 2 14=false)
    (v337 : c 1601 4=true → c 1601 14=true → edge 4 14=false)
    (v338 : c 1601 6=true → c 1601 14=true → edge 6 14=false)
    (v339 : c 1601 9=true → c 1601 14=true → edge 9 14=false)
    (v340 : c 705 0=true → c 705 10=true → edge 0 10=false)
    (v341 : c 705 2=true → c 705 10=true → edge 2 10=false)
    (v342 : c 705 4=true → c 705 10=true → edge 4 10=false)
    (v343 : c 705 6=true → c 705 10=true → edge 6 10=false)
    (v344 : c 705 10=true → c 705 13=true → edge 10 13=false)
    (v345 : c 609 0=true → c 609 7=true → edge 0 7=false)
    (v346 : c 609 2=true → c 609 9=true → edge 2 9=false)
    (v347 : c 609 2=true → c 609 13=true → edge 2 13=false)
    (v348 : c 609 4=true → c 609 7=true → edge 4 7=false)
    (v349 : c 609 7=true → c 609 9=true → edge 7 9=false)
    (v350 : c 609 7=true → c 609 13=true → edge 7 13=false)
    (v351 : c 1632 0=true → c 1632 2=true → edge 0 2=false)
    (v352 : c 1632 0=true → c 1632 9=true → edge 0 9=false)
    (v353 : c 1632 2=true → c 1632 7=true → edge 2 7=false)
    (v354 : c 1632 2=true → c 1632 14=true → edge 2 14=false)
    (v355 : c 1632 7=true → c 1632 9=true → edge 7 9=false)
    (v356 : c 1632 9=true → c 1632 14=true → edge 9 14=false)
    (v357 : c 736 0=true → c 736 2=true → edge 0 2=false)
    (v358 : c 736 0=true → c 736 7=true → edge 0 7=false)
    (v359 : c 736 0=true → c 736 10=true → edge 0 10=false)
    (v360 : c 736 0=true → c 736 13=true → edge 0 13=false)
    (v361 : c 736 2=true → c 736 7=true → edge 2 7=false)
    (v362 : c 736 2=true → c 736 10=true → edge 2 10=false)
    (v363 : c 736 7=true → c 736 13=true → edge 7 13=false)
    (v364 : c 736 10=true → c 736 13=true → edge 10 13=false)
    (v365 : c 1760 0=true → c 1760 2=true → edge 0 2=false)
    (v366 : c 593 0=true → c 593 2=true → edge 0 2=false)
    (v367 : c 593 0=true → c 593 5=true → edge 0 5=false)
    (v368 : c 593 2=true → c 593 6=true → edge 2 6=false)
    (v369 : c 593 2=true → c 593 9=true → edge 2 9=false)
    (v370 : c 593 2=true → c 593 13=true → edge 2 13=false)
    (v371 : c 593 5=true → c 593 9=true → edge 5 9=false)
    (v372 : c 593 5=true → c 593 13=true → edge 5 13=false)
    (v373 : c 1616 0=true → c 1616 2=true → edge 0 2=false)
    (v374 : c 1616 0=true → c 1616 5=true → edge 0 5=false)
    (v375 : c 1616 0=true → c 1616 14=true → edge 0 14=false)
    (v376 : c 720 0=true → c 720 2=true → edge 0 2=false)
    (v377 : c 720 0=true → c 720 5=true → edge 0 5=false)
    (v378 : c 720 0=true → c 720 10=true → edge 0 10=false)
    (v379 : c 625 0=true → c 625 2=true → edge 0 2=false)
    (v380 : c 625 2=true → c 625 13=true → edge 2 13=false)
    (v381 : c 581 0=true → c 581 3=true → edge 0 3=false)
    (v382 : c 581 0=true → c 581 4=true → edge 0 4=false)
    (v383 : c 581 3=true → c 581 4=true → edge 3 4=false)
    (v384 : c 581 3=true → c 581 9=true → edge 3 9=false)
    (v385 : c 581 3=true → c 581 13=true → edge 3 13=false)
    (v386 : c 581 4=true → c 581 6=true → edge 4 6=false)
    (v387 : c 581 6=true → c 581 9=true → edge 6 9=false)
    (v388 : c 581 6=true → c 581 13=true → edge 6 13=false)
    (v389 : c 1604 3=true → c 1604 6=true → edge 3 6=false)
    (v390 : c 1604 3=true → c 1604 9=true → edge 3 9=false)
    (v391 : c 1604 4=true → c 1604 6=true → edge 4 6=false)
    (v392 : c 1604 4=true → c 1604 9=true → edge 4 9=false)
    (v393 : c 1604 6=true → c 1604 14=true → edge 6 14=false)
    (v394 : c 1604 9=true → c 1604 14=true → edge 9 14=false)
    (v395 : c 708 3=true → c 708 6=true → edge 3 6=false)
    (v396 : c 708 3=true → c 708 13=true → edge 3 13=false)
    (v397 : c 708 4=true → c 708 6=true → edge 4 6=false)
    (v398 : c 708 4=true → c 708 13=true → edge 4 13=false)
    (v399 : c 708 6=true → c 708 10=true → edge 6 10=false)
    (v400 : c 708 10=true → c 708 13=true → edge 10 13=false)
    (v401 : c 1732 4=true → c 1732 6=true → edge 4 6=false)
    (v402 : c 613 0=true → c 613 4=true → edge 0 4=false)
    (v403 : c 613 0=true → c 613 9=true → edge 0 9=false)
    (v404 : c 613 0=true → c 613 13=true → edge 0 13=false)
    (v405 : c 613 4=true → c 613 9=true → edge 4 9=false)
    (v406 : c 613 4=true → c 613 13=true → edge 4 13=false)
    (v407 : c 1636 0=true → c 1636 4=true → edge 0 4=false)
    (v408 : c 1636 0=true → c 1636 9=true → edge 0 9=false)
    (v409 : c 1636 3=true → c 1636 7=true → edge 3 7=false)
    (v410 : c 1636 3=true → c 1636 9=true → edge 3 9=false)
    (v411 : c 1636 4=true → c 1636 9=true → edge 4 9=false)
    (v412 : c 1636 7=true → c 1636 9=true → edge 7 9=false)
    (v413 : c 740 0=true → c 740 4=true → edge 0 4=false)
    (v414 : c 740 0=true → c 740 13=true → edge 0 13=false)
    (v415 : c 740 3=true → c 740 7=true → edge 3 7=false)
    (v416 : c 740 3=true → c 740 13=true → edge 3 13=false)
    (v417 : c 740 4=true → c 740 13=true → edge 4 13=false)
    (v418 : c 740 7=true → c 740 13=true → edge 7 13=false)
    (v419 : c 533 0=true → c 533 8=true → edge 0 8=false)
    (v420 : c 533 8=true → c 533 9=true → edge 8 9=false)
    (v421 : c 660 0=true → c 660 6=true → edge 0 6=false)
    (v422 : c 660 0=true → c 660 8=true → edge 0 8=false)
    (v423 : c 660 0=true → c 660 13=true → edge 0 13=false)
    (v424 : c 660 6=true → c 660 8=true → edge 6 8=false)
    (v425 : c 660 8=true → c 660 13=true → edge 8 13=false)
    (v426 : c 1684 0=true → c 1684 6=true → edge 0 6=false)
    (v427 : c 1684 0=true → c 1684 8=true → edge 0 8=false)
    (v428 : c 1684 3=true → c 1684 6=true → edge 3 6=false)
    (v429 : c 1684 3=true → c 1684 8=true → edge 3 8=false)
    (v430 : c 1684 6=true → c 1684 8=true → edge 6 8=false)
    (v431 : c 1108 0=true → c 1108 6=true → edge 0 6=false)
    (v432 : c 1108 0=true → c 1108 9=true → edge 0 9=false)
    (v433 : c 1108 0=true → c 1108 12=true → edge 0 12=false)
    (v434 : c 1108 6=true → c 1108 12=true → edge 6 12=false)
    (v435 : c 1108 9=true → c 1108 12=true → edge 9 12=false)
    (v436 : c 1236 0=true → c 1236 6=true → edge 0 6=false)
    (v437 : c 1236 0=true → c 1236 12=true → edge 0 12=false)
    (v438 : c 1236 3=true → c 1236 6=true → edge 3 6=false)
    (v439 : c 1236 3=true → c 1236 12=true → edge 3 12=false)
    (v440 : c 1236 6=true → c 1236 12=true → edge 6 12=false)
    (v441 : c 564 0=true → c 564 8=true → edge 0 8=false)
    (v442 : c 564 8=true → c 564 9=true → edge 8 9=false)
    (v443 : c 564 8=true → c 564 13=true → edge 8 13=false)
    (v444 : c 1588 8=true → c 1588 9=true → edge 8 9=false)
    (v445 : c 692 0=true → c 692 8=true → edge 0 8=false)
    (v446 : c 692 0=true → c 692 13=true → edge 0 13=false)
    (v447 : c 692 3=true → c 692 13=true → edge 3 13=false)
    (v448 : c 692 7=true → c 692 13=true → edge 7 13=false)
    (v449 : c 692 8=true → c 692 13=true → edge 8 13=false)
    (v450 : c 1140 0=true → c 1140 9=true → edge 0 9=false)
    (v451 : c 1140 0=true → c 1140 12=true → edge 0 12=false)
    (v452 : c 1140 0=true → c 1140 14=true → edge 0 14=false)
    (v453 : c 1140 3=true → c 1140 9=true → edge 3 9=false)
    (v454 : c 1140 3=true → c 1140 14=true → edge 3 14=false)
    (v455 : c 1140 7=true → c 1140 9=true → edge 7 9=false)
    (v456 : c 1140 7=true → c 1140 14=true → edge 7 14=false)
    (v457 : c 1140 9=true → c 1140 12=true → edge 9 12=false)
    (v458 : c 1140 9=true → c 1140 14=true → edge 9 14=false)
    (v459 : c 244 12=true → c 244 13=true → edge 12 13=false)
    (v460 : c 579 1=true → c 579 4=true → edge 1 4=false)
    (v461 : c 579 1=true → c 579 9=true → edge 1 9=false)
    (v462 : c 579 1=true → c 579 13=true → edge 1 13=false)
    (v463 : c 579 2=true → c 579 6=true → edge 2 6=false)
    (v464 : c 579 4=true → c 579 6=true → edge 4 6=false)
    (v465 : c 579 6=true → c 579 9=true → edge 6 9=false)
    (v466 : c 579 6=true → c 579 13=true → edge 6 13=false)
    (v467 : c 1602 2=true → c 1602 6=true → edge 2 6=false)
    (v468 : c 1602 4=true → c 1602 6=true → edge 4 6=false)
    (v469 : c 706 4=true → c 706 6=true → edge 4 6=false)
    (v470 : c 547 4=true → c 547 8=true → edge 4 8=false)
    (v471 : c 547 8=true → c 547 9=true → edge 8 9=false)
    (v472 : c 674 2=true → c 674 4=true → edge 2 4=false)
    (v473 : c 674 2=true → c 674 8=true → edge 2 8=false)
    (v474 : c 674 4=true → c 674 8=true → edge 4 8=false)
    (v475 : c 674 4=true → c 674 13=true → edge 4 13=false)
    (v476 : c 674 8=true → c 674 13=true → edge 8 13=false)
    (v477 : c 1698 1=true → c 1698 4=true → edge 1 4=false)
    (v478 : c 1698 2=true → c 1698 4=true → edge 2 4=false)
    (v479 : c 1698 2=true → c 1698 7=true → edge 2 7=false)
    (v480 : c 1698 2=true → c 1698 8=true → edge 2 8=false)
    (v481 : c 1698 4=true → c 1698 8=true → edge 4 8=false)
    (v482 : c 1698 7=true → c 1698 8=true → edge 7 8=false)
    (v483 : c 99 4=true → c 99 12=true → edge 4 12=false)
    (v484 : c 99 9=true → c 99 12=true → edge 9 12=false)
    (v485 : c 99 12=true → c 99 13=true → edge 12 13=false)
    (v486 : c 1122 2=true → c 1122 4=true → edge 2 4=false)
    (v487 : c 1122 2=true → c 1122 12=true → edge 2 12=false)
    (v488 : c 1122 2=true → c 1122 14=true → edge 2 14=false)
    (v489 : c 1122 4=true → c 1122 9=true → edge 4 9=false)
    (v490 : c 1122 4=true → c 1122 12=true → edge 4 12=false)
    (v491 : c 1122 4=true → c 1122 14=true → edge 4 14=false)
    (v492 : c 1122 9=true → c 1122 12=true → edge 9 12=false)
    (v493 : c 226 4=true → c 226 12=true → edge 4 12=false)
    (v494 : c 226 12=true → c 226 13=true → edge 12 13=false)
    (v495 : c 1250 1=true → c 1250 4=true → edge 1 4=false)
    (v496 : c 1250 2=true → c 1250 4=true → edge 2 4=false)
    (v497 : c 1250 2=true → c 1250 7=true → edge 2 7=false)
    (v498 : c 1250 4=true → c 1250 12=true → edge 4 12=false)
    (v499 : c 1250 7=true → c 1250 12=true → edge 7 12=false)
    (v500 : c 1554 6=true → c 1554 8=true → edge 6 8=false)
    (v501 : c 1554 8=true → c 1554 9=true → edge 8 9=false)
    (v502 : c 1170 2=true → c 1170 12=true → edge 2 12=false)
    (v503 : c 1170 6=true → c 1170 8=true → edge 6 8=false)
    (v504 : c 1170 6=true → c 1170 12=true → edge 6 12=false)
    (v505 : c 1170 8=true → c 1170 12=true → edge 8 12=false)
    (v506 : c 594 2=true → c 594 6=true → edge 2 6=false)
    (v507 : c 594 2=true → c 594 9=true → edge 2 9=false)
    (v508 : c 594 2=true → c 594 13=true → edge 2 13=false)
    (v509 : c 594 5=true → c 594 9=true → edge 5 9=false)
    (v510 : c 594 5=true → c 594 13=true → edge 5 13=false)
    (v511 : c 594 6=true → c 594 9=true → edge 6 9=false)
    (v512 : c 594 6=true → c 594 13=true → edge 6 13=false)
    (v513 : c 594 9=true → c 594 13=true → edge 9 13=false)
    (v514 : c 1586 8=true → c 1586 9=true → edge 8 9=false)
    (v515 : c 1202 2=true → c 1202 8=true → edge 2 8=false)
    (v516 : c 1202 2=true → c 1202 10=true → edge 2 10=false)
    (v517 : c 1202 2=true → c 1202 12=true → edge 2 12=false)
    (v518 : c 1202 2=true → c 1202 14=true → edge 2 14=false)
    (v519 : c 1202 7=true → c 1202 8=true → edge 7 8=false)
    (v520 : c 1202 8=true → c 1202 12=true → edge 8 12=false)
    (v521 : c 1202 10=true → c 1202 12=true → edge 10 12=false)
    (v522 : c 583 4=true → c 583 6=true → edge 4 6=false)
    (v523 : c 583 6=true → c 583 9=true → edge 6 9=false)
    (v524 : c 583 6=true → c 583 13=true → edge 6 13=false)
    (v525 : c 550 4=true → c 550 8=true → edge 4 8=false)
    (v526 : c 550 8=true → c 550 9=true → edge 8 9=false)
    (v527 : c 550 8=true → c 550 13=true → edge 8 13=false)
    (v528 : c 1574 8=true → c 1574 9=true → edge 8 9=false)
    (v529 : c 678 3=true → c 678 13=true → edge 3 13=false)
    (v530 : c 678 4=true → c 678 8=true → edge 4 8=false)
    (v531 : c 678 4=true → c 678 13=true → edge 4 13=false)
    (v532 : c 678 8=true → c 678 13=true → edge 8 13=false)
    (v533 : c 678 10=true → c 678 13=true → edge 10 13=false)
    (v534 : c 1126 4=true → c 1126 9=true → edge 4 9=false)
    (v535 : c 1126 4=true → c 1126 12=true → edge 4 12=false)
    (v536 : c 1126 9=true → c 1126 12=true → edge 9 12=false)
    (v537 : c 1126 9=true → c 1126 14=true → edge 9 14=false)
    (v538 : c 230 12=true → c 230 13=true → edge 12 13=false)
    (v539 : c 1174 3=true → c 1174 5=true → edge 3 5=false)
    (v540 : c 1174 3=true → c 1174 6=true → edge 3 6=false)
    (v541 : c 1174 3=true → c 1174 8=true → edge 3 8=false)
    (v542 : c 1174 5=true → c 1174 10=true → edge 5 10=false)
    (v543 : c 1174 5=true → c 1174 14=true → edge 5 14=false)
    (v544 : c 1174 6=true → c 1174 8=true → edge 6 8=false)
    (v545 : c 1174 6=true → c 1174 12=true → edge 6 12=false)
    (v546 : c 1174 8=true → c 1174 12=true → edge 8 12=false)
    (v547 : c 1174 10=true → c 1174 12=true → edge 10 12=false)
    (v548 : a 585=true → (([14] : List (Fin 16)).any (fun k => r 585 k && c 1601 k))=true)
    (v549 : a 585=true → (([10] : List (Fin 16)).any (fun k => r 585 k && c 705 k))=true)
    (v550 : a 585=true → (([7] : List (Fin 16)).any (fun k => r 585 k && c 609 k))=true)
    (v551 : a 585=true → (([14, 7] : List (Fin 16)).any (fun k => r 585 k && c 1632 k))=true)
    (v552 : a 585=true → (([10, 7] : List (Fin 16)).any (fun k => r 585 k && c 736 k))=true)
    (v553 : a 585=true → (([5] : List (Fin 16)).any (fun k => r 585 k && c 593 k))=true)
    (v554 : a 585=true → (([5, 14] : List (Fin 16)).any (fun k => r 585 k && c 1616 k))=true)
    (v555 : a 585=true → (([10, 5] : List (Fin 16)).any (fun k => r 585 k && c 720 k))=true)
    (v556 : a 585=true → (([3] : List (Fin 16)).any (fun k => r 585 k && c 581 k))=true)
    (v557 : a 585=true → (([3, 14] : List (Fin 16)).any (fun k => r 585 k && c 1604 k))=true)
    (v558 : a 585=true → (([10, 3] : List (Fin 16)).any (fun k => r 585 k && c 708 k))=true)
    (v559 : a 585=true → (([1] : List (Fin 16)).any (fun k => r 585 k && c 579 k))=true)
    (v560 : a 596=true → (([2] : List (Fin 16)).any (fun k => r 596 k && c 593 k))=true)
    (v561 : a 596=true → (([4] : List (Fin 16)).any (fun k => r 596 k && c 581 k))=true)
    (v562 : a 596=true → (([4, 7] : List (Fin 16)).any (fun k => r 596 k && c 613 k))=true)
    (v563 : a 596=true → (([8] : List (Fin 16)).any (fun k => r 596 k && c 533 k))=true)
    (v564 : a 596=true → (([8, 10] : List (Fin 16)).any (fun k => r 596 k && c 660 k))=true)
    (v565 : a 596=true → (([12] : List (Fin 16)).any (fun k => r 596 k && c 85 k))=true)
    (v566 : a 596=true → (([12, 14] : List (Fin 16)).any (fun k => r 596 k && c 1108 k))=true)
    (v567 : a 596=true → (([1, 2] : List (Fin 16)).any (fun k => r 596 k && c 594 k))=true)
    (v568 : a 598=true → (([2, 4] : List (Fin 16)).any (fun k => r 598 k && c 579 k))=true)
    (v569 : a 598=true → (([2] : List (Fin 16)).any (fun k => r 598 k && c 594 k))=true)
    (v570 : a 598=true → (([4] : List (Fin 16)).any (fun k => r 598 k && c 583 k))=true)
    (v571 : a 598=true → (([8] : List (Fin 16)).any (fun k => r 598 k && c 535 k))=true)
    (v572 : a 598=true → (([12] : List (Fin 16)).any (fun k => r 598 k && c 87 k))=true)
    (v573 : a 610=true → (([0] : List (Fin 16)).any (fun k => r 610 k && c 609 k))=true)
    (v574 : a 610=true → (([0, 3] : List (Fin 16)).any (fun k => r 610 k && c 613 k))=true)
    (v575 : a 610=true → (([6] : List (Fin 16)).any (fun k => r 610 k && c 579 k))=true)
    (v576 : a 610=true → (([8] : List (Fin 16)).any (fun k => r 610 k && c 547 k))=true)
    (v577 : a 610=true → (([8, 10] : List (Fin 16)).any (fun k => r 610 k && c 674 k))=true)
    (v578 : a 610=true → (([12] : List (Fin 16)).any (fun k => r 610 k && c 99 k))=true)
    (v579 : a 610=true → (([12, 14] : List (Fin 16)).any (fun k => r 610 k && c 1122 k))=true)
    (v580 : a 610=true → (([5, 6] : List (Fin 16)).any (fun k => r 610 k && c 594 k))=true)
    (v581 : a 610=true → (([8, 10, 3] : List (Fin 16)).any (fun k => r 610 k && c 678 k))=true)
    (v582 : a 610=true → (([3, 12, 14] : List (Fin 16)).any (fun k => r 610 k && c 1126 k))=true)
    (v583 : a 614=true → (([0, 6] : List (Fin 16)).any (fun k => r 614 k && c 581 k))=true)
    (v584 : a 614=true → (([0] : List (Fin 16)).any (fun k => r 614 k && c 613 k))=true)
    (v585 : a 614=true → (([2, 5, 6] : List (Fin 16)).any (fun k => r 614 k && c 594 k))=true)
    (v586 : a 614=true → (([6] : List (Fin 16)).any (fun k => r 614 k && c 583 k))=true)
    (v587 : a 614=true → (([8] : List (Fin 16)).any (fun k => r 614 k && c 550 k))=true)
    (v588 : a 614=true → (([8, 10] : List (Fin 16)).any (fun k => r 614 k && c 678 k))=true)
    (v589 : a 614=true → (([12] : List (Fin 16)).any (fun k => r 614 k && c 102 k))=true)
    (v590 : a 614=true → (([12, 14] : List (Fin 16)).any (fun k => r 614 k && c 1126 k))=true)
    (v591 : a 626=true → (([0, 6] : List (Fin 16)).any (fun k => r 626 k && c 593 k))=true)
    (v592 : a 626=true → (([0] : List (Fin 16)).any (fun k => r 626 k && c 625 k))=true)
    (v593 : a 626=true → (([6] : List (Fin 16)).any (fun k => r 626 k && c 594 k))=true)
    (v594 : a 626=true → (([8] : List (Fin 16)).any (fun k => r 626 k && c 563 k))=true)
    (v595 : a 626=true → (([12] : List (Fin 16)).any (fun k => r 626 k && c 115 k))=true)
    (v596 : a 628=true → (([2, 4] : List (Fin 16)).any (fun k => r 628 k && c 609 k))=true)
    (v597 : a 628=true → (([2] : List (Fin 16)).any (fun k => r 628 k && c 625 k))=true)
    (v598 : a 628=true → (([4, 6] : List (Fin 16)).any (fun k => r 628 k && c 581 k))=true)
    (v599 : a 628=true → (([4] : List (Fin 16)).any (fun k => r 628 k && c 613 k))=true)
    (v600 : a 628=true → (([8] : List (Fin 16)).any (fun k => r 628 k && c 564 k))=true)
    (v601 : a 628=true → (([8, 10] : List (Fin 16)).any (fun k => r 628 k && c 692 k))=true)
    (v602 : a 628=true → (([12] : List (Fin 16)).any (fun k => r 628 k && c 116 k))=true)
    (v603 : a 628=true → (([12, 14] : List (Fin 16)).any (fun k => r 628 k && c 1140 k))=true)
    (v604 : a 630=true → (([2, 6] : List (Fin 16)).any (fun k => r 630 k && c 594 k))=true)
    (v605 : a 630=true → (([8] : List (Fin 16)).any (fun k => r 630 k && c 566 k))=true)
    (v606 : a 630=true → (([12] : List (Fin 16)).any (fun k => r 630 k && c 118 k))=true)
    (v607 : a 658=true → (([0] : List (Fin 16)).any (fun k => r 658 k && c 720 k))=true)
    (v608 : a 658=true → (([0, 9, 3] : List (Fin 16)).any (fun k => r 658 k && c 533 k))=true)
    (v609 : a 658=true → (([4] : List (Fin 16)).any (fun k => r 658 k && c 706 k))=true)
    (v610 : a 658=true → (([9, 4, 7] : List (Fin 16)).any (fun k => r 658 k && c 547 k))=true)
    (v611 : a 658=true → (([12, 14] : List (Fin 16)).any (fun k => r 658 k && c 1170 k))=true)
    (v612 : a 658=true → (([9] : List (Fin 16)).any (fun k => r 658 k && c 594 k))=true)
    (v613 : a 658=true → (([12, 14, 7] : List (Fin 16)).any (fun k => r 658 k && c 1202 k))=true)
    (v614 : a 658=true → (([3, 12, 14] : List (Fin 16)).any (fun k => r 658 k && c 1174 k))=true)
    (v615 : a 662=true → (([0, 2, 4] : List (Fin 16)).any (fun k => r 662 k && c 705 k))=true)
    (v616 : a 662=true → (([0, 9, 4] : List (Fin 16)).any (fun k => r 662 k && c 581 k))=true)
    (v617 : a 662=true → (([0] : List (Fin 16)).any (fun k => r 662 k && c 660 k))=true)
    (v618 : a 662=true → (([9, 2, 4] : List (Fin 16)).any (fun k => r 662 k && c 579 k))=true)
    (v619 : a 662=true → (([9, 2] : List (Fin 16)).any (fun k => r 662 k && c 594 k))=true)
    (v620 : a 662=true → (([9, 4] : List (Fin 16)).any (fun k => r 662 k && c 583 k))=true)
    (v621 : a 662=true → (([4] : List (Fin 16)).any (fun k => r 662 k && c 710 k))=true)
    (v622 : a 662=true → (([4, 7] : List (Fin 16)).any (fun k => r 662 k && c 678 k))=true)
    (v623 : a 662=true → (([9] : List (Fin 16)).any (fun k => r 662 k && c 535 k))=true)
    (v624 : a 662=true → (([12, 14] : List (Fin 16)).any (fun k => r 662 k && c 1174 k))=true)
    (v625 : a 662=true → (([12] : List (Fin 16)).any (fun k => r 662 k && c 214 k))=true)
    (v626 : a 690=true → (([0, 4, 6] : List (Fin 16)).any (fun k => r 690 k && c 705 k))=true)
    (v627 : a 690=true → (([0, 6] : List (Fin 16)).any (fun k => r 690 k && c 720 k))=true)
    (v628 : a 690=true → (([0] : List (Fin 16)).any (fun k => r 690 k && c 752 k))=true)
    (v629 : a 690=true → (([0, 3, 4] : List (Fin 16)).any (fun k => r 690 k && c 740 k))=true)
    (v630 : a 690=true → (([0, 3] : List (Fin 16)).any (fun k => r 690 k && c 692 k))=true)
    (v631 : a 690=true → (([4] : List (Fin 16)).any (fun k => r 690 k && c 674 k))=true)
    (v632 : a 690=true → (([12, 6, 14] : List (Fin 16)).any (fun k => r 690 k && c 1170 k))=true)
    (v633 : a 690=true → (([9, 6] : List (Fin 16)).any (fun k => r 690 k && c 594 k))=true)
    (v634 : a 690=true → (([9] : List (Fin 16)).any (fun k => r 690 k && c 563 k))=true)
    (v635 : a 690=true → (([12, 14] : List (Fin 16)).any (fun k => r 690 k && c 1202 k))=true)
    (v636 : a 690=true → (([12] : List (Fin 16)).any (fun k => r 690 k && c 242 k))=true)
    (v637 : a 694=true → (([0, 4] : List (Fin 16)).any (fun k => r 694 k && c 740 k))=true)
    (v638 : a 694=true → (([0] : List (Fin 16)).any (fun k => r 694 k && c 692 k))=true)
    (v639 : a 694=true → (([9, 2, 6] : List (Fin 16)).any (fun k => r 694 k && c 594 k))=true)
    (v640 : a 694=true → (([4] : List (Fin 16)).any (fun k => r 694 k && c 678 k))=true)
    (v641 : a 694=true → (([9] : List (Fin 16)).any (fun k => r 694 k && c 566 k))=true)
    (v642 : a 694=true → (([12] : List (Fin 16)).any (fun k => r 694 k && c 246 k))=true)
    (v643 : a 722=true → (([0, 9, 4, 7] : List (Fin 16)).any (fun k => r 722 k && c 609 k))=true)
    (v644 : a 722=true → (([0, 9] : List (Fin 16)).any (fun k => r 722 k && c 593 k))=true)
    (v645 : a 722=true → (([0] : List (Fin 16)).any (fun k => r 722 k && c 720 k))=true)
    (v646 : a 722=true → (([0, 9, 3, 4] : List (Fin 16)).any (fun k => r 722 k && c 581 k))=true)
    (v647 : a 722=true → (([0, 3, 4, 7] : List (Fin 16)).any (fun k => r 722 k && c 740 k))=true)
    (v648 : a 722=true → (([0, 8, 3, 7] : List (Fin 16)).any (fun k => r 722 k && c 692 k))=true)
    (v649 : a 722=true → (([9, 4] : List (Fin 16)).any (fun k => r 722 k && c 579 k))=true)
    (v650 : a 722=true → (([4] : List (Fin 16)).any (fun k => r 722 k && c 706 k))=true)
    (v651 : a 722=true → (([9] : List (Fin 16)).any (fun k => r 722 k && c 594 k))=true)
    (v652 : a 722=true → (([12] : List (Fin 16)).any (fun k => r 722 k && c 210 k))=true)
    (v653 : a 724=true → (([2] : List (Fin 16)).any (fun k => r 724 k && c 720 k))=true)
    (v654 : a 724=true → (([9, 4] : List (Fin 16)).any (fun k => r 724 k && c 581 k))=true)
    (v655 : a 724=true → (([4] : List (Fin 16)).any (fun k => r 724 k && c 708 k))=true)
    (v656 : a 724=true → (([4, 7] : List (Fin 16)).any (fun k => r 724 k && c 740 k))=true)
    (v657 : a 724=true → (([8] : List (Fin 16)).any (fun k => r 724 k && c 660 k))=true)
    (v658 : a 724=true → (([12] : List (Fin 16)).any (fun k => r 724 k && c 212 k))=true)
    (v659 : a 724=true → (([12, 14] : List (Fin 16)).any (fun k => r 724 k && c 1236 k))=true)
    (v660 : a 724=true → (([8, 7] : List (Fin 16)).any (fun k => r 724 k && c 692 k))=true)
    (v661 : a 724=true → (([1, 2, 9] : List (Fin 16)).any (fun k => r 724 k && c 594 k))=true)
    (v662 : a 726=true → (([9, 2, 4] : List (Fin 16)).any (fun k => r 726 k && c 579 k))=true)
    (v663 : a 726=true → (([9, 2] : List (Fin 16)).any (fun k => r 726 k && c 594 k))=true)
    (v664 : a 738=true → (([0] : List (Fin 16)).any (fun k => r 738 k && c 736 k))=true)
    (v665 : a 738=true → (([0, 3] : List (Fin 16)).any (fun k => r 738 k && c 740 k))=true)
    (v666 : a 738=true → (([6] : List (Fin 16)).any (fun k => r 738 k && c 706 k))=true)
    (v667 : a 738=true → (([8] : List (Fin 16)).any (fun k => r 738 k && c 674 k))=true)
    (v668 : a 738=true → (([12] : List (Fin 16)).any (fun k => r 738 k && c 226 k))=true)
    (v669 : a 738=true → (([12, 14] : List (Fin 16)).any (fun k => r 738 k && c 1250 k))=true)
    (v670 : a 738=true → (([9, 5, 6] : List (Fin 16)).any (fun k => r 738 k && c 594 k))=true)
    (v671 : a 738=true → (([8, 3] : List (Fin 16)).any (fun k => r 738 k && c 678 k))=true)
    (v672 : a 742=true → (([0] : List (Fin 16)).any (fun k => r 742 k && c 740 k))=true)
    (v673 : a 742=true → (([8] : List (Fin 16)).any (fun k => r 742 k && c 678 k))=true)
    (v674 : a 742=true → (([12] : List (Fin 16)).any (fun k => r 742 k && c 230 k))=true)
    (v675 : a 754=true → (([9, 6] : List (Fin 16)).any (fun k => r 754 k && c 594 k))=true)
    (v676 : a 754=true → (([8, 12, 14] : List (Fin 16)).any (fun k => r 754 k && c 1202 k))=true)
    (v677 : a 756=true → (([4] : List (Fin 16)).any (fun k => r 756 k && c 740 k))=true)
    (v678 : a 756=true → (([8] : List (Fin 16)).any (fun k => r 756 k && c 692 k))=true)
    (v679 : a 756=true → (([12] : List (Fin 16)).any (fun k => r 756 k && c 244 k))=true)
    (v680 : a 1106=true → (([0] : List (Fin 16)).any (fun k => r 1106 k && c 1616 k))=true)
    (v681 : a 1106=true → (([0, 3] : List (Fin 16)).any (fun k => r 1106 k && c 1108 k))=true)
    (v682 : a 1106=true → (([4] : List (Fin 16)).any (fun k => r 1106 k && c 1602 k))=true)
    (v683 : a 1106=true → (([4, 13, 7] : List (Fin 16)).any (fun k => r 1106 k && c 99 k))=true)
    (v684 : a 1106=true → (([8, 10] : List (Fin 16)).any (fun k => r 1106 k && c 1170 k))=true)
    (v685 : a 1106=true → (([13] : List (Fin 16)).any (fun k => r 1106 k && c 594 k))=true)
    (v686 : a 1106=true → (([8, 10, 7] : List (Fin 16)).any (fun k => r 1106 k && c 1202 k))=true)
    (v687 : a 1106=true → (([3, 4, 7] : List (Fin 16)).any (fun k => r 1106 k && c 1126 k))=true)
    (v688 : a 1106=true → (([8, 10, 3] : List (Fin 16)).any (fun k => r 1106 k && c 1174 k))=true)
    (v689 : a 1110=true → (([0, 2, 4] : List (Fin 16)).any (fun k => r 1110 k && c 1601 k))=true)
    (v690 : a 1110=true → (([0, 4, 13] : List (Fin 16)).any (fun k => r 1110 k && c 581 k))=true)
    (v691 : a 1110=true → (([0] : List (Fin 16)).any (fun k => r 1110 k && c 1108 k))=true)
    (v692 : a 1110=true → (([0, 7] : List (Fin 16)).any (fun k => r 1110 k && c 1140 k))=true)
    (v693 : a 1110=true → (([2, 4, 13] : List (Fin 16)).any (fun k => r 1110 k && c 579 k))=true)
    (v694 : a 1110=true → (([2, 4] : List (Fin 16)).any (fun k => r 1110 k && c 1602 k))=true)
    (v695 : a 1110=true → (([8, 2] : List (Fin 16)).any (fun k => r 1110 k && c 1554 k))=true)
    (v696 : a 1110=true → (([2, 13] : List (Fin 16)).any (fun k => r 1110 k && c 594 k))=true)
    (v697 : a 1110=true → (([4] : List (Fin 16)).any (fun k => r 1110 k && c 1606 k))=true)
    (v698 : a 1110=true → (([4, 7] : List (Fin 16)).any (fun k => r 1110 k && c 1126 k))=true)
    (v699 : a 1110=true → (([8] : List (Fin 16)).any (fun k => r 1110 k && c 1558 k))=true)
    (v700 : a 1110=true → (([8, 10] : List (Fin 16)).any (fun k => r 1110 k && c 1174 k))=true)
    (v701 : a 1110=true → (([13] : List (Fin 16)).any (fun k => r 1110 k && c 87 k))=true)
    (v702 : a 1138=true → (([0, 4, 6] : List (Fin 16)).any (fun k => r 1138 k && c 1601 k))=true)
    (v703 : a 1138=true → (([0, 6] : List (Fin 16)).any (fun k => r 1138 k && c 1616 k))=true)
    (v704 : a 1138=true → (([0, 13] : List (Fin 16)).any (fun k => r 1138 k && c 625 k))=true)
    (v705 : a 1138=true → (([0] : List (Fin 16)).any (fun k => r 1138 k && c 1648 k))=true)
    (v706 : a 1138=true → (([0, 3, 4] : List (Fin 16)).any (fun k => r 1138 k && c 1636 k))=true)
    (v707 : a 1138=true → (([0, 3] : List (Fin 16)).any (fun k => r 1138 k && c 1140 k))=true)
    (v708 : a 1138=true → (([4] : List (Fin 16)).any (fun k => r 1138 k && c 1122 k))=true)
    (v709 : a 1138=true → (([8, 10, 6] : List (Fin 16)).any (fun k => r 1138 k && c 1170 k))=true)
    (v710 : a 1138=true → (([13, 6] : List (Fin 16)).any (fun k => r 1138 k && c 594 k))=true)
    (v711 : a 1138=true → (([8] : List (Fin 16)).any (fun k => r 1138 k && c 1586 k))=true)
    (v712 : a 1138=true → (([8, 10] : List (Fin 16)).any (fun k => r 1138 k && c 1202 k))=true)
    (v713 : a 1138=true → (([13] : List (Fin 16)).any (fun k => r 1138 k && c 115 k))=true)
    (v714 : a 1142=true → (([0, 4] : List (Fin 16)).any (fun k => r 1142 k && c 1636 k))=true)
    (v715 : a 1142=true → (([0] : List (Fin 16)).any (fun k => r 1142 k && c 1140 k))=true)
    (v716 : a 1142=true → (([2, 4] : List (Fin 16)).any (fun k => r 1142 k && c 1122 k))=true)
    (v717 : a 1142=true → (([2, 13, 6] : List (Fin 16)).any (fun k => r 1142 k && c 594 k))=true)
    (v718 : a 1142=true → (([4] : List (Fin 16)).any (fun k => r 1142 k && c 1126 k))=true)
    (v719 : a 1142=true → (([8] : List (Fin 16)).any (fun k => r 1142 k && c 1590 k))=true)
    (v720 : a 1142=true → (([13] : List (Fin 16)).any (fun k => r 1142 k && c 118 k))=true)
    (v721 : a 1206=true → (([0, 13, 6] : List (Fin 16)).any (fun k => r 1206 k && c 660 k))=true)
    (v722 : a 1206=true → (([0, 6] : List (Fin 16)).any (fun k => r 1206 k && c 1684 k))=true)
    (v723 : a 1206=true → (([0, 9, 6] : List (Fin 16)).any (fun k => r 1206 k && c 1108 k))=true)
    (v724 : a 1206=true → (([0, 9, 13] : List (Fin 16)).any (fun k => r 1206 k && c 564 k))=true)
    (v725 : a 1206=true → (([0, 13] : List (Fin 16)).any (fun k => r 1206 k && c 692 k))=true)
    (v726 : a 1206=true → (([0, 9] : List (Fin 16)).any (fun k => r 1206 k && c 1140 k))=true)
    (v727 : a 1206=true → (([2, 4, 13] : List (Fin 16)).any (fun k => r 1206 k && c 674 k))=true)
    (v728 : a 1206=true → (([2, 4] : List (Fin 16)).any (fun k => r 1206 k && c 1698 k))=true)
    (v729 : a 1206=true → (([2] : List (Fin 16)).any (fun k => r 1206 k && c 1202 k))=true)
    (v730 : a 1206=true → (([9, 4, 13] : List (Fin 16)).any (fun k => r 1206 k && c 550 k))=true)
    (v731 : a 1206=true → (([4, 13] : List (Fin 16)).any (fun k => r 1206 k && c 678 k))=true)
    (v732 : a 1206=true → (([9, 4] : List (Fin 16)).any (fun k => r 1206 k && c 1126 k))=true)
    (v733 : a 1206=true → (([6] : List (Fin 16)).any (fun k => r 1206 k && c 1174 k))=true)
    (v734 : a 1206=true → (([9] : List (Fin 16)).any (fun k => r 1206 k && c 1590 k))=true)
    (v735 : a 1206=true → (([13] : List (Fin 16)).any (fun k => r 1206 k && c 246 k))=true)
    (v736 : a 1234=true → (([0, 9, 4] : List (Fin 16)).any (fun k => r 1234 k && c 1601 k))=true)
    (v737 : a 1234=true → (([0] : List (Fin 16)).any (fun k => r 1234 k && c 1752 k))=true)
    (v738 : a 1234=true → (([0, 9, 3] : List (Fin 16)).any (fun k => r 1234 k && c 1108 k))=true)
    (v739 : a 1234=true → (([0, 3] : List (Fin 16)).any (fun k => r 1234 k && c 1236 k))=true)
    (v740 : a 1234=true → (([4] : List (Fin 16)).any (fun k => r 1234 k && c 1731 k))=true)
    (v741 : a 1234=true → (([9, 4, 7] : List (Fin 16)).any (fun k => r 1234 k && c 1122 k))=true)
    (v742 : a 1234=true → (([4, 7] : List (Fin 16)).any (fun k => r 1234 k && c 1250 k))=true)
    (v743 : a 1234=true → (([8] : List (Fin 16)).any (fun k => r 1234 k && c 1170 k))=true)
    (v744 : a 1234=true → (([9, 13] : List (Fin 16)).any (fun k => r 1234 k && c 594 k))=true)
    (v745 : a 1234=true → (([13] : List (Fin 16)).any (fun k => r 1234 k && c 210 k))=true)
    (v746 : a 1234=true → (([8, 7] : List (Fin 16)).any (fun k => r 1234 k && c 1202 k))=true)
    (v747 : a 1234=true → (([8, 3] : List (Fin 16)).any (fun k => r 1234 k && c 1174 k))=true)
    (v748 : a 1238=true → (([0, 9, 2, 4] : List (Fin 16)).any (fun k => r 1238 k && c 1601 k))=true)
    (v749 : a 1238=true → (([0, 9, 4, 13] : List (Fin 16)).any (fun k => r 1238 k && c 581 k))=true)
    (v750 : a 1238=true → (([0, 9] : List (Fin 16)).any (fun k => r 1238 k && c 1108 k))=true)
    (v751 : a 1238=true → (([0] : List (Fin 16)).any (fun k => r 1238 k && c 1236 k))=true)
    (v752 : a 1238=true → (([2, 4, 7] : List (Fin 16)).any (fun k => r 1238 k && c 1250 k))=true)
    (v753 : a 1238=true → (([8, 2] : List (Fin 16)).any (fun k => r 1238 k && c 1170 k))=true)
    (v754 : a 1238=true → (([9, 2, 13] : List (Fin 16)).any (fun k => r 1238 k && c 594 k))=true)
    (v755 : a 1238=true → (([8, 2, 7] : List (Fin 16)).any (fun k => r 1238 k && c 1202 k))=true)
    (v756 : a 1238=true → (([4] : List (Fin 16)).any (fun k => r 1238 k && c 1734 k))=true)
    (v757 : a 1238=true → (([8] : List (Fin 16)).any (fun k => r 1238 k && c 1174 k))=true)
    (v758 : a 1238=true → (([13] : List (Fin 16)).any (fun k => r 1238 k && c 214 k))=true)
    (v759 : a 1254=true → (([0, 9, 13] : List (Fin 16)).any (fun k => r 1254 k && c 613 k))=true)
    (v760 : a 1254=true → (([0, 9] : List (Fin 16)).any (fun k => r 1254 k && c 1636 k))=true)
    (v761 : a 1254=true → (([0, 13] : List (Fin 16)).any (fun k => r 1254 k && c 740 k))=true)
    (v762 : a 1254=true → (([8, 2, 13] : List (Fin 16)).any (fun k => r 1254 k && c 674 k))=true)
    (v763 : a 1254=true → (([8, 2] : List (Fin 16)).any (fun k => r 1254 k && c 1698 k))=true)
    (v764 : a 1254=true → (([9, 2] : List (Fin 16)).any (fun k => r 1254 k && c 1122 k))=true)
    (v765 : a 1254=true → (([2] : List (Fin 16)).any (fun k => r 1254 k && c 1250 k))=true)
    (v766 : a 1254=true → (([6] : List (Fin 16)).any (fun k => r 1254 k && c 1734 k))=true)
    (v767 : a 1254=true → (([8, 13] : List (Fin 16)).any (fun k => r 1254 k && c 678 k))=true)
    (v768 : a 1254=true → (([9] : List (Fin 16)).any (fun k => r 1254 k && c 1126 k))=true)
    (v769 : a 1254=true → (([13] : List (Fin 16)).any (fun k => r 1254 k && c 230 k))=true)
    (v770 : a 1254=true → (([8, 5, 6] : List (Fin 16)).any (fun k => r 1254 k && c 1174 k))=true)
    (v771 : a 1266=true → (([0, 9, 4, 6] : List (Fin 16)).any (fun k => r 1266 k && c 1601 k))=true)
    (v772 : a 1266=true → (([0, 9, 4, 13] : List (Fin 16)).any (fun k => r 1266 k && c 609 k))=true)
    (v773 : a 1266=true → (([0] : List (Fin 16)).any (fun k => r 1266 k && c 1776 k))=true)
    (v774 : a 1266=true → (([0, 3, 6] : List (Fin 16)).any (fun k => r 1266 k && c 1236 k))=true)
    (v775 : a 1266=true → (([9, 4, 13] : List (Fin 16)).any (fun k => r 1266 k && c 99 k))=true)
    (v776 : a 1266=true → (([9, 4] : List (Fin 16)).any (fun k => r 1266 k && c 1122 k))=true)
    (v777 : a 1266=true → (([4, 13] : List (Fin 16)).any (fun k => r 1266 k && c 226 k))=true)
    (v778 : a 1266=true → (([4] : List (Fin 16)).any (fun k => r 1266 k && c 1250 k))=true)
    (v779 : a 1266=true → (([8, 6] : List (Fin 16)).any (fun k => r 1266 k && c 1170 k))=true)
    (v780 : a 1266=true → (([9, 13, 6] : List (Fin 16)).any (fun k => r 1266 k && c 594 k))=true)
    (v781 : a 1266=true → (([8] : List (Fin 16)).any (fun k => r 1266 k && c 1202 k))=true)
    (v782 : a 1266=true → (([13] : List (Fin 16)).any (fun k => r 1266 k && c 242 k))=true)
    (v783 : a 1266=true → (([8, 3, 6] : List (Fin 16)).any (fun k => r 1266 k && c 1174 k))=true)
    (v784 : a 1268=true → (([2] : List (Fin 16)).any (fun k => r 1268 k && c 1776 k))=true)
    (v785 : a 1268=true → (([9, 4, 13] : List (Fin 16)).any (fun k => r 1268 k && c 613 k))=true)
    (v786 : a 1268=true → (([9, 4] : List (Fin 16)).any (fun k => r 1268 k && c 1636 k))=true)
    (v787 : a 1268=true → (([4, 13] : List (Fin 16)).any (fun k => r 1268 k && c 740 k))=true)
    (v788 : a 1268=true → (([8, 13, 6] : List (Fin 16)).any (fun k => r 1268 k && c 660 k))=true)
    (v789 : a 1268=true → (([8, 6] : List (Fin 16)).any (fun k => r 1268 k && c 1684 k))=true)
    (v790 : a 1268=true → (([9, 6] : List (Fin 16)).any (fun k => r 1268 k && c 1108 k))=true)
    (v791 : a 1268=true → (([6] : List (Fin 16)).any (fun k => r 1268 k && c 1236 k))=true)
    (v792 : a 1268=true → (([8, 13] : List (Fin 16)).any (fun k => r 1268 k && c 692 k))=true)
    (v793 : a 1268=true → (([9] : List (Fin 16)).any (fun k => r 1268 k && c 1140 k))=true)
    (v794 : a 1268=true → (([13] : List (Fin 16)).any (fun k => r 1268 k && c 244 k))=true)
    (v795 : a 1268=true → (([8, 1, 2] : List (Fin 16)).any (fun k => r 1268 k && c 1202 k))=true)
    (v796 : a 1618=true → (([0, 4, 13, 7] : List (Fin 16)).any (fun k => r 1618 k && c 609 k))=true)
    (v797 : a 1618=true → (([0, 13] : List (Fin 16)).any (fun k => r 1618 k && c 593 k))=true)
    (v798 : a 1618=true → (([0] : List (Fin 16)).any (fun k => r 1618 k && c 1616 k))=true)
    (v799 : a 1618=true → (([0, 3, 4, 13] : List (Fin 16)).any (fun k => r 1618 k && c 581 k))=true)
    (v800 : a 1618=true → (([0, 3, 4, 7] : List (Fin 16)).any (fun k => r 1618 k && c 1636 k))=true)
    (v801 : a 1618=true → (([0, 3, 12, 7] : List (Fin 16)).any (fun k => r 1618 k && c 1140 k))=true)
    (v802 : a 1618=true → (([4, 13] : List (Fin 16)).any (fun k => r 1618 k && c 579 k))=true)
    (v803 : a 1618=true → (([4] : List (Fin 16)).any (fun k => r 1618 k && c 1602 k))=true)
    (v804 : a 1618=true → (([8] : List (Fin 16)).any (fun k => r 1618 k && c 1554 k))=true)
    (v805 : a 1618=true → (([13] : List (Fin 16)).any (fun k => r 1618 k && c 594 k))=true)
    (v806 : a 1618=true → (([8, 7] : List (Fin 16)).any (fun k => r 1618 k && c 1586 k))=true)
    (v807 : a 1620=true → (([2, 4] : List (Fin 16)).any (fun k => r 1620 k && c 1601 k))=true)
    (v808 : a 1620=true → (([2] : List (Fin 16)).any (fun k => r 1620 k && c 1616 k))=true)
    (v809 : a 1620=true → (([4, 13] : List (Fin 16)).any (fun k => r 1620 k && c 581 k))=true)
    (v810 : a 1620=true → (([4] : List (Fin 16)).any (fun k => r 1620 k && c 1604 k))=true)
    (v811 : a 1620=true → (([4, 7] : List (Fin 16)).any (fun k => r 1620 k && c 1636 k))=true)
    (v812 : a 1620=true → (([8] : List (Fin 16)).any (fun k => r 1620 k && c 1556 k))=true)
    (v813 : a 1620=true → (([8, 10] : List (Fin 16)).any (fun k => r 1620 k && c 1684 k))=true)
    (v814 : a 1620=true → (([12] : List (Fin 16)).any (fun k => r 1620 k && c 1108 k))=true)
    (v815 : a 1620=true → (([12, 7] : List (Fin 16)).any (fun k => r 1620 k && c 1140 k))=true)
    (v816 : a 1620=true → (([1, 2, 13] : List (Fin 16)).any (fun k => r 1620 k && c 594 k))=true)
    (v817 : a 1622=true → (([2, 13] : List (Fin 16)).any (fun k => r 1622 k && c 594 k))=true)
    (v818 : a 1622=true → (([4, 13] : List (Fin 16)).any (fun k => r 1622 k && c 583 k))=true)
    (v819 : a 1634=true → (([0, 6] : List (Fin 16)).any (fun k => r 1634 k && c 1601 k))=true)
    (v820 : a 1634=true → (([0, 13] : List (Fin 16)).any (fun k => r 1634 k && c 609 k))=true)
    (v821 : a 1634=true → (([0] : List (Fin 16)).any (fun k => r 1634 k && c 1632 k))=true)
    (v822 : a 1634=true → (([0, 3] : List (Fin 16)).any (fun k => r 1634 k && c 1636 k))=true)
    (v823 : a 1634=true → (([6] : List (Fin 16)).any (fun k => r 1634 k && c 1602 k))=true)
    (v824 : a 1634=true → (([8] : List (Fin 16)).any (fun k => r 1634 k && c 1570 k))=true)
    (v825 : a 1634=true → (([8, 10] : List (Fin 16)).any (fun k => r 1634 k && c 1698 k))=true)
    (v826 : a 1634=true → (([12] : List (Fin 16)).any (fun k => r 1634 k && c 1122 k))=true)
    (v827 : a 1634=true → (([13, 5, 6] : List (Fin 16)).any (fun k => r 1634 k && c 594 k))=true)
    (v828 : a 1634=true → (([3, 12] : List (Fin 16)).any (fun k => r 1634 k && c 1126 k))=true)
    (v829 : a 1638=true → (([0] : List (Fin 16)).any (fun k => r 1638 k && c 1636 k))=true)
    (v830 : a 1638=true → (([8] : List (Fin 16)).any (fun k => r 1638 k && c 1574 k))=true)
    (v831 : a 1638=true → (([12] : List (Fin 16)).any (fun k => r 1638 k && c 1126 k))=true)
    (v832 : a 1650=true → (([13, 6] : List (Fin 16)).any (fun k => r 1650 k && c 594 k))=true)
    (v833 : a 1652=true → (([4] : List (Fin 16)).any (fun k => r 1652 k && c 1636 k))=true)
    (v834 : a 1652=true → (([8] : List (Fin 16)).any (fun k => r 1652 k && c 1588 k))=true)
    (v835 : a 1652=true → (([12] : List (Fin 16)).any (fun k => r 1652 k && c 1140 k))=true)
    (v836 : a 1682=true → (([0, 4, 13] : List (Fin 16)).any (fun k => r 1682 k && c 705 k))=true)
    (v837 : a 1682=true → (([0] : List (Fin 16)).any (fun k => r 1682 k && c 1752 k))=true)
    (v838 : a 1682=true → (([0, 3, 13] : List (Fin 16)).any (fun k => r 1682 k && c 660 k))=true)
    (v839 : a 1682=true → (([0, 3] : List (Fin 16)).any (fun k => r 1682 k && c 1684 k))=true)
    (v840 : a 1682=true → (([4] : List (Fin 16)).any (fun k => r 1682 k && c 1731 k))=true)
    (v841 : a 1682=true → (([4, 7] : List (Fin 16)).any (fun k => r 1682 k && c 1698 k))=true)
    (v842 : a 1682=true → (([9] : List (Fin 16)).any (fun k => r 1682 k && c 1554 k))=true)
    (v843 : a 1682=true → (([12] : List (Fin 16)).any (fun k => r 1682 k && c 1170 k))=true)
    (v844 : a 1682=true → (([9, 13] : List (Fin 16)).any (fun k => r 1682 k && c 594 k))=true)
    (v845 : a 1682=true → (([12, 7] : List (Fin 16)).any (fun k => r 1682 k && c 1202 k))=true)
    (v846 : a 1682=true → (([3, 12] : List (Fin 16)).any (fun k => r 1682 k && c 1174 k))=true)
    (v847 : a 1686=true → (([0, 2, 4, 13] : List (Fin 16)).any (fun k => r 1686 k && c 705 k))=true)
    (v848 : a 1686=true → (([0, 9, 4, 13] : List (Fin 16)).any (fun k => r 1686 k && c 581 k))=true)
    (v849 : a 1686=true → (([0, 13] : List (Fin 16)).any (fun k => r 1686 k && c 660 k))=true)
    (v850 : a 1686=true → (([0] : List (Fin 16)).any (fun k => r 1686 k && c 1684 k))=true)
    (v851 : a 1686=true → (([2, 4, 7] : List (Fin 16)).any (fun k => r 1686 k && c 1698 k))=true)
    (v852 : a 1686=true → (([2, 12] : List (Fin 16)).any (fun k => r 1686 k && c 1170 k))=true)
    (v853 : a 1686=true → (([9, 2, 13] : List (Fin 16)).any (fun k => r 1686 k && c 594 k))=true)
    (v854 : a 1686=true → (([2, 12, 7] : List (Fin 16)).any (fun k => r 1686 k && c 1202 k))=true)
    (v855 : a 1686=true → (([4] : List (Fin 16)).any (fun k => r 1686 k && c 1734 k))=true)
    (v856 : a 1686=true → (([9] : List (Fin 16)).any (fun k => r 1686 k && c 1558 k))=true)
    (v857 : a 1686=true → (([12] : List (Fin 16)).any (fun k => r 1686 k && c 1174 k))=true)
    (v858 : a 1702=true → (([0, 9, 6] : List (Fin 16)).any (fun k => r 1702 k && c 1604 k))=true)
    (v859 : a 1702=true → (([0, 13, 6] : List (Fin 16)).any (fun k => r 1702 k && c 708 k))=true)
    (v860 : a 1702=true → (([0, 9, 13] : List (Fin 16)).any (fun k => r 1702 k && c 613 k))=true)
    (v861 : a 1702=true → (([0, 9] : List (Fin 16)).any (fun k => r 1702 k && c 1636 k))=true)
    (v862 : a 1702=true → (([0, 13] : List (Fin 16)).any (fun k => r 1702 k && c 740 k))=true)
    (v863 : a 1702=true → (([2, 13] : List (Fin 16)).any (fun k => r 1702 k && c 674 k))=true)
    (v864 : a 1702=true → (([2] : List (Fin 16)).any (fun k => r 1702 k && c 1698 k))=true)
    (v865 : a 1702=true → (([9, 2, 12] : List (Fin 16)).any (fun k => r 1702 k && c 1122 k))=true)
    (v866 : a 1702=true → (([2, 12] : List (Fin 16)).any (fun k => r 1702 k && c 1250 k))=true)
    (v867 : a 1702=true → (([6] : List (Fin 16)).any (fun k => r 1702 k && c 1734 k))=true)
    (v868 : a 1702=true → (([9, 13] : List (Fin 16)).any (fun k => r 1702 k && c 550 k))=true)
    (v869 : a 1702=true → (([9] : List (Fin 16)).any (fun k => r 1702 k && c 1574 k))=true)
    (v870 : a 1702=true → (([13] : List (Fin 16)).any (fun k => r 1702 k && c 678 k))=true)
    (v871 : a 1702=true → (([9, 12] : List (Fin 16)).any (fun k => r 1702 k && c 1126 k))=true)
    (v872 : a 1702=true → (([12, 5, 6] : List (Fin 16)).any (fun k => r 1702 k && c 1174 k))=true)
    (v873 : a 1714=true → (([0, 4, 13, 6] : List (Fin 16)).any (fun k => r 1714 k && c 705 k))=true)
    (v874 : a 1714=true → (([0, 9, 4, 13] : List (Fin 16)).any (fun k => r 1714 k && c 609 k))=true)
    (v875 : a 1714=true → (([0] : List (Fin 16)).any (fun k => r 1714 k && c 1776 k))=true)
    (v876 : a 1714=true → (([0, 3, 6] : List (Fin 16)).any (fun k => r 1714 k && c 1684 k))=true)
    (v877 : a 1714=true → (([4, 13] : List (Fin 16)).any (fun k => r 1714 k && c 674 k))=true)
    (v878 : a 1714=true → (([4] : List (Fin 16)).any (fun k => r 1714 k && c 1698 k))=true)
    (v879 : a 1714=true → (([9, 6] : List (Fin 16)).any (fun k => r 1714 k && c 1554 k))=true)
    (v880 : a 1714=true → (([12, 6] : List (Fin 16)).any (fun k => r 1714 k && c 1170 k))=true)
    (v881 : a 1714=true → (([9, 13, 6] : List (Fin 16)).any (fun k => r 1714 k && c 594 k))=true)
    (v882 : a 1714=true → (([9] : List (Fin 16)).any (fun k => r 1714 k && c 1586 k))=true)
    (v883 : a 1714=true → (([12] : List (Fin 16)).any (fun k => r 1714 k && c 1202 k))=true)
    (v884 : a 1714=true → (([3, 12, 6] : List (Fin 16)).any (fun k => r 1714 k && c 1174 k))=true)
    (v885 : a 1716=true → (([9, 2, 4] : List (Fin 16)).any (fun k => r 1716 k && c 1632 k))=true)
    (v886 : a 1716=true → (([2, 4, 13] : List (Fin 16)).any (fun k => r 1716 k && c 736 k))=true)
    (v887 : a 1716=true → (([2] : List (Fin 16)).any (fun k => r 1716 k && c 1776 k))=true)
    (v888 : a 1716=true → (([9, 4, 13] : List (Fin 16)).any (fun k => r 1716 k && c 613 k))=true)
    (v889 : a 1716=true → (([9, 4] : List (Fin 16)).any (fun k => r 1716 k && c 1636 k))=true)
    (v890 : a 1716=true → (([4, 13] : List (Fin 16)).any (fun k => r 1716 k && c 740 k))=true)
    (v891 : a 1716=true → (([13, 6] : List (Fin 16)).any (fun k => r 1716 k && c 660 k))=true)
    (v892 : a 1716=true → (([6] : List (Fin 16)).any (fun k => r 1716 k && c 1684 k))=true)
    (v893 : a 1716=true → (([9, 12, 6] : List (Fin 16)).any (fun k => r 1716 k && c 1108 k))=true)
    (v894 : a 1716=true → (([12, 6] : List (Fin 16)).any (fun k => r 1716 k && c 1236 k))=true)
    (v895 : a 1716=true → (([9, 13] : List (Fin 16)).any (fun k => r 1716 k && c 564 k))=true)
    (v896 : a 1716=true → (([9] : List (Fin 16)).any (fun k => r 1716 k && c 1588 k))=true)
    (v897 : a 1716=true → (([13] : List (Fin 16)).any (fun k => r 1716 k && c 692 k))=true)
    (v898 : a 1716=true → (([9, 12] : List (Fin 16)).any (fun k => r 1716 k && c 1140 k))=true)
    (v899 : a 1716=true → (([1, 2, 12] : List (Fin 16)).any (fun k => r 1716 k && c 1202 k))=true)
    (v900 : a 1748=true → (([2] : List (Fin 16)).any (fun k => r 1748 k && c 1752 k))=true)
    (v901 : a 1748=true → (([4] : List (Fin 16)).any (fun k => r 1748 k && c 1732 k))=true)
    (v902 : a 1748=true → (([8] : List (Fin 16)).any (fun k => r 1748 k && c 1684 k))=true)
    (v903 : a 1748=true → (([12] : List (Fin 16)).any (fun k => r 1748 k && c 1236 k))=true)
    (v904 : a 1762=true → (([0] : List (Fin 16)).any (fun k => r 1762 k && c 1760 k))=true)
    (v905 : a 1762=true → (([6] : List (Fin 16)).any (fun k => r 1762 k && c 1731 k))=true)
    (v906 : a 1762=true → (([8] : List (Fin 16)).any (fun k => r 1762 k && c 1698 k))=true)
    (v907 : a 1762=true → (([12] : List (Fin 16)).any (fun k => r 1762 k && c 1250 k))=true)
    (v908 : a 1764=true → (([9, 2] : List (Fin 16)).any (fun k => r 1764 k && c 1632 k))=true)
    (v909 : a 1764=true → (([2, 13] : List (Fin 16)).any (fun k => r 1764 k && c 736 k))=true)
    (v910 : a 1764=true → (([2] : List (Fin 16)).any (fun k => r 1764 k && c 1760 k))=true)
    (v911 : a 1764=true → (([9, 6] : List (Fin 16)).any (fun k => r 1764 k && c 1604 k))=true)
    (v912 : a 1764=true → (([13, 6] : List (Fin 16)).any (fun k => r 1764 k && c 708 k))=true)
    (v913 : a 1764=true → (([6] : List (Fin 16)).any (fun k => r 1764 k && c 1732 k))=true)
    (v914 : a 1764=true → (([9, 13] : List (Fin 16)).any (fun k => r 1764 k && c 613 k))=true)
    (v915 : a 1764=true → (([9] : List (Fin 16)).any (fun k => r 1764 k && c 1636 k))=true)
    (v916 : a 1764=true → (([13] : List (Fin 16)).any (fun k => r 1764 k && c 740 k))=true)
    (v917 : a 1764=true → (([8, 5, 6] : List (Fin 16)).any (fun k => r 1764 k && c 1684 k))=true)
    (v918 : a 1764=true → (([12, 5, 6] : List (Fin 16)).any (fun k => r 1764 k && c 1236 k))=true)
    (v919 : a 1764=true → (([8, 1, 2] : List (Fin 16)).any (fun k => r 1764 k && c 1698 k))=true)
    (v920 : a 1764=true → (([1, 2, 12] : List (Fin 16)).any (fun k => r 1764 k && c 1250 k))=true)
    : False := by
  simp only [List.any_cons,List.any_nil,Bool.or_false] at *
  bv_decide
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem price1782 : LocalCase zeroWord usedChart 15 := by
  classical
  intro t ht
  by_contra no
  have inside := narrow_bank t ht
  have nd := physical_read_once (by decide +kernel : zeroWord∈legalWords)
    (by decide +kernel : usedChart.card=8) ht
  have off85 := rejected t ht 85 (by decide +kernel)
  have off87 := rejected t ht 87 (by decide +kernel)
  have off99 := rejected t ht 99 (by decide +kernel)
  have off102 := rejected t ht 102 (by decide +kernel)
  have off115 := rejected t ht 115 (by decide +kernel)
  have off116 := rejected t ht 116 (by decide +kernel)
  have off118 := rejected t ht 118 (by decide +kernel)
  have off210 := rejected t ht 210 (by decide +kernel)
  have off212 := rejected t ht 212 (by decide +kernel)
  have off214 := rejected t ht 214 (by decide +kernel)
  have off226 := rejected t ht 226 (by decide +kernel)
  have off230 := rejected t ht 230 (by decide +kernel)
  have off242 := rejected t ht 242 (by decide +kernel)
  have off244 := rejected t ht 244 (by decide +kernel)
  have off246 := rejected t ht 246 (by decide +kernel)
  have off533 := rejected t ht 533 (by decide +kernel)
  have off535 := rejected t ht 535 (by decide +kernel)
  have off547 := rejected t ht 547 (by decide +kernel)
  have off550 := rejected t ht 550 (by decide +kernel)
  have off563 := rejected t ht 563 (by decide +kernel)
  have off564 := rejected t ht 564 (by decide +kernel)
  have off566 := rejected t ht 566 (by decide +kernel)
  have off579 := rejected t ht 579 (by decide +kernel)
  have off581 := rejected t ht 581 (by decide +kernel)
  have off583 := rejected t ht 583 (by decide +kernel)
  have off593 := rejected t ht 593 (by decide +kernel)
  have off594 := rejected t ht 594 (by decide +kernel)
  have off609 := rejected t ht 609 (by decide +kernel)
  have off613 := rejected t ht 613 (by decide +kernel)
  have off625 := rejected t ht 625 (by decide +kernel)
  have off660 := rejected t ht 660 (by decide +kernel)
  have off674 := rejected t ht 674 (by decide +kernel)
  have off678 := rejected t ht 678 (by decide +kernel)
  have off692 := rejected t ht 692 (by decide +kernel)
  have off705 := rejected t ht 705 (by decide +kernel)
  have off706 := rejected t ht 706 (by decide +kernel)
  have off708 := rejected t ht 708 (by decide +kernel)
  have off710 := rejected t ht 710 (by decide +kernel)
  have off720 := rejected t ht 720 (by decide +kernel)
  have off736 := rejected t ht 736 (by decide +kernel)
  have off740 := rejected t ht 740 (by decide +kernel)
  have off752 := rejected t ht 752 (by decide +kernel)
  have off1108 := rejected t ht 1108 (by decide +kernel)
  have off1122 := rejected t ht 1122 (by decide +kernel)
  have off1126 := rejected t ht 1126 (by decide +kernel)
  have off1140 := rejected t ht 1140 (by decide +kernel)
  have off1170 := rejected t ht 1170 (by decide +kernel)
  have off1174 := rejected t ht 1174 (by decide +kernel)
  have off1202 := rejected t ht 1202 (by decide +kernel)
  have off1236 := rejected t ht 1236 (by decide +kernel)
  have off1250 := rejected t ht 1250 (by decide +kernel)
  have off1554 := rejected t ht 1554 (by decide +kernel)
  have off1556 := rejected t ht 1556 (by decide +kernel)
  have off1558 := rejected t ht 1558 (by decide +kernel)
  have off1570 := rejected t ht 1570 (by decide +kernel)
  have off1574 := rejected t ht 1574 (by decide +kernel)
  have off1586 := rejected t ht 1586 (by decide +kernel)
  have off1588 := rejected t ht 1588 (by decide +kernel)
  have off1590 := rejected t ht 1590 (by decide +kernel)
  have off1601 := rejected t ht 1601 (by decide +kernel)
  have off1602 := rejected t ht 1602 (by decide +kernel)
  have off1604 := rejected t ht 1604 (by decide +kernel)
  have off1606 := rejected t ht 1606 (by decide +kernel)
  have off1616 := rejected t ht 1616 (by decide +kernel)
  have off1632 := rejected t ht 1632 (by decide +kernel)
  have off1636 := rejected t ht 1636 (by decide +kernel)
  have off1648 := rejected t ht 1648 (by decide +kernel)
  have off1684 := rejected t ht 1684 (by decide +kernel)
  have off1698 := rejected t ht 1698 (by decide +kernel)
  have off1731 := rejected t ht 1731 (by decide +kernel)
  have off1732 := rejected t ht 1732 (by decide +kernel)
  have off1734 := rejected t ht 1734 (by decide +kernel)
  have off1752 := rejected t ht 1752 (by decide +kernel)
  have off1760 := rejected t ht 1760 (by decide +kernel)
  have off1776 := rejected t ht 1776 (by decide +kernel)
  obtain ⟨v0,dv0⟩ := escape cover0 g0 cert0 t ht no
  have alt0 := finiteOr17 (fun i => t.eval (input (board (g0 i)))) v0 dv0
  obtain ⟨v1,dv1⟩ := escape cover1 g1 cert1 t ht no
  have alt1 := finiteOr6 (fun i => t.eval (input (board (g1 i)))) v1 dv1
  obtain ⟨v2,dv2⟩ := escape cover2 g2 cert2 t ht no
  have alt2 := finiteOr7 (fun i => t.eval (input (board (g2 i)))) v2 dv2
  obtain ⟨v3,dv3⟩ := escape cover3 g3 cert3 t ht no
  have alt3 := finiteOr7 (fun i => t.eval (input (board (g3 i)))) v3 dv3
  obtain ⟨v4,dv4⟩ := escape cover4 g4 cert4 t ht no
  have alt4 := finiteOr25 (fun i => t.eval (input (board (g4 i)))) v4 dv4
  obtain ⟨v5,dv5⟩ := escape cover5 g5 cert5 t ht no
  have alt5 := finiteOr25 (fun i => t.eval (input (board (g5 i)))) v5 dv5
  obtain ⟨v6,dv6⟩ := escape cover6 g6 cert6 t ht no
  have alt6 := finiteOr25 (fun i => t.eval (input (board (g6 i)))) v6 dv6
  obtain ⟨v7,dv7⟩ := escape cover7 g7 cert7 t ht no
  have alt7 := finiteOr25 (fun i => t.eval (input (board (g7 i)))) v7 dv7
  obtain ⟨v8,dv8⟩ := escape cover8 g8 cert8 t ht no
  have alt8 := finiteOr25 (fun i => t.eval (input (board (g8 i)))) v8 dv8
  obtain ⟨v9,dv9⟩ := escape cover9 g9 cert9 t ht no
  have alt9 := finiteOr25 (fun i => t.eval (input (board (g9 i)))) v9 dv9
  obtain ⟨v10,dv10⟩ := escape cover10 g10 cert10 t ht no
  have alt10 := finiteOr25 (fun i => t.eval (input (board (g10 i)))) v10 dv10
  obtain ⟨v11,dv11⟩ := escape cover11 g11 cert11 t ht no
  have alt11 := finiteOr25 (fun i => t.eval (input (board (g11 i)))) v11 dv11
  obtain ⟨v12,dv12⟩ := escape cover12 g12 cert12 t ht no
  have alt12 := finiteOr24 (fun i => t.eval (input (board (g12 i)))) v12 dv12
  obtain ⟨v13,dv13⟩ := escape cover13 g13 cert13 t ht no
  have alt13 := finiteOr24 (fun i => t.eval (input (board (g13 i)))) v13 dv13
  obtain ⟨v14,dv14⟩ := escape cover14 g14 cert14 t ht no
  have alt14 := finiteOr24 (fun i => t.eval (input (board (g14 i)))) v14 dv14
  obtain ⟨v15,dv15⟩ := escape cover15 g15 cert15 t ht no
  have alt15 := finiteOr24 (fun i => t.eval (input (board (g15 i)))) v15 dv15
  obtain ⟨v16,dv16⟩ := escape cover16 g16 cert16 t ht no
  have alt16 := finiteOr21 (fun i => t.eval (input (board (g16 i)))) v16 dv16
  obtain ⟨v17,dv17⟩ := escape cover17 g17 cert17 t ht no
  have alt17 := finiteOr21 (fun i => t.eval (input (board (g17 i)))) v17 dv17
  obtain ⟨v18,dv18⟩ := escape cover18 g18 cert18 t ht no
  have alt18 := finiteOr21 (fun i => t.eval (input (board (g18 i)))) v18 dv18
  obtain ⟨v19,dv19⟩ := escape cover19 g19 cert19 t ht no
  have alt19 := finiteOr21 (fun i => t.eval (input (board (g19 i)))) v19 dv19
  obtain ⟨v41,dv41⟩ := escape cover41 g41 cert41 t ht no
  have alt41 := finiteOr29 (fun i => t.eval (input (board (g41 i)))) v41 dv41
  obtain ⟨v43,dv43⟩ := escape cover43 g43 cert43 t ht no
  have alt43 := finiteOr29 (fun i => t.eval (input (board (g43 i)))) v43 dv43
  obtain ⟨v50,dv50⟩ := escape cover50 g50 cert50 t ht no
  have alt50 := finiteOr30 (fun i => t.eval (input (board (g50 i)))) v50 dv50
  obtain ⟨v51,dv51⟩ := escape cover51 g51 cert51 t ht no
  have alt51 := finiteOr30 (fun i => t.eval (input (board (g51 i)))) v51 dv51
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
  · exact alt41
  · exact alt43
  · exact alt50
  · exact alt51
  · exact rowEdge natOf natOf t nd 585 3 5 (by decide)
  · exact rowEdge natOf natOf t nd 585 3 7 (by decide)
  · exact rowEdge natOf natOf t nd 585 3 14 (by decide)
  · exact rowEdge natOf natOf t nd 585 5 10 (by decide)
  · exact rowEdge natOf natOf t nd 585 5 14 (by decide)
  · exact rowEdge natOf natOf t nd 585 7 14 (by decide)
  · exact rowEdge natOf natOf t nd 596 1 4 (by decide)
  · exact rowEdge natOf natOf t nd 596 2 4 (by decide)
  · exact rowEdge natOf natOf t nd 596 2 7 (by decide)
  · exact rowEdge natOf natOf t nd 596 2 8 (by decide)
  · exact rowEdge natOf natOf t nd 596 2 10 (by decide)
  · exact rowEdge natOf natOf t nd 596 2 12 (by decide)
  · exact rowEdge natOf natOf t nd 596 2 14 (by decide)
  · exact rowEdge natOf natOf t nd 596 4 14 (by decide)
  · exact rowEdge natOf natOf t nd 596 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 598 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 610 0 5 (by decide)
  · exact rowEdge natOf natOf t nd 610 0 6 (by decide)
  · exact rowEdge natOf natOf t nd 610 0 10 (by decide)
  · exact rowEdge natOf natOf t nd 610 0 14 (by decide)
  · exact rowEdge natOf natOf t nd 610 3 6 (by decide)
  · exact rowEdge natOf natOf t nd 610 6 8 (by decide)
  · exact rowEdge natOf natOf t nd 610 6 12 (by decide)
  · exact rowEdge natOf natOf t nd 610 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 614 0 5 (by decide)
  · exact rowEdge natOf natOf t nd 614 0 14 (by decide)
  · exact rowEdge natOf natOf t nd 614 6 8 (by decide)
  · exact rowEdge natOf natOf t nd 614 6 10 (by decide)
  · exact rowEdge natOf natOf t nd 614 6 12 (by decide)
  · exact rowEdge natOf natOf t nd 614 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 626 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 628 2 8 (by decide)
  · exact rowEdge natOf natOf t nd 628 2 12 (by decide)
  · exact rowEdge natOf natOf t nd 628 2 14 (by decide)
  · exact rowEdge natOf natOf t nd 628 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 628 10 12 (by decide)
  · exact rowEdge natOf natOf t nd 630 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 658 0 3 (by decide)
  · exact rowEdge natOf natOf t nd 658 0 7 (by decide)
  · exact rowEdge natOf natOf t nd 658 0 14 (by decide)
  · exact rowEdge natOf natOf t nd 658 3 4 (by decide)
  · exact rowEdge natOf natOf t nd 658 4 7 (by decide)
  · exact rowEdge natOf natOf t nd 658 4 14 (by decide)
  · exact rowEdge natOf natOf t nd 658 9 14 (by decide)
  · exact rowEdge natOf natOf t nd 662 0 4 (by decide)
  · exact rowEdge natOf natOf t nd 662 0 7 (by decide)
  · exact rowEdge natOf natOf t nd 662 0 9 (by decide)
  · exact rowEdge natOf natOf t nd 662 0 12 (by decide)
  · exact rowEdge natOf natOf t nd 662 0 14 (by decide)
  · exact rowEdge natOf natOf t nd 662 2 12 (by decide)
  · exact rowEdge natOf natOf t nd 662 2 14 (by decide)
  · exact rowEdge natOf natOf t nd 662 4 9 (by decide)
  · exact rowEdge natOf natOf t nd 662 4 12 (by decide)
  · exact rowEdge natOf natOf t nd 662 4 14 (by decide)
  · exact rowEdge natOf natOf t nd 662 9 12 (by decide)
  · exact rowEdge natOf natOf t nd 662 9 14 (by decide)
  · exact rowEdge natOf natOf t nd 690 0 4 (by decide)
  · exact rowEdge natOf natOf t nd 690 0 6 (by decide)
  · exact rowEdge natOf natOf t nd 690 0 9 (by decide)
  · exact rowEdge natOf natOf t nd 690 0 12 (by decide)
  · exact rowEdge natOf natOf t nd 690 0 14 (by decide)
  · exact rowEdge natOf natOf t nd 690 3 4 (by decide)
  · exact rowEdge natOf natOf t nd 690 4 9 (by decide)
  · exact rowEdge natOf natOf t nd 690 4 12 (by decide)
  · exact rowEdge natOf natOf t nd 690 4 14 (by decide)
  · exact rowEdge natOf natOf t nd 690 6 12 (by decide)
  · exact rowEdge natOf natOf t nd 690 6 14 (by decide)
  · exact rowEdge natOf natOf t nd 690 9 12 (by decide)
  · exact rowEdge natOf natOf t nd 690 9 14 (by decide)
  · exact rowEdge natOf natOf t nd 694 0 4 (by decide)
  · exact rowEdge natOf natOf t nd 694 0 12 (by decide)
  · exact rowEdge natOf natOf t nd 694 2 12 (by decide)
  · exact rowEdge natOf natOf t nd 694 4 12 (by decide)
  · exact rowEdge natOf natOf t nd 694 6 12 (by decide)
  · exact rowEdge natOf natOf t nd 694 9 12 (by decide)
  · exact rowEdge natOf natOf t nd 722 0 4 (by decide)
  · exact rowEdge natOf natOf t nd 722 0 9 (by decide)
  · exact rowEdge natOf natOf t nd 722 0 12 (by decide)
  · exact rowEdge natOf natOf t nd 722 3 4 (by decide)
  · exact rowEdge natOf natOf t nd 722 3 9 (by decide)
  · exact rowEdge natOf natOf t nd 722 3 12 (by decide)
  · exact rowEdge natOf natOf t nd 722 4 9 (by decide)
  · exact rowEdge natOf natOf t nd 722 4 12 (by decide)
  · exact rowEdge natOf natOf t nd 722 7 9 (by decide)
  · exact rowEdge natOf natOf t nd 722 7 12 (by decide)
  · exact rowEdge natOf natOf t nd 722 9 12 (by decide)
  · exact rowEdge natOf natOf t nd 724 1 4 (by decide)
  · exact rowEdge natOf natOf t nd 724 2 4 (by decide)
  · exact rowEdge natOf natOf t nd 724 2 7 (by decide)
  · exact rowEdge natOf natOf t nd 724 2 8 (by decide)
  · exact rowEdge natOf natOf t nd 724 2 12 (by decide)
  · exact rowEdge natOf natOf t nd 724 2 14 (by decide)
  · exact rowEdge natOf natOf t nd 724 8 9 (by decide)
  · exact rowEdge natOf natOf t nd 724 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 724 9 14 (by decide)
  · exact rowEdge natOf natOf t nd 738 0 6 (by decide)
  · exact rowEdge natOf natOf t nd 738 3 6 (by decide)
  · exact rowEdge natOf natOf t nd 738 6 8 (by decide)
  · exact rowEdge natOf natOf t nd 738 6 12 (by decide)
  · exact rowEdge natOf natOf t nd 738 6 14 (by decide)
  · exact rowEdge natOf natOf t nd 738 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 738 9 14 (by decide)
  · exact rowEdge natOf natOf t nd 742 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 756 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 1106 0 3 (by decide)
  · exact rowEdge natOf natOf t nd 1106 0 7 (by decide)
  · exact rowEdge natOf natOf t nd 1106 0 10 (by decide)
  · exact rowEdge natOf natOf t nd 1106 3 4 (by decide)
  · exact rowEdge natOf natOf t nd 1106 3 13 (by decide)
  · exact rowEdge natOf natOf t nd 1106 4 7 (by decide)
  · exact rowEdge natOf natOf t nd 1106 4 10 (by decide)
  · exact rowEdge natOf natOf t nd 1106 10 13 (by decide)
  · exact rowEdge natOf natOf t nd 1110 0 7 (by decide)
  · exact rowEdge natOf natOf t nd 1110 0 8 (by decide)
  · exact rowEdge natOf natOf t nd 1110 0 10 (by decide)
  · exact rowEdge natOf natOf t nd 1110 0 13 (by decide)
  · exact rowEdge natOf natOf t nd 1110 2 4 (by decide)
  · exact rowEdge natOf natOf t nd 1110 2 8 (by decide)
  · exact rowEdge natOf natOf t nd 1110 2 10 (by decide)
  · exact rowEdge natOf natOf t nd 1110 4 8 (by decide)
  · exact rowEdge natOf natOf t nd 1110 4 10 (by decide)
  · exact rowEdge natOf natOf t nd 1110 4 13 (by decide)
  · exact rowEdge natOf natOf t nd 1110 8 13 (by decide)
  · exact rowEdge natOf natOf t nd 1110 10 13 (by decide)
  · exact rowEdge natOf natOf t nd 1138 0 8 (by decide)
  · exact rowEdge natOf natOf t nd 1138 0 10 (by decide)
  · exact rowEdge natOf natOf t nd 1138 0 13 (by decide)
  · exact rowEdge natOf natOf t nd 1138 3 4 (by decide)
  · exact rowEdge natOf natOf t nd 1138 3 13 (by decide)
  · exact rowEdge natOf natOf t nd 1138 4 8 (by decide)
  · exact rowEdge natOf natOf t nd 1138 4 10 (by decide)
  · exact rowEdge natOf natOf t nd 1138 4 13 (by decide)
  · exact rowEdge natOf natOf t nd 1138 6 8 (by decide)
  · exact rowEdge natOf natOf t nd 1138 6 10 (by decide)
  · exact rowEdge natOf natOf t nd 1138 8 13 (by decide)
  · exact rowEdge natOf natOf t nd 1138 10 13 (by decide)
  · exact rowEdge natOf natOf t nd 1142 0 8 (by decide)
  · exact rowEdge natOf natOf t nd 1142 0 13 (by decide)
  · exact rowEdge natOf natOf t nd 1142 2 8 (by decide)
  · exact rowEdge natOf natOf t nd 1142 4 8 (by decide)
  · exact rowEdge natOf natOf t nd 1142 4 13 (by decide)
  · exact rowEdge natOf natOf t nd 1142 6 8 (by decide)
  · exact rowEdge natOf natOf t nd 1142 8 13 (by decide)
  · exact rowEdge natOf natOf t nd 1206 0 2 (by decide)
  · exact rowEdge natOf natOf t nd 1206 2 6 (by decide)
  · exact rowEdge natOf natOf t nd 1206 2 9 (by decide)
  · exact rowEdge natOf natOf t nd 1206 2 13 (by decide)
  · exact rowEdge natOf natOf t nd 1206 4 6 (by decide)
  · exact rowEdge natOf natOf t nd 1206 6 9 (by decide)
  · exact rowEdge natOf natOf t nd 1206 6 13 (by decide)
  · exact rowEdge natOf natOf t nd 1206 9 13 (by decide)
  · exact rowEdge natOf natOf t nd 1234 0 3 (by decide)
  · exact rowEdge natOf natOf t nd 1234 0 7 (by decide)
  · exact rowEdge natOf natOf t nd 1234 0 8 (by decide)
  · exact rowEdge natOf natOf t nd 1234 0 13 (by decide)
  · exact rowEdge natOf natOf t nd 1234 3 4 (by decide)
  · exact rowEdge natOf natOf t nd 1234 3 9 (by decide)
  · exact rowEdge natOf natOf t nd 1234 3 13 (by decide)
  · exact rowEdge natOf natOf t nd 1234 4 7 (by decide)
  · exact rowEdge natOf natOf t nd 1234 4 8 (by decide)
  · exact rowEdge natOf natOf t nd 1234 4 13 (by decide)
  · exact rowEdge natOf natOf t nd 1234 7 9 (by decide)
  · exact rowEdge natOf natOf t nd 1234 7 13 (by decide)
  · exact rowEdge natOf natOf t nd 1234 8 9 (by decide)
  · exact rowEdge natOf natOf t nd 1234 8 13 (by decide)
  · exact rowEdge natOf natOf t nd 1238 0 2 (by decide)
  · exact rowEdge natOf natOf t nd 1238 0 7 (by decide)
  · exact rowEdge natOf natOf t nd 1238 0 8 (by decide)
  · exact rowEdge natOf natOf t nd 1238 0 13 (by decide)
  · exact rowEdge natOf natOf t nd 1238 2 4 (by decide)
  · exact rowEdge natOf natOf t nd 1238 4 7 (by decide)
  · exact rowEdge natOf natOf t nd 1238 4 8 (by decide)
  · exact rowEdge natOf natOf t nd 1238 4 13 (by decide)
  · exact rowEdge natOf natOf t nd 1238 7 9 (by decide)
  · exact rowEdge natOf natOf t nd 1238 7 13 (by decide)
  · exact rowEdge natOf natOf t nd 1238 8 9 (by decide)
  · exact rowEdge natOf natOf t nd 1238 8 13 (by decide)
  · exact rowEdge natOf natOf t nd 1254 2 6 (by decide)
  · exact rowEdge natOf natOf t nd 1254 2 9 (by decide)
  · exact rowEdge natOf natOf t nd 1254 2 13 (by decide)
  · exact rowEdge natOf natOf t nd 1254 5 13 (by decide)
  · exact rowEdge natOf natOf t nd 1254 6 9 (by decide)
  · exact rowEdge natOf natOf t nd 1254 6 13 (by decide)
  · exact rowEdge natOf natOf t nd 1254 8 9 (by decide)
  · exact rowEdge natOf natOf t nd 1254 9 13 (by decide)
  · exact rowEdge natOf natOf t nd 1266 0 3 (by decide)
  · exact rowEdge natOf natOf t nd 1266 0 6 (by decide)
  · exact rowEdge natOf natOf t nd 1266 0 8 (by decide)
  · exact rowEdge natOf natOf t nd 1266 0 13 (by decide)
  · exact rowEdge natOf natOf t nd 1266 3 4 (by decide)
  · exact rowEdge natOf natOf t nd 1266 3 9 (by decide)
  · exact rowEdge natOf natOf t nd 1266 4 6 (by decide)
  · exact rowEdge natOf natOf t nd 1266 4 8 (by decide)
  · exact rowEdge natOf natOf t nd 1266 4 13 (by decide)
  · exact rowEdge natOf natOf t nd 1266 6 8 (by decide)
  · exact rowEdge natOf natOf t nd 1266 8 9 (by decide)
  · exact rowEdge natOf natOf t nd 1266 8 13 (by decide)
  · exact rowEdge natOf natOf t nd 1268 1 13 (by decide)
  · exact rowEdge natOf natOf t nd 1268 2 6 (by decide)
  · exact rowEdge natOf natOf t nd 1268 2 9 (by decide)
  · exact rowEdge natOf natOf t nd 1268 2 13 (by decide)
  · exact rowEdge natOf natOf t nd 1268 6 8 (by decide)
  · exact rowEdge natOf natOf t nd 1268 6 9 (by decide)
  · exact rowEdge natOf natOf t nd 1268 6 13 (by decide)
  · exact rowEdge natOf natOf t nd 1268 9 13 (by decide)
  · exact rowEdge natOf natOf t nd 1618 0 8 (by decide)
  · exact rowEdge natOf natOf t nd 1618 0 13 (by decide)
  · exact rowEdge natOf natOf t nd 1618 3 4 (by decide)
  · exact rowEdge natOf natOf t nd 1618 3 8 (by decide)
  · exact rowEdge natOf natOf t nd 1618 3 13 (by decide)
  · exact rowEdge natOf natOf t nd 1618 4 8 (by decide)
  · exact rowEdge natOf natOf t nd 1618 4 13 (by decide)
  · exact rowEdge natOf natOf t nd 1618 7 8 (by decide)
  · exact rowEdge natOf natOf t nd 1618 7 13 (by decide)
  · exact rowEdge natOf natOf t nd 1618 8 13 (by decide)
  · exact rowEdge natOf natOf t nd 1620 1 4 (by decide)
  · exact rowEdge natOf natOf t nd 1620 2 4 (by decide)
  · exact rowEdge natOf natOf t nd 1620 2 7 (by decide)
  · exact rowEdge natOf natOf t nd 1620 2 8 (by decide)
  · exact rowEdge natOf natOf t nd 1620 2 10 (by decide)
  · exact rowEdge natOf natOf t nd 1620 2 12 (by decide)
  · exact rowEdge natOf natOf t nd 1620 7 8 (by decide)
  · exact rowEdge natOf natOf t nd 1620 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 1620 10 13 (by decide)
  · exact rowEdge natOf natOf t nd 1634 0 6 (by decide)
  · exact rowEdge natOf natOf t nd 1634 3 6 (by decide)
  · exact rowEdge natOf natOf t nd 1634 3 8 (by decide)
  · exact rowEdge natOf natOf t nd 1634 6 8 (by decide)
  · exact rowEdge natOf natOf t nd 1634 6 10 (by decide)
  · exact rowEdge natOf natOf t nd 1634 6 12 (by decide)
  · exact rowEdge natOf natOf t nd 1634 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 1634 10 13 (by decide)
  · exact rowEdge natOf natOf t nd 1638 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 1652 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 1682 0 3 (by decide)
  · exact rowEdge natOf natOf t nd 1682 0 4 (by decide)
  · exact rowEdge natOf natOf t nd 1682 0 7 (by decide)
  · exact rowEdge natOf natOf t nd 1682 0 9 (by decide)
  · exact rowEdge natOf natOf t nd 1682 0 12 (by decide)
  · exact rowEdge natOf natOf t nd 1682 3 4 (by decide)
  · exact rowEdge natOf natOf t nd 1682 3 9 (by decide)
  · exact rowEdge natOf natOf t nd 1682 3 13 (by decide)
  · exact rowEdge natOf natOf t nd 1682 4 7 (by decide)
  · exact rowEdge natOf natOf t nd 1682 4 9 (by decide)
  · exact rowEdge natOf natOf t nd 1682 4 12 (by decide)
  · exact rowEdge natOf natOf t nd 1682 7 9 (by decide)
  · exact rowEdge natOf natOf t nd 1682 7 13 (by decide)
  · exact rowEdge natOf natOf t nd 1682 9 12 (by decide)
  · exact rowEdge natOf natOf t nd 1682 12 13 (by decide)
  · exact rowEdge natOf natOf t nd 1686 0 2 (by decide)
  · exact rowEdge natOf natOf t nd 1686 0 4 (by decide)
  · exact rowEdge natOf natOf t nd 1686 0 7 (by decide)
  · exact rowEdge natOf natOf t nd 1686 0 9 (by decide)
  · exact rowEdge natOf natOf t nd 1686 0 12 (by decide)
  · exact rowEdge natOf natOf t nd 1686 2 4 (by decide)
  · exact rowEdge natOf natOf t nd 1686 4 7 (by decide)
  · exact rowEdge natOf natOf t nd 1686 4 9 (by decide)
  · exact rowEdge natOf natOf t nd 1686 4 12 (by decide)
  · exact rowEdge natOf natOf t nd 1686 7 9 (by decide)
  · exact rowEdge natOf natOf t nd 1686 7 13 (by decide)
  · exact rowEdge natOf natOf t nd 1686 9 12 (by decide)
  · exact rowEdge natOf natOf t nd 1686 12 13 (by decide)
  · exact rowEdge natOf natOf t nd 1702 0 5 (by decide)
  · exact rowEdge natOf natOf t nd 1702 2 6 (by decide)
  · exact rowEdge natOf natOf t nd 1702 2 9 (by decide)
  · exact rowEdge natOf natOf t nd 1702 2 12 (by decide)
  · exact rowEdge natOf natOf t nd 1702 2 13 (by decide)
  · exact rowEdge natOf natOf t nd 1702 5 9 (by decide)
  · exact rowEdge natOf natOf t nd 1702 6 9 (by decide)
  · exact rowEdge natOf natOf t nd 1702 6 13 (by decide)
  · exact rowEdge natOf natOf t nd 1702 9 13 (by decide)
  · exact rowEdge natOf natOf t nd 1702 12 13 (by decide)
  · exact rowEdge natOf natOf t nd 1714 0 3 (by decide)
  · exact rowEdge natOf natOf t nd 1714 0 4 (by decide)
  · exact rowEdge natOf natOf t nd 1714 0 6 (by decide)
  · exact rowEdge natOf natOf t nd 1714 0 9 (by decide)
  · exact rowEdge natOf natOf t nd 1714 0 12 (by decide)
  · exact rowEdge natOf natOf t nd 1714 3 4 (by decide)
  · exact rowEdge natOf natOf t nd 1714 3 13 (by decide)
  · exact rowEdge natOf natOf t nd 1714 4 6 (by decide)
  · exact rowEdge natOf natOf t nd 1714 4 9 (by decide)
  · exact rowEdge natOf natOf t nd 1714 4 12 (by decide)
  · exact rowEdge natOf natOf t nd 1714 6 12 (by decide)
  · exact rowEdge natOf natOf t nd 1714 9 12 (by decide)
  · exact rowEdge natOf natOf t nd 1714 12 13 (by decide)
  · exact rowEdge natOf natOf t nd 1716 1 4 (by decide)
  · exact rowEdge natOf natOf t nd 1716 1 9 (by decide)
  · exact rowEdge natOf natOf t nd 1716 2 6 (by decide)
  · exact rowEdge natOf natOf t nd 1716 2 9 (by decide)
  · exact rowEdge natOf natOf t nd 1716 2 13 (by decide)
  · exact rowEdge natOf natOf t nd 1716 6 9 (by decide)
  · exact rowEdge natOf natOf t nd 1716 6 12 (by decide)
  · exact rowEdge natOf natOf t nd 1716 6 13 (by decide)
  · exact rowEdge natOf natOf t nd 1716 9 13 (by decide)
  · exact rowEdge natOf natOf t nd 1748 2 4 (by decide)
  · exact rowEdge natOf natOf t nd 1748 2 12 (by decide)
  · exact rowEdge natOf natOf t nd 1748 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 1762 0 6 (by decide)
  · exact rowEdge natOf natOf t nd 1762 6 8 (by decide)
  · exact rowEdge natOf natOf t nd 1762 6 12 (by decide)
  · exact rowEdge natOf natOf t nd 1762 8 12 (by decide)
  · exact rowEdge natOf natOf t nd 1764 2 6 (by decide)
  · exact rowEdge natOf natOf t nd 1764 2 9 (by decide)
  · exact rowEdge natOf natOf t nd 1764 2 13 (by decide)
  · exact rowEdge natOf natOf t nd 1764 5 9 (by decide)
  · exact rowEdge natOf natOf t nd 1764 5 13 (by decide)
  · exact rowEdge natOf natOf t nd 1764 6 9 (by decide)
  · exact rowEdge natOf natOf t nd 1764 6 13 (by decide)
  · exact rowEdge natOf natOf t nd 1764 9 13 (by decide)
  · exact colEdge natOf natOf t nd 1601 0 14 (by decide)
  · exact colEdge natOf natOf t nd 1601 2 6 (by decide)
  · exact colEdge natOf natOf t nd 1601 2 14 (by decide)
  · exact colEdge natOf natOf t nd 1601 4 14 (by decide)
  · exact colEdge natOf natOf t nd 1601 6 14 (by decide)
  · exact colEdge natOf natOf t nd 1601 9 14 (by decide)
  · exact colEdge natOf natOf t nd 705 0 10 (by decide)
  · exact colEdge natOf natOf t nd 705 2 10 (by decide)
  · exact colEdge natOf natOf t nd 705 4 10 (by decide)
  · exact colEdge natOf natOf t nd 705 6 10 (by decide)
  · exact colEdge natOf natOf t nd 705 10 13 (by decide)
  · exact colEdge natOf natOf t nd 609 0 7 (by decide)
  · exact colEdge natOf natOf t nd 609 2 9 (by decide)
  · exact colEdge natOf natOf t nd 609 2 13 (by decide)
  · exact colEdge natOf natOf t nd 609 4 7 (by decide)
  · exact colEdge natOf natOf t nd 609 7 9 (by decide)
  · exact colEdge natOf natOf t nd 609 7 13 (by decide)
  · exact colEdge natOf natOf t nd 1632 0 2 (by decide)
  · exact colEdge natOf natOf t nd 1632 0 9 (by decide)
  · exact colEdge natOf natOf t nd 1632 2 7 (by decide)
  · exact colEdge natOf natOf t nd 1632 2 14 (by decide)
  · exact colEdge natOf natOf t nd 1632 7 9 (by decide)
  · exact colEdge natOf natOf t nd 1632 9 14 (by decide)
  · exact colEdge natOf natOf t nd 736 0 2 (by decide)
  · exact colEdge natOf natOf t nd 736 0 7 (by decide)
  · exact colEdge natOf natOf t nd 736 0 10 (by decide)
  · exact colEdge natOf natOf t nd 736 0 13 (by decide)
  · exact colEdge natOf natOf t nd 736 2 7 (by decide)
  · exact colEdge natOf natOf t nd 736 2 10 (by decide)
  · exact colEdge natOf natOf t nd 736 7 13 (by decide)
  · exact colEdge natOf natOf t nd 736 10 13 (by decide)
  · exact colEdge natOf natOf t nd 1760 0 2 (by decide)
  · exact colEdge natOf natOf t nd 593 0 2 (by decide)
  · exact colEdge natOf natOf t nd 593 0 5 (by decide)
  · exact colEdge natOf natOf t nd 593 2 6 (by decide)
  · exact colEdge natOf natOf t nd 593 2 9 (by decide)
  · exact colEdge natOf natOf t nd 593 2 13 (by decide)
  · exact colEdge natOf natOf t nd 593 5 9 (by decide)
  · exact colEdge natOf natOf t nd 593 5 13 (by decide)
  · exact colEdge natOf natOf t nd 1616 0 2 (by decide)
  · exact colEdge natOf natOf t nd 1616 0 5 (by decide)
  · exact colEdge natOf natOf t nd 1616 0 14 (by decide)
  · exact colEdge natOf natOf t nd 720 0 2 (by decide)
  · exact colEdge natOf natOf t nd 720 0 5 (by decide)
  · exact colEdge natOf natOf t nd 720 0 10 (by decide)
  · exact colEdge natOf natOf t nd 625 0 2 (by decide)
  · exact colEdge natOf natOf t nd 625 2 13 (by decide)
  · exact colEdge natOf natOf t nd 581 0 3 (by decide)
  · exact colEdge natOf natOf t nd 581 0 4 (by decide)
  · exact colEdge natOf natOf t nd 581 3 4 (by decide)
  · exact colEdge natOf natOf t nd 581 3 9 (by decide)
  · exact colEdge natOf natOf t nd 581 3 13 (by decide)
  · exact colEdge natOf natOf t nd 581 4 6 (by decide)
  · exact colEdge natOf natOf t nd 581 6 9 (by decide)
  · exact colEdge natOf natOf t nd 581 6 13 (by decide)
  · exact colEdge natOf natOf t nd 1604 3 6 (by decide)
  · exact colEdge natOf natOf t nd 1604 3 9 (by decide)
  · exact colEdge natOf natOf t nd 1604 4 6 (by decide)
  · exact colEdge natOf natOf t nd 1604 4 9 (by decide)
  · exact colEdge natOf natOf t nd 1604 6 14 (by decide)
  · exact colEdge natOf natOf t nd 1604 9 14 (by decide)
  · exact colEdge natOf natOf t nd 708 3 6 (by decide)
  · exact colEdge natOf natOf t nd 708 3 13 (by decide)
  · exact colEdge natOf natOf t nd 708 4 6 (by decide)
  · exact colEdge natOf natOf t nd 708 4 13 (by decide)
  · exact colEdge natOf natOf t nd 708 6 10 (by decide)
  · exact colEdge natOf natOf t nd 708 10 13 (by decide)
  · exact colEdge natOf natOf t nd 1732 4 6 (by decide)
  · exact colEdge natOf natOf t nd 613 0 4 (by decide)
  · exact colEdge natOf natOf t nd 613 0 9 (by decide)
  · exact colEdge natOf natOf t nd 613 0 13 (by decide)
  · exact colEdge natOf natOf t nd 613 4 9 (by decide)
  · exact colEdge natOf natOf t nd 613 4 13 (by decide)
  · exact colEdge natOf natOf t nd 1636 0 4 (by decide)
  · exact colEdge natOf natOf t nd 1636 0 9 (by decide)
  · exact colEdge natOf natOf t nd 1636 3 7 (by decide)
  · exact colEdge natOf natOf t nd 1636 3 9 (by decide)
  · exact colEdge natOf natOf t nd 1636 4 9 (by decide)
  · exact colEdge natOf natOf t nd 1636 7 9 (by decide)
  · exact colEdge natOf natOf t nd 740 0 4 (by decide)
  · exact colEdge natOf natOf t nd 740 0 13 (by decide)
  · exact colEdge natOf natOf t nd 740 3 7 (by decide)
  · exact colEdge natOf natOf t nd 740 3 13 (by decide)
  · exact colEdge natOf natOf t nd 740 4 13 (by decide)
  · exact colEdge natOf natOf t nd 740 7 13 (by decide)
  · exact colEdge natOf natOf t nd 533 0 8 (by decide)
  · exact colEdge natOf natOf t nd 533 8 9 (by decide)
  · exact colEdge natOf natOf t nd 660 0 6 (by decide)
  · exact colEdge natOf natOf t nd 660 0 8 (by decide)
  · exact colEdge natOf natOf t nd 660 0 13 (by decide)
  · exact colEdge natOf natOf t nd 660 6 8 (by decide)
  · exact colEdge natOf natOf t nd 660 8 13 (by decide)
  · exact colEdge natOf natOf t nd 1684 0 6 (by decide)
  · exact colEdge natOf natOf t nd 1684 0 8 (by decide)
  · exact colEdge natOf natOf t nd 1684 3 6 (by decide)
  · exact colEdge natOf natOf t nd 1684 3 8 (by decide)
  · exact colEdge natOf natOf t nd 1684 6 8 (by decide)
  · exact colEdge natOf natOf t nd 1108 0 6 (by decide)
  · exact colEdge natOf natOf t nd 1108 0 9 (by decide)
  · exact colEdge natOf natOf t nd 1108 0 12 (by decide)
  · exact colEdge natOf natOf t nd 1108 6 12 (by decide)
  · exact colEdge natOf natOf t nd 1108 9 12 (by decide)
  · exact colEdge natOf natOf t nd 1236 0 6 (by decide)
  · exact colEdge natOf natOf t nd 1236 0 12 (by decide)
  · exact colEdge natOf natOf t nd 1236 3 6 (by decide)
  · exact colEdge natOf natOf t nd 1236 3 12 (by decide)
  · exact colEdge natOf natOf t nd 1236 6 12 (by decide)
  · exact colEdge natOf natOf t nd 564 0 8 (by decide)
  · exact colEdge natOf natOf t nd 564 8 9 (by decide)
  · exact colEdge natOf natOf t nd 564 8 13 (by decide)
  · exact colEdge natOf natOf t nd 1588 8 9 (by decide)
  · exact colEdge natOf natOf t nd 692 0 8 (by decide)
  · exact colEdge natOf natOf t nd 692 0 13 (by decide)
  · exact colEdge natOf natOf t nd 692 3 13 (by decide)
  · exact colEdge natOf natOf t nd 692 7 13 (by decide)
  · exact colEdge natOf natOf t nd 692 8 13 (by decide)
  · exact colEdge natOf natOf t nd 1140 0 9 (by decide)
  · exact colEdge natOf natOf t nd 1140 0 12 (by decide)
  · exact colEdge natOf natOf t nd 1140 0 14 (by decide)
  · exact colEdge natOf natOf t nd 1140 3 9 (by decide)
  · exact colEdge natOf natOf t nd 1140 3 14 (by decide)
  · exact colEdge natOf natOf t nd 1140 7 9 (by decide)
  · exact colEdge natOf natOf t nd 1140 7 14 (by decide)
  · exact colEdge natOf natOf t nd 1140 9 12 (by decide)
  · exact colEdge natOf natOf t nd 1140 9 14 (by decide)
  · exact colEdge natOf natOf t nd 244 12 13 (by decide)
  · exact colEdge natOf natOf t nd 579 1 4 (by decide)
  · exact colEdge natOf natOf t nd 579 1 9 (by decide)
  · exact colEdge natOf natOf t nd 579 1 13 (by decide)
  · exact colEdge natOf natOf t nd 579 2 6 (by decide)
  · exact colEdge natOf natOf t nd 579 4 6 (by decide)
  · exact colEdge natOf natOf t nd 579 6 9 (by decide)
  · exact colEdge natOf natOf t nd 579 6 13 (by decide)
  · exact colEdge natOf natOf t nd 1602 2 6 (by decide)
  · exact colEdge natOf natOf t nd 1602 4 6 (by decide)
  · exact colEdge natOf natOf t nd 706 4 6 (by decide)
  · exact colEdge natOf natOf t nd 547 4 8 (by decide)
  · exact colEdge natOf natOf t nd 547 8 9 (by decide)
  · exact colEdge natOf natOf t nd 674 2 4 (by decide)
  · exact colEdge natOf natOf t nd 674 2 8 (by decide)
  · exact colEdge natOf natOf t nd 674 4 8 (by decide)
  · exact colEdge natOf natOf t nd 674 4 13 (by decide)
  · exact colEdge natOf natOf t nd 674 8 13 (by decide)
  · exact colEdge natOf natOf t nd 1698 1 4 (by decide)
  · exact colEdge natOf natOf t nd 1698 2 4 (by decide)
  · exact colEdge natOf natOf t nd 1698 2 7 (by decide)
  · exact colEdge natOf natOf t nd 1698 2 8 (by decide)
  · exact colEdge natOf natOf t nd 1698 4 8 (by decide)
  · exact colEdge natOf natOf t nd 1698 7 8 (by decide)
  · exact colEdge natOf natOf t nd 99 4 12 (by decide)
  · exact colEdge natOf natOf t nd 99 9 12 (by decide)
  · exact colEdge natOf natOf t nd 99 12 13 (by decide)
  · exact colEdge natOf natOf t nd 1122 2 4 (by decide)
  · exact colEdge natOf natOf t nd 1122 2 12 (by decide)
  · exact colEdge natOf natOf t nd 1122 2 14 (by decide)
  · exact colEdge natOf natOf t nd 1122 4 9 (by decide)
  · exact colEdge natOf natOf t nd 1122 4 12 (by decide)
  · exact colEdge natOf natOf t nd 1122 4 14 (by decide)
  · exact colEdge natOf natOf t nd 1122 9 12 (by decide)
  · exact colEdge natOf natOf t nd 226 4 12 (by decide)
  · exact colEdge natOf natOf t nd 226 12 13 (by decide)
  · exact colEdge natOf natOf t nd 1250 1 4 (by decide)
  · exact colEdge natOf natOf t nd 1250 2 4 (by decide)
  · exact colEdge natOf natOf t nd 1250 2 7 (by decide)
  · exact colEdge natOf natOf t nd 1250 4 12 (by decide)
  · exact colEdge natOf natOf t nd 1250 7 12 (by decide)
  · exact colEdge natOf natOf t nd 1554 6 8 (by decide)
  · exact colEdge natOf natOf t nd 1554 8 9 (by decide)
  · exact colEdge natOf natOf t nd 1170 2 12 (by decide)
  · exact colEdge natOf natOf t nd 1170 6 8 (by decide)
  · exact colEdge natOf natOf t nd 1170 6 12 (by decide)
  · exact colEdge natOf natOf t nd 1170 8 12 (by decide)
  · exact colEdge natOf natOf t nd 594 2 6 (by decide)
  · exact colEdge natOf natOf t nd 594 2 9 (by decide)
  · exact colEdge natOf natOf t nd 594 2 13 (by decide)
  · exact colEdge natOf natOf t nd 594 5 9 (by decide)
  · exact colEdge natOf natOf t nd 594 5 13 (by decide)
  · exact colEdge natOf natOf t nd 594 6 9 (by decide)
  · exact colEdge natOf natOf t nd 594 6 13 (by decide)
  · exact colEdge natOf natOf t nd 594 9 13 (by decide)
  · exact colEdge natOf natOf t nd 1586 8 9 (by decide)
  · exact colEdge natOf natOf t nd 1202 2 8 (by decide)
  · exact colEdge natOf natOf t nd 1202 2 10 (by decide)
  · exact colEdge natOf natOf t nd 1202 2 12 (by decide)
  · exact colEdge natOf natOf t nd 1202 2 14 (by decide)
  · exact colEdge natOf natOf t nd 1202 7 8 (by decide)
  · exact colEdge natOf natOf t nd 1202 8 12 (by decide)
  · exact colEdge natOf natOf t nd 1202 10 12 (by decide)
  · exact colEdge natOf natOf t nd 583 4 6 (by decide)
  · exact colEdge natOf natOf t nd 583 6 9 (by decide)
  · exact colEdge natOf natOf t nd 583 6 13 (by decide)
  · exact colEdge natOf natOf t nd 550 4 8 (by decide)
  · exact colEdge natOf natOf t nd 550 8 9 (by decide)
  · exact colEdge natOf natOf t nd 550 8 13 (by decide)
  · exact colEdge natOf natOf t nd 1574 8 9 (by decide)
  · exact colEdge natOf natOf t nd 678 3 13 (by decide)
  · exact colEdge natOf natOf t nd 678 4 8 (by decide)
  · exact colEdge natOf natOf t nd 678 4 13 (by decide)
  · exact colEdge natOf natOf t nd 678 8 13 (by decide)
  · exact colEdge natOf natOf t nd 678 10 13 (by decide)
  · exact colEdge natOf natOf t nd 1126 4 9 (by decide)
  · exact colEdge natOf natOf t nd 1126 4 12 (by decide)
  · exact colEdge natOf natOf t nd 1126 9 12 (by decide)
  · exact colEdge natOf natOf t nd 1126 9 14 (by decide)
  · exact colEdge natOf natOf t nd 230 12 13 (by decide)
  · exact colEdge natOf natOf t nd 1174 3 5 (by decide)
  · exact colEdge natOf natOf t nd 1174 3 6 (by decide)
  · exact colEdge natOf natOf t nd 1174 3 8 (by decide)
  · exact colEdge natOf natOf t nd 1174 5 10 (by decide)
  · exact colEdge natOf natOf t nd 1174 5 14 (by decide)
  · exact colEdge natOf natOf t nd 1174 6 8 (by decide)
  · exact colEdge natOf natOf t nd 1174 6 12 (by decide)
  · exact colEdge natOf natOf t nd 1174 8 12 (by decide)
  · exact colEdge natOf natOf t nd 1174 10 12 (by decide)
  · intro yes
    exact oneCell t inside 585 1601 [14] (by decide +kernel) yes off1601
  · intro yes
    exact oneCell t inside 585 705 [10] (by decide +kernel) yes off705
  · intro yes
    exact oneCell t inside 585 609 [7] (by decide +kernel) yes off609
  · intro yes
    exact oneCell t inside 585 1632 [14, 7] (by decide +kernel) yes off1632
  · intro yes
    exact oneCell t inside 585 736 [10, 7] (by decide +kernel) yes off736
  · intro yes
    exact oneCell t inside 585 593 [5] (by decide +kernel) yes off593
  · intro yes
    exact oneCell t inside 585 1616 [5, 14] (by decide +kernel) yes off1616
  · intro yes
    exact oneCell t inside 585 720 [10, 5] (by decide +kernel) yes off720
  · intro yes
    exact oneCell t inside 585 581 [3] (by decide +kernel) yes off581
  · intro yes
    exact oneCell t inside 585 1604 [3, 14] (by decide +kernel) yes off1604
  · intro yes
    exact oneCell t inside 585 708 [10, 3] (by decide +kernel) yes off708
  · intro yes
    exact oneCell t inside 585 579 [1] (by decide +kernel) yes off579
  · intro yes
    exact oneCell t inside 596 593 [2] (by decide +kernel) yes off593
  · intro yes
    exact oneCell t inside 596 581 [4] (by decide +kernel) yes off581
  · intro yes
    exact oneCell t inside 596 613 [4, 7] (by decide +kernel) yes off613
  · intro yes
    exact oneCell t inside 596 533 [8] (by decide +kernel) yes off533
  · intro yes
    exact oneCell t inside 596 660 [8, 10] (by decide +kernel) yes off660
  · intro yes
    exact oneCell t inside 596 85 [12] (by decide +kernel) yes off85
  · intro yes
    exact oneCell t inside 596 1108 [12, 14] (by decide +kernel) yes off1108
  · intro yes
    exact oneCell t inside 596 594 [1, 2] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 598 579 [2, 4] (by decide +kernel) yes off579
  · intro yes
    exact oneCell t inside 598 594 [2] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 598 583 [4] (by decide +kernel) yes off583
  · intro yes
    exact oneCell t inside 598 535 [8] (by decide +kernel) yes off535
  · intro yes
    exact oneCell t inside 598 87 [12] (by decide +kernel) yes off87
  · intro yes
    exact oneCell t inside 610 609 [0] (by decide +kernel) yes off609
  · intro yes
    exact oneCell t inside 610 613 [0, 3] (by decide +kernel) yes off613
  · intro yes
    exact oneCell t inside 610 579 [6] (by decide +kernel) yes off579
  · intro yes
    exact oneCell t inside 610 547 [8] (by decide +kernel) yes off547
  · intro yes
    exact oneCell t inside 610 674 [8, 10] (by decide +kernel) yes off674
  · intro yes
    exact oneCell t inside 610 99 [12] (by decide +kernel) yes off99
  · intro yes
    exact oneCell t inside 610 1122 [12, 14] (by decide +kernel) yes off1122
  · intro yes
    exact oneCell t inside 610 594 [5, 6] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 610 678 [8, 10, 3] (by decide +kernel) yes off678
  · intro yes
    exact oneCell t inside 610 1126 [3, 12, 14] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 614 581 [0, 6] (by decide +kernel) yes off581
  · intro yes
    exact oneCell t inside 614 613 [0] (by decide +kernel) yes off613
  · intro yes
    exact oneCell t inside 614 594 [2, 5, 6] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 614 583 [6] (by decide +kernel) yes off583
  · intro yes
    exact oneCell t inside 614 550 [8] (by decide +kernel) yes off550
  · intro yes
    exact oneCell t inside 614 678 [8, 10] (by decide +kernel) yes off678
  · intro yes
    exact oneCell t inside 614 102 [12] (by decide +kernel) yes off102
  · intro yes
    exact oneCell t inside 614 1126 [12, 14] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 626 593 [0, 6] (by decide +kernel) yes off593
  · intro yes
    exact oneCell t inside 626 625 [0] (by decide +kernel) yes off625
  · intro yes
    exact oneCell t inside 626 594 [6] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 626 563 [8] (by decide +kernel) yes off563
  · intro yes
    exact oneCell t inside 626 115 [12] (by decide +kernel) yes off115
  · intro yes
    exact oneCell t inside 628 609 [2, 4] (by decide +kernel) yes off609
  · intro yes
    exact oneCell t inside 628 625 [2] (by decide +kernel) yes off625
  · intro yes
    exact oneCell t inside 628 581 [4, 6] (by decide +kernel) yes off581
  · intro yes
    exact oneCell t inside 628 613 [4] (by decide +kernel) yes off613
  · intro yes
    exact oneCell t inside 628 564 [8] (by decide +kernel) yes off564
  · intro yes
    exact oneCell t inside 628 692 [8, 10] (by decide +kernel) yes off692
  · intro yes
    exact oneCell t inside 628 116 [12] (by decide +kernel) yes off116
  · intro yes
    exact oneCell t inside 628 1140 [12, 14] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 630 594 [2, 6] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 630 566 [8] (by decide +kernel) yes off566
  · intro yes
    exact oneCell t inside 630 118 [12] (by decide +kernel) yes off118
  · intro yes
    exact oneCell t inside 658 720 [0] (by decide +kernel) yes off720
  · intro yes
    exact oneCell t inside 658 533 [0, 9, 3] (by decide +kernel) yes off533
  · intro yes
    exact oneCell t inside 658 706 [4] (by decide +kernel) yes off706
  · intro yes
    exact oneCell t inside 658 547 [9, 4, 7] (by decide +kernel) yes off547
  · intro yes
    exact oneCell t inside 658 1170 [12, 14] (by decide +kernel) yes off1170
  · intro yes
    exact oneCell t inside 658 594 [9] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 658 1202 [12, 14, 7] (by decide +kernel) yes off1202
  · intro yes
    exact oneCell t inside 658 1174 [3, 12, 14] (by decide +kernel) yes off1174
  · intro yes
    exact oneCell t inside 662 705 [0, 2, 4] (by decide +kernel) yes off705
  · intro yes
    exact oneCell t inside 662 581 [0, 9, 4] (by decide +kernel) yes off581
  · intro yes
    exact oneCell t inside 662 660 [0] (by decide +kernel) yes off660
  · intro yes
    exact oneCell t inside 662 579 [9, 2, 4] (by decide +kernel) yes off579
  · intro yes
    exact oneCell t inside 662 594 [9, 2] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 662 583 [9, 4] (by decide +kernel) yes off583
  · intro yes
    exact oneCell t inside 662 710 [4] (by decide +kernel) yes off710
  · intro yes
    exact oneCell t inside 662 678 [4, 7] (by decide +kernel) yes off678
  · intro yes
    exact oneCell t inside 662 535 [9] (by decide +kernel) yes off535
  · intro yes
    exact oneCell t inside 662 1174 [12, 14] (by decide +kernel) yes off1174
  · intro yes
    exact oneCell t inside 662 214 [12] (by decide +kernel) yes off214
  · intro yes
    exact oneCell t inside 690 705 [0, 4, 6] (by decide +kernel) yes off705
  · intro yes
    exact oneCell t inside 690 720 [0, 6] (by decide +kernel) yes off720
  · intro yes
    exact oneCell t inside 690 752 [0] (by decide +kernel) yes off752
  · intro yes
    exact oneCell t inside 690 740 [0, 3, 4] (by decide +kernel) yes off740
  · intro yes
    exact oneCell t inside 690 692 [0, 3] (by decide +kernel) yes off692
  · intro yes
    exact oneCell t inside 690 674 [4] (by decide +kernel) yes off674
  · intro yes
    exact oneCell t inside 690 1170 [12, 6, 14] (by decide +kernel) yes off1170
  · intro yes
    exact oneCell t inside 690 594 [9, 6] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 690 563 [9] (by decide +kernel) yes off563
  · intro yes
    exact oneCell t inside 690 1202 [12, 14] (by decide +kernel) yes off1202
  · intro yes
    exact oneCell t inside 690 242 [12] (by decide +kernel) yes off242
  · intro yes
    exact oneCell t inside 694 740 [0, 4] (by decide +kernel) yes off740
  · intro yes
    exact oneCell t inside 694 692 [0] (by decide +kernel) yes off692
  · intro yes
    exact oneCell t inside 694 594 [9, 2, 6] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 694 678 [4] (by decide +kernel) yes off678
  · intro yes
    exact oneCell t inside 694 566 [9] (by decide +kernel) yes off566
  · intro yes
    exact oneCell t inside 694 246 [12] (by decide +kernel) yes off246
  · intro yes
    exact oneCell t inside 722 609 [0, 9, 4, 7] (by decide +kernel) yes off609
  · intro yes
    exact oneCell t inside 722 593 [0, 9] (by decide +kernel) yes off593
  · intro yes
    exact oneCell t inside 722 720 [0] (by decide +kernel) yes off720
  · intro yes
    exact oneCell t inside 722 581 [0, 9, 3, 4] (by decide +kernel) yes off581
  · intro yes
    exact oneCell t inside 722 740 [0, 3, 4, 7] (by decide +kernel) yes off740
  · intro yes
    exact oneCell t inside 722 692 [0, 8, 3, 7] (by decide +kernel) yes off692
  · intro yes
    exact oneCell t inside 722 579 [9, 4] (by decide +kernel) yes off579
  · intro yes
    exact oneCell t inside 722 706 [4] (by decide +kernel) yes off706
  · intro yes
    exact oneCell t inside 722 594 [9] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 722 210 [12] (by decide +kernel) yes off210
  · intro yes
    exact oneCell t inside 724 720 [2] (by decide +kernel) yes off720
  · intro yes
    exact oneCell t inside 724 581 [9, 4] (by decide +kernel) yes off581
  · intro yes
    exact oneCell t inside 724 708 [4] (by decide +kernel) yes off708
  · intro yes
    exact oneCell t inside 724 740 [4, 7] (by decide +kernel) yes off740
  · intro yes
    exact oneCell t inside 724 660 [8] (by decide +kernel) yes off660
  · intro yes
    exact oneCell t inside 724 212 [12] (by decide +kernel) yes off212
  · intro yes
    exact oneCell t inside 724 1236 [12, 14] (by decide +kernel) yes off1236
  · intro yes
    exact oneCell t inside 724 692 [8, 7] (by decide +kernel) yes off692
  · intro yes
    exact oneCell t inside 724 594 [1, 2, 9] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 726 579 [9, 2, 4] (by decide +kernel) yes off579
  · intro yes
    exact oneCell t inside 726 594 [9, 2] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 738 736 [0] (by decide +kernel) yes off736
  · intro yes
    exact oneCell t inside 738 740 [0, 3] (by decide +kernel) yes off740
  · intro yes
    exact oneCell t inside 738 706 [6] (by decide +kernel) yes off706
  · intro yes
    exact oneCell t inside 738 674 [8] (by decide +kernel) yes off674
  · intro yes
    exact oneCell t inside 738 226 [12] (by decide +kernel) yes off226
  · intro yes
    exact oneCell t inside 738 1250 [12, 14] (by decide +kernel) yes off1250
  · intro yes
    exact oneCell t inside 738 594 [9, 5, 6] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 738 678 [8, 3] (by decide +kernel) yes off678
  · intro yes
    exact oneCell t inside 742 740 [0] (by decide +kernel) yes off740
  · intro yes
    exact oneCell t inside 742 678 [8] (by decide +kernel) yes off678
  · intro yes
    exact oneCell t inside 742 230 [12] (by decide +kernel) yes off230
  · intro yes
    exact oneCell t inside 754 594 [9, 6] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 754 1202 [8, 12, 14] (by decide +kernel) yes off1202
  · intro yes
    exact oneCell t inside 756 740 [4] (by decide +kernel) yes off740
  · intro yes
    exact oneCell t inside 756 692 [8] (by decide +kernel) yes off692
  · intro yes
    exact oneCell t inside 756 244 [12] (by decide +kernel) yes off244
  · intro yes
    exact oneCell t inside 1106 1616 [0] (by decide +kernel) yes off1616
  · intro yes
    exact oneCell t inside 1106 1108 [0, 3] (by decide +kernel) yes off1108
  · intro yes
    exact oneCell t inside 1106 1602 [4] (by decide +kernel) yes off1602
  · intro yes
    exact oneCell t inside 1106 99 [4, 13, 7] (by decide +kernel) yes off99
  · intro yes
    exact oneCell t inside 1106 1170 [8, 10] (by decide +kernel) yes off1170
  · intro yes
    exact oneCell t inside 1106 594 [13] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 1106 1202 [8, 10, 7] (by decide +kernel) yes off1202
  · intro yes
    exact oneCell t inside 1106 1126 [3, 4, 7] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1106 1174 [8, 10, 3] (by decide +kernel) yes off1174
  · intro yes
    exact oneCell t inside 1110 1601 [0, 2, 4] (by decide +kernel) yes off1601
  · intro yes
    exact oneCell t inside 1110 581 [0, 4, 13] (by decide +kernel) yes off581
  · intro yes
    exact oneCell t inside 1110 1108 [0] (by decide +kernel) yes off1108
  · intro yes
    exact oneCell t inside 1110 1140 [0, 7] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 1110 579 [2, 4, 13] (by decide +kernel) yes off579
  · intro yes
    exact oneCell t inside 1110 1602 [2, 4] (by decide +kernel) yes off1602
  · intro yes
    exact oneCell t inside 1110 1554 [8, 2] (by decide +kernel) yes off1554
  · intro yes
    exact oneCell t inside 1110 594 [2, 13] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 1110 1606 [4] (by decide +kernel) yes off1606
  · intro yes
    exact oneCell t inside 1110 1126 [4, 7] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1110 1558 [8] (by decide +kernel) yes off1558
  · intro yes
    exact oneCell t inside 1110 1174 [8, 10] (by decide +kernel) yes off1174
  · intro yes
    exact oneCell t inside 1110 87 [13] (by decide +kernel) yes off87
  · intro yes
    exact oneCell t inside 1138 1601 [0, 4, 6] (by decide +kernel) yes off1601
  · intro yes
    exact oneCell t inside 1138 1616 [0, 6] (by decide +kernel) yes off1616
  · intro yes
    exact oneCell t inside 1138 625 [0, 13] (by decide +kernel) yes off625
  · intro yes
    exact oneCell t inside 1138 1648 [0] (by decide +kernel) yes off1648
  · intro yes
    exact oneCell t inside 1138 1636 [0, 3, 4] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1138 1140 [0, 3] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 1138 1122 [4] (by decide +kernel) yes off1122
  · intro yes
    exact oneCell t inside 1138 1170 [8, 10, 6] (by decide +kernel) yes off1170
  · intro yes
    exact oneCell t inside 1138 594 [13, 6] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 1138 1586 [8] (by decide +kernel) yes off1586
  · intro yes
    exact oneCell t inside 1138 1202 [8, 10] (by decide +kernel) yes off1202
  · intro yes
    exact oneCell t inside 1138 115 [13] (by decide +kernel) yes off115
  · intro yes
    exact oneCell t inside 1142 1636 [0, 4] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1142 1140 [0] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 1142 1122 [2, 4] (by decide +kernel) yes off1122
  · intro yes
    exact oneCell t inside 1142 594 [2, 13, 6] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 1142 1126 [4] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1142 1590 [8] (by decide +kernel) yes off1590
  · intro yes
    exact oneCell t inside 1142 118 [13] (by decide +kernel) yes off118
  · intro yes
    exact oneCell t inside 1206 660 [0, 13, 6] (by decide +kernel) yes off660
  · intro yes
    exact oneCell t inside 1206 1684 [0, 6] (by decide +kernel) yes off1684
  · intro yes
    exact oneCell t inside 1206 1108 [0, 9, 6] (by decide +kernel) yes off1108
  · intro yes
    exact oneCell t inside 1206 564 [0, 9, 13] (by decide +kernel) yes off564
  · intro yes
    exact oneCell t inside 1206 692 [0, 13] (by decide +kernel) yes off692
  · intro yes
    exact oneCell t inside 1206 1140 [0, 9] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 1206 674 [2, 4, 13] (by decide +kernel) yes off674
  · intro yes
    exact oneCell t inside 1206 1698 [2, 4] (by decide +kernel) yes off1698
  · intro yes
    exact oneCell t inside 1206 1202 [2] (by decide +kernel) yes off1202
  · intro yes
    exact oneCell t inside 1206 550 [9, 4, 13] (by decide +kernel) yes off550
  · intro yes
    exact oneCell t inside 1206 678 [4, 13] (by decide +kernel) yes off678
  · intro yes
    exact oneCell t inside 1206 1126 [9, 4] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1206 1174 [6] (by decide +kernel) yes off1174
  · intro yes
    exact oneCell t inside 1206 1590 [9] (by decide +kernel) yes off1590
  · intro yes
    exact oneCell t inside 1206 246 [13] (by decide +kernel) yes off246
  · intro yes
    exact oneCell t inside 1234 1601 [0, 9, 4] (by decide +kernel) yes off1601
  · intro yes
    exact oneCell t inside 1234 1752 [0] (by decide +kernel) yes off1752
  · intro yes
    exact oneCell t inside 1234 1108 [0, 9, 3] (by decide +kernel) yes off1108
  · intro yes
    exact oneCell t inside 1234 1236 [0, 3] (by decide +kernel) yes off1236
  · intro yes
    exact oneCell t inside 1234 1731 [4] (by decide +kernel) yes off1731
  · intro yes
    exact oneCell t inside 1234 1122 [9, 4, 7] (by decide +kernel) yes off1122
  · intro yes
    exact oneCell t inside 1234 1250 [4, 7] (by decide +kernel) yes off1250
  · intro yes
    exact oneCell t inside 1234 1170 [8] (by decide +kernel) yes off1170
  · intro yes
    exact oneCell t inside 1234 594 [9, 13] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 1234 210 [13] (by decide +kernel) yes off210
  · intro yes
    exact oneCell t inside 1234 1202 [8, 7] (by decide +kernel) yes off1202
  · intro yes
    exact oneCell t inside 1234 1174 [8, 3] (by decide +kernel) yes off1174
  · intro yes
    exact oneCell t inside 1238 1601 [0, 9, 2, 4] (by decide +kernel) yes off1601
  · intro yes
    exact oneCell t inside 1238 581 [0, 9, 4, 13] (by decide +kernel) yes off581
  · intro yes
    exact oneCell t inside 1238 1108 [0, 9] (by decide +kernel) yes off1108
  · intro yes
    exact oneCell t inside 1238 1236 [0] (by decide +kernel) yes off1236
  · intro yes
    exact oneCell t inside 1238 1250 [2, 4, 7] (by decide +kernel) yes off1250
  · intro yes
    exact oneCell t inside 1238 1170 [8, 2] (by decide +kernel) yes off1170
  · intro yes
    exact oneCell t inside 1238 594 [9, 2, 13] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 1238 1202 [8, 2, 7] (by decide +kernel) yes off1202
  · intro yes
    exact oneCell t inside 1238 1734 [4] (by decide +kernel) yes off1734
  · intro yes
    exact oneCell t inside 1238 1174 [8] (by decide +kernel) yes off1174
  · intro yes
    exact oneCell t inside 1238 214 [13] (by decide +kernel) yes off214
  · intro yes
    exact oneCell t inside 1254 613 [0, 9, 13] (by decide +kernel) yes off613
  · intro yes
    exact oneCell t inside 1254 1636 [0, 9] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1254 740 [0, 13] (by decide +kernel) yes off740
  · intro yes
    exact oneCell t inside 1254 674 [8, 2, 13] (by decide +kernel) yes off674
  · intro yes
    exact oneCell t inside 1254 1698 [8, 2] (by decide +kernel) yes off1698
  · intro yes
    exact oneCell t inside 1254 1122 [9, 2] (by decide +kernel) yes off1122
  · intro yes
    exact oneCell t inside 1254 1250 [2] (by decide +kernel) yes off1250
  · intro yes
    exact oneCell t inside 1254 1734 [6] (by decide +kernel) yes off1734
  · intro yes
    exact oneCell t inside 1254 678 [8, 13] (by decide +kernel) yes off678
  · intro yes
    exact oneCell t inside 1254 1126 [9] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1254 230 [13] (by decide +kernel) yes off230
  · intro yes
    exact oneCell t inside 1254 1174 [8, 5, 6] (by decide +kernel) yes off1174
  · intro yes
    exact oneCell t inside 1266 1601 [0, 9, 4, 6] (by decide +kernel) yes off1601
  · intro yes
    exact oneCell t inside 1266 609 [0, 9, 4, 13] (by decide +kernel) yes off609
  · intro yes
    exact oneCell t inside 1266 1776 [0] (by decide +kernel) yes off1776
  · intro yes
    exact oneCell t inside 1266 1236 [0, 3, 6] (by decide +kernel) yes off1236
  · intro yes
    exact oneCell t inside 1266 99 [9, 4, 13] (by decide +kernel) yes off99
  · intro yes
    exact oneCell t inside 1266 1122 [9, 4] (by decide +kernel) yes off1122
  · intro yes
    exact oneCell t inside 1266 226 [4, 13] (by decide +kernel) yes off226
  · intro yes
    exact oneCell t inside 1266 1250 [4] (by decide +kernel) yes off1250
  · intro yes
    exact oneCell t inside 1266 1170 [8, 6] (by decide +kernel) yes off1170
  · intro yes
    exact oneCell t inside 1266 594 [9, 13, 6] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 1266 1202 [8] (by decide +kernel) yes off1202
  · intro yes
    exact oneCell t inside 1266 242 [13] (by decide +kernel) yes off242
  · intro yes
    exact oneCell t inside 1266 1174 [8, 3, 6] (by decide +kernel) yes off1174
  · intro yes
    exact oneCell t inside 1268 1776 [2] (by decide +kernel) yes off1776
  · intro yes
    exact oneCell t inside 1268 613 [9, 4, 13] (by decide +kernel) yes off613
  · intro yes
    exact oneCell t inside 1268 1636 [9, 4] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1268 740 [4, 13] (by decide +kernel) yes off740
  · intro yes
    exact oneCell t inside 1268 660 [8, 13, 6] (by decide +kernel) yes off660
  · intro yes
    exact oneCell t inside 1268 1684 [8, 6] (by decide +kernel) yes off1684
  · intro yes
    exact oneCell t inside 1268 1108 [9, 6] (by decide +kernel) yes off1108
  · intro yes
    exact oneCell t inside 1268 1236 [6] (by decide +kernel) yes off1236
  · intro yes
    exact oneCell t inside 1268 692 [8, 13] (by decide +kernel) yes off692
  · intro yes
    exact oneCell t inside 1268 1140 [9] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 1268 244 [13] (by decide +kernel) yes off244
  · intro yes
    exact oneCell t inside 1268 1202 [8, 1, 2] (by decide +kernel) yes off1202
  · intro yes
    exact oneCell t inside 1618 609 [0, 4, 13, 7] (by decide +kernel) yes off609
  · intro yes
    exact oneCell t inside 1618 593 [0, 13] (by decide +kernel) yes off593
  · intro yes
    exact oneCell t inside 1618 1616 [0] (by decide +kernel) yes off1616
  · intro yes
    exact oneCell t inside 1618 581 [0, 3, 4, 13] (by decide +kernel) yes off581
  · intro yes
    exact oneCell t inside 1618 1636 [0, 3, 4, 7] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1618 1140 [0, 3, 12, 7] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 1618 579 [4, 13] (by decide +kernel) yes off579
  · intro yes
    exact oneCell t inside 1618 1602 [4] (by decide +kernel) yes off1602
  · intro yes
    exact oneCell t inside 1618 1554 [8] (by decide +kernel) yes off1554
  · intro yes
    exact oneCell t inside 1618 594 [13] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 1618 1586 [8, 7] (by decide +kernel) yes off1586
  · intro yes
    exact oneCell t inside 1620 1601 [2, 4] (by decide +kernel) yes off1601
  · intro yes
    exact oneCell t inside 1620 1616 [2] (by decide +kernel) yes off1616
  · intro yes
    exact oneCell t inside 1620 581 [4, 13] (by decide +kernel) yes off581
  · intro yes
    exact oneCell t inside 1620 1604 [4] (by decide +kernel) yes off1604
  · intro yes
    exact oneCell t inside 1620 1636 [4, 7] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1620 1556 [8] (by decide +kernel) yes off1556
  · intro yes
    exact oneCell t inside 1620 1684 [8, 10] (by decide +kernel) yes off1684
  · intro yes
    exact oneCell t inside 1620 1108 [12] (by decide +kernel) yes off1108
  · intro yes
    exact oneCell t inside 1620 1140 [12, 7] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 1620 594 [1, 2, 13] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 1622 594 [2, 13] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 1622 583 [4, 13] (by decide +kernel) yes off583
  · intro yes
    exact oneCell t inside 1634 1601 [0, 6] (by decide +kernel) yes off1601
  · intro yes
    exact oneCell t inside 1634 609 [0, 13] (by decide +kernel) yes off609
  · intro yes
    exact oneCell t inside 1634 1632 [0] (by decide +kernel) yes off1632
  · intro yes
    exact oneCell t inside 1634 1636 [0, 3] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1634 1602 [6] (by decide +kernel) yes off1602
  · intro yes
    exact oneCell t inside 1634 1570 [8] (by decide +kernel) yes off1570
  · intro yes
    exact oneCell t inside 1634 1698 [8, 10] (by decide +kernel) yes off1698
  · intro yes
    exact oneCell t inside 1634 1122 [12] (by decide +kernel) yes off1122
  · intro yes
    exact oneCell t inside 1634 594 [13, 5, 6] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 1634 1126 [3, 12] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1638 1636 [0] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1638 1574 [8] (by decide +kernel) yes off1574
  · intro yes
    exact oneCell t inside 1638 1126 [12] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1650 594 [13, 6] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 1652 1636 [4] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1652 1588 [8] (by decide +kernel) yes off1588
  · intro yes
    exact oneCell t inside 1652 1140 [12] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 1682 705 [0, 4, 13] (by decide +kernel) yes off705
  · intro yes
    exact oneCell t inside 1682 1752 [0] (by decide +kernel) yes off1752
  · intro yes
    exact oneCell t inside 1682 660 [0, 3, 13] (by decide +kernel) yes off660
  · intro yes
    exact oneCell t inside 1682 1684 [0, 3] (by decide +kernel) yes off1684
  · intro yes
    exact oneCell t inside 1682 1731 [4] (by decide +kernel) yes off1731
  · intro yes
    exact oneCell t inside 1682 1698 [4, 7] (by decide +kernel) yes off1698
  · intro yes
    exact oneCell t inside 1682 1554 [9] (by decide +kernel) yes off1554
  · intro yes
    exact oneCell t inside 1682 1170 [12] (by decide +kernel) yes off1170
  · intro yes
    exact oneCell t inside 1682 594 [9, 13] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 1682 1202 [12, 7] (by decide +kernel) yes off1202
  · intro yes
    exact oneCell t inside 1682 1174 [3, 12] (by decide +kernel) yes off1174
  · intro yes
    exact oneCell t inside 1686 705 [0, 2, 4, 13] (by decide +kernel) yes off705
  · intro yes
    exact oneCell t inside 1686 581 [0, 9, 4, 13] (by decide +kernel) yes off581
  · intro yes
    exact oneCell t inside 1686 660 [0, 13] (by decide +kernel) yes off660
  · intro yes
    exact oneCell t inside 1686 1684 [0] (by decide +kernel) yes off1684
  · intro yes
    exact oneCell t inside 1686 1698 [2, 4, 7] (by decide +kernel) yes off1698
  · intro yes
    exact oneCell t inside 1686 1170 [2, 12] (by decide +kernel) yes off1170
  · intro yes
    exact oneCell t inside 1686 594 [9, 2, 13] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 1686 1202 [2, 12, 7] (by decide +kernel) yes off1202
  · intro yes
    exact oneCell t inside 1686 1734 [4] (by decide +kernel) yes off1734
  · intro yes
    exact oneCell t inside 1686 1558 [9] (by decide +kernel) yes off1558
  · intro yes
    exact oneCell t inside 1686 1174 [12] (by decide +kernel) yes off1174
  · intro yes
    exact oneCell t inside 1702 1604 [0, 9, 6] (by decide +kernel) yes off1604
  · intro yes
    exact oneCell t inside 1702 708 [0, 13, 6] (by decide +kernel) yes off708
  · intro yes
    exact oneCell t inside 1702 613 [0, 9, 13] (by decide +kernel) yes off613
  · intro yes
    exact oneCell t inside 1702 1636 [0, 9] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1702 740 [0, 13] (by decide +kernel) yes off740
  · intro yes
    exact oneCell t inside 1702 674 [2, 13] (by decide +kernel) yes off674
  · intro yes
    exact oneCell t inside 1702 1698 [2] (by decide +kernel) yes off1698
  · intro yes
    exact oneCell t inside 1702 1122 [9, 2, 12] (by decide +kernel) yes off1122
  · intro yes
    exact oneCell t inside 1702 1250 [2, 12] (by decide +kernel) yes off1250
  · intro yes
    exact oneCell t inside 1702 1734 [6] (by decide +kernel) yes off1734
  · intro yes
    exact oneCell t inside 1702 550 [9, 13] (by decide +kernel) yes off550
  · intro yes
    exact oneCell t inside 1702 1574 [9] (by decide +kernel) yes off1574
  · intro yes
    exact oneCell t inside 1702 678 [13] (by decide +kernel) yes off678
  · intro yes
    exact oneCell t inside 1702 1126 [9, 12] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1702 1174 [12, 5, 6] (by decide +kernel) yes off1174
  · intro yes
    exact oneCell t inside 1714 705 [0, 4, 13, 6] (by decide +kernel) yes off705
  · intro yes
    exact oneCell t inside 1714 609 [0, 9, 4, 13] (by decide +kernel) yes off609
  · intro yes
    exact oneCell t inside 1714 1776 [0] (by decide +kernel) yes off1776
  · intro yes
    exact oneCell t inside 1714 1684 [0, 3, 6] (by decide +kernel) yes off1684
  · intro yes
    exact oneCell t inside 1714 674 [4, 13] (by decide +kernel) yes off674
  · intro yes
    exact oneCell t inside 1714 1698 [4] (by decide +kernel) yes off1698
  · intro yes
    exact oneCell t inside 1714 1554 [9, 6] (by decide +kernel) yes off1554
  · intro yes
    exact oneCell t inside 1714 1170 [12, 6] (by decide +kernel) yes off1170
  · intro yes
    exact oneCell t inside 1714 594 [9, 13, 6] (by decide +kernel) yes off594
  · intro yes
    exact oneCell t inside 1714 1586 [9] (by decide +kernel) yes off1586
  · intro yes
    exact oneCell t inside 1714 1202 [12] (by decide +kernel) yes off1202
  · intro yes
    exact oneCell t inside 1714 1174 [3, 12, 6] (by decide +kernel) yes off1174
  · intro yes
    exact oneCell t inside 1716 1632 [9, 2, 4] (by decide +kernel) yes off1632
  · intro yes
    exact oneCell t inside 1716 736 [2, 4, 13] (by decide +kernel) yes off736
  · intro yes
    exact oneCell t inside 1716 1776 [2] (by decide +kernel) yes off1776
  · intro yes
    exact oneCell t inside 1716 613 [9, 4, 13] (by decide +kernel) yes off613
  · intro yes
    exact oneCell t inside 1716 1636 [9, 4] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1716 740 [4, 13] (by decide +kernel) yes off740
  · intro yes
    exact oneCell t inside 1716 660 [13, 6] (by decide +kernel) yes off660
  · intro yes
    exact oneCell t inside 1716 1684 [6] (by decide +kernel) yes off1684
  · intro yes
    exact oneCell t inside 1716 1108 [9, 12, 6] (by decide +kernel) yes off1108
  · intro yes
    exact oneCell t inside 1716 1236 [12, 6] (by decide +kernel) yes off1236
  · intro yes
    exact oneCell t inside 1716 564 [9, 13] (by decide +kernel) yes off564
  · intro yes
    exact oneCell t inside 1716 1588 [9] (by decide +kernel) yes off1588
  · intro yes
    exact oneCell t inside 1716 692 [13] (by decide +kernel) yes off692
  · intro yes
    exact oneCell t inside 1716 1140 [9, 12] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 1716 1202 [1, 2, 12] (by decide +kernel) yes off1202
  · intro yes
    exact oneCell t inside 1748 1752 [2] (by decide +kernel) yes off1752
  · intro yes
    exact oneCell t inside 1748 1732 [4] (by decide +kernel) yes off1732
  · intro yes
    exact oneCell t inside 1748 1684 [8] (by decide +kernel) yes off1684
  · intro yes
    exact oneCell t inside 1748 1236 [12] (by decide +kernel) yes off1236
  · intro yes
    exact oneCell t inside 1762 1760 [0] (by decide +kernel) yes off1760
  · intro yes
    exact oneCell t inside 1762 1731 [6] (by decide +kernel) yes off1731
  · intro yes
    exact oneCell t inside 1762 1698 [8] (by decide +kernel) yes off1698
  · intro yes
    exact oneCell t inside 1762 1250 [12] (by decide +kernel) yes off1250
  · intro yes
    exact oneCell t inside 1764 1632 [9, 2] (by decide +kernel) yes off1632
  · intro yes
    exact oneCell t inside 1764 736 [2, 13] (by decide +kernel) yes off736
  · intro yes
    exact oneCell t inside 1764 1760 [2] (by decide +kernel) yes off1760
  · intro yes
    exact oneCell t inside 1764 1604 [9, 6] (by decide +kernel) yes off1604
  · intro yes
    exact oneCell t inside 1764 708 [13, 6] (by decide +kernel) yes off708
  · intro yes
    exact oneCell t inside 1764 1732 [6] (by decide +kernel) yes off1732
  · intro yes
    exact oneCell t inside 1764 613 [9, 13] (by decide +kernel) yes off613
  · intro yes
    exact oneCell t inside 1764 1636 [9] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1764 740 [13] (by decide +kernel) yes off740
  · intro yes
    exact oneCell t inside 1764 1684 [8, 5, 6] (by decide +kernel) yes off1684
  · intro yes
    exact oneCell t inside 1764 1236 [12, 5, 6] (by decide +kernel) yes off1236
  · intro yes
    exact oneCell t inside 1764 1698 [8, 1, 2] (by decide +kernel) yes off1698
  · intro yes
    exact oneCell t inside 1764 1250 [1, 2, 12] (by decide +kernel) yes off1250
end Choice805.Orbit
