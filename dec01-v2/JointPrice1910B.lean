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
def usedChart : S := board 1910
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
def atoms : List Atom := [(1,true),(1,false),(2,true),(2,false),(4,true),(4,false),(5,true),(5,false),(6,true),(7,false),(8,true),(8,false),(9,true),(10,true),(10,false),(11,false)]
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
private def lbl : Fin 16 → Atom := ![(1,true),(1,false),(2,true),(2,false),(4,true),(4,false),(5,true),(5,false),(6,true),(7,false),(8,true),(8,false),(9,true),(10,true),(10,false),(11,false)]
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

private def rowsU : List S := (([1, 2, 4, 5, 6, 8, 9, 10] : List V).sublists).map List.toFinset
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
private theorem finiteOr4 (a : Fin 4 → Bool) (i : Fin 4) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr hi)))
private theorem finiteOr5 (a : Fin 5 → Bool) (i : Fin 5) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr hi))))
private theorem finiteOr15 (a : Fin 15 → Bool) (i : Fin 15) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true ∨ a 13=true ∨ a 14=true := by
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
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))))))))))))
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
private theorem finiteOr22 (a : Fin 22 → Bool) (i : Fin 22) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true ∨ a 13=true ∨ a 14=true ∨ a 15=true ∨ a 16=true ∨ a 17=true ∨ a 18=true ∨ a 19=true ∨ a 20=true ∨ a 21=true := by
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
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi)))))))))))))))))))))
private def g0 : Fin 5 → Nat := ![1110, 1138, 1142, 1618, 1874]
private def cover0 : M := (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .and (.leaf 8) (.leaf 10)))) (.node .and (.node .and (.leaf 2) (.leaf 5)) (.node .and (.leaf 8) (.leaf 9))))
private theorem cert0 : checkedCover cover0 g0=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g1 : Fin 5 → Nat := ![806, 820, 822, 868, 1892]
private def cover1 : M := (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .and (.leaf 8) (.leaf 10)))) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 6) (.leaf 10))))
private theorem cert1 : checkedCover cover1 g1=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g2 : Fin 4 → Nat := ![1378, 1382, 1826, 1842]
private def cover2 : M := (.node .or (.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4)))) (.node .and (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 2) (.leaf 8))) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 4) (.leaf 10)))))
private theorem cert2 : checkedCover cover2 g2=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g3 : Fin 4 → Nat := ![1364, 1396, 1812, 1814]
private def cover3 : M := (.node .or (.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5)))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 1) (.leaf 10))) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 5) (.leaf 8)))))
private theorem cert3 : checkedCover cover3 g3=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g4 : Fin 15 → Nat := ![596, 598, 610, 614, 626, 852, 854, 866, 882, 1364, 1396, 1634, 1638, 1842, 1890]
private def cover4 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 8) (.leaf 2))) (.node .or (.node .and (.leaf 10) (.leaf 4)) (.leaf 5))) (.node .or (.node .and (.leaf 9) (.leaf 2)) (.node .and (.leaf 10) (.leaf 1)))))
private theorem cert4 : checkedCover cover4 g4=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g5 : Fin 15 → Nat := ![596, 598, 610, 614, 628, 852, 854, 1396, 1620, 1634, 1638, 1652, 1826, 1842, 1876]
private def cover5 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 10) (.leaf 1))) (.node .or (.node .and (.leaf 8) (.leaf 5)) (.leaf 4))) (.node .or (.node .and (.leaf 6) (.leaf 1)) (.node .and (.leaf 8) (.leaf 2)))))
private theorem cert5 : checkedCover cover5 g5=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g6 : Fin 15 → Nat := ![596, 598, 610, 626, 628, 852, 854, 866, 882, 1378, 1382, 1620, 1652, 1814, 1876]
private def cover6 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 8) (.leaf 5))) (.node .or (.node .and (.leaf 10) (.leaf 1)) (.leaf 2))) (.node .or (.node .and (.leaf 9) (.leaf 5)) (.node .and (.leaf 10) (.leaf 4)))))
private theorem cert6 : checkedCover cover6 g6=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g7 : Fin 15 → Nat := ![596, 610, 614, 626, 628, 866, 882, 1382, 1620, 1634, 1638, 1652, 1812, 1814, 1890]
private def cover7 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 10) (.leaf 4))) (.node .or (.node .and (.leaf 8) (.leaf 2)) (.leaf 1))) (.node .or (.node .and (.leaf 6) (.leaf 4)) (.node .and (.leaf 8) (.leaf 5)))))
private theorem cert7 : checkedCover cover7 g7=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g8 : Fin 22 → Nat := ![596, 598, 610, 614, 626, 628, 630, 852, 854, 866, 882, 1302, 1318, 1334, 1364, 1396, 1620, 1634, 1638, 1652, 1826, 1842]
private def cover8 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .or (.node .and (.leaf 8) (.leaf 5)) (.node .and (.leaf 10) (.leaf 4))) (.node .or (.node .and (.node .and (.leaf 10) (.leaf 6)) (.leaf 1)) (.node .and (.node .and (.leaf 9) (.leaf 8)) (.leaf 2)))))
private theorem cert8 : checkedCover cover8 g8=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g9 : Fin 22 → Nat := ![596, 598, 610, 614, 626, 628, 630, 852, 854, 866, 882, 1330, 1332, 1334, 1378, 1382, 1620, 1634, 1638, 1652, 1812, 1814]
private def cover9 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .or (.node .and (.leaf 8) (.leaf 2)) (.node .and (.leaf 10) (.leaf 1))) (.node .or (.node .and (.node .and (.leaf 10) (.leaf 6)) (.leaf 4)) (.node .and (.node .and (.leaf 9) (.leaf 8)) (.leaf 5)))))
private theorem cert9 : checkedCover cover9 g9=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g10 : Fin 19 → Nat := ![596, 598, 628, 852, 854, 868, 884, 1138, 1142, 1396, 1618, 1620, 1622, 1652, 1826, 1842, 1844, 1876, 1892]
private def cover10 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 10) (.leaf 8))) (.node .or (.node .and (.leaf 8) (.leaf 2)) (.leaf 6))) (.node .or (.leaf 5) (.leaf 4))) (.leaf 1)))
private theorem cert10 : checkedCover cover10 g10=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g11 : Fin 19 → Nat := ![610, 614, 626, 820, 822, 866, 868, 870, 882, 1364, 1394, 1396, 1618, 1634, 1638, 1650, 1842, 1874, 1890]
private def cover11 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .and (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 8) (.leaf 10))) (.node .or (.node .and (.leaf 10) (.leaf 1)) (.leaf 9))) (.node .or (.leaf 4) (.leaf 5))) (.leaf 2)))
private theorem cert11 : checkedCover cover11 g11=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g12 : Fin 19 → Nat := ![610, 614, 626, 866, 868, 870, 882, 1110, 1142, 1382, 1618, 1634, 1638, 1650, 1812, 1814, 1830, 1890, 1892]
private def cover12 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 10) (.leaf 8))) (.node .or (.node .and (.leaf 8) (.leaf 5)) (.leaf 6))) (.node .or (.leaf 2) (.leaf 1))) (.leaf 4)))
private theorem cert12 : checkedCover cover12 g12=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g13 : Fin 19 → Nat := ![596, 598, 628, 806, 822, 852, 854, 868, 884, 1366, 1378, 1382, 1618, 1620, 1622, 1652, 1814, 1874, 1876]
private def cover13 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .and (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 8) (.leaf 10))) (.node .or (.node .and (.leaf 10) (.leaf 4)) (.leaf 9))) (.node .or (.leaf 1) (.leaf 2))) (.leaf 5)))
private theorem cert13 : checkedCover cover13 g13=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem sat (a : Nat → Bool) (r c : Mask → Fin 16 → Bool) (edge : Fin 16 → Fin 16 → Bool)
    (v0 : a 585=true)
    (v1 : a 1110=true ∨ a 1138=true ∨ a 1142=true ∨ a 1618=true ∨ a 1874=true)
    (v2 : a 806=true ∨ a 820=true ∨ a 822=true ∨ a 868=true ∨ a 1892=true)
    (v3 : a 1378=true ∨ a 1382=true ∨ a 1826=true ∨ a 1842=true)
    (v4 : a 1364=true ∨ a 1396=true ∨ a 1812=true ∨ a 1814=true)
    (v5 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 852=true ∨ a 854=true ∨ a 866=true ∨ a 882=true ∨ a 1364=true ∨ a 1396=true ∨ a 1634=true ∨ a 1638=true ∨ a 1842=true ∨ a 1890=true)
    (v6 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 628=true ∨ a 852=true ∨ a 854=true ∨ a 1396=true ∨ a 1620=true ∨ a 1634=true ∨ a 1638=true ∨ a 1652=true ∨ a 1826=true ∨ a 1842=true ∨ a 1876=true)
    (v7 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 626=true ∨ a 628=true ∨ a 852=true ∨ a 854=true ∨ a 866=true ∨ a 882=true ∨ a 1378=true ∨ a 1382=true ∨ a 1620=true ∨ a 1652=true ∨ a 1814=true ∨ a 1876=true)
    (v8 : a 596=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 866=true ∨ a 882=true ∨ a 1382=true ∨ a 1620=true ∨ a 1634=true ∨ a 1638=true ∨ a 1652=true ∨ a 1812=true ∨ a 1814=true ∨ a 1890=true)
    (v9 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 630=true ∨ a 852=true ∨ a 854=true ∨ a 866=true ∨ a 882=true ∨ a 1302=true ∨ a 1318=true ∨ a 1334=true ∨ a 1364=true ∨ a 1396=true ∨ a 1620=true ∨ a 1634=true ∨ a 1638=true ∨ a 1652=true ∨ a 1826=true ∨ a 1842=true)
    (v10 : a 596=true ∨ a 598=true ∨ a 610=true ∨ a 614=true ∨ a 626=true ∨ a 628=true ∨ a 630=true ∨ a 852=true ∨ a 854=true ∨ a 866=true ∨ a 882=true ∨ a 1330=true ∨ a 1332=true ∨ a 1334=true ∨ a 1378=true ∨ a 1382=true ∨ a 1620=true ∨ a 1634=true ∨ a 1638=true ∨ a 1652=true ∨ a 1812=true ∨ a 1814=true)
    (v11 : a 596=true ∨ a 598=true ∨ a 628=true ∨ a 852=true ∨ a 854=true ∨ a 868=true ∨ a 884=true ∨ a 1138=true ∨ a 1142=true ∨ a 1396=true ∨ a 1618=true ∨ a 1620=true ∨ a 1622=true ∨ a 1652=true ∨ a 1826=true ∨ a 1842=true ∨ a 1844=true ∨ a 1876=true ∨ a 1892=true)
    (v12 : a 610=true ∨ a 614=true ∨ a 626=true ∨ a 820=true ∨ a 822=true ∨ a 866=true ∨ a 868=true ∨ a 870=true ∨ a 882=true ∨ a 1364=true ∨ a 1394=true ∨ a 1396=true ∨ a 1618=true ∨ a 1634=true ∨ a 1638=true ∨ a 1650=true ∨ a 1842=true ∨ a 1874=true ∨ a 1890=true)
    (v13 : a 610=true ∨ a 614=true ∨ a 626=true ∨ a 866=true ∨ a 868=true ∨ a 870=true ∨ a 882=true ∨ a 1110=true ∨ a 1142=true ∨ a 1382=true ∨ a 1618=true ∨ a 1634=true ∨ a 1638=true ∨ a 1650=true ∨ a 1812=true ∨ a 1814=true ∨ a 1830=true ∨ a 1890=true ∨ a 1892=true)
    (v14 : a 596=true ∨ a 598=true ∨ a 628=true ∨ a 806=true ∨ a 822=true ∨ a 852=true ∨ a 854=true ∨ a 868=true ∨ a 884=true ∨ a 1366=true ∨ a 1378=true ∨ a 1382=true ∨ a 1618=true ∨ a 1620=true ∨ a 1622=true ∨ a 1652=true ∨ a 1814=true ∨ a 1874=true ∨ a 1876=true)
    (v15 : r 585 1=true → r 585 5=true → edge 1 5=true)
    (v16 : r 585 1=true → r 585 7=true → edge 1 7=true)
    (v17 : r 585 1=true → r 585 11=true → edge 1 11=true)
    (v18 : r 585 3=true → r 585 5=true → edge 3 5=true)
    (v19 : r 585 3=true → r 585 7=true → edge 3 7=true)
    (v20 : r 585 3=true → r 585 11=true → edge 3 11=true)
    (v21 : r 585 3=true → r 585 14=true → edge 3 14=true)
    (v22 : r 585 5=true → r 585 11=true → edge 5 11=true)
    (v23 : r 585 7=true → r 585 14=true → edge 7 14=true)
    (v24 : r 596 2=true → r 596 8=true → edge 2 8=true)
    (v25 : r 596 2=true → r 596 11=true → edge 2 11=true)
    (v26 : r 596 4=true → r 596 12=true → edge 4 12=true)
    (v27 : r 598 2=true → r 598 8=true → edge 2 8=true)
    (v28 : r 598 4=true → r 598 12=true → edge 4 12=true)
    (v29 : r 610 0=true → r 610 12=true → edge 0 12=true)
    (v30 : r 610 0=true → r 610 14=true → edge 0 14=true)
    (v31 : r 610 6=true → r 610 8=true → edge 6 8=true)
    (v32 : r 614 0=true → r 614 12=true → edge 0 12=true)
    (v33 : r 614 6=true → r 614 8=true → edge 6 8=true)
    (v34 : r 628 2=true → r 628 8=true → edge 2 8=true)
    (v35 : r 628 4=true → r 628 12=true → edge 4 12=true)
    (v36 : r 630 2=true → r 630 8=true → edge 2 8=true)
    (v37 : r 630 4=true → r 630 12=true → edge 4 12=true)
    (v38 : r 630 6=true → r 630 8=true → edge 6 8=true)
    (v39 : r 806 0=true → r 806 2=true → edge 0 2=true)
    (v40 : r 806 2=true → r 806 5=true → edge 2 5=true)
    (v41 : r 806 2=true → r 806 6=true → edge 2 6=true)
    (v42 : r 806 5=true → r 806 6=true → edge 5 6=true)
    (v43 : r 806 5=true → r 806 10=true → edge 5 10=true)
    (v44 : r 806 10=true → r 806 12=true → edge 10 12=true)
    (v45 : r 820 1=true → r 820 2=true → edge 1 2=true)
    (v46 : r 820 1=true → r 820 6=true → edge 1 6=true)
    (v47 : r 820 1=true → r 820 10=true → edge 1 10=true)
    (v48 : r 820 2=true → r 820 6=true → edge 2 6=true)
    (v49 : r 820 2=true → r 820 10=true → edge 2 10=true)
    (v50 : r 820 4=true → r 820 6=true → edge 4 6=true)
    (v51 : r 820 4=true → r 820 12=true → edge 4 12=true)
    (v52 : r 820 6=true → r 820 12=true → edge 6 12=true)
    (v53 : r 820 10=true → r 820 12=true → edge 10 12=true)
    (v54 : r 866 0=true → r 866 12=true → edge 0 12=true)
    (v55 : r 866 6=true → r 866 8=true → edge 6 8=true)
    (v56 : r 868 1=true → r 868 6=true → edge 1 6=true)
    (v57 : r 868 1=true → r 868 10=true → edge 1 10=true)
    (v58 : r 868 2=true → r 868 5=true → edge 2 5=true)
    (v59 : r 868 2=true → r 868 6=true → edge 2 6=true)
    (v60 : r 868 2=true → r 868 12=true → edge 2 12=true)
    (v61 : r 868 6=true → r 868 8=true → edge 6 8=true)
    (v62 : r 868 6=true → r 868 12=true → edge 6 12=true)
    (v63 : r 868 8=true → r 868 10=true → edge 8 10=true)
    (v64 : r 868 10=true → r 868 12=true → edge 10 12=true)
    (v65 : r 882 0=true → r 882 12=true → edge 0 12=true)
    (v66 : r 1110 0=true → r 1110 2=true → edge 0 2=true)
    (v67 : r 1110 0=true → r 1110 4=true → edge 0 4=true)
    (v68 : r 1110 0=true → r 1110 7=true → edge 0 7=true)
    (v69 : r 1110 0=true → r 1110 8=true → edge 0 8=true)
    (v70 : r 1110 4=true → r 1110 7=true → edge 4 7=true)
    (v71 : r 1110 7=true → r 1110 13=true → edge 7 13=true)
    (v72 : r 1110 8=true → r 1110 13=true → edge 8 13=true)
    (v73 : r 1138 0=true → r 1138 4=true → edge 0 4=true)
    (v74 : r 1138 3=true → r 1138 4=true → edge 3 4=true)
    (v75 : r 1138 4=true → r 1138 6=true → edge 4 6=true)
    (v76 : r 1138 8=true → r 1138 13=true → edge 8 13=true)
    (v77 : r 1302 0=true → r 1302 2=true → edge 0 2=true)
    (v78 : r 1302 2=true → r 1302 7=true → edge 2 7=true)
    (v79 : r 1302 7=true → r 1302 10=true → edge 7 10=true)
    (v80 : r 1302 7=true → r 1302 13=true → edge 7 13=true)
    (v81 : r 1318 0=true → r 1318 2=true → edge 0 2=true)
    (v82 : r 1318 0=true → r 1318 5=true → edge 0 5=true)
    (v83 : r 1318 5=true → r 1318 10=true → edge 5 10=true)
    (v84 : r 1318 5=true → r 1318 13=true → edge 5 13=true)
    (v85 : r 1330 3=true → r 1330 6=true → edge 3 6=true)
    (v86 : r 1330 3=true → r 1330 10=true → edge 3 10=true)
    (v87 : r 1330 3=true → r 1330 13=true → edge 3 13=true)
    (v88 : r 1330 4=true → r 1330 6=true → edge 4 6=true)
    (v89 : r 1332 1=true → r 1332 4=true → edge 1 4=true)
    (v90 : r 1332 1=true → r 1332 10=true → edge 1 10=true)
    (v91 : r 1332 1=true → r 1332 13=true → edge 1 13=true)
    (v92 : r 1332 4=true → r 1332 6=true → edge 4 6=true)
    (v93 : r 1334 0=true → r 1334 2=true → edge 0 2=true)
    (v94 : r 1334 4=true → r 1334 6=true → edge 4 6=true)
    (v95 : r 1364 1=true → r 1364 4=true → edge 1 4=true)
    (v96 : r 1364 1=true → r 1364 13=true → edge 1 13=true)
    (v97 : r 1364 2=true → r 1364 4=true → edge 2 4=true)
    (v98 : r 1364 2=true → r 1364 7=true → edge 2 7=true)
    (v99 : r 1364 2=true → r 1364 10=true → edge 2 10=true)
    (v100 : r 1364 2=true → r 1364 13=true → edge 2 13=true)
    (v101 : r 1364 4=true → r 1364 7=true → edge 4 7=true)
    (v102 : r 1364 4=true → r 1364 10=true → edge 4 10=true)
    (v103 : r 1364 4=true → r 1364 13=true → edge 4 13=true)
    (v104 : r 1364 7=true → r 1364 10=true → edge 7 10=true)
    (v105 : r 1364 7=true → r 1364 13=true → edge 7 13=true)
    (v106 : r 1364 8=true → r 1364 10=true → edge 8 10=true)
    (v107 : r 1364 10=true → r 1364 13=true → edge 10 13=true)
    (v108 : r 1378 0=true → r 1378 3=true → edge 0 3=true)
    (v109 : r 1378 0=true → r 1378 5=true → edge 0 5=true)
    (v110 : r 1378 0=true → r 1378 6=true → edge 0 6=true)
    (v111 : r 1378 0=true → r 1378 10=true → edge 0 10=true)
    (v112 : r 1378 0=true → r 1378 13=true → edge 0 13=true)
    (v113 : r 1378 3=true → r 1378 6=true → edge 3 6=true)
    (v114 : r 1378 3=true → r 1378 10=true → edge 3 10=true)
    (v115 : r 1378 3=true → r 1378 13=true → edge 3 13=true)
    (v116 : r 1378 5=true → r 1378 13=true → edge 5 13=true)
    (v117 : r 1378 6=true → r 1378 10=true → edge 6 10=true)
    (v118 : r 1378 6=true → r 1378 13=true → edge 6 13=true)
    (v119 : r 1378 8=true → r 1378 10=true → edge 8 10=true)
    (v120 : r 1382 0=true → r 1382 2=true → edge 0 2=true)
    (v121 : r 1382 0=true → r 1382 5=true → edge 0 5=true)
    (v122 : r 1382 0=true → r 1382 6=true → edge 0 6=true)
    (v123 : r 1382 0=true → r 1382 10=true → edge 0 10=true)
    (v124 : r 1382 0=true → r 1382 13=true → edge 0 13=true)
    (v125 : r 1382 5=true → r 1382 13=true → edge 5 13=true)
    (v126 : r 1382 6=true → r 1382 10=true → edge 6 10=true)
    (v127 : r 1382 6=true → r 1382 13=true → edge 6 13=true)
    (v128 : r 1382 8=true → r 1382 10=true → edge 8 10=true)
    (v129 : r 1396 2=true → r 1396 4=true → edge 2 4=true)
    (v130 : r 1396 2=true → r 1396 13=true → edge 2 13=true)
    (v131 : r 1396 4=true → r 1396 6=true → edge 4 6=true)
    (v132 : r 1396 4=true → r 1396 10=true → edge 4 10=true)
    (v133 : r 1396 4=true → r 1396 13=true → edge 4 13=true)
    (v134 : r 1396 10=true → r 1396 13=true → edge 10 13=true)
    (v135 : r 1618 0=true → r 1618 4=true → edge 0 4=true)
    (v136 : r 1618 0=true → r 1618 7=true → edge 0 7=true)
    (v137 : r 1618 0=true → r 1618 8=true → edge 0 8=true)
    (v138 : r 1618 3=true → r 1618 4=true → edge 3 4=true)
    (v139 : r 1618 4=true → r 1618 8=true → edge 4 8=true)
    (v140 : r 1618 7=true → r 1618 13=true → edge 7 13=true)
    (v141 : r 1618 8=true → r 1618 13=true → edge 8 13=true)
    (v142 : r 1618 12=true → r 1618 13=true → edge 12 13=true)
    (v143 : r 1620 2=true → r 1620 8=true → edge 2 8=true)
    (v144 : r 1634 6=true → r 1634 8=true → edge 6 8=true)
    (v145 : r 1652 2=true → r 1652 8=true → edge 2 8=true)
    (v146 : r 1652 12=true → r 1652 13=true → edge 12 13=true)
    (v147 : r 1812 1=true → r 1812 2=true → edge 1 2=true)
    (v148 : r 1812 1=true → r 1812 4=true → edge 1 4=true)
    (v149 : r 1812 1=true → r 1812 10=true → edge 1 10=true)
    (v150 : r 1812 1=true → r 1812 13=true → edge 1 13=true)
    (v151 : r 1812 2=true → r 1812 4=true → edge 2 4=true)
    (v152 : r 1812 2=true → r 1812 7=true → edge 2 7=true)
    (v153 : r 1812 2=true → r 1812 10=true → edge 2 10=true)
    (v154 : r 1812 2=true → r 1812 13=true → edge 2 13=true)
    (v155 : r 1812 4=true → r 1812 10=true → edge 4 10=true)
    (v156 : r 1812 7=true → r 1812 10=true → edge 7 10=true)
    (v157 : r 1812 10=true → r 1812 13=true → edge 10 13=true)
    (v158 : r 1812 12=true → r 1812 13=true → edge 12 13=true)
    (v159 : r 1814 0=true → r 1814 2=true → edge 0 2=true)
    (v160 : r 1814 2=true → r 1814 4=true → edge 2 4=true)
    (v161 : r 1814 2=true → r 1814 10=true → edge 2 10=true)
    (v162 : r 1814 2=true → r 1814 13=true → edge 2 13=true)
    (v163 : r 1814 4=true → r 1814 10=true → edge 4 10=true)
    (v164 : r 1814 7=true → r 1814 10=true → edge 7 10=true)
    (v165 : r 1814 10=true → r 1814 13=true → edge 10 13=true)
    (v166 : r 1814 12=true → r 1814 13=true → edge 12 13=true)
    (v167 : r 1826 0=true → r 1826 5=true → edge 0 5=true)
    (v168 : r 1826 0=true → r 1826 6=true → edge 0 6=true)
    (v169 : r 1826 0=true → r 1826 10=true → edge 0 10=true)
    (v170 : r 1826 0=true → r 1826 13=true → edge 0 13=true)
    (v171 : r 1826 3=true → r 1826 6=true → edge 3 6=true)
    (v172 : r 1826 3=true → r 1826 10=true → edge 3 10=true)
    (v173 : r 1826 5=true → r 1826 6=true → edge 5 6=true)
    (v174 : r 1826 5=true → r 1826 10=true → edge 5 10=true)
    (v175 : r 1826 5=true → r 1826 13=true → edge 5 13=true)
    (v176 : r 1826 6=true → r 1826 10=true → edge 6 10=true)
    (v177 : r 1826 6=true → r 1826 13=true → edge 6 13=true)
    (v178 : r 1826 12=true → r 1826 13=true → edge 12 13=true)
    (v179 : r 1842 0=true → r 1842 6=true → edge 0 6=true)
    (v180 : r 1842 0=true → r 1842 10=true → edge 0 10=true)
    (v181 : r 1842 0=true → r 1842 13=true → edge 0 13=true)
    (v182 : r 1842 3=true → r 1842 6=true → edge 3 6=true)
    (v183 : r 1842 3=true → r 1842 10=true → edge 3 10=true)
    (v184 : r 1842 4=true → r 1842 6=true → edge 4 6=true)
    (v185 : r 1842 6=true → r 1842 10=true → edge 6 10=true)
    (v186 : r 1842 6=true → r 1842 13=true → edge 6 13=true)
    (v187 : r 1842 12=true → r 1842 13=true → edge 12 13=true)
    (v188 : r 1844 12=true → r 1844 13=true → edge 12 13=true)
    (v189 : r 1874 0=true → r 1874 4=true → edge 0 4=true)
    (v190 : r 1874 0=true → r 1874 7=true → edge 0 7=true)
    (v191 : r 1874 0=true → r 1874 8=true → edge 0 8=true)
    (v192 : r 1874 8=true → r 1874 10=true → edge 8 10=true)
    (v193 : r 1874 8=true → r 1874 13=true → edge 8 13=true)
    (v194 : r 1874 12=true → r 1874 13=true → edge 12 13=true)
    (v195 : r 1876 2=true → r 1876 7=true → edge 2 7=true)
    (v196 : r 1876 12=true → r 1876 13=true → edge 12 13=true)
    (v197 : r 1892 1=true → r 1892 6=true → edge 1 6=true)
    (v198 : r 1892 2=true → r 1892 6=true → edge 2 6=true)
    (v199 : r 1892 2=true → r 1892 12=true → edge 2 12=true)
    (v200 : r 1892 6=true → r 1892 12=true → edge 6 12=true)
    (v201 : r 1892 8=true → r 1892 10=true → edge 8 10=true)
    (v202 : r 1892 10=true → r 1892 12=true → edge 10 12=true)
    (v203 : r 1892 12=true → r 1892 13=true → edge 12 13=true)
    (v204 : c 616 0=true → c 616 7=true → edge 0 7=false)
    (v205 : c 616 2=true → c 616 7=true → edge 2 7=false)
    (v206 : c 616 4=true → c 616 7=true → edge 4 7=false)
    (v207 : c 616 7=true → c 616 10=true → edge 7 10=false)
    (v208 : c 616 7=true → c 616 13=true → edge 7 13=false)
    (v209 : c 872 0=true → c 872 2=true → edge 0 2=false)
    (v210 : c 872 2=true → c 872 13=true → edge 2 13=false)
    (v211 : c 1896 0=true → c 1896 2=true → edge 0 2=false)
    (v212 : c 1896 0=true → c 1896 4=true → edge 0 4=false)
    (v213 : c 600 0=true → c 600 5=true → edge 0 5=false)
    (v214 : c 600 2=true → c 600 5=true → edge 2 5=false)
    (v215 : c 600 5=true → c 600 6=true → edge 5 6=false)
    (v216 : c 600 5=true → c 600 10=true → edge 5 10=false)
    (v217 : c 600 5=true → c 600 13=true → edge 5 13=false)
    (v218 : c 1624 0=true → c 1624 2=true → edge 0 2=false)
    (v219 : c 1624 0=true → c 1624 10=true → edge 0 10=false)
    (v220 : c 1880 0=true → c 1880 2=true → edge 0 2=false)
    (v221 : c 588 0=true → c 588 3=true → edge 0 3=false)
    (v222 : c 588 3=true → c 588 4=true → edge 3 4=false)
    (v223 : c 588 3=true → c 588 6=true → edge 3 6=false)
    (v224 : c 588 3=true → c 588 10=true → edge 3 10=false)
    (v225 : c 588 3=true → c 588 13=true → edge 3 13=false)
    (v226 : c 844 0=true → c 844 6=true → edge 0 6=false)
    (v227 : c 844 0=true → c 844 13=true → edge 0 13=false)
    (v228 : c 844 3=true → c 844 11=true → edge 3 11=false)
    (v229 : c 844 4=true → c 844 6=true → edge 4 6=false)
    (v230 : c 844 4=true → c 844 13=true → edge 4 13=false)
    (v231 : c 844 6=true → c 844 13=true → edge 6 13=false)
    (v232 : c 1861 0=true → c 1861 6=true → edge 0 6=false)
    (v233 : c 1861 4=true → c 1861 6=true → edge 4 6=false)
    (v234 : c 620 0=true → c 620 10=true → edge 0 10=false)
    (v235 : c 620 4=true → c 620 10=true → edge 4 10=false)
    (v236 : c 620 10=true → c 620 13=true → edge 10 13=false)
    (v237 : c 1636 0=true → c 1636 10=true → edge 0 10=false)
    (v238 : c 1636 4=true → c 1636 10=true → edge 4 10=false)
    (v239 : c 1380 0=true → c 1380 4=true → edge 0 4=false)
    (v240 : c 1380 0=true → c 1380 7=true → edge 0 7=false)
    (v241 : c 1380 0=true → c 1380 12=true → edge 0 12=false)
    (v242 : c 1380 0=true → c 1380 14=true → edge 0 14=false)
    (v243 : c 1380 3=true → c 1380 4=true → edge 3 4=false)
    (v244 : c 1380 4=true → c 1380 12=true → edge 4 12=false)
    (v245 : c 1380 7=true → c 1380 14=true → edge 7 14=false)
    (v246 : c 1565 0=true → c 1565 10=true → edge 0 10=false)
    (v247 : c 796 0=true → c 796 6=true → edge 0 6=false)
    (v248 : c 796 0=true → c 796 8=true → edge 0 8=false)
    (v249 : c 796 0=true → c 796 13=true → edge 0 13=false)
    (v250 : c 796 5=true → c 796 11=true → edge 5 11=false)
    (v251 : c 796 5=true → c 796 13=true → edge 5 13=false)
    (v252 : c 796 6=true → c 796 13=true → edge 6 13=false)
    (v253 : c 796 8=true → c 796 13=true → edge 8 13=false)
    (v254 : c 1109 0=true → c 1109 6=true → edge 0 6=false)
    (v255 : c 1109 0=true → c 1109 10=true → edge 0 10=false)
    (v256 : c 1109 0=true → c 1109 12=true → edge 0 12=false)
    (v257 : c 1109 3=true → c 1109 10=true → edge 3 10=false)
    (v258 : c 1109 3=true → c 1109 14=true → edge 3 14=false)
    (v259 : c 1109 6=true → c 1109 10=true → edge 6 10=false)
    (v260 : c 1109 6=true → c 1109 12=true → edge 6 12=false)
    (v261 : c 1109 10=true → c 1109 12=true → edge 10 12=false)
    (v262 : c 349 0=true → c 349 13=true → edge 0 13=false)
    (v263 : c 349 3=true → c 349 5=true → edge 3 5=false)
    (v264 : c 349 5=true → c 349 11=true → edge 5 11=false)
    (v265 : c 349 6=true → c 349 13=true → edge 6 13=false)
    (v266 : c 349 12=true → c 349 13=true → edge 12 13=false)
    (v267 : c 1140 0=true → c 1140 10=true → edge 0 10=false)
    (v268 : c 1140 3=true → c 1140 7=true → edge 3 7=false)
    (v269 : c 1140 3=true → c 1140 14=true → edge 3 14=false)
    (v270 : c 1140 7=true → c 1140 14=true → edge 7 14=false)
    (v271 : c 1140 10=true → c 1140 12=true → edge 10 12=false)
    (v272 : c 380 12=true → c 380 13=true → edge 12 13=false)
    (v273 : c 586 1=true → c 586 2=true → edge 1 2=false)
    (v274 : c 586 1=true → c 586 4=true → edge 1 4=false)
    (v275 : c 586 1=true → c 586 6=true → edge 1 6=false)
    (v276 : c 586 1=true → c 586 10=true → edge 1 10=false)
    (v277 : c 586 1=true → c 586 13=true → edge 1 13=false)
    (v278 : c 586 4=true → c 586 6=true → edge 4 6=false)
    (v279 : c 586 6=true → c 586 13=true → edge 6 13=false)
    (v280 : c 1610 2=true → c 1610 4=true → edge 2 4=false)
    (v281 : c 1610 4=true → c 1610 6=true → edge 4 6=false)
    (v282 : c 1610 4=true → c 1610 10=true → edge 4 10=false)
    (v283 : c 1859 2=true → c 1859 4=true → edge 2 4=false)
    (v284 : c 1859 4=true → c 1859 6=true → edge 4 6=false)
    (v285 : c 1579 4=true → c 1579 10=true → edge 4 10=false)
    (v286 : c 803 1=true → c 803 11=true → edge 1 11=false)
    (v287 : c 803 1=true → c 803 13=true → edge 1 13=false)
    (v288 : c 803 2=true → c 803 4=true → edge 2 4=false)
    (v289 : c 803 2=true → c 803 13=true → edge 2 13=false)
    (v290 : c 803 4=true → c 803 8=true → edge 4 8=false)
    (v291 : c 803 4=true → c 803 13=true → edge 4 13=false)
    (v292 : c 803 8=true → c 803 13=true → edge 8 13=false)
    (v293 : c 1130 1=true → c 1130 7=true → edge 1 7=false)
    (v294 : c 1130 2=true → c 1130 4=true → edge 2 4=false)
    (v295 : c 1130 2=true → c 1130 10=true → edge 2 10=false)
    (v296 : c 1130 2=true → c 1130 12=true → edge 2 12=false)
    (v297 : c 1130 4=true → c 1130 10=true → edge 4 10=false)
    (v298 : c 1130 4=true → c 1130 12=true → edge 4 12=false)
    (v299 : c 1130 7=true → c 1130 10=true → edge 7 10=false)
    (v300 : c 1130 7=true → c 1130 14=true → edge 7 14=false)
    (v301 : c 1130 10=true → c 1130 12=true → edge 10 12=false)
    (v302 : c 363 2=true → c 363 13=true → edge 2 13=false)
    (v303 : c 363 12=true → c 363 13=true → edge 12 13=false)
    (v304 : c 1810 1=true → c 1810 6=true → edge 1 6=false)
    (v305 : c 1810 1=true → c 1810 11=true → edge 1 11=false)
    (v306 : c 1810 2=true → c 1810 5=true → edge 2 5=false)
    (v307 : c 1810 2=true → c 1810 6=true → edge 2 6=false)
    (v308 : c 1810 2=true → c 1810 8=true → edge 2 8=false)
    (v309 : c 1810 2=true → c 1810 11=true → edge 2 11=false)
    (v310 : c 1810 6=true → c 1810 8=true → edge 6 8=false)
    (v311 : c 602 2=true → c 602 13=true → edge 2 13=false)
    (v312 : c 602 6=true → c 602 10=true → edge 6 10=false)
    (v313 : c 602 6=true → c 602 13=true → edge 6 13=false)
    (v314 : c 602 10=true → c 602 13=true → edge 10 13=false)
    (v315 : c 850 2=true → c 850 13=true → edge 2 13=false)
    (v316 : c 850 6=true → c 850 13=true → edge 6 13=false)
    (v317 : c 1594 8=true → c 1594 10=true → edge 8 10=false)
    (v318 : c 818 1=true → c 818 5=true → edge 1 5=false)
    (v319 : c 818 1=true → c 818 11=true → edge 1 11=false)
    (v320 : c 818 2=true → c 818 13=true → edge 2 13=false)
    (v321 : c 818 5=true → c 818 11=true → edge 5 11=false)
    (v322 : c 818 8=true → c 818 13=true → edge 8 13=false)
    (v323 : c 559 8=true → c 559 10=true → edge 8 10=false)
    (v324 : c 1126 3=true → c 1126 7=true → edge 3 7=false)
    (v325 : c 1126 3=true → c 1126 14=true → edge 3 14=false)
    (v326 : c 1126 4=true → c 1126 10=true → edge 4 10=false)
    (v327 : c 1126 7=true → c 1126 14=true → edge 7 14=false)
    (v328 : c 1126 10=true → c 1126 12=true → edge 10 12=false)
    (v329 : c 366 12=true → c 366 13=true → edge 12 13=false)
    (v330 : c 1566 8=true → c 1566 10=true → edge 8 10=false)
    (v331 : c 790 1=true → c 790 11=true → edge 1 11=false)
    (v332 : c 790 5=true → c 790 11=true → edge 5 11=false)
    (v333 : c 790 6=true → c 790 13=true → edge 6 13=false)
    (v334 : c 790 8=true → c 790 13=true → edge 8 13=false)
    (v335 : c 95 12=true → c 95 13=true → edge 12 13=false)
    (v336 : a 585=true → (([14] : List (Fin 16)).any (fun k => r 585 k && c 1608 k))=true)
    (v337 : a 585=true → (([11] : List (Fin 16)).any (fun k => r 585 k && c 840 k))=true)
    (v338 : a 585=true → (([7] : List (Fin 16)).any (fun k => r 585 k && c 616 k))=true)
    (v339 : a 585=true → (([5] : List (Fin 16)).any (fun k => r 585 k && c 600 k))=true)
    (v340 : a 585=true → (([3] : List (Fin 16)).any (fun k => r 585 k && c 588 k))=true)
    (v341 : a 585=true → (([1] : List (Fin 16)).any (fun k => r 585 k && c 586 k))=true)
    (v342 : a 596=true → (([2] : List (Fin 16)).any (fun k => r 596 k && c 600 k))=true)
    (v343 : a 596=true → (([4] : List (Fin 16)).any (fun k => r 596 k && c 588 k))=true)
    (v344 : a 596=true → (([11, 4] : List (Fin 16)).any (fun k => r 596 k && c 844 k))=true)
    (v345 : a 596=true → (([8] : List (Fin 16)).any (fun k => r 596 k && c 541 k))=true)
    (v346 : a 596=true → (([8, 11] : List (Fin 16)).any (fun k => r 596 k && c 796 k))=true)
    (v347 : a 596=true → (([12] : List (Fin 16)).any (fun k => r 596 k && c 93 k))=true)
    (v348 : a 596=true → (([12, 14] : List (Fin 16)).any (fun k => r 596 k && c 1109 k))=true)
    (v349 : a 596=true → (([11, 12] : List (Fin 16)).any (fun k => r 596 k && c 349 k))=true)
    (v350 : a 596=true → (([12, 14, 7] : List (Fin 16)).any (fun k => r 596 k && c 1140 k))=true)
    (v351 : a 598=true → (([0, 12, 14, 7] : List (Fin 16)).any (fun k => r 598 k && c 1140 k))=true)
    (v352 : a 598=true → (([2] : List (Fin 16)).any (fun k => r 598 k && c 602 k))=true)
    (v353 : a 598=true → (([4] : List (Fin 16)).any (fun k => r 598 k && c 590 k))=true)
    (v354 : a 598=true → (([8] : List (Fin 16)).any (fun k => r 598 k && c 543 k))=true)
    (v355 : a 598=true → (([8, 11] : List (Fin 16)).any (fun k => r 598 k && c 790 k))=true)
    (v356 : a 598=true → (([12] : List (Fin 16)).any (fun k => r 598 k && c 95 k))=true)
    (v357 : a 610=true → (([0] : List (Fin 16)).any (fun k => r 610 k && c 616 k))=true)
    (v358 : a 610=true → (([6] : List (Fin 16)).any (fun k => r 610 k && c 586 k))=true)
    (v359 : a 610=true → (([8] : List (Fin 16)).any (fun k => r 610 k && c 555 k))=true)
    (v360 : a 610=true → (([8, 11] : List (Fin 16)).any (fun k => r 610 k && c 803 k))=true)
    (v361 : a 610=true → (([12] : List (Fin 16)).any (fun k => r 610 k && c 107 k))=true)
    (v362 : a 610=true → (([12, 14] : List (Fin 16)).any (fun k => r 610 k && c 1130 k))=true)
    (v363 : a 614=true → (([0] : List (Fin 16)).any (fun k => r 614 k && c 620 k))=true)
    (v364 : a 614=true → (([2, 6] : List (Fin 16)).any (fun k => r 614 k && c 586 k))=true)
    (v365 : a 614=true → (([6] : List (Fin 16)).any (fun k => r 614 k && c 590 k))=true)
    (v366 : a 614=true → (([8] : List (Fin 16)).any (fun k => r 614 k && c 559 k))=true)
    (v367 : a 614=true → (([12] : List (Fin 16)).any (fun k => r 614 k && c 111 k))=true)
    (v368 : a 614=true → (([12, 14] : List (Fin 16)).any (fun k => r 614 k && c 1126 k))=true)
    (v369 : a 626=true → (([0, 4] : List (Fin 16)).any (fun k => r 626 k && c 616 k))=true)
    (v370 : a 626=true → (([0, 3, 6, 11, 12] : List (Fin 16)).any (fun k => r 626 k && c 349 k))=true)
    (v371 : a 626=true → (([8, 11, 4] : List (Fin 16)).any (fun k => r 626 k && c 803 k))=true)
    (v372 : a 626=true → (([6] : List (Fin 16)).any (fun k => r 626 k && c 602 k))=true)
    (v373 : a 626=true → (([8, 11] : List (Fin 16)).any (fun k => r 626 k && c 818 k))=true)
    (v374 : a 628=true → (([2, 6] : List (Fin 16)).any (fun k => r 628 k && c 600 k))=true)
    (v375 : a 628=true → (([2] : List (Fin 16)).any (fun k => r 628 k && c 632 k))=true)
    (v376 : a 628=true → (([4] : List (Fin 16)).any (fun k => r 628 k && c 620 k))=true)
    (v377 : a 628=true → (([12, 6, 14] : List (Fin 16)).any (fun k => r 628 k && c 1109 k))=true)
    (v378 : a 628=true → (([8] : List (Fin 16)).any (fun k => r 628 k && c 573 k))=true)
    (v379 : a 628=true → (([12] : List (Fin 16)).any (fun k => r 628 k && c 125 k))=true)
    (v380 : a 628=true → (([12, 14] : List (Fin 16)).any (fun k => r 628 k && c 1140 k))=true)
    (v381 : a 628=true → (([1, 2, 4, 12, 14] : List (Fin 16)).any (fun k => r 628 k && c 1130 k))=true)
    (v382 : a 630=true → (([0, 4] : List (Fin 16)).any (fun k => r 630 k && c 620 k))=true)
    (v383 : a 630=true → (([2, 6] : List (Fin 16)).any (fun k => r 630 k && c 602 k))=true)
    (v384 : a 630=true → (([4, 6] : List (Fin 16)).any (fun k => r 630 k && c 590 k))=true)
    (v385 : a 630=true → (([8] : List (Fin 16)).any (fun k => r 630 k && c 574 k))=true)
    (v386 : a 630=true → (([12] : List (Fin 16)).any (fun k => r 630 k && c 126 k))=true)
    (v387 : a 806=true → (([0, 2, 10] : List (Fin 16)).any (fun k => r 806 k && c 616 k))=true)
    (v388 : a 806=true → (([0, 10, 6] : List (Fin 16)).any (fun k => r 806 k && c 588 k))=true)
    (v389 : a 806=true → (([0, 10] : List (Fin 16)).any (fun k => r 806 k && c 620 k))=true)
    (v390 : a 806=true → (([2] : List (Fin 16)).any (fun k => r 806 k && c 803 k))=true)
    (v391 : a 806=true → (([2, 12] : List (Fin 16)).any (fun k => r 806 k && c 363 k))=true)
    (v392 : a 806=true → (([6] : List (Fin 16)).any (fun k => r 806 k && c 839 k))=true)
    (v393 : a 806=true → (([10] : List (Fin 16)).any (fun k => r 806 k && c 559 k))=true)
    (v394 : a 806=true → (([12] : List (Fin 16)).any (fun k => r 806 k && c 366 k))=true)
    (v395 : a 806=true → (([5, 6] : List (Fin 16)).any (fun k => r 806 k && c 790 k))=true)
    (v396 : a 820=true → (([2, 10, 4] : List (Fin 16)).any (fun k => r 820 k && c 616 k))=true)
    (v397 : a 820=true → (([2] : List (Fin 16)).any (fun k => r 820 k && c 888 k))=true)
    (v398 : a 820=true → (([10, 4, 6] : List (Fin 16)).any (fun k => r 820 k && c 588 k))=true)
    (v399 : a 820=true → (([4, 6] : List (Fin 16)).any (fun k => r 820 k && c 844 k))=true)
    (v400 : a 820=true → (([6] : List (Fin 16)).any (fun k => r 820 k && c 796 k))=true)
    (v401 : a 820=true → (([12, 6] : List (Fin 16)).any (fun k => r 820 k && c 349 k))=true)
    (v402 : a 820=true → (([10] : List (Fin 16)).any (fun k => r 820 k && c 573 k))=true)
    (v403 : a 820=true → (([12] : List (Fin 16)).any (fun k => r 820 k && c 380 k))=true)
    (v404 : a 820=true → (([1, 2] : List (Fin 16)).any (fun k => r 820 k && c 818 k))=true)
    (v405 : a 822=true → (([0, 6] : List (Fin 16)).any (fun k => r 822 k && c 796 k))=true)
    (v406 : a 822=true → (([2, 4] : List (Fin 16)).any (fun k => r 822 k && c 803 k))=true)
    (v407 : a 822=true → (([2, 10, 6] : List (Fin 16)).any (fun k => r 822 k && c 602 k))=true)
    (v408 : a 822=true → (([2, 6] : List (Fin 16)).any (fun k => r 822 k && c 850 k))=true)
    (v409 : a 822=true → (([2] : List (Fin 16)).any (fun k => r 822 k && c 818 k))=true)
    (v410 : a 822=true → (([6] : List (Fin 16)).any (fun k => r 822 k && c 790 k))=true)
    (v411 : a 852=true → (([4] : List (Fin 16)).any (fun k => r 852 k && c 844 k))=true)
    (v412 : a 852=true → (([8] : List (Fin 16)).any (fun k => r 852 k && c 796 k))=true)
    (v413 : a 852=true → (([12] : List (Fin 16)).any (fun k => r 852 k && c 349 k))=true)
    (v414 : a 854=true → (([0, 4] : List (Fin 16)).any (fun k => r 854 k && c 844 k))=true)
    (v415 : a 854=true → (([0, 8] : List (Fin 16)).any (fun k => r 854 k && c 796 k))=true)
    (v416 : a 854=true → (([0, 12] : List (Fin 16)).any (fun k => r 854 k && c 349 k))=true)
    (v417 : a 854=true → (([2, 10] : List (Fin 16)).any (fun k => r 854 k && c 602 k))=true)
    (v418 : a 854=true → (([2] : List (Fin 16)).any (fun k => r 854 k && c 850 k))=true)
    (v419 : a 854=true → (([8] : List (Fin 16)).any (fun k => r 854 k && c 790 k))=true)
    (v420 : a 866=true → (([0] : List (Fin 16)).any (fun k => r 866 k && c 872 k))=true)
    (v421 : a 866=true → (([10, 6] : List (Fin 16)).any (fun k => r 866 k && c 586 k))=true)
    (v422 : a 866=true → (([6] : List (Fin 16)).any (fun k => r 866 k && c 835 k))=true)
    (v423 : a 866=true → (([8] : List (Fin 16)).any (fun k => r 866 k && c 803 k))=true)
    (v424 : a 866=true → (([12] : List (Fin 16)).any (fun k => r 866 k && c 363 k))=true)
    (v425 : a 866=true → (([8, 5] : List (Fin 16)).any (fun k => r 866 k && c 818 k))=true)
    (v426 : a 868=true → (([2, 10] : List (Fin 16)).any (fun k => r 868 k && c 616 k))=true)
    (v427 : a 868=true → (([2] : List (Fin 16)).any (fun k => r 868 k && c 872 k))=true)
    (v428 : a 868=true → (([10, 6] : List (Fin 16)).any (fun k => r 868 k && c 588 k))=true)
    (v429 : a 868=true → (([6] : List (Fin 16)).any (fun k => r 868 k && c 844 k))=true)
    (v430 : a 868=true → (([10] : List (Fin 16)).any (fun k => r 868 k && c 620 k))=true)
    (v431 : a 868=true → (([12] : List (Fin 16)).any (fun k => r 868 k && c 365 k))=true)
    (v432 : a 868=true → (([12, 14] : List (Fin 16)).any (fun k => r 868 k && c 1380 k))=true)
    (v433 : a 868=true → (([8, 5, 6] : List (Fin 16)).any (fun k => r 868 k && c 796 k))=true)
    (v434 : a 868=true → (([12, 5, 6] : List (Fin 16)).any (fun k => r 868 k && c 349 k))=true)
    (v435 : a 868=true → (([8, 1, 2] : List (Fin 16)).any (fun k => r 868 k && c 803 k))=true)
    (v436 : a 868=true → (([8, 1, 2, 5] : List (Fin 16)).any (fun k => r 868 k && c 818 k))=true)
    (v437 : a 868=true → (([8, 1, 5, 6] : List (Fin 16)).any (fun k => r 868 k && c 790 k))=true)
    (v438 : a 870=true → (([2, 10, 6] : List (Fin 16)).any (fun k => r 870 k && c 586 k))=true)
    (v439 : a 870=true → (([12] : List (Fin 16)).any (fun k => r 870 k && c 366 k))=true)
    (v440 : a 882=true → (([0] : List (Fin 16)).any (fun k => r 882 k && c 888 k))=true)
    (v441 : a 882=true → (([8, 4] : List (Fin 16)).any (fun k => r 882 k && c 803 k))=true)
    (v442 : a 882=true → (([10, 6] : List (Fin 16)).any (fun k => r 882 k && c 602 k))=true)
    (v443 : a 882=true → (([6] : List (Fin 16)).any (fun k => r 882 k && c 850 k))=true)
    (v444 : a 882=true → (([8] : List (Fin 16)).any (fun k => r 882 k && c 818 k))=true)
    (v445 : a 882=true → (([12] : List (Fin 16)).any (fun k => r 882 k && c 378 k))=true)
    (v446 : a 884=true → (([2, 10, 6] : List (Fin 16)).any (fun k => r 884 k && c 600 k))=true)
    (v447 : a 884=true → (([12] : List (Fin 16)).any (fun k => r 884 k && c 380 k))=true)
    (v448 : a 884=true → (([8, 1, 2] : List (Fin 16)).any (fun k => r 884 k && c 818 k))=true)
    (v449 : a 1110=true → (([0, 2, 13] : List (Fin 16)).any (fun k => r 1110 k && c 600 k))=true)
    (v450 : a 1110=true → (([0] : List (Fin 16)).any (fun k => r 1110 k && c 1109 k))=true)
    (v451 : a 1110=true → (([2, 4, 13] : List (Fin 16)).any (fun k => r 1110 k && c 586 k))=true)
    (v452 : a 1110=true → (([2, 4, 7] : List (Fin 16)).any (fun k => r 1110 k && c 1130 k))=true)
    (v453 : a 1110=true → (([4] : List (Fin 16)).any (fun k => r 1110 k && c 1607 k))=true)
    (v454 : a 1110=true → (([4, 7] : List (Fin 16)).any (fun k => r 1110 k && c 1126 k))=true)
    (v455 : a 1110=true → (([8] : List (Fin 16)).any (fun k => r 1110 k && c 1566 k))=true)
    (v456 : a 1110=true → (([13] : List (Fin 16)).any (fun k => r 1110 k && c 95 k))=true)
    (v457 : a 1138=true → (([0, 13, 6] : List (Fin 16)).any (fun k => r 1138 k && c 600 k))=true)
    (v458 : a 1138=true → (([0] : List (Fin 16)).any (fun k => r 1138 k && c 1656 k))=true)
    (v459 : a 1138=true → (([0, 3] : List (Fin 16)).any (fun k => r 1138 k && c 1140 k))=true)
    (v460 : a 1138=true → (([4, 13, 6] : List (Fin 16)).any (fun k => r 1138 k && c 586 k))=true)
    (v461 : a 1138=true → (([4] : List (Fin 16)).any (fun k => r 1138 k && c 1130 k))=true)
    (v462 : a 1138=true → (([8, 11, 6] : List (Fin 16)).any (fun k => r 1138 k && c 1810 k))=true)
    (v463 : a 1138=true → (([13, 6] : List (Fin 16)).any (fun k => r 1138 k && c 602 k))=true)
    (v464 : a 1138=true → (([8] : List (Fin 16)).any (fun k => r 1138 k && c 1594 k))=true)
    (v465 : a 1138=true → (([13] : List (Fin 16)).any (fun k => r 1138 k && c 123 k))=true)
    (v466 : a 1142=true → (([0, 4, 13] : List (Fin 16)).any (fun k => r 1142 k && c 620 k))=true)
    (v467 : a 1142=true → (([0, 4] : List (Fin 16)).any (fun k => r 1142 k && c 1636 k))=true)
    (v468 : a 1142=true → (([0, 6] : List (Fin 16)).any (fun k => r 1142 k && c 1109 k))=true)
    (v469 : a 1142=true → (([0] : List (Fin 16)).any (fun k => r 1142 k && c 1140 k))=true)
    (v470 : a 1142=true → (([2, 4] : List (Fin 16)).any (fun k => r 1142 k && c 1130 k))=true)
    (v471 : a 1142=true → (([4] : List (Fin 16)).any (fun k => r 1142 k && c 1126 k))=true)
    (v472 : a 1302=true → (([0, 4, 7] : List (Fin 16)).any (fun k => r 1302 k && c 1380 k))=true)
    (v473 : a 1302=true → (([0, 10] : List (Fin 16)).any (fun k => r 1302 k && c 1565 k))=true)
    (v474 : a 1302=true → (([0, 13] : List (Fin 16)).any (fun k => r 1302 k && c 796 k))=true)
    (v475 : a 1302=true → (([2] : List (Fin 16)).any (fun k => r 1302 k && c 1810 k))=true)
    (v476 : a 1318=true → (([0, 10] : List (Fin 16)).any (fun k => r 1318 k && c 1636 k))=true)
    (v477 : a 1318=true → (([0] : List (Fin 16)).any (fun k => r 1318 k && c 1380 k))=true)
    (v478 : a 1318=true → (([2, 13] : List (Fin 16)).any (fun k => r 1318 k && c 363 k))=true)
    (v479 : a 1318=true → (([2, 5, 6] : List (Fin 16)).any (fun k => r 1318 k && c 1810 k))=true)
    (v480 : a 1330=true → (([0, 3, 4] : List (Fin 16)).any (fun k => r 1330 k && c 1380 k))=true)
    (v481 : a 1330=true → (([10, 4] : List (Fin 16)).any (fun k => r 1330 k && c 1579 k))=true)
    (v482 : a 1330=true → (([4, 13] : List (Fin 16)).any (fun k => r 1330 k && c 803 k))=true)
    (v483 : a 1330=true → (([6] : List (Fin 16)).any (fun k => r 1330 k && c 1810 k))=true)
    (v484 : a 1332=true → (([4] : List (Fin 16)).any (fun k => r 1332 k && c 1380 k))=true)
    (v485 : a 1332=true → (([10, 6] : List (Fin 16)).any (fun k => r 1332 k && c 1109 k))=true)
    (v486 : a 1332=true → (([13, 6] : List (Fin 16)).any (fun k => r 1332 k && c 349 k))=true)
    (v487 : a 1332=true → (([1, 2, 6] : List (Fin 16)).any (fun k => r 1332 k && c 1810 k))=true)
    (v488 : a 1334=true → (([0, 4] : List (Fin 16)).any (fun k => r 1334 k && c 1380 k))=true)
    (v489 : a 1334=true → (([2, 6] : List (Fin 16)).any (fun k => r 1334 k && c 1810 k))=true)
    (v490 : a 1364=true → (([2, 10] : List (Fin 16)).any (fun k => r 1364 k && c 1624 k))=true)
    (v491 : a 1364=true → (([2] : List (Fin 16)).any (fun k => r 1364 k && c 1880 k))=true)
    (v492 : a 1364=true → (([4, 13] : List (Fin 16)).any (fun k => r 1364 k && c 844 k))=true)
    (v493 : a 1364=true → (([4] : List (Fin 16)).any (fun k => r 1364 k && c 1861 k))=true)
    (v494 : a 1364=true → (([4, 7] : List (Fin 16)).any (fun k => r 1364 k && c 1380 k))=true)
    (v495 : a 1364=true → (([8, 13] : List (Fin 16)).any (fun k => r 1364 k && c 796 k))=true)
    (v496 : a 1364=true → (([10] : List (Fin 16)).any (fun k => r 1364 k && c 1109 k))=true)
    (v497 : a 1364=true → (([13] : List (Fin 16)).any (fun k => r 1364 k && c 349 k))=true)
    (v498 : a 1364=true → (([13, 7] : List (Fin 16)).any (fun k => r 1364 k && c 380 k))=true)
    (v499 : a 1364=true → (([8, 1, 2] : List (Fin 16)).any (fun k => r 1364 k && c 1810 k))=true)
    (v500 : a 1366=true → (([0, 4] : List (Fin 16)).any (fun k => r 1366 k && c 1861 k))=true)
    (v501 : a 1378=true → (([0] : List (Fin 16)).any (fun k => r 1378 k && c 1896 k))=true)
    (v502 : a 1378=true → (([0, 3] : List (Fin 16)).any (fun k => r 1378 k && c 1380 k))=true)
    (v503 : a 1378=true → (([6] : List (Fin 16)).any (fun k => r 1378 k && c 1859 k))=true)
    (v504 : a 1378=true → (([8, 13] : List (Fin 16)).any (fun k => r 1378 k && c 803 k))=true)
    (v505 : a 1378=true → (([10] : List (Fin 16)).any (fun k => r 1378 k && c 1130 k))=true)
    (v506 : a 1378=true → (([13] : List (Fin 16)).any (fun k => r 1378 k && c 363 k))=true)
    (v507 : a 1378=true → (([8, 5, 6] : List (Fin 16)).any (fun k => r 1378 k && c 1810 k))=true)
    (v508 : a 1382=true → (([0] : List (Fin 16)).any (fun k => r 1382 k && c 1380 k))=true)
    (v509 : a 1382=true → (([2, 10] : List (Fin 16)).any (fun k => r 1382 k && c 1130 k))=true)
    (v510 : a 1382=true → (([2, 13] : List (Fin 16)).any (fun k => r 1382 k && c 363 k))=true)
    (v511 : a 1382=true → (([8, 2, 5, 6] : List (Fin 16)).any (fun k => r 1382 k && c 1810 k))=true)
    (v512 : a 1382=true → (([6] : List (Fin 16)).any (fun k => r 1382 k && c 1862 k))=true)
    (v513 : a 1382=true → (([10] : List (Fin 16)).any (fun k => r 1382 k && c 1126 k))=true)
    (v514 : a 1382=true → (([13] : List (Fin 16)).any (fun k => r 1382 k && c 366 k))=true)
    (v515 : a 1394=true → (([8, 6] : List (Fin 16)).any (fun k => r 1394 k && c 1810 k))=true)
    (v516 : a 1396=true → (([2] : List (Fin 16)).any (fun k => r 1396 k && c 1904 k))=true)
    (v517 : a 1396=true → (([4] : List (Fin 16)).any (fun k => r 1396 k && c 1380 k))=true)
    (v518 : a 1396=true → (([10, 6] : List (Fin 16)).any (fun k => r 1396 k && c 1109 k))=true)
    (v519 : a 1396=true → (([13, 6] : List (Fin 16)).any (fun k => r 1396 k && c 349 k))=true)
    (v520 : a 1396=true → (([10] : List (Fin 16)).any (fun k => r 1396 k && c 1140 k))=true)
    (v521 : a 1396=true → (([13] : List (Fin 16)).any (fun k => r 1396 k && c 380 k))=true)
    (v522 : a 1396=true → (([8, 1, 2, 6] : List (Fin 16)).any (fun k => r 1396 k && c 1810 k))=true)
    (v523 : a 1618=true → (([0, 13] : List (Fin 16)).any (fun k => r 1618 k && c 600 k))=true)
    (v524 : a 1618=true → (([0] : List (Fin 16)).any (fun k => r 1618 k && c 1624 k))=true)
    (v525 : a 1618=true → (([0, 3, 12] : List (Fin 16)).any (fun k => r 1618 k && c 1109 k))=true)
    (v526 : a 1618=true → (([0, 3, 12, 7] : List (Fin 16)).any (fun k => r 1618 k && c 1140 k))=true)
    (v527 : a 1618=true → (([4, 13] : List (Fin 16)).any (fun k => r 1618 k && c 586 k))=true)
    (v528 : a 1618=true → (([4] : List (Fin 16)).any (fun k => r 1618 k && c 1610 k))=true)
    (v529 : a 1618=true → (([4, 12, 7] : List (Fin 16)).any (fun k => r 1618 k && c 1130 k))=true)
    (v530 : a 1618=true → (([8] : List (Fin 16)).any (fun k => r 1618 k && c 1563 k))=true)
    (v531 : a 1618=true → (([8, 11] : List (Fin 16)).any (fun k => r 1618 k && c 1810 k))=true)
    (v532 : a 1618=true → (([13] : List (Fin 16)).any (fun k => r 1618 k && c 602 k))=true)
    (v533 : a 1618=true → (([3, 4, 12, 7] : List (Fin 16)).any (fun k => r 1618 k && c 1126 k))=true)
    (v534 : a 1620=true → (([2] : List (Fin 16)).any (fun k => r 1620 k && c 1624 k))=true)
    (v535 : a 1620=true → (([8] : List (Fin 16)).any (fun k => r 1620 k && c 1565 k))=true)
    (v536 : a 1620=true → (([12] : List (Fin 16)).any (fun k => r 1620 k && c 1109 k))=true)
    (v537 : a 1622=true → (([0, 12] : List (Fin 16)).any (fun k => r 1622 k && c 1109 k))=true)
    (v538 : a 1622=true → (([4, 12, 7] : List (Fin 16)).any (fun k => r 1622 k && c 1126 k))=true)
    (v539 : a 1622=true → (([8] : List (Fin 16)).any (fun k => r 1622 k && c 1566 k))=true)
    (v540 : a 1634=true → (([0, 13] : List (Fin 16)).any (fun k => r 1634 k && c 616 k))=true)
    (v541 : a 1634=true → (([6] : List (Fin 16)).any (fun k => r 1634 k && c 1610 k))=true)
    (v542 : a 1634=true → (([8] : List (Fin 16)).any (fun k => r 1634 k && c 1579 k))=true)
    (v543 : a 1634=true → (([12] : List (Fin 16)).any (fun k => r 1634 k && c 1130 k))=true)
    (v544 : a 1634=true → (([3, 12] : List (Fin 16)).any (fun k => r 1634 k && c 1126 k))=true)
    (v545 : a 1638=true → (([0, 13] : List (Fin 16)).any (fun k => r 1638 k && c 620 k))=true)
    (v546 : a 1638=true → (([0] : List (Fin 16)).any (fun k => r 1638 k && c 1636 k))=true)
    (v547 : a 1638=true → (([2, 6] : List (Fin 16)).any (fun k => r 1638 k && c 1610 k))=true)
    (v548 : a 1638=true → (([2, 12] : List (Fin 16)).any (fun k => r 1638 k && c 1130 k))=true)
    (v549 : a 1638=true → (([12] : List (Fin 16)).any (fun k => r 1638 k && c 1126 k))=true)
    (v550 : a 1650=true → (([0, 3, 12] : List (Fin 16)).any (fun k => r 1650 k && c 1140 k))=true)
    (v551 : a 1650=true → (([8] : List (Fin 16)).any (fun k => r 1650 k && c 1594 k))=true)
    (v552 : a 1650=true → (([3, 4, 12] : List (Fin 16)).any (fun k => r 1650 k && c 1126 k))=true)
    (v553 : a 1652=true → (([2, 13, 6] : List (Fin 16)).any (fun k => r 1652 k && c 600 k))=true)
    (v554 : a 1652=true → (([2] : List (Fin 16)).any (fun k => r 1652 k && c 1656 k))=true)
    (v555 : a 1652=true → (([4] : List (Fin 16)).any (fun k => r 1652 k && c 1636 k))=true)
    (v556 : a 1652=true → (([12, 6] : List (Fin 16)).any (fun k => r 1652 k && c 1109 k))=true)
    (v557 : a 1652=true → (([8] : List (Fin 16)).any (fun k => r 1652 k && c 1596 k))=true)
    (v558 : a 1652=true → (([12] : List (Fin 16)).any (fun k => r 1652 k && c 1140 k))=true)
    (v559 : a 1812=true → (([2, 4, 7] : List (Fin 16)).any (fun k => r 1812 k && c 1896 k))=true)
    (v560 : a 1812=true → (([2, 10] : List (Fin 16)).any (fun k => r 1812 k && c 1624 k))=true)
    (v561 : a 1812=true → (([2] : List (Fin 16)).any (fun k => r 1812 k && c 1880 k))=true)
    (v562 : a 1812=true → (([4] : List (Fin 16)).any (fun k => r 1812 k && c 1861 k))=true)
    (v563 : a 1812=true → (([4, 12, 7] : List (Fin 16)).any (fun k => r 1812 k && c 1380 k))=true)
    (v564 : a 1812=true → (([10] : List (Fin 16)).any (fun k => r 1812 k && c 1565 k))=true)
    (v565 : a 1812=true → (([13] : List (Fin 16)).any (fun k => r 1812 k && c 796 k))=true)
    (v566 : a 1812=true → (([10, 12] : List (Fin 16)).any (fun k => r 1812 k && c 1109 k))=true)
    (v567 : a 1812=true → (([1, 2] : List (Fin 16)).any (fun k => r 1812 k && c 1810 k))=true)
    (v568 : a 1812=true → (([1, 10] : List (Fin 16)).any (fun k => r 1812 k && c 1566 k))=true)
    (v569 : a 1814=true → (([0, 4, 12, 7] : List (Fin 16)).any (fun k => r 1814 k && c 1380 k))=true)
    (v570 : a 1814=true → (([0, 10] : List (Fin 16)).any (fun k => r 1814 k && c 1565 k))=true)
    (v571 : a 1814=true → (([0, 13] : List (Fin 16)).any (fun k => r 1814 k && c 796 k))=true)
    (v572 : a 1814=true → (([2] : List (Fin 16)).any (fun k => r 1814 k && c 1810 k))=true)
    (v573 : a 1814=true → (([4] : List (Fin 16)).any (fun k => r 1814 k && c 1862 k))=true)
    (v574 : a 1814=true → (([10] : List (Fin 16)).any (fun k => r 1814 k && c 1566 k))=true)
    (v575 : a 1814=true → (([13] : List (Fin 16)).any (fun k => r 1814 k && c 790 k))=true)
    (v576 : a 1826=true → (([0, 13] : List (Fin 16)).any (fun k => r 1826 k && c 872 k))=true)
    (v577 : a 1826=true → (([0] : List (Fin 16)).any (fun k => r 1826 k && c 1896 k))=true)
    (v578 : a 1826=true → (([0, 3, 12] : List (Fin 16)).any (fun k => r 1826 k && c 1380 k))=true)
    (v579 : a 1826=true → (([10, 6] : List (Fin 16)).any (fun k => r 1826 k && c 1610 k))=true)
    (v580 : a 1826=true → (([6] : List (Fin 16)).any (fun k => r 1826 k && c 1859 k))=true)
    (v581 : a 1826=true → (([10] : List (Fin 16)).any (fun k => r 1826 k && c 1579 k))=true)
    (v582 : a 1826=true → (([13] : List (Fin 16)).any (fun k => r 1826 k && c 803 k))=true)
    (v583 : a 1826=true → (([10, 12] : List (Fin 16)).any (fun k => r 1826 k && c 1130 k))=true)
    (v584 : a 1826=true → (([5, 6] : List (Fin 16)).any (fun k => r 1826 k && c 1810 k))=true)
    (v585 : a 1830=true → (([2, 6] : List (Fin 16)).any (fun k => r 1830 k && c 1859 k))=true)
    (v586 : a 1842=true → (([0] : List (Fin 16)).any (fun k => r 1842 k && c 1904 k))=true)
    (v587 : a 1842=true → (([0, 3, 4, 12] : List (Fin 16)).any (fun k => r 1842 k && c 1380 k))=true)
    (v588 : a 1842=true → (([10, 4] : List (Fin 16)).any (fun k => r 1842 k && c 1579 k))=true)
    (v589 : a 1842=true → (([4, 13] : List (Fin 16)).any (fun k => r 1842 k && c 803 k))=true)
    (v590 : a 1842=true → (([10, 4, 12] : List (Fin 16)).any (fun k => r 1842 k && c 1130 k))=true)
    (v591 : a 1842=true → (([6] : List (Fin 16)).any (fun k => r 1842 k && c 1810 k))=true)
    (v592 : a 1842=true → (([10] : List (Fin 16)).any (fun k => r 1842 k && c 1594 k))=true)
    (v593 : a 1842=true → (([13] : List (Fin 16)).any (fun k => r 1842 k && c 818 k))=true)
    (v594 : a 1844=true → (([2, 10, 13, 6] : List (Fin 16)).any (fun k => r 1844 k && c 600 k))=true)
    (v595 : a 1844=true → (([4, 12] : List (Fin 16)).any (fun k => r 1844 k && c 1380 k))=true)
    (v596 : a 1874=true → (([0, 10, 13] : List (Fin 16)).any (fun k => r 1874 k && c 600 k))=true)
    (v597 : a 1874=true → (([0] : List (Fin 16)).any (fun k => r 1874 k && c 1880 k))=true)
    (v598 : a 1874=true → (([0, 3, 4, 13] : List (Fin 16)).any (fun k => r 1874 k && c 844 k))=true)
    (v599 : a 1874=true → (([10, 4, 13] : List (Fin 16)).any (fun k => r 1874 k && c 586 k))=true)
    (v600 : a 1874=true → (([4] : List (Fin 16)).any (fun k => r 1874 k && c 1859 k))=true)
    (v601 : a 1874=true → (([10, 4, 12, 7] : List (Fin 16)).any (fun k => r 1874 k && c 1130 k))=true)
    (v602 : a 1874=true → (([8] : List (Fin 16)).any (fun k => r 1874 k && c 1810 k))=true)
    (v603 : a 1874=true → (([10, 13] : List (Fin 16)).any (fun k => r 1874 k && c 602 k))=true)
    (v604 : a 1874=true → (([13] : List (Fin 16)).any (fun k => r 1874 k && c 850 k))=true)
    (v605 : a 1876=true → (([2, 10, 13] : List (Fin 16)).any (fun k => r 1876 k && c 600 k))=true)
    (v606 : a 1876=true → (([2, 10] : List (Fin 16)).any (fun k => r 1876 k && c 1624 k))=true)
    (v607 : a 1876=true → (([2] : List (Fin 16)).any (fun k => r 1876 k && c 1880 k))=true)
    (v608 : a 1876=true → (([4, 13] : List (Fin 16)).any (fun k => r 1876 k && c 844 k))=true)
    (v609 : a 1876=true → (([4] : List (Fin 16)).any (fun k => r 1876 k && c 1861 k))=true)
    (v610 : a 1876=true → (([4, 12, 7] : List (Fin 16)).any (fun k => r 1876 k && c 1380 k))=true)
    (v611 : a 1890=true → (([0, 13] : List (Fin 16)).any (fun k => r 1890 k && c 872 k))=true)
    (v612 : a 1890=true → (([0] : List (Fin 16)).any (fun k => r 1890 k && c 1896 k))=true)
    (v613 : a 1890=true → (([10, 6] : List (Fin 16)).any (fun k => r 1890 k && c 1610 k))=true)
    (v614 : a 1890=true → (([6] : List (Fin 16)).any (fun k => r 1890 k && c 1859 k))=true)
    (v615 : a 1890=true → (([10, 12] : List (Fin 16)).any (fun k => r 1890 k && c 1130 k))=true)
    (v616 : a 1890=true → (([8, 5, 6] : List (Fin 16)).any (fun k => r 1890 k && c 1810 k))=true)
    (v617 : a 1892=true → (([2, 10, 13] : List (Fin 16)).any (fun k => r 1892 k && c 616 k))=true)
    (v618 : a 1892=true → (([2] : List (Fin 16)).any (fun k => r 1892 k && c 1896 k))=true)
    (v619 : a 1892=true → (([10, 13, 6] : List (Fin 16)).any (fun k => r 1892 k && c 588 k))=true)
    (v620 : a 1892=true → (([13, 6] : List (Fin 16)).any (fun k => r 1892 k && c 844 k))=true)
    (v621 : a 1892=true → (([6] : List (Fin 16)).any (fun k => r 1892 k && c 1861 k))=true)
    (v622 : a 1892=true → (([10] : List (Fin 16)).any (fun k => r 1892 k && c 1636 k))=true)
    (v623 : a 1892=true → (([12] : List (Fin 16)).any (fun k => r 1892 k && c 1380 k))=true)
    (v624 : a 1892=true → (([8, 13, 5, 6] : List (Fin 16)).any (fun k => r 1892 k && c 796 k))=true)
    (v625 : a 1892=true → (([8, 1, 2, 13] : List (Fin 16)).any (fun k => r 1892 k && c 803 k))=true)
    (v626 : a 1892=true → (([1, 5, 6, 8, 13] : List (Fin 16)).any (fun k => r 1892 k && c 790 k))=true)
    : False := by
  simp only [List.any_cons,List.any_nil,Bool.or_false] at *
  bv_decide
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem price1910 : LocalCase zeroWord usedChart 15 := by
  classical
  intro t ht
  by_contra no
  have inside := narrow_bank t ht
  have nd := physical_read_once (by decide +kernel : zeroWord∈legalWords)
    (by decide +kernel : usedChart.card=8) ht
  have off93 := rejected t ht 93 (by decide +kernel)
  have off95 := rejected t ht 95 (by decide +kernel)
  have off107 := rejected t ht 107 (by decide +kernel)
  have off111 := rejected t ht 111 (by decide +kernel)
  have off123 := rejected t ht 123 (by decide +kernel)
  have off125 := rejected t ht 125 (by decide +kernel)
  have off126 := rejected t ht 126 (by decide +kernel)
  have off349 := rejected t ht 349 (by decide +kernel)
  have off363 := rejected t ht 363 (by decide +kernel)
  have off365 := rejected t ht 365 (by decide +kernel)
  have off366 := rejected t ht 366 (by decide +kernel)
  have off378 := rejected t ht 378 (by decide +kernel)
  have off380 := rejected t ht 380 (by decide +kernel)
  have off541 := rejected t ht 541 (by decide +kernel)
  have off543 := rejected t ht 543 (by decide +kernel)
  have off555 := rejected t ht 555 (by decide +kernel)
  have off559 := rejected t ht 559 (by decide +kernel)
  have off573 := rejected t ht 573 (by decide +kernel)
  have off574 := rejected t ht 574 (by decide +kernel)
  have off586 := rejected t ht 586 (by decide +kernel)
  have off588 := rejected t ht 588 (by decide +kernel)
  have off590 := rejected t ht 590 (by decide +kernel)
  have off600 := rejected t ht 600 (by decide +kernel)
  have off602 := rejected t ht 602 (by decide +kernel)
  have off616 := rejected t ht 616 (by decide +kernel)
  have off620 := rejected t ht 620 (by decide +kernel)
  have off632 := rejected t ht 632 (by decide +kernel)
  have off790 := rejected t ht 790 (by decide +kernel)
  have off796 := rejected t ht 796 (by decide +kernel)
  have off803 := rejected t ht 803 (by decide +kernel)
  have off818 := rejected t ht 818 (by decide +kernel)
  have off835 := rejected t ht 835 (by decide +kernel)
  have off839 := rejected t ht 839 (by decide +kernel)
  have off840 := rejected t ht 840 (by decide +kernel)
  have off844 := rejected t ht 844 (by decide +kernel)
  have off850 := rejected t ht 850 (by decide +kernel)
  have off872 := rejected t ht 872 (by decide +kernel)
  have off888 := rejected t ht 888 (by decide +kernel)
  have off1109 := rejected t ht 1109 (by decide +kernel)
  have off1126 := rejected t ht 1126 (by decide +kernel)
  have off1130 := rejected t ht 1130 (by decide +kernel)
  have off1140 := rejected t ht 1140 (by decide +kernel)
  have off1380 := rejected t ht 1380 (by decide +kernel)
  have off1563 := rejected t ht 1563 (by decide +kernel)
  have off1565 := rejected t ht 1565 (by decide +kernel)
  have off1566 := rejected t ht 1566 (by decide +kernel)
  have off1579 := rejected t ht 1579 (by decide +kernel)
  have off1594 := rejected t ht 1594 (by decide +kernel)
  have off1596 := rejected t ht 1596 (by decide +kernel)
  have off1607 := rejected t ht 1607 (by decide +kernel)
  have off1608 := rejected t ht 1608 (by decide +kernel)
  have off1610 := rejected t ht 1610 (by decide +kernel)
  have off1624 := rejected t ht 1624 (by decide +kernel)
  have off1636 := rejected t ht 1636 (by decide +kernel)
  have off1656 := rejected t ht 1656 (by decide +kernel)
  have off1810 := rejected t ht 1810 (by decide +kernel)
  have off1859 := rejected t ht 1859 (by decide +kernel)
  have off1861 := rejected t ht 1861 (by decide +kernel)
  have off1862 := rejected t ht 1862 (by decide +kernel)
  have off1880 := rejected t ht 1880 (by decide +kernel)
  have off1896 := rejected t ht 1896 (by decide +kernel)
  have off1904 := rejected t ht 1904 (by decide +kernel)
  obtain ⟨v0,dv0⟩ := escape cover0 g0 cert0 t ht no
  have alt0 := finiteOr5 (fun i => t.eval (input (board (g0 i)))) v0 dv0
  obtain ⟨v1,dv1⟩ := escape cover1 g1 cert1 t ht no
  have alt1 := finiteOr5 (fun i => t.eval (input (board (g1 i)))) v1 dv1
  obtain ⟨v2,dv2⟩ := escape cover2 g2 cert2 t ht no
  have alt2 := finiteOr4 (fun i => t.eval (input (board (g2 i)))) v2 dv2
  obtain ⟨v3,dv3⟩ := escape cover3 g3 cert3 t ht no
  have alt3 := finiteOr4 (fun i => t.eval (input (board (g3 i)))) v3 dv3
  obtain ⟨v4,dv4⟩ := escape cover4 g4 cert4 t ht no
  have alt4 := finiteOr15 (fun i => t.eval (input (board (g4 i)))) v4 dv4
  obtain ⟨v5,dv5⟩ := escape cover5 g5 cert5 t ht no
  have alt5 := finiteOr15 (fun i => t.eval (input (board (g5 i)))) v5 dv5
  obtain ⟨v6,dv6⟩ := escape cover6 g6 cert6 t ht no
  have alt6 := finiteOr15 (fun i => t.eval (input (board (g6 i)))) v6 dv6
  obtain ⟨v7,dv7⟩ := escape cover7 g7 cert7 t ht no
  have alt7 := finiteOr15 (fun i => t.eval (input (board (g7 i)))) v7 dv7
  obtain ⟨v8,dv8⟩ := escape cover8 g8 cert8 t ht no
  have alt8 := finiteOr22 (fun i => t.eval (input (board (g8 i)))) v8 dv8
  obtain ⟨v9,dv9⟩ := escape cover9 g9 cert9 t ht no
  have alt9 := finiteOr22 (fun i => t.eval (input (board (g9 i)))) v9 dv9
  obtain ⟨v10,dv10⟩ := escape cover10 g10 cert10 t ht no
  have alt10 := finiteOr19 (fun i => t.eval (input (board (g10 i)))) v10 dv10
  obtain ⟨v11,dv11⟩ := escape cover11 g11 cert11 t ht no
  have alt11 := finiteOr19 (fun i => t.eval (input (board (g11 i)))) v11 dv11
  obtain ⟨v12,dv12⟩ := escape cover12 g12 cert12 t ht no
  have alt12 := finiteOr19 (fun i => t.eval (input (board (g12 i)))) v12 dv12
  obtain ⟨v13,dv13⟩ := escape cover13 g13 cert13 t ht no
  have alt13 := finiteOr19 (fun i => t.eval (input (board (g13 i)))) v13 dv13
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
  · exact rowEdge natOf natOf t nd 585 1 5 (by decide)
  · exact rowEdge natOf natOf t nd 585 1 7 (by decide)
  · exact rowEdge natOf natOf t nd 585 1 11 (by decide)
  · exact rowEdge natOf natOf t nd 585 3 5 (by decide)
  · exact rowEdge natOf natOf t nd 585 3 7 (by decide)
  · exact rowEdge natOf natOf t nd 585 3 11 (by decide)
  · exact rowEdge natOf natOf t nd 585 3 14 (by decide)
  · exact rowEdge natOf natOf t nd 585 5 11 (by decide)
  · exact rowEdge natOf natOf t nd 585 7 14 (by decide)
  · exact rowEdge natOf natOf t nd 596 2 8 (by decide)
  · exact rowEdge natOf natOf t nd 596 2 11 (by decide)
  · exact rowEdge natOf natOf t nd 596 4 12 (by decide)
  · exact rowEdge natOf natOf t nd 598 2 8 (by decide)
  · exact rowEdge natOf natOf t nd 598 4 12 (by decide)
  · exact rowEdge natOf natOf t nd 610 0 12 (by decide)
  · exact rowEdge natOf natOf t nd 610 0 14 (by decide)
  · exact rowEdge natOf natOf t nd 610 6 8 (by decide)
  · exact rowEdge natOf natOf t nd 614 0 12 (by decide)
  · exact rowEdge natOf natOf t nd 614 6 8 (by decide)
  · exact rowEdge natOf natOf t nd 628 2 8 (by decide)
  · exact rowEdge natOf natOf t nd 628 4 12 (by decide)
  · exact rowEdge natOf natOf t nd 630 2 8 (by decide)
  · exact rowEdge natOf natOf t nd 630 4 12 (by decide)
  · exact rowEdge natOf natOf t nd 630 6 8 (by decide)
  · exact rowEdge natOf natOf t nd 806 0 2 (by decide)
  · exact rowEdge natOf natOf t nd 806 2 5 (by decide)
  · exact rowEdge natOf natOf t nd 806 2 6 (by decide)
  · exact rowEdge natOf natOf t nd 806 5 6 (by decide)
  · exact rowEdge natOf natOf t nd 806 5 10 (by decide)
  · exact rowEdge natOf natOf t nd 806 10 12 (by decide)
  · exact rowEdge natOf natOf t nd 820 1 2 (by decide)
  · exact rowEdge natOf natOf t nd 820 1 6 (by decide)
  · exact rowEdge natOf natOf t nd 820 1 10 (by decide)
  · exact rowEdge natOf natOf t nd 820 2 6 (by decide)
  · exact rowEdge natOf natOf t nd 820 2 10 (by decide)
  · exact rowEdge natOf natOf t nd 820 4 6 (by decide)
  · exact rowEdge natOf natOf t nd 820 4 12 (by decide)
  · exact rowEdge natOf natOf t nd 820 6 12 (by decide)
  · exact rowEdge natOf natOf t nd 820 10 12 (by decide)
  · exact rowEdge natOf natOf t nd 866 0 12 (by decide)
  · exact rowEdge natOf natOf t nd 866 6 8 (by decide)
  · exact rowEdge natOf natOf t nd 868 1 6 (by decide)
  · exact rowEdge natOf natOf t nd 868 1 10 (by decide)
  · exact rowEdge natOf natOf t nd 868 2 5 (by decide)
  · exact rowEdge natOf natOf t nd 868 2 6 (by decide)
  · exact rowEdge natOf natOf t nd 868 2 12 (by decide)
  · exact rowEdge natOf natOf t nd 868 6 8 (by decide)
  · exact rowEdge natOf natOf t nd 868 6 12 (by decide)
  · exact rowEdge natOf natOf t nd 868 8 10 (by decide)
  · exact rowEdge natOf natOf t nd 868 10 12 (by decide)
  · exact rowEdge natOf natOf t nd 882 0 12 (by decide)
  · exact rowEdge natOf natOf t nd 1110 0 2 (by decide)
  · exact rowEdge natOf natOf t nd 1110 0 4 (by decide)
  · exact rowEdge natOf natOf t nd 1110 0 7 (by decide)
  · exact rowEdge natOf natOf t nd 1110 0 8 (by decide)
  · exact rowEdge natOf natOf t nd 1110 4 7 (by decide)
  · exact rowEdge natOf natOf t nd 1110 7 13 (by decide)
  · exact rowEdge natOf natOf t nd 1110 8 13 (by decide)
  · exact rowEdge natOf natOf t nd 1138 0 4 (by decide)
  · exact rowEdge natOf natOf t nd 1138 3 4 (by decide)
  · exact rowEdge natOf natOf t nd 1138 4 6 (by decide)
  · exact rowEdge natOf natOf t nd 1138 8 13 (by decide)
  · exact rowEdge natOf natOf t nd 1302 0 2 (by decide)
  · exact rowEdge natOf natOf t nd 1302 2 7 (by decide)
  · exact rowEdge natOf natOf t nd 1302 7 10 (by decide)
  · exact rowEdge natOf natOf t nd 1302 7 13 (by decide)
  · exact rowEdge natOf natOf t nd 1318 0 2 (by decide)
  · exact rowEdge natOf natOf t nd 1318 0 5 (by decide)
  · exact rowEdge natOf natOf t nd 1318 5 10 (by decide)
  · exact rowEdge natOf natOf t nd 1318 5 13 (by decide)
  · exact rowEdge natOf natOf t nd 1330 3 6 (by decide)
  · exact rowEdge natOf natOf t nd 1330 3 10 (by decide)
  · exact rowEdge natOf natOf t nd 1330 3 13 (by decide)
  · exact rowEdge natOf natOf t nd 1330 4 6 (by decide)
  · exact rowEdge natOf natOf t nd 1332 1 4 (by decide)
  · exact rowEdge natOf natOf t nd 1332 1 10 (by decide)
  · exact rowEdge natOf natOf t nd 1332 1 13 (by decide)
  · exact rowEdge natOf natOf t nd 1332 4 6 (by decide)
  · exact rowEdge natOf natOf t nd 1334 0 2 (by decide)
  · exact rowEdge natOf natOf t nd 1334 4 6 (by decide)
  · exact rowEdge natOf natOf t nd 1364 1 4 (by decide)
  · exact rowEdge natOf natOf t nd 1364 1 13 (by decide)
  · exact rowEdge natOf natOf t nd 1364 2 4 (by decide)
  · exact rowEdge natOf natOf t nd 1364 2 7 (by decide)
  · exact rowEdge natOf natOf t nd 1364 2 10 (by decide)
  · exact rowEdge natOf natOf t nd 1364 2 13 (by decide)
  · exact rowEdge natOf natOf t nd 1364 4 7 (by decide)
  · exact rowEdge natOf natOf t nd 1364 4 10 (by decide)
  · exact rowEdge natOf natOf t nd 1364 4 13 (by decide)
  · exact rowEdge natOf natOf t nd 1364 7 10 (by decide)
  · exact rowEdge natOf natOf t nd 1364 7 13 (by decide)
  · exact rowEdge natOf natOf t nd 1364 8 10 (by decide)
  · exact rowEdge natOf natOf t nd 1364 10 13 (by decide)
  · exact rowEdge natOf natOf t nd 1378 0 3 (by decide)
  · exact rowEdge natOf natOf t nd 1378 0 5 (by decide)
  · exact rowEdge natOf natOf t nd 1378 0 6 (by decide)
  · exact rowEdge natOf natOf t nd 1378 0 10 (by decide)
  · exact rowEdge natOf natOf t nd 1378 0 13 (by decide)
  · exact rowEdge natOf natOf t nd 1378 3 6 (by decide)
  · exact rowEdge natOf natOf t nd 1378 3 10 (by decide)
  · exact rowEdge natOf natOf t nd 1378 3 13 (by decide)
  · exact rowEdge natOf natOf t nd 1378 5 13 (by decide)
  · exact rowEdge natOf natOf t nd 1378 6 10 (by decide)
  · exact rowEdge natOf natOf t nd 1378 6 13 (by decide)
  · exact rowEdge natOf natOf t nd 1378 8 10 (by decide)
  · exact rowEdge natOf natOf t nd 1382 0 2 (by decide)
  · exact rowEdge natOf natOf t nd 1382 0 5 (by decide)
  · exact rowEdge natOf natOf t nd 1382 0 6 (by decide)
  · exact rowEdge natOf natOf t nd 1382 0 10 (by decide)
  · exact rowEdge natOf natOf t nd 1382 0 13 (by decide)
  · exact rowEdge natOf natOf t nd 1382 5 13 (by decide)
  · exact rowEdge natOf natOf t nd 1382 6 10 (by decide)
  · exact rowEdge natOf natOf t nd 1382 6 13 (by decide)
  · exact rowEdge natOf natOf t nd 1382 8 10 (by decide)
  · exact rowEdge natOf natOf t nd 1396 2 4 (by decide)
  · exact rowEdge natOf natOf t nd 1396 2 13 (by decide)
  · exact rowEdge natOf natOf t nd 1396 4 6 (by decide)
  · exact rowEdge natOf natOf t nd 1396 4 10 (by decide)
  · exact rowEdge natOf natOf t nd 1396 4 13 (by decide)
  · exact rowEdge natOf natOf t nd 1396 10 13 (by decide)
  · exact rowEdge natOf natOf t nd 1618 0 4 (by decide)
  · exact rowEdge natOf natOf t nd 1618 0 7 (by decide)
  · exact rowEdge natOf natOf t nd 1618 0 8 (by decide)
  · exact rowEdge natOf natOf t nd 1618 3 4 (by decide)
  · exact rowEdge natOf natOf t nd 1618 4 8 (by decide)
  · exact rowEdge natOf natOf t nd 1618 7 13 (by decide)
  · exact rowEdge natOf natOf t nd 1618 8 13 (by decide)
  · exact rowEdge natOf natOf t nd 1618 12 13 (by decide)
  · exact rowEdge natOf natOf t nd 1620 2 8 (by decide)
  · exact rowEdge natOf natOf t nd 1634 6 8 (by decide)
  · exact rowEdge natOf natOf t nd 1652 2 8 (by decide)
  · exact rowEdge natOf natOf t nd 1652 12 13 (by decide)
  · exact rowEdge natOf natOf t nd 1812 1 2 (by decide)
  · exact rowEdge natOf natOf t nd 1812 1 4 (by decide)
  · exact rowEdge natOf natOf t nd 1812 1 10 (by decide)
  · exact rowEdge natOf natOf t nd 1812 1 13 (by decide)
  · exact rowEdge natOf natOf t nd 1812 2 4 (by decide)
  · exact rowEdge natOf natOf t nd 1812 2 7 (by decide)
  · exact rowEdge natOf natOf t nd 1812 2 10 (by decide)
  · exact rowEdge natOf natOf t nd 1812 2 13 (by decide)
  · exact rowEdge natOf natOf t nd 1812 4 10 (by decide)
  · exact rowEdge natOf natOf t nd 1812 7 10 (by decide)
  · exact rowEdge natOf natOf t nd 1812 10 13 (by decide)
  · exact rowEdge natOf natOf t nd 1812 12 13 (by decide)
  · exact rowEdge natOf natOf t nd 1814 0 2 (by decide)
  · exact rowEdge natOf natOf t nd 1814 2 4 (by decide)
  · exact rowEdge natOf natOf t nd 1814 2 10 (by decide)
  · exact rowEdge natOf natOf t nd 1814 2 13 (by decide)
  · exact rowEdge natOf natOf t nd 1814 4 10 (by decide)
  · exact rowEdge natOf natOf t nd 1814 7 10 (by decide)
  · exact rowEdge natOf natOf t nd 1814 10 13 (by decide)
  · exact rowEdge natOf natOf t nd 1814 12 13 (by decide)
  · exact rowEdge natOf natOf t nd 1826 0 5 (by decide)
  · exact rowEdge natOf natOf t nd 1826 0 6 (by decide)
  · exact rowEdge natOf natOf t nd 1826 0 10 (by decide)
  · exact rowEdge natOf natOf t nd 1826 0 13 (by decide)
  · exact rowEdge natOf natOf t nd 1826 3 6 (by decide)
  · exact rowEdge natOf natOf t nd 1826 3 10 (by decide)
  · exact rowEdge natOf natOf t nd 1826 5 6 (by decide)
  · exact rowEdge natOf natOf t nd 1826 5 10 (by decide)
  · exact rowEdge natOf natOf t nd 1826 5 13 (by decide)
  · exact rowEdge natOf natOf t nd 1826 6 10 (by decide)
  · exact rowEdge natOf natOf t nd 1826 6 13 (by decide)
  · exact rowEdge natOf natOf t nd 1826 12 13 (by decide)
  · exact rowEdge natOf natOf t nd 1842 0 6 (by decide)
  · exact rowEdge natOf natOf t nd 1842 0 10 (by decide)
  · exact rowEdge natOf natOf t nd 1842 0 13 (by decide)
  · exact rowEdge natOf natOf t nd 1842 3 6 (by decide)
  · exact rowEdge natOf natOf t nd 1842 3 10 (by decide)
  · exact rowEdge natOf natOf t nd 1842 4 6 (by decide)
  · exact rowEdge natOf natOf t nd 1842 6 10 (by decide)
  · exact rowEdge natOf natOf t nd 1842 6 13 (by decide)
  · exact rowEdge natOf natOf t nd 1842 12 13 (by decide)
  · exact rowEdge natOf natOf t nd 1844 12 13 (by decide)
  · exact rowEdge natOf natOf t nd 1874 0 4 (by decide)
  · exact rowEdge natOf natOf t nd 1874 0 7 (by decide)
  · exact rowEdge natOf natOf t nd 1874 0 8 (by decide)
  · exact rowEdge natOf natOf t nd 1874 8 10 (by decide)
  · exact rowEdge natOf natOf t nd 1874 8 13 (by decide)
  · exact rowEdge natOf natOf t nd 1874 12 13 (by decide)
  · exact rowEdge natOf natOf t nd 1876 2 7 (by decide)
  · exact rowEdge natOf natOf t nd 1876 12 13 (by decide)
  · exact rowEdge natOf natOf t nd 1892 1 6 (by decide)
  · exact rowEdge natOf natOf t nd 1892 2 6 (by decide)
  · exact rowEdge natOf natOf t nd 1892 2 12 (by decide)
  · exact rowEdge natOf natOf t nd 1892 6 12 (by decide)
  · exact rowEdge natOf natOf t nd 1892 8 10 (by decide)
  · exact rowEdge natOf natOf t nd 1892 10 12 (by decide)
  · exact rowEdge natOf natOf t nd 1892 12 13 (by decide)
  · exact colEdge natOf natOf t nd 616 0 7 (by decide)
  · exact colEdge natOf natOf t nd 616 2 7 (by decide)
  · exact colEdge natOf natOf t nd 616 4 7 (by decide)
  · exact colEdge natOf natOf t nd 616 7 10 (by decide)
  · exact colEdge natOf natOf t nd 616 7 13 (by decide)
  · exact colEdge natOf natOf t nd 872 0 2 (by decide)
  · exact colEdge natOf natOf t nd 872 2 13 (by decide)
  · exact colEdge natOf natOf t nd 1896 0 2 (by decide)
  · exact colEdge natOf natOf t nd 1896 0 4 (by decide)
  · exact colEdge natOf natOf t nd 600 0 5 (by decide)
  · exact colEdge natOf natOf t nd 600 2 5 (by decide)
  · exact colEdge natOf natOf t nd 600 5 6 (by decide)
  · exact colEdge natOf natOf t nd 600 5 10 (by decide)
  · exact colEdge natOf natOf t nd 600 5 13 (by decide)
  · exact colEdge natOf natOf t nd 1624 0 2 (by decide)
  · exact colEdge natOf natOf t nd 1624 0 10 (by decide)
  · exact colEdge natOf natOf t nd 1880 0 2 (by decide)
  · exact colEdge natOf natOf t nd 588 0 3 (by decide)
  · exact colEdge natOf natOf t nd 588 3 4 (by decide)
  · exact colEdge natOf natOf t nd 588 3 6 (by decide)
  · exact colEdge natOf natOf t nd 588 3 10 (by decide)
  · exact colEdge natOf natOf t nd 588 3 13 (by decide)
  · exact colEdge natOf natOf t nd 844 0 6 (by decide)
  · exact colEdge natOf natOf t nd 844 0 13 (by decide)
  · exact colEdge natOf natOf t nd 844 3 11 (by decide)
  · exact colEdge natOf natOf t nd 844 4 6 (by decide)
  · exact colEdge natOf natOf t nd 844 4 13 (by decide)
  · exact colEdge natOf natOf t nd 844 6 13 (by decide)
  · exact colEdge natOf natOf t nd 1861 0 6 (by decide)
  · exact colEdge natOf natOf t nd 1861 4 6 (by decide)
  · exact colEdge natOf natOf t nd 620 0 10 (by decide)
  · exact colEdge natOf natOf t nd 620 4 10 (by decide)
  · exact colEdge natOf natOf t nd 620 10 13 (by decide)
  · exact colEdge natOf natOf t nd 1636 0 10 (by decide)
  · exact colEdge natOf natOf t nd 1636 4 10 (by decide)
  · exact colEdge natOf natOf t nd 1380 0 4 (by decide)
  · exact colEdge natOf natOf t nd 1380 0 7 (by decide)
  · exact colEdge natOf natOf t nd 1380 0 12 (by decide)
  · exact colEdge natOf natOf t nd 1380 0 14 (by decide)
  · exact colEdge natOf natOf t nd 1380 3 4 (by decide)
  · exact colEdge natOf natOf t nd 1380 4 12 (by decide)
  · exact colEdge natOf natOf t nd 1380 7 14 (by decide)
  · exact colEdge natOf natOf t nd 1565 0 10 (by decide)
  · exact colEdge natOf natOf t nd 796 0 6 (by decide)
  · exact colEdge natOf natOf t nd 796 0 8 (by decide)
  · exact colEdge natOf natOf t nd 796 0 13 (by decide)
  · exact colEdge natOf natOf t nd 796 5 11 (by decide)
  · exact colEdge natOf natOf t nd 796 5 13 (by decide)
  · exact colEdge natOf natOf t nd 796 6 13 (by decide)
  · exact colEdge natOf natOf t nd 796 8 13 (by decide)
  · exact colEdge natOf natOf t nd 1109 0 6 (by decide)
  · exact colEdge natOf natOf t nd 1109 0 10 (by decide)
  · exact colEdge natOf natOf t nd 1109 0 12 (by decide)
  · exact colEdge natOf natOf t nd 1109 3 10 (by decide)
  · exact colEdge natOf natOf t nd 1109 3 14 (by decide)
  · exact colEdge natOf natOf t nd 1109 6 10 (by decide)
  · exact colEdge natOf natOf t nd 1109 6 12 (by decide)
  · exact colEdge natOf natOf t nd 1109 10 12 (by decide)
  · exact colEdge natOf natOf t nd 349 0 13 (by decide)
  · exact colEdge natOf natOf t nd 349 3 5 (by decide)
  · exact colEdge natOf natOf t nd 349 5 11 (by decide)
  · exact colEdge natOf natOf t nd 349 6 13 (by decide)
  · exact colEdge natOf natOf t nd 349 12 13 (by decide)
  · exact colEdge natOf natOf t nd 1140 0 10 (by decide)
  · exact colEdge natOf natOf t nd 1140 3 7 (by decide)
  · exact colEdge natOf natOf t nd 1140 3 14 (by decide)
  · exact colEdge natOf natOf t nd 1140 7 14 (by decide)
  · exact colEdge natOf natOf t nd 1140 10 12 (by decide)
  · exact colEdge natOf natOf t nd 380 12 13 (by decide)
  · exact colEdge natOf natOf t nd 586 1 2 (by decide)
  · exact colEdge natOf natOf t nd 586 1 4 (by decide)
  · exact colEdge natOf natOf t nd 586 1 6 (by decide)
  · exact colEdge natOf natOf t nd 586 1 10 (by decide)
  · exact colEdge natOf natOf t nd 586 1 13 (by decide)
  · exact colEdge natOf natOf t nd 586 4 6 (by decide)
  · exact colEdge natOf natOf t nd 586 6 13 (by decide)
  · exact colEdge natOf natOf t nd 1610 2 4 (by decide)
  · exact colEdge natOf natOf t nd 1610 4 6 (by decide)
  · exact colEdge natOf natOf t nd 1610 4 10 (by decide)
  · exact colEdge natOf natOf t nd 1859 2 4 (by decide)
  · exact colEdge natOf natOf t nd 1859 4 6 (by decide)
  · exact colEdge natOf natOf t nd 1579 4 10 (by decide)
  · exact colEdge natOf natOf t nd 803 1 11 (by decide)
  · exact colEdge natOf natOf t nd 803 1 13 (by decide)
  · exact colEdge natOf natOf t nd 803 2 4 (by decide)
  · exact colEdge natOf natOf t nd 803 2 13 (by decide)
  · exact colEdge natOf natOf t nd 803 4 8 (by decide)
  · exact colEdge natOf natOf t nd 803 4 13 (by decide)
  · exact colEdge natOf natOf t nd 803 8 13 (by decide)
  · exact colEdge natOf natOf t nd 1130 1 7 (by decide)
  · exact colEdge natOf natOf t nd 1130 2 4 (by decide)
  · exact colEdge natOf natOf t nd 1130 2 10 (by decide)
  · exact colEdge natOf natOf t nd 1130 2 12 (by decide)
  · exact colEdge natOf natOf t nd 1130 4 10 (by decide)
  · exact colEdge natOf natOf t nd 1130 4 12 (by decide)
  · exact colEdge natOf natOf t nd 1130 7 10 (by decide)
  · exact colEdge natOf natOf t nd 1130 7 14 (by decide)
  · exact colEdge natOf natOf t nd 1130 10 12 (by decide)
  · exact colEdge natOf natOf t nd 363 2 13 (by decide)
  · exact colEdge natOf natOf t nd 363 12 13 (by decide)
  · exact colEdge natOf natOf t nd 1810 1 6 (by decide)
  · exact colEdge natOf natOf t nd 1810 1 11 (by decide)
  · exact colEdge natOf natOf t nd 1810 2 5 (by decide)
  · exact colEdge natOf natOf t nd 1810 2 6 (by decide)
  · exact colEdge natOf natOf t nd 1810 2 8 (by decide)
  · exact colEdge natOf natOf t nd 1810 2 11 (by decide)
  · exact colEdge natOf natOf t nd 1810 6 8 (by decide)
  · exact colEdge natOf natOf t nd 602 2 13 (by decide)
  · exact colEdge natOf natOf t nd 602 6 10 (by decide)
  · exact colEdge natOf natOf t nd 602 6 13 (by decide)
  · exact colEdge natOf natOf t nd 602 10 13 (by decide)
  · exact colEdge natOf natOf t nd 850 2 13 (by decide)
  · exact colEdge natOf natOf t nd 850 6 13 (by decide)
  · exact colEdge natOf natOf t nd 1594 8 10 (by decide)
  · exact colEdge natOf natOf t nd 818 1 5 (by decide)
  · exact colEdge natOf natOf t nd 818 1 11 (by decide)
  · exact colEdge natOf natOf t nd 818 2 13 (by decide)
  · exact colEdge natOf natOf t nd 818 5 11 (by decide)
  · exact colEdge natOf natOf t nd 818 8 13 (by decide)
  · exact colEdge natOf natOf t nd 559 8 10 (by decide)
  · exact colEdge natOf natOf t nd 1126 3 7 (by decide)
  · exact colEdge natOf natOf t nd 1126 3 14 (by decide)
  · exact colEdge natOf natOf t nd 1126 4 10 (by decide)
  · exact colEdge natOf natOf t nd 1126 7 14 (by decide)
  · exact colEdge natOf natOf t nd 1126 10 12 (by decide)
  · exact colEdge natOf natOf t nd 366 12 13 (by decide)
  · exact colEdge natOf natOf t nd 1566 8 10 (by decide)
  · exact colEdge natOf natOf t nd 790 1 11 (by decide)
  · exact colEdge natOf natOf t nd 790 5 11 (by decide)
  · exact colEdge natOf natOf t nd 790 6 13 (by decide)
  · exact colEdge natOf natOf t nd 790 8 13 (by decide)
  · exact colEdge natOf natOf t nd 95 12 13 (by decide)
  · intro yes
    exact oneCell t inside 585 1608 [14] (by decide +kernel) yes off1608
  · intro yes
    exact oneCell t inside 585 840 [11] (by decide +kernel) yes off840
  · intro yes
    exact oneCell t inside 585 616 [7] (by decide +kernel) yes off616
  · intro yes
    exact oneCell t inside 585 600 [5] (by decide +kernel) yes off600
  · intro yes
    exact oneCell t inside 585 588 [3] (by decide +kernel) yes off588
  · intro yes
    exact oneCell t inside 585 586 [1] (by decide +kernel) yes off586
  · intro yes
    exact oneCell t inside 596 600 [2] (by decide +kernel) yes off600
  · intro yes
    exact oneCell t inside 596 588 [4] (by decide +kernel) yes off588
  · intro yes
    exact oneCell t inside 596 844 [11, 4] (by decide +kernel) yes off844
  · intro yes
    exact oneCell t inside 596 541 [8] (by decide +kernel) yes off541
  · intro yes
    exact oneCell t inside 596 796 [8, 11] (by decide +kernel) yes off796
  · intro yes
    exact oneCell t inside 596 93 [12] (by decide +kernel) yes off93
  · intro yes
    exact oneCell t inside 596 1109 [12, 14] (by decide +kernel) yes off1109
  · intro yes
    exact oneCell t inside 596 349 [11, 12] (by decide +kernel) yes off349
  · intro yes
    exact oneCell t inside 596 1140 [12, 14, 7] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 598 1140 [0, 12, 14, 7] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 598 602 [2] (by decide +kernel) yes off602
  · intro yes
    exact oneCell t inside 598 590 [4] (by decide +kernel) yes off590
  · intro yes
    exact oneCell t inside 598 543 [8] (by decide +kernel) yes off543
  · intro yes
    exact oneCell t inside 598 790 [8, 11] (by decide +kernel) yes off790
  · intro yes
    exact oneCell t inside 598 95 [12] (by decide +kernel) yes off95
  · intro yes
    exact oneCell t inside 610 616 [0] (by decide +kernel) yes off616
  · intro yes
    exact oneCell t inside 610 586 [6] (by decide +kernel) yes off586
  · intro yes
    exact oneCell t inside 610 555 [8] (by decide +kernel) yes off555
  · intro yes
    exact oneCell t inside 610 803 [8, 11] (by decide +kernel) yes off803
  · intro yes
    exact oneCell t inside 610 107 [12] (by decide +kernel) yes off107
  · intro yes
    exact oneCell t inside 610 1130 [12, 14] (by decide +kernel) yes off1130
  · intro yes
    exact oneCell t inside 614 620 [0] (by decide +kernel) yes off620
  · intro yes
    exact oneCell t inside 614 586 [2, 6] (by decide +kernel) yes off586
  · intro yes
    exact oneCell t inside 614 590 [6] (by decide +kernel) yes off590
  · intro yes
    exact oneCell t inside 614 559 [8] (by decide +kernel) yes off559
  · intro yes
    exact oneCell t inside 614 111 [12] (by decide +kernel) yes off111
  · intro yes
    exact oneCell t inside 614 1126 [12, 14] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 626 616 [0, 4] (by decide +kernel) yes off616
  · intro yes
    exact oneCell t inside 626 349 [0, 3, 6, 11, 12] (by decide +kernel) yes off349
  · intro yes
    exact oneCell t inside 626 803 [8, 11, 4] (by decide +kernel) yes off803
  · intro yes
    exact oneCell t inside 626 602 [6] (by decide +kernel) yes off602
  · intro yes
    exact oneCell t inside 626 818 [8, 11] (by decide +kernel) yes off818
  · intro yes
    exact oneCell t inside 628 600 [2, 6] (by decide +kernel) yes off600
  · intro yes
    exact oneCell t inside 628 632 [2] (by decide +kernel) yes off632
  · intro yes
    exact oneCell t inside 628 620 [4] (by decide +kernel) yes off620
  · intro yes
    exact oneCell t inside 628 1109 [12, 6, 14] (by decide +kernel) yes off1109
  · intro yes
    exact oneCell t inside 628 573 [8] (by decide +kernel) yes off573
  · intro yes
    exact oneCell t inside 628 125 [12] (by decide +kernel) yes off125
  · intro yes
    exact oneCell t inside 628 1140 [12, 14] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 628 1130 [1, 2, 4, 12, 14] (by decide +kernel) yes off1130
  · intro yes
    exact oneCell t inside 630 620 [0, 4] (by decide +kernel) yes off620
  · intro yes
    exact oneCell t inside 630 602 [2, 6] (by decide +kernel) yes off602
  · intro yes
    exact oneCell t inside 630 590 [4, 6] (by decide +kernel) yes off590
  · intro yes
    exact oneCell t inside 630 574 [8] (by decide +kernel) yes off574
  · intro yes
    exact oneCell t inside 630 126 [12] (by decide +kernel) yes off126
  · intro yes
    exact oneCell t inside 806 616 [0, 2, 10] (by decide +kernel) yes off616
  · intro yes
    exact oneCell t inside 806 588 [0, 10, 6] (by decide +kernel) yes off588
  · intro yes
    exact oneCell t inside 806 620 [0, 10] (by decide +kernel) yes off620
  · intro yes
    exact oneCell t inside 806 803 [2] (by decide +kernel) yes off803
  · intro yes
    exact oneCell t inside 806 363 [2, 12] (by decide +kernel) yes off363
  · intro yes
    exact oneCell t inside 806 839 [6] (by decide +kernel) yes off839
  · intro yes
    exact oneCell t inside 806 559 [10] (by decide +kernel) yes off559
  · intro yes
    exact oneCell t inside 806 366 [12] (by decide +kernel) yes off366
  · intro yes
    exact oneCell t inside 806 790 [5, 6] (by decide +kernel) yes off790
  · intro yes
    exact oneCell t inside 820 616 [2, 10, 4] (by decide +kernel) yes off616
  · intro yes
    exact oneCell t inside 820 888 [2] (by decide +kernel) yes off888
  · intro yes
    exact oneCell t inside 820 588 [10, 4, 6] (by decide +kernel) yes off588
  · intro yes
    exact oneCell t inside 820 844 [4, 6] (by decide +kernel) yes off844
  · intro yes
    exact oneCell t inside 820 796 [6] (by decide +kernel) yes off796
  · intro yes
    exact oneCell t inside 820 349 [12, 6] (by decide +kernel) yes off349
  · intro yes
    exact oneCell t inside 820 573 [10] (by decide +kernel) yes off573
  · intro yes
    exact oneCell t inside 820 380 [12] (by decide +kernel) yes off380
  · intro yes
    exact oneCell t inside 820 818 [1, 2] (by decide +kernel) yes off818
  · intro yes
    exact oneCell t inside 822 796 [0, 6] (by decide +kernel) yes off796
  · intro yes
    exact oneCell t inside 822 803 [2, 4] (by decide +kernel) yes off803
  · intro yes
    exact oneCell t inside 822 602 [2, 10, 6] (by decide +kernel) yes off602
  · intro yes
    exact oneCell t inside 822 850 [2, 6] (by decide +kernel) yes off850
  · intro yes
    exact oneCell t inside 822 818 [2] (by decide +kernel) yes off818
  · intro yes
    exact oneCell t inside 822 790 [6] (by decide +kernel) yes off790
  · intro yes
    exact oneCell t inside 852 844 [4] (by decide +kernel) yes off844
  · intro yes
    exact oneCell t inside 852 796 [8] (by decide +kernel) yes off796
  · intro yes
    exact oneCell t inside 852 349 [12] (by decide +kernel) yes off349
  · intro yes
    exact oneCell t inside 854 844 [0, 4] (by decide +kernel) yes off844
  · intro yes
    exact oneCell t inside 854 796 [0, 8] (by decide +kernel) yes off796
  · intro yes
    exact oneCell t inside 854 349 [0, 12] (by decide +kernel) yes off349
  · intro yes
    exact oneCell t inside 854 602 [2, 10] (by decide +kernel) yes off602
  · intro yes
    exact oneCell t inside 854 850 [2] (by decide +kernel) yes off850
  · intro yes
    exact oneCell t inside 854 790 [8] (by decide +kernel) yes off790
  · intro yes
    exact oneCell t inside 866 872 [0] (by decide +kernel) yes off872
  · intro yes
    exact oneCell t inside 866 586 [10, 6] (by decide +kernel) yes off586
  · intro yes
    exact oneCell t inside 866 835 [6] (by decide +kernel) yes off835
  · intro yes
    exact oneCell t inside 866 803 [8] (by decide +kernel) yes off803
  · intro yes
    exact oneCell t inside 866 363 [12] (by decide +kernel) yes off363
  · intro yes
    exact oneCell t inside 866 818 [8, 5] (by decide +kernel) yes off818
  · intro yes
    exact oneCell t inside 868 616 [2, 10] (by decide +kernel) yes off616
  · intro yes
    exact oneCell t inside 868 872 [2] (by decide +kernel) yes off872
  · intro yes
    exact oneCell t inside 868 588 [10, 6] (by decide +kernel) yes off588
  · intro yes
    exact oneCell t inside 868 844 [6] (by decide +kernel) yes off844
  · intro yes
    exact oneCell t inside 868 620 [10] (by decide +kernel) yes off620
  · intro yes
    exact oneCell t inside 868 365 [12] (by decide +kernel) yes off365
  · intro yes
    exact oneCell t inside 868 1380 [12, 14] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 868 796 [8, 5, 6] (by decide +kernel) yes off796
  · intro yes
    exact oneCell t inside 868 349 [12, 5, 6] (by decide +kernel) yes off349
  · intro yes
    exact oneCell t inside 868 803 [8, 1, 2] (by decide +kernel) yes off803
  · intro yes
    exact oneCell t inside 868 818 [8, 1, 2, 5] (by decide +kernel) yes off818
  · intro yes
    exact oneCell t inside 868 790 [8, 1, 5, 6] (by decide +kernel) yes off790
  · intro yes
    exact oneCell t inside 870 586 [2, 10, 6] (by decide +kernel) yes off586
  · intro yes
    exact oneCell t inside 870 366 [12] (by decide +kernel) yes off366
  · intro yes
    exact oneCell t inside 882 888 [0] (by decide +kernel) yes off888
  · intro yes
    exact oneCell t inside 882 803 [8, 4] (by decide +kernel) yes off803
  · intro yes
    exact oneCell t inside 882 602 [10, 6] (by decide +kernel) yes off602
  · intro yes
    exact oneCell t inside 882 850 [6] (by decide +kernel) yes off850
  · intro yes
    exact oneCell t inside 882 818 [8] (by decide +kernel) yes off818
  · intro yes
    exact oneCell t inside 882 378 [12] (by decide +kernel) yes off378
  · intro yes
    exact oneCell t inside 884 600 [2, 10, 6] (by decide +kernel) yes off600
  · intro yes
    exact oneCell t inside 884 380 [12] (by decide +kernel) yes off380
  · intro yes
    exact oneCell t inside 884 818 [8, 1, 2] (by decide +kernel) yes off818
  · intro yes
    exact oneCell t inside 1110 600 [0, 2, 13] (by decide +kernel) yes off600
  · intro yes
    exact oneCell t inside 1110 1109 [0] (by decide +kernel) yes off1109
  · intro yes
    exact oneCell t inside 1110 586 [2, 4, 13] (by decide +kernel) yes off586
  · intro yes
    exact oneCell t inside 1110 1130 [2, 4, 7] (by decide +kernel) yes off1130
  · intro yes
    exact oneCell t inside 1110 1607 [4] (by decide +kernel) yes off1607
  · intro yes
    exact oneCell t inside 1110 1126 [4, 7] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1110 1566 [8] (by decide +kernel) yes off1566
  · intro yes
    exact oneCell t inside 1110 95 [13] (by decide +kernel) yes off95
  · intro yes
    exact oneCell t inside 1138 600 [0, 13, 6] (by decide +kernel) yes off600
  · intro yes
    exact oneCell t inside 1138 1656 [0] (by decide +kernel) yes off1656
  · intro yes
    exact oneCell t inside 1138 1140 [0, 3] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 1138 586 [4, 13, 6] (by decide +kernel) yes off586
  · intro yes
    exact oneCell t inside 1138 1130 [4] (by decide +kernel) yes off1130
  · intro yes
    exact oneCell t inside 1138 1810 [8, 11, 6] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1138 602 [13, 6] (by decide +kernel) yes off602
  · intro yes
    exact oneCell t inside 1138 1594 [8] (by decide +kernel) yes off1594
  · intro yes
    exact oneCell t inside 1138 123 [13] (by decide +kernel) yes off123
  · intro yes
    exact oneCell t inside 1142 620 [0, 4, 13] (by decide +kernel) yes off620
  · intro yes
    exact oneCell t inside 1142 1636 [0, 4] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1142 1109 [0, 6] (by decide +kernel) yes off1109
  · intro yes
    exact oneCell t inside 1142 1140 [0] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 1142 1130 [2, 4] (by decide +kernel) yes off1130
  · intro yes
    exact oneCell t inside 1142 1126 [4] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1302 1380 [0, 4, 7] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1302 1565 [0, 10] (by decide +kernel) yes off1565
  · intro yes
    exact oneCell t inside 1302 796 [0, 13] (by decide +kernel) yes off796
  · intro yes
    exact oneCell t inside 1302 1810 [2] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1318 1636 [0, 10] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1318 1380 [0] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1318 363 [2, 13] (by decide +kernel) yes off363
  · intro yes
    exact oneCell t inside 1318 1810 [2, 5, 6] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1330 1380 [0, 3, 4] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1330 1579 [10, 4] (by decide +kernel) yes off1579
  · intro yes
    exact oneCell t inside 1330 803 [4, 13] (by decide +kernel) yes off803
  · intro yes
    exact oneCell t inside 1330 1810 [6] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1332 1380 [4] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1332 1109 [10, 6] (by decide +kernel) yes off1109
  · intro yes
    exact oneCell t inside 1332 349 [13, 6] (by decide +kernel) yes off349
  · intro yes
    exact oneCell t inside 1332 1810 [1, 2, 6] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1334 1380 [0, 4] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1334 1810 [2, 6] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1364 1624 [2, 10] (by decide +kernel) yes off1624
  · intro yes
    exact oneCell t inside 1364 1880 [2] (by decide +kernel) yes off1880
  · intro yes
    exact oneCell t inside 1364 844 [4, 13] (by decide +kernel) yes off844
  · intro yes
    exact oneCell t inside 1364 1861 [4] (by decide +kernel) yes off1861
  · intro yes
    exact oneCell t inside 1364 1380 [4, 7] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1364 796 [8, 13] (by decide +kernel) yes off796
  · intro yes
    exact oneCell t inside 1364 1109 [10] (by decide +kernel) yes off1109
  · intro yes
    exact oneCell t inside 1364 349 [13] (by decide +kernel) yes off349
  · intro yes
    exact oneCell t inside 1364 380 [13, 7] (by decide +kernel) yes off380
  · intro yes
    exact oneCell t inside 1364 1810 [8, 1, 2] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1366 1861 [0, 4] (by decide +kernel) yes off1861
  · intro yes
    exact oneCell t inside 1378 1896 [0] (by decide +kernel) yes off1896
  · intro yes
    exact oneCell t inside 1378 1380 [0, 3] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1378 1859 [6] (by decide +kernel) yes off1859
  · intro yes
    exact oneCell t inside 1378 803 [8, 13] (by decide +kernel) yes off803
  · intro yes
    exact oneCell t inside 1378 1130 [10] (by decide +kernel) yes off1130
  · intro yes
    exact oneCell t inside 1378 363 [13] (by decide +kernel) yes off363
  · intro yes
    exact oneCell t inside 1378 1810 [8, 5, 6] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1382 1380 [0] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1382 1130 [2, 10] (by decide +kernel) yes off1130
  · intro yes
    exact oneCell t inside 1382 363 [2, 13] (by decide +kernel) yes off363
  · intro yes
    exact oneCell t inside 1382 1810 [8, 2, 5, 6] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1382 1862 [6] (by decide +kernel) yes off1862
  · intro yes
    exact oneCell t inside 1382 1126 [10] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1382 366 [13] (by decide +kernel) yes off366
  · intro yes
    exact oneCell t inside 1394 1810 [8, 6] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1396 1904 [2] (by decide +kernel) yes off1904
  · intro yes
    exact oneCell t inside 1396 1380 [4] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1396 1109 [10, 6] (by decide +kernel) yes off1109
  · intro yes
    exact oneCell t inside 1396 349 [13, 6] (by decide +kernel) yes off349
  · intro yes
    exact oneCell t inside 1396 1140 [10] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 1396 380 [13] (by decide +kernel) yes off380
  · intro yes
    exact oneCell t inside 1396 1810 [8, 1, 2, 6] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1618 600 [0, 13] (by decide +kernel) yes off600
  · intro yes
    exact oneCell t inside 1618 1624 [0] (by decide +kernel) yes off1624
  · intro yes
    exact oneCell t inside 1618 1109 [0, 3, 12] (by decide +kernel) yes off1109
  · intro yes
    exact oneCell t inside 1618 1140 [0, 3, 12, 7] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 1618 586 [4, 13] (by decide +kernel) yes off586
  · intro yes
    exact oneCell t inside 1618 1610 [4] (by decide +kernel) yes off1610
  · intro yes
    exact oneCell t inside 1618 1130 [4, 12, 7] (by decide +kernel) yes off1130
  · intro yes
    exact oneCell t inside 1618 1563 [8] (by decide +kernel) yes off1563
  · intro yes
    exact oneCell t inside 1618 1810 [8, 11] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1618 602 [13] (by decide +kernel) yes off602
  · intro yes
    exact oneCell t inside 1618 1126 [3, 4, 12, 7] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1620 1624 [2] (by decide +kernel) yes off1624
  · intro yes
    exact oneCell t inside 1620 1565 [8] (by decide +kernel) yes off1565
  · intro yes
    exact oneCell t inside 1620 1109 [12] (by decide +kernel) yes off1109
  · intro yes
    exact oneCell t inside 1622 1109 [0, 12] (by decide +kernel) yes off1109
  · intro yes
    exact oneCell t inside 1622 1126 [4, 12, 7] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1622 1566 [8] (by decide +kernel) yes off1566
  · intro yes
    exact oneCell t inside 1634 616 [0, 13] (by decide +kernel) yes off616
  · intro yes
    exact oneCell t inside 1634 1610 [6] (by decide +kernel) yes off1610
  · intro yes
    exact oneCell t inside 1634 1579 [8] (by decide +kernel) yes off1579
  · intro yes
    exact oneCell t inside 1634 1130 [12] (by decide +kernel) yes off1130
  · intro yes
    exact oneCell t inside 1634 1126 [3, 12] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1638 620 [0, 13] (by decide +kernel) yes off620
  · intro yes
    exact oneCell t inside 1638 1636 [0] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1638 1610 [2, 6] (by decide +kernel) yes off1610
  · intro yes
    exact oneCell t inside 1638 1130 [2, 12] (by decide +kernel) yes off1130
  · intro yes
    exact oneCell t inside 1638 1126 [12] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1650 1140 [0, 3, 12] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 1650 1594 [8] (by decide +kernel) yes off1594
  · intro yes
    exact oneCell t inside 1650 1126 [3, 4, 12] (by decide +kernel) yes off1126
  · intro yes
    exact oneCell t inside 1652 600 [2, 13, 6] (by decide +kernel) yes off600
  · intro yes
    exact oneCell t inside 1652 1656 [2] (by decide +kernel) yes off1656
  · intro yes
    exact oneCell t inside 1652 1636 [4] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1652 1109 [12, 6] (by decide +kernel) yes off1109
  · intro yes
    exact oneCell t inside 1652 1596 [8] (by decide +kernel) yes off1596
  · intro yes
    exact oneCell t inside 1652 1140 [12] (by decide +kernel) yes off1140
  · intro yes
    exact oneCell t inside 1812 1896 [2, 4, 7] (by decide +kernel) yes off1896
  · intro yes
    exact oneCell t inside 1812 1624 [2, 10] (by decide +kernel) yes off1624
  · intro yes
    exact oneCell t inside 1812 1880 [2] (by decide +kernel) yes off1880
  · intro yes
    exact oneCell t inside 1812 1861 [4] (by decide +kernel) yes off1861
  · intro yes
    exact oneCell t inside 1812 1380 [4, 12, 7] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1812 1565 [10] (by decide +kernel) yes off1565
  · intro yes
    exact oneCell t inside 1812 796 [13] (by decide +kernel) yes off796
  · intro yes
    exact oneCell t inside 1812 1109 [10, 12] (by decide +kernel) yes off1109
  · intro yes
    exact oneCell t inside 1812 1810 [1, 2] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1812 1566 [1, 10] (by decide +kernel) yes off1566
  · intro yes
    exact oneCell t inside 1814 1380 [0, 4, 12, 7] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1814 1565 [0, 10] (by decide +kernel) yes off1565
  · intro yes
    exact oneCell t inside 1814 796 [0, 13] (by decide +kernel) yes off796
  · intro yes
    exact oneCell t inside 1814 1810 [2] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1814 1862 [4] (by decide +kernel) yes off1862
  · intro yes
    exact oneCell t inside 1814 1566 [10] (by decide +kernel) yes off1566
  · intro yes
    exact oneCell t inside 1814 790 [13] (by decide +kernel) yes off790
  · intro yes
    exact oneCell t inside 1826 872 [0, 13] (by decide +kernel) yes off872
  · intro yes
    exact oneCell t inside 1826 1896 [0] (by decide +kernel) yes off1896
  · intro yes
    exact oneCell t inside 1826 1380 [0, 3, 12] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1826 1610 [10, 6] (by decide +kernel) yes off1610
  · intro yes
    exact oneCell t inside 1826 1859 [6] (by decide +kernel) yes off1859
  · intro yes
    exact oneCell t inside 1826 1579 [10] (by decide +kernel) yes off1579
  · intro yes
    exact oneCell t inside 1826 803 [13] (by decide +kernel) yes off803
  · intro yes
    exact oneCell t inside 1826 1130 [10, 12] (by decide +kernel) yes off1130
  · intro yes
    exact oneCell t inside 1826 1810 [5, 6] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1830 1859 [2, 6] (by decide +kernel) yes off1859
  · intro yes
    exact oneCell t inside 1842 1904 [0] (by decide +kernel) yes off1904
  · intro yes
    exact oneCell t inside 1842 1380 [0, 3, 4, 12] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1842 1579 [10, 4] (by decide +kernel) yes off1579
  · intro yes
    exact oneCell t inside 1842 803 [4, 13] (by decide +kernel) yes off803
  · intro yes
    exact oneCell t inside 1842 1130 [10, 4, 12] (by decide +kernel) yes off1130
  · intro yes
    exact oneCell t inside 1842 1810 [6] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1842 1594 [10] (by decide +kernel) yes off1594
  · intro yes
    exact oneCell t inside 1842 818 [13] (by decide +kernel) yes off818
  · intro yes
    exact oneCell t inside 1844 600 [2, 10, 13, 6] (by decide +kernel) yes off600
  · intro yes
    exact oneCell t inside 1844 1380 [4, 12] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1874 600 [0, 10, 13] (by decide +kernel) yes off600
  · intro yes
    exact oneCell t inside 1874 1880 [0] (by decide +kernel) yes off1880
  · intro yes
    exact oneCell t inside 1874 844 [0, 3, 4, 13] (by decide +kernel) yes off844
  · intro yes
    exact oneCell t inside 1874 586 [10, 4, 13] (by decide +kernel) yes off586
  · intro yes
    exact oneCell t inside 1874 1859 [4] (by decide +kernel) yes off1859
  · intro yes
    exact oneCell t inside 1874 1130 [10, 4, 12, 7] (by decide +kernel) yes off1130
  · intro yes
    exact oneCell t inside 1874 1810 [8] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1874 602 [10, 13] (by decide +kernel) yes off602
  · intro yes
    exact oneCell t inside 1874 850 [13] (by decide +kernel) yes off850
  · intro yes
    exact oneCell t inside 1876 600 [2, 10, 13] (by decide +kernel) yes off600
  · intro yes
    exact oneCell t inside 1876 1624 [2, 10] (by decide +kernel) yes off1624
  · intro yes
    exact oneCell t inside 1876 1880 [2] (by decide +kernel) yes off1880
  · intro yes
    exact oneCell t inside 1876 844 [4, 13] (by decide +kernel) yes off844
  · intro yes
    exact oneCell t inside 1876 1861 [4] (by decide +kernel) yes off1861
  · intro yes
    exact oneCell t inside 1876 1380 [4, 12, 7] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1890 872 [0, 13] (by decide +kernel) yes off872
  · intro yes
    exact oneCell t inside 1890 1896 [0] (by decide +kernel) yes off1896
  · intro yes
    exact oneCell t inside 1890 1610 [10, 6] (by decide +kernel) yes off1610
  · intro yes
    exact oneCell t inside 1890 1859 [6] (by decide +kernel) yes off1859
  · intro yes
    exact oneCell t inside 1890 1130 [10, 12] (by decide +kernel) yes off1130
  · intro yes
    exact oneCell t inside 1890 1810 [8, 5, 6] (by decide +kernel) yes off1810
  · intro yes
    exact oneCell t inside 1892 616 [2, 10, 13] (by decide +kernel) yes off616
  · intro yes
    exact oneCell t inside 1892 1896 [2] (by decide +kernel) yes off1896
  · intro yes
    exact oneCell t inside 1892 588 [10, 13, 6] (by decide +kernel) yes off588
  · intro yes
    exact oneCell t inside 1892 844 [13, 6] (by decide +kernel) yes off844
  · intro yes
    exact oneCell t inside 1892 1861 [6] (by decide +kernel) yes off1861
  · intro yes
    exact oneCell t inside 1892 1636 [10] (by decide +kernel) yes off1636
  · intro yes
    exact oneCell t inside 1892 1380 [12] (by decide +kernel) yes off1380
  · intro yes
    exact oneCell t inside 1892 796 [8, 13, 5, 6] (by decide +kernel) yes off796
  · intro yes
    exact oneCell t inside 1892 803 [8, 1, 2, 13] (by decide +kernel) yes off803
  · intro yes
    exact oneCell t inside 1892 790 [1, 5, 6, 8, 13] (by decide +kernel) yes off790
end Choice805.Orbit
