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
def usedChart : S := board 1755
def raw : Fin 16 → Nat := ![667,723,730,1115,1171,1178,1227,1234,1241,1619,1626,1675,1682,1689,1738,1745]
private def rowsU : List S := (([0, 1, 3, 4, 6, 7, 9, 10] : List V).sublists).map List.toFinset
private theorem rowsU_complete : rowsU.toFinset=usedChart.powerset := by
  set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in decide +kernel

private def knownGood (x : S) := wordList.any (fun w => decide (w⊆x))
private theorem knownGood_iff (x : S) : knownGood x=true ↔ good x := by
  simp only [knownGood, List.any_eq_true, decide_eq_true_eq, list_word, good]

private def domB (x y:S) : Bool :=
  decide (x∩usedChart ⊆ y) && decide (y∩(Finset.univ \ zeroWord) ⊆ x)
private theorem getDom {x y:S} (h : domB x y=true) : Dom usedChart (Finset.univ \ zeroWord) x y := by
  simp only [domB,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨fun i iu ix => h.1 (Finset.mem_inter.mpr ⟨ix,iu⟩),
         fun i off nx iy => nx (h.2 (Finset.mem_inter.mpr ⟨iy,off⟩))⟩

private def bandB (x:S) := decide (4≤x.card ∧ x.card≤6)
private theorem bandB_ok {x:S} : bandB x=true ↔ band x := by simp [bandB,band]

private def checkedCover {m : Nat} (r:M) (g : Fin m → Fin 16) :=
  decide (r.leaves.length ≤ 13) && r.eval (input zeroWord) &&
  (clauses r).all knownGood && rowsU.all (fun y =>
      !(bandB y && knownGood y && !(r.eval (input y))) ||
      (List.finRange m).any (fun a => domB y (board (raw (g a)))))

private theorem escape {m : Nat} (r:M) (g : Fin m → Fin 16) (h : checkedCover r g=true)
    (t : D) (ht : Branch zeroWord usedChart t)
    (no : ¬∃ r : M, Covers t r ∧ r.leaves.length ≤13) :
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
  have dom : Dom (pool true t) (pool false t) y (board (raw (g j))) := by
    rw [ht.positives,ht.negatives]
    exact getDom sel
  exact ⟨j,signed_up t dom yes⟩

def g0 : Fin 4 → Fin 16 := ![4,8,13,15]
private def cover0 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 3) (.leaf 7)))))))
private theorem certify0 : checkedCover cover0 g0=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g1 : Fin 4 → Fin 16 := ![5,6,11,14]
private def cover1 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 0) (.leaf 7)))))))
private theorem certify1 : checkedCover cover1 g1=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g2 : Fin 4 → Fin 16 := ![3,7,9,10]
private def cover2 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 0) (.leaf 4)))))))
private theorem certify2 : checkedCover cover2 g2=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g3 : Fin 4 → Fin 16 := ![0,1,2,12]
private def cover3 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 6)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 0) (.leaf 4)))))))
private theorem certify3 : checkedCover cover3 g3=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g4 : Fin 9 → Fin 16 := ![3,6,8,9,10,11,13,14,15]
private def cover4 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 6)) (.leaf 3)) (.leaf 0)) (.node .and (.node .and (.node .and (.node .or (.leaf 9) (.node .and (.leaf 10) (.node .or (.node .or (.leaf 0) (.leaf 3)) (.leaf 6)))) (.leaf 7)) (.leaf 4)) (.leaf 1)))
private theorem certify4 : checkedCover cover4 g4=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g5 : Fin 9 → Fin 16 := ![0,1,2,6,8,11,13,14,15]
private def cover5 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 9)) (.leaf 3)) (.leaf 0)) (.node .and (.node .and (.node .and (.node .or (.leaf 6) (.node .and (.leaf 7) (.node .or (.node .or (.leaf 0) (.leaf 3)) (.leaf 9)))) (.leaf 10)) (.leaf 4)) (.leaf 1)))
private theorem certify5 : checkedCover cover5 g5=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g6 : Fin 9 → Fin 16 := ![0,1,2,3,8,9,10,13,15]
private def cover6 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 9)) (.leaf 6)) (.leaf 0)) (.node .and (.node .and (.node .and (.node .or (.leaf 3) (.node .and (.leaf 4) (.node .or (.node .or (.leaf 0) (.leaf 6)) (.leaf 9)))) (.leaf 10)) (.leaf 7)) (.leaf 1)))
private theorem certify6 : checkedCover cover6 g6=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g7 : Fin 9 → Fin 16 := ![0,1,2,3,6,9,10,11,14]
private def cover7 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 9)) (.leaf 6)) (.leaf 3)) (.node .and (.node .and (.node .and (.node .or (.leaf 0) (.node .and (.leaf 1) (.node .or (.node .or (.leaf 3) (.leaf 6)) (.leaf 9)))) (.leaf 10)) (.leaf 7)) (.leaf 4)))
private theorem certify7 : checkedCover cover7 g7=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel

def ChoiceRows (v0 : Fin 4) (v1 : Fin 4) (v2 : Fin 4) (v3 : Fin 4) (v4 : Fin 9) (v5 : Fin 9) (v6 : Fin 9) (v7 : Fin 9) : List (Fin 16) := [g0 v0, g1 v1, g2 v2, g3 v3, g4 v4, g5 v5, g6 v6, g7 v7]

theorem escapeAll (t : D) (ht : Branch zeroWord usedChart t)
    (no : ¬∃ r : M, Covers t r ∧ r.leaves.length ≤13) :
    ∃ v0 : Fin 4, ∃ v1 : Fin 4, ∃ v2 : Fin 4, ∃ v3 : Fin 4, ∃ v4 : Fin 9, ∃ v5 : Fin 9, ∃ v6 : Fin 9, ∃ v7 : Fin 9, ∀ k ∈ ChoiceRows v0 v1 v2 v3 v4 v5 v6 v7, t.eval (input (board (raw k)))=true := by
  obtain ⟨v0,h0⟩ := escape _ _ certify0 t ht no
  obtain ⟨v1,h1⟩ := escape _ _ certify1 t ht no
  obtain ⟨v2,h2⟩ := escape _ _ certify2 t ht no
  obtain ⟨v3,h3⟩ := escape _ _ certify3 t ht no
  obtain ⟨v4,h4⟩ := escape _ _ certify4 t ht no
  obtain ⟨v5,h5⟩ := escape _ _ certify5 t ht no
  obtain ⟨v6,h6⟩ := escape _ _ certify6 t ht no
  obtain ⟨v7,h7⟩ := escape _ _ certify7 t ht no
  refine ⟨v0,v1,v2,v3,v4,v5,v6,v7,?_⟩
  intro k hk
  simp only [ChoiceRows,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h <;> subst k <;> assumption
end Choice805.Orbit

namespace Choice805.Orbit
open PEqualNP.MetaComplexity
def templates : Fin 8 → List Nat := ![[585,667,1171,1626],[585,667,1115,1227],[585,667,1227,1619],[585,667,1171,1738],[585,667,1234,1675],[585,667,1227,1626],[585,667,1115,1738],[585,667,1115,1171,1178]]
private structure Rule where
  j : Fin 8
  a : Fin 75
  s0 : Fin 16
  s1 : Fin 16
  s2 : Fin 16
  s3 : Fin 16
private def rules : Fin 134 → Rule := ![⟨0,27,0,4,10,0⟩,⟨0,29,2,3,4,2⟩,⟨0,31,1,4,14,1⟩,⟨0,33,4,9,14,4⟩,⟨0,35,2,4,6,2⟩,⟨0,37,4,10,11,4⟩,⟨0,39,0,5,9,0⟩,⟨0,41,1,3,5,1⟩,⟨0,43,1,7,11,1⟩,⟨0,45,6,9,12,6⟩,⟨0,47,0,6,7,0⟩,⟨0,49,3,11,12,3⟩,⟨0,51,2,5,15,2⟩,⟨0,53,5,10,15,5⟩,⟨0,55,2,7,13,2⟩,⟨0,57,8,10,12,8⟩,⟨0,59,7,13,14,7⟩,⟨0,61,8,12,14,8⟩,⟨0,63,1,5,8,1⟩,⟨0,65,5,9,13,5⟩,⟨0,67,0,7,8,0⟩,⟨0,69,3,12,13,3⟩,⟨0,71,7,11,15,7⟩,⟨0,73,6,12,15,6⟩,⟨1,27,0,3,6,0⟩,⟨1,29,0,3,11,0⟩,⟨1,31,1,3,6,1⟩,⟨1,33,0,9,11,0⟩,⟨1,35,1,6,9,1⟩,⟨1,37,1,9,11,1⟩,⟨1,39,0,3,8,0⟩,⟨1,41,0,3,13,0⟩,⟨1,43,1,6,8,1⟩,⟨1,45,9,11,13,9⟩,⟨1,47,1,6,15,1⟩,⟨1,49,9,11,15,9⟩,⟨1,51,2,3,8,2⟩,⟨1,53,0,10,13,0⟩,⟨1,55,2,6,8,2⟩,⟨1,57,10,11,13,10⟩,⟨1,59,1,14,15,1⟩,⟨1,61,9,14,15,9⟩,⟨1,63,2,8,10,2⟩,⟨1,65,2,10,13,2⟩,⟨1,67,2,8,14,2⟩,⟨1,69,10,13,14,10⟩,⟨1,71,2,14,15,2⟩,⟨1,73,10,14,15,10⟩,⟨2,27,0,6,9,0⟩,⟨2,29,1,3,11,1⟩,⟨2,39,0,8,10,0⟩,⟨2,41,2,3,13,2⟩,⟨2,43,1,8,14,1⟩,⟨2,45,9,13,14,9⟩,⟨2,47,2,6,15,2⟩,⟨2,49,10,11,15,10⟩,⟨3,27,0,4,14,0⟩,⟨3,29,3,4,14,3⟩,⟨3,31,1,4,10,1⟩,⟨3,33,2,4,9,2⟩,⟨3,35,4,6,10,4⟩,⟨3,37,2,4,11,2⟩,⟨3,39,0,5,15,0⟩,⟨3,41,3,5,15,3⟩,⟨3,43,1,7,13,1⟩,⟨3,45,8,9,12,8⟩,⟨3,47,6,7,13,6⟩,⟨3,49,8,11,12,8⟩,⟨3,51,2,5,9,2⟩,⟨3,53,1,5,10,1⟩,⟨3,55,2,7,11,2⟩,⟨3,57,6,10,12,6⟩,⟨3,59,0,7,14,0⟩,⟨3,61,3,12,14,3⟩,⟨3,63,5,8,9,5⟩,⟨3,65,1,5,13,1⟩,⟨3,67,7,8,11,7⟩,⟨3,69,6,12,13,6⟩,⟨3,71,0,7,15,0⟩,⟨3,73,3,12,15,3⟩,⟨4,27,0,7,11,0⟩,⟨4,29,3,6,12,3⟩,⟨4,31,1,5,9,1⟩,⟨4,39,0,7,13,0⟩,⟨4,41,3,8,12,3⟩,⟨4,43,1,5,15,1⟩,⟨4,45,5,9,15,5⟩,⟨4,47,6,8,12,6⟩,⟨4,49,7,11,13,7⟩,⟨4,51,2,4,10,2⟩,⟨4,55,2,4,14,2⟩,⟨4,57,4,10,14,4⟩,⟨5,27,0,6,10,0⟩,⟨5,29,2,3,11,2⟩,⟨5,31,1,3,14,1⟩,⟨5,33,0,9,14,0⟩,⟨5,35,2,6,9,2⟩,⟨5,37,1,10,11,1⟩,⟨5,39,0,8,9,0⟩,⟨5,41,1,3,13,1⟩,⟨5,43,1,8,11,1⟩,⟨5,45,6,9,13,6⟩,⟨5,47,0,6,15,0⟩,⟨5,49,3,11,15,3⟩,⟨5,51,2,3,15,2⟩,⟨5,53,0,10,15,0⟩,⟨5,55,2,6,13,2⟩,⟨5,57,8,10,11,8⟩,⟨5,59,1,13,14,1⟩,⟨5,61,8,9,14,8⟩,⟨5,63,1,8,10,1⟩,⟨5,65,2,9,13,2⟩,⟨5,67,0,8,14,0⟩,⟨5,69,3,13,14,3⟩,⟨5,71,2,11,15,2⟩,⟨5,73,6,10,15,6⟩,⟨6,27,0,3,14,0⟩,⟨6,31,1,6,10,1⟩,⟨6,33,2,9,11,2⟩,⟨6,39,0,3,15,0⟩,⟨6,43,1,6,13,1⟩,⟨6,45,8,9,11,8⟩,⟨6,51,2,8,9,2⟩,⟨6,53,1,10,13,1⟩,⟨6,55,2,8,11,2⟩,⟨6,57,6,10,13,6⟩,⟨6,59,0,14,15,0⟩,⟨6,61,3,14,15,3⟩,⟨7,27,0,3,4,5⟩,⟨7,31,1,4,6,7⟩,⟨7,33,4,9,11,12⟩,⟨7,51,2,5,7,8⟩,⟨7,53,5,10,12,13⟩,⟨7,59,7,12,14,15⟩]

private theorem finiteOr4 (a : Fin 4 → Bool) (i : Fin 4) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr hi)))
private theorem finiteOr9 (a : Fin 9 → Bool) (i : Fin 9) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))))))

private theorem rootSAT (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Bool)
    (h0 : p4=true ∨ p8=true ∨ p13=true ∨ p15=true)
    (h1 : p5=true ∨ p6=true ∨ p11=true ∨ p14=true)
    (h2 : p3=true ∨ p7=true ∨ p9=true ∨ p10=true)
    (h3 : p0=true ∨ p1=true ∨ p2=true ∨ p12=true)
    (h4 : p3=true ∨ p6=true ∨ p8=true ∨ p9=true ∨ p10=true ∨ p11=true ∨ p13=true ∨ p14=true ∨ p15=true)
    (h5 : p0=true ∨ p1=true ∨ p2=true ∨ p6=true ∨ p8=true ∨ p11=true ∨ p13=true ∨ p14=true ∨ p15=true)
    (h6 : p0=true ∨ p1=true ∨ p2=true ∨ p3=true ∨ p8=true ∨ p9=true ∨ p10=true ∨ p13=true ∨ p15=true)
    (h7 : p0=true ∨ p1=true ∨ p2=true ∨ p3=true ∨ p6=true ∨ p9=true ∨ p10=true ∨ p11=true ∨ p14=true)
    (q0 : ¬(p0=true ∧ p4=true ∧ p10=true ∧ p0=true))
    (q1 : ¬(p2=true ∧ p3=true ∧ p4=true ∧ p2=true))
    (q2 : ¬(p1=true ∧ p4=true ∧ p14=true ∧ p1=true))
    (q3 : ¬(p4=true ∧ p9=true ∧ p14=true ∧ p4=true))
    (q4 : ¬(p2=true ∧ p4=true ∧ p6=true ∧ p2=true))
    (q5 : ¬(p4=true ∧ p10=true ∧ p11=true ∧ p4=true))
    (q6 : ¬(p0=true ∧ p5=true ∧ p9=true ∧ p0=true))
    (q7 : ¬(p1=true ∧ p3=true ∧ p5=true ∧ p1=true))
    (q8 : ¬(p1=true ∧ p7=true ∧ p11=true ∧ p1=true))
    (q9 : ¬(p6=true ∧ p9=true ∧ p12=true ∧ p6=true))
    (q10 : ¬(p0=true ∧ p6=true ∧ p7=true ∧ p0=true))
    (q11 : ¬(p3=true ∧ p11=true ∧ p12=true ∧ p3=true))
    (q12 : ¬(p2=true ∧ p5=true ∧ p15=true ∧ p2=true))
    (q13 : ¬(p5=true ∧ p10=true ∧ p15=true ∧ p5=true))
    (q14 : ¬(p2=true ∧ p7=true ∧ p13=true ∧ p2=true))
    (q15 : ¬(p8=true ∧ p10=true ∧ p12=true ∧ p8=true))
    (q16 : ¬(p7=true ∧ p13=true ∧ p14=true ∧ p7=true))
    (q17 : ¬(p8=true ∧ p12=true ∧ p14=true ∧ p8=true))
    (q18 : ¬(p1=true ∧ p5=true ∧ p8=true ∧ p1=true))
    (q19 : ¬(p5=true ∧ p9=true ∧ p13=true ∧ p5=true))
    (q20 : ¬(p0=true ∧ p7=true ∧ p8=true ∧ p0=true))
    (q21 : ¬(p3=true ∧ p12=true ∧ p13=true ∧ p3=true))
    (q22 : ¬(p7=true ∧ p11=true ∧ p15=true ∧ p7=true))
    (q23 : ¬(p6=true ∧ p12=true ∧ p15=true ∧ p6=true))
    (q24 : ¬(p0=true ∧ p3=true ∧ p6=true ∧ p0=true))
    (q25 : ¬(p0=true ∧ p3=true ∧ p11=true ∧ p0=true))
    (q26 : ¬(p1=true ∧ p3=true ∧ p6=true ∧ p1=true))
    (q27 : ¬(p0=true ∧ p9=true ∧ p11=true ∧ p0=true))
    (q28 : ¬(p1=true ∧ p6=true ∧ p9=true ∧ p1=true))
    (q29 : ¬(p1=true ∧ p9=true ∧ p11=true ∧ p1=true))
    (q30 : ¬(p0=true ∧ p3=true ∧ p8=true ∧ p0=true))
    (q31 : ¬(p0=true ∧ p3=true ∧ p13=true ∧ p0=true))
    (q32 : ¬(p1=true ∧ p6=true ∧ p8=true ∧ p1=true))
    (q33 : ¬(p9=true ∧ p11=true ∧ p13=true ∧ p9=true))
    (q34 : ¬(p1=true ∧ p6=true ∧ p15=true ∧ p1=true))
    (q35 : ¬(p9=true ∧ p11=true ∧ p15=true ∧ p9=true))
    (q36 : ¬(p2=true ∧ p3=true ∧ p8=true ∧ p2=true))
    (q37 : ¬(p0=true ∧ p10=true ∧ p13=true ∧ p0=true))
    (q38 : ¬(p2=true ∧ p6=true ∧ p8=true ∧ p2=true))
    (q39 : ¬(p10=true ∧ p11=true ∧ p13=true ∧ p10=true))
    (q40 : ¬(p1=true ∧ p14=true ∧ p15=true ∧ p1=true))
    (q41 : ¬(p9=true ∧ p14=true ∧ p15=true ∧ p9=true))
    (q42 : ¬(p2=true ∧ p8=true ∧ p10=true ∧ p2=true))
    (q43 : ¬(p2=true ∧ p10=true ∧ p13=true ∧ p2=true))
    (q44 : ¬(p2=true ∧ p8=true ∧ p14=true ∧ p2=true))
    (q45 : ¬(p10=true ∧ p13=true ∧ p14=true ∧ p10=true))
    (q46 : ¬(p2=true ∧ p14=true ∧ p15=true ∧ p2=true))
    (q47 : ¬(p10=true ∧ p14=true ∧ p15=true ∧ p10=true))
    (q48 : ¬(p0=true ∧ p6=true ∧ p9=true ∧ p0=true))
    (q49 : ¬(p1=true ∧ p3=true ∧ p11=true ∧ p1=true))
    (q50 : ¬(p0=true ∧ p8=true ∧ p10=true ∧ p0=true))
    (q51 : ¬(p2=true ∧ p3=true ∧ p13=true ∧ p2=true))
    (q52 : ¬(p1=true ∧ p8=true ∧ p14=true ∧ p1=true))
    (q53 : ¬(p9=true ∧ p13=true ∧ p14=true ∧ p9=true))
    (q54 : ¬(p2=true ∧ p6=true ∧ p15=true ∧ p2=true))
    (q55 : ¬(p10=true ∧ p11=true ∧ p15=true ∧ p10=true))
    (q56 : ¬(p0=true ∧ p4=true ∧ p14=true ∧ p0=true))
    (q57 : ¬(p3=true ∧ p4=true ∧ p14=true ∧ p3=true))
    (q58 : ¬(p1=true ∧ p4=true ∧ p10=true ∧ p1=true))
    (q59 : ¬(p2=true ∧ p4=true ∧ p9=true ∧ p2=true))
    (q60 : ¬(p4=true ∧ p6=true ∧ p10=true ∧ p4=true))
    (q61 : ¬(p2=true ∧ p4=true ∧ p11=true ∧ p2=true))
    (q62 : ¬(p0=true ∧ p5=true ∧ p15=true ∧ p0=true))
    (q63 : ¬(p3=true ∧ p5=true ∧ p15=true ∧ p3=true))
    (q64 : ¬(p1=true ∧ p7=true ∧ p13=true ∧ p1=true))
    (q65 : ¬(p8=true ∧ p9=true ∧ p12=true ∧ p8=true))
    (q66 : ¬(p6=true ∧ p7=true ∧ p13=true ∧ p6=true))
    (q67 : ¬(p8=true ∧ p11=true ∧ p12=true ∧ p8=true))
    (q68 : ¬(p2=true ∧ p5=true ∧ p9=true ∧ p2=true))
    (q69 : ¬(p1=true ∧ p5=true ∧ p10=true ∧ p1=true))
    (q70 : ¬(p2=true ∧ p7=true ∧ p11=true ∧ p2=true))
    (q71 : ¬(p6=true ∧ p10=true ∧ p12=true ∧ p6=true))
    (q72 : ¬(p0=true ∧ p7=true ∧ p14=true ∧ p0=true))
    (q73 : ¬(p3=true ∧ p12=true ∧ p14=true ∧ p3=true))
    (q74 : ¬(p5=true ∧ p8=true ∧ p9=true ∧ p5=true))
    (q75 : ¬(p1=true ∧ p5=true ∧ p13=true ∧ p1=true))
    (q76 : ¬(p7=true ∧ p8=true ∧ p11=true ∧ p7=true))
    (q77 : ¬(p6=true ∧ p12=true ∧ p13=true ∧ p6=true))
    (q78 : ¬(p0=true ∧ p7=true ∧ p15=true ∧ p0=true))
    (q79 : ¬(p3=true ∧ p12=true ∧ p15=true ∧ p3=true))
    (q80 : ¬(p0=true ∧ p7=true ∧ p11=true ∧ p0=true))
    (q81 : ¬(p3=true ∧ p6=true ∧ p12=true ∧ p3=true))
    (q82 : ¬(p1=true ∧ p5=true ∧ p9=true ∧ p1=true))
    (q83 : ¬(p0=true ∧ p7=true ∧ p13=true ∧ p0=true))
    (q84 : ¬(p3=true ∧ p8=true ∧ p12=true ∧ p3=true))
    (q85 : ¬(p1=true ∧ p5=true ∧ p15=true ∧ p1=true))
    (q86 : ¬(p5=true ∧ p9=true ∧ p15=true ∧ p5=true))
    (q87 : ¬(p6=true ∧ p8=true ∧ p12=true ∧ p6=true))
    (q88 : ¬(p7=true ∧ p11=true ∧ p13=true ∧ p7=true))
    (q89 : ¬(p2=true ∧ p4=true ∧ p10=true ∧ p2=true))
    (q90 : ¬(p2=true ∧ p4=true ∧ p14=true ∧ p2=true))
    (q91 : ¬(p4=true ∧ p10=true ∧ p14=true ∧ p4=true))
    (q92 : ¬(p0=true ∧ p6=true ∧ p10=true ∧ p0=true))
    (q93 : ¬(p2=true ∧ p3=true ∧ p11=true ∧ p2=true))
    (q94 : ¬(p1=true ∧ p3=true ∧ p14=true ∧ p1=true))
    (q95 : ¬(p0=true ∧ p9=true ∧ p14=true ∧ p0=true))
    (q96 : ¬(p2=true ∧ p6=true ∧ p9=true ∧ p2=true))
    (q97 : ¬(p1=true ∧ p10=true ∧ p11=true ∧ p1=true))
    (q98 : ¬(p0=true ∧ p8=true ∧ p9=true ∧ p0=true))
    (q99 : ¬(p1=true ∧ p3=true ∧ p13=true ∧ p1=true))
    (q100 : ¬(p1=true ∧ p8=true ∧ p11=true ∧ p1=true))
    (q101 : ¬(p6=true ∧ p9=true ∧ p13=true ∧ p6=true))
    (q102 : ¬(p0=true ∧ p6=true ∧ p15=true ∧ p0=true))
    (q103 : ¬(p3=true ∧ p11=true ∧ p15=true ∧ p3=true))
    (q104 : ¬(p2=true ∧ p3=true ∧ p15=true ∧ p2=true))
    (q105 : ¬(p0=true ∧ p10=true ∧ p15=true ∧ p0=true))
    (q106 : ¬(p2=true ∧ p6=true ∧ p13=true ∧ p2=true))
    (q107 : ¬(p8=true ∧ p10=true ∧ p11=true ∧ p8=true))
    (q108 : ¬(p1=true ∧ p13=true ∧ p14=true ∧ p1=true))
    (q109 : ¬(p8=true ∧ p9=true ∧ p14=true ∧ p8=true))
    (q110 : ¬(p1=true ∧ p8=true ∧ p10=true ∧ p1=true))
    (q111 : ¬(p2=true ∧ p9=true ∧ p13=true ∧ p2=true))
    (q112 : ¬(p0=true ∧ p8=true ∧ p14=true ∧ p0=true))
    (q113 : ¬(p3=true ∧ p13=true ∧ p14=true ∧ p3=true))
    (q114 : ¬(p2=true ∧ p11=true ∧ p15=true ∧ p2=true))
    (q115 : ¬(p6=true ∧ p10=true ∧ p15=true ∧ p6=true))
    (q116 : ¬(p0=true ∧ p3=true ∧ p14=true ∧ p0=true))
    (q117 : ¬(p1=true ∧ p6=true ∧ p10=true ∧ p1=true))
    (q118 : ¬(p2=true ∧ p9=true ∧ p11=true ∧ p2=true))
    (q119 : ¬(p0=true ∧ p3=true ∧ p15=true ∧ p0=true))
    (q120 : ¬(p1=true ∧ p6=true ∧ p13=true ∧ p1=true))
    (q121 : ¬(p8=true ∧ p9=true ∧ p11=true ∧ p8=true))
    (q122 : ¬(p2=true ∧ p8=true ∧ p9=true ∧ p2=true))
    (q123 : ¬(p1=true ∧ p10=true ∧ p13=true ∧ p1=true))
    (q124 : ¬(p2=true ∧ p8=true ∧ p11=true ∧ p2=true))
    (q125 : ¬(p6=true ∧ p10=true ∧ p13=true ∧ p6=true))
    (q126 : ¬(p0=true ∧ p14=true ∧ p15=true ∧ p0=true))
    (q127 : ¬(p3=true ∧ p14=true ∧ p15=true ∧ p3=true))
    (q128 : ¬(p0=true ∧ p3=true ∧ p4=true ∧ p5=true))
    (q129 : ¬(p1=true ∧ p4=true ∧ p6=true ∧ p7=true))
    (q130 : ¬(p4=true ∧ p9=true ∧ p11=true ∧ p12=true))
    (q131 : ¬(p2=true ∧ p5=true ∧ p7=true ∧ p8=true))
    (q132 : ¬(p5=true ∧ p10=true ∧ p12=true ∧ p13=true))
    (q133 : ¬(p7=true ∧ p12=true ∧ p14=true ∧ p15=true))
    : False := by bv_decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem allChoices (v0 : Fin 4) (v1 : Fin 4) (v2 : Fin 4) (v3 : Fin 4) (v4 : Fin 9) (v5 : Fin 9) (v6 : Fin 9) (v7 : Fin 9) : ∃ k : Fin 134, let r := rules k; let v := ChoiceRows v0 v1 v2 v3 v4 v5 v6 v7; r.s0∈v ∧ r.s1∈v ∧ r.s2∈v ∧ r.s3∈v := by
  classical
  by_contra no
  let accepted (i : Fin 16) := decide (i∈ChoiceRows v0 v1 v2 v3 v4 v5 v6 v7)
  have ok (i : Fin 16) : accepted i=true ↔ i∈ChoiceRows v0 v1 v2 v3 v4 v5 v6 v7 := by simp [accepted]
  have h0 := finiteOr4 (fun i => accepted (g0 i)) v0 ((ok _).2 (by simp [ChoiceRows]))
  have h1 := finiteOr4 (fun i => accepted (g1 i)) v1 ((ok _).2 (by simp [ChoiceRows]))
  have h2 := finiteOr4 (fun i => accepted (g2 i)) v2 ((ok _).2 (by simp [ChoiceRows]))
  have h3 := finiteOr4 (fun i => accepted (g3 i)) v3 ((ok _).2 (by simp [ChoiceRows]))
  have h4 := finiteOr9 (fun i => accepted (g4 i)) v4 ((ok _).2 (by simp [ChoiceRows]))
  have h5 := finiteOr9 (fun i => accepted (g5 i)) v5 ((ok _).2 (by simp [ChoiceRows]))
  have h6 := finiteOr9 (fun i => accepted (g6 i)) v6 ((ok _).2 (by simp [ChoiceRows]))
  have h7 := finiteOr9 (fun i => accepted (g7 i)) v7 ((ok _).2 (by simp [ChoiceRows]))
  apply rootSAT (accepted 0) (accepted 1) (accepted 2) (accepted 3) (accepted 4) (accepted 5) (accepted 6) (accepted 7) (accepted 8) (accepted 9) (accepted 10) (accepted 11) (accepted 12) (accepted 13) (accepted 14) (accepted 15) h0 h1 h2 h3 h4 h5 h6 h7
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨0,(ok 0).1 e0,(ok 4).1 e1,(ok 10).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨1,(ok 2).1 e0,(ok 3).1 e1,(ok 4).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨2,(ok 1).1 e0,(ok 4).1 e1,(ok 14).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨3,(ok 4).1 e0,(ok 9).1 e1,(ok 14).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨4,(ok 2).1 e0,(ok 4).1 e1,(ok 6).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨5,(ok 4).1 e0,(ok 10).1 e1,(ok 11).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨6,(ok 0).1 e0,(ok 5).1 e1,(ok 9).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨7,(ok 1).1 e0,(ok 3).1 e1,(ok 5).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨8,(ok 1).1 e0,(ok 7).1 e1,(ok 11).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨9,(ok 6).1 e0,(ok 9).1 e1,(ok 12).1 e2,(ok 6).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨10,(ok 0).1 e0,(ok 6).1 e1,(ok 7).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨11,(ok 3).1 e0,(ok 11).1 e1,(ok 12).1 e2,(ok 3).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨12,(ok 2).1 e0,(ok 5).1 e1,(ok 15).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨13,(ok 5).1 e0,(ok 10).1 e1,(ok 15).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨14,(ok 2).1 e0,(ok 7).1 e1,(ok 13).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨15,(ok 8).1 e0,(ok 10).1 e1,(ok 12).1 e2,(ok 8).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨16,(ok 7).1 e0,(ok 13).1 e1,(ok 14).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨17,(ok 8).1 e0,(ok 12).1 e1,(ok 14).1 e2,(ok 8).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨18,(ok 1).1 e0,(ok 5).1 e1,(ok 8).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨19,(ok 5).1 e0,(ok 9).1 e1,(ok 13).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨20,(ok 0).1 e0,(ok 7).1 e1,(ok 8).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨21,(ok 3).1 e0,(ok 12).1 e1,(ok 13).1 e2,(ok 3).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨22,(ok 7).1 e0,(ok 11).1 e1,(ok 15).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨23,(ok 6).1 e0,(ok 12).1 e1,(ok 15).1 e2,(ok 6).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨24,(ok 0).1 e0,(ok 3).1 e1,(ok 6).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨25,(ok 0).1 e0,(ok 3).1 e1,(ok 11).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨26,(ok 1).1 e0,(ok 3).1 e1,(ok 6).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨27,(ok 0).1 e0,(ok 9).1 e1,(ok 11).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨28,(ok 1).1 e0,(ok 6).1 e1,(ok 9).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨29,(ok 1).1 e0,(ok 9).1 e1,(ok 11).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨30,(ok 0).1 e0,(ok 3).1 e1,(ok 8).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨31,(ok 0).1 e0,(ok 3).1 e1,(ok 13).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨32,(ok 1).1 e0,(ok 6).1 e1,(ok 8).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨33,(ok 9).1 e0,(ok 11).1 e1,(ok 13).1 e2,(ok 9).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨34,(ok 1).1 e0,(ok 6).1 e1,(ok 15).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨35,(ok 9).1 e0,(ok 11).1 e1,(ok 15).1 e2,(ok 9).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨36,(ok 2).1 e0,(ok 3).1 e1,(ok 8).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨37,(ok 0).1 e0,(ok 10).1 e1,(ok 13).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨38,(ok 2).1 e0,(ok 6).1 e1,(ok 8).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨39,(ok 10).1 e0,(ok 11).1 e1,(ok 13).1 e2,(ok 10).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨40,(ok 1).1 e0,(ok 14).1 e1,(ok 15).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨41,(ok 9).1 e0,(ok 14).1 e1,(ok 15).1 e2,(ok 9).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨42,(ok 2).1 e0,(ok 8).1 e1,(ok 10).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨43,(ok 2).1 e0,(ok 10).1 e1,(ok 13).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨44,(ok 2).1 e0,(ok 8).1 e1,(ok 14).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨45,(ok 10).1 e0,(ok 13).1 e1,(ok 14).1 e2,(ok 10).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨46,(ok 2).1 e0,(ok 14).1 e1,(ok 15).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨47,(ok 10).1 e0,(ok 14).1 e1,(ok 15).1 e2,(ok 10).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨48,(ok 0).1 e0,(ok 6).1 e1,(ok 9).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨49,(ok 1).1 e0,(ok 3).1 e1,(ok 11).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨50,(ok 0).1 e0,(ok 8).1 e1,(ok 10).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨51,(ok 2).1 e0,(ok 3).1 e1,(ok 13).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨52,(ok 1).1 e0,(ok 8).1 e1,(ok 14).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨53,(ok 9).1 e0,(ok 13).1 e1,(ok 14).1 e2,(ok 9).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨54,(ok 2).1 e0,(ok 6).1 e1,(ok 15).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨55,(ok 10).1 e0,(ok 11).1 e1,(ok 15).1 e2,(ok 10).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨56,(ok 0).1 e0,(ok 4).1 e1,(ok 14).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨57,(ok 3).1 e0,(ok 4).1 e1,(ok 14).1 e2,(ok 3).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨58,(ok 1).1 e0,(ok 4).1 e1,(ok 10).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨59,(ok 2).1 e0,(ok 4).1 e1,(ok 9).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨60,(ok 4).1 e0,(ok 6).1 e1,(ok 10).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨61,(ok 2).1 e0,(ok 4).1 e1,(ok 11).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨62,(ok 0).1 e0,(ok 5).1 e1,(ok 15).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨63,(ok 3).1 e0,(ok 5).1 e1,(ok 15).1 e2,(ok 3).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨64,(ok 1).1 e0,(ok 7).1 e1,(ok 13).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨65,(ok 8).1 e0,(ok 9).1 e1,(ok 12).1 e2,(ok 8).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨66,(ok 6).1 e0,(ok 7).1 e1,(ok 13).1 e2,(ok 6).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨67,(ok 8).1 e0,(ok 11).1 e1,(ok 12).1 e2,(ok 8).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨68,(ok 2).1 e0,(ok 5).1 e1,(ok 9).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨69,(ok 1).1 e0,(ok 5).1 e1,(ok 10).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨70,(ok 2).1 e0,(ok 7).1 e1,(ok 11).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨71,(ok 6).1 e0,(ok 10).1 e1,(ok 12).1 e2,(ok 6).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨72,(ok 0).1 e0,(ok 7).1 e1,(ok 14).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨73,(ok 3).1 e0,(ok 12).1 e1,(ok 14).1 e2,(ok 3).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨74,(ok 5).1 e0,(ok 8).1 e1,(ok 9).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨75,(ok 1).1 e0,(ok 5).1 e1,(ok 13).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨76,(ok 7).1 e0,(ok 8).1 e1,(ok 11).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨77,(ok 6).1 e0,(ok 12).1 e1,(ok 13).1 e2,(ok 6).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨78,(ok 0).1 e0,(ok 7).1 e1,(ok 15).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨79,(ok 3).1 e0,(ok 12).1 e1,(ok 15).1 e2,(ok 3).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨80,(ok 0).1 e0,(ok 7).1 e1,(ok 11).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨81,(ok 3).1 e0,(ok 6).1 e1,(ok 12).1 e2,(ok 3).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨82,(ok 1).1 e0,(ok 5).1 e1,(ok 9).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨83,(ok 0).1 e0,(ok 7).1 e1,(ok 13).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨84,(ok 3).1 e0,(ok 8).1 e1,(ok 12).1 e2,(ok 3).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨85,(ok 1).1 e0,(ok 5).1 e1,(ok 15).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨86,(ok 5).1 e0,(ok 9).1 e1,(ok 15).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨87,(ok 6).1 e0,(ok 8).1 e1,(ok 12).1 e2,(ok 6).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨88,(ok 7).1 e0,(ok 11).1 e1,(ok 13).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨89,(ok 2).1 e0,(ok 4).1 e1,(ok 10).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨90,(ok 2).1 e0,(ok 4).1 e1,(ok 14).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨91,(ok 4).1 e0,(ok 10).1 e1,(ok 14).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨92,(ok 0).1 e0,(ok 6).1 e1,(ok 10).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨93,(ok 2).1 e0,(ok 3).1 e1,(ok 11).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨94,(ok 1).1 e0,(ok 3).1 e1,(ok 14).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨95,(ok 0).1 e0,(ok 9).1 e1,(ok 14).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨96,(ok 2).1 e0,(ok 6).1 e1,(ok 9).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨97,(ok 1).1 e0,(ok 10).1 e1,(ok 11).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨98,(ok 0).1 e0,(ok 8).1 e1,(ok 9).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨99,(ok 1).1 e0,(ok 3).1 e1,(ok 13).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨100,(ok 1).1 e0,(ok 8).1 e1,(ok 11).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨101,(ok 6).1 e0,(ok 9).1 e1,(ok 13).1 e2,(ok 6).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨102,(ok 0).1 e0,(ok 6).1 e1,(ok 15).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨103,(ok 3).1 e0,(ok 11).1 e1,(ok 15).1 e2,(ok 3).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨104,(ok 2).1 e0,(ok 3).1 e1,(ok 15).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨105,(ok 0).1 e0,(ok 10).1 e1,(ok 15).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨106,(ok 2).1 e0,(ok 6).1 e1,(ok 13).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨107,(ok 8).1 e0,(ok 10).1 e1,(ok 11).1 e2,(ok 8).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨108,(ok 1).1 e0,(ok 13).1 e1,(ok 14).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨109,(ok 8).1 e0,(ok 9).1 e1,(ok 14).1 e2,(ok 8).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨110,(ok 1).1 e0,(ok 8).1 e1,(ok 10).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨111,(ok 2).1 e0,(ok 9).1 e1,(ok 13).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨112,(ok 0).1 e0,(ok 8).1 e1,(ok 14).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨113,(ok 3).1 e0,(ok 13).1 e1,(ok 14).1 e2,(ok 3).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨114,(ok 2).1 e0,(ok 11).1 e1,(ok 15).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨115,(ok 6).1 e0,(ok 10).1 e1,(ok 15).1 e2,(ok 6).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨116,(ok 0).1 e0,(ok 3).1 e1,(ok 14).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨117,(ok 1).1 e0,(ok 6).1 e1,(ok 10).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨118,(ok 2).1 e0,(ok 9).1 e1,(ok 11).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨119,(ok 0).1 e0,(ok 3).1 e1,(ok 15).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨120,(ok 1).1 e0,(ok 6).1 e1,(ok 13).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨121,(ok 8).1 e0,(ok 9).1 e1,(ok 11).1 e2,(ok 8).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨122,(ok 2).1 e0,(ok 8).1 e1,(ok 9).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨123,(ok 1).1 e0,(ok 10).1 e1,(ok 13).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨124,(ok 2).1 e0,(ok 8).1 e1,(ok 11).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨125,(ok 6).1 e0,(ok 10).1 e1,(ok 13).1 e2,(ok 6).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨126,(ok 0).1 e0,(ok 14).1 e1,(ok 15).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨127,(ok 3).1 e0,(ok 14).1 e1,(ok 15).1 e2,(ok 3).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨128,(ok 0).1 e0,(ok 3).1 e1,(ok 4).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨129,(ok 1).1 e0,(ok 4).1 e1,(ok 6).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨130,(ok 4).1 e0,(ok 9).1 e1,(ok 11).1 e2,(ok 12).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨131,(ok 2).1 e0,(ok 5).1 e1,(ok 7).1 e2,(ok 8).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨132,(ok 5).1 e0,(ok 10).1 e1,(ok 12).1 e2,(ok 13).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨133,(ok 7).1 e0,(ok 12).1 e1,(ok 14).1 e2,(ok 15).1 e3⟩
private def recognizes (k:Rule) : Bool :=
  let f := action k.a
  decide (move f zeroWord=zeroWord) && decide (move f usedChart=usedChart) &&
  (templates k.j).all fun w => decide (board w=zeroWord ∨ board w=move f (board (raw k.s0)) ∨ board w=move f (board (raw k.s1)) ∨ board w=move f (board (raw k.s2)) ∨ board w=move f (board (raw k.s3)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem genuine : ∀ i : Fin 134, recognizes (rules i)=true := by decide +kernel
def NoTemplate (P : List Nat) := ∀ t : D, Branch zeroWord usedChart t →
    ¬ (∀ m ∈ P, t.eval (input (board m))=true)

private theorem hitE {e u:S} {t : D} (h : Branch e u t) : t.eval (input e)=true := by
  obtain ⟨i,_,hit⟩ := h.exceptional
  obtain ⟨p,n,tr,sp,sn⟩ := (trace_iff t _ _).mp hit
  rw [ordinary_eval]
  exact (trace_iff t _ _).mpr ⟨p,n,tr,sp.trans (Finset.erase_subset _ _),sn⟩


theorem templates_suffice (blocked : ∀ j, NoTemplate (templates j)) : LocalCase zeroWord usedChart 13 := by
  classical
  intro t ht
  by_contra no
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,took⟩ := escapeAll t ht no
  obtain ⟨tag,s0,s1,s2,s3⟩ := allChoices v0 v1 v2 v3 v4 v5 v6 v7
  let r := rules tag
  let f := action r.a
  have valid := genuine tag
  change recognizes r=true at valid
  simp only [recognizes,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨ez,uh⟩,entries⟩ := valid
  have transported := branch_map f (fun w hw => (action_word r.a w hw).1) ht
  change Branch (move (action r.a) zeroWord) (move (action r.a) usedChart) (dmMap f t) at transported
  rw [ez,uh] at transported
  apply blocked r.j _ transported
  intro m hm
  rcases entries m hm with eqn|eqn|eqn|eqn|eqn
  · rw [eqn]
    exact hitE transported
  · rw [eqn]
    exact (dm_eval f t _).trans (took _ s0)
  · rw [eqn]
    exact (dm_eval f t _).trans (took _ s1)
  · rw [eqn]
    exact (dm_eval f t _).trans (took _ s2)
  · rw [eqn]
    exact (dm_eval f t _).trans (took _ s3)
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
def atoms : List Atom := [(0,true), (1,true), (1,false), (2,false), (3,true), (4,true), (4,false), (5,false), (6,true), (7,true), (7,false), (8,false), (9,true), (10,true), (10,false), (11,false)]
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
private theorem grid0 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 : BitVec 4)
    (hit0_0 : v0_0=2 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=0 ∨ v0_1=2 ∨ v0_1=6)
    (hit0_2 : v0_2=0 ∨ v0_2=2 ∨ v0_2=4 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit0_3 : v0_3=2 ∨ v0_3=6 ∨ v0_3=8 ∨ v0_3=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=0 ∨ v1_1=9)
    (hit1_2 : v1_2=0 ∨ v1_2=4 ∨ v1_2=12 ∨ v1_2=14)
    (hit1_3 : v1_3=9 ∨ v1_3=14)
    (hit2_0 : v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=9 ∨ v2_1=13)
    (hit2_2 : v2_2=0)
    (hit2_3 : v2_3=9)
    (hit3_0 : v3_0=10 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=13)
    (hit3_2 : v3_2=4 ∨ v3_2=8 ∨ v3_2=10 ∨ v3_2=12)
    (hit3_3 : v3_3=8)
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
    (rel0_2_3_3 : v0_2=v3_3 → v0_3=v0_2 ∧ v3_2=v0_2)
    (rel0_3_3_2 : v0_3=v3_2 → v0_2=v0_3 ∧ v3_3=v0_3)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_1_2_3 : v1_1=v2_3 → v1_3=v1_1 ∧ v2_1=v1_1)
    (rel1_3_2_1 : v1_3=v2_1 → v1_1=v1_3 ∧ v2_3=v1_3)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force0 : Forced [(board 585), (board 667), (board 1171), (board 1626)] [(board 219), (board 602), (board 1170), (board 1563)] := by
  intro t nd allow hit miss
  exact grid0
    (cell t (board 585) (board 219))
    (cell t (board 585) (board 602))
    (cell t (board 585) (board 1170))
    (cell t (board 585) (board 1563))
    (cell t (board 667) (board 219))
    (cell t (board 667) (board 602))
    (cell t (board 667) (board 1170))
    (cell t (board 667) (board 1563))
    (cell t (board 1171) (board 219))
    (cell t (board 1171) (board 602))
    (cell t (board 1171) (board 1170))
    (cell t (board 1171) (board 1563))
    (cell t (board 1626) (board 219))
    (cell t (board 1626) (board 602))
    (cell t (board 1626) (board 1170))
    (cell t (board 1626) (board 1563))
    (makes t allow (board 585) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=6) (by decide +kernel))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=6 ∨ k=8 ∨ k=14) (by decide +kernel))
    (makes t allow (board 667) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 667) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9) (by decide +kernel))
    (makes t allow (board 667) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=4 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 667) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1171) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1171) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1171) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 1171) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 1626) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=10 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=8 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 1626) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (linked t nd allow (board 585) (board 219) (board 667) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 667) (board 219))
    (linked t nd allow (board 585) (board 602) (board 667) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 667) (board 602))
    (linked t nd allow (board 585) (board 1170) (board 667) (board 1563))
    (linked t nd allow (board 585) (board 1563) (board 667) (board 1170))
    (linked t nd allow (board 585) (board 602) (board 1171) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1171) (board 602))
    (linked t nd allow (board 585) (board 219) (board 1626) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1626) (board 219))
    (linked t nd allow (board 585) (board 1170) (board 1626) (board 1563))
    (linked t nd allow (board 585) (board 1563) (board 1626) (board 1170))
    (linked t nd allow (board 667) (board 602) (board 1171) (board 1170))
    (linked t nd allow (board 667) (board 1170) (board 1171) (board 602))
    (linked t nd allow (board 667) (board 602) (board 1171) (board 1563))
    (linked t nd allow (board 667) (board 1563) (board 1171) (board 602))
    (linked t nd allow (board 667) (board 219) (board 1626) (board 1170))
    (linked t nd allow (board 667) (board 1170) (board 1626) (board 219))
    (linked t nd allow (board 1171) (board 219) (board 1626) (board 602))
    (linked t nd allow (board 1171) (board 602) (board 1626) (board 219))

private theorem grid1 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=2 ∨ v0_0=6 ∨ v0_0=8)
    (hit0_1 : v0_1=2 ∨ v0_1=8 ∨ v0_1=10)
    (hit0_2 : v0_2=2 ∨ v0_2=12 ∨ v0_2=14)
    (hit1_0 : v1_0=9)
    (hit1_1 : v1_1=5)
    (hit1_2 : v1_2=5 ∨ v1_2=9 ∨ v1_2=12 ∨ v1_2=14)
    (hit2_0 : v2_0=8 ∨ v2_0=13)
    (hit2_1 : v2_1=5 ∨ v2_1=8 ∨ v2_1=10 ∨ v2_1=13)
    (hit2_2 : v2_2=5)
    (hit3_0 : v3_0=6 ∨ v3_0=8 ∨ v3_0=9 ∨ v3_0=13)
    (hit3_1 : v3_1=8 ∨ v3_1=13)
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
theorem force1 : Forced [(board 585), (board 667), (board 1115), (board 1227)] [(board 539), (board 651), (board 1099)] := by
  intro t nd allow hit miss
  exact grid1
    (cell t (board 585) (board 539))
    (cell t (board 585) (board 651))
    (cell t (board 585) (board 1099))
    (cell t (board 667) (board 539))
    (cell t (board 667) (board 651))
    (cell t (board 667) (board 1099))
    (cell t (board 1115) (board 539))
    (cell t (board 1115) (board 651))
    (cell t (board 1115) (board 1099))
    (cell t (board 1227) (board 539))
    (cell t (board 1227) (board 651))
    (cell t (board 1227) (board 1099))
    (makes t allow (board 585) (board 539) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1099) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 667) (board 539) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 667) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 667) (board 1099) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=9 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1115) (board 539) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1115) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=8 ∨ k=10 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1115) (board 1099) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 1227) (board 539) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=8 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1227) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1227) (board 1099) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (linked t nd allow (board 585) (board 539) (board 1115) (board 651))
    (linked t nd allow (board 585) (board 651) (board 1115) (board 539))
    (linked t nd allow (board 585) (board 539) (board 1227) (board 651))
    (linked t nd allow (board 585) (board 651) (board 1227) (board 539))
    (linked t nd allow (board 667) (board 651) (board 1115) (board 1099))
    (linked t nd allow (board 667) (board 1099) (board 1115) (board 651))
    (linked t nd allow (board 667) (board 539) (board 1227) (board 1099))
    (linked t nd allow (board 667) (board 1099) (board 1227) (board 539))
    (linked t nd allow (board 1115) (board 539) (board 1227) (board 651))
    (linked t nd allow (board 1115) (board 651) (board 1227) (board 539))

private theorem grid2 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 : BitVec 4)
    (hit0_0 : v0_0=2 ∨ v0_0=4 ∨ v0_0=6)
    (hit0_1 : v0_1=2 ∨ v0_1=8 ∨ v0_1=10)
    (hit0_2 : v0_2=2 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=14)
    (hit0_3 : v0_3=2 ∨ v0_3=4 ∨ v0_3=14)
    (hit1_0 : v1_0=4 ∨ v1_0=9)
    (hit1_1 : v1_1=5)
    (hit1_2 : v1_2=9 ∨ v1_2=14)
    (hit1_3 : v1_3=4 ∨ v1_3=5 ∨ v1_3=9 ∨ v1_3=14)
    (hit2_0 : v2_0=4 ∨ v2_0=6 ∨ v2_0=9 ∨ v2_0=13)
    (hit2_1 : v2_1=8 ∨ v2_1=13)
    (hit2_2 : v2_2=6 ∨ v2_2=8 ∨ v2_2=9)
    (hit2_3 : v2_3=4 ∨ v2_3=9)
    (hit3_0 : v3_0=13)
    (hit3_1 : v3_1=5 ∨ v3_1=8 ∨ v3_1=10 ∨ v3_1=13)
    (hit3_2 : v3_2=8)
    (hit3_3 : v3_3=5)
    (rel0_0_1_3 : v0_0=v1_3 → v0_3=v0_0 ∧ v1_0=v0_0)
    (rel0_3_1_0 : v0_3=v1_0 → v0_0=v0_3 ∧ v1_3=v0_3)
    (rel0_2_1_3 : v0_2=v1_3 → v0_3=v0_2 ∧ v1_2=v0_2)
    (rel0_3_1_2 : v0_3=v1_2 → v0_2=v0_3 ∧ v1_3=v0_3)
    (rel0_0_2_2 : v0_0=v2_2 → v0_2=v0_0 ∧ v2_0=v0_0)
    (rel0_2_2_0 : v0_2=v2_0 → v0_0=v0_2 ∧ v2_2=v0_2)
    (rel0_0_2_3 : v0_0=v2_3 → v0_3=v0_0 ∧ v2_0=v0_0)
    (rel0_3_2_0 : v0_3=v2_0 → v0_0=v0_3 ∧ v2_3=v0_3)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_1_3_2 : v0_1=v3_2 → v0_2=v0_1 ∧ v3_1=v0_1)
    (rel0_2_3_1 : v0_2=v3_1 → v0_1=v0_2 ∧ v3_2=v0_2)
    (rel1_0_2_2 : v1_0=v2_2 → v1_2=v1_0 ∧ v2_0=v1_0)
    (rel1_2_2_0 : v1_2=v2_0 → v1_0=v1_2 ∧ v2_2=v1_2)
    (rel1_0_2_3 : v1_0=v2_3 → v1_3=v1_0 ∧ v2_0=v1_0)
    (rel1_3_2_0 : v1_3=v2_0 → v1_0=v1_3 ∧ v2_3=v1_3)
    (rel1_2_2_3 : v1_2=v2_3 → v1_3=v1_2 ∧ v2_2=v1_2)
    (rel1_3_2_2 : v1_3=v2_2 → v1_2=v1_3 ∧ v2_3=v1_3)
    (rel1_1_3_3 : v1_1=v3_3 → v1_3=v1_1 ∧ v3_1=v1_1)
    (rel1_3_3_1 : v1_3=v3_1 → v1_1=v1_3 ∧ v3_3=v1_3)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_1_3_2 : v2_1=v3_2 → v2_2=v2_1 ∧ v3_1=v2_1)
    (rel2_2_3_1 : v2_2=v3_1 → v2_1=v2_2 ∧ v3_2=v2_2) : False := by
  bv_decide
theorem force2 : Forced [(board 585), (board 667), (board 1227), (board 1619)] [(board 595), (board 651), (board 1563), (board 1603)] := by
  intro t nd allow hit miss
  exact grid2
    (cell t (board 585) (board 595))
    (cell t (board 585) (board 651))
    (cell t (board 585) (board 1563))
    (cell t (board 585) (board 1603))
    (cell t (board 667) (board 595))
    (cell t (board 667) (board 651))
    (cell t (board 667) (board 1563))
    (cell t (board 667) (board 1603))
    (cell t (board 1227) (board 595))
    (cell t (board 1227) (board 651))
    (cell t (board 1227) (board 1563))
    (cell t (board 1227) (board 1603))
    (cell t (board 1619) (board 595))
    (cell t (board 1619) (board 651))
    (cell t (board 1619) (board 1563))
    (cell t (board 1619) (board 1603))
    (makes t allow (board 585) (board 595) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=4 ∨ k=6) (by decide +kernel))
    (makes t allow (board 585) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=6 ∨ k=8 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1603) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=4 ∨ k=14) (by decide +kernel))
    (makes t allow (board 667) (board 595) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=9) (by decide +kernel))
    (makes t allow (board 667) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 667) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 667) (board 1603) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=5 ∨ k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1227) (board 595) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=6 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1227) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1227) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=8 ∨ k=9) (by decide +kernel))
    (makes t allow (board 1227) (board 1603) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=9) (by decide +kernel))
    (makes t allow (board 1619) (board 595) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1619) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=8 ∨ k=10 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1619) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1619) (board 1603) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (linked t nd allow (board 585) (board 595) (board 667) (board 1603))
    (linked t nd allow (board 585) (board 1603) (board 667) (board 595))
    (linked t nd allow (board 585) (board 1563) (board 667) (board 1603))
    (linked t nd allow (board 585) (board 1603) (board 667) (board 1563))
    (linked t nd allow (board 585) (board 595) (board 1227) (board 1563))
    (linked t nd allow (board 585) (board 1563) (board 1227) (board 595))
    (linked t nd allow (board 585) (board 595) (board 1227) (board 1603))
    (linked t nd allow (board 585) (board 1603) (board 1227) (board 595))
    (linked t nd allow (board 585) (board 651) (board 1227) (board 1563))
    (linked t nd allow (board 585) (board 1563) (board 1227) (board 651))
    (linked t nd allow (board 585) (board 651) (board 1619) (board 1563))
    (linked t nd allow (board 585) (board 1563) (board 1619) (board 651))
    (linked t nd allow (board 667) (board 595) (board 1227) (board 1563))
    (linked t nd allow (board 667) (board 1563) (board 1227) (board 595))
    (linked t nd allow (board 667) (board 595) (board 1227) (board 1603))
    (linked t nd allow (board 667) (board 1603) (board 1227) (board 595))
    (linked t nd allow (board 667) (board 1563) (board 1227) (board 1603))
    (linked t nd allow (board 667) (board 1603) (board 1227) (board 1563))
    (linked t nd allow (board 667) (board 651) (board 1619) (board 1603))
    (linked t nd allow (board 667) (board 1603) (board 1619) (board 651))
    (linked t nd allow (board 1227) (board 595) (board 1619) (board 651))
    (linked t nd allow (board 1227) (board 651) (board 1619) (board 595))
    (linked t nd allow (board 1227) (board 651) (board 1619) (board 1563))
    (linked t nd allow (board 1227) (board 1563) (board 1619) (board 651))

private theorem grid3 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 : BitVec 4)
    (hit0_0 : v0_0=2 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=0 ∨ v0_1=2 ∨ v0_1=10)
    (hit0_2 : v0_2=0 ∨ v0_2=2 ∨ v0_2=4 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit0_3 : v0_3=2 ∨ v0_3=4 ∨ v0_3=10 ∨ v0_3=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=0 ∨ v1_1=5)
    (hit1_2 : v1_2=0 ∨ v1_2=4 ∨ v1_2=12 ∨ v1_2=14)
    (hit1_3 : v1_3=4 ∨ v1_3=5 ∨ v1_3=14)
    (hit2_0 : v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=5 ∨ v2_1=13)
    (hit2_2 : v2_2=0)
    (hit2_3 : v2_3=5)
    (hit3_0 : v3_0=6 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=13)
    (hit3_2 : v3_2=4 ∨ v3_2=6 ∨ v3_2=8 ∨ v3_2=12)
    (hit3_3 : v3_3=4)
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
    (rel0_2_3_3 : v0_2=v3_3 → v0_3=v0_2 ∧ v3_2=v0_2)
    (rel0_3_3_2 : v0_3=v3_2 → v0_2=v0_3 ∧ v3_3=v0_3)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_1_2_3 : v1_1=v2_3 → v1_3=v1_1 ∧ v2_1=v1_1)
    (rel1_3_2_1 : v1_3=v2_1 → v1_1=v1_3 ∧ v2_3=v1_3)
    (rel1_0_3_2 : v1_0=v3_2 → v1_2=v1_0 ∧ v3_0=v1_0)
    (rel1_2_3_0 : v1_2=v3_0 → v1_0=v1_2 ∧ v3_2=v1_2)
    (rel1_2_3_3 : v1_2=v3_3 → v1_3=v1_2 ∧ v3_2=v1_2)
    (rel1_3_3_2 : v1_3=v3_2 → v1_2=v1_3 ∧ v3_3=v1_3)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force3 : Forced [(board 585), (board 667), (board 1171), (board 1738)] [(board 219), (board 714), (board 1170), (board 1731)] := by
  intro t nd allow hit miss
  exact grid3
    (cell t (board 585) (board 219))
    (cell t (board 585) (board 714))
    (cell t (board 585) (board 1170))
    (cell t (board 585) (board 1731))
    (cell t (board 667) (board 219))
    (cell t (board 667) (board 714))
    (cell t (board 667) (board 1170))
    (cell t (board 667) (board 1731))
    (cell t (board 1171) (board 219))
    (cell t (board 1171) (board 714))
    (cell t (board 1171) (board 1170))
    (cell t (board 1171) (board 1731))
    (cell t (board 1738) (board 219))
    (cell t (board 1738) (board 714))
    (cell t (board 1738) (board 1170))
    (cell t (board 1738) (board 1731))
    (makes t allow (board 585) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 714) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=4 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 667) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 667) (board 714) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5) (by decide +kernel))
    (makes t allow (board 667) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=4 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 667) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1171) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1171) (board 714) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1171) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 1171) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 1738) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1738) (board 714) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1738) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=6 ∨ k=8 ∨ k=12) (by decide +kernel))
    (makes t allow (board 1738) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (linked t nd allow (board 585) (board 219) (board 667) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 667) (board 219))
    (linked t nd allow (board 585) (board 714) (board 667) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 667) (board 714))
    (linked t nd allow (board 585) (board 1170) (board 667) (board 1731))
    (linked t nd allow (board 585) (board 1731) (board 667) (board 1170))
    (linked t nd allow (board 585) (board 714) (board 1171) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1171) (board 714))
    (linked t nd allow (board 585) (board 219) (board 1738) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1738) (board 219))
    (linked t nd allow (board 585) (board 1170) (board 1738) (board 1731))
    (linked t nd allow (board 585) (board 1731) (board 1738) (board 1170))
    (linked t nd allow (board 667) (board 714) (board 1171) (board 1170))
    (linked t nd allow (board 667) (board 1170) (board 1171) (board 714))
    (linked t nd allow (board 667) (board 714) (board 1171) (board 1731))
    (linked t nd allow (board 667) (board 1731) (board 1171) (board 714))
    (linked t nd allow (board 667) (board 219) (board 1738) (board 1170))
    (linked t nd allow (board 667) (board 1170) (board 1738) (board 219))
    (linked t nd allow (board 667) (board 1170) (board 1738) (board 1731))
    (linked t nd allow (board 667) (board 1731) (board 1738) (board 1170))
    (linked t nd allow (board 1171) (board 219) (board 1738) (board 714))
    (linked t nd allow (board 1171) (board 714) (board 1738) (board 219))

private theorem grid4 (v0_0 v0_1 v0_2 v1_0 v1_1 v1_2 v2_0 v2_1 v2_2 v3_0 v3_1 v3_2 : BitVec 4)
    (hit0_0 : v0_0=2 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=2 ∨ v0_1=8 ∨ v0_1=10)
    (hit0_2 : v0_2=2 ∨ v0_2=4 ∨ v0_2=10 ∨ v0_2=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=5)
    (hit1_2 : v1_2=4 ∨ v1_2=5 ∨ v1_2=14)
    (hit2_0 : v2_0=13)
    (hit2_1 : v2_1=5 ∨ v2_1=8 ∨ v2_1=13)
    (hit2_2 : v2_2=5)
    (hit3_0 : v3_0=6 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=13)
    (hit3_2 : v3_2=4)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1) : False := by
  bv_decide
theorem force4 : Forced [(board 585), (board 667), (board 1234), (board 1675)] [(board 219), (board 651), (board 1731)] := by
  intro t nd allow hit miss
  exact grid4
    (cell t (board 585) (board 219))
    (cell t (board 585) (board 651))
    (cell t (board 585) (board 1731))
    (cell t (board 667) (board 219))
    (cell t (board 667) (board 651))
    (cell t (board 667) (board 1731))
    (cell t (board 1234) (board 219))
    (cell t (board 1234) (board 651))
    (cell t (board 1234) (board 1731))
    (cell t (board 1675) (board 219))
    (cell t (board 1675) (board 651))
    (cell t (board 1675) (board 1731))
    (makes t allow (board 585) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=4 ∨ k=10 ∨ k=14) (by decide +kernel))
    (makes t allow (board 667) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 667) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 667) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4 ∨ k=5 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1234) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=8 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1234) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 1675) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1675) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1675) (board 1731) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (linked t nd allow (board 667) (board 651) (board 1234) (board 1731))
    (linked t nd allow (board 667) (board 1731) (board 1234) (board 651))
    (linked t nd allow (board 1234) (board 219) (board 1675) (board 651))
    (linked t nd allow (board 1234) (board 651) (board 1675) (board 219))

private theorem grid5 (v0_0 v0_1 v0_2 v0_3 v0_4 v0_5 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 : BitVec 4)
    (hit0_0 : v0_0=2 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=2 ∨ v0_1=6 ∨ v0_1=8)
    (hit0_2 : v0_2=0 ∨ v0_2=2 ∨ v0_2=6)
    (hit0_3 : v0_3=2 ∨ v0_3=8 ∨ v0_3=10)
    (hit0_4 : v0_4=2 ∨ v0_4=12 ∨ v0_4=14)
    (hit0_5 : v0_5=0 ∨ v0_5=2 ∨ v0_5=14)
    (hit1_0 : v1_0=5 ∨ v1_0=12)
    (hit1_1 : v1_1=9)
    (hit1_2 : v1_2=0 ∨ v1_2=9)
    (hit1_3 : v1_3=5)
    (hit1_4 : v1_4=5 ∨ v1_4=9 ∨ v1_4=12 ∨ v1_4=14)
    (hit1_5 : v1_5=0 ∨ v1_5=5 ∨ v1_5=9 ∨ v1_5=14)
    (hit2_0 : v2_0=13)
    (hit2_1 : v2_1=6 ∨ v2_1=8 ∨ v2_1=9 ∨ v2_1=13)
    (hit2_2 : v2_2=0 ∨ v2_2=6 ∨ v2_2=9 ∨ v2_2=13)
    (hit2_3 : v2_3=8 ∨ v2_3=13)
    (hit2_4 : v2_4=9)
    (hit2_5 : v2_5=0 ∨ v2_5=9)
    (hit3_0 : v3_0=5 ∨ v3_0=10 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=8 ∨ v3_1=13)
    (hit3_2 : v3_2=13)
    (hit3_3 : v3_3=5 ∨ v3_3=8 ∨ v3_3=10 ∨ v3_3=13)
    (hit3_4 : v3_4=5 ∨ v3_4=12)
    (hit3_5 : v3_5=5)
    (rel0_0_1_4 : v0_0=v1_4 → v0_4=v0_0 ∧ v1_0=v0_0)
    (rel0_4_1_0 : v0_4=v1_0 → v0_0=v0_4 ∧ v1_4=v0_4)
    (rel0_2_1_5 : v0_2=v1_5 → v0_5=v0_2 ∧ v1_2=v0_2)
    (rel0_5_1_2 : v0_5=v1_2 → v0_2=v0_5 ∧ v1_5=v0_5)
    (rel0_4_1_5 : v0_4=v1_5 → v0_5=v0_4 ∧ v1_4=v0_4)
    (rel0_5_1_4 : v0_5=v1_4 → v0_4=v0_5 ∧ v1_5=v0_5)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_1_2_3 : v0_1=v2_3 → v0_3=v0_1 ∧ v2_1=v0_1)
    (rel0_3_2_1 : v0_3=v2_1 → v0_1=v0_3 ∧ v2_3=v0_3)
    (rel0_2_2_5 : v0_2=v2_5 → v0_5=v0_2 ∧ v2_2=v0_2)
    (rel0_5_2_2 : v0_5=v2_2 → v0_2=v0_5 ∧ v2_5=v0_5)
    (rel0_0_3_3 : v0_0=v3_3 → v0_3=v0_0 ∧ v3_0=v0_0)
    (rel0_3_3_0 : v0_3=v3_0 → v0_0=v0_3 ∧ v3_3=v0_3)
    (rel0_0_3_4 : v0_0=v3_4 → v0_4=v0_0 ∧ v3_0=v0_0)
    (rel0_4_3_0 : v0_4=v3_0 → v0_0=v0_4 ∧ v3_4=v0_4)
    (rel0_1_3_3 : v0_1=v3_3 → v0_3=v0_1 ∧ v3_1=v0_1)
    (rel0_3_3_1 : v0_3=v3_1 → v0_1=v0_3 ∧ v3_3=v0_3)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_1_2_4 : v1_1=v2_4 → v1_4=v1_1 ∧ v2_1=v1_1)
    (rel1_4_2_1 : v1_4=v2_1 → v1_1=v1_4 ∧ v2_4=v1_4)
    (rel1_1_2_5 : v1_1=v2_5 → v1_5=v1_1 ∧ v2_1=v1_1)
    (rel1_5_2_1 : v1_5=v2_1 → v1_1=v1_5 ∧ v2_5=v1_5)
    (rel1_2_2_4 : v1_2=v2_4 → v1_4=v1_2 ∧ v2_2=v1_2)
    (rel1_4_2_2 : v1_4=v2_2 → v1_2=v1_4 ∧ v2_4=v1_4)
    (rel1_2_2_5 : v1_2=v2_5 → v1_5=v1_2 ∧ v2_2=v1_2)
    (rel1_5_2_2 : v1_5=v2_2 → v1_2=v1_5 ∧ v2_5=v1_5)
    (rel1_4_2_5 : v1_4=v2_5 → v1_5=v1_4 ∧ v2_4=v1_4)
    (rel1_5_2_4 : v1_5=v2_4 → v1_4=v1_5 ∧ v2_5=v1_5)
    (rel1_0_3_3 : v1_0=v3_3 → v1_3=v1_0 ∧ v3_0=v1_0)
    (rel1_3_3_0 : v1_3=v3_0 → v1_0=v1_3 ∧ v3_3=v1_3)
    (rel1_0_3_4 : v1_0=v3_4 → v1_4=v1_0 ∧ v3_0=v1_0)
    (rel1_4_3_0 : v1_4=v3_0 → v1_0=v1_4 ∧ v3_4=v1_4)
    (rel1_0_3_5 : v1_0=v3_5 → v1_5=v1_0 ∧ v3_0=v1_0)
    (rel1_5_3_0 : v1_5=v3_0 → v1_0=v1_5 ∧ v3_5=v1_5)
    (rel1_3_3_4 : v1_3=v3_4 → v1_4=v1_3 ∧ v3_3=v1_3)
    (rel1_4_3_3 : v1_4=v3_3 → v1_3=v1_4 ∧ v3_4=v1_4)
    (rel1_3_3_5 : v1_3=v3_5 → v1_5=v1_3 ∧ v3_3=v1_3)
    (rel1_5_3_3 : v1_5=v3_3 → v1_3=v1_5 ∧ v3_5=v1_5)
    (rel1_4_3_5 : v1_4=v3_5 → v1_5=v1_4 ∧ v3_4=v1_4)
    (rel1_5_3_4 : v1_5=v3_4 → v1_4=v1_5 ∧ v3_5=v1_5)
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
    (rel2_2_3_3 : v2_2=v3_3 → v2_3=v2_2 ∧ v3_2=v2_2)
    (rel2_3_3_2 : v2_3=v3_2 → v2_2=v2_3 ∧ v3_3=v2_3) : False := by
  bv_decide
theorem force5 : Forced [(board 585), (board 667), (board 1227), (board 1626)] [(board 203), (board 539), (board 602), (board 651), (board 1099), (board 1610)] := by
  intro t nd allow hit miss
  exact grid5
    (cell t (board 585) (board 203))
    (cell t (board 585) (board 539))
    (cell t (board 585) (board 602))
    (cell t (board 585) (board 651))
    (cell t (board 585) (board 1099))
    (cell t (board 585) (board 1610))
    (cell t (board 667) (board 203))
    (cell t (board 667) (board 539))
    (cell t (board 667) (board 602))
    (cell t (board 667) (board 651))
    (cell t (board 667) (board 1099))
    (cell t (board 667) (board 1610))
    (cell t (board 1227) (board 203))
    (cell t (board 1227) (board 539))
    (cell t (board 1227) (board 602))
    (cell t (board 1227) (board 651))
    (cell t (board 1227) (board 1099))
    (cell t (board 1227) (board 1610))
    (cell t (board 1626) (board 203))
    (cell t (board 1626) (board 539))
    (cell t (board 1626) (board 602))
    (cell t (board 1626) (board 651))
    (cell t (board 1626) (board 1099))
    (cell t (board 1626) (board 1610))
    (makes t allow (board 585) (board 203) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 539) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=6) (by decide +kernel))
    (makes t allow (board 585) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1099) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1610) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=14) (by decide +kernel))
    (makes t allow (board 667) (board 203) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=12) (by decide +kernel))
    (makes t allow (board 667) (board 539) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 667) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9) (by decide +kernel))
    (makes t allow (board 667) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 667) (board 1099) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=9 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 667) (board 1610) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=5 ∨ k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1227) (board 203) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1227) (board 539) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=8 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1227) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=6 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1227) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1227) (board 1099) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 1227) (board 1610) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9) (by decide +kernel))
    (makes t allow (board 1626) (board 203) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=10 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 539) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=8 ∨ k=10 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1626) (board 1099) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=12) (by decide +kernel))
    (makes t allow (board 1626) (board 1610) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (linked t nd allow (board 585) (board 203) (board 667) (board 1099))
    (linked t nd allow (board 585) (board 1099) (board 667) (board 203))
    (linked t nd allow (board 585) (board 602) (board 667) (board 1610))
    (linked t nd allow (board 585) (board 1610) (board 667) (board 602))
    (linked t nd allow (board 585) (board 1099) (board 667) (board 1610))
    (linked t nd allow (board 585) (board 1610) (board 667) (board 1099))
    (linked t nd allow (board 585) (board 539) (board 1227) (board 602))
    (linked t nd allow (board 585) (board 602) (board 1227) (board 539))
    (linked t nd allow (board 585) (board 539) (board 1227) (board 651))
    (linked t nd allow (board 585) (board 651) (board 1227) (board 539))
    (linked t nd allow (board 585) (board 602) (board 1227) (board 1610))
    (linked t nd allow (board 585) (board 1610) (board 1227) (board 602))
    (linked t nd allow (board 585) (board 203) (board 1626) (board 651))
    (linked t nd allow (board 585) (board 651) (board 1626) (board 203))
    (linked t nd allow (board 585) (board 203) (board 1626) (board 1099))
    (linked t nd allow (board 585) (board 1099) (board 1626) (board 203))
    (linked t nd allow (board 585) (board 539) (board 1626) (board 651))
    (linked t nd allow (board 585) (board 651) (board 1626) (board 539))
    (linked t nd allow (board 667) (board 539) (board 1227) (board 602))
    (linked t nd allow (board 667) (board 602) (board 1227) (board 539))
    (linked t nd allow (board 667) (board 539) (board 1227) (board 1099))
    (linked t nd allow (board 667) (board 1099) (board 1227) (board 539))
    (linked t nd allow (board 667) (board 539) (board 1227) (board 1610))
    (linked t nd allow (board 667) (board 1610) (board 1227) (board 539))
    (linked t nd allow (board 667) (board 602) (board 1227) (board 1099))
    (linked t nd allow (board 667) (board 1099) (board 1227) (board 602))
    (linked t nd allow (board 667) (board 602) (board 1227) (board 1610))
    (linked t nd allow (board 667) (board 1610) (board 1227) (board 602))
    (linked t nd allow (board 667) (board 1099) (board 1227) (board 1610))
    (linked t nd allow (board 667) (board 1610) (board 1227) (board 1099))
    (linked t nd allow (board 667) (board 203) (board 1626) (board 651))
    (linked t nd allow (board 667) (board 651) (board 1626) (board 203))
    (linked t nd allow (board 667) (board 203) (board 1626) (board 1099))
    (linked t nd allow (board 667) (board 1099) (board 1626) (board 203))
    (linked t nd allow (board 667) (board 203) (board 1626) (board 1610))
    (linked t nd allow (board 667) (board 1610) (board 1626) (board 203))
    (linked t nd allow (board 667) (board 651) (board 1626) (board 1099))
    (linked t nd allow (board 667) (board 1099) (board 1626) (board 651))
    (linked t nd allow (board 667) (board 651) (board 1626) (board 1610))
    (linked t nd allow (board 667) (board 1610) (board 1626) (board 651))
    (linked t nd allow (board 667) (board 1099) (board 1626) (board 1610))
    (linked t nd allow (board 667) (board 1610) (board 1626) (board 1099))
    (linked t nd allow (board 1227) (board 203) (board 1626) (board 539))
    (linked t nd allow (board 1227) (board 539) (board 1626) (board 203))
    (linked t nd allow (board 1227) (board 203) (board 1626) (board 602))
    (linked t nd allow (board 1227) (board 602) (board 1626) (board 203))
    (linked t nd allow (board 1227) (board 203) (board 1626) (board 651))
    (linked t nd allow (board 1227) (board 651) (board 1626) (board 203))
    (linked t nd allow (board 1227) (board 539) (board 1626) (board 602))
    (linked t nd allow (board 1227) (board 602) (board 1626) (board 539))
    (linked t nd allow (board 1227) (board 539) (board 1626) (board 651))
    (linked t nd allow (board 1227) (board 651) (board 1626) (board 539))
    (linked t nd allow (board 1227) (board 602) (board 1626) (board 651))
    (linked t nd allow (board 1227) (board 651) (board 1626) (board 602))

private theorem grid6 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 : BitVec 4)
    (hit0_0 : v0_0=2 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=2 ∨ v0_1=6 ∨ v0_1=8)
    (hit0_2 : v0_2=2 ∨ v0_2=8 ∨ v0_2=10)
    (hit0_3 : v0_3=2 ∨ v0_3=12 ∨ v0_3=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=9)
    (hit1_2 : v1_2=5)
    (hit1_3 : v1_3=5 ∨ v1_3=9 ∨ v1_3=12 ∨ v1_3=14)
    (hit2_0 : v2_0=10 ∨ v2_0=13)
    (hit2_1 : v2_1=8 ∨ v2_1=13)
    (hit2_2 : v2_2=5 ∨ v2_2=8 ∨ v2_2=10 ∨ v2_2=13)
    (hit2_3 : v2_3=5)
    (hit3_0 : v3_0=6 ∨ v3_0=12 ∨ v3_0=13)
    (hit3_1 : v3_1=6 ∨ v3_1=8 ∨ v3_1=9 ∨ v3_1=13)
    (hit3_2 : v3_2=8 ∨ v3_2=13)
    (hit3_3 : v3_3=9 ∨ v3_3=12)
    (rel0_0_1_3 : v0_0=v1_3 → v0_3=v0_0 ∧ v1_0=v0_0)
    (rel0_3_1_0 : v0_3=v1_0 → v0_0=v0_3 ∧ v1_3=v0_3)
    (rel0_0_2_2 : v0_0=v2_2 → v0_2=v0_0 ∧ v2_0=v0_0)
    (rel0_2_2_0 : v0_2=v2_0 → v0_0=v0_2 ∧ v2_2=v0_2)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_0_3_1 : v0_0=v3_1 → v0_1=v0_0 ∧ v3_0=v0_0)
    (rel0_1_3_0 : v0_1=v3_0 → v0_0=v0_1 ∧ v3_1=v0_1)
    (rel0_0_3_3 : v0_0=v3_3 → v0_3=v0_0 ∧ v3_0=v0_0)
    (rel0_3_3_0 : v0_3=v3_0 → v0_0=v0_3 ∧ v3_3=v0_3)
    (rel0_1_3_2 : v0_1=v3_2 → v0_2=v0_1 ∧ v3_1=v0_1)
    (rel0_2_3_1 : v0_2=v3_1 → v0_1=v0_2 ∧ v3_2=v0_2)
    (rel1_2_2_3 : v1_2=v2_3 → v1_3=v1_2 ∧ v2_2=v1_2)
    (rel1_3_2_2 : v1_3=v2_2 → v1_2=v1_3 ∧ v2_3=v1_3)
    (rel1_0_3_3 : v1_0=v3_3 → v1_3=v1_0 ∧ v3_0=v1_0)
    (rel1_3_3_0 : v1_3=v3_0 → v1_0=v1_3 ∧ v3_3=v1_3)
    (rel1_1_3_3 : v1_1=v3_3 → v1_3=v1_1 ∧ v3_1=v1_1)
    (rel1_3_3_1 : v1_3=v3_1 → v1_1=v1_3 ∧ v3_3=v1_3)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_0_3_2 : v2_0=v3_2 → v2_2=v2_0 ∧ v3_0=v2_0)
    (rel2_2_3_0 : v2_2=v3_0 → v2_0=v2_2 ∧ v3_2=v2_2)
    (rel2_1_3_2 : v2_1=v3_2 → v2_2=v2_1 ∧ v3_1=v2_1)
    (rel2_2_3_1 : v2_2=v3_1 → v2_1=v2_2 ∧ v3_2=v2_2) : False := by
  bv_decide
theorem force6 : Forced [(board 585), (board 667), (board 1115), (board 1738)] [(board 219), (board 539), (board 651), (board 1099)] := by
  intro t nd allow hit miss
  exact grid6
    (cell t (board 585) (board 219))
    (cell t (board 585) (board 539))
    (cell t (board 585) (board 651))
    (cell t (board 585) (board 1099))
    (cell t (board 667) (board 219))
    (cell t (board 667) (board 539))
    (cell t (board 667) (board 651))
    (cell t (board 667) (board 1099))
    (cell t (board 1115) (board 219))
    (cell t (board 1115) (board 539))
    (cell t (board 1115) (board 651))
    (cell t (board 1115) (board 1099))
    (cell t (board 1738) (board 219))
    (cell t (board 1738) (board 539))
    (cell t (board 1738) (board 651))
    (cell t (board 1738) (board 1099))
    (makes t allow (board 585) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 539) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=6 ∨ k=8) (by decide +kernel))
    (makes t allow (board 585) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 585) (board 1099) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 667) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 667) (board 539) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 667) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 667) (board 1099) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=9 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1115) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=10 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1115) (board 539) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1115) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5 ∨ k=8 ∨ k=10 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1115) (board 1099) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=5) (by decide +kernel))
    (makes t allow (board 1738) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=12 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1738) (board 539) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=6 ∨ k=8 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1738) (board 651) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1738) (board 1099) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9 ∨ k=12) (by decide +kernel))
    (linked t nd allow (board 585) (board 219) (board 667) (board 1099))
    (linked t nd allow (board 585) (board 1099) (board 667) (board 219))
    (linked t nd allow (board 585) (board 219) (board 1115) (board 651))
    (linked t nd allow (board 585) (board 651) (board 1115) (board 219))
    (linked t nd allow (board 585) (board 539) (board 1115) (board 651))
    (linked t nd allow (board 585) (board 651) (board 1115) (board 539))
    (linked t nd allow (board 585) (board 219) (board 1738) (board 539))
    (linked t nd allow (board 585) (board 539) (board 1738) (board 219))
    (linked t nd allow (board 585) (board 219) (board 1738) (board 1099))
    (linked t nd allow (board 585) (board 1099) (board 1738) (board 219))
    (linked t nd allow (board 585) (board 539) (board 1738) (board 651))
    (linked t nd allow (board 585) (board 651) (board 1738) (board 539))
    (linked t nd allow (board 667) (board 651) (board 1115) (board 1099))
    (linked t nd allow (board 667) (board 1099) (board 1115) (board 651))
    (linked t nd allow (board 667) (board 219) (board 1738) (board 1099))
    (linked t nd allow (board 667) (board 1099) (board 1738) (board 219))
    (linked t nd allow (board 667) (board 539) (board 1738) (board 1099))
    (linked t nd allow (board 667) (board 1099) (board 1738) (board 539))
    (linked t nd allow (board 1115) (board 219) (board 1738) (board 539))
    (linked t nd allow (board 1115) (board 539) (board 1738) (board 219))
    (linked t nd allow (board 1115) (board 219) (board 1738) (board 651))
    (linked t nd allow (board 1115) (board 651) (board 1738) (board 219))
    (linked t nd allow (board 1115) (board 539) (board 1738) (board 651))
    (linked t nd allow (board 1115) (board 651) (board 1738) (board 539))

private theorem grid7 (v0_0 v0_1 v0_2 v0_3 v1_0 v1_1 v1_2 v1_3 v2_0 v2_1 v2_2 v2_3 v3_0 v3_1 v3_2 v3_3 v4_0 v4_1 v4_2 v4_3 : BitVec 4)
    (hit0_0 : v0_0=2 ∨ v0_0=6 ∨ v0_0=10 ∨ v0_0=12)
    (hit0_1 : v0_1=0 ∨ v0_1=2 ∨ v0_1=6)
    (hit0_2 : v0_2=0 ∨ v0_2=2 ∨ v0_2=4 ∨ v0_2=6 ∨ v0_2=8 ∨ v0_2=10 ∨ v0_2=12 ∨ v0_2=14)
    (hit0_3 : v0_3=2 ∨ v0_3=6 ∨ v0_3=8 ∨ v0_3=14)
    (hit1_0 : v1_0=12)
    (hit1_1 : v1_1=0 ∨ v1_1=9)
    (hit1_2 : v1_2=0 ∨ v1_2=4 ∨ v1_2=12 ∨ v1_2=14)
    (hit1_3 : v1_3=9 ∨ v1_3=14)
    (hit2_0 : v2_0=10 ∨ v2_0=13)
    (hit2_1 : v2_1=0 ∨ v2_1=13)
    (hit2_2 : v2_2=0 ∨ v2_2=4 ∨ v2_2=8 ∨ v2_2=10)
    (hit2_3 : v2_3=8)
    (hit3_0 : v3_0=13)
    (hit3_1 : v3_1=0 ∨ v3_1=9 ∨ v3_1=13)
    (hit3_2 : v3_2=0)
    (hit3_3 : v3_3=9)
    (hit4_0 : v4_0=13)
    (hit4_1 : v4_1=9 ∨ v4_1=13)
    (hit4_2 : v4_2=4)
    (hit4_3 : v4_3=9)
    (rel0_0_1_2 : v0_0=v1_2 → v0_2=v0_0 ∧ v1_0=v0_0)
    (rel0_2_1_0 : v0_2=v1_0 → v0_0=v0_2 ∧ v1_2=v0_2)
    (rel0_1_1_2 : v0_1=v1_2 → v0_2=v0_1 ∧ v1_1=v0_1)
    (rel0_2_1_1 : v0_2=v1_1 → v0_1=v0_2 ∧ v1_2=v0_2)
    (rel0_2_1_3 : v0_2=v1_3 → v0_3=v0_2 ∧ v1_2=v0_2)
    (rel0_3_1_2 : v0_3=v1_2 → v0_2=v0_3 ∧ v1_3=v0_3)
    (rel0_0_2_2 : v0_0=v2_2 → v0_2=v0_0 ∧ v2_0=v0_0)
    (rel0_2_2_0 : v0_2=v2_0 → v0_0=v0_2 ∧ v2_2=v0_2)
    (rel0_1_2_2 : v0_1=v2_2 → v0_2=v0_1 ∧ v2_1=v0_1)
    (rel0_2_2_1 : v0_2=v2_1 → v0_1=v0_2 ∧ v2_2=v0_2)
    (rel0_2_2_3 : v0_2=v2_3 → v0_3=v0_2 ∧ v2_2=v0_2)
    (rel0_3_2_2 : v0_3=v2_2 → v0_2=v0_3 ∧ v2_3=v0_3)
    (rel0_1_3_2 : v0_1=v3_2 → v0_2=v0_1 ∧ v3_1=v0_1)
    (rel0_2_3_1 : v0_2=v3_1 → v0_1=v0_2 ∧ v3_2=v0_2)
    (rel1_1_2_2 : v1_1=v2_2 → v1_2=v1_1 ∧ v2_1=v1_1)
    (rel1_2_2_1 : v1_2=v2_1 → v1_1=v1_2 ∧ v2_2=v1_2)
    (rel1_1_3_2 : v1_1=v3_2 → v1_2=v1_1 ∧ v3_1=v1_1)
    (rel1_2_3_1 : v1_2=v3_1 → v1_1=v1_2 ∧ v3_2=v1_2)
    (rel1_1_3_3 : v1_1=v3_3 → v1_3=v1_1 ∧ v3_1=v1_1)
    (rel1_3_3_1 : v1_3=v3_1 → v1_1=v1_3 ∧ v3_3=v1_3)
    (rel1_1_4_3 : v1_1=v4_3 → v1_3=v1_1 ∧ v4_1=v1_1)
    (rel1_3_4_1 : v1_3=v4_1 → v1_1=v1_3 ∧ v4_3=v1_3)
    (rel2_0_3_1 : v2_0=v3_1 → v2_1=v2_0 ∧ v3_0=v2_0)
    (rel2_1_3_0 : v2_1=v3_0 → v2_0=v2_1 ∧ v3_1=v2_1)
    (rel2_1_3_2 : v2_1=v3_2 → v2_2=v2_1 ∧ v3_1=v2_1)
    (rel2_2_3_1 : v2_2=v3_1 → v2_1=v2_2 ∧ v3_2=v2_2)
    (rel2_0_4_1 : v2_0=v4_1 → v2_1=v2_0 ∧ v4_0=v2_0)
    (rel2_1_4_0 : v2_1=v4_0 → v2_0=v2_1 ∧ v4_1=v2_1)
    (rel3_0_4_1 : v3_0=v4_1 → v3_1=v3_0 ∧ v4_0=v3_0)
    (rel3_1_4_0 : v3_1=v4_0 → v3_0=v3_1 ∧ v4_1=v3_1)
    (rel3_1_4_3 : v3_1=v4_3 → v3_3=v3_1 ∧ v4_1=v3_1)
    (rel3_3_4_1 : v3_3=v4_1 → v3_1=v3_3 ∧ v4_3=v3_3) : False := by
  bv_decide
theorem force7 : Forced [(board 585), (board 667), (board 1115), (board 1171), (board 1178)] [(board 219), (board 602), (board 1170), (board 1563)] := by
  intro t nd allow hit miss
  exact grid7
    (cell t (board 585) (board 219))
    (cell t (board 585) (board 602))
    (cell t (board 585) (board 1170))
    (cell t (board 585) (board 1563))
    (cell t (board 667) (board 219))
    (cell t (board 667) (board 602))
    (cell t (board 667) (board 1170))
    (cell t (board 667) (board 1563))
    (cell t (board 1115) (board 219))
    (cell t (board 1115) (board 602))
    (cell t (board 1115) (board 1170))
    (cell t (board 1115) (board 1563))
    (cell t (board 1171) (board 219))
    (cell t (board 1171) (board 602))
    (cell t (board 1171) (board 1170))
    (cell t (board 1171) (board 1563))
    (cell t (board 1178) (board 219))
    (cell t (board 1178) (board 602))
    (cell t (board 1178) (board 1170))
    (cell t (board 1178) (board 1563))
    (makes t allow (board 585) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=6 ∨ k=10 ∨ k=12) (by decide +kernel))
    (makes t allow (board 585) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=6) (by decide +kernel))
    (makes t allow (board 585) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=2 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 585) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=2 ∨ k=6 ∨ k=8 ∨ k=14) (by decide +kernel))
    (makes t allow (board 667) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=12) (by decide +kernel))
    (makes t allow (board 667) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9) (by decide +kernel))
    (makes t allow (board 667) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=4 ∨ k=12 ∨ k=14) (by decide +kernel))
    (makes t allow (board 667) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9 ∨ k=14) (by decide +kernel))
    (makes t allow (board 1115) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=10 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1115) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1115) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=4 ∨ k=8 ∨ k=10) (by decide +kernel))
    (makes t allow (board 1115) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=8) (by decide +kernel))
    (makes t allow (board 1171) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1171) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0 ∨ k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1171) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=0) (by decide +kernel))
    (makes t allow (board 1171) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (makes t allow (board 1178) (board 219) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=13) (by decide +kernel))
    (makes t allow (board 1178) (board 602) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9 ∨ k=13) (by decide +kernel))
    (makes t allow (board 1178) (board 1170) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=4) (by decide +kernel))
    (makes t allow (board 1178) (board 1563) (hit _ (by decide)) (miss _ (by decide)) (fun k => k=9) (by decide +kernel))
    (linked t nd allow (board 585) (board 219) (board 667) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 667) (board 219))
    (linked t nd allow (board 585) (board 602) (board 667) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 667) (board 602))
    (linked t nd allow (board 585) (board 1170) (board 667) (board 1563))
    (linked t nd allow (board 585) (board 1563) (board 667) (board 1170))
    (linked t nd allow (board 585) (board 219) (board 1115) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1115) (board 219))
    (linked t nd allow (board 585) (board 602) (board 1115) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1115) (board 602))
    (linked t nd allow (board 585) (board 1170) (board 1115) (board 1563))
    (linked t nd allow (board 585) (board 1563) (board 1115) (board 1170))
    (linked t nd allow (board 585) (board 602) (board 1171) (board 1170))
    (linked t nd allow (board 585) (board 1170) (board 1171) (board 602))
    (linked t nd allow (board 667) (board 602) (board 1115) (board 1170))
    (linked t nd allow (board 667) (board 1170) (board 1115) (board 602))
    (linked t nd allow (board 667) (board 602) (board 1171) (board 1170))
    (linked t nd allow (board 667) (board 1170) (board 1171) (board 602))
    (linked t nd allow (board 667) (board 602) (board 1171) (board 1563))
    (linked t nd allow (board 667) (board 1563) (board 1171) (board 602))
    (linked t nd allow (board 667) (board 602) (board 1178) (board 1563))
    (linked t nd allow (board 667) (board 1563) (board 1178) (board 602))
    (linked t nd allow (board 1115) (board 219) (board 1171) (board 602))
    (linked t nd allow (board 1115) (board 602) (board 1171) (board 219))
    (linked t nd allow (board 1115) (board 602) (board 1171) (board 1170))
    (linked t nd allow (board 1115) (board 1170) (board 1171) (board 602))
    (linked t nd allow (board 1115) (board 219) (board 1178) (board 602))
    (linked t nd allow (board 1115) (board 602) (board 1178) (board 219))
    (linked t nd allow (board 1171) (board 219) (board 1178) (board 602))
    (linked t nd allow (board 1171) (board 602) (board 1178) (board 219))
    (linked t nd allow (board 1171) (board 602) (board 1178) (board 1563))
    (linked t nd allow (board 1171) (board 1563) (board 1178) (board 602))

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
private theorem excluded0 : NoTemplate [585,667,1171,1626] := grid_excludes [585,667,1171,1626] [219,602,1170,1563] force0 (by decide +kernel)
private theorem excluded1 : NoTemplate [585,667,1115,1227] := grid_excludes [585,667,1115,1227] [539,651,1099] force1 (by decide +kernel)
private theorem excluded2 : NoTemplate [585,667,1227,1619] := grid_excludes [585,667,1227,1619] [595,651,1563,1603] force2 (by decide +kernel)
private theorem excluded3 : NoTemplate [585,667,1171,1738] := grid_excludes [585,667,1171,1738] [219,714,1170,1731] force3 (by decide +kernel)
private theorem excluded4 : NoTemplate [585,667,1234,1675] := grid_excludes [585,667,1234,1675] [219,651,1731] force4 (by decide +kernel)
private theorem excluded5 : NoTemplate [585,667,1227,1626] := grid_excludes [585,667,1227,1626] [203,539,602,651,1099,1610] force5 (by decide +kernel)
private theorem excluded6 : NoTemplate [585,667,1115,1738] := grid_excludes [585,667,1115,1738] [219,539,651,1099] force6 (by decide +kernel)
private theorem excluded7 : NoTemplate [585,667,1115,1171,1178] := grid_excludes [585,667,1115,1171,1178] [219,602,1170,1563] force7 (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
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
theorem price1755 : LocalCase zeroWord usedChart 13 := templates_suffice blockedTemplates
end Choice805.Orbit
