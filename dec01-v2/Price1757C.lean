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
def usedChart : S := board 1757
def raw : Fin 30 → Nat := ![597,604,653,668,669,716,724,725,732,1101,1116,1117,1181,1228,1229,1237,1241,1244,1612,1620,1621,1628,1676,1677,1685,1689,1692,1740,1745,1748]
private def rowsU : List S := (([0, 2, 3, 4, 6, 7, 9, 10] : List V).sublists).map List.toFinset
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

private def checkedCover {m : Nat} (r:M) (g : Fin m → Fin 30) :=
  decide (r.leaves.length ≤ 14) && r.eval (input zeroWord) &&
  (clauses r).all knownGood && rowsU.all (fun y =>
      !(bandB y && knownGood y && !(r.eval (input y))) ||
      (List.finRange m).any (fun a => domB y (board (raw (g a)))))

private theorem escape {m : Nat} (r:M) (g : Fin m → Fin 30) (h : checkedCover r g=true)
    (t : D) (ht : Branch zeroWord usedChart t)
    (no : ¬∃ r : M, Covers t r ∧ r.leaves.length ≤14) :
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

def g0 : Fin 6 → Fin 30 := ![12,15,16,24,25,28]
private def cover0 : M := (.node .or (.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4)))) (.node .and (.node .and (.leaf 2) (.leaf 3)) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))))
private theorem certify0 : checkedCover cover0 g0=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g1 : Fin 5 → Fin 30 := ![9,11,14,17,18]
private def cover1 : M := (.node .or (.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4)))) (.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 10)))))
private theorem certify1 : checkedCover cover1 g1=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g2 : Fin 5 → Fin 30 := ![2,4,5,23,26]
private def cover2 : M := (.node .or (.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4)))) (.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 7)))))
private theorem certify2 : checkedCover cover2 g2=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g3 : Fin 5 → Fin 30 := ![0,1,7,20,29]
private def cover3 : M := (.node .or (.node .and (.node .and (.leaf 3) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7)))) (.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 7)))))
private theorem certify3 : checkedCover cover3 g3=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g4 : Fin 12 → Fin 30 := ![1,5,8,12,15,16,19,22,25,26,28,29]
private def cover4 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 10) (.leaf 6)) (.leaf 3)) (.leaf 2)) (.node .and (.node .and (.node .and (.leaf 9) (.node .or (.leaf 6) (.node .and (.node .and (.node .or (.leaf 10) (.leaf 3)) (.leaf 7)) (.leaf 2)))) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.leaf 3))) (.leaf 0)))
private theorem certify4 : checkedCover cover4 g4=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g5 : Fin 12 → Fin 30 := ![1,6,12,13,16,17,18,21,24,25,28,29]
private def cover5 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 7) (.leaf 9)) (.leaf 3)) (.leaf 2)) (.node .and (.node .and (.node .and (.leaf 6) (.node .or (.leaf 9) (.node .and (.node .and (.node .or (.leaf 7) (.leaf 3)) (.leaf 10)) (.leaf 2)))) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.leaf 3))) (.leaf 0)))
private theorem certify5 : checkedCover cover5 g5=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g6 : Fin 12 → Fin 30 := ![3,5,10,15,16,17,18,24,25,26,27,28]
private def cover6 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 4) (.leaf 9)) (.leaf 6)) (.leaf 2)) (.node .and (.node .and (.node .and (.leaf 3) (.node .or (.leaf 9) (.node .and (.node .and (.node .or (.leaf 4) (.leaf 6)) (.leaf 10)) (.leaf 2)))) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.leaf 6))) (.leaf 0)))
private theorem certify6 : checkedCover cover6 g6=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g7 : Fin 12 → Fin 30 := ![2,5,9,14,15,16,18,23,24,25,27,28]
private def cover7 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 6)) (.leaf 3)) (.leaf 0)) (.node .and (.node .and (.node .and (.node .or (.leaf 9) (.node .and (.node .and (.leaf 10) (.node .or (.leaf 0) (.leaf 6))) (.leaf 3))) (.node .or (.node .and (.leaf 7) (.leaf 3)) (.leaf 6))) (.leaf 4)) (.leaf 2)))
private theorem certify7 : checkedCover cover7 g7=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g8 : Fin 12 → Fin 30 := ![0,1,9,11,12,16,18,20,21,24,25,28]
private def cover8 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 3)) (.leaf 6)) (.leaf 0)) (.node .and (.node .and (.node .and (.node .or (.leaf 9) (.node .and (.node .and (.leaf 10) (.node .or (.leaf 0) (.leaf 3))) (.leaf 6))) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.leaf 3))) (.leaf 7)) (.leaf 2)))
private theorem certify8 : checkedCover cover8 g8=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g9 : Fin 12 → Fin 30 := ![0,1,2,4,5,7,8,12,15,16,25,28]
private def cover9 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 9)) (.leaf 0)) (.node .and (.node .and (.node .and (.node .or (.leaf 6) (.node .and (.node .and (.leaf 7) (.node .or (.leaf 0) (.leaf 3))) (.leaf 9))) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.leaf 3))) (.leaf 10)) (.leaf 2)))
private theorem certify9 : checkedCover cover9 g9=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g10 : Fin 14 → Fin 30 := ![1,2,4,6,9,11,14,18,21,23,25,26,28,29]
private def cover10 : M := (.node .and (.node .and (.node .or (.node .and (.leaf 9) (.leaf 6)) (.node .and (.node .and (.leaf 10) (.leaf 7)) (.leaf 4))) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 0)) (.leaf 4)) (.node .and (.leaf 6) (.leaf 3)))) (.node .or (.leaf 0) (.node .and (.leaf 7) (.leaf 2))))
private theorem certify10 : checkedCover cover10 g10=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g11 : Fin 14 → Fin 30 := ![1,2,4,5,8,9,11,14,16,17,19,23,28,29]
private def cover11 : M := (.node .and (.node .and (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .and (.node .and (.leaf 7) (.leaf 10)) (.leaf 4))) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 0)) (.leaf 4)) (.node .and (.leaf 9) (.leaf 3)))) (.node .or (.leaf 0) (.node .and (.leaf 10) (.leaf 2))))
private theorem certify11 : checkedCover cover11 g11=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g12 : Fin 14 → Fin 30 := ![0,3,5,7,9,11,14,18,20,25,26,27,28,29]
private def cover12 : M := (.node .and (.node .and (.node .or (.node .and (.leaf 9) (.leaf 3)) (.node .and (.node .and (.leaf 10) (.leaf 4)) (.leaf 7))) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 0)) (.leaf 7)) (.node .and (.leaf 3) (.leaf 6)))) (.node .or (.leaf 0) (.node .and (.leaf 4) (.leaf 2))))
private theorem certify12 : checkedCover cover12 g12=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g13 : Fin 14 → Fin 30 := ![0,1,5,7,8,9,11,14,16,17,20,22,25,26]
private def cover13 : M := (.node .and (.node .and (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.node .and (.leaf 4) (.leaf 10)) (.leaf 7))) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 0)) (.leaf 7)) (.node .and (.leaf 9) (.leaf 6)))) (.node .or (.leaf 0) (.node .and (.leaf 10) (.leaf 2))))
private theorem certify13 : checkedCover cover13 g13=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g14 : Fin 14 → Fin 30 := ![0,2,4,5,7,10,16,17,18,20,23,27,28,29]
private def cover14 : M := (.node .and (.node .and (.node .or (.node .and (.leaf 6) (.leaf 3)) (.node .and (.node .and (.leaf 7) (.leaf 4)) (.leaf 10))) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 0)) (.leaf 10)) (.node .and (.leaf 3) (.leaf 9)))) (.node .or (.leaf 0) (.node .and (.leaf 4) (.leaf 2))))
private theorem certify14 : checkedCover cover14 g14=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g15 : Fin 14 → Fin 30 := ![0,1,2,4,7,13,16,17,18,20,21,23,25,26]
private def cover15 : M := (.node .and (.node .and (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .and (.node .and (.leaf 4) (.leaf 7)) (.leaf 10))) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 0)) (.leaf 10)) (.node .and (.leaf 6) (.leaf 9)))) (.node .or (.leaf 0) (.node .and (.leaf 7) (.leaf 2))))
private theorem certify15 : checkedCover cover15 g15=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g16 : Fin 14 → Fin 30 := ![0,5,7,9,14,15,16,18,20,24,25,27,28,29]
private def cover16 : M := (.node .and (.node .and (.node .and (.node .or (.node .and (.leaf 10) (.node .or (.leaf 0) (.leaf 6))) (.leaf 9)) (.node .or (.node .and (.leaf 7) (.leaf 2)) (.leaf 6))) (.leaf 3)) (.node .or (.node .and (.leaf 9) (.leaf 0)) (.node .and (.leaf 4) (.leaf 2))))
private theorem certify16 : checkedCover cover16 g16=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g17 : Fin 14 → Fin 30 := ![0,2,5,7,15,16,18,20,23,24,25,27,28,29]
private def cover17 : M := (.node .and (.node .and (.node .and (.node .or (.node .and (.leaf 7) (.node .or (.leaf 0) (.leaf 9))) (.leaf 6)) (.node .or (.node .and (.leaf 10) (.leaf 2)) (.leaf 9))) (.leaf 3)) (.node .or (.node .and (.leaf 6) (.leaf 0)) (.node .and (.leaf 4) (.leaf 2))))
private theorem certify17 : checkedCover cover17 g17=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g18 : Fin 14 → Fin 30 := ![1,2,4,9,11,12,16,18,21,23,24,25,26,28]
private def cover18 : M := (.node .and (.node .and (.node .and (.node .or (.node .and (.leaf 10) (.node .or (.leaf 0) (.leaf 3))) (.leaf 9)) (.node .or (.node .and (.leaf 4) (.leaf 2)) (.leaf 3))) (.leaf 6)) (.node .or (.node .and (.leaf 9) (.leaf 0)) (.node .and (.leaf 7) (.leaf 2))))
private theorem certify18 : checkedCover cover18 g18=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g19 : Fin 14 → Fin 30 := ![0,1,2,4,12,16,18,20,21,23,24,25,26,28]
private def cover19 : M := (.node .and (.node .and (.node .and (.node .or (.node .and (.leaf 4) (.node .or (.leaf 0) (.leaf 9))) (.leaf 3)) (.node .or (.node .and (.leaf 10) (.leaf 2)) (.leaf 9))) (.leaf 6)) (.node .or (.node .and (.leaf 3) (.leaf 0)) (.node .and (.leaf 7) (.leaf 2))))
private theorem certify19 : checkedCover cover19 g19=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g20 : Fin 14 → Fin 30 := ![1,2,4,5,8,9,11,12,14,15,16,17,25,28]
private def cover20 : M := (.node .and (.node .and (.node .and (.node .or (.node .and (.leaf 7) (.node .or (.leaf 0) (.leaf 3))) (.leaf 6)) (.node .or (.node .and (.leaf 4) (.leaf 2)) (.leaf 3))) (.leaf 9)) (.node .or (.node .and (.leaf 6) (.leaf 0)) (.node .and (.leaf 10) (.leaf 2))))
private theorem certify20 : checkedCover cover20 g20=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g21 : Fin 14 → Fin 30 := ![0,1,5,7,8,9,11,12,14,15,16,17,25,28]
private def cover21 : M := (.node .and (.node .and (.node .and (.node .or (.node .and (.leaf 4) (.node .or (.leaf 0) (.leaf 6))) (.leaf 3)) (.node .or (.node .and (.leaf 7) (.leaf 2)) (.leaf 6))) (.leaf 9)) (.node .or (.node .and (.leaf 3) (.leaf 0)) (.node .and (.leaf 10) (.leaf 2))))
private theorem certify21 : checkedCover cover21 g21=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel

def ChoiceRows (v0 : Fin 6) (v1 : Fin 5) (v2 : Fin 5) (v3 : Fin 5) (v4 : Fin 12) (v5 : Fin 12) (v6 : Fin 12) (v7 : Fin 12) (v8 : Fin 12) (v9 : Fin 12) (v10 : Fin 14) (v11 : Fin 14) (v12 : Fin 14) (v13 : Fin 14) (v14 : Fin 14) (v15 : Fin 14) (v16 : Fin 14) (v17 : Fin 14) (v18 : Fin 14) (v19 : Fin 14) (v20 : Fin 14) (v21 : Fin 14) : List (Fin 30) := [g0 v0, g1 v1, g2 v2, g3 v3, g4 v4, g5 v5, g6 v6, g7 v7, g8 v8, g9 v9, g10 v10, g11 v11, g12 v12, g13 v13, g14 v14, g15 v15, g16 v16, g17 v17, g18 v18, g19 v19, g20 v20, g21 v21]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem escapeAll (t : D) (ht : Branch zeroWord usedChart t)
    (no : ¬∃ r : M, Covers t r ∧ r.leaves.length ≤14) :
    ∃ v0 : Fin 6, ∃ v1 : Fin 5, ∃ v2 : Fin 5, ∃ v3 : Fin 5, ∃ v4 : Fin 12, ∃ v5 : Fin 12, ∃ v6 : Fin 12, ∃ v7 : Fin 12, ∃ v8 : Fin 12, ∃ v9 : Fin 12, ∃ v10 : Fin 14, ∃ v11 : Fin 14, ∃ v12 : Fin 14, ∃ v13 : Fin 14, ∃ v14 : Fin 14, ∃ v15 : Fin 14, ∃ v16 : Fin 14, ∃ v17 : Fin 14, ∃ v18 : Fin 14, ∃ v19 : Fin 14, ∃ v20 : Fin 14, ∃ v21 : Fin 14, ∀ k ∈ ChoiceRows v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21, t.eval (input (board (raw k)))=true := by
  obtain ⟨v0,h0⟩ := escape _ _ certify0 t ht no
  obtain ⟨v1,h1⟩ := escape _ _ certify1 t ht no
  obtain ⟨v2,h2⟩ := escape _ _ certify2 t ht no
  obtain ⟨v3,h3⟩ := escape _ _ certify3 t ht no
  obtain ⟨v4,h4⟩ := escape _ _ certify4 t ht no
  obtain ⟨v5,h5⟩ := escape _ _ certify5 t ht no
  obtain ⟨v6,h6⟩ := escape _ _ certify6 t ht no
  obtain ⟨v7,h7⟩ := escape _ _ certify7 t ht no
  obtain ⟨v8,h8⟩ := escape _ _ certify8 t ht no
  obtain ⟨v9,h9⟩ := escape _ _ certify9 t ht no
  obtain ⟨v10,h10⟩ := escape _ _ certify10 t ht no
  obtain ⟨v11,h11⟩ := escape _ _ certify11 t ht no
  obtain ⟨v12,h12⟩ := escape _ _ certify12 t ht no
  obtain ⟨v13,h13⟩ := escape _ _ certify13 t ht no
  obtain ⟨v14,h14⟩ := escape _ _ certify14 t ht no
  obtain ⟨v15,h15⟩ := escape _ _ certify15 t ht no
  obtain ⟨v16,h16⟩ := escape _ _ certify16 t ht no
  obtain ⟨v17,h17⟩ := escape _ _ certify17 t ht no
  obtain ⟨v18,h18⟩ := escape _ _ certify18 t ht no
  obtain ⟨v19,h19⟩ := escape _ _ certify19 t ht no
  obtain ⟨v20,h20⟩ := escape _ _ certify20 t ht no
  obtain ⟨v21,h21⟩ := escape _ _ certify21 t ht no
  refine ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,?_⟩
  intro k hk
  simp only [ChoiceRows,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> assumption
end Choice805.Orbit

namespace Choice805.Orbit
open PEqualNP.MetaComplexity
def templates : Fin 46 → List Nat := ![[585,597,716,1237],[585,604,1229,1692],[585,669,725,1117],[585,669,1229,1748],[585,669,1244,1748],[585,597,669,1229],[585,597,1229,1692],[585,597,716,1241],[585,597,653,1181],[585,604,1181,1229],[585,669,725,1244],[585,604,1229,1237],[585,604,1229,1689],[585,597,653,1689],[585,597,716,1689],[585,669,1117,1748],[585,597,1229,1677],[585,604,1229,1685],[585,604,1244,1692],[585,597,716,1181],[585,597,716,1745],[585,604,716,1689],[585,597,1229,1685],[585,597,1244,1692],[585,604,1229,1241],[585,669,1117,1237],[585,669,1117,1241],[585,669,1229,1621],[585,669,1237,1244],[585,669,1241,1244],[585,669,1244,1689],[585,669,1244,1745],[585,597,653,1241],[585,597,1181,1740],[585,604,716,1181],[585,604,1181,1740],[585,604,1229,1745],[585,669,1117,1745],[585,669,1244,1685],[585,1244,1692,1748],[585,604,716,1241],[585,604,716,1685],[585,597,668,1181,1244],[585,604,668,1181,1244],[585,597,653,1244],[585,597,716,1685]]
private structure Rule where
  j : Fin 46
  a : Fin 75
  s0 : Fin 30
  s1 : Fin 30
  s2 : Fin 30
  s3 : Fin 30
private def rules : Fin 231 → Rule := ![⟨0,27,0,5,15,0⟩,⟨0,29,0,18,24,0⟩,⟨0,31,1,2,12,1⟩,⟨0,33,1,9,12,1⟩,⟨0,35,2,18,24,2⟩,⟨0,37,5,9,15,5⟩,⟨1,27,1,14,26,1⟩,⟨1,29,1,17,23,1⟩,⟨1,31,5,11,29,5⟩,⟨1,33,4,18,29,4⟩,⟨1,35,5,17,20,5⟩,⟨1,37,7,18,26,7⟩,⟨2,27,4,7,11,4⟩,⟨2,29,4,11,20,4⟩,⟨2,31,4,7,14,4⟩,⟨2,33,11,20,23,11⟩,⟨2,35,7,14,23,7⟩,⟨2,37,14,20,23,14⟩,⟨3,27,4,14,29,4⟩,⟨3,29,11,23,29,11⟩,⟨3,31,7,11,26,7⟩,⟨3,33,4,17,20,4⟩,⟨3,35,14,20,26,14⟩,⟨3,37,7,17,23,7⟩,⟨4,27,4,17,29,4⟩,⟨4,29,11,26,29,11⟩,⟨4,31,7,17,26,7⟩,⟨4,33,17,20,26,17⟩,⟨4,35,14,26,29,14⟩,⟨4,37,17,23,29,17⟩,⟨5,27,0,4,14,0⟩,⟨5,29,0,11,23,0⟩,⟨5,31,2,7,11,2⟩,⟨5,33,4,9,20,4⟩,⟨5,35,2,14,20,2⟩,⟨5,37,7,9,23,7⟩,⟨6,27,0,14,26,0⟩,⟨6,29,0,17,23,0⟩,⟨6,31,2,11,29,2⟩,⟨6,33,4,9,29,4⟩,⟨6,35,2,17,20,2⟩,⟨6,37,7,9,26,7⟩,⟨7,27,0,5,16,0⟩,⟨7,29,0,18,25,0⟩,⟨7,31,1,2,16,1⟩,⟨7,33,1,9,25,1⟩,⟨7,35,2,18,28,2⟩,⟨7,37,5,9,28,5⟩,⟨8,27,0,2,12,0⟩,⟨8,29,0,9,12,0⟩,⟨8,31,0,2,15,0⟩,⟨8,33,0,9,24,0⟩,⟨8,35,2,9,15,2⟩,⟨8,37,2,9,24,2⟩,⟨9,27,1,12,14,1⟩,⟨9,29,1,12,23,1⟩,⟨9,31,5,11,15,5⟩,⟨9,33,4,18,24,4⟩,⟨9,35,5,15,20,5⟩,⟨9,37,7,18,24,7⟩,⟨10,27,4,7,17,4⟩,⟨10,29,11,20,26,11⟩,⟨10,35,14,23,29,14⟩,⟨11,27,1,14,15,1⟩,⟨11,29,1,23,24,1⟩,⟨11,31,5,11,12,5⟩,⟨11,33,4,12,18,4⟩,⟨11,35,5,20,24,5⟩,⟨11,37,7,15,18,7⟩,⟨12,27,1,14,25,1⟩,⟨12,29,1,16,23,1⟩,⟨12,31,5,11,28,5⟩,⟨12,33,4,18,28,4⟩,⟨12,35,5,16,20,5⟩,⟨12,37,7,18,25,7⟩,⟨13,27,0,2,25,0⟩,⟨13,29,0,9,16,0⟩,⟨13,31,0,2,28,0⟩,⟨13,33,0,9,28,0⟩,⟨13,35,2,9,16,2⟩,⟨13,37,2,9,25,2⟩,⟨14,27,0,5,25,0⟩,⟨14,29,0,16,18,0⟩,⟨14,31,1,2,28,1⟩,⟨14,33,1,9,28,1⟩,⟨14,35,2,16,18,2⟩,⟨14,37,5,9,25,5⟩,⟨15,27,4,11,29,4⟩,⟨15,31,7,14,26,7⟩,⟨15,33,17,20,23,17⟩,⟨16,27,0,14,23,0⟩,⟨16,31,2,11,20,2⟩,⟨16,33,4,7,9,4⟩,⟨17,27,1,14,24,1⟩,⟨17,29,1,15,23,1⟩,⟨17,31,5,11,24,5⟩,⟨17,33,4,15,18,4⟩,⟨17,35,5,12,20,5⟩,⟨17,37,7,12,18,7⟩,⟨18,27,1,17,26,1⟩,⟨18,31,5,17,29,5⟩,⟨18,33,18,26,29,18⟩,⟨19,27,0,5,12,0⟩,⟨19,29,0,12,18,0⟩,⟨19,31,1,2,15,1⟩,⟨19,33,1,9,24,1⟩,⟨19,35,2,15,18,2⟩,⟨19,37,5,9,24,5⟩,⟨20,27,0,5,28,0⟩,⟨20,29,0,18,28,0⟩,⟨20,31,1,2,25,1⟩,⟨20,33,1,9,16,1⟩,⟨20,35,2,18,25,2⟩,⟨20,37,5,9,16,5⟩,⟨21,27,1,5,25,1⟩,⟨21,29,1,16,18,1⟩,⟨21,31,1,5,28,1⟩,⟨21,33,1,18,28,1⟩,⟨21,35,5,16,18,5⟩,⟨21,37,5,18,25,5⟩,⟨22,27,0,14,24,0⟩,⟨22,29,0,15,23,0⟩,⟨22,31,2,11,24,2⟩,⟨22,33,4,9,15,4⟩,⟨22,35,2,12,20,2⟩,⟨22,37,7,9,12,7⟩,⟨23,27,0,17,26,0⟩,⟨23,31,2,17,29,2⟩,⟨23,33,9,26,29,9⟩,⟨24,27,1,14,16,1⟩,⟨24,29,1,23,25,1⟩,⟨24,31,5,11,16,5⟩,⟨24,33,4,18,25,4⟩,⟨24,35,5,20,28,5⟩,⟨24,37,7,18,28,7⟩,⟨25,27,4,11,15,4⟩,⟨25,29,4,11,24,4⟩,⟨25,31,7,12,14,7⟩,⟨25,33,12,20,23,12⟩,⟨25,35,7,14,24,7⟩,⟨25,37,15,20,23,15⟩,⟨26,27,4,11,16,4⟩,⟨26,29,4,11,25,4⟩,⟨26,31,7,14,16,7⟩,⟨26,33,20,23,25,20⟩,⟨26,35,7,14,28,7⟩,⟨26,37,20,23,28,20⟩,⟨27,27,4,14,20,4⟩,⟨27,29,7,11,23,7⟩,⟨28,27,4,15,17,4⟩,⟨28,29,11,24,26,11⟩,⟨28,31,7,12,17,7⟩,⟨28,33,12,20,26,12⟩,⟨28,35,14,24,29,14⟩,⟨28,37,15,23,29,15⟩,⟨29,27,4,16,17,4⟩,⟨29,29,11,25,26,11⟩,⟨29,31,7,16,17,7⟩,⟨29,33,20,25,26,20⟩,⟨29,35,14,28,29,14⟩,⟨29,37,23,28,29,23⟩,⟨30,27,4,17,25,4⟩,⟨30,29,11,16,26,11⟩,⟨30,31,7,17,28,7⟩,⟨30,33,20,26,28,20⟩,⟨30,35,14,16,29,14⟩,⟨30,37,23,25,29,23⟩,⟨31,27,4,17,28,4⟩,⟨31,29,11,26,28,11⟩,⟨31,31,7,17,25,7⟩,⟨31,33,16,20,26,16⟩,⟨31,35,14,25,29,14⟩,⟨31,37,16,23,29,16⟩,⟨32,27,0,2,16,0⟩,⟨32,29,0,9,25,0⟩,⟨32,35,2,9,28,2⟩,⟨33,27,0,12,27,0⟩,⟨33,31,2,15,21,2⟩,⟨33,33,8,9,24,8⟩,⟨34,27,1,5,12,1⟩,⟨34,29,1,12,18,1⟩,⟨34,31,1,5,15,1⟩,⟨34,33,1,18,24,1⟩,⟨34,35,5,15,18,5⟩,⟨34,37,5,18,24,5⟩,⟨35,27,1,12,27,1⟩,⟨35,31,5,15,21,5⟩,⟨35,33,8,18,24,8⟩,⟨36,27,1,14,28,1⟩,⟨36,29,1,23,28,1⟩,⟨36,31,5,11,25,5⟩,⟨36,33,4,16,18,4⟩,⟨36,35,5,20,25,5⟩,⟨36,37,7,16,18,7⟩,⟨37,27,4,11,28,4⟩,⟨37,31,7,14,25,7⟩,⟨37,33,16,20,23,16⟩,⟨38,27,4,17,24,4⟩,⟨38,29,11,15,26,11⟩,⟨38,31,7,17,24,7⟩,⟨38,33,15,20,26,15⟩,⟨38,35,12,14,29,12⟩,⟨38,37,12,23,29,12⟩,⟨39,27,17,26,29,17⟩,⟨40,27,1,5,16,1⟩,⟨40,29,1,18,25,1⟩,⟨40,35,5,18,28,5⟩,⟨41,27,1,5,24,1⟩,⟨41,29,1,15,18,1⟩,⟨41,35,5,12,18,5⟩,⟨42,27,0,3,12,17⟩,⟨42,29,0,10,12,26⟩,⟨42,31,2,6,15,17⟩,⟨42,33,9,19,24,26⟩,⟨42,35,2,13,15,29⟩,⟨42,37,9,22,24,29⟩,⟨43,27,1,3,12,17⟩,⟨43,29,1,10,12,26⟩,⟨43,31,5,6,15,17⟩,⟨43,33,18,19,24,26⟩,⟨43,35,5,13,15,29⟩,⟨43,37,18,22,24,29⟩,⟨44,27,0,2,17,0⟩,⟨44,29,0,9,26,0⟩,⟨44,35,2,9,29,2⟩,⟨45,27,0,5,24,0⟩,⟨45,29,0,15,18,0⟩,⟨45,31,1,2,24,1⟩,⟨45,33,1,9,15,1⟩,⟨45,35,2,12,18,2⟩,⟨45,37,5,9,12,5⟩]

private theorem finiteOr5 (a : Fin 5 → Bool) (i : Fin 5) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr hi))))
private theorem finiteOr6 (a : Fin 6 → Bool) (i : Fin 6) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true := by
  fin_cases i
  · exact (Or.inl hi)
  · exact (Or.inr (Or.inl hi))
  · exact (Or.inr (Or.inr (Or.inl hi)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl hi))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi)))))
private theorem finiteOr12 (a : Fin 12 → Bool) (i : Fin 12) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true := by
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
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi)))))))))))
private theorem finiteOr14 (a : Fin 14 → Bool) (i : Fin 14) (hi : a i=true) : a 0=true ∨ a 1=true ∨ a 2=true ∨ a 3=true ∨ a 4=true ∨ a 5=true ∨ a 6=true ∨ a 7=true ∨ a 8=true ∨ a 9=true ∨ a 10=true ∨ a 11=true ∨ a 12=true ∨ a 13=true := by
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
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi)))))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rootSAT (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Bool)
    (h0 : p12=true ∨ p15=true ∨ p16=true ∨ p24=true ∨ p25=true ∨ p28=true)
    (h1 : p9=true ∨ p11=true ∨ p14=true ∨ p17=true ∨ p18=true)
    (h2 : p2=true ∨ p4=true ∨ p5=true ∨ p23=true ∨ p26=true)
    (h3 : p0=true ∨ p1=true ∨ p7=true ∨ p20=true ∨ p29=true)
    (h4 : p1=true ∨ p5=true ∨ p8=true ∨ p12=true ∨ p15=true ∨ p16=true ∨ p19=true ∨ p22=true ∨ p25=true ∨ p26=true ∨ p28=true ∨ p29=true)
    (h5 : p1=true ∨ p6=true ∨ p12=true ∨ p13=true ∨ p16=true ∨ p17=true ∨ p18=true ∨ p21=true ∨ p24=true ∨ p25=true ∨ p28=true ∨ p29=true)
    (h6 : p3=true ∨ p5=true ∨ p10=true ∨ p15=true ∨ p16=true ∨ p17=true ∨ p18=true ∨ p24=true ∨ p25=true ∨ p26=true ∨ p27=true ∨ p28=true)
    (h7 : p2=true ∨ p5=true ∨ p9=true ∨ p14=true ∨ p15=true ∨ p16=true ∨ p18=true ∨ p23=true ∨ p24=true ∨ p25=true ∨ p27=true ∨ p28=true)
    (h8 : p0=true ∨ p1=true ∨ p9=true ∨ p11=true ∨ p12=true ∨ p16=true ∨ p18=true ∨ p20=true ∨ p21=true ∨ p24=true ∨ p25=true ∨ p28=true)
    (h9 : p0=true ∨ p1=true ∨ p2=true ∨ p4=true ∨ p5=true ∨ p7=true ∨ p8=true ∨ p12=true ∨ p15=true ∨ p16=true ∨ p25=true ∨ p28=true)
    (h10 : p1=true ∨ p2=true ∨ p4=true ∨ p6=true ∨ p9=true ∨ p11=true ∨ p14=true ∨ p18=true ∨ p21=true ∨ p23=true ∨ p25=true ∨ p26=true ∨ p28=true ∨ p29=true)
    (h11 : p1=true ∨ p2=true ∨ p4=true ∨ p5=true ∨ p8=true ∨ p9=true ∨ p11=true ∨ p14=true ∨ p16=true ∨ p17=true ∨ p19=true ∨ p23=true ∨ p28=true ∨ p29=true)
    (h12 : p0=true ∨ p3=true ∨ p5=true ∨ p7=true ∨ p9=true ∨ p11=true ∨ p14=true ∨ p18=true ∨ p20=true ∨ p25=true ∨ p26=true ∨ p27=true ∨ p28=true ∨ p29=true)
    (h13 : p0=true ∨ p1=true ∨ p5=true ∨ p7=true ∨ p8=true ∨ p9=true ∨ p11=true ∨ p14=true ∨ p16=true ∨ p17=true ∨ p20=true ∨ p22=true ∨ p25=true ∨ p26=true)
    (h14 : p0=true ∨ p2=true ∨ p4=true ∨ p5=true ∨ p7=true ∨ p10=true ∨ p16=true ∨ p17=true ∨ p18=true ∨ p20=true ∨ p23=true ∨ p27=true ∨ p28=true ∨ p29=true)
    (h15 : p0=true ∨ p1=true ∨ p2=true ∨ p4=true ∨ p7=true ∨ p13=true ∨ p16=true ∨ p17=true ∨ p18=true ∨ p20=true ∨ p21=true ∨ p23=true ∨ p25=true ∨ p26=true)
    (h16 : p0=true ∨ p5=true ∨ p7=true ∨ p9=true ∨ p14=true ∨ p15=true ∨ p16=true ∨ p18=true ∨ p20=true ∨ p24=true ∨ p25=true ∨ p27=true ∨ p28=true ∨ p29=true)
    (h17 : p0=true ∨ p2=true ∨ p5=true ∨ p7=true ∨ p15=true ∨ p16=true ∨ p18=true ∨ p20=true ∨ p23=true ∨ p24=true ∨ p25=true ∨ p27=true ∨ p28=true ∨ p29=true)
    (h18 : p1=true ∨ p2=true ∨ p4=true ∨ p9=true ∨ p11=true ∨ p12=true ∨ p16=true ∨ p18=true ∨ p21=true ∨ p23=true ∨ p24=true ∨ p25=true ∨ p26=true ∨ p28=true)
    (h19 : p0=true ∨ p1=true ∨ p2=true ∨ p4=true ∨ p12=true ∨ p16=true ∨ p18=true ∨ p20=true ∨ p21=true ∨ p23=true ∨ p24=true ∨ p25=true ∨ p26=true ∨ p28=true)
    (h20 : p1=true ∨ p2=true ∨ p4=true ∨ p5=true ∨ p8=true ∨ p9=true ∨ p11=true ∨ p12=true ∨ p14=true ∨ p15=true ∨ p16=true ∨ p17=true ∨ p25=true ∨ p28=true)
    (h21 : p0=true ∨ p1=true ∨ p5=true ∨ p7=true ∨ p8=true ∨ p9=true ∨ p11=true ∨ p12=true ∨ p14=true ∨ p15=true ∨ p16=true ∨ p17=true ∨ p25=true ∨ p28=true)
    (q0 : ¬(p0=true ∧ p5=true ∧ p15=true ∧ p0=true))
    (q1 : ¬(p0=true ∧ p18=true ∧ p24=true ∧ p0=true))
    (q2 : ¬(p1=true ∧ p2=true ∧ p12=true ∧ p1=true))
    (q3 : ¬(p1=true ∧ p9=true ∧ p12=true ∧ p1=true))
    (q4 : ¬(p2=true ∧ p18=true ∧ p24=true ∧ p2=true))
    (q5 : ¬(p5=true ∧ p9=true ∧ p15=true ∧ p5=true))
    (q6 : ¬(p1=true ∧ p14=true ∧ p26=true ∧ p1=true))
    (q7 : ¬(p1=true ∧ p17=true ∧ p23=true ∧ p1=true))
    (q8 : ¬(p5=true ∧ p11=true ∧ p29=true ∧ p5=true))
    (q9 : ¬(p4=true ∧ p18=true ∧ p29=true ∧ p4=true))
    (q10 : ¬(p5=true ∧ p17=true ∧ p20=true ∧ p5=true))
    (q11 : ¬(p7=true ∧ p18=true ∧ p26=true ∧ p7=true))
    (q12 : ¬(p4=true ∧ p7=true ∧ p11=true ∧ p4=true))
    (q13 : ¬(p4=true ∧ p11=true ∧ p20=true ∧ p4=true))
    (q14 : ¬(p4=true ∧ p7=true ∧ p14=true ∧ p4=true))
    (q15 : ¬(p11=true ∧ p20=true ∧ p23=true ∧ p11=true))
    (q16 : ¬(p7=true ∧ p14=true ∧ p23=true ∧ p7=true))
    (q17 : ¬(p14=true ∧ p20=true ∧ p23=true ∧ p14=true))
    (q18 : ¬(p4=true ∧ p14=true ∧ p29=true ∧ p4=true))
    (q19 : ¬(p11=true ∧ p23=true ∧ p29=true ∧ p11=true))
    (q20 : ¬(p7=true ∧ p11=true ∧ p26=true ∧ p7=true))
    (q21 : ¬(p4=true ∧ p17=true ∧ p20=true ∧ p4=true))
    (q22 : ¬(p14=true ∧ p20=true ∧ p26=true ∧ p14=true))
    (q23 : ¬(p7=true ∧ p17=true ∧ p23=true ∧ p7=true))
    (q24 : ¬(p4=true ∧ p17=true ∧ p29=true ∧ p4=true))
    (q25 : ¬(p11=true ∧ p26=true ∧ p29=true ∧ p11=true))
    (q26 : ¬(p7=true ∧ p17=true ∧ p26=true ∧ p7=true))
    (q27 : ¬(p17=true ∧ p20=true ∧ p26=true ∧ p17=true))
    (q28 : ¬(p14=true ∧ p26=true ∧ p29=true ∧ p14=true))
    (q29 : ¬(p17=true ∧ p23=true ∧ p29=true ∧ p17=true))
    (q30 : ¬(p0=true ∧ p4=true ∧ p14=true ∧ p0=true))
    (q31 : ¬(p0=true ∧ p11=true ∧ p23=true ∧ p0=true))
    (q32 : ¬(p2=true ∧ p7=true ∧ p11=true ∧ p2=true))
    (q33 : ¬(p4=true ∧ p9=true ∧ p20=true ∧ p4=true))
    (q34 : ¬(p2=true ∧ p14=true ∧ p20=true ∧ p2=true))
    (q35 : ¬(p7=true ∧ p9=true ∧ p23=true ∧ p7=true))
    (q36 : ¬(p0=true ∧ p14=true ∧ p26=true ∧ p0=true))
    (q37 : ¬(p0=true ∧ p17=true ∧ p23=true ∧ p0=true))
    (q38 : ¬(p2=true ∧ p11=true ∧ p29=true ∧ p2=true))
    (q39 : ¬(p4=true ∧ p9=true ∧ p29=true ∧ p4=true))
    (q40 : ¬(p2=true ∧ p17=true ∧ p20=true ∧ p2=true))
    (q41 : ¬(p7=true ∧ p9=true ∧ p26=true ∧ p7=true))
    (q42 : ¬(p0=true ∧ p5=true ∧ p16=true ∧ p0=true))
    (q43 : ¬(p0=true ∧ p18=true ∧ p25=true ∧ p0=true))
    (q44 : ¬(p1=true ∧ p2=true ∧ p16=true ∧ p1=true))
    (q45 : ¬(p1=true ∧ p9=true ∧ p25=true ∧ p1=true))
    (q46 : ¬(p2=true ∧ p18=true ∧ p28=true ∧ p2=true))
    (q47 : ¬(p5=true ∧ p9=true ∧ p28=true ∧ p5=true))
    (q48 : ¬(p0=true ∧ p2=true ∧ p12=true ∧ p0=true))
    (q49 : ¬(p0=true ∧ p9=true ∧ p12=true ∧ p0=true))
    (q50 : ¬(p0=true ∧ p2=true ∧ p15=true ∧ p0=true))
    (q51 : ¬(p0=true ∧ p9=true ∧ p24=true ∧ p0=true))
    (q52 : ¬(p2=true ∧ p9=true ∧ p15=true ∧ p2=true))
    (q53 : ¬(p2=true ∧ p9=true ∧ p24=true ∧ p2=true))
    (q54 : ¬(p1=true ∧ p12=true ∧ p14=true ∧ p1=true))
    (q55 : ¬(p1=true ∧ p12=true ∧ p23=true ∧ p1=true))
    (q56 : ¬(p5=true ∧ p11=true ∧ p15=true ∧ p5=true))
    (q57 : ¬(p4=true ∧ p18=true ∧ p24=true ∧ p4=true))
    (q58 : ¬(p5=true ∧ p15=true ∧ p20=true ∧ p5=true))
    (q59 : ¬(p7=true ∧ p18=true ∧ p24=true ∧ p7=true))
    (q60 : ¬(p4=true ∧ p7=true ∧ p17=true ∧ p4=true))
    (q61 : ¬(p11=true ∧ p20=true ∧ p26=true ∧ p11=true))
    (q62 : ¬(p14=true ∧ p23=true ∧ p29=true ∧ p14=true))
    (q63 : ¬(p1=true ∧ p14=true ∧ p15=true ∧ p1=true))
    (q64 : ¬(p1=true ∧ p23=true ∧ p24=true ∧ p1=true))
    (q65 : ¬(p5=true ∧ p11=true ∧ p12=true ∧ p5=true))
    (q66 : ¬(p4=true ∧ p12=true ∧ p18=true ∧ p4=true))
    (q67 : ¬(p5=true ∧ p20=true ∧ p24=true ∧ p5=true))
    (q68 : ¬(p7=true ∧ p15=true ∧ p18=true ∧ p7=true))
    (q69 : ¬(p1=true ∧ p14=true ∧ p25=true ∧ p1=true))
    (q70 : ¬(p1=true ∧ p16=true ∧ p23=true ∧ p1=true))
    (q71 : ¬(p5=true ∧ p11=true ∧ p28=true ∧ p5=true))
    (q72 : ¬(p4=true ∧ p18=true ∧ p28=true ∧ p4=true))
    (q73 : ¬(p5=true ∧ p16=true ∧ p20=true ∧ p5=true))
    (q74 : ¬(p7=true ∧ p18=true ∧ p25=true ∧ p7=true))
    (q75 : ¬(p0=true ∧ p2=true ∧ p25=true ∧ p0=true))
    (q76 : ¬(p0=true ∧ p9=true ∧ p16=true ∧ p0=true))
    (q77 : ¬(p0=true ∧ p2=true ∧ p28=true ∧ p0=true))
    (q78 : ¬(p0=true ∧ p9=true ∧ p28=true ∧ p0=true))
    (q79 : ¬(p2=true ∧ p9=true ∧ p16=true ∧ p2=true))
    (q80 : ¬(p2=true ∧ p9=true ∧ p25=true ∧ p2=true))
    (q81 : ¬(p0=true ∧ p5=true ∧ p25=true ∧ p0=true))
    (q82 : ¬(p0=true ∧ p16=true ∧ p18=true ∧ p0=true))
    (q83 : ¬(p1=true ∧ p2=true ∧ p28=true ∧ p1=true))
    (q84 : ¬(p1=true ∧ p9=true ∧ p28=true ∧ p1=true))
    (q85 : ¬(p2=true ∧ p16=true ∧ p18=true ∧ p2=true))
    (q86 : ¬(p5=true ∧ p9=true ∧ p25=true ∧ p5=true))
    (q87 : ¬(p4=true ∧ p11=true ∧ p29=true ∧ p4=true))
    (q88 : ¬(p7=true ∧ p14=true ∧ p26=true ∧ p7=true))
    (q89 : ¬(p17=true ∧ p20=true ∧ p23=true ∧ p17=true))
    (q90 : ¬(p0=true ∧ p14=true ∧ p23=true ∧ p0=true))
    (q91 : ¬(p2=true ∧ p11=true ∧ p20=true ∧ p2=true))
    (q92 : ¬(p4=true ∧ p7=true ∧ p9=true ∧ p4=true))
    (q93 : ¬(p1=true ∧ p14=true ∧ p24=true ∧ p1=true))
    (q94 : ¬(p1=true ∧ p15=true ∧ p23=true ∧ p1=true))
    (q95 : ¬(p5=true ∧ p11=true ∧ p24=true ∧ p5=true))
    (q96 : ¬(p4=true ∧ p15=true ∧ p18=true ∧ p4=true))
    (q97 : ¬(p5=true ∧ p12=true ∧ p20=true ∧ p5=true))
    (q98 : ¬(p7=true ∧ p12=true ∧ p18=true ∧ p7=true))
    (q99 : ¬(p1=true ∧ p17=true ∧ p26=true ∧ p1=true))
    (q100 : ¬(p5=true ∧ p17=true ∧ p29=true ∧ p5=true))
    (q101 : ¬(p18=true ∧ p26=true ∧ p29=true ∧ p18=true))
    (q102 : ¬(p0=true ∧ p5=true ∧ p12=true ∧ p0=true))
    (q103 : ¬(p0=true ∧ p12=true ∧ p18=true ∧ p0=true))
    (q104 : ¬(p1=true ∧ p2=true ∧ p15=true ∧ p1=true))
    (q105 : ¬(p1=true ∧ p9=true ∧ p24=true ∧ p1=true))
    (q106 : ¬(p2=true ∧ p15=true ∧ p18=true ∧ p2=true))
    (q107 : ¬(p5=true ∧ p9=true ∧ p24=true ∧ p5=true))
    (q108 : ¬(p0=true ∧ p5=true ∧ p28=true ∧ p0=true))
    (q109 : ¬(p0=true ∧ p18=true ∧ p28=true ∧ p0=true))
    (q110 : ¬(p1=true ∧ p2=true ∧ p25=true ∧ p1=true))
    (q111 : ¬(p1=true ∧ p9=true ∧ p16=true ∧ p1=true))
    (q112 : ¬(p2=true ∧ p18=true ∧ p25=true ∧ p2=true))
    (q113 : ¬(p5=true ∧ p9=true ∧ p16=true ∧ p5=true))
    (q114 : ¬(p1=true ∧ p5=true ∧ p25=true ∧ p1=true))
    (q115 : ¬(p1=true ∧ p16=true ∧ p18=true ∧ p1=true))
    (q116 : ¬(p1=true ∧ p5=true ∧ p28=true ∧ p1=true))
    (q117 : ¬(p1=true ∧ p18=true ∧ p28=true ∧ p1=true))
    (q118 : ¬(p5=true ∧ p16=true ∧ p18=true ∧ p5=true))
    (q119 : ¬(p5=true ∧ p18=true ∧ p25=true ∧ p5=true))
    (q120 : ¬(p0=true ∧ p14=true ∧ p24=true ∧ p0=true))
    (q121 : ¬(p0=true ∧ p15=true ∧ p23=true ∧ p0=true))
    (q122 : ¬(p2=true ∧ p11=true ∧ p24=true ∧ p2=true))
    (q123 : ¬(p4=true ∧ p9=true ∧ p15=true ∧ p4=true))
    (q124 : ¬(p2=true ∧ p12=true ∧ p20=true ∧ p2=true))
    (q125 : ¬(p7=true ∧ p9=true ∧ p12=true ∧ p7=true))
    (q126 : ¬(p0=true ∧ p17=true ∧ p26=true ∧ p0=true))
    (q127 : ¬(p2=true ∧ p17=true ∧ p29=true ∧ p2=true))
    (q128 : ¬(p9=true ∧ p26=true ∧ p29=true ∧ p9=true))
    (q129 : ¬(p1=true ∧ p14=true ∧ p16=true ∧ p1=true))
    (q130 : ¬(p1=true ∧ p23=true ∧ p25=true ∧ p1=true))
    (q131 : ¬(p5=true ∧ p11=true ∧ p16=true ∧ p5=true))
    (q132 : ¬(p4=true ∧ p18=true ∧ p25=true ∧ p4=true))
    (q133 : ¬(p5=true ∧ p20=true ∧ p28=true ∧ p5=true))
    (q134 : ¬(p7=true ∧ p18=true ∧ p28=true ∧ p7=true))
    (q135 : ¬(p4=true ∧ p11=true ∧ p15=true ∧ p4=true))
    (q136 : ¬(p4=true ∧ p11=true ∧ p24=true ∧ p4=true))
    (q137 : ¬(p7=true ∧ p12=true ∧ p14=true ∧ p7=true))
    (q138 : ¬(p12=true ∧ p20=true ∧ p23=true ∧ p12=true))
    (q139 : ¬(p7=true ∧ p14=true ∧ p24=true ∧ p7=true))
    (q140 : ¬(p15=true ∧ p20=true ∧ p23=true ∧ p15=true))
    (q141 : ¬(p4=true ∧ p11=true ∧ p16=true ∧ p4=true))
    (q142 : ¬(p4=true ∧ p11=true ∧ p25=true ∧ p4=true))
    (q143 : ¬(p7=true ∧ p14=true ∧ p16=true ∧ p7=true))
    (q144 : ¬(p20=true ∧ p23=true ∧ p25=true ∧ p20=true))
    (q145 : ¬(p7=true ∧ p14=true ∧ p28=true ∧ p7=true))
    (q146 : ¬(p20=true ∧ p23=true ∧ p28=true ∧ p20=true))
    (q147 : ¬(p4=true ∧ p14=true ∧ p20=true ∧ p4=true))
    (q148 : ¬(p7=true ∧ p11=true ∧ p23=true ∧ p7=true))
    (q149 : ¬(p4=true ∧ p15=true ∧ p17=true ∧ p4=true))
    (q150 : ¬(p11=true ∧ p24=true ∧ p26=true ∧ p11=true))
    (q151 : ¬(p7=true ∧ p12=true ∧ p17=true ∧ p7=true))
    (q152 : ¬(p12=true ∧ p20=true ∧ p26=true ∧ p12=true))
    (q153 : ¬(p14=true ∧ p24=true ∧ p29=true ∧ p14=true))
    (q154 : ¬(p15=true ∧ p23=true ∧ p29=true ∧ p15=true))
    (q155 : ¬(p4=true ∧ p16=true ∧ p17=true ∧ p4=true))
    (q156 : ¬(p11=true ∧ p25=true ∧ p26=true ∧ p11=true))
    (q157 : ¬(p7=true ∧ p16=true ∧ p17=true ∧ p7=true))
    (q158 : ¬(p20=true ∧ p25=true ∧ p26=true ∧ p20=true))
    (q159 : ¬(p14=true ∧ p28=true ∧ p29=true ∧ p14=true))
    (q160 : ¬(p23=true ∧ p28=true ∧ p29=true ∧ p23=true))
    (q161 : ¬(p4=true ∧ p17=true ∧ p25=true ∧ p4=true))
    (q162 : ¬(p11=true ∧ p16=true ∧ p26=true ∧ p11=true))
    (q163 : ¬(p7=true ∧ p17=true ∧ p28=true ∧ p7=true))
    (q164 : ¬(p20=true ∧ p26=true ∧ p28=true ∧ p20=true))
    (q165 : ¬(p14=true ∧ p16=true ∧ p29=true ∧ p14=true))
    (q166 : ¬(p23=true ∧ p25=true ∧ p29=true ∧ p23=true))
    (q167 : ¬(p4=true ∧ p17=true ∧ p28=true ∧ p4=true))
    (q168 : ¬(p11=true ∧ p26=true ∧ p28=true ∧ p11=true))
    (q169 : ¬(p7=true ∧ p17=true ∧ p25=true ∧ p7=true))
    (q170 : ¬(p16=true ∧ p20=true ∧ p26=true ∧ p16=true))
    (q171 : ¬(p14=true ∧ p25=true ∧ p29=true ∧ p14=true))
    (q172 : ¬(p16=true ∧ p23=true ∧ p29=true ∧ p16=true))
    (q173 : ¬(p0=true ∧ p2=true ∧ p16=true ∧ p0=true))
    (q174 : ¬(p0=true ∧ p9=true ∧ p25=true ∧ p0=true))
    (q175 : ¬(p2=true ∧ p9=true ∧ p28=true ∧ p2=true))
    (q176 : ¬(p0=true ∧ p12=true ∧ p27=true ∧ p0=true))
    (q177 : ¬(p2=true ∧ p15=true ∧ p21=true ∧ p2=true))
    (q178 : ¬(p8=true ∧ p9=true ∧ p24=true ∧ p8=true))
    (q179 : ¬(p1=true ∧ p5=true ∧ p12=true ∧ p1=true))
    (q180 : ¬(p1=true ∧ p12=true ∧ p18=true ∧ p1=true))
    (q181 : ¬(p1=true ∧ p5=true ∧ p15=true ∧ p1=true))
    (q182 : ¬(p1=true ∧ p18=true ∧ p24=true ∧ p1=true))
    (q183 : ¬(p5=true ∧ p15=true ∧ p18=true ∧ p5=true))
    (q184 : ¬(p5=true ∧ p18=true ∧ p24=true ∧ p5=true))
    (q185 : ¬(p1=true ∧ p12=true ∧ p27=true ∧ p1=true))
    (q186 : ¬(p5=true ∧ p15=true ∧ p21=true ∧ p5=true))
    (q187 : ¬(p8=true ∧ p18=true ∧ p24=true ∧ p8=true))
    (q188 : ¬(p1=true ∧ p14=true ∧ p28=true ∧ p1=true))
    (q189 : ¬(p1=true ∧ p23=true ∧ p28=true ∧ p1=true))
    (q190 : ¬(p5=true ∧ p11=true ∧ p25=true ∧ p5=true))
    (q191 : ¬(p4=true ∧ p16=true ∧ p18=true ∧ p4=true))
    (q192 : ¬(p5=true ∧ p20=true ∧ p25=true ∧ p5=true))
    (q193 : ¬(p7=true ∧ p16=true ∧ p18=true ∧ p7=true))
    (q194 : ¬(p4=true ∧ p11=true ∧ p28=true ∧ p4=true))
    (q195 : ¬(p7=true ∧ p14=true ∧ p25=true ∧ p7=true))
    (q196 : ¬(p16=true ∧ p20=true ∧ p23=true ∧ p16=true))
    (q197 : ¬(p4=true ∧ p17=true ∧ p24=true ∧ p4=true))
    (q198 : ¬(p11=true ∧ p15=true ∧ p26=true ∧ p11=true))
    (q199 : ¬(p7=true ∧ p17=true ∧ p24=true ∧ p7=true))
    (q200 : ¬(p15=true ∧ p20=true ∧ p26=true ∧ p15=true))
    (q201 : ¬(p12=true ∧ p14=true ∧ p29=true ∧ p12=true))
    (q202 : ¬(p12=true ∧ p23=true ∧ p29=true ∧ p12=true))
    (q203 : ¬(p17=true ∧ p26=true ∧ p29=true ∧ p17=true))
    (q204 : ¬(p1=true ∧ p5=true ∧ p16=true ∧ p1=true))
    (q205 : ¬(p1=true ∧ p18=true ∧ p25=true ∧ p1=true))
    (q206 : ¬(p5=true ∧ p18=true ∧ p28=true ∧ p5=true))
    (q207 : ¬(p1=true ∧ p5=true ∧ p24=true ∧ p1=true))
    (q208 : ¬(p1=true ∧ p15=true ∧ p18=true ∧ p1=true))
    (q209 : ¬(p5=true ∧ p12=true ∧ p18=true ∧ p5=true))
    (q210 : ¬(p0=true ∧ p3=true ∧ p12=true ∧ p17=true))
    (q211 : ¬(p0=true ∧ p10=true ∧ p12=true ∧ p26=true))
    (q212 : ¬(p2=true ∧ p6=true ∧ p15=true ∧ p17=true))
    (q213 : ¬(p9=true ∧ p19=true ∧ p24=true ∧ p26=true))
    (q214 : ¬(p2=true ∧ p13=true ∧ p15=true ∧ p29=true))
    (q215 : ¬(p9=true ∧ p22=true ∧ p24=true ∧ p29=true))
    (q216 : ¬(p1=true ∧ p3=true ∧ p12=true ∧ p17=true))
    (q217 : ¬(p1=true ∧ p10=true ∧ p12=true ∧ p26=true))
    (q218 : ¬(p5=true ∧ p6=true ∧ p15=true ∧ p17=true))
    (q219 : ¬(p18=true ∧ p19=true ∧ p24=true ∧ p26=true))
    (q220 : ¬(p5=true ∧ p13=true ∧ p15=true ∧ p29=true))
    (q221 : ¬(p18=true ∧ p22=true ∧ p24=true ∧ p29=true))
    (q222 : ¬(p0=true ∧ p2=true ∧ p17=true ∧ p0=true))
    (q223 : ¬(p0=true ∧ p9=true ∧ p26=true ∧ p0=true))
    (q224 : ¬(p2=true ∧ p9=true ∧ p29=true ∧ p2=true))
    (q225 : ¬(p0=true ∧ p5=true ∧ p24=true ∧ p0=true))
    (q226 : ¬(p0=true ∧ p15=true ∧ p18=true ∧ p0=true))
    (q227 : ¬(p1=true ∧ p2=true ∧ p24=true ∧ p1=true))
    (q228 : ¬(p1=true ∧ p9=true ∧ p15=true ∧ p1=true))
    (q229 : ¬(p2=true ∧ p12=true ∧ p18=true ∧ p2=true))
    (q230 : ¬(p5=true ∧ p9=true ∧ p12=true ∧ p5=true))
    : False := by bv_decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem allChoices (v0 : Fin 6) (v1 : Fin 5) (v2 : Fin 5) (v3 : Fin 5) (v4 : Fin 12) (v5 : Fin 12) (v6 : Fin 12) (v7 : Fin 12) (v8 : Fin 12) (v9 : Fin 12) (v10 : Fin 14) (v11 : Fin 14) (v12 : Fin 14) (v13 : Fin 14) (v14 : Fin 14) (v15 : Fin 14) (v16 : Fin 14) (v17 : Fin 14) (v18 : Fin 14) (v19 : Fin 14) (v20 : Fin 14) (v21 : Fin 14) : ∃ k : Fin 231, let r := rules k; let v := ChoiceRows v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21; r.s0∈v ∧ r.s1∈v ∧ r.s2∈v ∧ r.s3∈v := by
  classical
  by_contra no
  let accepted (i : Fin 30) := decide (i∈ChoiceRows v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21)
  have ok (i : Fin 30) : accepted i=true ↔ i∈ChoiceRows v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 := by simp [accepted]
  have h0 := finiteOr6 (fun i => accepted (g0 i)) v0 ((ok _).2 (by simp [ChoiceRows]))
  have h1 := finiteOr5 (fun i => accepted (g1 i)) v1 ((ok _).2 (by simp [ChoiceRows]))
  have h2 := finiteOr5 (fun i => accepted (g2 i)) v2 ((ok _).2 (by simp [ChoiceRows]))
  have h3 := finiteOr5 (fun i => accepted (g3 i)) v3 ((ok _).2 (by simp [ChoiceRows]))
  have h4 := finiteOr12 (fun i => accepted (g4 i)) v4 ((ok _).2 (by simp [ChoiceRows]))
  have h5 := finiteOr12 (fun i => accepted (g5 i)) v5 ((ok _).2 (by simp [ChoiceRows]))
  have h6 := finiteOr12 (fun i => accepted (g6 i)) v6 ((ok _).2 (by simp [ChoiceRows]))
  have h7 := finiteOr12 (fun i => accepted (g7 i)) v7 ((ok _).2 (by simp [ChoiceRows]))
  have h8 := finiteOr12 (fun i => accepted (g8 i)) v8 ((ok _).2 (by simp [ChoiceRows]))
  have h9 := finiteOr12 (fun i => accepted (g9 i)) v9 ((ok _).2 (by simp [ChoiceRows]))
  have h10 := finiteOr14 (fun i => accepted (g10 i)) v10 ((ok _).2 (by simp [ChoiceRows]))
  have h11 := finiteOr14 (fun i => accepted (g11 i)) v11 ((ok _).2 (by simp [ChoiceRows]))
  have h12 := finiteOr14 (fun i => accepted (g12 i)) v12 ((ok _).2 (by simp [ChoiceRows]))
  have h13 := finiteOr14 (fun i => accepted (g13 i)) v13 ((ok _).2 (by simp [ChoiceRows]))
  have h14 := finiteOr14 (fun i => accepted (g14 i)) v14 ((ok _).2 (by simp [ChoiceRows]))
  have h15 := finiteOr14 (fun i => accepted (g15 i)) v15 ((ok _).2 (by simp [ChoiceRows]))
  have h16 := finiteOr14 (fun i => accepted (g16 i)) v16 ((ok _).2 (by simp [ChoiceRows]))
  have h17 := finiteOr14 (fun i => accepted (g17 i)) v17 ((ok _).2 (by simp [ChoiceRows]))
  have h18 := finiteOr14 (fun i => accepted (g18 i)) v18 ((ok _).2 (by simp [ChoiceRows]))
  have h19 := finiteOr14 (fun i => accepted (g19 i)) v19 ((ok _).2 (by simp [ChoiceRows]))
  have h20 := finiteOr14 (fun i => accepted (g20 i)) v20 ((ok _).2 (by simp [ChoiceRows]))
  have h21 := finiteOr14 (fun i => accepted (g21 i)) v21 ((ok _).2 (by simp [ChoiceRows]))
  apply rootSAT (accepted 0) (accepted 1) (accepted 2) (accepted 3) (accepted 4) (accepted 5) (accepted 6) (accepted 7) (accepted 8) (accepted 9) (accepted 10) (accepted 11) (accepted 12) (accepted 13) (accepted 14) (accepted 15) (accepted 16) (accepted 17) (accepted 18) (accepted 19) (accepted 20) (accepted 21) (accepted 22) (accepted 23) (accepted 24) (accepted 25) (accepted 26) (accepted 27) (accepted 28) (accepted 29) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨0,(ok 0).1 e0,(ok 5).1 e1,(ok 15).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨1,(ok 0).1 e0,(ok 18).1 e1,(ok 24).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨2,(ok 1).1 e0,(ok 2).1 e1,(ok 12).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨3,(ok 1).1 e0,(ok 9).1 e1,(ok 12).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨4,(ok 2).1 e0,(ok 18).1 e1,(ok 24).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨5,(ok 5).1 e0,(ok 9).1 e1,(ok 15).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨6,(ok 1).1 e0,(ok 14).1 e1,(ok 26).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨7,(ok 1).1 e0,(ok 17).1 e1,(ok 23).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨8,(ok 5).1 e0,(ok 11).1 e1,(ok 29).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨9,(ok 4).1 e0,(ok 18).1 e1,(ok 29).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨10,(ok 5).1 e0,(ok 17).1 e1,(ok 20).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨11,(ok 7).1 e0,(ok 18).1 e1,(ok 26).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨12,(ok 4).1 e0,(ok 7).1 e1,(ok 11).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨13,(ok 4).1 e0,(ok 11).1 e1,(ok 20).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨14,(ok 4).1 e0,(ok 7).1 e1,(ok 14).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨15,(ok 11).1 e0,(ok 20).1 e1,(ok 23).1 e2,(ok 11).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨16,(ok 7).1 e0,(ok 14).1 e1,(ok 23).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨17,(ok 14).1 e0,(ok 20).1 e1,(ok 23).1 e2,(ok 14).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨18,(ok 4).1 e0,(ok 14).1 e1,(ok 29).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨19,(ok 11).1 e0,(ok 23).1 e1,(ok 29).1 e2,(ok 11).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨20,(ok 7).1 e0,(ok 11).1 e1,(ok 26).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨21,(ok 4).1 e0,(ok 17).1 e1,(ok 20).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨22,(ok 14).1 e0,(ok 20).1 e1,(ok 26).1 e2,(ok 14).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨23,(ok 7).1 e0,(ok 17).1 e1,(ok 23).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨24,(ok 4).1 e0,(ok 17).1 e1,(ok 29).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨25,(ok 11).1 e0,(ok 26).1 e1,(ok 29).1 e2,(ok 11).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨26,(ok 7).1 e0,(ok 17).1 e1,(ok 26).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨27,(ok 17).1 e0,(ok 20).1 e1,(ok 26).1 e2,(ok 17).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨28,(ok 14).1 e0,(ok 26).1 e1,(ok 29).1 e2,(ok 14).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨29,(ok 17).1 e0,(ok 23).1 e1,(ok 29).1 e2,(ok 17).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨30,(ok 0).1 e0,(ok 4).1 e1,(ok 14).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨31,(ok 0).1 e0,(ok 11).1 e1,(ok 23).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨32,(ok 2).1 e0,(ok 7).1 e1,(ok 11).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨33,(ok 4).1 e0,(ok 9).1 e1,(ok 20).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨34,(ok 2).1 e0,(ok 14).1 e1,(ok 20).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨35,(ok 7).1 e0,(ok 9).1 e1,(ok 23).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨36,(ok 0).1 e0,(ok 14).1 e1,(ok 26).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨37,(ok 0).1 e0,(ok 17).1 e1,(ok 23).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨38,(ok 2).1 e0,(ok 11).1 e1,(ok 29).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨39,(ok 4).1 e0,(ok 9).1 e1,(ok 29).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨40,(ok 2).1 e0,(ok 17).1 e1,(ok 20).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨41,(ok 7).1 e0,(ok 9).1 e1,(ok 26).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨42,(ok 0).1 e0,(ok 5).1 e1,(ok 16).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨43,(ok 0).1 e0,(ok 18).1 e1,(ok 25).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨44,(ok 1).1 e0,(ok 2).1 e1,(ok 16).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨45,(ok 1).1 e0,(ok 9).1 e1,(ok 25).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨46,(ok 2).1 e0,(ok 18).1 e1,(ok 28).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨47,(ok 5).1 e0,(ok 9).1 e1,(ok 28).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨48,(ok 0).1 e0,(ok 2).1 e1,(ok 12).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨49,(ok 0).1 e0,(ok 9).1 e1,(ok 12).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨50,(ok 0).1 e0,(ok 2).1 e1,(ok 15).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨51,(ok 0).1 e0,(ok 9).1 e1,(ok 24).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨52,(ok 2).1 e0,(ok 9).1 e1,(ok 15).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨53,(ok 2).1 e0,(ok 9).1 e1,(ok 24).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨54,(ok 1).1 e0,(ok 12).1 e1,(ok 14).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨55,(ok 1).1 e0,(ok 12).1 e1,(ok 23).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨56,(ok 5).1 e0,(ok 11).1 e1,(ok 15).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨57,(ok 4).1 e0,(ok 18).1 e1,(ok 24).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨58,(ok 5).1 e0,(ok 15).1 e1,(ok 20).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨59,(ok 7).1 e0,(ok 18).1 e1,(ok 24).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨60,(ok 4).1 e0,(ok 7).1 e1,(ok 17).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨61,(ok 11).1 e0,(ok 20).1 e1,(ok 26).1 e2,(ok 11).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨62,(ok 14).1 e0,(ok 23).1 e1,(ok 29).1 e2,(ok 14).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨63,(ok 1).1 e0,(ok 14).1 e1,(ok 15).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨64,(ok 1).1 e0,(ok 23).1 e1,(ok 24).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨65,(ok 5).1 e0,(ok 11).1 e1,(ok 12).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨66,(ok 4).1 e0,(ok 12).1 e1,(ok 18).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨67,(ok 5).1 e0,(ok 20).1 e1,(ok 24).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨68,(ok 7).1 e0,(ok 15).1 e1,(ok 18).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨69,(ok 1).1 e0,(ok 14).1 e1,(ok 25).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨70,(ok 1).1 e0,(ok 16).1 e1,(ok 23).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨71,(ok 5).1 e0,(ok 11).1 e1,(ok 28).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨72,(ok 4).1 e0,(ok 18).1 e1,(ok 28).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨73,(ok 5).1 e0,(ok 16).1 e1,(ok 20).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨74,(ok 7).1 e0,(ok 18).1 e1,(ok 25).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨75,(ok 0).1 e0,(ok 2).1 e1,(ok 25).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨76,(ok 0).1 e0,(ok 9).1 e1,(ok 16).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨77,(ok 0).1 e0,(ok 2).1 e1,(ok 28).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨78,(ok 0).1 e0,(ok 9).1 e1,(ok 28).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨79,(ok 2).1 e0,(ok 9).1 e1,(ok 16).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨80,(ok 2).1 e0,(ok 9).1 e1,(ok 25).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨81,(ok 0).1 e0,(ok 5).1 e1,(ok 25).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨82,(ok 0).1 e0,(ok 16).1 e1,(ok 18).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨83,(ok 1).1 e0,(ok 2).1 e1,(ok 28).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨84,(ok 1).1 e0,(ok 9).1 e1,(ok 28).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨85,(ok 2).1 e0,(ok 16).1 e1,(ok 18).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨86,(ok 5).1 e0,(ok 9).1 e1,(ok 25).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨87,(ok 4).1 e0,(ok 11).1 e1,(ok 29).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨88,(ok 7).1 e0,(ok 14).1 e1,(ok 26).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨89,(ok 17).1 e0,(ok 20).1 e1,(ok 23).1 e2,(ok 17).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨90,(ok 0).1 e0,(ok 14).1 e1,(ok 23).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨91,(ok 2).1 e0,(ok 11).1 e1,(ok 20).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨92,(ok 4).1 e0,(ok 7).1 e1,(ok 9).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨93,(ok 1).1 e0,(ok 14).1 e1,(ok 24).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨94,(ok 1).1 e0,(ok 15).1 e1,(ok 23).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨95,(ok 5).1 e0,(ok 11).1 e1,(ok 24).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨96,(ok 4).1 e0,(ok 15).1 e1,(ok 18).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨97,(ok 5).1 e0,(ok 12).1 e1,(ok 20).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨98,(ok 7).1 e0,(ok 12).1 e1,(ok 18).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨99,(ok 1).1 e0,(ok 17).1 e1,(ok 26).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨100,(ok 5).1 e0,(ok 17).1 e1,(ok 29).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨101,(ok 18).1 e0,(ok 26).1 e1,(ok 29).1 e2,(ok 18).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨102,(ok 0).1 e0,(ok 5).1 e1,(ok 12).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨103,(ok 0).1 e0,(ok 12).1 e1,(ok 18).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨104,(ok 1).1 e0,(ok 2).1 e1,(ok 15).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨105,(ok 1).1 e0,(ok 9).1 e1,(ok 24).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨106,(ok 2).1 e0,(ok 15).1 e1,(ok 18).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨107,(ok 5).1 e0,(ok 9).1 e1,(ok 24).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨108,(ok 0).1 e0,(ok 5).1 e1,(ok 28).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨109,(ok 0).1 e0,(ok 18).1 e1,(ok 28).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨110,(ok 1).1 e0,(ok 2).1 e1,(ok 25).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨111,(ok 1).1 e0,(ok 9).1 e1,(ok 16).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨112,(ok 2).1 e0,(ok 18).1 e1,(ok 25).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨113,(ok 5).1 e0,(ok 9).1 e1,(ok 16).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨114,(ok 1).1 e0,(ok 5).1 e1,(ok 25).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨115,(ok 1).1 e0,(ok 16).1 e1,(ok 18).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨116,(ok 1).1 e0,(ok 5).1 e1,(ok 28).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨117,(ok 1).1 e0,(ok 18).1 e1,(ok 28).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨118,(ok 5).1 e0,(ok 16).1 e1,(ok 18).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨119,(ok 5).1 e0,(ok 18).1 e1,(ok 25).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨120,(ok 0).1 e0,(ok 14).1 e1,(ok 24).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨121,(ok 0).1 e0,(ok 15).1 e1,(ok 23).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨122,(ok 2).1 e0,(ok 11).1 e1,(ok 24).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨123,(ok 4).1 e0,(ok 9).1 e1,(ok 15).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨124,(ok 2).1 e0,(ok 12).1 e1,(ok 20).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨125,(ok 7).1 e0,(ok 9).1 e1,(ok 12).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨126,(ok 0).1 e0,(ok 17).1 e1,(ok 26).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨127,(ok 2).1 e0,(ok 17).1 e1,(ok 29).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨128,(ok 9).1 e0,(ok 26).1 e1,(ok 29).1 e2,(ok 9).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨129,(ok 1).1 e0,(ok 14).1 e1,(ok 16).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨130,(ok 1).1 e0,(ok 23).1 e1,(ok 25).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨131,(ok 5).1 e0,(ok 11).1 e1,(ok 16).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨132,(ok 4).1 e0,(ok 18).1 e1,(ok 25).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨133,(ok 5).1 e0,(ok 20).1 e1,(ok 28).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨134,(ok 7).1 e0,(ok 18).1 e1,(ok 28).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨135,(ok 4).1 e0,(ok 11).1 e1,(ok 15).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨136,(ok 4).1 e0,(ok 11).1 e1,(ok 24).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨137,(ok 7).1 e0,(ok 12).1 e1,(ok 14).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨138,(ok 12).1 e0,(ok 20).1 e1,(ok 23).1 e2,(ok 12).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨139,(ok 7).1 e0,(ok 14).1 e1,(ok 24).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨140,(ok 15).1 e0,(ok 20).1 e1,(ok 23).1 e2,(ok 15).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨141,(ok 4).1 e0,(ok 11).1 e1,(ok 16).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨142,(ok 4).1 e0,(ok 11).1 e1,(ok 25).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨143,(ok 7).1 e0,(ok 14).1 e1,(ok 16).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨144,(ok 20).1 e0,(ok 23).1 e1,(ok 25).1 e2,(ok 20).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨145,(ok 7).1 e0,(ok 14).1 e1,(ok 28).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨146,(ok 20).1 e0,(ok 23).1 e1,(ok 28).1 e2,(ok 20).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨147,(ok 4).1 e0,(ok 14).1 e1,(ok 20).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨148,(ok 7).1 e0,(ok 11).1 e1,(ok 23).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨149,(ok 4).1 e0,(ok 15).1 e1,(ok 17).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨150,(ok 11).1 e0,(ok 24).1 e1,(ok 26).1 e2,(ok 11).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨151,(ok 7).1 e0,(ok 12).1 e1,(ok 17).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨152,(ok 12).1 e0,(ok 20).1 e1,(ok 26).1 e2,(ok 12).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨153,(ok 14).1 e0,(ok 24).1 e1,(ok 29).1 e2,(ok 14).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨154,(ok 15).1 e0,(ok 23).1 e1,(ok 29).1 e2,(ok 15).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨155,(ok 4).1 e0,(ok 16).1 e1,(ok 17).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨156,(ok 11).1 e0,(ok 25).1 e1,(ok 26).1 e2,(ok 11).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨157,(ok 7).1 e0,(ok 16).1 e1,(ok 17).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨158,(ok 20).1 e0,(ok 25).1 e1,(ok 26).1 e2,(ok 20).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨159,(ok 14).1 e0,(ok 28).1 e1,(ok 29).1 e2,(ok 14).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨160,(ok 23).1 e0,(ok 28).1 e1,(ok 29).1 e2,(ok 23).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨161,(ok 4).1 e0,(ok 17).1 e1,(ok 25).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨162,(ok 11).1 e0,(ok 16).1 e1,(ok 26).1 e2,(ok 11).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨163,(ok 7).1 e0,(ok 17).1 e1,(ok 28).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨164,(ok 20).1 e0,(ok 26).1 e1,(ok 28).1 e2,(ok 20).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨165,(ok 14).1 e0,(ok 16).1 e1,(ok 29).1 e2,(ok 14).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨166,(ok 23).1 e0,(ok 25).1 e1,(ok 29).1 e2,(ok 23).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨167,(ok 4).1 e0,(ok 17).1 e1,(ok 28).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨168,(ok 11).1 e0,(ok 26).1 e1,(ok 28).1 e2,(ok 11).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨169,(ok 7).1 e0,(ok 17).1 e1,(ok 25).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨170,(ok 16).1 e0,(ok 20).1 e1,(ok 26).1 e2,(ok 16).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨171,(ok 14).1 e0,(ok 25).1 e1,(ok 29).1 e2,(ok 14).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨172,(ok 16).1 e0,(ok 23).1 e1,(ok 29).1 e2,(ok 16).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨173,(ok 0).1 e0,(ok 2).1 e1,(ok 16).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨174,(ok 0).1 e0,(ok 9).1 e1,(ok 25).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨175,(ok 2).1 e0,(ok 9).1 e1,(ok 28).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨176,(ok 0).1 e0,(ok 12).1 e1,(ok 27).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨177,(ok 2).1 e0,(ok 15).1 e1,(ok 21).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨178,(ok 8).1 e0,(ok 9).1 e1,(ok 24).1 e2,(ok 8).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨179,(ok 1).1 e0,(ok 5).1 e1,(ok 12).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨180,(ok 1).1 e0,(ok 12).1 e1,(ok 18).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨181,(ok 1).1 e0,(ok 5).1 e1,(ok 15).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨182,(ok 1).1 e0,(ok 18).1 e1,(ok 24).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨183,(ok 5).1 e0,(ok 15).1 e1,(ok 18).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨184,(ok 5).1 e0,(ok 18).1 e1,(ok 24).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨185,(ok 1).1 e0,(ok 12).1 e1,(ok 27).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨186,(ok 5).1 e0,(ok 15).1 e1,(ok 21).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨187,(ok 8).1 e0,(ok 18).1 e1,(ok 24).1 e2,(ok 8).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨188,(ok 1).1 e0,(ok 14).1 e1,(ok 28).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨189,(ok 1).1 e0,(ok 23).1 e1,(ok 28).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨190,(ok 5).1 e0,(ok 11).1 e1,(ok 25).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨191,(ok 4).1 e0,(ok 16).1 e1,(ok 18).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨192,(ok 5).1 e0,(ok 20).1 e1,(ok 25).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨193,(ok 7).1 e0,(ok 16).1 e1,(ok 18).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨194,(ok 4).1 e0,(ok 11).1 e1,(ok 28).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨195,(ok 7).1 e0,(ok 14).1 e1,(ok 25).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨196,(ok 16).1 e0,(ok 20).1 e1,(ok 23).1 e2,(ok 16).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨197,(ok 4).1 e0,(ok 17).1 e1,(ok 24).1 e2,(ok 4).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨198,(ok 11).1 e0,(ok 15).1 e1,(ok 26).1 e2,(ok 11).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨199,(ok 7).1 e0,(ok 17).1 e1,(ok 24).1 e2,(ok 7).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨200,(ok 15).1 e0,(ok 20).1 e1,(ok 26).1 e2,(ok 15).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨201,(ok 12).1 e0,(ok 14).1 e1,(ok 29).1 e2,(ok 12).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨202,(ok 12).1 e0,(ok 23).1 e1,(ok 29).1 e2,(ok 12).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨203,(ok 17).1 e0,(ok 26).1 e1,(ok 29).1 e2,(ok 17).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨204,(ok 1).1 e0,(ok 5).1 e1,(ok 16).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨205,(ok 1).1 e0,(ok 18).1 e1,(ok 25).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨206,(ok 5).1 e0,(ok 18).1 e1,(ok 28).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨207,(ok 1).1 e0,(ok 5).1 e1,(ok 24).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨208,(ok 1).1 e0,(ok 15).1 e1,(ok 18).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨209,(ok 5).1 e0,(ok 12).1 e1,(ok 18).1 e2,(ok 5).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨210,(ok 0).1 e0,(ok 3).1 e1,(ok 12).1 e2,(ok 17).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨211,(ok 0).1 e0,(ok 10).1 e1,(ok 12).1 e2,(ok 26).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨212,(ok 2).1 e0,(ok 6).1 e1,(ok 15).1 e2,(ok 17).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨213,(ok 9).1 e0,(ok 19).1 e1,(ok 24).1 e2,(ok 26).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨214,(ok 2).1 e0,(ok 13).1 e1,(ok 15).1 e2,(ok 29).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨215,(ok 9).1 e0,(ok 22).1 e1,(ok 24).1 e2,(ok 29).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨216,(ok 1).1 e0,(ok 3).1 e1,(ok 12).1 e2,(ok 17).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨217,(ok 1).1 e0,(ok 10).1 e1,(ok 12).1 e2,(ok 26).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨218,(ok 5).1 e0,(ok 6).1 e1,(ok 15).1 e2,(ok 17).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨219,(ok 18).1 e0,(ok 19).1 e1,(ok 24).1 e2,(ok 26).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨220,(ok 5).1 e0,(ok 13).1 e1,(ok 15).1 e2,(ok 29).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨221,(ok 18).1 e0,(ok 22).1 e1,(ok 24).1 e2,(ok 29).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨222,(ok 0).1 e0,(ok 2).1 e1,(ok 17).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨223,(ok 0).1 e0,(ok 9).1 e1,(ok 26).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨224,(ok 2).1 e0,(ok 9).1 e1,(ok 29).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨225,(ok 0).1 e0,(ok 5).1 e1,(ok 24).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨226,(ok 0).1 e0,(ok 15).1 e1,(ok 18).1 e2,(ok 0).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨227,(ok 1).1 e0,(ok 2).1 e1,(ok 24).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨228,(ok 1).1 e0,(ok 9).1 e1,(ok 15).1 e2,(ok 1).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨229,(ok 2).1 e0,(ok 12).1 e1,(ok 18).1 e2,(ok 2).1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨230,(ok 5).1 e0,(ok 9).1 e1,(ok 12).1 e2,(ok 5).1 e3⟩
private def recognizes (k:Rule) : Bool :=
  let f := action k.a
  decide (move f zeroWord=zeroWord) && decide (move f usedChart=usedChart) &&
  (templates k.j).all fun w => decide (board w=zeroWord ∨ board w=move f (board (raw k.s0)) ∨ board w=move f (board (raw k.s1)) ∨ board w=move f (board (raw k.s2)) ∨ board w=move f (board (raw k.s3)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem genuine : ∀ i : Fin 231, recognizes (rules i)=true := by decide +kernel
def NoTemplate (P : List Nat) := ∀ t : D, Branch zeroWord usedChart t →
    ¬ (∀ m ∈ P, t.eval (input (board m))=true)

private theorem hitE {e u:S} {t : D} (h : Branch e u t) : t.eval (input e)=true := by
  obtain ⟨i,_,hit⟩ := h.exceptional
  obtain ⟨p,n,tr,sp,sn⟩ := (trace_iff t _ _).mp hit
  rw [ordinary_eval]
  exact (trace_iff t _ _).mpr ⟨p,n,tr,sp.trans (Finset.erase_subset _ _),sn⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem templates_suffice (blocked : ∀ j, NoTemplate (templates j)) : LocalCase zeroWord usedChart 14 := by
  classical
  intro t ht
  by_contra no
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,took⟩ := escapeAll t ht no
  obtain ⟨tag,s0,s1,s2,s3⟩ := allChoices v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21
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
def atoms : List Atom := [(0,true), (1,false), (2,true), (2,false), (3,true), (4,true), (4,false), (5,false), (6,true), (7,true), (7,false), (8,false), (9,true), (10,true), (10,false), (11,false)]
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
    apply makes t allow _ _ (hit _ ?_) (miss _ ?_) (fun z => flag (masks i j) z = true) (cells i j)
    · exact List.mem_map.mpr ⟨p i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
    · exact List.mem_map.mpr ⟨n j,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩
  · intro i j k h
    exact linked t nd allow _ _ _ _
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def p0 : Fin 4 → Nat := ![585,597,716,1237]
private def n0 : Fin 4 → Nat := ![588,1109,1236,1733]
private def bits0 : Fin 4 → Fin 4 → BitVec 16 := ![![9,20568,21593,17432],![33,20480,21505,17440],![512,21072,20560,16400],![8737,512,1,32]]
theorem force0 : Forced ((List.ofFn p0).map board) ((List.ofFn n0).map board) := by
  apply gridClosed p0 n0 bits0 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 9 (f 0 0)=true := hit 0 0
  have h0_1 : flag 20568 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21593 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17432 (f 0 3)=true := hit 0 3
  have h1_0 : flag 33 (f 1 0)=true := hit 1 0
  have h1_1 : flag 20480 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21505 (f 1 2)=true := hit 1 2
  have h1_3 : flag 17440 (f 1 3)=true := hit 1 3
  have h2_0 : flag 512 (f 2 0)=true := hit 2 0
  have h2_1 : flag 21072 (f 2 1)=true := hit 2 1
  have h2_2 : flag 20560 (f 2 2)=true := hit 2 2
  have h2_3 : flag 16400 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8737 (f 3 0)=true := hit 3 0
  have h3_1 : flag 512 (f 3 1)=true := hit 3 1
  have h3_2 : flag 1 (f 3 2)=true := hit 3 2
  have h3_3 : flag 32 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p1 : Fin 4 → Nat := ![585,604,1229,1692]
private def n1 : Fin 4 → Nat := ![93,541,588,1165]
private def bits1 : Fin 4 → Fin 4 → BitVec 16 := ![![4168,328,9,21768],![4096,256,32,21792],![8768,9024,8705,256],![12800,8704,8736,4128]]
theorem force1 : Forced ((List.ofFn p1).map board) ((List.ofFn n1).map board) := by
  apply gridClosed p1 n1 bits1 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4168 (f 0 0)=true := hit 0 0
  have h0_1 : flag 328 (f 0 1)=true := hit 0 1
  have h0_2 : flag 9 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21768 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 256 (f 1 1)=true := hit 1 1
  have h1_2 : flag 32 (f 1 2)=true := hit 1 2
  have h1_3 : flag 21792 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8768 (f 2 0)=true := hit 2 0
  have h2_1 : flag 9024 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8705 (f 2 2)=true := hit 2 2
  have h2_3 : flag 256 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12800 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8704 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8736 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4128 (f 3 3)=true := hit 3 3
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p2 : Fin 4 → Nat := ![585,669,725,1117]
private def n2 : Fin 3 → Nat := ![661,1109,1565]
private def bits2 : Fin 4 → Fin 3 → BitVec 16 := ![![1368,20568,16712],![16,21008,16896],![256,20992,17152],![9488,16,256]]
theorem force2 : Forced ((List.ofFn p2).map board) ((List.ofFn n2).map board) := by
  apply gridClosed p2 n2 bits2 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1368 (f 0 0)=true := hit 0 0
  have h0_1 : flag 20568 (f 0 1)=true := hit 0 1
  have h0_2 : flag 16712 (f 0 2)=true := hit 0 2
  have h1_0 : flag 16 (f 1 0)=true := hit 1 0
  have h1_1 : flag 21008 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16896 (f 1 2)=true := hit 1 2
  have h2_0 : flag 256 (f 2 0)=true := hit 2 0
  have h2_1 : flag 20992 (f 2 1)=true := hit 2 1
  have h2_2 : flag 17152 (f 2 2)=true := hit 2 2
  have h3_0 : flag 9488 (f 3 0)=true := hit 3 0
  have h3_1 : flag 16 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have r0_0_1_1 := rect 0 0 1 1
  have r0_1_1_0 := rect 0 1 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_1 := rect 1 0 3 1
  have r1_1_3_0 := rect 1 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p3 : Fin 4 → Nat := ![585,669,1229,1748]
private def n3 : Fin 4 → Nat := ![205,661,1165,1733]
private def bits3 : Fin 4 → Fin 4 → BitVec 16 := ![![5128,1368,21768,17432],![4128,16,20512,16432],![8192,8528,256,16],![12320,8448,4384,32]]
theorem force3 : Forced ((List.ofFn p3).map board) ((List.ofFn n3).map board) := by
  apply gridClosed p3 n3 bits3 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5128 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1368 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17432 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4128 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20512 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16432 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8528 (f 2 1)=true := hit 2 1
  have h2_2 : flag 256 (f 2 2)=true := hit 2 2
  have h2_3 : flag 16 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12320 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8448 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4384 (f 3 2)=true := hit 3 2
  have h3_3 : flag 32 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p4 : Fin 4 → Nat := ![585,669,1244,1748]
private def n4 : Fin 3 → Nat := ![221,661,1236]
private def bits4 : Fin 4 → Fin 3 → BitVec 16 := ![![5192,1368,21593],![4096,16,20497],![8192,8464,16],![12288,8448,4096]]
theorem force4 : Forced ((List.ofFn p4).map board) ((List.ofFn n4).map board) := by
  apply gridClosed p4 n4 bits4 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5192 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1368 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21593 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20497 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8464 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12288 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8448 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4096 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p5 : Fin 4 → Nat := ![585,597,669,1229]
private def n5 : Fin 8 → Nat := ![85,541,581,649,661,1165,1221,1617]
private def bits5 : Fin 4 → Fin 8 → BitVec 16 := ![![4184,328,24,1280,1368,21768,21528,16464],![4096,256,32,1316,1280,21792,21536,16388],![4624,512,560,36,16,20512,20528,16916],![8784,9024,8720,8452,8528,256,16,596]]
theorem force5 : Forced ((List.ofFn p5).map board) ((List.ofFn n5).map board) := by
  apply gridClosed p5 n5 bits5 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4184 (f 0 0)=true := hit 0 0
  have h0_1 : flag 328 (f 0 1)=true := hit 0 1
  have h0_2 : flag 24 (f 0 2)=true := hit 0 2
  have h0_3 : flag 1280 (f 0 3)=true := hit 0 3
  have h0_4 : flag 1368 (f 0 4)=true := hit 0 4
  have h0_5 : flag 21768 (f 0 5)=true := hit 0 5
  have h0_6 : flag 21528 (f 0 6)=true := hit 0 6
  have h0_7 : flag 16464 (f 0 7)=true := hit 0 7
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 256 (f 1 1)=true := hit 1 1
  have h1_2 : flag 32 (f 1 2)=true := hit 1 2
  have h1_3 : flag 1316 (f 1 3)=true := hit 1 3
  have h1_4 : flag 1280 (f 1 4)=true := hit 1 4
  have h1_5 : flag 21792 (f 1 5)=true := hit 1 5
  have h1_6 : flag 21536 (f 1 6)=true := hit 1 6
  have h1_7 : flag 16388 (f 1 7)=true := hit 1 7
  have h2_0 : flag 4624 (f 2 0)=true := hit 2 0
  have h2_1 : flag 512 (f 2 1)=true := hit 2 1
  have h2_2 : flag 560 (f 2 2)=true := hit 2 2
  have h2_3 : flag 36 (f 2 3)=true := hit 2 3
  have h2_4 : flag 16 (f 2 4)=true := hit 2 4
  have h2_5 : flag 20512 (f 2 5)=true := hit 2 5
  have h2_6 : flag 20528 (f 2 6)=true := hit 2 6
  have h2_7 : flag 16916 (f 2 7)=true := hit 2 7
  have h3_0 : flag 8784 (f 3 0)=true := hit 3 0
  have h3_1 : flag 9024 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8720 (f 3 2)=true := hit 3 2
  have h3_3 : flag 8452 (f 3 3)=true := hit 3 3
  have h3_4 : flag 8528 (f 3 4)=true := hit 3 4
  have h3_5 : flag 256 (f 3 5)=true := hit 3 5
  have h3_6 : flag 16 (f 3 6)=true := hit 3 6
  have h3_7 : flag 596 (f 3 7)=true := hit 3 7
  have r0_0_1_5 := rect 0 0 1 5
  have r0_5_1_0 := rect 0 5 1 0
  have r0_0_1_6 := rect 0 0 1 6
  have r0_6_1_0 := rect 0 6 1 0
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_1_1_4 := rect 0 1 1 4
  have r0_4_1_1 := rect 0 4 1 1
  have r0_1_1_5 := rect 0 1 1 5
  have r0_5_1_1 := rect 0 5 1 1
  have r0_3_1_4 := rect 0 3 1 4
  have r0_4_1_3 := rect 0 4 1 3
  have r0_3_1_5 := rect 0 3 1 5
  have r0_5_1_3 := rect 0 5 1 3
  have r0_3_1_6 := rect 0 3 1 6
  have r0_6_1_3 := rect 0 6 1 3
  have r0_4_1_5 := rect 0 4 1 5
  have r0_5_1_4 := rect 0 5 1 4
  have r0_4_1_6 := rect 0 4 1 6
  have r0_6_1_4 := rect 0 6 1 4
  have r0_5_1_6 := rect 0 5 1 6
  have r0_6_1_5 := rect 0 6 1 5
  have r0_5_1_7 := rect 0 5 1 7
  have r0_7_1_5 := rect 0 7 1 5
  have r0_6_1_7 := rect 0 6 1 7
  have r0_7_1_6 := rect 0 7 1 6
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_0_2_4 := rect 0 0 2 4
  have r0_4_2_0 := rect 0 4 2 0
  have r0_0_2_5 := rect 0 0 2 5
  have r0_5_2_0 := rect 0 5 2 0
  have r0_0_2_6 := rect 0 0 2 6
  have r0_6_2_0 := rect 0 6 2 0
  have r0_0_2_7 := rect 0 0 2 7
  have r0_7_2_0 := rect 0 7 2 0
  have r0_2_2_4 := rect 0 2 2 4
  have r0_4_2_2 := rect 0 4 2 2
  have r0_2_2_6 := rect 0 2 2 6
  have r0_6_2_2 := rect 0 6 2 2
  have r0_2_2_7 := rect 0 2 2 7
  have r0_7_2_2 := rect 0 7 2 2
  have r0_4_2_6 := rect 0 4 2 6
  have r0_6_2_4 := rect 0 6 2 4
  have r0_4_2_7 := rect 0 4 2 7
  have r0_7_2_4 := rect 0 7 2 4
  have r0_5_2_6 := rect 0 5 2 6
  have r0_6_2_5 := rect 0 6 2 5
  have r0_5_2_7 := rect 0 5 2 7
  have r0_7_2_5 := rect 0 7 2 5
  have r0_6_2_7 := rect 0 6 2 7
  have r0_7_2_6 := rect 0 7 2 6
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_0_3_4 := rect 0 0 3 4
  have r0_4_3_0 := rect 0 4 3 0
  have r0_0_3_6 := rect 0 0 3 6
  have r0_6_3_0 := rect 0 6 3 0
  have r0_0_3_7 := rect 0 0 3 7
  have r0_7_3_0 := rect 0 7 3 0
  have r0_1_3_3 := rect 0 1 3 3
  have r0_3_3_1 := rect 0 3 3 1
  have r0_1_3_4 := rect 0 1 3 4
  have r0_4_3_1 := rect 0 4 3 1
  have r0_1_3_5 := rect 0 1 3 5
  have r0_5_3_1 := rect 0 5 3 1
  have r0_1_3_7 := rect 0 1 3 7
  have r0_7_3_1 := rect 0 7 3 1
  have r0_2_3_4 := rect 0 2 3 4
  have r0_4_3_2 := rect 0 4 3 2
  have r0_2_3_6 := rect 0 2 3 6
  have r0_6_3_2 := rect 0 6 3 2
  have r0_2_3_7 := rect 0 2 3 7
  have r0_7_3_2 := rect 0 7 3 2
  have r0_3_3_4 := rect 0 3 3 4
  have r0_4_3_3 := rect 0 4 3 3
  have r0_3_3_5 := rect 0 3 3 5
  have r0_5_3_3 := rect 0 5 3 3
  have r0_4_3_5 := rect 0 4 3 5
  have r0_5_3_4 := rect 0 5 3 4
  have r0_4_3_6 := rect 0 4 3 6
  have r0_6_3_4 := rect 0 6 3 4
  have r0_4_3_7 := rect 0 4 3 7
  have r0_7_3_4 := rect 0 7 3 4
  have r0_6_3_7 := rect 0 6 3 7
  have r0_7_3_6 := rect 0 7 3 6
  have r1_0_2_5 := rect 1 0 2 5
  have r1_5_2_0 := rect 1 5 2 0
  have r1_0_2_6 := rect 1 0 2 6
  have r1_6_2_0 := rect 1 6 2 0
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_2_2_5 := rect 1 2 2 5
  have r1_5_2_2 := rect 1 5 2 2
  have r1_2_2_6 := rect 1 2 2 6
  have r1_6_2_2 := rect 1 6 2 2
  have r1_3_2_5 := rect 1 3 2 5
  have r1_5_2_3 := rect 1 5 2 3
  have r1_3_2_6 := rect 1 3 2 6
  have r1_6_2_3 := rect 1 6 2 3
  have r1_3_2_7 := rect 1 3 2 7
  have r1_7_2_3 := rect 1 7 2 3
  have r1_5_2_6 := rect 1 5 2 6
  have r1_6_2_5 := rect 1 6 2 5
  have r1_5_2_7 := rect 1 5 2 7
  have r1_7_2_5 := rect 1 7 2 5
  have r1_6_2_7 := rect 1 6 2 7
  have r1_7_2_6 := rect 1 7 2 6
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r1_1_3_4 := rect 1 1 3 4
  have r1_4_3_1 := rect 1 4 3 1
  have r1_1_3_5 := rect 1 1 3 5
  have r1_5_3_1 := rect 1 5 3 1
  have r1_3_3_4 := rect 1 3 3 4
  have r1_4_3_3 := rect 1 4 3 3
  have r1_3_3_5 := rect 1 3 3 5
  have r1_5_3_3 := rect 1 5 3 3
  have r1_3_3_7 := rect 1 3 3 7
  have r1_7_3_3 := rect 1 7 3 3
  have r1_4_3_5 := rect 1 4 3 5
  have r1_5_3_4 := rect 1 5 3 4
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_0_3_4 := rect 2 0 3 4
  have r2_4_3_0 := rect 2 4 3 0
  have r2_0_3_6 := rect 2 0 3 6
  have r2_6_3_0 := rect 2 6 3 0
  have r2_0_3_7 := rect 2 0 3 7
  have r2_7_3_0 := rect 2 7 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  have r2_1_3_7 := rect 2 1 3 7
  have r2_7_3_1 := rect 2 7 3 1
  have r2_2_3_4 := rect 2 2 3 4
  have r2_4_3_2 := rect 2 4 3 2
  have r2_2_3_6 := rect 2 2 3 6
  have r2_6_3_2 := rect 2 6 3 2
  have r2_2_3_7 := rect 2 2 3 7
  have r2_7_3_2 := rect 2 7 3 2
  have r2_3_3_7 := rect 2 3 3 7
  have r2_7_3_3 := rect 2 7 3 3
  have r2_4_3_6 := rect 2 4 3 6
  have r2_6_3_4 := rect 2 6 3 4
  have r2_4_3_7 := rect 2 4 3 7
  have r2_7_3_4 := rect 2 7 3 4
  have r2_6_3_7 := rect 2 6 3 7
  have r2_7_3_6 := rect 2 7 3 6
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p6 : Fin 4 → Nat := ![585,597,1229,1692]
private def n6 : Fin 4 → Nat := ![93,541,581,1165]
private def bits6 : Fin 4 → Fin 4 → BitVec 16 := ![![4168,328,24,21768],![4096,256,32,21792],![8768,9024,8720,256],![12800,8704,8752,4128]]
theorem force6 : Forced ((List.ofFn p6).map board) ((List.ofFn n6).map board) := by
  apply gridClosed p6 n6 bits6 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4168 (f 0 0)=true := hit 0 0
  have h0_1 : flag 328 (f 0 1)=true := hit 0 1
  have h0_2 : flag 24 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21768 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 256 (f 1 1)=true := hit 1 1
  have h1_2 : flag 32 (f 1 2)=true := hit 1 2
  have h1_3 : flag 21792 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8768 (f 2 0)=true := hit 2 0
  have h2_1 : flag 9024 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8720 (f 2 2)=true := hit 2 2
  have h2_3 : flag 256 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12800 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8704 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8752 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4128 (f 3 3)=true := hit 3 3
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p7 : Fin 4 → Nat := ![585,597,716,1241]
private def n7 : Fin 4 → Nat := ![588,1113,1225,1752]
private def bits7 : Fin 4 → Fin 4 → BitVec 16 := ![![9,20544,21504,17473],![33,20484,21540,17413],![512,21060,20484,16452],![8745,512,32,1]]
theorem force7 : Forced ((List.ofFn p7).map board) ((List.ofFn n7).map board) := by
  apply gridClosed p7 n7 bits7 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 9 (f 0 0)=true := hit 0 0
  have h0_1 : flag 20544 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21504 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17473 (f 0 3)=true := hit 0 3
  have h1_0 : flag 33 (f 1 0)=true := hit 1 0
  have h1_1 : flag 20484 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21540 (f 1 2)=true := hit 1 2
  have h1_3 : flag 17413 (f 1 3)=true := hit 1 3
  have h2_0 : flag 512 (f 2 0)=true := hit 2 0
  have h2_1 : flag 21060 (f 2 1)=true := hit 2 1
  have h2_2 : flag 20484 (f 2 2)=true := hit 2 2
  have h2_3 : flag 16452 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8745 (f 3 0)=true := hit 3 0
  have h3_1 : flag 512 (f 3 1)=true := hit 3 1
  have h3_2 : flag 32 (f 3 2)=true := hit 3 2
  have h3_3 : flag 1 (f 3 3)=true := hit 3 3
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p8 : Fin 4 → Nat := ![585,597,653,1181]
private def n8 : Fin 9 → Nat := ![221,525,593,649,661,709,1109,1165,1565]
private def bits8 : Fin 4 → Fin 9 → BitVec 16 := ![![5192,264,80,1280,1368,1048,20568,21768,16712],![5120,288,4,1316,1280,1056,20480,21792,16640],![4160,512,596,4,80,16,21072,20480,16960],![8192,8736,8724,8228,8208,8240,528,32,512]]
theorem force8 : Forced ((List.ofFn p8).map board) ((List.ofFn n8).map board) := by
  apply gridClosed p8 n8 bits8 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5192 (f 0 0)=true := hit 0 0
  have h0_1 : flag 264 (f 0 1)=true := hit 0 1
  have h0_2 : flag 80 (f 0 2)=true := hit 0 2
  have h0_3 : flag 1280 (f 0 3)=true := hit 0 3
  have h0_4 : flag 1368 (f 0 4)=true := hit 0 4
  have h0_5 : flag 1048 (f 0 5)=true := hit 0 5
  have h0_6 : flag 20568 (f 0 6)=true := hit 0 6
  have h0_7 : flag 21768 (f 0 7)=true := hit 0 7
  have h0_8 : flag 16712 (f 0 8)=true := hit 0 8
  have h1_0 : flag 5120 (f 1 0)=true := hit 1 0
  have h1_1 : flag 288 (f 1 1)=true := hit 1 1
  have h1_2 : flag 4 (f 1 2)=true := hit 1 2
  have h1_3 : flag 1316 (f 1 3)=true := hit 1 3
  have h1_4 : flag 1280 (f 1 4)=true := hit 1 4
  have h1_5 : flag 1056 (f 1 5)=true := hit 1 5
  have h1_6 : flag 20480 (f 1 6)=true := hit 1 6
  have h1_7 : flag 21792 (f 1 7)=true := hit 1 7
  have h1_8 : flag 16640 (f 1 8)=true := hit 1 8
  have h2_0 : flag 4160 (f 2 0)=true := hit 2 0
  have h2_1 : flag 512 (f 2 1)=true := hit 2 1
  have h2_2 : flag 596 (f 2 2)=true := hit 2 2
  have h2_3 : flag 4 (f 2 3)=true := hit 2 3
  have h2_4 : flag 80 (f 2 4)=true := hit 2 4
  have h2_5 : flag 16 (f 2 5)=true := hit 2 5
  have h2_6 : flag 21072 (f 2 6)=true := hit 2 6
  have h2_7 : flag 20480 (f 2 7)=true := hit 2 7
  have h2_8 : flag 16960 (f 2 8)=true := hit 2 8
  have h3_0 : flag 8192 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8736 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8724 (f 3 2)=true := hit 3 2
  have h3_3 : flag 8228 (f 3 3)=true := hit 3 3
  have h3_4 : flag 8208 (f 3 4)=true := hit 3 4
  have h3_5 : flag 8240 (f 3 5)=true := hit 3 5
  have h3_6 : flag 528 (f 3 6)=true := hit 3 6
  have h3_7 : flag 32 (f 3 7)=true := hit 3 7
  have h3_8 : flag 512 (f 3 8)=true := hit 3 8
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_0_1_4 := rect 0 0 1 4
  have r0_4_1_0 := rect 0 4 1 0
  have r0_0_1_5 := rect 0 0 1 5
  have r0_5_1_0 := rect 0 5 1 0
  have r0_0_1_6 := rect 0 0 1 6
  have r0_6_1_0 := rect 0 6 1 0
  have r0_0_1_7 := rect 0 0 1 7
  have r0_7_1_0 := rect 0 7 1 0
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_1_1_4 := rect 0 1 1 4
  have r0_4_1_1 := rect 0 4 1 1
  have r0_1_1_7 := rect 0 1 1 7
  have r0_7_1_1 := rect 0 7 1 1
  have r0_1_1_8 := rect 0 1 1 8
  have r0_8_1_1 := rect 0 8 1 1
  have r0_3_1_4 := rect 0 3 1 4
  have r0_4_1_3 := rect 0 4 1 3
  have r0_3_1_5 := rect 0 3 1 5
  have r0_5_1_3 := rect 0 5 1 3
  have r0_3_1_7 := rect 0 3 1 7
  have r0_7_1_3 := rect 0 7 1 3
  have r0_3_1_8 := rect 0 3 1 8
  have r0_8_1_3 := rect 0 8 1 3
  have r0_4_1_5 := rect 0 4 1 5
  have r0_5_1_4 := rect 0 5 1 4
  have r0_4_1_7 := rect 0 4 1 7
  have r0_7_1_4 := rect 0 7 1 4
  have r0_4_1_8 := rect 0 4 1 8
  have r0_8_1_4 := rect 0 8 1 4
  have r0_5_1_7 := rect 0 5 1 7
  have r0_7_1_5 := rect 0 7 1 5
  have r0_6_1_7 := rect 0 6 1 7
  have r0_7_1_6 := rect 0 7 1 6
  have r0_6_1_8 := rect 0 6 1 8
  have r0_8_1_6 := rect 0 8 1 6
  have r0_7_1_8 := rect 0 7 1 8
  have r0_8_1_7 := rect 0 8 1 7
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_0_2_4 := rect 0 0 2 4
  have r0_4_2_0 := rect 0 4 2 0
  have r0_0_2_6 := rect 0 0 2 6
  have r0_6_2_0 := rect 0 6 2 0
  have r0_0_2_7 := rect 0 0 2 7
  have r0_7_2_0 := rect 0 7 2 0
  have r0_0_2_8 := rect 0 0 2 8
  have r0_8_2_0 := rect 0 8 2 0
  have r0_2_2_4 := rect 0 2 2 4
  have r0_4_2_2 := rect 0 4 2 2
  have r0_2_2_5 := rect 0 2 2 5
  have r0_5_2_2 := rect 0 5 2 2
  have r0_2_2_6 := rect 0 2 2 6
  have r0_6_2_2 := rect 0 6 2 2
  have r0_2_2_8 := rect 0 2 2 8
  have r0_8_2_2 := rect 0 8 2 2
  have r0_4_2_5 := rect 0 4 2 5
  have r0_5_2_4 := rect 0 5 2 4
  have r0_4_2_6 := rect 0 4 2 6
  have r0_6_2_4 := rect 0 6 2 4
  have r0_4_2_8 := rect 0 4 2 8
  have r0_8_2_4 := rect 0 8 2 4
  have r0_5_2_6 := rect 0 5 2 6
  have r0_6_2_5 := rect 0 6 2 5
  have r0_6_2_7 := rect 0 6 2 7
  have r0_7_2_6 := rect 0 7 2 6
  have r0_6_2_8 := rect 0 6 2 8
  have r0_8_2_6 := rect 0 8 2 6
  have r0_7_2_8 := rect 0 7 2 8
  have r0_8_2_7 := rect 0 8 2 7
  have r0_2_3_4 := rect 0 2 3 4
  have r0_4_3_2 := rect 0 4 3 2
  have r0_2_3_5 := rect 0 2 3 5
  have r0_5_3_2 := rect 0 5 3 2
  have r0_2_3_6 := rect 0 2 3 6
  have r0_6_3_2 := rect 0 6 3 2
  have r0_4_3_5 := rect 0 4 3 5
  have r0_5_3_4 := rect 0 5 3 4
  have r0_4_3_6 := rect 0 4 3 6
  have r0_6_3_4 := rect 0 6 3 4
  have r0_5_3_6 := rect 0 5 3 6
  have r0_6_3_5 := rect 0 6 3 5
  have r1_0_2_6 := rect 1 0 2 6
  have r1_6_2_0 := rect 1 6 2 0
  have r1_0_2_7 := rect 1 0 2 7
  have r1_7_2_0 := rect 1 7 2 0
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_6_2_7 := rect 1 6 2 7
  have r1_7_2_6 := rect 1 7 2 6
  have r1_6_2_8 := rect 1 6 2 8
  have r1_8_2_6 := rect 1 8 2 6
  have r1_7_2_8 := rect 1 7 2 8
  have r1_8_2_7 := rect 1 8 2 7
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r1_1_3_5 := rect 1 1 3 5
  have r1_5_3_1 := rect 1 5 3 1
  have r1_1_3_7 := rect 1 1 3 7
  have r1_7_3_1 := rect 1 7 3 1
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r1_3_3_5 := rect 1 3 3 5
  have r1_5_3_3 := rect 1 5 3 3
  have r1_3_3_7 := rect 1 3 3 7
  have r1_7_3_3 := rect 1 7 3 3
  have r1_5_3_7 := rect 1 5 3 7
  have r1_7_3_5 := rect 1 7 3 5
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  have r2_1_3_6 := rect 2 1 3 6
  have r2_6_3_1 := rect 2 6 3 1
  have r2_1_3_8 := rect 2 1 3 8
  have r2_8_3_1 := rect 2 8 3 1
  have r2_2_3_3 := rect 2 2 3 3
  have r2_3_3_2 := rect 2 3 3 2
  have r2_2_3_4 := rect 2 2 3 4
  have r2_4_3_2 := rect 2 4 3 2
  have r2_2_3_5 := rect 2 2 3 5
  have r2_5_3_2 := rect 2 5 3 2
  have r2_2_3_6 := rect 2 2 3 6
  have r2_6_3_2 := rect 2 6 3 2
  have r2_2_3_8 := rect 2 2 3 8
  have r2_8_3_2 := rect 2 8 3 2
  have r2_4_3_5 := rect 2 4 3 5
  have r2_5_3_4 := rect 2 5 3 4
  have r2_4_3_6 := rect 2 4 3 6
  have r2_6_3_4 := rect 2 6 3 4
  have r2_5_3_6 := rect 2 5 3 6
  have r2_6_3_5 := rect 2 6 3 5
  have r2_6_3_8 := rect 2 6 3 8
  have r2_8_3_6 := rect 2 8 3 6
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p9 : Fin 4 → Nat := ![585,604,1181,1229]
private def n9 : Fin 3 → Nat := ![541,588,1165]
private def bits9 : Fin 4 → Fin 3 → BitVec 16 := ![![328,9,21768],![256,32,21792],![8704,8737,32],![9024,8705,256]]
theorem force9 : Forced ((List.ofFn p9).map board) ((List.ofFn n9).map board) := by
  apply gridClosed p9 n9 bits9 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 328 (f 0 0)=true := hit 0 0
  have h0_1 : flag 9 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 256 (f 1 0)=true := hit 1 0
  have h1_1 : flag 32 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21792 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8704 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8737 (f 2 1)=true := hit 2 1
  have h2_2 : flag 32 (f 2 2)=true := hit 2 2
  have h3_0 : flag 9024 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8705 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p10 : Fin 4 → Nat := ![585,669,725,1244]
private def n10 : Fin 3 → Nat := ![661,1180,1236]
private def bits10 : Fin 4 → Fin 3 → BitVec 16 := ![![1368,21833,21593],![16,20481,20497],![256,20737,20481],![8464,256,16]]
theorem force10 : Forced ((List.ofFn p10).map board) ((List.ofFn n10).map board) := by
  apply gridClosed p10 n10 bits10 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1368 (f 0 0)=true := hit 0 0
  have h0_1 : flag 21833 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21593 (f 0 2)=true := hit 0 2
  have h1_0 : flag 16 (f 1 0)=true := hit 1 0
  have h1_1 : flag 20481 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20497 (f 1 2)=true := hit 1 2
  have h2_0 : flag 256 (f 2 0)=true := hit 2 0
  have h2_1 : flag 20737 (f 2 1)=true := hit 2 1
  have h2_2 : flag 20481 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8464 (f 3 0)=true := hit 3 0
  have h3_1 : flag 256 (f 3 1)=true := hit 3 1
  have h3_2 : flag 16 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p11 : Fin 4 → Nat := ![585,604,1229,1237]
private def n11 : Fin 5 → Nat := ![221,588,1109,1236,1733]
private def bits11 : Fin 4 → Fin 5 → BitVec 16 := ![![5192,9,20568,21593,17432],![5120,32,20496,21520,17456],![8256,8705,592,81,16],![8192,8737,512,1,32]]
theorem force11 : Forced ((List.ofFn p11).map board) ((List.ofFn n11).map board) := by
  apply gridClosed p11 n11 bits11 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5192 (f 0 0)=true := hit 0 0
  have h0_1 : flag 9 (f 0 1)=true := hit 0 1
  have h0_2 : flag 20568 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21593 (f 0 3)=true := hit 0 3
  have h0_4 : flag 17432 (f 0 4)=true := hit 0 4
  have h1_0 : flag 5120 (f 1 0)=true := hit 1 0
  have h1_1 : flag 32 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20496 (f 1 2)=true := hit 1 2
  have h1_3 : flag 21520 (f 1 3)=true := hit 1 3
  have h1_4 : flag 17456 (f 1 4)=true := hit 1 4
  have h2_0 : flag 8256 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8705 (f 2 1)=true := hit 2 1
  have h2_2 : flag 592 (f 2 2)=true := hit 2 2
  have h2_3 : flag 81 (f 2 3)=true := hit 2 3
  have h2_4 : flag 16 (f 2 4)=true := hit 2 4
  have h3_0 : flag 8192 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8737 (f 3 1)=true := hit 3 1
  have h3_2 : flag 512 (f 3 2)=true := hit 3 2
  have h3_3 : flag 1 (f 3 3)=true := hit 3 3
  have h3_4 : flag 32 (f 3 4)=true := hit 3 4
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_0_1_4 := rect 0 0 1 4
  have r0_4_1_0 := rect 0 4 1 0
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_2_1_4 := rect 0 2 1 4
  have r0_4_1_2 := rect 0 4 1 2
  have r0_3_1_4 := rect 0 3 1 4
  have r0_4_1_3 := rect 0 4 1 3
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_0_2_3 := rect 0 0 2 3
  have r0_3_2_0 := rect 0 3 2 0
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_2_2_4 := rect 0 2 2 4
  have r0_4_2_2 := rect 0 4 2 2
  have r0_3_2_4 := rect 0 3 2 4
  have r0_4_2_3 := rect 0 4 2 3
  have r0_1_3_3 := rect 0 1 3 3
  have r0_3_3_1 := rect 0 3 3 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_2_2_4 := rect 1 2 2 4
  have r1_4_2_2 := rect 1 4 2 2
  have r1_3_2_4 := rect 1 3 2 4
  have r1_4_2_3 := rect 1 4 2 3
  have r1_1_3_4 := rect 1 1 3 4
  have r1_4_3_1 := rect 1 4 3 1
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  have r2_1_3_3 := rect 2 1 3 3
  have r2_3_3_1 := rect 2 3 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p12 : Fin 4 → Nat := ![585,604,1229,1689]
private def n12 : Fin 4 → Nat := ![93,588,600,1225]
private def bits12 : Fin 4 → Fin 4 → BitVec 16 := ![![4168,9,65,21504],![4096,32,4,21540],![8768,8705,8773,4],![12808,8745,8705,4128]]
theorem force12 : Forced ((List.ofFn p12).map board) ((List.ofFn n12).map board) := by
  apply gridClosed p12 n12 bits12 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4168 (f 0 0)=true := hit 0 0
  have h0_1 : flag 9 (f 0 1)=true := hit 0 1
  have h0_2 : flag 65 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21504 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 32 (f 1 1)=true := hit 1 1
  have h1_2 : flag 4 (f 1 2)=true := hit 1 2
  have h1_3 : flag 21540 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8768 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8705 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8773 (f 2 2)=true := hit 2 2
  have h2_3 : flag 4 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12808 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8745 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8705 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4128 (f 3 3)=true := hit 3 3
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p13 : Fin 4 → Nat := ![585,597,653,1689]
private def n13 : Fin 7 → Nat := ![541,593,649,661,709,1617,1673]
private def bits13 : Fin 4 → Fin 7 → BitVec 16 := ![![328,80,1280,1368,1048,16464,17664],![256,4,1316,1280,1056,16388,17700],![576,596,4,80,16,16980,16388],![8712,8720,8224,8216,8248,528,32]]
theorem force13 : Forced ((List.ofFn p13).map board) ((List.ofFn n13).map board) := by
  apply gridClosed p13 n13 bits13 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 328 (f 0 0)=true := hit 0 0
  have h0_1 : flag 80 (f 0 1)=true := hit 0 1
  have h0_2 : flag 1280 (f 0 2)=true := hit 0 2
  have h0_3 : flag 1368 (f 0 3)=true := hit 0 3
  have h0_4 : flag 1048 (f 0 4)=true := hit 0 4
  have h0_5 : flag 16464 (f 0 5)=true := hit 0 5
  have h0_6 : flag 17664 (f 0 6)=true := hit 0 6
  have h1_0 : flag 256 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 1316 (f 1 2)=true := hit 1 2
  have h1_3 : flag 1280 (f 1 3)=true := hit 1 3
  have h1_4 : flag 1056 (f 1 4)=true := hit 1 4
  have h1_5 : flag 16388 (f 1 5)=true := hit 1 5
  have h1_6 : flag 17700 (f 1 6)=true := hit 1 6
  have h2_0 : flag 576 (f 2 0)=true := hit 2 0
  have h2_1 : flag 596 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h2_3 : flag 80 (f 2 3)=true := hit 2 3
  have h2_4 : flag 16 (f 2 4)=true := hit 2 4
  have h2_5 : flag 16980 (f 2 5)=true := hit 2 5
  have h2_6 : flag 16388 (f 2 6)=true := hit 2 6
  have h3_0 : flag 8712 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8720 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8224 (f 3 2)=true := hit 3 2
  have h3_3 : flag 8216 (f 3 3)=true := hit 3 3
  have h3_4 : flag 8248 (f 3 4)=true := hit 3 4
  have h3_5 : flag 528 (f 3 5)=true := hit 3 5
  have h3_6 : flag 32 (f 3 6)=true := hit 3 6
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_0_1_6 := rect 0 0 1 6
  have r0_6_1_0 := rect 0 6 1 0
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_2_1_4 := rect 0 2 1 4
  have r0_4_1_2 := rect 0 4 1 2
  have r0_2_1_6 := rect 0 2 1 6
  have r0_6_1_2 := rect 0 6 1 2
  have r0_3_1_4 := rect 0 3 1 4
  have r0_4_1_3 := rect 0 4 1 3
  have r0_3_1_6 := rect 0 3 1 6
  have r0_6_1_3 := rect 0 6 1 3
  have r0_4_1_6 := rect 0 4 1 6
  have r0_6_1_4 := rect 0 6 1 4
  have r0_5_1_6 := rect 0 5 1 6
  have r0_6_1_5 := rect 0 6 1 5
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_0_2_3 := rect 0 0 2 3
  have r0_3_2_0 := rect 0 3 2 0
  have r0_0_2_5 := rect 0 0 2 5
  have r0_5_2_0 := rect 0 5 2 0
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_1_2_4 := rect 0 1 2 4
  have r0_4_2_1 := rect 0 4 2 1
  have r0_1_2_5 := rect 0 1 2 5
  have r0_5_2_1 := rect 0 5 2 1
  have r0_3_2_4 := rect 0 3 2 4
  have r0_4_2_3 := rect 0 4 2 3
  have r0_3_2_5 := rect 0 3 2 5
  have r0_5_2_3 := rect 0 5 2 3
  have r0_4_2_5 := rect 0 4 2 5
  have r0_5_2_4 := rect 0 5 2 4
  have r0_5_2_6 := rect 0 5 2 6
  have r0_6_2_5 := rect 0 6 2 5
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_0_3_4 := rect 0 0 3 4
  have r0_4_3_0 := rect 0 4 3 0
  have r0_1_3_3 := rect 0 1 3 3
  have r0_3_3_1 := rect 0 3 3 1
  have r0_1_3_4 := rect 0 1 3 4
  have r0_4_3_1 := rect 0 4 3 1
  have r0_1_3_5 := rect 0 1 3 5
  have r0_5_3_1 := rect 0 5 3 1
  have r0_3_3_4 := rect 0 3 3 4
  have r0_4_3_3 := rect 0 4 3 3
  have r0_3_3_5 := rect 0 3 3 5
  have r0_5_3_3 := rect 0 5 3 3
  have r0_4_3_5 := rect 0 4 3 5
  have r0_5_3_4 := rect 0 5 3 4
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_5 := rect 1 1 2 5
  have r1_5_2_1 := rect 1 5 2 1
  have r1_1_2_6 := rect 1 1 2 6
  have r1_6_2_1 := rect 1 6 2 1
  have r1_2_2_5 := rect 1 2 2 5
  have r1_5_2_2 := rect 1 5 2 2
  have r1_2_2_6 := rect 1 2 2 6
  have r1_6_2_2 := rect 1 6 2 2
  have r1_5_2_6 := rect 1 5 2 6
  have r1_6_2_5 := rect 1 6 2 5
  have r1_2_3_4 := rect 1 2 3 4
  have r1_4_3_2 := rect 1 4 3 2
  have r1_2_3_6 := rect 1 2 3 6
  have r1_6_3_2 := rect 1 6 3 2
  have r1_4_3_6 := rect 1 4 3 6
  have r1_6_3_4 := rect 1 6 3 4
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_5 := rect 2 0 3 5
  have r2_5_3_0 := rect 2 5 3 0
  have r2_1_3_3 := rect 2 1 3 3
  have r2_3_3_1 := rect 2 3 3 1
  have r2_1_3_4 := rect 2 1 3 4
  have r2_4_3_1 := rect 2 4 3 1
  have r2_1_3_5 := rect 2 1 3 5
  have r2_5_3_1 := rect 2 5 3 1
  have r2_3_3_4 := rect 2 3 3 4
  have r2_4_3_3 := rect 2 4 3 3
  have r2_3_3_5 := rect 2 3 3 5
  have r2_5_3_3 := rect 2 5 3 3
  have r2_4_3_5 := rect 2 4 3 5
  have r2_5_3_4 := rect 2 5 3 4
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p14 : Fin 4 → Nat := ![585,597,716,1689]
private def n14 : Fin 4 → Nat := ![588,1561,1673,1752]
private def bits14 : Fin 4 → Fin 4 → BitVec 16 := ![![9,16704,17664,17473],![33,16644,17700,17413],![512,17220,16644,16452],![8745,512,32,1]]
theorem force14 : Forced ((List.ofFn p14).map board) ((List.ofFn n14).map board) := by
  apply gridClosed p14 n14 bits14 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 9 (f 0 0)=true := hit 0 0
  have h0_1 : flag 16704 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17664 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17473 (f 0 3)=true := hit 0 3
  have h1_0 : flag 33 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16644 (f 1 1)=true := hit 1 1
  have h1_2 : flag 17700 (f 1 2)=true := hit 1 2
  have h1_3 : flag 17413 (f 1 3)=true := hit 1 3
  have h2_0 : flag 512 (f 2 0)=true := hit 2 0
  have h2_1 : flag 17220 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16644 (f 2 2)=true := hit 2 2
  have h2_3 : flag 16452 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8745 (f 3 0)=true := hit 3 0
  have h3_1 : flag 512 (f 3 1)=true := hit 3 1
  have h3_2 : flag 32 (f 3 2)=true := hit 3 2
  have h3_3 : flag 1 (f 3 3)=true := hit 3 3
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p15 : Fin 4 → Nat := ![585,669,1117,1748]
private def n15 : Fin 4 → Nat := ![221,541,661,1109]
private def bits15 : Fin 4 → Fin 4 → BitVec 16 := ![![5192,328,1368,20568],![4096,512,16,21008],![9216,8448,9488,16],![12288,8960,8448,4608]]
theorem force15 : Forced ((List.ofFn p15).map board) ((List.ofFn n15).map board) := by
  apply gridClosed p15 n15 bits15 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5192 (f 0 0)=true := hit 0 0
  have h0_1 : flag 328 (f 0 1)=true := hit 0 1
  have h0_2 : flag 1368 (f 0 2)=true := hit 0 2
  have h0_3 : flag 20568 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 512 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16 (f 1 2)=true := hit 1 2
  have h1_3 : flag 21008 (f 1 3)=true := hit 1 3
  have h2_0 : flag 9216 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8448 (f 2 1)=true := hit 2 1
  have h2_2 : flag 9488 (f 2 2)=true := hit 2 2
  have h2_3 : flag 16 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12288 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8960 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8448 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4608 (f 3 3)=true := hit 3 3
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p16 : Fin 4 → Nat := ![585,597,1229,1677]
private def n16 : Fin 3 → Nat := ![93,541,1165]
private def bits16 : Fin 4 → Fin 3 → BitVec 16 := ![![4168,328,21768],![4096,256,21792],![8768,9024,256],![12864,8768,4096]]
theorem force16 : Forced ((List.ofFn p16).map board) ((List.ofFn n16).map board) := by
  apply gridClosed p16 n16 bits16 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4168 (f 0 0)=true := hit 0 0
  have h0_1 : flag 328 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 256 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21792 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8768 (f 2 0)=true := hit 2 0
  have h2_1 : flag 9024 (f 2 1)=true := hit 2 1
  have h2_2 : flag 256 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12864 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8768 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4096 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p17 : Fin 4 → Nat := ![585,604,1229,1685]
private def n17 : Fin 4 → Nat := ![93,541,588,1165]
private def bits17 : Fin 4 → Fin 4 → BitVec 16 := ![![4168,328,9,21768],![4096,256,32,21792],![8768,9024,8705,256],![12800,8704,8737,4128]]
theorem force17 : Forced ((List.ofFn p17).map board) ((List.ofFn n17).map board) := by
  apply gridClosed p17 n17 bits17 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4168 (f 0 0)=true := hit 0 0
  have h0_1 : flag 328 (f 0 1)=true := hit 0 1
  have h0_2 : flag 9 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21768 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 256 (f 1 1)=true := hit 1 1
  have h1_2 : flag 32 (f 1 2)=true := hit 1 2
  have h1_3 : flag 21792 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8768 (f 2 0)=true := hit 2 0
  have h2_1 : flag 9024 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8705 (f 2 2)=true := hit 2 2
  have h2_3 : flag 256 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12800 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8704 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8737 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4128 (f 3 3)=true := hit 3 3
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p18 : Fin 4 → Nat := ![585,604,1244,1692]
private def n18 : Fin 3 → Nat := ![93,541,1180]
private def bits18 : Fin 4 → Fin 3 → BitVec 16 := ![![4168,328,21833],![4096,256,21760],![8704,8960,256],![12800,8704,4096]]
theorem force18 : Forced ((List.ofFn p18).map board) ((List.ofFn n18).map board) := by
  apply gridClosed p18 n18 bits18 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4168 (f 0 0)=true := hit 0 0
  have h0_1 : flag 328 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21833 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 256 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21760 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8704 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8960 (f 2 1)=true := hit 2 1
  have h2_2 : flag 256 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12800 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8704 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4096 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p19 : Fin 4 → Nat := ![585,597,716,1181]
private def n19 : Fin 4 → Nat := ![588,1165,1180,1565]
private def bits19 : Fin 4 → Fin 4 → BitVec 16 := ![![9,21768,21833,16712],![33,21792,21761,16640],![512,20736,20800,17216],![8737,32,1,512]]
theorem force19 : Forced ((List.ofFn p19).map board) ((List.ofFn n19).map board) := by
  apply gridClosed p19 n19 bits19 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 9 (f 0 0)=true := hit 0 0
  have h0_1 : flag 21768 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21833 (f 0 2)=true := hit 0 2
  have h0_3 : flag 16712 (f 0 3)=true := hit 0 3
  have h1_0 : flag 33 (f 1 0)=true := hit 1 0
  have h1_1 : flag 21792 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21761 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16640 (f 1 3)=true := hit 1 3
  have h2_0 : flag 512 (f 2 0)=true := hit 2 0
  have h2_1 : flag 20736 (f 2 1)=true := hit 2 1
  have h2_2 : flag 20800 (f 2 2)=true := hit 2 2
  have h2_3 : flag 17216 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8737 (f 3 0)=true := hit 3 0
  have h3_1 : flag 32 (f 3 1)=true := hit 3 1
  have h3_2 : flag 1 (f 3 2)=true := hit 3 2
  have h3_3 : flag 512 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_0_3_1 := rect 1 0 3 1
  have r1_1_3_0 := rect 1 1 3 0
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_3 := rect 2 0 3 3
  have r2_3_3_0 := rect 2 3 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p20 : Fin 4 → Nat := ![585,597,716,1745]
private def n20 : Fin 4 → Nat := ![588,1617,1733,1752]
private def bits20 : Fin 4 → Fin 4 → BitVec 16 := ![![9,16464,17432,17473],![33,16388,17440,17413],![512,16980,16400,16452],![8745,512,40,1]]
theorem force20 : Forced ((List.ofFn p20).map board) ((List.ofFn n20).map board) := by
  apply gridClosed p20 n20 bits20 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 9 (f 0 0)=true := hit 0 0
  have h0_1 : flag 16464 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17432 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17473 (f 0 3)=true := hit 0 3
  have h1_0 : flag 33 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16388 (f 1 1)=true := hit 1 1
  have h1_2 : flag 17440 (f 1 2)=true := hit 1 2
  have h1_3 : flag 17413 (f 1 3)=true := hit 1 3
  have h2_0 : flag 512 (f 2 0)=true := hit 2 0
  have h2_1 : flag 16980 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16400 (f 2 2)=true := hit 2 2
  have h2_3 : flag 16452 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8745 (f 3 0)=true := hit 3 0
  have h3_1 : flag 512 (f 3 1)=true := hit 3 1
  have h3_2 : flag 40 (f 3 2)=true := hit 3 2
  have h3_3 : flag 1 (f 3 3)=true := hit 3 3
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p21 : Fin 4 → Nat := ![585,604,716,1689]
private def n21 : Fin 3 → Nat := ![588,1561,1673]
private def bits21 : Fin 4 → Fin 3 → BitVec 16 := ![![9,16704,17664],![32,16644,17700],![512,17220,16644],![8745,512,32]]
theorem force21 : Forced ((List.ofFn p21).map board) ((List.ofFn n21).map board) := by
  apply gridClosed p21 n21 bits21 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 9 (f 0 0)=true := hit 0 0
  have h0_1 : flag 16704 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17664 (f 0 2)=true := hit 0 2
  have h1_0 : flag 32 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16644 (f 1 1)=true := hit 1 1
  have h1_2 : flag 17700 (f 1 2)=true := hit 1 2
  have h2_0 : flag 512 (f 2 0)=true := hit 2 0
  have h2_1 : flag 17220 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16644 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8745 (f 3 0)=true := hit 3 0
  have h3_1 : flag 512 (f 3 1)=true := hit 3 1
  have h3_2 : flag 32 (f 3 2)=true := hit 3 2
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p22 : Fin 4 → Nat := ![585,597,1229,1685]
private def n22 : Fin 4 → Nat := ![93,541,581,1165]
private def bits22 : Fin 4 → Fin 4 → BitVec 16 := ![![4168,328,24,21768],![4096,256,32,21792],![8768,9024,8720,256],![12800,8704,8736,4128]]
theorem force22 : Forced ((List.ofFn p22).map board) ((List.ofFn n22).map board) := by
  apply gridClosed p22 n22 bits22 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4168 (f 0 0)=true := hit 0 0
  have h0_1 : flag 328 (f 0 1)=true := hit 0 1
  have h0_2 : flag 24 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21768 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 256 (f 1 1)=true := hit 1 1
  have h1_2 : flag 32 (f 1 2)=true := hit 1 2
  have h1_3 : flag 21792 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8768 (f 2 0)=true := hit 2 0
  have h2_1 : flag 9024 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8720 (f 2 2)=true := hit 2 2
  have h2_3 : flag 256 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12800 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8704 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8736 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4128 (f 3 3)=true := hit 3 3
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p23 : Fin 4 → Nat := ![585,597,1244,1692]
private def n23 : Fin 3 → Nat := ![93,541,1180]
private def bits23 : Fin 4 → Fin 3 → BitVec 16 := ![![4168,328,21833],![4096,256,21761],![8704,8960,256],![12800,8704,4096]]
theorem force23 : Forced ((List.ofFn p23).map board) ((List.ofFn n23).map board) := by
  apply gridClosed p23 n23 bits23 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4168 (f 0 0)=true := hit 0 0
  have h0_1 : flag 328 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21833 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 256 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21761 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8704 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8960 (f 2 1)=true := hit 2 1
  have h2_2 : flag 256 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12800 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8704 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4096 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p24 : Fin 4 → Nat := ![585,604,1229,1241]
private def n24 : Fin 3 → Nat := ![588,600,1225]
private def bits24 : Fin 4 → Fin 3 → BitVec 16 := ![![9,65,21504],![32,4,21540],![8705,8773,4],![8745,8705,32]]
theorem force24 : Forced ((List.ofFn p24).map board) ((List.ofFn n24).map board) := by
  apply gridClosed p24 n24 bits24 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 9 (f 0 0)=true := hit 0 0
  have h0_1 : flag 65 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21504 (f 0 2)=true := hit 0 2
  have h1_0 : flag 32 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21540 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8705 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8773 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8745 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8705 (f 3 1)=true := hit 3 1
  have h3_2 : flag 32 (f 3 2)=true := hit 3 2
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p25 : Fin 4 → Nat := ![585,669,1117,1237]
private def n25 : Fin 3 → Nat := ![541,661,1109]
private def bits25 : Fin 4 → Fin 3 → BitVec 16 := ![![328,1368,20568],![512,16,21008],![8448,9488,16],![8960,8448,512]]
theorem force25 : Forced ((List.ofFn p25).map board) ((List.ofFn n25).map board) := by
  apply gridClosed p25 n25 bits25 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 328 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1368 (f 0 1)=true := hit 0 1
  have h0_2 : flag 20568 (f 0 2)=true := hit 0 2
  have h1_0 : flag 512 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21008 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8448 (f 2 0)=true := hit 2 0
  have h2_1 : flag 9488 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8960 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8448 (f 3 1)=true := hit 3 1
  have h3_2 : flag 512 (f 3 2)=true := hit 3 2
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p26 : Fin 4 → Nat := ![585,669,1117,1241]
private def n26 : Fin 3 → Nat := ![541,665,1113]
private def bits26 : Fin 4 → Fin 3 → BitVec 16 := ![![328,1344,20544],![512,4,20996],![8448,9476,4],![8968,8448,512]]
theorem force26 : Forced ((List.ofFn p26).map board) ((List.ofFn n26).map board) := by
  apply gridClosed p26 n26 bits26 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 328 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1344 (f 0 1)=true := hit 0 1
  have h0_2 : flag 20544 (f 0 2)=true := hit 0 2
  have h1_0 : flag 512 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20996 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8448 (f 2 0)=true := hit 2 0
  have h2_1 : flag 9476 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8968 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8448 (f 3 1)=true := hit 3 1
  have h3_2 : flag 512 (f 3 2)=true := hit 3 2
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p27 : Fin 4 → Nat := ![585,669,1229,1621]
private def n27 : Fin 9 → Nat := ![205,533,649,661,1097,1165,1221,1605,1617]
private def bits27 : Fin 4 → Fin 9 → BitVec 16 := ![![5128,344,1280,1368,20480,21768,21528,16408,16464],![4128,528,36,16,21028,20512,20528,16944,16916],![8192,9040,8452,8528,516,256,16,528,596],![13344,8448,9508,9472,4132,5408,5152,32,4]]
theorem force27 : Forced ((List.ofFn p27).map board) ((List.ofFn n27).map board) := by
  apply gridClosed p27 n27 bits27 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5128 (f 0 0)=true := hit 0 0
  have h0_1 : flag 344 (f 0 1)=true := hit 0 1
  have h0_2 : flag 1280 (f 0 2)=true := hit 0 2
  have h0_3 : flag 1368 (f 0 3)=true := hit 0 3
  have h0_4 : flag 20480 (f 0 4)=true := hit 0 4
  have h0_5 : flag 21768 (f 0 5)=true := hit 0 5
  have h0_6 : flag 21528 (f 0 6)=true := hit 0 6
  have h0_7 : flag 16408 (f 0 7)=true := hit 0 7
  have h0_8 : flag 16464 (f 0 8)=true := hit 0 8
  have h1_0 : flag 4128 (f 1 0)=true := hit 1 0
  have h1_1 : flag 528 (f 1 1)=true := hit 1 1
  have h1_2 : flag 36 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16 (f 1 3)=true := hit 1 3
  have h1_4 : flag 21028 (f 1 4)=true := hit 1 4
  have h1_5 : flag 20512 (f 1 5)=true := hit 1 5
  have h1_6 : flag 20528 (f 1 6)=true := hit 1 6
  have h1_7 : flag 16944 (f 1 7)=true := hit 1 7
  have h1_8 : flag 16916 (f 1 8)=true := hit 1 8
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 9040 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8452 (f 2 2)=true := hit 2 2
  have h2_3 : flag 8528 (f 2 3)=true := hit 2 3
  have h2_4 : flag 516 (f 2 4)=true := hit 2 4
  have h2_5 : flag 256 (f 2 5)=true := hit 2 5
  have h2_6 : flag 16 (f 2 6)=true := hit 2 6
  have h2_7 : flag 528 (f 2 7)=true := hit 2 7
  have h2_8 : flag 596 (f 2 8)=true := hit 2 8
  have h3_0 : flag 13344 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8448 (f 3 1)=true := hit 3 1
  have h3_2 : flag 9508 (f 3 2)=true := hit 3 2
  have h3_3 : flag 9472 (f 3 3)=true := hit 3 3
  have h3_4 : flag 4132 (f 3 4)=true := hit 3 4
  have h3_5 : flag 5408 (f 3 5)=true := hit 3 5
  have h3_6 : flag 5152 (f 3 6)=true := hit 3 6
  have h3_7 : flag 32 (f 3 7)=true := hit 3 7
  have h3_8 : flag 4 (f 3 8)=true := hit 3 8
  have r0_0_1_4 := rect 0 0 1 4
  have r0_4_1_0 := rect 0 4 1 0
  have r0_0_1_5 := rect 0 0 1 5
  have r0_5_1_0 := rect 0 5 1 0
  have r0_0_1_6 := rect 0 0 1 6
  have r0_6_1_0 := rect 0 6 1 0
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_1_1_6 := rect 0 1 1 6
  have r0_6_1_1 := rect 0 6 1 1
  have r0_1_1_7 := rect 0 1 1 7
  have r0_7_1_1 := rect 0 7 1 1
  have r0_1_1_8 := rect 0 1 1 8
  have r0_8_1_1 := rect 0 8 1 1
  have r0_3_1_6 := rect 0 3 1 6
  have r0_6_1_3 := rect 0 6 1 3
  have r0_3_1_7 := rect 0 3 1 7
  have r0_7_1_3 := rect 0 7 1 3
  have r0_3_1_8 := rect 0 3 1 8
  have r0_8_1_3 := rect 0 8 1 3
  have r0_4_1_5 := rect 0 4 1 5
  have r0_5_1_4 := rect 0 5 1 4
  have r0_4_1_6 := rect 0 4 1 6
  have r0_6_1_4 := rect 0 6 1 4
  have r0_4_1_7 := rect 0 4 1 7
  have r0_7_1_4 := rect 0 7 1 4
  have r0_4_1_8 := rect 0 4 1 8
  have r0_8_1_4 := rect 0 8 1 4
  have r0_5_1_6 := rect 0 5 1 6
  have r0_6_1_5 := rect 0 6 1 5
  have r0_5_1_7 := rect 0 5 1 7
  have r0_7_1_5 := rect 0 7 1 5
  have r0_5_1_8 := rect 0 5 1 8
  have r0_8_1_5 := rect 0 8 1 5
  have r0_6_1_7 := rect 0 6 1 7
  have r0_7_1_6 := rect 0 7 1 6
  have r0_6_1_8 := rect 0 6 1 8
  have r0_8_1_6 := rect 0 8 1 6
  have r0_7_1_8 := rect 0 7 1 8
  have r0_8_1_7 := rect 0 8 1 7
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_1_2_5 := rect 0 1 2 5
  have r0_5_2_1 := rect 0 5 2 1
  have r0_1_2_6 := rect 0 1 2 6
  have r0_6_2_1 := rect 0 6 2 1
  have r0_1_2_7 := rect 0 1 2 7
  have r0_7_2_1 := rect 0 7 2 1
  have r0_1_2_8 := rect 0 1 2 8
  have r0_8_2_1 := rect 0 8 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_2_2_5 := rect 0 2 2 5
  have r0_5_2_2 := rect 0 5 2 2
  have r0_3_2_5 := rect 0 3 2 5
  have r0_5_2_3 := rect 0 5 2 3
  have r0_3_2_6 := rect 0 3 2 6
  have r0_6_2_3 := rect 0 6 2 3
  have r0_3_2_7 := rect 0 3 2 7
  have r0_7_2_3 := rect 0 7 2 3
  have r0_3_2_8 := rect 0 3 2 8
  have r0_8_2_3 := rect 0 8 2 3
  have r0_6_2_7 := rect 0 6 2 7
  have r0_7_2_6 := rect 0 7 2 6
  have r0_6_2_8 := rect 0 6 2 8
  have r0_8_2_6 := rect 0 8 2 6
  have r0_7_2_8 := rect 0 7 2 8
  have r0_8_2_7 := rect 0 8 2 7
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_0_3_4 := rect 0 0 3 4
  have r0_4_3_0 := rect 0 4 3 0
  have r0_0_3_5 := rect 0 0 3 5
  have r0_5_3_0 := rect 0 5 3 0
  have r0_0_3_6 := rect 0 0 3 6
  have r0_6_3_0 := rect 0 6 3 0
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r0_1_3_3 := rect 0 1 3 3
  have r0_3_3_1 := rect 0 3 3 1
  have r0_1_3_5 := rect 0 1 3 5
  have r0_5_3_1 := rect 0 5 3 1
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r0_2_3_5 := rect 0 2 3 5
  have r0_5_3_2 := rect 0 5 3 2
  have r0_2_3_6 := rect 0 2 3 6
  have r0_6_3_2 := rect 0 6 3 2
  have r0_3_3_5 := rect 0 3 3 5
  have r0_5_3_3 := rect 0 5 3 3
  have r0_3_3_6 := rect 0 3 3 6
  have r0_6_3_3 := rect 0 6 3 3
  have r0_4_3_5 := rect 0 4 3 5
  have r0_5_3_4 := rect 0 5 3 4
  have r0_4_3_6 := rect 0 4 3 6
  have r0_6_3_4 := rect 0 6 3 4
  have r0_5_3_6 := rect 0 5 3 6
  have r0_6_3_5 := rect 0 6 3 5
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_1_2_4 := rect 1 1 2 4
  have r1_4_2_1 := rect 1 4 2 1
  have r1_1_2_6 := rect 1 1 2 6
  have r1_6_2_1 := rect 1 6 2 1
  have r1_1_2_7 := rect 1 1 2 7
  have r1_7_2_1 := rect 1 7 2 1
  have r1_1_2_8 := rect 1 1 2 8
  have r1_8_2_1 := rect 1 8 2 1
  have r1_2_2_4 := rect 1 2 2 4
  have r1_4_2_2 := rect 1 4 2 2
  have r1_2_2_8 := rect 1 2 2 8
  have r1_8_2_2 := rect 1 8 2 2
  have r1_3_2_6 := rect 1 3 2 6
  have r1_6_2_3 := rect 1 6 2 3
  have r1_3_2_7 := rect 1 3 2 7
  have r1_7_2_3 := rect 1 7 2 3
  have r1_3_2_8 := rect 1 3 2 8
  have r1_8_2_3 := rect 1 8 2 3
  have r1_4_2_7 := rect 1 4 2 7
  have r1_7_2_4 := rect 1 7 2 4
  have r1_4_2_8 := rect 1 4 2 8
  have r1_8_2_4 := rect 1 8 2 4
  have r1_6_2_7 := rect 1 6 2 7
  have r1_7_2_6 := rect 1 7 2 6
  have r1_6_2_8 := rect 1 6 2 8
  have r1_8_2_6 := rect 1 8 2 6
  have r1_7_2_8 := rect 1 7 2 8
  have r1_8_2_7 := rect 1 8 2 7
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r1_0_3_4 := rect 1 0 3 4
  have r1_4_3_0 := rect 1 4 3 0
  have r1_0_3_5 := rect 1 0 3 5
  have r1_5_3_0 := rect 1 5 3 0
  have r1_0_3_6 := rect 1 0 3 6
  have r1_6_3_0 := rect 1 6 3 0
  have r1_0_3_7 := rect 1 0 3 7
  have r1_7_3_0 := rect 1 7 3 0
  have r1_2_3_4 := rect 1 2 3 4
  have r1_4_3_2 := rect 1 4 3 2
  have r1_2_3_5 := rect 1 2 3 5
  have r1_5_3_2 := rect 1 5 3 2
  have r1_2_3_6 := rect 1 2 3 6
  have r1_6_3_2 := rect 1 6 3 2
  have r1_2_3_7 := rect 1 2 3 7
  have r1_7_3_2 := rect 1 7 3 2
  have r1_2_3_8 := rect 1 2 3 8
  have r1_8_3_2 := rect 1 8 3 2
  have r1_4_3_5 := rect 1 4 3 5
  have r1_5_3_4 := rect 1 5 3 4
  have r1_4_3_6 := rect 1 4 3 6
  have r1_6_3_4 := rect 1 6 3 4
  have r1_4_3_7 := rect 1 4 3 7
  have r1_7_3_4 := rect 1 7 3 4
  have r1_4_3_8 := rect 1 4 3 8
  have r1_8_3_4 := rect 1 8 3 4
  have r1_5_3_6 := rect 1 5 3 6
  have r1_6_3_5 := rect 1 6 3 5
  have r1_5_3_7 := rect 1 5 3 7
  have r1_7_3_5 := rect 1 7 3 5
  have r1_6_3_7 := rect 1 6 3 7
  have r1_7_3_6 := rect 1 7 3 6
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_0_3_3 := rect 2 0 3 3
  have r2_3_3_0 := rect 2 3 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  have r2_1_3_3 := rect 2 1 3 3
  have r2_3_3_1 := rect 2 3 3 1
  have r2_1_3_5 := rect 2 1 3 5
  have r2_5_3_1 := rect 2 5 3 1
  have r2_2_3_3 := rect 2 2 3 3
  have r2_3_3_2 := rect 2 3 3 2
  have r2_2_3_4 := rect 2 2 3 4
  have r2_4_3_2 := rect 2 4 3 2
  have r2_2_3_5 := rect 2 2 3 5
  have r2_5_3_2 := rect 2 5 3 2
  have r2_2_3_8 := rect 2 2 3 8
  have r2_8_3_2 := rect 2 8 3 2
  have r2_3_3_5 := rect 2 3 3 5
  have r2_5_3_3 := rect 2 5 3 3
  have r2_4_3_8 := rect 2 4 3 8
  have r2_8_3_4 := rect 2 8 3 4
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p28 : Fin 4 → Nat := ![585,669,1237,1244]
private def n28 : Fin 4 → Nat := ![221,661,1180,1236]
private def bits28 : Fin 4 → Fin 4 → BitVec 16 := ![![5192,1368,21833,21593],![4096,16,20481,20497],![8192,8448,257,1],![8192,8464,256,16]]
theorem force28 : Forced ((List.ofFn p28).map board) ((List.ofFn n28).map board) := by
  apply gridClosed p28 n28 bits28 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5192 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1368 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21833 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21593 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20481 (f 1 2)=true := hit 1 2
  have h1_3 : flag 20497 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8448 (f 2 1)=true := hit 2 1
  have h2_2 : flag 257 (f 2 2)=true := hit 2 2
  have h2_3 : flag 1 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8192 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8464 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have h3_3 : flag 16 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r0_1_3_3 := rect 0 1 3 3
  have r0_3_3_1 := rect 0 3 3 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p29 : Fin 4 → Nat := ![585,669,1241,1244]
private def n29 : Fin 4 → Nat := ![221,665,1180,1752]
private def bits29 : Fin 4 → Fin 4 → BitVec 16 := ![![5192,1344,21833,17473],![4096,4,20481,16389],![8200,8448,265,1],![8192,8452,256,4]]
theorem force29 : Forced ((List.ofFn p29).map board) ((List.ofFn n29).map board) := by
  apply gridClosed p29 n29 bits29 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5192 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1344 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21833 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17473 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20481 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16389 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8200 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8448 (f 2 1)=true := hit 2 1
  have h2_2 : flag 265 (f 2 2)=true := hit 2 2
  have h2_3 : flag 1 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8192 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8452 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p30 : Fin 4 → Nat := ![585,669,1244,1689]
private def n30 : Fin 3 → Nat := ![221,665,1752]
private def bits30 : Fin 4 → Fin 3 → BitVec 16 := ![![5192,1344,17473],![4096,4,16389],![8192,8452,4],![12296,8192,1]]
theorem force30 : Forced ((List.ofFn p30).map board) ((List.ofFn n30).map board) := by
  apply gridClosed p30 n30 bits30 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5192 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1344 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17473 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16389 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8452 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12296 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 1 (f 3 2)=true := hit 3 2
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p31 : Fin 4 → Nat := ![585,669,1244,1745]
private def n31 : Fin 4 → Nat := ![221,721,1236,1752]
private def bits31 : Fin 4 → Fin 4 → BitVec 16 := ![![5192,1104,21593,17473],![4096,20,20497,16389],![8192,8212,16,4],![12296,8192,4105,1]]
theorem force31 : Forced ((List.ofFn p31).map board) ((List.ofFn n31).map board) := by
  apply gridClosed p31 n31 bits31 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5192 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1104 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21593 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17473 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 20 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20497 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16389 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8212 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16 (f 2 2)=true := hit 2 2
  have h2_3 : flag 4 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12296 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4105 (f 3 2)=true := hit 3 2
  have h3_3 : flag 1 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p32 : Fin 4 → Nat := ![585,597,653,1241]
private def n32 : Fin 8 → Nat := ![93,205,525,581,649,721,1113,1225]
private def bits32 : Fin 4 → Fin 8 → BitVec 16 := ![![4168,5128,264,24,1280,1104,20544,21504],![4096,5152,288,32,1316,1028,20484,21540],![4672,4096,512,528,4,84,21060,20484],![8712,8232,9000,8760,8480,8208,512,32]]
theorem force32 : Forced ((List.ofFn p32).map board) ((List.ofFn n32).map board) := by
  apply gridClosed p32 n32 bits32 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4168 (f 0 0)=true := hit 0 0
  have h0_1 : flag 5128 (f 0 1)=true := hit 0 1
  have h0_2 : flag 264 (f 0 2)=true := hit 0 2
  have h0_3 : flag 24 (f 0 3)=true := hit 0 3
  have h0_4 : flag 1280 (f 0 4)=true := hit 0 4
  have h0_5 : flag 1104 (f 0 5)=true := hit 0 5
  have h0_6 : flag 20544 (f 0 6)=true := hit 0 6
  have h0_7 : flag 21504 (f 0 7)=true := hit 0 7
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 5152 (f 1 1)=true := hit 1 1
  have h1_2 : flag 288 (f 1 2)=true := hit 1 2
  have h1_3 : flag 32 (f 1 3)=true := hit 1 3
  have h1_4 : flag 1316 (f 1 4)=true := hit 1 4
  have h1_5 : flag 1028 (f 1 5)=true := hit 1 5
  have h1_6 : flag 20484 (f 1 6)=true := hit 1 6
  have h1_7 : flag 21540 (f 1 7)=true := hit 1 7
  have h2_0 : flag 4672 (f 2 0)=true := hit 2 0
  have h2_1 : flag 4096 (f 2 1)=true := hit 2 1
  have h2_2 : flag 512 (f 2 2)=true := hit 2 2
  have h2_3 : flag 528 (f 2 3)=true := hit 2 3
  have h2_4 : flag 4 (f 2 4)=true := hit 2 4
  have h2_5 : flag 84 (f 2 5)=true := hit 2 5
  have h2_6 : flag 21060 (f 2 6)=true := hit 2 6
  have h2_7 : flag 20484 (f 2 7)=true := hit 2 7
  have h3_0 : flag 8712 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8232 (f 3 1)=true := hit 3 1
  have h3_2 : flag 9000 (f 3 2)=true := hit 3 2
  have h3_3 : flag 8760 (f 3 3)=true := hit 3 3
  have h3_4 : flag 8480 (f 3 4)=true := hit 3 4
  have h3_5 : flag 8208 (f 3 5)=true := hit 3 5
  have h3_6 : flag 512 (f 3 6)=true := hit 3 6
  have h3_7 : flag 32 (f 3 7)=true := hit 3 7
  have r0_0_1_1 := rect 0 0 1 1
  have r0_1_1_0 := rect 0 1 1 0
  have r0_0_1_6 := rect 0 0 1 6
  have r0_6_1_0 := rect 0 6 1 0
  have r0_0_1_7 := rect 0 0 1 7
  have r0_7_1_0 := rect 0 7 1 0
  have r0_1_1_4 := rect 0 1 1 4
  have r0_4_1_1 := rect 0 4 1 1
  have r0_1_1_5 := rect 0 1 1 5
  have r0_5_1_1 := rect 0 5 1 1
  have r0_1_1_6 := rect 0 1 1 6
  have r0_6_1_1 := rect 0 6 1 1
  have r0_1_1_7 := rect 0 1 1 7
  have r0_7_1_1 := rect 0 7 1 1
  have r0_2_1_4 := rect 0 2 1 4
  have r0_4_1_2 := rect 0 4 1 2
  have r0_4_1_5 := rect 0 4 1 5
  have r0_5_1_4 := rect 0 5 1 4
  have r0_4_1_7 := rect 0 4 1 7
  have r0_7_1_4 := rect 0 7 1 4
  have r0_5_1_7 := rect 0 5 1 7
  have r0_7_1_5 := rect 0 7 1 5
  have r0_6_1_7 := rect 0 6 1 7
  have r0_7_1_6 := rect 0 7 1 6
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_0_2_5 := rect 0 0 2 5
  have r0_5_2_0 := rect 0 5 2 0
  have r0_0_2_6 := rect 0 0 2 6
  have r0_6_2_0 := rect 0 6 2 0
  have r0_0_2_7 := rect 0 0 2 7
  have r0_7_2_0 := rect 0 7 2 0
  have r0_1_2_6 := rect 0 1 2 6
  have r0_6_2_1 := rect 0 6 2 1
  have r0_1_2_7 := rect 0 1 2 7
  have r0_7_2_1 := rect 0 7 2 1
  have r0_3_2_5 := rect 0 3 2 5
  have r0_5_2_3 := rect 0 5 2 3
  have r0_5_2_6 := rect 0 5 2 6
  have r0_6_2_5 := rect 0 6 2 5
  have r0_6_2_7 := rect 0 6 2 7
  have r0_7_2_6 := rect 0 7 2 6
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r0_1_3_3 := rect 0 1 3 3
  have r0_3_3_1 := rect 0 3 3 1
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r0_2_3_4 := rect 0 2 3 4
  have r0_4_3_2 := rect 0 4 3 2
  have r0_3_3_5 := rect 0 3 3 5
  have r0_5_3_3 := rect 0 5 3 3
  have r1_0_2_1 := rect 1 0 2 1
  have r1_1_2_0 := rect 1 1 2 0
  have r1_0_2_6 := rect 1 0 2 6
  have r1_6_2_0 := rect 1 6 2 0
  have r1_0_2_7 := rect 1 0 2 7
  have r1_7_2_0 := rect 1 7 2 0
  have r1_1_2_6 := rect 1 1 2 6
  have r1_6_2_1 := rect 1 6 2 1
  have r1_1_2_7 := rect 1 1 2 7
  have r1_7_2_1 := rect 1 7 2 1
  have r1_4_2_5 := rect 1 4 2 5
  have r1_5_2_4 := rect 1 5 2 4
  have r1_4_2_6 := rect 1 4 2 6
  have r1_6_2_4 := rect 1 6 2 4
  have r1_4_2_7 := rect 1 4 2 7
  have r1_7_2_4 := rect 1 7 2 4
  have r1_5_2_6 := rect 1 5 2 6
  have r1_6_2_5 := rect 1 6 2 5
  have r1_5_2_7 := rect 1 5 2 7
  have r1_7_2_5 := rect 1 7 2 5
  have r1_6_2_7 := rect 1 6 2 7
  have r1_7_2_6 := rect 1 7 2 6
  have r1_1_3_2 := rect 1 1 3 2
  have r1_2_3_1 := rect 1 2 3 1
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r1_1_3_4 := rect 1 1 3 4
  have r1_4_3_1 := rect 1 4 3 1
  have r1_1_3_7 := rect 1 1 3 7
  have r1_7_3_1 := rect 1 7 3 1
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r1_2_3_4 := rect 1 2 3 4
  have r1_4_3_2 := rect 1 4 3 2
  have r1_2_3_7 := rect 1 2 3 7
  have r1_7_3_2 := rect 1 7 3 2
  have r1_3_3_4 := rect 1 3 3 4
  have r1_4_3_3 := rect 1 4 3 3
  have r1_3_3_7 := rect 1 3 3 7
  have r1_7_3_3 := rect 1 7 3 3
  have r1_4_3_7 := rect 1 4 3 7
  have r1_7_3_4 := rect 1 7 3 4
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_0_3_3 := rect 2 0 3 3
  have r2_3_3_0 := rect 2 3 3 0
  have r2_0_3_6 := rect 2 0 3 6
  have r2_6_3_0 := rect 2 6 3 0
  have r2_2_3_3 := rect 2 2 3 3
  have r2_3_3_2 := rect 2 3 3 2
  have r2_2_3_6 := rect 2 2 3 6
  have r2_6_3_2 := rect 2 6 3 2
  have r2_3_3_5 := rect 2 3 3 5
  have r2_5_3_3 := rect 2 5 3 3
  have r2_3_3_6 := rect 2 3 3 6
  have r2_6_3_3 := rect 2 6 3 3
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p33 : Fin 4 → Nat := ![585,597,1181,1740]
private def n33 : Fin 4 → Nat := ![93,541,581,1165]
private def bits33 : Fin 4 → Fin 4 → BitVec 16 := ![![4168,328,24,21768],![4096,256,32,21792],![8704,8704,8752,32],![12864,9024,8720,4352]]
theorem force33 : Forced ((List.ofFn p33).map board) ((List.ofFn n33).map board) := by
  apply gridClosed p33 n33 bits33 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4168 (f 0 0)=true := hit 0 0
  have h0_1 : flag 328 (f 0 1)=true := hit 0 1
  have h0_2 : flag 24 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21768 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 256 (f 1 1)=true := hit 1 1
  have h1_2 : flag 32 (f 1 2)=true := hit 1 2
  have h1_3 : flag 21792 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8704 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8704 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8752 (f 2 2)=true := hit 2 2
  have h2_3 : flag 32 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12864 (f 3 0)=true := hit 3 0
  have h3_1 : flag 9024 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8720 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4352 (f 3 3)=true := hit 3 3
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_1_3_3 := rect 0 1 3 3
  have r0_3_3_1 := rect 0 3 3 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p34 : Fin 4 → Nat := ![585,604,716,1181]
private def n34 : Fin 3 → Nat := ![588,1165,1565]
private def bits34 : Fin 4 → Fin 3 → BitVec 16 := ![![9,21768,16712],![32,21792,16640],![512,20736,17216],![8737,32,512]]
theorem force34 : Forced ((List.ofFn p34).map board) ((List.ofFn n34).map board) := by
  apply gridClosed p34 n34 bits34 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 9 (f 0 0)=true := hit 0 0
  have h0_1 : flag 21768 (f 0 1)=true := hit 0 1
  have h0_2 : flag 16712 (f 0 2)=true := hit 0 2
  have h1_0 : flag 32 (f 1 0)=true := hit 1 0
  have h1_1 : flag 21792 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16640 (f 1 2)=true := hit 1 2
  have h2_0 : flag 512 (f 2 0)=true := hit 2 0
  have h2_1 : flag 20736 (f 2 1)=true := hit 2 1
  have h2_2 : flag 17216 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8737 (f 3 0)=true := hit 3 0
  have h3_1 : flag 32 (f 3 1)=true := hit 3 1
  have h3_2 : flag 512 (f 3 2)=true := hit 3 2
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_1 := rect 1 0 3 1
  have r1_1_3_0 := rect 1 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p35 : Fin 4 → Nat := ![585,604,1181,1740]
private def n35 : Fin 4 → Nat := ![93,541,588,1165]
private def bits35 : Fin 4 → Fin 4 → BitVec 16 := ![![4168,328,9,21768],![4096,256,32,21792],![8704,8704,8737,32],![12864,9024,8704,4352]]
theorem force35 : Forced ((List.ofFn p35).map board) ((List.ofFn n35).map board) := by
  apply gridClosed p35 n35 bits35 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4168 (f 0 0)=true := hit 0 0
  have h0_1 : flag 328 (f 0 1)=true := hit 0 1
  have h0_2 : flag 9 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21768 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 256 (f 1 1)=true := hit 1 1
  have h1_2 : flag 32 (f 1 2)=true := hit 1 2
  have h1_3 : flag 21792 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8704 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8704 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8737 (f 2 2)=true := hit 2 2
  have h2_3 : flag 32 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12864 (f 3 0)=true := hit 3 0
  have h3_1 : flag 9024 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8704 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4352 (f 3 3)=true := hit 3 3
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_1_3_3 := rect 0 1 3 3
  have r0_3_3_1 := rect 0 3 3 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p36 : Fin 4 → Nat := ![585,604,1229,1745]
private def n36 : Fin 4 → Nat := ![93,588,600,1225]
private def bits36 : Fin 4 → Fin 4 → BitVec 16 := ![![4168,9,65,21504],![4096,32,4,21540],![8768,8705,8773,4],![12808,8745,8705,4128]]
theorem force36 : Forced ((List.ofFn p36).map board) ((List.ofFn n36).map board) := by
  apply gridClosed p36 n36 bits36 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4168 (f 0 0)=true := hit 0 0
  have h0_1 : flag 9 (f 0 1)=true := hit 0 1
  have h0_2 : flag 65 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21504 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 32 (f 1 1)=true := hit 1 1
  have h1_2 : flag 4 (f 1 2)=true := hit 1 2
  have h1_3 : flag 21540 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8768 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8705 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8773 (f 2 2)=true := hit 2 2
  have h2_3 : flag 4 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12808 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8745 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8705 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4128 (f 3 3)=true := hit 3 3
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p37 : Fin 4 → Nat := ![585,669,1117,1745]
private def n37 : Fin 4 → Nat := ![221,541,665,1113]
private def bits37 : Fin 4 → Fin 4 → BitVec 16 := ![![5192,328,1344,20544],![4096,512,4,20996],![9216,8448,9476,4],![12296,8968,8448,4608]]
theorem force37 : Forced ((List.ofFn p37).map board) ((List.ofFn n37).map board) := by
  apply gridClosed p37 n37 bits37 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5192 (f 0 0)=true := hit 0 0
  have h0_1 : flag 328 (f 0 1)=true := hit 0 1
  have h0_2 : flag 1344 (f 0 2)=true := hit 0 2
  have h0_3 : flag 20544 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 512 (f 1 1)=true := hit 1 1
  have h1_2 : flag 4 (f 1 2)=true := hit 1 2
  have h1_3 : flag 20996 (f 1 3)=true := hit 1 3
  have h2_0 : flag 9216 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8448 (f 2 1)=true := hit 2 1
  have h2_2 : flag 9476 (f 2 2)=true := hit 2 2
  have h2_3 : flag 4 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12296 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8968 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8448 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4608 (f 3 3)=true := hit 3 3
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p38 : Fin 4 → Nat := ![585,669,1244,1685]
private def n38 : Fin 3 → Nat := ![221,661,1236]
private def bits38 : Fin 4 → Fin 3 → BitVec 16 := ![![5192,1368,21593],![4096,16,20497],![8192,8464,16],![12288,8192,4097]]
theorem force38 : Forced ((List.ofFn p38).map board) ((List.ofFn n38).map board) := by
  apply gridClosed p38 n38 bits38 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5192 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1368 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21593 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20497 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8464 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12288 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4097 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p39 : Fin 4 → Nat := ![585,1244,1692,1748]
private def n39 : Fin 3 → Nat := ![1180,1236,1684]
private def bits39 : Fin 4 → Fin 3 → BitVec 16 := ![![21833,21593,17753],![256,16,272],![4096,4112,16],![4352,4096,256]]
theorem force39 : Forced ((List.ofFn p39).map board) ((List.ofFn n39).map board) := by
  apply gridClosed p39 n39 bits39 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 21833 (f 0 0)=true := hit 0 0
  have h0_1 : flag 21593 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17753 (f 0 2)=true := hit 0 2
  have h1_0 : flag 256 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 272 (f 1 2)=true := hit 1 2
  have h2_0 : flag 4096 (f 2 0)=true := hit 2 0
  have h2_1 : flag 4112 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16 (f 2 2)=true := hit 2 2
  have h3_0 : flag 4352 (f 3 0)=true := hit 3 0
  have h3_1 : flag 4096 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p40 : Fin 4 → Nat := ![585,604,716,1241]
private def n40 : Fin 3 → Nat := ![588,1113,1225]
private def bits40 : Fin 4 → Fin 3 → BitVec 16 := ![![9,20544,21504],![32,20484,21540],![512,21060,20484],![8745,512,32]]
theorem force40 : Forced ((List.ofFn p40).map board) ((List.ofFn n40).map board) := by
  apply gridClosed p40 n40 bits40 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 9 (f 0 0)=true := hit 0 0
  have h0_1 : flag 20544 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21504 (f 0 2)=true := hit 0 2
  have h1_0 : flag 32 (f 1 0)=true := hit 1 0
  have h1_1 : flag 20484 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21540 (f 1 2)=true := hit 1 2
  have h2_0 : flag 512 (f 2 0)=true := hit 2 0
  have h2_1 : flag 21060 (f 2 1)=true := hit 2 1
  have h2_2 : flag 20484 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8745 (f 3 0)=true := hit 3 0
  have h3_1 : flag 512 (f 3 1)=true := hit 3 1
  have h3_2 : flag 32 (f 3 2)=true := hit 3 2
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p41 : Fin 4 → Nat := ![585,604,716,1685]
private def n41 : Fin 3 → Nat := ![588,1565,1733]
private def bits41 : Fin 4 → Fin 3 → BitVec 16 := ![![9,16712,17432],![32,16640,17456],![512,17216,16400],![8737,512,32]]
theorem force41 : Forced ((List.ofFn p41).map board) ((List.ofFn n41).map board) := by
  apply gridClosed p41 n41 bits41 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 9 (f 0 0)=true := hit 0 0
  have h0_1 : flag 16712 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17432 (f 0 2)=true := hit 0 2
  have h1_0 : flag 32 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16640 (f 1 1)=true := hit 1 1
  have h1_2 : flag 17456 (f 1 2)=true := hit 1 2
  have h2_0 : flag 512 (f 2 0)=true := hit 2 0
  have h2_1 : flag 17216 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16400 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8737 (f 3 0)=true := hit 3 0
  have h3_1 : flag 512 (f 3 1)=true := hit 3 1
  have h3_2 : flag 32 (f 3 2)=true := hit 3 2
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p42 : Fin 5 → Nat := ![585,597,668,1181,1244]
private def n42 : Fin 8 → Nat := ![220,541,581,593,649,661,1097,1180]
private def bits42 : Fin 5 → Fin 8 → BitVec 16 := ![![5193,328,24,80,1280,1368,20480,21833],![5121,256,32,4,1316,1280,20516,21761],![4096,512,560,532,36,16,21028,20480],![8193,8704,8752,8724,8228,8208,548,1],![8192,8960,8752,8724,8484,8464,548,256]]
theorem force42 : Forced ((List.ofFn p42).map board) ((List.ofFn n42).map board) := by
  apply gridClosed p42 n42 bits42 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5193 (f 0 0)=true := hit 0 0
  have h0_1 : flag 328 (f 0 1)=true := hit 0 1
  have h0_2 : flag 24 (f 0 2)=true := hit 0 2
  have h0_3 : flag 80 (f 0 3)=true := hit 0 3
  have h0_4 : flag 1280 (f 0 4)=true := hit 0 4
  have h0_5 : flag 1368 (f 0 5)=true := hit 0 5
  have h0_6 : flag 20480 (f 0 6)=true := hit 0 6
  have h0_7 : flag 21833 (f 0 7)=true := hit 0 7
  have h1_0 : flag 5121 (f 1 0)=true := hit 1 0
  have h1_1 : flag 256 (f 1 1)=true := hit 1 1
  have h1_2 : flag 32 (f 1 2)=true := hit 1 2
  have h1_3 : flag 4 (f 1 3)=true := hit 1 3
  have h1_4 : flag 1316 (f 1 4)=true := hit 1 4
  have h1_5 : flag 1280 (f 1 5)=true := hit 1 5
  have h1_6 : flag 20516 (f 1 6)=true := hit 1 6
  have h1_7 : flag 21761 (f 1 7)=true := hit 1 7
  have h2_0 : flag 4096 (f 2 0)=true := hit 2 0
  have h2_1 : flag 512 (f 2 1)=true := hit 2 1
  have h2_2 : flag 560 (f 2 2)=true := hit 2 2
  have h2_3 : flag 532 (f 2 3)=true := hit 2 3
  have h2_4 : flag 36 (f 2 4)=true := hit 2 4
  have h2_5 : flag 16 (f 2 5)=true := hit 2 5
  have h2_6 : flag 21028 (f 2 6)=true := hit 2 6
  have h2_7 : flag 20480 (f 2 7)=true := hit 2 7
  have h3_0 : flag 8193 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8704 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8752 (f 3 2)=true := hit 3 2
  have h3_3 : flag 8724 (f 3 3)=true := hit 3 3
  have h3_4 : flag 8228 (f 3 4)=true := hit 3 4
  have h3_5 : flag 8208 (f 3 5)=true := hit 3 5
  have h3_6 : flag 548 (f 3 6)=true := hit 3 6
  have h3_7 : flag 1 (f 3 7)=true := hit 3 7
  have h4_0 : flag 8192 (f 4 0)=true := hit 4 0
  have h4_1 : flag 8960 (f 4 1)=true := hit 4 1
  have h4_2 : flag 8752 (f 4 2)=true := hit 4 2
  have h4_3 : flag 8724 (f 4 3)=true := hit 4 3
  have h4_4 : flag 8484 (f 4 4)=true := hit 4 4
  have h4_5 : flag 8464 (f 4 5)=true := hit 4 5
  have h4_6 : flag 548 (f 4 6)=true := hit 4 6
  have h4_7 : flag 256 (f 4 7)=true := hit 4 7
  have r0_0_1_4 := rect 0 0 1 4
  have r0_4_1_0 := rect 0 4 1 0
  have r0_0_1_5 := rect 0 0 1 5
  have r0_5_1_0 := rect 0 5 1 0
  have r0_0_1_6 := rect 0 0 1 6
  have r0_6_1_0 := rect 0 6 1 0
  have r0_0_1_7 := rect 0 0 1 7
  have r0_7_1_0 := rect 0 7 1 0
  have r0_1_1_4 := rect 0 1 1 4
  have r0_4_1_1 := rect 0 4 1 1
  have r0_1_1_5 := rect 0 1 1 5
  have r0_5_1_1 := rect 0 5 1 1
  have r0_1_1_7 := rect 0 1 1 7
  have r0_7_1_1 := rect 0 7 1 1
  have r0_4_1_5 := rect 0 4 1 5
  have r0_5_1_4 := rect 0 5 1 4
  have r0_4_1_7 := rect 0 4 1 7
  have r0_7_1_4 := rect 0 7 1 4
  have r0_5_1_7 := rect 0 5 1 7
  have r0_7_1_5 := rect 0 7 1 5
  have r0_6_1_7 := rect 0 6 1 7
  have r0_7_1_6 := rect 0 7 1 6
  have r0_0_2_6 := rect 0 0 2 6
  have r0_6_2_0 := rect 0 6 2 0
  have r0_0_2_7 := rect 0 0 2 7
  have r0_7_2_0 := rect 0 7 2 0
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_2_2_5 := rect 0 2 2 5
  have r0_5_2_2 := rect 0 5 2 2
  have r0_3_2_5 := rect 0 3 2 5
  have r0_5_2_3 := rect 0 5 2 3
  have r0_6_2_7 := rect 0 6 2 7
  have r0_7_2_6 := rect 0 7 2 6
  have r0_0_3_7 := rect 0 0 3 7
  have r0_7_3_0 := rect 0 7 3 0
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r0_2_3_5 := rect 0 2 3 5
  have r0_5_3_2 := rect 0 5 3 2
  have r0_3_3_5 := rect 0 3 3 5
  have r0_5_3_3 := rect 0 5 3 3
  have r0_1_4_4 := rect 0 1 4 4
  have r0_4_4_1 := rect 0 4 4 1
  have r0_1_4_5 := rect 0 1 4 5
  have r0_5_4_1 := rect 0 5 4 1
  have r0_1_4_7 := rect 0 1 4 7
  have r0_7_4_1 := rect 0 7 4 1
  have r0_2_4_3 := rect 0 2 4 3
  have r0_3_4_2 := rect 0 3 4 2
  have r0_2_4_5 := rect 0 2 4 5
  have r0_5_4_2 := rect 0 5 4 2
  have r0_3_4_5 := rect 0 3 4 5
  have r0_5_4_3 := rect 0 5 4 3
  have r0_4_4_5 := rect 0 4 4 5
  have r0_5_4_4 := rect 0 5 4 4
  have r0_4_4_7 := rect 0 4 4 7
  have r0_7_4_4 := rect 0 7 4 4
  have r0_5_4_7 := rect 0 5 4 7
  have r0_7_4_5 := rect 0 7 4 5
  have r1_0_2_6 := rect 1 0 2 6
  have r1_6_2_0 := rect 1 6 2 0
  have r1_0_2_7 := rect 1 0 2 7
  have r1_7_2_0 := rect 1 7 2 0
  have r1_2_2_4 := rect 1 2 2 4
  have r1_4_2_2 := rect 1 4 2 2
  have r1_2_2_6 := rect 1 2 2 6
  have r1_6_2_2 := rect 1 6 2 2
  have r1_3_2_4 := rect 1 3 2 4
  have r1_4_2_3 := rect 1 4 2 3
  have r1_3_2_6 := rect 1 3 2 6
  have r1_6_2_3 := rect 1 6 2 3
  have r1_4_2_6 := rect 1 4 2 6
  have r1_6_2_4 := rect 1 6 2 4
  have r1_6_2_7 := rect 1 6 2 7
  have r1_7_2_6 := rect 1 7 2 6
  have r1_0_3_7 := rect 1 0 3 7
  have r1_7_3_0 := rect 1 7 3 0
  have r1_2_3_4 := rect 1 2 3 4
  have r1_4_3_2 := rect 1 4 3 2
  have r1_2_3_6 := rect 1 2 3 6
  have r1_6_3_2 := rect 1 6 3 2
  have r1_3_3_4 := rect 1 3 3 4
  have r1_4_3_3 := rect 1 4 3 3
  have r1_3_3_6 := rect 1 3 3 6
  have r1_6_3_3 := rect 1 6 3 3
  have r1_4_3_6 := rect 1 4 3 6
  have r1_6_3_4 := rect 1 6 3 4
  have r1_1_4_4 := rect 1 1 4 4
  have r1_4_4_1 := rect 1 4 4 1
  have r1_1_4_5 := rect 1 1 4 5
  have r1_5_4_1 := rect 1 5 4 1
  have r1_1_4_7 := rect 1 1 4 7
  have r1_7_4_1 := rect 1 7 4 1
  have r1_2_4_4 := rect 1 2 4 4
  have r1_4_4_2 := rect 1 4 4 2
  have r1_2_4_6 := rect 1 2 4 6
  have r1_6_4_2 := rect 1 6 4 2
  have r1_3_4_4 := rect 1 3 4 4
  have r1_4_4_3 := rect 1 4 4 3
  have r1_3_4_6 := rect 1 3 4 6
  have r1_6_4_3 := rect 1 6 4 3
  have r1_4_4_5 := rect 1 4 4 5
  have r1_5_4_4 := rect 1 5 4 4
  have r1_4_4_6 := rect 1 4 4 6
  have r1_6_4_4 := rect 1 6 4 4
  have r1_4_4_7 := rect 1 4 4 7
  have r1_7_4_4 := rect 1 7 4 4
  have r1_5_4_7 := rect 1 5 4 7
  have r1_7_4_5 := rect 1 7 4 5
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  have r2_1_3_3 := rect 2 1 3 3
  have r2_3_3_1 := rect 2 3 3 1
  have r2_1_3_6 := rect 2 1 3 6
  have r2_6_3_1 := rect 2 6 3 1
  have r2_2_3_3 := rect 2 2 3 3
  have r2_3_3_2 := rect 2 3 3 2
  have r2_2_3_4 := rect 2 2 3 4
  have r2_4_3_2 := rect 2 4 3 2
  have r2_2_3_5 := rect 2 2 3 5
  have r2_5_3_2 := rect 2 5 3 2
  have r2_2_3_6 := rect 2 2 3 6
  have r2_6_3_2 := rect 2 6 3 2
  have r2_3_3_4 := rect 2 3 3 4
  have r2_4_3_3 := rect 2 4 3 3
  have r2_3_3_5 := rect 2 3 3 5
  have r2_5_3_3 := rect 2 5 3 3
  have r2_3_3_6 := rect 2 3 3 6
  have r2_6_3_3 := rect 2 6 3 3
  have r2_4_3_6 := rect 2 4 3 6
  have r2_6_3_4 := rect 2 6 3 4
  have r2_1_4_2 := rect 2 1 4 2
  have r2_2_4_1 := rect 2 2 4 1
  have r2_1_4_3 := rect 2 1 4 3
  have r2_3_4_1 := rect 2 3 4 1
  have r2_1_4_6 := rect 2 1 4 6
  have r2_6_4_1 := rect 2 6 4 1
  have r2_2_4_3 := rect 2 2 4 3
  have r2_3_4_2 := rect 2 3 4 2
  have r2_2_4_4 := rect 2 2 4 4
  have r2_4_4_2 := rect 2 4 4 2
  have r2_2_4_5 := rect 2 2 4 5
  have r2_5_4_2 := rect 2 5 4 2
  have r2_2_4_6 := rect 2 2 4 6
  have r2_6_4_2 := rect 2 6 4 2
  have r2_3_4_4 := rect 2 3 4 4
  have r2_4_4_3 := rect 2 4 4 3
  have r2_3_4_5 := rect 2 3 4 5
  have r2_5_4_3 := rect 2 5 4 3
  have r2_3_4_6 := rect 2 3 4 6
  have r2_6_4_3 := rect 2 6 4 3
  have r2_4_4_6 := rect 2 4 4 6
  have r2_6_4_4 := rect 2 6 4 4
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
  have r3_2_4_3 := rect 3 2 4 3
  have r3_3_4_2 := rect 3 3 4 2
  have r3_2_4_4 := rect 3 2 4 4
  have r3_4_4_2 := rect 3 4 4 2
  have r3_2_4_5 := rect 3 2 4 5
  have r3_5_4_2 := rect 3 5 4 2
  have r3_2_4_6 := rect 3 2 4 6
  have r3_6_4_2 := rect 3 6 4 2
  have r3_3_4_4 := rect 3 3 4 4
  have r3_4_4_3 := rect 3 4 4 3
  have r3_3_4_5 := rect 3 3 4 5
  have r3_5_4_3 := rect 3 5 4 3
  have r3_3_4_6 := rect 3 3 4 6
  have r3_6_4_3 := rect 3 6 4 3
  have r3_4_4_5 := rect 3 4 4 5
  have r3_5_4_4 := rect 3 5 4 4
  have r3_4_4_6 := rect 3 4 4 6
  have r3_6_4_4 := rect 3 6 4 4
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p43 : Fin 5 → Nat := ![585,604,668,1181,1244]
private def n43 : Fin 10 → Nat := ![77,221,541,588,600,665,712,1180,1545,1608]
private def bits43 : Fin 5 → Fin 10 → BitVec 16 := ![![4104,5192,328,9,65,1344,1025,21833,16640,16385],![4128,5120,256,32,4,1284,1060,21760,16676,16420],![4640,4096,512,544,516,4,36,20480,16932,16932],![8736,8192,8704,8737,8709,8196,8229,1,548,549],![8736,8192,8960,8736,8708,8452,8228,256,804,548]]
theorem force43 : Forced ((List.ofFn p43).map board) ((List.ofFn n43).map board) := by
  apply gridClosed p43 n43 bits43 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 4104 (f 0 0)=true := hit 0 0
  have h0_1 : flag 5192 (f 0 1)=true := hit 0 1
  have h0_2 : flag 328 (f 0 2)=true := hit 0 2
  have h0_3 : flag 9 (f 0 3)=true := hit 0 3
  have h0_4 : flag 65 (f 0 4)=true := hit 0 4
  have h0_5 : flag 1344 (f 0 5)=true := hit 0 5
  have h0_6 : flag 1025 (f 0 6)=true := hit 0 6
  have h0_7 : flag 21833 (f 0 7)=true := hit 0 7
  have h0_8 : flag 16640 (f 0 8)=true := hit 0 8
  have h0_9 : flag 16385 (f 0 9)=true := hit 0 9
  have h1_0 : flag 4128 (f 1 0)=true := hit 1 0
  have h1_1 : flag 5120 (f 1 1)=true := hit 1 1
  have h1_2 : flag 256 (f 1 2)=true := hit 1 2
  have h1_3 : flag 32 (f 1 3)=true := hit 1 3
  have h1_4 : flag 4 (f 1 4)=true := hit 1 4
  have h1_5 : flag 1284 (f 1 5)=true := hit 1 5
  have h1_6 : flag 1060 (f 1 6)=true := hit 1 6
  have h1_7 : flag 21760 (f 1 7)=true := hit 1 7
  have h1_8 : flag 16676 (f 1 8)=true := hit 1 8
  have h1_9 : flag 16420 (f 1 9)=true := hit 1 9
  have h2_0 : flag 4640 (f 2 0)=true := hit 2 0
  have h2_1 : flag 4096 (f 2 1)=true := hit 2 1
  have h2_2 : flag 512 (f 2 2)=true := hit 2 2
  have h2_3 : flag 544 (f 2 3)=true := hit 2 3
  have h2_4 : flag 516 (f 2 4)=true := hit 2 4
  have h2_5 : flag 4 (f 2 5)=true := hit 2 5
  have h2_6 : flag 36 (f 2 6)=true := hit 2 6
  have h2_7 : flag 20480 (f 2 7)=true := hit 2 7
  have h2_8 : flag 16932 (f 2 8)=true := hit 2 8
  have h2_9 : flag 16932 (f 2 9)=true := hit 2 9
  have h3_0 : flag 8736 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8704 (f 3 2)=true := hit 3 2
  have h3_3 : flag 8737 (f 3 3)=true := hit 3 3
  have h3_4 : flag 8709 (f 3 4)=true := hit 3 4
  have h3_5 : flag 8196 (f 3 5)=true := hit 3 5
  have h3_6 : flag 8229 (f 3 6)=true := hit 3 6
  have h3_7 : flag 1 (f 3 7)=true := hit 3 7
  have h3_8 : flag 548 (f 3 8)=true := hit 3 8
  have h3_9 : flag 549 (f 3 9)=true := hit 3 9
  have h4_0 : flag 8736 (f 4 0)=true := hit 4 0
  have h4_1 : flag 8192 (f 4 1)=true := hit 4 1
  have h4_2 : flag 8960 (f 4 2)=true := hit 4 2
  have h4_3 : flag 8736 (f 4 3)=true := hit 4 3
  have h4_4 : flag 8708 (f 4 4)=true := hit 4 4
  have h4_5 : flag 8452 (f 4 5)=true := hit 4 5
  have h4_6 : flag 8228 (f 4 6)=true := hit 4 6
  have h4_7 : flag 256 (f 4 7)=true := hit 4 7
  have h4_8 : flag 804 (f 4 8)=true := hit 4 8
  have h4_9 : flag 548 (f 4 9)=true := hit 4 9
  have r0_0_1_1 := rect 0 0 1 1
  have r0_1_1_0 := rect 0 1 1 0
  have r0_0_1_7 := rect 0 0 1 7
  have r0_7_1_0 := rect 0 7 1 0
  have r0_1_1_5 := rect 0 1 1 5
  have r0_5_1_1 := rect 0 5 1 1
  have r0_1_1_6 := rect 0 1 1 6
  have r0_6_1_1 := rect 0 6 1 1
  have r0_1_1_7 := rect 0 1 1 7
  have r0_7_1_1 := rect 0 7 1 1
  have r0_2_1_5 := rect 0 2 1 5
  have r0_5_1_2 := rect 0 5 1 2
  have r0_2_1_7 := rect 0 2 1 7
  have r0_7_1_2 := rect 0 7 1 2
  have r0_2_1_8 := rect 0 2 1 8
  have r0_8_1_2 := rect 0 8 1 2
  have r0_5_1_6 := rect 0 5 1 6
  have r0_6_1_5 := rect 0 6 1 5
  have r0_5_1_7 := rect 0 5 1 7
  have r0_7_1_5 := rect 0 7 1 5
  have r0_5_1_8 := rect 0 5 1 8
  have r0_8_1_5 := rect 0 8 1 5
  have r0_6_1_7 := rect 0 6 1 7
  have r0_7_1_6 := rect 0 7 1 6
  have r0_7_1_8 := rect 0 7 1 8
  have r0_8_1_7 := rect 0 8 1 7
  have r0_7_1_9 := rect 0 7 1 9
  have r0_9_1_7 := rect 0 9 1 7
  have r0_8_1_9 := rect 0 8 1 9
  have r0_9_1_8 := rect 0 9 1 8
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_0_2_7 := rect 0 0 2 7
  have r0_7_2_0 := rect 0 7 2 0
  have r0_1_2_7 := rect 0 1 2 7
  have r0_7_2_1 := rect 0 7 2 1
  have r0_7_2_8 := rect 0 7 2 8
  have r0_8_2_7 := rect 0 8 2 7
  have r0_7_2_9 := rect 0 7 2 9
  have r0_9_2_7 := rect 0 9 2 7
  have r0_8_2_9 := rect 0 8 2 9
  have r0_9_2_8 := rect 0 9 2 8
  have r0_3_3_4 := rect 0 3 3 4
  have r0_4_3_3 := rect 0 4 3 3
  have r0_3_3_6 := rect 0 3 3 6
  have r0_6_3_3 := rect 0 6 3 3
  have r0_3_3_7 := rect 0 3 3 7
  have r0_7_3_3 := rect 0 7 3 3
  have r0_3_3_9 := rect 0 3 3 9
  have r0_9_3_3 := rect 0 9 3 3
  have r0_4_3_6 := rect 0 4 3 6
  have r0_6_3_4 := rect 0 6 3 4
  have r0_4_3_7 := rect 0 4 3 7
  have r0_7_3_4 := rect 0 7 3 4
  have r0_4_3_9 := rect 0 4 3 9
  have r0_9_3_4 := rect 0 9 3 4
  have r0_6_3_7 := rect 0 6 3 7
  have r0_7_3_6 := rect 0 7 3 6
  have r0_6_3_9 := rect 0 6 3 9
  have r0_9_3_6 := rect 0 9 3 6
  have r0_7_3_9 := rect 0 7 3 9
  have r0_9_3_7 := rect 0 9 3 7
  have r0_2_4_5 := rect 0 2 4 5
  have r0_5_4_2 := rect 0 5 4 2
  have r0_2_4_7 := rect 0 2 4 7
  have r0_7_4_2 := rect 0 7 4 2
  have r0_2_4_8 := rect 0 2 4 8
  have r0_8_4_2 := rect 0 8 4 2
  have r0_5_4_7 := rect 0 5 4 7
  have r0_7_4_5 := rect 0 7 4 5
  have r0_5_4_8 := rect 0 5 4 8
  have r0_8_4_5 := rect 0 8 4 5
  have r0_7_4_8 := rect 0 7 4 8
  have r0_8_4_7 := rect 0 8 4 7
  have r1_0_2_1 := rect 1 0 2 1
  have r1_1_2_0 := rect 1 1 2 0
  have r1_0_2_3 := rect 1 0 2 3
  have r1_3_2_0 := rect 1 3 2 0
  have r1_0_2_6 := rect 1 0 2 6
  have r1_6_2_0 := rect 1 6 2 0
  have r1_0_2_7 := rect 1 0 2 7
  have r1_7_2_0 := rect 1 7 2 0
  have r1_0_2_8 := rect 1 0 2 8
  have r1_8_2_0 := rect 1 8 2 0
  have r1_0_2_9 := rect 1 0 2 9
  have r1_9_2_0 := rect 1 9 2 0
  have r1_1_2_7 := rect 1 1 2 7
  have r1_7_2_1 := rect 1 7 2 1
  have r1_3_2_6 := rect 1 3 2 6
  have r1_6_2_3 := rect 1 6 2 3
  have r1_3_2_8 := rect 1 3 2 8
  have r1_8_2_3 := rect 1 8 2 3
  have r1_3_2_9 := rect 1 3 2 9
  have r1_9_2_3 := rect 1 9 2 3
  have r1_4_2_5 := rect 1 4 2 5
  have r1_5_2_4 := rect 1 5 2 4
  have r1_4_2_6 := rect 1 4 2 6
  have r1_6_2_4 := rect 1 6 2 4
  have r1_4_2_8 := rect 1 4 2 8
  have r1_8_2_4 := rect 1 8 2 4
  have r1_4_2_9 := rect 1 4 2 9
  have r1_9_2_4 := rect 1 9 2 4
  have r1_5_2_6 := rect 1 5 2 6
  have r1_6_2_5 := rect 1 6 2 5
  have r1_5_2_8 := rect 1 5 2 8
  have r1_8_2_5 := rect 1 8 2 5
  have r1_5_2_9 := rect 1 5 2 9
  have r1_9_2_5 := rect 1 9 2 5
  have r1_6_2_8 := rect 1 6 2 8
  have r1_8_2_6 := rect 1 8 2 6
  have r1_6_2_9 := rect 1 6 2 9
  have r1_9_2_6 := rect 1 9 2 6
  have r1_7_2_8 := rect 1 7 2 8
  have r1_8_2_7 := rect 1 8 2 7
  have r1_7_2_9 := rect 1 7 2 9
  have r1_9_2_7 := rect 1 9 2 7
  have r1_8_2_9 := rect 1 8 2 9
  have r1_9_2_8 := rect 1 9 2 8
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r1_0_3_6 := rect 1 0 3 6
  have r1_6_3_0 := rect 1 6 3 0
  have r1_0_3_8 := rect 1 0 3 8
  have r1_8_3_0 := rect 1 8 3 0
  have r1_0_3_9 := rect 1 0 3 9
  have r1_9_3_0 := rect 1 9 3 0
  have r1_3_3_6 := rect 1 3 3 6
  have r1_6_3_3 := rect 1 6 3 3
  have r1_3_3_8 := rect 1 3 3 8
  have r1_8_3_3 := rect 1 8 3 3
  have r1_3_3_9 := rect 1 3 3 9
  have r1_9_3_3 := rect 1 9 3 3
  have r1_4_3_5 := rect 1 4 3 5
  have r1_5_3_4 := rect 1 5 3 4
  have r1_4_3_6 := rect 1 4 3 6
  have r1_6_3_4 := rect 1 6 3 4
  have r1_4_3_8 := rect 1 4 3 8
  have r1_8_3_4 := rect 1 8 3 4
  have r1_4_3_9 := rect 1 4 3 9
  have r1_9_3_4 := rect 1 9 3 4
  have r1_5_3_6 := rect 1 5 3 6
  have r1_6_3_5 := rect 1 6 3 5
  have r1_5_3_8 := rect 1 5 3 8
  have r1_8_3_5 := rect 1 8 3 5
  have r1_5_3_9 := rect 1 5 3 9
  have r1_9_3_5 := rect 1 9 3 5
  have r1_6_3_8 := rect 1 6 3 8
  have r1_8_3_6 := rect 1 8 3 6
  have r1_6_3_9 := rect 1 6 3 9
  have r1_9_3_6 := rect 1 9 3 6
  have r1_8_3_9 := rect 1 8 3 9
  have r1_9_3_8 := rect 1 9 3 8
  have r1_0_4_3 := rect 1 0 4 3
  have r1_3_4_0 := rect 1 3 4 0
  have r1_0_4_6 := rect 1 0 4 6
  have r1_6_4_0 := rect 1 6 4 0
  have r1_0_4_8 := rect 1 0 4 8
  have r1_8_4_0 := rect 1 8 4 0
  have r1_0_4_9 := rect 1 0 4 9
  have r1_9_4_0 := rect 1 9 4 0
  have r1_2_4_5 := rect 1 2 4 5
  have r1_5_4_2 := rect 1 5 4 2
  have r1_2_4_7 := rect 1 2 4 7
  have r1_7_4_2 := rect 1 7 4 2
  have r1_2_4_8 := rect 1 2 4 8
  have r1_8_4_2 := rect 1 8 4 2
  have r1_3_4_6 := rect 1 3 4 6
  have r1_6_4_3 := rect 1 6 4 3
  have r1_3_4_8 := rect 1 3 4 8
  have r1_8_4_3 := rect 1 8 4 3
  have r1_3_4_9 := rect 1 3 4 9
  have r1_9_4_3 := rect 1 9 4 3
  have r1_4_4_5 := rect 1 4 4 5
  have r1_5_4_4 := rect 1 5 4 4
  have r1_4_4_6 := rect 1 4 4 6
  have r1_6_4_4 := rect 1 6 4 4
  have r1_4_4_8 := rect 1 4 4 8
  have r1_8_4_4 := rect 1 8 4 4
  have r1_4_4_9 := rect 1 4 4 9
  have r1_9_4_4 := rect 1 9 4 4
  have r1_5_4_6 := rect 1 5 4 6
  have r1_6_4_5 := rect 1 6 4 5
  have r1_5_4_7 := rect 1 5 4 7
  have r1_7_4_5 := rect 1 7 4 5
  have r1_5_4_8 := rect 1 5 4 8
  have r1_8_4_5 := rect 1 8 4 5
  have r1_5_4_9 := rect 1 5 4 9
  have r1_9_4_5 := rect 1 9 4 5
  have r1_6_4_8 := rect 1 6 4 8
  have r1_8_4_6 := rect 1 8 4 6
  have r1_6_4_9 := rect 1 6 4 9
  have r1_9_4_6 := rect 1 9 4 6
  have r1_7_4_8 := rect 1 7 4 8
  have r1_8_4_7 := rect 1 8 4 7
  have r1_8_4_9 := rect 1 8 4 9
  have r1_9_4_8 := rect 1 9 4 8
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_0_3_3 := rect 2 0 3 3
  have r2_3_3_0 := rect 2 3 3 0
  have r2_0_3_4 := rect 2 0 3 4
  have r2_4_3_0 := rect 2 4 3 0
  have r2_0_3_6 := rect 2 0 3 6
  have r2_6_3_0 := rect 2 6 3 0
  have r2_0_3_8 := rect 2 0 3 8
  have r2_8_3_0 := rect 2 8 3 0
  have r2_0_3_9 := rect 2 0 3 9
  have r2_9_3_0 := rect 2 9 3 0
  have r2_2_3_3 := rect 2 2 3 3
  have r2_3_3_2 := rect 2 3 3 2
  have r2_2_3_4 := rect 2 2 3 4
  have r2_4_3_2 := rect 2 4 3 2
  have r2_2_3_8 := rect 2 2 3 8
  have r2_8_3_2 := rect 2 8 3 2
  have r2_2_3_9 := rect 2 2 3 9
  have r2_9_3_2 := rect 2 9 3 2
  have r2_3_3_4 := rect 2 3 3 4
  have r2_4_3_3 := rect 2 4 3 3
  have r2_3_3_6 := rect 2 3 3 6
  have r2_6_3_3 := rect 2 6 3 3
  have r2_3_3_8 := rect 2 3 3 8
  have r2_8_3_3 := rect 2 8 3 3
  have r2_3_3_9 := rect 2 3 3 9
  have r2_9_3_3 := rect 2 9 3 3
  have r2_4_3_5 := rect 2 4 3 5
  have r2_5_3_4 := rect 2 5 3 4
  have r2_4_3_6 := rect 2 4 3 6
  have r2_6_3_4 := rect 2 6 3 4
  have r2_4_3_8 := rect 2 4 3 8
  have r2_8_3_4 := rect 2 8 3 4
  have r2_4_3_9 := rect 2 4 3 9
  have r2_9_3_4 := rect 2 9 3 4
  have r2_5_3_6 := rect 2 5 3 6
  have r2_6_3_5 := rect 2 6 3 5
  have r2_5_3_8 := rect 2 5 3 8
  have r2_8_3_5 := rect 2 8 3 5
  have r2_5_3_9 := rect 2 5 3 9
  have r2_9_3_5 := rect 2 9 3 5
  have r2_6_3_8 := rect 2 6 3 8
  have r2_8_3_6 := rect 2 8 3 6
  have r2_6_3_9 := rect 2 6 3 9
  have r2_9_3_6 := rect 2 9 3 6
  have r2_8_3_9 := rect 2 8 3 9
  have r2_9_3_8 := rect 2 9 3 8
  have r2_0_4_2 := rect 2 0 4 2
  have r2_2_4_0 := rect 2 2 4 0
  have r2_0_4_3 := rect 2 0 4 3
  have r2_3_4_0 := rect 2 3 4 0
  have r2_0_4_4 := rect 2 0 4 4
  have r2_4_4_0 := rect 2 4 4 0
  have r2_0_4_6 := rect 2 0 4 6
  have r2_6_4_0 := rect 2 6 4 0
  have r2_0_4_8 := rect 2 0 4 8
  have r2_8_4_0 := rect 2 8 4 0
  have r2_0_4_9 := rect 2 0 4 9
  have r2_9_4_0 := rect 2 9 4 0
  have r2_2_4_3 := rect 2 2 4 3
  have r2_3_4_2 := rect 2 3 4 2
  have r2_2_4_4 := rect 2 2 4 4
  have r2_4_4_2 := rect 2 4 4 2
  have r2_2_4_8 := rect 2 2 4 8
  have r2_8_4_2 := rect 2 8 4 2
  have r2_2_4_9 := rect 2 2 4 9
  have r2_9_4_2 := rect 2 9 4 2
  have r2_3_4_4 := rect 2 3 4 4
  have r2_4_4_3 := rect 2 4 4 3
  have r2_3_4_6 := rect 2 3 4 6
  have r2_6_4_3 := rect 2 6 4 3
  have r2_3_4_8 := rect 2 3 4 8
  have r2_8_4_3 := rect 2 8 4 3
  have r2_3_4_9 := rect 2 3 4 9
  have r2_9_4_3 := rect 2 9 4 3
  have r2_4_4_5 := rect 2 4 4 5
  have r2_5_4_4 := rect 2 5 4 4
  have r2_4_4_6 := rect 2 4 4 6
  have r2_6_4_4 := rect 2 6 4 4
  have r2_4_4_8 := rect 2 4 4 8
  have r2_8_4_4 := rect 2 8 4 4
  have r2_4_4_9 := rect 2 4 4 9
  have r2_9_4_4 := rect 2 9 4 4
  have r2_5_4_6 := rect 2 5 4 6
  have r2_6_4_5 := rect 2 6 4 5
  have r2_5_4_8 := rect 2 5 4 8
  have r2_8_4_5 := rect 2 8 4 5
  have r2_5_4_9 := rect 2 5 4 9
  have r2_9_4_5 := rect 2 9 4 5
  have r2_6_4_8 := rect 2 6 4 8
  have r2_8_4_6 := rect 2 8 4 6
  have r2_6_4_9 := rect 2 6 4 9
  have r2_9_4_6 := rect 2 9 4 6
  have r2_8_4_9 := rect 2 8 4 9
  have r2_9_4_8 := rect 2 9 4 8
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
  have r3_2_4_3 := rect 3 2 4 3
  have r3_3_4_2 := rect 3 3 4 2
  have r3_2_4_4 := rect 3 2 4 4
  have r3_4_4_2 := rect 3 4 4 2
  have r3_2_4_5 := rect 3 2 4 5
  have r3_5_4_2 := rect 3 5 4 2
  have r3_2_4_6 := rect 3 2 4 6
  have r3_6_4_2 := rect 3 6 4 2
  have r3_2_4_8 := rect 3 2 4 8
  have r3_8_4_2 := rect 3 8 4 2
  have r3_2_4_9 := rect 3 2 4 9
  have r3_9_4_2 := rect 3 9 4 2
  have r3_3_4_4 := rect 3 3 4 4
  have r3_4_4_3 := rect 3 4 4 3
  have r3_3_4_5 := rect 3 3 4 5
  have r3_5_4_3 := rect 3 5 4 3
  have r3_3_4_6 := rect 3 3 4 6
  have r3_6_4_3 := rect 3 6 4 3
  have r3_3_4_8 := rect 3 3 4 8
  have r3_8_4_3 := rect 3 8 4 3
  have r3_3_4_9 := rect 3 3 4 9
  have r3_9_4_3 := rect 3 9 4 3
  have r3_4_4_5 := rect 3 4 4 5
  have r3_5_4_4 := rect 3 5 4 4
  have r3_4_4_6 := rect 3 4 4 6
  have r3_6_4_4 := rect 3 6 4 4
  have r3_4_4_8 := rect 3 4 4 8
  have r3_8_4_4 := rect 3 8 4 4
  have r3_4_4_9 := rect 3 4 4 9
  have r3_9_4_4 := rect 3 9 4 4
  have r3_5_4_6 := rect 3 5 4 6
  have r3_6_4_5 := rect 3 6 4 5
  have r3_5_4_8 := rect 3 5 4 8
  have r3_8_4_5 := rect 3 8 4 5
  have r3_5_4_9 := rect 3 5 4 9
  have r3_9_4_5 := rect 3 9 4 5
  have r3_6_4_8 := rect 3 6 4 8
  have r3_8_4_6 := rect 3 8 4 6
  have r3_6_4_9 := rect 3 6 4 9
  have r3_9_4_6 := rect 3 9 4 6
  have r3_8_4_9 := rect 3 8 4 9
  have r3_9_4_8 := rect 3 9 4 8
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p44 : Fin 4 → Nat := ![585,597,653,1244]
private def n44 : Fin 6 → Nat := ![593,649,661,1180,1236,1240]
private def bits44 : Fin 4 → Fin 6 → BitVec 16 := ![![80,1280,1368,21833,21593,21569],![4,1316,1280,21761,21505,21509],![596,4,80,20545,20561,20549],![8724,8484,8464,256,16,4]]
theorem force44 : Forced ((List.ofFn p44).map board) ((List.ofFn n44).map board) := by
  apply gridClosed p44 n44 bits44 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 80 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1280 (f 0 1)=true := hit 0 1
  have h0_2 : flag 1368 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21833 (f 0 3)=true := hit 0 3
  have h0_4 : flag 21593 (f 0 4)=true := hit 0 4
  have h0_5 : flag 21569 (f 0 5)=true := hit 0 5
  have h1_0 : flag 4 (f 1 0)=true := hit 1 0
  have h1_1 : flag 1316 (f 1 1)=true := hit 1 1
  have h1_2 : flag 1280 (f 1 2)=true := hit 1 2
  have h1_3 : flag 21761 (f 1 3)=true := hit 1 3
  have h1_4 : flag 21505 (f 1 4)=true := hit 1 4
  have h1_5 : flag 21509 (f 1 5)=true := hit 1 5
  have h2_0 : flag 596 (f 2 0)=true := hit 2 0
  have h2_1 : flag 4 (f 2 1)=true := hit 2 1
  have h2_2 : flag 80 (f 2 2)=true := hit 2 2
  have h2_3 : flag 20545 (f 2 3)=true := hit 2 3
  have h2_4 : flag 20561 (f 2 4)=true := hit 2 4
  have h2_5 : flag 20549 (f 2 5)=true := hit 2 5
  have h3_0 : flag 8724 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8484 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8464 (f 3 2)=true := hit 3 2
  have h3_3 : flag 256 (f 3 3)=true := hit 3 3
  have h3_4 : flag 16 (f 3 4)=true := hit 3 4
  have h3_5 : flag 4 (f 3 5)=true := hit 3 5
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_1_1_4 := rect 0 1 1 4
  have r0_4_1_1 := rect 0 4 1 1
  have r0_1_1_5 := rect 0 1 1 5
  have r0_5_1_1 := rect 0 5 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_2_1_4 := rect 0 2 1 4
  have r0_4_1_2 := rect 0 4 1 2
  have r0_2_1_5 := rect 0 2 1 5
  have r0_5_1_2 := rect 0 5 1 2
  have r0_3_1_4 := rect 0 3 1 4
  have r0_4_1_3 := rect 0 4 1 3
  have r0_3_1_5 := rect 0 3 1 5
  have r0_5_1_3 := rect 0 5 1 3
  have r0_4_1_5 := rect 0 4 1 5
  have r0_5_1_4 := rect 0 5 1 4
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_0_2_3 := rect 0 0 2 3
  have r0_3_2_0 := rect 0 3 2 0
  have r0_0_2_4 := rect 0 0 2 4
  have r0_4_2_0 := rect 0 4 2 0
  have r0_0_2_5 := rect 0 0 2 5
  have r0_5_2_0 := rect 0 5 2 0
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_2_2_4 := rect 0 2 2 4
  have r0_4_2_2 := rect 0 4 2 2
  have r0_2_2_5 := rect 0 2 2 5
  have r0_5_2_2 := rect 0 5 2 2
  have r0_3_2_4 := rect 0 3 2 4
  have r0_4_2_3 := rect 0 4 2 3
  have r0_3_2_5 := rect 0 3 2 5
  have r0_5_2_3 := rect 0 5 2 3
  have r0_4_2_5 := rect 0 4 2 5
  have r0_5_2_4 := rect 0 5 2 4
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_0_3_4 := rect 0 0 3 4
  have r0_4_3_0 := rect 0 4 3 0
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r0_1_3_3 := rect 0 1 3 3
  have r0_3_3_1 := rect 0 3 3 1
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r0_2_3_4 := rect 0 2 3 4
  have r0_4_3_2 := rect 0 4 3 2
  have r1_0_2_1 := rect 1 0 2 1
  have r1_1_2_0 := rect 1 1 2 0
  have r1_0_2_5 := rect 1 0 2 5
  have r1_5_2_0 := rect 1 5 2 0
  have r1_1_2_5 := rect 1 1 2 5
  have r1_5_2_1 := rect 1 5 2 1
  have r1_3_2_4 := rect 1 3 2 4
  have r1_4_2_3 := rect 1 4 2 3
  have r1_3_2_5 := rect 1 3 2 5
  have r1_5_2_3 := rect 1 5 2 3
  have r1_4_2_5 := rect 1 4 2 5
  have r1_5_2_4 := rect 1 5 2 4
  have r1_0_3_1 := rect 1 0 3 1
  have r1_1_3_0 := rect 1 1 3 0
  have r1_0_3_5 := rect 1 0 3 5
  have r1_5_3_0 := rect 1 5 3 0
  have r1_1_3_2 := rect 1 1 3 2
  have r1_2_3_1 := rect 1 2 3 1
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r1_1_3_5 := rect 1 1 3 5
  have r1_5_3_1 := rect 1 5 3 1
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_0_3_4 := rect 2 0 3 4
  have r2_4_3_0 := rect 2 4 3 0
  have r2_0_3_5 := rect 2 0 3 5
  have r2_5_3_0 := rect 2 5 3 0
  have r2_1_3_5 := rect 2 1 3 5
  have r2_5_3_1 := rect 2 5 3 1
  have r2_2_3_4 := rect 2 2 3 4
  have r2_4_3_2 := rect 2 4 3 2
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p45 : Fin 4 → Nat := ![585,597,716,1685]
private def n45 : Fin 4 → Nat := ![588,1565,1684,1733]
private def bits45 : Fin 4 → Fin 4 → BitVec 16 := ![![9,16712,17753,17432],![33,16640,17665,17440],![512,17216,16720,16400],![8737,512,1,32]]
theorem force45 : Forced ((List.ofFn p45).map board) ((List.ofFn n45).map board) := by
  apply gridClosed p45 n45 bits45 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 9 (f 0 0)=true := hit 0 0
  have h0_1 : flag 16712 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17753 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17432 (f 0 3)=true := hit 0 3
  have h1_0 : flag 33 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16640 (f 1 1)=true := hit 1 1
  have h1_2 : flag 17665 (f 1 2)=true := hit 1 2
  have h1_3 : flag 17440 (f 1 3)=true := hit 1 3
  have h2_0 : flag 512 (f 2 0)=true := hit 2 0
  have h2_1 : flag 17216 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16720 (f 2 2)=true := hit 2 2
  have h2_3 : flag 16400 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8737 (f 3 0)=true := hit 3 0
  have h3_1 : flag 512 (f 3 1)=true := hit 3 1
  have h3_2 : flag 1 (f 3 2)=true := hit 3 2
  have h3_3 : flag 32 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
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
private theorem excluded0 : NoTemplate [585,597,716,1237] := grid_excludes [585,597,716,1237] [588,1109,1236,1733] force0 (by decide +kernel)
private theorem excluded1 : NoTemplate [585,604,1229,1692] := grid_excludes [585,604,1229,1692] [93,541,588,1165] force1 (by decide +kernel)
private theorem excluded2 : NoTemplate [585,669,725,1117] := grid_excludes [585,669,725,1117] [661,1109,1565] force2 (by decide +kernel)
private theorem excluded3 : NoTemplate [585,669,1229,1748] := grid_excludes [585,669,1229,1748] [205,661,1165,1733] force3 (by decide +kernel)
private theorem excluded4 : NoTemplate [585,669,1244,1748] := grid_excludes [585,669,1244,1748] [221,661,1236] force4 (by decide +kernel)
private theorem excluded5 : NoTemplate [585,597,669,1229] := grid_excludes [585,597,669,1229] [85,541,581,649,661,1165,1221,1617] force5 (by decide +kernel)
private theorem excluded6 : NoTemplate [585,597,1229,1692] := grid_excludes [585,597,1229,1692] [93,541,581,1165] force6 (by decide +kernel)
private theorem excluded7 : NoTemplate [585,597,716,1241] := grid_excludes [585,597,716,1241] [588,1113,1225,1752] force7 (by decide +kernel)
private theorem excluded8 : NoTemplate [585,597,653,1181] := grid_excludes [585,597,653,1181] [221,525,593,649,661,709,1109,1165,1565] force8 (by decide +kernel)
private theorem excluded9 : NoTemplate [585,604,1181,1229] := grid_excludes [585,604,1181,1229] [541,588,1165] force9 (by decide +kernel)
private theorem excluded10 : NoTemplate [585,669,725,1244] := grid_excludes [585,669,725,1244] [661,1180,1236] force10 (by decide +kernel)
private theorem excluded11 : NoTemplate [585,604,1229,1237] := grid_excludes [585,604,1229,1237] [221,588,1109,1236,1733] force11 (by decide +kernel)
private theorem excluded12 : NoTemplate [585,604,1229,1689] := grid_excludes [585,604,1229,1689] [93,588,600,1225] force12 (by decide +kernel)
private theorem excluded13 : NoTemplate [585,597,653,1689] := grid_excludes [585,597,653,1689] [541,593,649,661,709,1617,1673] force13 (by decide +kernel)
private theorem excluded14 : NoTemplate [585,597,716,1689] := grid_excludes [585,597,716,1689] [588,1561,1673,1752] force14 (by decide +kernel)
private theorem excluded15 : NoTemplate [585,669,1117,1748] := grid_excludes [585,669,1117,1748] [221,541,661,1109] force15 (by decide +kernel)
private theorem excluded16 : NoTemplate [585,597,1229,1677] := grid_excludes [585,597,1229,1677] [93,541,1165] force16 (by decide +kernel)
private theorem excluded17 : NoTemplate [585,604,1229,1685] := grid_excludes [585,604,1229,1685] [93,541,588,1165] force17 (by decide +kernel)
private theorem excluded18 : NoTemplate [585,604,1244,1692] := grid_excludes [585,604,1244,1692] [93,541,1180] force18 (by decide +kernel)
private theorem excluded19 : NoTemplate [585,597,716,1181] := grid_excludes [585,597,716,1181] [588,1165,1180,1565] force19 (by decide +kernel)
private theorem excluded20 : NoTemplate [585,597,716,1745] := grid_excludes [585,597,716,1745] [588,1617,1733,1752] force20 (by decide +kernel)
private theorem excluded21 : NoTemplate [585,604,716,1689] := grid_excludes [585,604,716,1689] [588,1561,1673] force21 (by decide +kernel)
private theorem excluded22 : NoTemplate [585,597,1229,1685] := grid_excludes [585,597,1229,1685] [93,541,581,1165] force22 (by decide +kernel)
private theorem excluded23 : NoTemplate [585,597,1244,1692] := grid_excludes [585,597,1244,1692] [93,541,1180] force23 (by decide +kernel)
private theorem excluded24 : NoTemplate [585,604,1229,1241] := grid_excludes [585,604,1229,1241] [588,600,1225] force24 (by decide +kernel)
private theorem excluded25 : NoTemplate [585,669,1117,1237] := grid_excludes [585,669,1117,1237] [541,661,1109] force25 (by decide +kernel)
private theorem excluded26 : NoTemplate [585,669,1117,1241] := grid_excludes [585,669,1117,1241] [541,665,1113] force26 (by decide +kernel)
private theorem excluded27 : NoTemplate [585,669,1229,1621] := grid_excludes [585,669,1229,1621] [205,533,649,661,1097,1165,1221,1605,1617] force27 (by decide +kernel)
private theorem excluded28 : NoTemplate [585,669,1237,1244] := grid_excludes [585,669,1237,1244] [221,661,1180,1236] force28 (by decide +kernel)
private theorem excluded29 : NoTemplate [585,669,1241,1244] := grid_excludes [585,669,1241,1244] [221,665,1180,1752] force29 (by decide +kernel)
private theorem excluded30 : NoTemplate [585,669,1244,1689] := grid_excludes [585,669,1244,1689] [221,665,1752] force30 (by decide +kernel)
private theorem excluded31 : NoTemplate [585,669,1244,1745] := grid_excludes [585,669,1244,1745] [221,721,1236,1752] force31 (by decide +kernel)
private theorem excluded32 : NoTemplate [585,597,653,1241] := grid_excludes [585,597,653,1241] [93,205,525,581,649,721,1113,1225] force32 (by decide +kernel)
private theorem excluded33 : NoTemplate [585,597,1181,1740] := grid_excludes [585,597,1181,1740] [93,541,581,1165] force33 (by decide +kernel)
private theorem excluded34 : NoTemplate [585,604,716,1181] := grid_excludes [585,604,716,1181] [588,1165,1565] force34 (by decide +kernel)
private theorem excluded35 : NoTemplate [585,604,1181,1740] := grid_excludes [585,604,1181,1740] [93,541,588,1165] force35 (by decide +kernel)
private theorem excluded36 : NoTemplate [585,604,1229,1745] := grid_excludes [585,604,1229,1745] [93,588,600,1225] force36 (by decide +kernel)
private theorem excluded37 : NoTemplate [585,669,1117,1745] := grid_excludes [585,669,1117,1745] [221,541,665,1113] force37 (by decide +kernel)
private theorem excluded38 : NoTemplate [585,669,1244,1685] := grid_excludes [585,669,1244,1685] [221,661,1236] force38 (by decide +kernel)
private theorem excluded39 : NoTemplate [585,1244,1692,1748] := grid_excludes [585,1244,1692,1748] [1180,1236,1684] force39 (by decide +kernel)
private theorem excluded40 : NoTemplate [585,604,716,1241] := grid_excludes [585,604,716,1241] [588,1113,1225] force40 (by decide +kernel)
private theorem excluded41 : NoTemplate [585,604,716,1685] := grid_excludes [585,604,716,1685] [588,1565,1733] force41 (by decide +kernel)
private theorem excluded42 : NoTemplate [585,597,668,1181,1244] := grid_excludes [585,597,668,1181,1244] [220,541,581,593,649,661,1097,1180] force42 (by decide +kernel)
private theorem excluded43 : NoTemplate [585,604,668,1181,1244] := grid_excludes [585,604,668,1181,1244] [77,221,541,588,600,665,712,1180,1545,1608] force43 (by decide +kernel)
private theorem excluded44 : NoTemplate [585,597,653,1244] := grid_excludes [585,597,653,1244] [593,649,661,1180,1236,1240] force44 (by decide +kernel)
private theorem excluded45 : NoTemplate [585,597,716,1685] := grid_excludes [585,597,716,1685] [588,1565,1684,1733] force45 (by decide +kernel)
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
  · exact excluded37
  · exact excluded38
  · exact excluded39
  · exact excluded40
  · exact excluded41
  · exact excluded42
  · exact excluded43
  · exact excluded44
  · exact excluded45
theorem price1757 : LocalCase zeroWord usedChart 14 := templates_suffice blockedTemplates
end Choice805.Orbit
