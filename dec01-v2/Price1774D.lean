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
def usedChart : S := board 1774
def raw : Fin 25 → Nat := ![1196,1254,1702,1764,618,622,742,746,1638,1642,1762,1166,1258,1706,1738,686,716,718,748,1676,1134,1228,1612,1614,1644]
private def rowsU : List S := (([1, 2, 3, 5, 6, 7, 9, 10] : List V).sublists).map List.toFinset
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

private def checkedCover {m : Nat} (r:M) (g : Fin m → Fin 25) :=
  decide (r.leaves.length ≤ 15) && r.eval (input zeroWord) &&
  (clauses r).all knownGood && rowsU.all (fun y =>
      !(bandB y && knownGood y && !(r.eval (input y))) ||
      (List.finRange m).any (fun a => domB y (board (raw (g a)))))

private theorem escape {m : Nat} (r:M) (g : Fin m → Fin 25) (h : checkedCover r g=true)
    (t : D) (ht : Branch zeroWord usedChart t)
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

def g0 : Fin 4 → Fin 25 := ![0,1,2,3]
private def cover0 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 3) (.node .or (.node .and (.leaf 9) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7)))) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 1) (.leaf 7)))))))
private theorem certify0 : checkedCover cover0 g0=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g1 : Fin 7 → Fin 25 := ![4,5,6,7,8,9,10]
private def cover1 : M := (.node .or (.node .and (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7))) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 5) (.leaf 10)))) (.node .and (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 1) (.leaf 7))) (.node .and (.leaf 3) (.leaf 10))))
private theorem certify1 : checkedCover cover1 g1=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g2 : Fin 4 → Fin 25 := ![11,12,13,14]
private def cover2 : M := (.node .or (.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5)))) (.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .and (.leaf 5) (.leaf 7)))))))
private theorem certify2 : checkedCover cover2 g2=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g3 : Fin 5 → Fin 25 := ![15,16,17,18,19]
private def cover3 : M := (.node .or (.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5)))) (.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 2) (.leaf 5)))))))
private theorem certify3 : checkedCover cover3 g3=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
def g4 : Fin 5 → Fin 25 := ![20,21,22,23,24]
private def cover4 : M := (.node .or (.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5)))) (.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 2) (.leaf 5)))))))
private theorem certify4 : checkedCover cover4 g4=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel

def ChoiceRows (v0 : Fin 4) (v1 : Fin 7) (v2 : Fin 4) (v3 : Fin 5) (v4 : Fin 5) : List (Fin 25) := [g0 v0, g1 v1, g2 v2, g3 v3, g4 v4]

theorem escapeAll (t : D) (ht : Branch zeroWord usedChart t)
    (no : ¬∃ r : M, Covers t r ∧ r.leaves.length ≤15) :
    ∃ v0 : Fin 4, ∃ v1 : Fin 7, ∃ v2 : Fin 4, ∃ v3 : Fin 5, ∃ v4 : Fin 5, ∀ k ∈ ChoiceRows v0 v1 v2 v3 v4, t.eval (input (board (raw k)))=true := by
  obtain ⟨v0,h0⟩ := escape _ _ certify0 t ht no
  obtain ⟨v1,h1⟩ := escape _ _ certify1 t ht no
  obtain ⟨v2,h2⟩ := escape _ _ certify2 t ht no
  obtain ⟨v3,h3⟩ := escape _ _ certify3 t ht no
  obtain ⟨v4,h4⟩ := escape _ _ certify4 t ht no
  refine ⟨v0,v1,v2,v3,v4,?_⟩
  intro k hk
  simp only [ChoiceRows,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h <;> subst k <;> assumption
end Choice805.Orbit

namespace Choice805.Orbit
open PEqualNP.MetaComplexity
def templates : Fin 80 → List Nat := ![[585,686,1166,1702],[585,686,1196,1706],[585,686,1254,1258],[585,686,1254,1706],[585,686,1254,1738],[585,686,1258,1764],[585,716,1254,1258],[585,716,1254,1706],[585,716,1258,1764],[585,718,1196,1706],[585,718,1254,1258],[585,718,1254,1706],[585,718,1254,1738],[585,718,1258,1764],[585,748,1166,1702],[585,748,1254,1258],[585,748,1254,1706],[585,748,1254,1738],[585,748,1258,1764],[585,1228,1258,1702],[585,1228,1702,1706],[585,1228,1706,1764],[585,686,1166,1764],[585,686,1196,1738],[585,686,1738,1764],[585,716,1166,1614],[585,716,1196,1644],[585,718,1196,1738],[585,718,1738,1764],[585,748,1166,1764],[585,718,1196,1258],[585,742,1166,1196],[585,746,1166,1196],[585,748,1166,1254],[585,748,1738,1764],[585,686,1702,1738],[585,716,1254,1612],[585,718,1702,1738],[585,748,1702,1738],[585,618,1166,1228],[585,622,1166,1228],[585,1166,1228,1762],[585,716,1196,1612],[585,718,1166,1614],[585,748,1196,1644],[585,742,1166,1228],[585,742,1196,1228],[585,746,1166,1228],[585,746,1196,1228],[585,618,1196,1228],[585,622,1196,1228],[585,1196,1228,1762],[585,686,1254,1612],[585,686,1254,1614],[585,686,1258,1612],[585,686,1258,1644],[585,716,1612,1764],[585,742,1166,1676],[585,742,1196,1676],[585,746,1166,1676],[585,746,1196,1676],[585,618,1166,1196],[585,622,1166,1196],[585,1166,1196,1762],[585,618,1254,1738],[585,622,1254,1738],[585,742,1228,1676],[585,746,1228,1676],[585,742,1254,1738],[585,742,1702,1738],[585,742,1738,1764],[585,746,1254,1738],[585,746,1702,1738],[585,746,1738,1764],[585,1228,1702,1762],[585,618,1738,1764],[585,622,1738,1764],[585,716,1254,1762],[585,1228,1676,1762],[585,716,1228,1738,1762]]
private structure Rule where
  j : Fin 80
  a : Fin 75
  s0 : Fin 25
  s1 : Fin 25
  s2 : Fin 25
  s3 : Fin 25
private def rules : Fin 150 → Rule := ![⟨0,27,2,11,15,2⟩,⟨0,29,1,11,20,1⟩,⟨1,27,0,13,15,0⟩,⟨1,29,0,12,20,0⟩,⟨2,27,1,12,15,1⟩,⟨2,29,2,13,20,2⟩,⟨3,27,1,13,15,1⟩,⟨3,29,2,12,20,2⟩,⟨4,27,1,14,15,1⟩,⟨4,29,2,14,20,2⟩,⟨5,27,3,12,15,3⟩,⟨5,29,3,13,20,3⟩,⟨6,27,1,12,16,1⟩,⟨6,29,2,13,22,2⟩,⟨7,27,1,13,16,1⟩,⟨7,29,2,12,22,2⟩,⟨8,27,3,12,16,3⟩,⟨8,29,3,13,22,3⟩,⟨9,27,0,13,17,0⟩,⟨9,29,0,12,23,0⟩,⟨10,27,1,12,17,1⟩,⟨10,29,2,13,23,2⟩,⟨11,27,1,13,17,1⟩,⟨11,29,2,12,23,2⟩,⟨12,27,1,14,17,1⟩,⟨12,29,2,14,23,2⟩,⟨13,27,3,12,17,3⟩,⟨13,29,3,13,23,3⟩,⟨14,27,2,11,18,2⟩,⟨14,29,1,11,24,1⟩,⟨15,27,1,12,18,1⟩,⟨15,29,2,13,24,2⟩,⟨16,27,1,13,18,1⟩,⟨16,29,2,12,24,2⟩,⟨17,27,1,14,18,1⟩,⟨17,29,2,14,24,2⟩,⟨18,27,3,12,18,3⟩,⟨18,29,3,13,24,3⟩,⟨19,27,2,12,21,2⟩,⟨19,29,1,13,19,1⟩,⟨20,27,2,13,21,2⟩,⟨20,29,1,12,19,1⟩,⟨21,27,3,13,21,3⟩,⟨21,29,3,12,19,3⟩,⟨22,27,3,11,15,3⟩,⟨22,29,3,11,20,3⟩,⟨23,27,0,14,15,0⟩,⟨23,29,0,14,20,0⟩,⟨24,27,3,14,15,3⟩,⟨24,29,3,14,20,3⟩,⟨25,27,11,16,23,11⟩,⟨25,29,11,17,22,11⟩,⟨26,27,0,16,24,0⟩,⟨26,29,0,18,22,0⟩,⟨27,27,0,14,17,0⟩,⟨27,29,0,14,23,0⟩,⟨28,27,3,14,17,3⟩,⟨28,29,3,14,23,3⟩,⟨29,27,3,11,18,3⟩,⟨29,29,3,11,24,3⟩,⟨30,27,0,12,17,0⟩,⟨30,29,0,13,23,0⟩,⟨31,27,0,6,11,0⟩,⟨31,29,0,8,11,0⟩,⟨32,27,0,7,11,0⟩,⟨32,29,0,9,11,0⟩,⟨33,27,1,11,18,1⟩,⟨33,29,2,11,24,2⟩,⟨34,27,3,14,18,3⟩,⟨34,29,3,14,24,3⟩,⟨35,27,2,14,15,2⟩,⟨35,29,1,14,20,1⟩,⟨36,27,1,16,22,1⟩,⟨36,29,2,16,22,2⟩,⟨37,27,2,14,17,2⟩,⟨37,29,1,14,23,1⟩,⟨38,27,2,14,18,2⟩,⟨38,29,1,14,24,1⟩,⟨39,27,4,11,21,4⟩,⟨39,29,4,11,19,4⟩,⟨40,27,5,11,21,5⟩,⟨40,29,5,11,19,5⟩,⟨41,27,10,11,21,10⟩,⟨41,29,10,11,19,10⟩,⟨42,27,0,16,22,0⟩,⟨43,27,11,17,23,11⟩,⟨44,27,0,18,24,0⟩,⟨45,27,6,11,21,6⟩,⟨45,29,8,11,19,8⟩,⟨46,27,0,6,21,0⟩,⟨46,29,0,8,19,0⟩,⟨47,27,7,11,21,7⟩,⟨47,29,9,11,19,9⟩,⟨48,27,0,7,21,0⟩,⟨48,29,0,9,19,0⟩,⟨49,27,0,4,21,0⟩,⟨49,29,0,4,19,0⟩,⟨50,27,0,5,21,0⟩,⟨50,29,0,5,19,0⟩,⟨51,27,0,10,21,0⟩,⟨51,29,0,10,19,0⟩,⟨52,27,1,15,22,1⟩,⟨52,29,2,16,20,2⟩,⟨53,27,1,15,23,1⟩,⟨53,29,2,17,20,2⟩,⟨54,27,12,15,22,12⟩,⟨54,29,13,16,20,13⟩,⟨55,27,12,15,24,12⟩,⟨55,29,13,18,20,13⟩,⟨56,27,3,16,22,3⟩,⟨57,27,6,11,19,6⟩,⟨57,29,8,11,21,8⟩,⟨58,27,0,6,19,0⟩,⟨58,29,0,8,21,0⟩,⟨59,27,7,11,19,7⟩,⟨59,29,9,11,21,9⟩,⟨60,27,0,7,19,0⟩,⟨60,29,0,9,21,0⟩,⟨61,27,0,4,11,0⟩,⟨62,27,0,5,11,0⟩,⟨63,27,0,10,11,0⟩,⟨64,27,1,4,14,1⟩,⟨64,29,2,4,14,2⟩,⟨65,27,1,5,14,1⟩,⟨65,29,2,5,14,2⟩,⟨66,27,6,19,21,6⟩,⟨66,29,8,19,21,8⟩,⟨67,27,7,19,21,7⟩,⟨67,29,9,19,21,9⟩,⟨68,27,1,6,14,1⟩,⟨68,29,2,8,14,2⟩,⟨69,27,2,6,14,2⟩,⟨69,29,1,8,14,1⟩,⟨70,27,3,6,14,3⟩,⟨70,29,3,8,14,3⟩,⟨71,27,1,7,14,1⟩,⟨71,29,2,9,14,2⟩,⟨72,27,2,7,14,2⟩,⟨72,29,1,9,14,1⟩,⟨73,27,3,7,14,3⟩,⟨73,29,3,9,14,3⟩,⟨74,27,2,10,21,2⟩,⟨74,29,1,10,19,1⟩,⟨75,27,3,4,14,3⟩,⟨76,27,3,5,14,3⟩,⟨77,27,1,10,16,1⟩,⟨77,29,2,10,22,2⟩,⟨78,27,10,19,21,10⟩,⟨79,27,10,14,16,21⟩,⟨79,29,10,14,19,22⟩]
private def enc {n : Nat} (i : Fin n) : BitVec 3 := BitVec.ofNat 3 i.val
private theorem encBound4 : ∀ i : Fin 4, enc i < 4 := by decide +kernel
private theorem encInj4 : ∀ i j : Fin 4, enc i=enc j → i=j := by decide +kernel
private theorem encBound5 : ∀ i : Fin 5, enc i < 5 := by decide +kernel
private theorem encInj5 : ∀ i j : Fin 5, enc i=enc j → i=j := by decide +kernel
private theorem encBound7 : ∀ i : Fin 7, enc i < 7 := by decide +kernel
private theorem encInj7 : ∀ i j : Fin 7, enc i=enc j → i=j := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem cubeExcl (v0 v1 v2 v3 v4 : BitVec 3)
  (bound0 : v0<4) (bound1 : v1<7) (bound2 : v2<4) (bound3 : v3<5) (bound4 : v4<5)
  (q0 : ¬(v0=2 ∧ v2=0 ∧ v3=0))
  (q1 : ¬(v0=1 ∧ v2=0 ∧ v4=0))
  (q2 : ¬(v0=0 ∧ v2=2 ∧ v3=0))
  (q3 : ¬(v0=0 ∧ v2=1 ∧ v4=0))
  (q4 : ¬(v0=1 ∧ v2=1 ∧ v3=0))
  (q5 : ¬(v0=2 ∧ v2=2 ∧ v4=0))
  (q6 : ¬(v0=1 ∧ v2=2 ∧ v3=0))
  (q7 : ¬(v0=2 ∧ v2=1 ∧ v4=0))
  (q8 : ¬(v0=1 ∧ v2=3 ∧ v3=0))
  (q9 : ¬(v0=2 ∧ v2=3 ∧ v4=0))
  (q10 : ¬(v0=3 ∧ v2=1 ∧ v3=0))
  (q11 : ¬(v0=3 ∧ v2=2 ∧ v4=0))
  (q12 : ¬(v0=1 ∧ v2=1 ∧ v3=1))
  (q13 : ¬(v0=2 ∧ v2=2 ∧ v4=2))
  (q14 : ¬(v0=1 ∧ v2=2 ∧ v3=1))
  (q15 : ¬(v0=2 ∧ v2=1 ∧ v4=2))
  (q16 : ¬(v0=3 ∧ v2=1 ∧ v3=1))
  (q17 : ¬(v0=3 ∧ v2=2 ∧ v4=2))
  (q18 : ¬(v0=0 ∧ v2=2 ∧ v3=2))
  (q19 : ¬(v0=0 ∧ v2=1 ∧ v4=3))
  (q20 : ¬(v0=1 ∧ v2=1 ∧ v3=2))
  (q21 : ¬(v0=2 ∧ v2=2 ∧ v4=3))
  (q22 : ¬(v0=1 ∧ v2=2 ∧ v3=2))
  (q23 : ¬(v0=2 ∧ v2=1 ∧ v4=3))
  (q24 : ¬(v0=1 ∧ v2=3 ∧ v3=2))
  (q25 : ¬(v0=2 ∧ v2=3 ∧ v4=3))
  (q26 : ¬(v0=3 ∧ v2=1 ∧ v3=2))
  (q27 : ¬(v0=3 ∧ v2=2 ∧ v4=3))
  (q28 : ¬(v0=2 ∧ v2=0 ∧ v3=3))
  (q29 : ¬(v0=1 ∧ v2=0 ∧ v4=4))
  (q30 : ¬(v0=1 ∧ v2=1 ∧ v3=3))
  (q31 : ¬(v0=2 ∧ v2=2 ∧ v4=4))
  (q32 : ¬(v0=1 ∧ v2=2 ∧ v3=3))
  (q33 : ¬(v0=2 ∧ v2=1 ∧ v4=4))
  (q34 : ¬(v0=1 ∧ v2=3 ∧ v3=3))
  (q35 : ¬(v0=2 ∧ v2=3 ∧ v4=4))
  (q36 : ¬(v0=3 ∧ v2=1 ∧ v3=3))
  (q37 : ¬(v0=3 ∧ v2=2 ∧ v4=4))
  (q38 : ¬(v0=2 ∧ v2=1 ∧ v4=1))
  (q39 : ¬(v0=1 ∧ v2=2 ∧ v3=4))
  (q40 : ¬(v0=2 ∧ v2=2 ∧ v4=1))
  (q41 : ¬(v0=1 ∧ v2=1 ∧ v3=4))
  (q42 : ¬(v0=3 ∧ v2=2 ∧ v4=1))
  (q43 : ¬(v0=3 ∧ v2=1 ∧ v3=4))
  (q44 : ¬(v0=3 ∧ v2=0 ∧ v3=0))
  (q45 : ¬(v0=3 ∧ v2=0 ∧ v4=0))
  (q46 : ¬(v0=0 ∧ v2=3 ∧ v3=0))
  (q47 : ¬(v0=0 ∧ v2=3 ∧ v4=0))
  (q48 : ¬(v0=3 ∧ v2=3 ∧ v3=0))
  (q49 : ¬(v0=3 ∧ v2=3 ∧ v4=0))
  (q50 : ¬(v2=0 ∧ v3=1 ∧ v4=3))
  (q51 : ¬(v2=0 ∧ v3=2 ∧ v4=2))
  (q52 : ¬(v0=0 ∧ v3=1 ∧ v4=4))
  (q53 : ¬(v0=0 ∧ v3=3 ∧ v4=2))
  (q54 : ¬(v0=0 ∧ v2=3 ∧ v3=2))
  (q55 : ¬(v0=0 ∧ v2=3 ∧ v4=3))
  (q56 : ¬(v0=3 ∧ v2=3 ∧ v3=2))
  (q57 : ¬(v0=3 ∧ v2=3 ∧ v4=3))
  (q58 : ¬(v0=3 ∧ v2=0 ∧ v3=3))
  (q59 : ¬(v0=3 ∧ v2=0 ∧ v4=4))
  (q60 : ¬(v0=0 ∧ v2=1 ∧ v3=2))
  (q61 : ¬(v0=0 ∧ v2=2 ∧ v4=3))
  (q62 : ¬(v0=0 ∧ v1=2 ∧ v2=0))
  (q63 : ¬(v0=0 ∧ v1=4 ∧ v2=0))
  (q64 : ¬(v0=0 ∧ v1=3 ∧ v2=0))
  (q65 : ¬(v0=0 ∧ v1=5 ∧ v2=0))
  (q66 : ¬(v0=1 ∧ v2=0 ∧ v3=3))
  (q67 : ¬(v0=2 ∧ v2=0 ∧ v4=4))
  (q68 : ¬(v0=3 ∧ v2=3 ∧ v3=3))
  (q69 : ¬(v0=3 ∧ v2=3 ∧ v4=4))
  (q70 : ¬(v0=2 ∧ v2=3 ∧ v3=0))
  (q71 : ¬(v0=1 ∧ v2=3 ∧ v4=0))
  (q72 : ¬(v0=1 ∧ v3=1 ∧ v4=2))
  (q73 : ¬(v0=2 ∧ v3=1 ∧ v4=2))
  (q74 : ¬(v0=2 ∧ v2=3 ∧ v3=2))
  (q75 : ¬(v0=1 ∧ v2=3 ∧ v4=3))
  (q76 : ¬(v0=2 ∧ v2=3 ∧ v3=3))
  (q77 : ¬(v0=1 ∧ v2=3 ∧ v4=4))
  (q78 : ¬(v1=0 ∧ v2=0 ∧ v4=1))
  (q79 : ¬(v1=0 ∧ v2=0 ∧ v3=4))
  (q80 : ¬(v1=1 ∧ v2=0 ∧ v4=1))
  (q81 : ¬(v1=1 ∧ v2=0 ∧ v3=4))
  (q82 : ¬(v1=6 ∧ v2=0 ∧ v4=1))
  (q83 : ¬(v1=6 ∧ v2=0 ∧ v3=4))
  (q84 : ¬(v0=0 ∧ v3=1 ∧ v4=2))
  (q85 : ¬(v2=0 ∧ v3=2 ∧ v4=3))
  (q86 : ¬(v0=0 ∧ v3=3 ∧ v4=4))
  (q87 : ¬(v1=2 ∧ v2=0 ∧ v4=1))
  (q88 : ¬(v1=4 ∧ v2=0 ∧ v3=4))
  (q89 : ¬(v0=0 ∧ v1=2 ∧ v4=1))
  (q90 : ¬(v0=0 ∧ v1=4 ∧ v3=4))
  (q91 : ¬(v1=3 ∧ v2=0 ∧ v4=1))
  (q92 : ¬(v1=5 ∧ v2=0 ∧ v3=4))
  (q93 : ¬(v0=0 ∧ v1=3 ∧ v4=1))
  (q94 : ¬(v0=0 ∧ v1=5 ∧ v3=4))
  (q95 : ¬(v0=0 ∧ v1=0 ∧ v4=1))
  (q96 : ¬(v0=0 ∧ v1=0 ∧ v3=4))
  (q97 : ¬(v0=0 ∧ v1=1 ∧ v4=1))
  (q98 : ¬(v0=0 ∧ v1=1 ∧ v3=4))
  (q99 : ¬(v0=0 ∧ v1=6 ∧ v4=1))
  (q100 : ¬(v0=0 ∧ v1=6 ∧ v3=4))
  (q101 : ¬(v0=1 ∧ v3=0 ∧ v4=2))
  (q102 : ¬(v0=2 ∧ v3=1 ∧ v4=0))
  (q103 : ¬(v0=1 ∧ v3=0 ∧ v4=3))
  (q104 : ¬(v0=2 ∧ v3=2 ∧ v4=0))
  (q105 : ¬(v2=1 ∧ v3=0 ∧ v4=2))
  (q106 : ¬(v2=2 ∧ v3=1 ∧ v4=0))
  (q107 : ¬(v2=1 ∧ v3=0 ∧ v4=4))
  (q108 : ¬(v2=2 ∧ v3=3 ∧ v4=0))
  (q109 : ¬(v0=3 ∧ v3=1 ∧ v4=2))
  (q110 : ¬(v1=2 ∧ v2=0 ∧ v3=4))
  (q111 : ¬(v1=4 ∧ v2=0 ∧ v4=1))
  (q112 : ¬(v0=0 ∧ v1=2 ∧ v3=4))
  (q113 : ¬(v0=0 ∧ v1=4 ∧ v4=1))
  (q114 : ¬(v1=3 ∧ v2=0 ∧ v3=4))
  (q115 : ¬(v1=5 ∧ v2=0 ∧ v4=1))
  (q116 : ¬(v0=0 ∧ v1=3 ∧ v3=4))
  (q117 : ¬(v0=0 ∧ v1=5 ∧ v4=1))
  (q118 : ¬(v0=0 ∧ v1=0 ∧ v2=0))
  (q119 : ¬(v0=0 ∧ v1=1 ∧ v2=0))
  (q120 : ¬(v0=0 ∧ v1=6 ∧ v2=0))
  (q121 : ¬(v0=1 ∧ v1=0 ∧ v2=3))
  (q122 : ¬(v0=2 ∧ v1=0 ∧ v2=3))
  (q123 : ¬(v0=1 ∧ v1=1 ∧ v2=3))
  (q124 : ¬(v0=2 ∧ v1=1 ∧ v2=3))
  (q125 : ¬(v1=2 ∧ v3=4 ∧ v4=1))
  (q126 : ¬(v1=4 ∧ v3=4 ∧ v4=1))
  (q127 : ¬(v1=3 ∧ v3=4 ∧ v4=1))
  (q128 : ¬(v1=5 ∧ v3=4 ∧ v4=1))
  (q129 : ¬(v0=1 ∧ v1=2 ∧ v2=3))
  (q130 : ¬(v0=2 ∧ v1=4 ∧ v2=3))
  (q131 : ¬(v0=2 ∧ v1=2 ∧ v2=3))
  (q132 : ¬(v0=1 ∧ v1=4 ∧ v2=3))
  (q133 : ¬(v0=3 ∧ v1=2 ∧ v2=3))
  (q134 : ¬(v0=3 ∧ v1=4 ∧ v2=3))
  (q135 : ¬(v0=1 ∧ v1=3 ∧ v2=3))
  (q136 : ¬(v0=2 ∧ v1=5 ∧ v2=3))
  (q137 : ¬(v0=2 ∧ v1=3 ∧ v2=3))
  (q138 : ¬(v0=1 ∧ v1=5 ∧ v2=3))
  (q139 : ¬(v0=3 ∧ v1=3 ∧ v2=3))
  (q140 : ¬(v0=3 ∧ v1=5 ∧ v2=3))
  (q141 : ¬(v0=2 ∧ v1=6 ∧ v4=1))
  (q142 : ¬(v0=1 ∧ v1=6 ∧ v3=4))
  (q143 : ¬(v0=3 ∧ v1=0 ∧ v2=3))
  (q144 : ¬(v0=3 ∧ v1=1 ∧ v2=3))
  (q145 : ¬(v0=1 ∧ v1=6 ∧ v3=1))
  (q146 : ¬(v0=2 ∧ v1=6 ∧ v4=2))
  (q147 : ¬(v1=6 ∧ v3=4 ∧ v4=1))
  (q148 : ¬(v1=6 ∧ v2=3 ∧ v3=1 ∧ v4=1))
  (q149 : ¬(v1=6 ∧ v2=3 ∧ v3=4 ∧ v4=2))
  : False := by bv_decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem allChoices (v0 : Fin 4) (v1 : Fin 7) (v2 : Fin 4) (v3 : Fin 5) (v4 : Fin 5) : ∃ k : Fin 150,
  let r := rules k; let v := ChoiceRows v0 v1 v2 v3 v4; r.s0∈v ∧ r.s1∈v ∧ r.s2∈v ∧ r.s3∈v := by
  classical
  by_contra no
  have h0 (a : Fin 4) (eqn : enc v0=enc a) : g0 a∈ChoiceRows v0 v1 v2 v3 v4 := by
    rw [←encInj4 _ _ eqn]
    simp [ChoiceRows]
  have h1 (a : Fin 7) (eqn : enc v1=enc a) : g1 a∈ChoiceRows v0 v1 v2 v3 v4 := by
    rw [←encInj7 _ _ eqn]
    simp [ChoiceRows]
  have h2 (a : Fin 4) (eqn : enc v2=enc a) : g2 a∈ChoiceRows v0 v1 v2 v3 v4 := by
    rw [←encInj4 _ _ eqn]
    simp [ChoiceRows]
  have h3 (a : Fin 5) (eqn : enc v3=enc a) : g3 a∈ChoiceRows v0 v1 v2 v3 v4 := by
    rw [←encInj5 _ _ eqn]
    simp [ChoiceRows]
  have h4 (a : Fin 5) (eqn : enc v4=enc a) : g4 a∈ChoiceRows v0 v1 v2 v3 v4 := by
    rw [←encInj5 _ _ eqn]
    simp [ChoiceRows]
  apply cubeExcl (enc v0) (enc v1) (enc v2) (enc v3) (enc v4) (encBound4 v0) (encBound7 v1) (encBound4 v2) (encBound5 v3) (encBound5 v4)
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨0,h0 2 e0,h2 0 e1,h3 0 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨1,h0 1 e0,h2 0 e1,h4 0 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨2,h0 0 e0,h2 2 e1,h3 0 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨3,h0 0 e0,h2 1 e1,h4 0 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨4,h0 1 e0,h2 1 e1,h3 0 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨5,h0 2 e0,h2 2 e1,h4 0 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨6,h0 1 e0,h2 2 e1,h3 0 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨7,h0 2 e0,h2 1 e1,h4 0 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨8,h0 1 e0,h2 3 e1,h3 0 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨9,h0 2 e0,h2 3 e1,h4 0 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨10,h0 3 e0,h2 1 e1,h3 0 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨11,h0 3 e0,h2 2 e1,h4 0 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨12,h0 1 e0,h2 1 e1,h3 1 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨13,h0 2 e0,h2 2 e1,h4 2 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨14,h0 1 e0,h2 2 e1,h3 1 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨15,h0 2 e0,h2 1 e1,h4 2 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨16,h0 3 e0,h2 1 e1,h3 1 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨17,h0 3 e0,h2 2 e1,h4 2 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨18,h0 0 e0,h2 2 e1,h3 2 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨19,h0 0 e0,h2 1 e1,h4 3 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨20,h0 1 e0,h2 1 e1,h3 2 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨21,h0 2 e0,h2 2 e1,h4 3 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨22,h0 1 e0,h2 2 e1,h3 2 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨23,h0 2 e0,h2 1 e1,h4 3 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨24,h0 1 e0,h2 3 e1,h3 2 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨25,h0 2 e0,h2 3 e1,h4 3 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨26,h0 3 e0,h2 1 e1,h3 2 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨27,h0 3 e0,h2 2 e1,h4 3 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨28,h0 2 e0,h2 0 e1,h3 3 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨29,h0 1 e0,h2 0 e1,h4 4 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨30,h0 1 e0,h2 1 e1,h3 3 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨31,h0 2 e0,h2 2 e1,h4 4 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨32,h0 1 e0,h2 2 e1,h3 3 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨33,h0 2 e0,h2 1 e1,h4 4 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨34,h0 1 e0,h2 3 e1,h3 3 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨35,h0 2 e0,h2 3 e1,h4 4 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨36,h0 3 e0,h2 1 e1,h3 3 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨37,h0 3 e0,h2 2 e1,h4 4 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨38,h0 2 e0,h2 1 e1,h4 1 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨39,h0 1 e0,h2 2 e1,h3 4 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨40,h0 2 e0,h2 2 e1,h4 1 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨41,h0 1 e0,h2 1 e1,h3 4 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨42,h0 3 e0,h2 2 e1,h4 1 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨43,h0 3 e0,h2 1 e1,h3 4 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨44,h0 3 e0,h2 0 e1,h3 0 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨45,h0 3 e0,h2 0 e1,h4 0 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨46,h0 0 e0,h2 3 e1,h3 0 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨47,h0 0 e0,h2 3 e1,h4 0 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨48,h0 3 e0,h2 3 e1,h3 0 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨49,h0 3 e0,h2 3 e1,h4 0 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨50,h2 0 e0,h3 1 e1,h4 3 e2,h2 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨51,h2 0 e0,h3 2 e1,h4 2 e2,h2 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨52,h0 0 e0,h3 1 e1,h4 4 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨53,h0 0 e0,h3 3 e1,h4 2 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨54,h0 0 e0,h2 3 e1,h3 2 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨55,h0 0 e0,h2 3 e1,h4 3 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨56,h0 3 e0,h2 3 e1,h3 2 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨57,h0 3 e0,h2 3 e1,h4 3 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨58,h0 3 e0,h2 0 e1,h3 3 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨59,h0 3 e0,h2 0 e1,h4 4 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨60,h0 0 e0,h2 1 e1,h3 2 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨61,h0 0 e0,h2 2 e1,h4 3 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨62,h0 0 e0,h1 2 e1,h2 0 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨63,h0 0 e0,h1 4 e1,h2 0 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨64,h0 0 e0,h1 3 e1,h2 0 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨65,h0 0 e0,h1 5 e1,h2 0 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨66,h0 1 e0,h2 0 e1,h3 3 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨67,h0 2 e0,h2 0 e1,h4 4 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨68,h0 3 e0,h2 3 e1,h3 3 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨69,h0 3 e0,h2 3 e1,h4 4 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨70,h0 2 e0,h2 3 e1,h3 0 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨71,h0 1 e0,h2 3 e1,h4 0 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨72,h0 1 e0,h3 1 e1,h4 2 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨73,h0 2 e0,h3 1 e1,h4 2 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨74,h0 2 e0,h2 3 e1,h3 2 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨75,h0 1 e0,h2 3 e1,h4 3 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨76,h0 2 e0,h2 3 e1,h3 3 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨77,h0 1 e0,h2 3 e1,h4 4 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨78,h1 0 e0,h2 0 e1,h4 1 e2,h1 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨79,h1 0 e0,h2 0 e1,h3 4 e2,h1 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨80,h1 1 e0,h2 0 e1,h4 1 e2,h1 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨81,h1 1 e0,h2 0 e1,h3 4 e2,h1 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨82,h1 6 e0,h2 0 e1,h4 1 e2,h1 6 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨83,h1 6 e0,h2 0 e1,h3 4 e2,h1 6 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨84,h0 0 e0,h3 1 e1,h4 2 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨85,h2 0 e0,h3 2 e1,h4 3 e2,h2 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨86,h0 0 e0,h3 3 e1,h4 4 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨87,h1 2 e0,h2 0 e1,h4 1 e2,h1 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨88,h1 4 e0,h2 0 e1,h3 4 e2,h1 4 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨89,h0 0 e0,h1 2 e1,h4 1 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨90,h0 0 e0,h1 4 e1,h3 4 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨91,h1 3 e0,h2 0 e1,h4 1 e2,h1 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨92,h1 5 e0,h2 0 e1,h3 4 e2,h1 5 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨93,h0 0 e0,h1 3 e1,h4 1 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨94,h0 0 e0,h1 5 e1,h3 4 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨95,h0 0 e0,h1 0 e1,h4 1 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨96,h0 0 e0,h1 0 e1,h3 4 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨97,h0 0 e0,h1 1 e1,h4 1 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨98,h0 0 e0,h1 1 e1,h3 4 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨99,h0 0 e0,h1 6 e1,h4 1 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨100,h0 0 e0,h1 6 e1,h3 4 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨101,h0 1 e0,h3 0 e1,h4 2 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨102,h0 2 e0,h3 1 e1,h4 0 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨103,h0 1 e0,h3 0 e1,h4 3 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨104,h0 2 e0,h3 2 e1,h4 0 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨105,h2 1 e0,h3 0 e1,h4 2 e2,h2 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨106,h2 2 e0,h3 1 e1,h4 0 e2,h2 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨107,h2 1 e0,h3 0 e1,h4 4 e2,h2 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨108,h2 2 e0,h3 3 e1,h4 0 e2,h2 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨109,h0 3 e0,h3 1 e1,h4 2 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨110,h1 2 e0,h2 0 e1,h3 4 e2,h1 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨111,h1 4 e0,h2 0 e1,h4 1 e2,h1 4 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨112,h0 0 e0,h1 2 e1,h3 4 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨113,h0 0 e0,h1 4 e1,h4 1 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨114,h1 3 e0,h2 0 e1,h3 4 e2,h1 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨115,h1 5 e0,h2 0 e1,h4 1 e2,h1 5 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨116,h0 0 e0,h1 3 e1,h3 4 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨117,h0 0 e0,h1 5 e1,h4 1 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨118,h0 0 e0,h1 0 e1,h2 0 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨119,h0 0 e0,h1 1 e1,h2 0 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨120,h0 0 e0,h1 6 e1,h2 0 e2,h0 0 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨121,h0 1 e0,h1 0 e1,h2 3 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨122,h0 2 e0,h1 0 e1,h2 3 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨123,h0 1 e0,h1 1 e1,h2 3 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨124,h0 2 e0,h1 1 e1,h2 3 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨125,h1 2 e0,h3 4 e1,h4 1 e2,h1 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨126,h1 4 e0,h3 4 e1,h4 1 e2,h1 4 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨127,h1 3 e0,h3 4 e1,h4 1 e2,h1 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨128,h1 5 e0,h3 4 e1,h4 1 e2,h1 5 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨129,h0 1 e0,h1 2 e1,h2 3 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨130,h0 2 e0,h1 4 e1,h2 3 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨131,h0 2 e0,h1 2 e1,h2 3 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨132,h0 1 e0,h1 4 e1,h2 3 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨133,h0 3 e0,h1 2 e1,h2 3 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨134,h0 3 e0,h1 4 e1,h2 3 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨135,h0 1 e0,h1 3 e1,h2 3 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨136,h0 2 e0,h1 5 e1,h2 3 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨137,h0 2 e0,h1 3 e1,h2 3 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨138,h0 1 e0,h1 5 e1,h2 3 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨139,h0 3 e0,h1 3 e1,h2 3 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨140,h0 3 e0,h1 5 e1,h2 3 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨141,h0 2 e0,h1 6 e1,h4 1 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨142,h0 1 e0,h1 6 e1,h3 4 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨143,h0 3 e0,h1 0 e1,h2 3 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨144,h0 3 e0,h1 1 e1,h2 3 e2,h0 3 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨145,h0 1 e0,h1 6 e1,h3 1 e2,h0 1 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨146,h0 2 e0,h1 6 e1,h4 2 e2,h0 2 e0⟩
  · rintro ⟨e0,e1,e2⟩
    exact no ⟨147,h1 6 e0,h3 4 e1,h4 1 e2,h1 6 e0⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨148,h1 6 e0,h2 3 e1,h3 1 e2,h4 1 e3⟩
  · rintro ⟨e0,e1,e2,e3⟩
    exact no ⟨149,h1 6 e0,h2 3 e1,h3 4 e2,h4 2 e3⟩

private def recognizes (k:Rule) : Bool :=
  let f := action k.a
  decide (move f zeroWord=zeroWord) && decide (move f usedChart=usedChart) &&
  (templates k.j).all fun w => decide (board w=zeroWord ∨ board w=move f (board (raw k.s0)) ∨ board w=move f (board (raw k.s1)) ∨ board w=move f (board (raw k.s2)) ∨ board w=move f (board (raw k.s3)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem genuine : ∀ i : Fin 150, recognizes (rules i)=true := by decide +kernel

def NoTemplate (P : List Nat) := ∀ t : D, Branch zeroWord usedChart t →
    ¬ (∀ m ∈ P, t.eval (input (board m))=true)

private theorem hitE {e u:S} {t : D} (h : Branch e u t) : t.eval (input e)=true := by
  obtain ⟨i,_,hit⟩ := h.exceptional
  obtain ⟨p,n,tr,sp,sn⟩ := (trace_iff t _ _).mp hit
  rw [ordinary_eval]
  exact (trace_iff t _ _).mpr ⟨p,n,tr,sp.trans (Finset.erase_subset _ _),sn⟩


theorem templates_suffice (blocked : ∀ j, NoTemplate (templates j)) : LocalCase zeroWord usedChart 15 := by
  classical
  intro t ht
  by_contra no
  obtain ⟨v0,v1,v2,v3,v4,took⟩ := escapeAll t ht no
  obtain ⟨tag,s0,s1,s2,s3⟩ := allChoices v0 v1 v2 v3 v4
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
def atoms : List Atom := [(1,true), (1,false), (2,true), (2,false), (3,true), (4,false), (5,true), (5,false), (6,true), (7,true), (7,false), (8,false), (9,true), (10,true), (10,false), (11,false)]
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
private def p0 : Fin 4 → Nat := ![585,686,1166,1702]
private def n0 : Fin 3 → Nat := ![207,678,1734]
private def bits0 : Fin 4 → Fin 3 → BitVec 16 := ![![5130,1434,17434],![4160,16,16464],![8192,8336,16],![12352,8192,64]]
theorem force0 : Forced ((List.ofFn p0).map board) ((List.ofFn n0).map board) := by
  apply gridClosed p0 n0 bits0 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5130 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1434 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17434 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4160 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16464 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8336 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12352 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 64 (f 3 2)=true := hit 3 2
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
private def p1 : Fin 4 → Nat := ![585,686,1196,1706]
private def n1 : Fin 3 → Nat := ![237,682,1768]
private def bits1 : Fin 4 → Fin 3 → BitVec 16 := ![![5256,1410,17536],![4097,4,16389],![8192,8198,4],![12297,8192,1]]
theorem force1 : Forced ((List.ofFn p1).map board) ((List.ofFn n1).map board) := by
  apply gridClosed p1 n1 bits1 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5256 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1410 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17536 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4097 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16389 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8198 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12297 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 1 (f 3 2)=true := hit 3 2
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p2 : Fin 4 → Nat := ![585,686,1254,1258]
private def n2 : Fin 3 → Nat := ![678,682,1250]
private def bits2 : Fin 4 → Fin 3 → BitVec 16 := ![![1434,1410,21650],![16,4,20500],![8448,8452,4],![8472,8448,16]]
theorem force2 : Forced ((List.ofFn p2).map board) ((List.ofFn n2).map board) := by
  apply gridClosed p2 n2 bits2 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1434 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1410 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21650 (f 0 2)=true := hit 0 2
  have h1_0 : flag 16 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20500 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8448 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8452 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8472 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8448 (f 3 1)=true := hit 3 1
  have h3_2 : flag 16 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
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
private def p3 : Fin 4 → Nat := ![585,686,1254,1706]
private def n3 : Fin 3 → Nat := ![238,682,1250]
private def bits3 : Fin 4 → Fin 3 → BitVec 16 := ![![5258,1410,21650],![4096,4,20500],![8192,8452,4],![12296,8192,4112]]
theorem force3 : Forced ((List.ofFn p3).map board) ((List.ofFn n3).map board) := by
  apply gridClosed p3 n3 bits3 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5258 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1410 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21650 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20500 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8452 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12296 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4112 (f 3 2)=true := hit 3 2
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
private def p4 : Fin 4 → Nat := ![585,686,1254,1738]
private def n4 : Fin 4 → Nat := ![238,714,1250,1734]
private def bits4 : Fin 4 → Fin 4 → BitVec 16 := ![![5258,1026,21650,17434],![4096,68,20500,16464],![8192,8260,4,64],![12424,8192,4240,24]]
theorem force4 : Forced ((List.ofFn p4).map board) ((List.ofFn n4).map board) := by
  apply gridClosed p4 n4 bits4 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5258 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1026 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21650 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17434 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 68 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20500 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16464 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8260 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h2_3 : flag 64 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12424 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4240 (f 3 2)=true := hit 3 2
  have h3_3 : flag 24 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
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
private def p5 : Fin 4 → Nat := ![585,686,1258,1764]
private def n5 : Fin 4 → Nat := ![235,740,1250,1768]
private def bits5 : Fin 4 → Fin 4 → BitVec 16 := ![![5250,1176,21650,17536],![4100,17,20500,16389],![8192,8217,16,1],![12294,8192,4102,4]]
theorem force5 : Forced ((List.ofFn p5).map board) ((List.ofFn n5).map board) := by
  apply gridClosed p5 n5 bits5 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5250 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21650 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17536 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4100 (f 1 0)=true := hit 1 0
  have h1_1 : flag 17 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20500 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16389 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8217 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16 (f 2 2)=true := hit 2 2
  have h2_3 : flag 1 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12294 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4102 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4 (f 3 3)=true := hit 3 3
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
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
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
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p6 : Fin 4 → Nat := ![585,716,1254,1258]
private def n6 : Fin 3 → Nat := ![709,712,1250]
private def bits6 : Fin 4 → Fin 3 → BitVec 16 := ![![1048,1024,21650],![16,4,20630],![8257,8261,4],![8281,8257,16]]
theorem force6 : Forced ((List.ofFn p6).map board) ((List.ofFn n6).map board) := by
  apply gridClosed p6 n6 bits6 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1048 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1024 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21650 (f 0 2)=true := hit 0 2
  have h1_0 : flag 16 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20630 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8257 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8261 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8281 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8257 (f 3 1)=true := hit 3 1
  have h3_2 : flag 16 (f 3 2)=true := hit 3 2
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
private def p7 : Fin 4 → Nat := ![585,716,1254,1706]
private def n7 : Fin 4 → Nat := ![205,709,712,1250]
private def bits7 : Fin 4 → Fin 4 → BitVec 16 := ![![5128,1048,1024,21650],![4096,16,4,20630],![8257,8257,8261,4],![12361,8281,8257,4112]]
theorem force7 : Forced ((List.ofFn p7).map board) ((List.ofFn n7).map board) := by
  apply gridClosed p7 n7 bits7 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5128 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1048 (f 0 1)=true := hit 0 1
  have h0_2 : flag 1024 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21650 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 4 (f 1 2)=true := hit 1 2
  have h1_3 : flag 20630 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8257 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8257 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8261 (f 2 2)=true := hit 2 2
  have h2_3 : flag 4 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12361 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8281 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8257 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4112 (f 3 3)=true := hit 3 3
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
private def p8 : Fin 4 → Nat := ![585,716,1258,1764]
private def n8 : Fin 8 → Nat := ![205,586,709,712,740,1250,1636,1736]
private def bits8 : Fin 4 → Fin 8 → BitVec 16 := ![![5128,2,1048,1024,1176,21650,16536,17408],![4096,518,16,4,144,20630,17040,16388],![8265,8768,8281,8257,8217,16,537,65],![12352,8774,8256,8260,8192,4102,512,68]]
theorem force8 : Forced ((List.ofFn p8).map board) ((List.ofFn n8).map board) := by
  apply gridClosed p8 n8 bits8 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5128 (f 0 0)=true := hit 0 0
  have h0_1 : flag 2 (f 0 1)=true := hit 0 1
  have h0_2 : flag 1048 (f 0 2)=true := hit 0 2
  have h0_3 : flag 1024 (f 0 3)=true := hit 0 3
  have h0_4 : flag 1176 (f 0 4)=true := hit 0 4
  have h0_5 : flag 21650 (f 0 5)=true := hit 0 5
  have h0_6 : flag 16536 (f 0 6)=true := hit 0 6
  have h0_7 : flag 17408 (f 0 7)=true := hit 0 7
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 518 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16 (f 1 2)=true := hit 1 2
  have h1_3 : flag 4 (f 1 3)=true := hit 1 3
  have h1_4 : flag 144 (f 1 4)=true := hit 1 4
  have h1_5 : flag 20630 (f 1 5)=true := hit 1 5
  have h1_6 : flag 17040 (f 1 6)=true := hit 1 6
  have h1_7 : flag 16388 (f 1 7)=true := hit 1 7
  have h2_0 : flag 8265 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8768 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8281 (f 2 2)=true := hit 2 2
  have h2_3 : flag 8257 (f 2 3)=true := hit 2 3
  have h2_4 : flag 8217 (f 2 4)=true := hit 2 4
  have h2_5 : flag 16 (f 2 5)=true := hit 2 5
  have h2_6 : flag 537 (f 2 6)=true := hit 2 6
  have h2_7 : flag 65 (f 2 7)=true := hit 2 7
  have h3_0 : flag 12352 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8774 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8256 (f 3 2)=true := hit 3 2
  have h3_3 : flag 8260 (f 3 3)=true := hit 3 3
  have h3_4 : flag 8192 (f 3 4)=true := hit 3 4
  have h3_5 : flag 4102 (f 3 5)=true := hit 3 5
  have h3_6 : flag 512 (f 3 6)=true := hit 3 6
  have h3_7 : flag 68 (f 3 7)=true := hit 3 7
  have r0_0_1_5 := rect 0 0 1 5
  have r0_5_1_0 := rect 0 5 1 0
  have r0_1_1_5 := rect 0 1 1 5
  have r0_5_1_1 := rect 0 5 1 1
  have r0_2_1_4 := rect 0 2 1 4
  have r0_4_1_2 := rect 0 4 1 2
  have r0_2_1_5 := rect 0 2 1 5
  have r0_5_1_2 := rect 0 5 1 2
  have r0_2_1_6 := rect 0 2 1 6
  have r0_6_1_2 := rect 0 6 1 2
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
  have r0_0_2_6 := rect 0 0 2 6
  have r0_6_2_0 := rect 0 6 2 0
  have r0_2_2_4 := rect 0 2 2 4
  have r0_4_2_2 := rect 0 4 2 2
  have r0_2_2_5 := rect 0 2 2 5
  have r0_5_2_2 := rect 0 5 2 2
  have r0_2_2_6 := rect 0 2 2 6
  have r0_6_2_2 := rect 0 6 2 2
  have r0_4_2_5 := rect 0 4 2 5
  have r0_5_2_4 := rect 0 5 2 4
  have r0_4_2_6 := rect 0 4 2 6
  have r0_6_2_4 := rect 0 6 2 4
  have r0_5_2_6 := rect 0 5 2 6
  have r0_6_2_5 := rect 0 6 2 5
  have r0_0_3_5 := rect 0 0 3 5
  have r0_5_3_0 := rect 0 5 3 0
  have r0_1_3_5 := rect 0 1 3 5
  have r0_5_3_1 := rect 0 5 3 1
  have r1_1_2_6 := rect 1 1 2 6
  have r1_6_2_1 := rect 1 6 2 1
  have r1_2_2_4 := rect 1 2 2 4
  have r1_4_2_2 := rect 1 4 2 2
  have r1_2_2_5 := rect 1 2 2 5
  have r1_5_2_2 := rect 1 5 2 2
  have r1_2_2_6 := rect 1 2 2 6
  have r1_6_2_2 := rect 1 6 2 2
  have r1_4_2_5 := rect 1 4 2 5
  have r1_5_2_4 := rect 1 5 2 4
  have r1_4_2_6 := rect 1 4 2 6
  have r1_6_2_4 := rect 1 6 2 4
  have r1_5_2_6 := rect 1 5 2 6
  have r1_6_2_5 := rect 1 6 2 5
  have r1_0_3_5 := rect 1 0 3 5
  have r1_5_3_0 := rect 1 5 3 0
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r1_1_3_5 := rect 1 1 3 5
  have r1_5_3_1 := rect 1 5 3 1
  have r1_1_3_6 := rect 1 1 3 6
  have r1_6_3_1 := rect 1 6 3 1
  have r1_1_3_7 := rect 1 1 3 7
  have r1_7_3_1 := rect 1 7 3 1
  have r1_3_3_5 := rect 1 3 3 5
  have r1_5_3_3 := rect 1 5 3 3
  have r1_3_3_7 := rect 1 3 3 7
  have r1_7_3_3 := rect 1 7 3 3
  have r1_5_3_7 := rect 1 5 3 7
  have r1_7_3_5 := rect 1 7 3 5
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
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  have r2_1_3_3 := rect 2 1 3 3
  have r2_3_3_1 := rect 2 3 3 1
  have r2_1_3_4 := rect 2 1 3 4
  have r2_4_3_1 := rect 2 4 3 1
  have r2_1_3_6 := rect 2 1 3 6
  have r2_6_3_1 := rect 2 6 3 1
  have r2_1_3_7 := rect 2 1 3 7
  have r2_7_3_1 := rect 2 7 3 1
  have r2_2_3_3 := rect 2 2 3 3
  have r2_3_3_2 := rect 2 3 3 2
  have r2_2_3_4 := rect 2 2 3 4
  have r2_4_3_2 := rect 2 4 3 2
  have r2_2_3_7 := rect 2 2 3 7
  have r2_7_3_2 := rect 2 7 3 2
  have r2_3_3_4 := rect 2 3 3 4
  have r2_4_3_3 := rect 2 4 3 3
  have r2_3_3_7 := rect 2 3 3 7
  have r2_7_3_3 := rect 2 7 3 3
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p9 : Fin 4 → Nat := ![585,718,1196,1706]
private def n9 : Fin 4 → Nat := ![237,714,1165,1768]
private def bits9 : Fin 4 → Fin 4 → BitVec 16 := ![![5256,1026,21768,17536],![4225,4,20737,16517],![8192,8262,64,4],![12297,8256,4169,1]]
theorem force9 : Forced ((List.ofFn p9).map board) ((List.ofFn n9).map board) := by
  apply gridClosed p9 n9 bits9 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5256 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1026 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17536 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4225 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20737 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16517 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8262 (f 2 1)=true := hit 2 1
  have h2_2 : flag 64 (f 2 2)=true := hit 2 2
  have h2_3 : flag 4 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12297 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8256 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4169 (f 3 2)=true := hit 3 2
  have h3_3 : flag 1 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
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
private def p10 : Fin 4 → Nat := ![585,718,1254,1258]
private def n10 : Fin 3 → Nat := ![711,714,1250]
private def bits10 : Fin 4 → Fin 3 → BitVec 16 := ![![1050,1026,21650],![16,4,20628],![8256,8260,4],![8280,8256,16]]
theorem force10 : Forced ((List.ofFn p10).map board) ((List.ofFn n10).map board) := by
  apply gridClosed p10 n10 bits10 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1050 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1026 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21650 (f 0 2)=true := hit 0 2
  have h1_0 : flag 16 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20628 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8256 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8260 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8280 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8256 (f 3 1)=true := hit 3 1
  have h3_2 : flag 16 (f 3 2)=true := hit 3 2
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
private def p11 : Fin 4 → Nat := ![585,718,1254,1706]
private def n11 : Fin 4 → Nat := ![207,711,714,1250]
private def bits11 : Fin 4 → Fin 4 → BitVec 16 := ![![5130,1050,1026,21650],![4096,16,4,20628],![8256,8256,8260,4],![12360,8280,8256,4112]]
theorem force11 : Forced ((List.ofFn p11).map board) ((List.ofFn n11).map board) := by
  apply gridClosed p11 n11 bits11 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5130 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1050 (f 0 1)=true := hit 0 1
  have h0_2 : flag 1026 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21650 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 4 (f 1 2)=true := hit 1 2
  have h1_3 : flag 20628 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8256 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8256 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8260 (f 2 2)=true := hit 2 2
  have h2_3 : flag 4 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12360 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8280 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8256 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4112 (f 3 3)=true := hit 3 3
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
private def p12 : Fin 4 → Nat := ![585,718,1254,1738]
private def n12 : Fin 3 → Nat := ![238,714,1250]
private def bits12 : Fin 4 → Fin 3 → BitVec 16 := ![![5258,1026,21650],![4224,4,20628],![8192,8260,4],![12424,8192,4240]]
theorem force12 : Forced ((List.ofFn p12).map board) ((List.ofFn n12).map board) := by
  apply gridClosed p12 n12 bits12 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5258 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1026 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21650 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4224 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20628 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8260 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12424 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4240 (f 3 2)=true := hit 3 2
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
private def p13 : Fin 4 → Nat := ![585,718,1258,1764]
private def n13 : Fin 4 → Nat := ![714,740,1733,1768]
private def bits13 : Fin 4 → Fin 4 → BitVec 16 := ![![1026,1176,17432,17536],![4,145,16401,16517],![8256,8217,89,1],![8262,8192,64,4]]
theorem force13 : Forced ((List.ofFn p13).map board) ((List.ofFn n13).map board) := by
  apply gridClosed p13 n13 bits13 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1026 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17432 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17536 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4 (f 1 0)=true := hit 1 0
  have h1_1 : flag 145 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16401 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16517 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8256 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8217 (f 2 1)=true := hit 2 1
  have h2_2 : flag 89 (f 2 2)=true := hit 2 2
  have h2_3 : flag 1 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8262 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 64 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4 (f 3 3)=true := hit 3 3
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p14 : Fin 4 → Nat := ![585,748,1166,1702]
private def n14 : Fin 4 → Nat := ![207,740,1165,1734]
private def bits14 : Fin 4 → Fin 4 → BitVec 16 := ![![5130,1176,21768,17434],![4162,16,20800,16466],![8192,8337,1,16],![12352,8193,4161,64]]
theorem force14 : Forced ((List.ofFn p14).map board) ((List.ofFn n14).map board) := by
  apply gridClosed p14 n14 bits14 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5130 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17434 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4162 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20800 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16466 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8337 (f 2 1)=true := hit 2 1
  have h2_2 : flag 1 (f 2 2)=true := hit 2 2
  have h2_3 : flag 16 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12352 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8193 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4161 (f 3 2)=true := hit 3 2
  have h3_3 : flag 64 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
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
private def p15 : Fin 4 → Nat := ![585,748,1254,1258]
private def n15 : Fin 3 → Nat := ![740,744,1250]
private def bits15 : Fin 4 → Fin 3 → BitVec 16 := ![![1176,1152,21650],![16,4,20502],![8193,8197,4],![8217,8193,16]]
theorem force15 : Forced ((List.ofFn p15).map board) ((List.ofFn n15).map board) := by
  apply gridClosed p15 n15 bits15 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1176 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1152 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21650 (f 0 2)=true := hit 0 2
  have h1_0 : flag 16 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20502 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8193 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8197 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8217 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8193 (f 3 1)=true := hit 3 1
  have h3_2 : flag 16 (f 3 2)=true := hit 3 2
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
private def p16 : Fin 4 → Nat := ![585,748,1254,1706]
private def n16 : Fin 4 → Nat := ![237,740,744,1250]
private def bits16 : Fin 4 → Fin 4 → BitVec 16 := ![![5256,1176,1152,21650],![4096,16,4,20502],![8193,8193,8197,4],![12297,8217,8193,4112]]
theorem force16 : Forced ((List.ofFn p16).map board) ((List.ofFn n16).map board) := by
  apply gridClosed p16 n16 bits16 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5256 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 1152 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21650 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 4 (f 1 2)=true := hit 1 2
  have h1_3 : flag 20502 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8193 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8193 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8197 (f 2 2)=true := hit 2 2
  have h2_3 : flag 4 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12297 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8217 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8193 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4112 (f 3 3)=true := hit 3 3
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
private def p17 : Fin 4 → Nat := ![585,748,1254,1738]
private def n17 : Fin 4 → Nat := ![714,740,1731,1736]
private def bits17 : Fin 4 → Fin 4 → BitVec 16 := ![![1026,1176,17426,17408],![70,16,16470,16452],![8260,8193,68,69],![8192,8345,16,1]]
theorem force17 : Forced ((List.ofFn p17).map board) ((List.ofFn n17).map board) := by
  apply gridClosed p17 n17 bits17 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1026 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17426 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17408 (f 0 3)=true := hit 0 3
  have h1_0 : flag 70 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16470 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16452 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8260 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8193 (f 2 1)=true := hit 2 1
  have h2_2 : flag 68 (f 2 2)=true := hit 2 2
  have h2_3 : flag 69 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8192 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8345 (f 3 1)=true := hit 3 1
  have h3_2 : flag 16 (f 3 2)=true := hit 3 2
  have h3_3 : flag 1 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r1_0_2_2 := rect 1 0 2 2
  have r1_2_2_0 := rect 1 2 2 0
  have r1_0_2_3 := rect 1 0 2 3
  have r1_3_2_0 := rect 1 3 2 0
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_1_3_2 := rect 1 1 3 2
  have r1_2_3_1 := rect 1 2 3 1
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_1_3_3 := rect 2 1 3 3
  have r2_3_3_1 := rect 2 3 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p18 : Fin 4 → Nat := ![585,748,1258,1764]
private def n18 : Fin 3 → Nat := ![235,740,1250]
private def bits18 : Fin 4 → Fin 3 → BitVec 16 := ![![5250,1176,21650],![4102,16,20502],![8192,8217,16],![12294,8192,4102]]
theorem force18 : Forced ((List.ofFn p18).map board) ((List.ofFn n18).map board) := by
  apply gridClosed p18 n18 bits18 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5250 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21650 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4102 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20502 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8217 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12294 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4102 (f 3 2)=true := hit 3 2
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
private def p19 : Fin 4 → Nat := ![585,1228,1258,1702]
private def n19 : Fin 4 → Nat := ![1165,1698,1733,1736]
private def bits19 : Fin 4 → Fin 4 → BitVec 16 := ![![21768,17810,17432,17408],![256,406,16,4],![329,272,89,65],![4161,4,65,69]]
theorem force19 : Forced ((List.ofFn p19).map board) ((List.ofFn n19).map board) := by
  apply gridClosed p19 n19 bits19 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 21768 (f 0 0)=true := hit 0 0
  have h0_1 : flag 17810 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17432 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17408 (f 0 3)=true := hit 0 3
  have h1_0 : flag 256 (f 1 0)=true := hit 1 0
  have h1_1 : flag 406 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16 (f 1 2)=true := hit 1 2
  have h1_3 : flag 4 (f 1 3)=true := hit 1 3
  have h2_0 : flag 329 (f 2 0)=true := hit 2 0
  have h2_1 : flag 272 (f 2 1)=true := hit 2 1
  have h2_2 : flag 89 (f 2 2)=true := hit 2 2
  have h2_3 : flag 65 (f 2 3)=true := hit 2 3
  have h3_0 : flag 4161 (f 3 0)=true := hit 3 0
  have h3_1 : flag 4 (f 3 1)=true := hit 3 1
  have h3_2 : flag 65 (f 3 2)=true := hit 3 2
  have h3_3 : flag 69 (f 3 3)=true := hit 3 3
  have r0_0_1_1 := rect 0 0 1 1
  have r0_1_1_0 := rect 0 1 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r1_0_2_1 := rect 1 0 2 1
  have r1_1_2_0 := rect 1 1 2 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_0_3_3 := rect 2 0 3 3
  have r2_3_3_0 := rect 2 3 3 0
  have r2_2_3_3 := rect 2 2 3 3
  have r2_3_3_2 := rect 2 3 3 2
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p20 : Fin 4 → Nat := ![585,1228,1702,1706]
private def n20 : Fin 3 → Nat := ![1698,1733,1736]
private def bits20 : Fin 4 → Fin 3 → BitVec 16 := ![![17810,17432,17408],![406,16,4],![4,65,69],![16,89,65]]
theorem force20 : Forced ((List.ofFn p20).map board) ((List.ofFn n20).map board) := by
  apply gridClosed p20 n20 bits20 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 17810 (f 0 0)=true := hit 0 0
  have h0_1 : flag 17432 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17408 (f 0 2)=true := hit 0 2
  have h1_0 : flag 406 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 4 (f 1 2)=true := hit 1 2
  have h2_0 : flag 4 (f 2 0)=true := hit 2 0
  have h2_1 : flag 65 (f 2 1)=true := hit 2 1
  have h2_2 : flag 69 (f 2 2)=true := hit 2 2
  have h3_0 : flag 16 (f 3 0)=true := hit 3 0
  have h3_1 : flag 89 (f 3 1)=true := hit 3 1
  have h3_2 : flag 65 (f 3 2)=true := hit 3 2
  have r0_0_1_1 := rect 0 0 1 1
  have r0_1_1_0 := rect 0 1 1 0
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r1_0_2_2 := rect 1 0 2 2
  have r1_2_2_0 := rect 1 2 2 0
  have r1_0_3_1 := rect 1 0 3 1
  have r1_1_3_0 := rect 1 1 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p21 : Fin 4 → Nat := ![585,1228,1706,1764]
private def n21 : Fin 7 → Nat := ![586,740,1165,1636,1698,1733,1736]
private def bits21 : Fin 4 → Fin 7 → BitVec 16 := ![![2,1176,21768,16536,17810,17432,17408],![8710,8336,256,656,406,16,4],![8768,8217,4169,537,16,89,65],![8774,8192,4416,512,262,64,68]]
theorem force21 : Forced ((List.ofFn p21).map board) ((List.ofFn n21).map board) := by
  apply gridClosed p21 n21 bits21 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 2 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h0_3 : flag 16536 (f 0 3)=true := hit 0 3
  have h0_4 : flag 17810 (f 0 4)=true := hit 0 4
  have h0_5 : flag 17432 (f 0 5)=true := hit 0 5
  have h0_6 : flag 17408 (f 0 6)=true := hit 0 6
  have h1_0 : flag 8710 (f 1 0)=true := hit 1 0
  have h1_1 : flag 8336 (f 1 1)=true := hit 1 1
  have h1_2 : flag 256 (f 1 2)=true := hit 1 2
  have h1_3 : flag 656 (f 1 3)=true := hit 1 3
  have h1_4 : flag 406 (f 1 4)=true := hit 1 4
  have h1_5 : flag 16 (f 1 5)=true := hit 1 5
  have h1_6 : flag 4 (f 1 6)=true := hit 1 6
  have h2_0 : flag 8768 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8217 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4169 (f 2 2)=true := hit 2 2
  have h2_3 : flag 537 (f 2 3)=true := hit 2 3
  have h2_4 : flag 16 (f 2 4)=true := hit 2 4
  have h2_5 : flag 89 (f 2 5)=true := hit 2 5
  have h2_6 : flag 65 (f 2 6)=true := hit 2 6
  have h3_0 : flag 8774 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4416 (f 3 2)=true := hit 3 2
  have h3_3 : flag 512 (f 3 3)=true := hit 3 3
  have h3_4 : flag 262 (f 3 4)=true := hit 3 4
  have h3_5 : flag 64 (f 3 5)=true := hit 3 5
  have h3_6 : flag 68 (f 3 6)=true := hit 3 6
  have r0_0_1_4 := rect 0 0 1 4
  have r0_4_1_0 := rect 0 4 1 0
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_1_1_4 := rect 0 1 1 4
  have r0_4_1_1 := rect 0 4 1 1
  have r0_1_1_5 := rect 0 1 1 5
  have r0_5_1_1 := rect 0 5 1 1
  have r0_2_1_4 := rect 0 2 1 4
  have r0_4_1_2 := rect 0 4 1 2
  have r0_3_1_4 := rect 0 3 1 4
  have r0_4_1_3 := rect 0 4 1 3
  have r0_3_1_5 := rect 0 3 1 5
  have r0_5_1_3 := rect 0 5 1 3
  have r0_4_1_5 := rect 0 4 1 5
  have r0_5_1_4 := rect 0 5 1 4
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_1_2_4 := rect 0 1 2 4
  have r0_4_2_1 := rect 0 4 2 1
  have r0_1_2_5 := rect 0 1 2 5
  have r0_5_2_1 := rect 0 5 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_2_2_5 := rect 0 2 2 5
  have r0_5_2_2 := rect 0 5 2 2
  have r0_3_2_4 := rect 0 3 2 4
  have r0_4_2_3 := rect 0 4 2 3
  have r0_3_2_5 := rect 0 3 2 5
  have r0_5_2_3 := rect 0 5 2 3
  have r0_4_2_5 := rect 0 4 2 5
  have r0_5_2_4 := rect 0 5 2 4
  have r0_0_3_4 := rect 0 0 3 4
  have r0_4_3_0 := rect 0 4 3 0
  have r0_2_3_4 := rect 0 2 3 4
  have r0_4_3_2 := rect 0 4 3 2
  have r1_0_2_1 := rect 1 0 2 1
  have r1_1_2_0 := rect 1 1 2 0
  have r1_0_2_3 := rect 1 0 2 3
  have r1_3_2_0 := rect 1 3 2 0
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_1_2_4 := rect 1 1 2 4
  have r1_4_2_1 := rect 1 4 2 1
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
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r1_0_3_4 := rect 1 0 3 4
  have r1_4_3_0 := rect 1 4 3 0
  have r1_0_3_6 := rect 1 0 3 6
  have r1_6_3_0 := rect 1 6 3 0
  have r1_2_3_4 := rect 1 2 3 4
  have r1_4_3_2 := rect 1 4 3 2
  have r1_4_3_6 := rect 1 4 3 6
  have r1_6_3_4 := rect 1 6 3 4
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_0_3_3 := rect 2 0 3 3
  have r2_3_3_0 := rect 2 3 3 0
  have r2_0_3_5 := rect 2 0 3 5
  have r2_5_3_0 := rect 2 5 3 0
  have r2_0_3_6 := rect 2 0 3 6
  have r2_6_3_0 := rect 2 6 3 0
  have r2_2_3_5 := rect 2 2 3 5
  have r2_5_3_2 := rect 2 5 3 2
  have r2_2_3_6 := rect 2 2 3 6
  have r2_6_3_2 := rect 2 6 3 2
  have r2_5_3_6 := rect 2 5 3 6
  have r2_6_3_5 := rect 2 6 3 5
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p22 : Fin 4 → Nat := ![585,686,1166,1764]
private def n22 : Fin 4 → Nat := ![207,740,1165,1734]
private def bits22 : Fin 4 → Fin 4 → BitVec 16 := ![![5130,1176,21768,17434],![4160,17,20545,16464],![8192,8337,1,16],![12354,8192,4416,66]]
theorem force22 : Forced ((List.ofFn p22).map board) ((List.ofFn n22).map board) := by
  apply gridClosed p22 n22 bits22 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5130 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17434 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4160 (f 1 0)=true := hit 1 0
  have h1_1 : flag 17 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20545 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16464 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8337 (f 2 1)=true := hit 2 1
  have h2_2 : flag 1 (f 2 2)=true := hit 2 2
  have h2_3 : flag 16 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12354 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4416 (f 3 2)=true := hit 3 2
  have h3_3 : flag 66 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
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
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p23 : Fin 4 → Nat := ![585,686,1196,1738]
private def n23 : Fin 6 → Nat := ![238,586,714,1165,1581,1768]
private def bits23 : Fin 4 → Fin 6 → BitVec 16 := ![![5258,2,1026,21768,16776,17536],![4096,580,68,20545,16897,16389],![8194,8774,8262,64,512,4],![12424,8704,8192,4361,905,129]]
theorem force23 : Forced ((List.ofFn p23).map board) ((List.ofFn n23).map board) := by
  apply gridClosed p23 n23 bits23 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5258 (f 0 0)=true := hit 0 0
  have h0_1 : flag 2 (f 0 1)=true := hit 0 1
  have h0_2 : flag 1026 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21768 (f 0 3)=true := hit 0 3
  have h0_4 : flag 16776 (f 0 4)=true := hit 0 4
  have h0_5 : flag 17536 (f 0 5)=true := hit 0 5
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 580 (f 1 1)=true := hit 1 1
  have h1_2 : flag 68 (f 1 2)=true := hit 1 2
  have h1_3 : flag 20545 (f 1 3)=true := hit 1 3
  have h1_4 : flag 16897 (f 1 4)=true := hit 1 4
  have h1_5 : flag 16389 (f 1 5)=true := hit 1 5
  have h2_0 : flag 8194 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8774 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8262 (f 2 2)=true := hit 2 2
  have h2_3 : flag 64 (f 2 3)=true := hit 2 3
  have h2_4 : flag 512 (f 2 4)=true := hit 2 4
  have h2_5 : flag 4 (f 2 5)=true := hit 2 5
  have h3_0 : flag 12424 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8704 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8192 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4361 (f 3 3)=true := hit 3 3
  have h3_4 : flag 905 (f 3 4)=true := hit 3 4
  have h3_5 : flag 129 (f 3 5)=true := hit 3 5
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_3_1_4 := rect 0 3 1 4
  have r0_4_1_3 := rect 0 4 1 3
  have r0_3_1_5 := rect 0 3 1 5
  have r0_5_1_3 := rect 0 5 1 3
  have r0_4_1_5 := rect 0 4 1 5
  have r0_5_1_4 := rect 0 5 1 4
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_0_3_4 := rect 0 0 3 4
  have r0_4_3_0 := rect 0 4 3 0
  have r0_0_3_5 := rect 0 0 3 5
  have r0_5_3_0 := rect 0 5 3 0
  have r0_3_3_4 := rect 0 3 3 4
  have r0_4_3_3 := rect 0 4 3 3
  have r0_4_3_5 := rect 0 4 3 5
  have r0_5_3_4 := rect 0 5 3 4
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_1_2_4 := rect 1 1 2 4
  have r1_4_2_1 := rect 1 4 2 1
  have r1_1_2_5 := rect 1 1 2 5
  have r1_5_2_1 := rect 1 5 2 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_2_2_5 := rect 1 2 2 5
  have r1_5_2_2 := rect 1 5 2 2
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r1_1_3_4 := rect 1 1 3 4
  have r1_4_3_1 := rect 1 4 3 1
  have r1_3_3_4 := rect 1 3 3 4
  have r1_4_3_3 := rect 1 4 3 3
  have r1_3_3_5 := rect 1 3 3 5
  have r1_5_3_3 := rect 1 5 3 3
  have r1_4_3_5 := rect 1 4 3 5
  have r1_5_3_4 := rect 1 5 3 4
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  have r2_1_3_4 := rect 2 1 3 4
  have r2_4_3_1 := rect 2 4 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p24 : Fin 4 → Nat := ![585,686,1738,1764]
private def n24 : Fin 4 → Nat := ![714,740,1731,1736]
private def bits24 : Fin 4 → Fin 4 → BitVec 16 := ![![1026,1176,17426,17408],![68,17,16468,16453],![8192,8345,16,1],![8262,8192,70,68]]
theorem force24 : Forced ((List.ofFn p24).map board) ((List.ofFn n24).map board) := by
  apply gridClosed p24 n24 bits24 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1026 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17426 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17408 (f 0 3)=true := hit 0 3
  have h1_0 : flag 68 (f 1 0)=true := hit 1 0
  have h1_1 : flag 17 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16468 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16453 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8345 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16 (f 2 2)=true := hit 2 2
  have h2_3 : flag 1 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8262 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 70 (f 3 2)=true := hit 3 2
  have h3_3 : flag 68 (f 3 3)=true := hit 3 3
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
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
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p25 : Fin 4 → Nat := ![585,716,1166,1614]
private def n25 : Fin 4 → Nat := ![207,588,1165,1551]
private def bits25 : Fin 4 → Fin 4 → BitVec 16 := ![![5130,8,21768,16650],![4098,512,20736,17154],![8192,8705,1,512],![13312,8193,5377,256]]
theorem force25 : Forced ((List.ofFn p25).map board) ((List.ofFn n25).map board) := by
  apply gridClosed p25 n25 bits25 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5130 (f 0 0)=true := hit 0 0
  have h0_1 : flag 8 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h0_3 : flag 16650 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4098 (f 1 0)=true := hit 1 0
  have h1_1 : flag 512 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20736 (f 1 2)=true := hit 1 2
  have h1_3 : flag 17154 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8705 (f 2 1)=true := hit 2 1
  have h2_2 : flag 1 (f 2 2)=true := hit 2 2
  have h2_3 : flag 512 (f 2 3)=true := hit 2 3
  have h3_0 : flag 13312 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8193 (f 3 1)=true := hit 3 1
  have h3_2 : flag 5377 (f 3 2)=true := hit 3 2
  have h3_3 : flag 256 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p26 : Fin 4 → Nat := ![585,716,1196,1644]
private def n26 : Fin 4 → Nat := ![237,588,1165,1581]
private def bits26 : Fin 4 → Fin 4 → BitVec 16 := ![![5256,8,21768,16776],![4224,512,20736,17280],![8192,8768,64,512],![13312,8256,5440,256]]
theorem force26 : Forced ((List.ofFn p26).map board) ((List.ofFn n26).map board) := by
  apply gridClosed p26 n26 bits26 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5256 (f 0 0)=true := hit 0 0
  have h0_1 : flag 8 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h0_3 : flag 16776 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4224 (f 1 0)=true := hit 1 0
  have h1_1 : flag 512 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20736 (f 1 2)=true := hit 1 2
  have h1_3 : flag 17280 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8768 (f 2 1)=true := hit 2 1
  have h2_2 : flag 64 (f 2 2)=true := hit 2 2
  have h2_3 : flag 512 (f 2 3)=true := hit 2 3
  have h3_0 : flag 13312 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8256 (f 3 1)=true := hit 3 1
  have h3_2 : flag 5440 (f 3 2)=true := hit 3 2
  have h3_3 : flag 256 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p27 : Fin 4 → Nat := ![585,718,1196,1738]
private def n27 : Fin 3 → Nat := ![237,714,1768]
private def bits27 : Fin 4 → Fin 3 → BitVec 16 := ![![5256,1026,17536],![4225,4,16517],![8192,8262,4],![12425,8192,129]]
theorem force27 : Forced ((List.ofFn p27).map board) ((List.ofFn n27).map board) := by
  apply gridClosed p27 n27 bits27 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5256 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1026 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17536 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4225 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16517 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8262 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12425 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 129 (f 3 2)=true := hit 3 2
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
private def p28 : Fin 4 → Nat := ![585,718,1738,1764]
private def n28 : Fin 3 → Nat := ![714,740,1768]
private def bits28 : Fin 4 → Fin 3 → BitVec 16 := ![![1026,1176,17536],![4,145,16517],![8192,8345,129],![8262,8192,4]]
theorem force28 : Forced ((List.ofFn p28).map board) ((List.ofFn n28).map board) := by
  apply gridClosed p28 n28 bits28 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1026 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17536 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4 (f 1 0)=true := hit 1 0
  have h1_1 : flag 145 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16517 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8345 (f 2 1)=true := hit 2 1
  have h2_2 : flag 129 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8262 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4 (f 3 2)=true := hit 3 2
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
private def p29 : Fin 4 → Nat := ![585,748,1166,1764]
private def n29 : Fin 3 → Nat := ![207,740,1734]
private def bits29 : Fin 4 → Fin 3 → BitVec 16 := ![![5130,1176,17434],![4162,16,16466],![8192,8337,16],![12354,8192,66]]
theorem force29 : Forced ((List.ofFn p29).map board) ((List.ofFn n29).map board) := by
  apply gridClosed p29 n29 bits29 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5130 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17434 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4162 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16466 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8337 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12354 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 66 (f 3 2)=true := hit 3 2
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
private def p30 : Fin 4 → Nat := ![585,718,1196,1258]
private def n30 : Fin 4 → Nat := ![237,714,1165,1768]
private def bits30 : Fin 4 → Fin 4 → BitVec 16 := ![![5256,1026,21768,17536],![4225,4,20737,16517],![8192,8262,64,4],![8201,8256,329,1]]
theorem force30 : Forced ((List.ofFn p30).map board) ((List.ofFn n30).map board) := by
  apply gridClosed p30 n30 bits30 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5256 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1026 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17536 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4225 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20737 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16517 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8262 (f 2 1)=true := hit 2 1
  have h2_2 : flag 64 (f 2 2)=true := hit 2 2
  have h2_3 : flag 4 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8201 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8256 (f 3 1)=true := hit 3 1
  have h3_2 : flag 329 (f 3 2)=true := hit 3 2
  have h3_3 : flag 1 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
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
private def p31 : Fin 4 → Nat := ![585,742,1166,1196]
private def n31 : Fin 3 → Nat := ![711,740,1165]
private def bits31 : Fin 4 → Fin 3 → BitVec 16 := ![![1050,1176,21768],![64,1,20801],![8208,8337,1],![8274,8208,64]]
theorem force31 : Forced ((List.ofFn p31).map board) ((List.ofFn n31).map board) := by
  apply gridClosed p31 n31 bits31 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1050 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 64 (f 1 0)=true := hit 1 0
  have h1_1 : flag 1 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20801 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8208 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8337 (f 2 1)=true := hit 2 1
  have h2_2 : flag 1 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8274 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8208 (f 3 1)=true := hit 3 1
  have h3_2 : flag 64 (f 3 2)=true := hit 3 2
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
private def p32 : Fin 4 → Nat := ![585,746,1166,1196]
private def n32 : Fin 3 → Nat := ![714,744,1165]
private def bits32 : Fin 4 → Fin 3 → BitVec 16 := ![![1026,1152,21768],![64,1,20809],![8196,8325,1],![8262,8196,64]]
theorem force32 : Forced ((List.ofFn p32).map board) ((List.ofFn n32).map board) := by
  apply gridClosed p32 n32 bits32 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1026 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1152 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 64 (f 1 0)=true := hit 1 0
  have h1_1 : flag 1 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20809 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8196 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8325 (f 2 1)=true := hit 2 1
  have h2_2 : flag 1 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8262 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8196 (f 3 1)=true := hit 3 1
  have h3_2 : flag 64 (f 3 2)=true := hit 3 2
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p33 : Fin 4 → Nat := ![585,748,1166,1254]
private def n33 : Fin 4 → Nat := ![207,740,1165,1734]
private def bits33 : Fin 4 → Fin 4 → BitVec 16 := ![![5130,1176,21768,17434],![4162,16,20800,16466],![8192,8337,1,16],![8256,8193,321,64]]
theorem force33 : Forced ((List.ofFn p33).map board) ((List.ofFn n33).map board) := by
  apply gridClosed p33 n33 bits33 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5130 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17434 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4162 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20800 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16466 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8337 (f 2 1)=true := hit 2 1
  have h2_2 : flag 1 (f 2 2)=true := hit 2 2
  have h2_3 : flag 16 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8256 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8193 (f 3 1)=true := hit 3 1
  have h3_2 : flag 321 (f 3 2)=true := hit 3 2
  have h3_3 : flag 64 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_3 := rect 0 1 2 3
  have r0_3_2_1 := rect 0 3 2 1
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
private def p34 : Fin 4 → Nat := ![585,748,1738,1764]
private def n34 : Fin 3 → Nat := ![714,740,1731]
private def bits34 : Fin 4 → Fin 3 → BitVec 16 := ![![1026,1176,17426],![70,16,16470],![8192,8345,16],![8262,8192,70]]
theorem force34 : Forced ((List.ofFn p34).map board) ((List.ofFn n34).map board) := by
  apply gridClosed p34 n34 bits34 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1026 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17426 (f 0 2)=true := hit 0 2
  have h1_0 : flag 70 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16470 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8345 (f 2 1)=true := hit 2 1
  have h2_2 : flag 16 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8262 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 70 (f 3 2)=true := hit 3 2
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
private def p35 : Fin 4 → Nat := ![585,686,1702,1738]
private def n35 : Fin 3 → Nat := ![678,714,1731]
private def bits35 : Fin 4 → Fin 3 → BitVec 16 := ![![1434,1026,17426],![16,68,16468],![8192,8260,68],![8600,8192,16]]
theorem force35 : Forced ((List.ofFn p35).map board) ((List.ofFn n35).map board) := by
  apply gridClosed p35 n35 bits35 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1434 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1026 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17426 (f 0 2)=true := hit 0 2
  have h1_0 : flag 16 (f 1 0)=true := hit 1 0
  have h1_1 : flag 68 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16468 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8260 (f 2 1)=true := hit 2 1
  have h2_2 : flag 68 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8600 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 16 (f 3 2)=true := hit 3 2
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
private def p36 : Fin 4 → Nat := ![585,716,1254,1612]
private def n36 : Fin 3 → Nat := ![238,588,1126]
private def bits36 : Fin 4 → Fin 3 → BitVec 16 := ![![5258,8,20634],![4226,512,21138],![8192,8769,512],![13442,8192,4242]]
theorem force36 : Forced ((List.ofFn p36).map board) ((List.ofFn n36).map board) := by
  apply gridClosed p36 n36 bits36 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5258 (f 0 0)=true := hit 0 0
  have h0_1 : flag 8 (f 0 1)=true := hit 0 1
  have h0_2 : flag 20634 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4226 (f 1 0)=true := hit 1 0
  have h1_1 : flag 512 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21138 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8769 (f 2 1)=true := hit 2 1
  have h2_2 : flag 512 (f 2 2)=true := hit 2 2
  have h3_0 : flag 13442 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4242 (f 3 2)=true := hit 3 2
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
private def p37 : Fin 4 → Nat := ![585,718,1702,1738]
private def n37 : Fin 3 → Nat := ![678,714,1698]
private def bits37 : Fin 4 → Fin 3 → BitVec 16 := ![![1434,1026,17810],![400,4,16788],![8192,8260,4],![8600,8192,400]]
theorem force37 : Forced ((List.ofFn p37).map board) ((List.ofFn n37).map board) := by
  apply gridClosed p37 n37 bits37 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1434 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1026 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17810 (f 0 2)=true := hit 0 2
  have h1_0 : flag 400 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16788 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8260 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8600 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 400 (f 3 2)=true := hit 3 2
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
private def p38 : Fin 4 → Nat := ![585,748,1702,1738]
private def n38 : Fin 4 → Nat := ![714,740,1731,1736]
private def bits38 : Fin 4 → Fin 4 → BitVec 16 := ![![1026,1176,17426,17408],![70,16,16470,16452],![8260,8193,68,69],![8192,8345,16,1]]
theorem force38 : Forced ((List.ofFn p38).map board) ((List.ofFn n38).map board) := by
  apply gridClosed p38 n38 bits38 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1026 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17426 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17408 (f 0 3)=true := hit 0 3
  have h1_0 : flag 70 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16470 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16452 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8260 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8193 (f 2 1)=true := hit 2 1
  have h2_2 : flag 68 (f 2 2)=true := hit 2 2
  have h2_3 : flag 69 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8192 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8345 (f 3 1)=true := hit 3 1
  have h3_2 : flag 16 (f 3 2)=true := hit 3 2
  have h3_3 : flag 1 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r1_0_2_2 := rect 1 0 2 2
  have r1_2_2_0 := rect 1 2 2 0
  have r1_0_2_3 := rect 1 0 2 3
  have r1_3_2_0 := rect 1 3 2 0
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_1_3_2 := rect 1 1 3 2
  have r1_2_3_1 := rect 1 2 3 1
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_1_3_3 := rect 2 1 3 3
  have r2_3_3_1 := rect 2 3 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p39 : Fin 4 → Nat := ![585,618,1166,1228]
private def n39 : Fin 3 → Nat := ![555,616,1165]
private def bits39 : Fin 4 → Fin 3 → BitVec 16 := ![![386,128,21768],![256,1,21833],![8836,8837,1],![9094,8836,256]]
theorem force39 : Forced ((List.ofFn p39).map board) ((List.ofFn n39).map board) := by
  apply gridClosed p39 n39 bits39 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 386 (f 0 0)=true := hit 0 0
  have h0_1 : flag 128 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 256 (f 1 0)=true := hit 1 0
  have h1_1 : flag 1 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21833 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8836 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8837 (f 2 1)=true := hit 2 1
  have h2_2 : flag 1 (f 2 2)=true := hit 2 2
  have h3_0 : flag 9094 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8836 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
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
private def p40 : Fin 4 → Nat := ![585,622,1166,1228]
private def n40 : Fin 3 → Nat := ![559,620,1165]
private def bits40 : Fin 4 → Fin 3 → BitVec 16 := ![![394,136,21768],![256,1,21825],![8832,8833,1],![9090,8832,256]]
theorem force40 : Forced ((List.ofFn p40).map board) ((List.ofFn n40).map board) := by
  apply gridClosed p40 n40 bits40 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 394 (f 0 0)=true := hit 0 0
  have h0_1 : flag 136 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 256 (f 1 0)=true := hit 1 0
  have h1_1 : flag 1 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21825 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8832 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8833 (f 2 1)=true := hit 2 1
  have h2_2 : flag 1 (f 2 2)=true := hit 2 2
  have h3_0 : flag 9090 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8832 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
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
private def p41 : Fin 4 → Nat := ![585,1166,1228,1762]
private def n41 : Fin 3 → Nat := ![1165,1698,1768]
private def bits41 : Fin 4 → Fin 3 → BitVec 16 := ![![21768,17810,17536],![1,148,133],![256,406,132],![4425,256,1]]
theorem force41 : Forced ((List.ofFn p41).map board) ((List.ofFn n41).map board) := by
  apply gridClosed p41 n41 bits41 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 21768 (f 0 0)=true := hit 0 0
  have h0_1 : flag 17810 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17536 (f 0 2)=true := hit 0 2
  have h1_0 : flag 1 (f 1 0)=true := hit 1 0
  have h1_1 : flag 148 (f 1 1)=true := hit 1 1
  have h1_2 : flag 133 (f 1 2)=true := hit 1 2
  have h2_0 : flag 256 (f 2 0)=true := hit 2 0
  have h2_1 : flag 406 (f 2 1)=true := hit 2 1
  have h2_2 : flag 132 (f 2 2)=true := hit 2 2
  have h3_0 : flag 4425 (f 3 0)=true := hit 3 0
  have h3_1 : flag 256 (f 3 1)=true := hit 3 1
  have h3_2 : flag 1 (f 3 2)=true := hit 3 2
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
private def p42 : Fin 4 → Nat := ![585,716,1196,1612]
private def n42 : Fin 3 → Nat := ![237,588,1581]
private def bits42 : Fin 4 → Fin 3 → BitVec 16 := ![![5256,8,16776],![4224,512,17280],![8192,8768,512],![13440,8192,384]]
theorem force42 : Forced ((List.ofFn p42).map board) ((List.ofFn n42).map board) := by
  apply gridClosed p42 n42 bits42 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5256 (f 0 0)=true := hit 0 0
  have h0_1 : flag 8 (f 0 1)=true := hit 0 1
  have h0_2 : flag 16776 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4224 (f 1 0)=true := hit 1 0
  have h1_1 : flag 512 (f 1 1)=true := hit 1 1
  have h1_2 : flag 17280 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8768 (f 2 1)=true := hit 2 1
  have h2_2 : flag 512 (f 2 2)=true := hit 2 2
  have h3_0 : flag 13440 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 384 (f 3 2)=true := hit 3 2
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
private def p43 : Fin 4 → Nat := ![585,718,1166,1614]
private def n43 : Fin 3 → Nat := ![207,590,1551]
private def bits43 : Fin 4 → Fin 3 → BitVec 16 := ![![5130,10,16650],![4096,512,17152],![8192,8704,512],![13312,8192,256]]
theorem force43 : Forced ((List.ofFn p43).map board) ((List.ofFn n43).map board) := by
  apply gridClosed p43 n43 bits43 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5130 (f 0 0)=true := hit 0 0
  have h0_1 : flag 10 (f 0 1)=true := hit 0 1
  have h0_2 : flag 16650 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 512 (f 1 1)=true := hit 1 1
  have h1_2 : flag 17152 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8704 (f 2 1)=true := hit 2 1
  have h2_2 : flag 512 (f 2 2)=true := hit 2 2
  have h3_0 : flag 13312 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p44 : Fin 4 → Nat := ![585,748,1196,1644]
private def n44 : Fin 3 → Nat := ![237,620,1581]
private def bits44 : Fin 4 → Fin 3 → BitVec 16 := ![![5256,136,16776],![4096,512,17152],![8192,8704,512],![13312,8192,256]]
theorem force44 : Forced ((List.ofFn p44).map board) ((List.ofFn n44).map board) := by
  apply gridClosed p44 n44 bits44 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5256 (f 0 0)=true := hit 0 0
  have h0_1 : flag 136 (f 0 1)=true := hit 0 1
  have h0_2 : flag 16776 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 512 (f 1 1)=true := hit 1 1
  have h1_2 : flag 17152 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8704 (f 2 1)=true := hit 2 1
  have h2_2 : flag 512 (f 2 2)=true := hit 2 2
  have h3_0 : flag 13312 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p45 : Fin 4 → Nat := ![585,742,1166,1228]
private def n45 : Fin 3 → Nat := ![678,740,1165]
private def bits45 : Fin 4 → Fin 3 → BitVec 16 := ![![1434,1176,21768],![256,1,20801],![8336,8337,1],![8594,8336,256]]
theorem force45 : Forced ((List.ofFn p45).map board) ((List.ofFn n45).map board) := by
  apply gridClosed p45 n45 bits45 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1434 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 256 (f 1 0)=true := hit 1 0
  have h1_1 : flag 1 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20801 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8336 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8337 (f 2 1)=true := hit 2 1
  have h2_2 : flag 1 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8594 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8336 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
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
private def p46 : Fin 4 → Nat := ![585,742,1196,1228]
private def n46 : Fin 3 → Nat := ![678,711,1165]
private def bits46 : Fin 4 → Fin 3 → BitVec 16 := ![![1434,1050,21768],![256,64,20801],![8210,8274,64],![8594,8210,256]]
theorem force46 : Forced ((List.ofFn p46).map board) ((List.ofFn n46).map board) := by
  apply gridClosed p46 n46 bits46 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1434 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1050 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 256 (f 1 0)=true := hit 1 0
  have h1_1 : flag 64 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20801 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8210 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8274 (f 2 1)=true := hit 2 1
  have h2_2 : flag 64 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8594 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8210 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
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
private def p47 : Fin 4 → Nat := ![585,746,1166,1228]
private def n47 : Fin 3 → Nat := ![682,744,1165]
private def bits47 : Fin 4 → Fin 3 → BitVec 16 := ![![1410,1152,21768],![256,1,20809],![8324,8325,1],![8582,8324,256]]
theorem force47 : Forced ((List.ofFn p47).map board) ((List.ofFn n47).map board) := by
  apply gridClosed p47 n47 bits47 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1410 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1152 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 256 (f 1 0)=true := hit 1 0
  have h1_1 : flag 1 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20809 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8324 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8325 (f 2 1)=true := hit 2 1
  have h2_2 : flag 1 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8582 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8324 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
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
private def p48 : Fin 4 → Nat := ![585,746,1196,1228]
private def n48 : Fin 6 → Nat := ![205,586,682,1165,1581,1736]
private def bits48 : Fin 4 → Fin 6 → BitVec 16 := ![![5128,2,1410,21768,16776,17408],![4169,576,256,20809,17161,16449],![8256,8774,8198,64,512,68],![8192,8710,8582,256,896,4]]
theorem force48 : Forced ((List.ofFn p48).map board) ((List.ofFn n48).map board) := by
  apply gridClosed p48 n48 bits48 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5128 (f 0 0)=true := hit 0 0
  have h0_1 : flag 2 (f 0 1)=true := hit 0 1
  have h0_2 : flag 1410 (f 0 2)=true := hit 0 2
  have h0_3 : flag 21768 (f 0 3)=true := hit 0 3
  have h0_4 : flag 16776 (f 0 4)=true := hit 0 4
  have h0_5 : flag 17408 (f 0 5)=true := hit 0 5
  have h1_0 : flag 4169 (f 1 0)=true := hit 1 0
  have h1_1 : flag 576 (f 1 1)=true := hit 1 1
  have h1_2 : flag 256 (f 1 2)=true := hit 1 2
  have h1_3 : flag 20809 (f 1 3)=true := hit 1 3
  have h1_4 : flag 17161 (f 1 4)=true := hit 1 4
  have h1_5 : flag 16449 (f 1 5)=true := hit 1 5
  have h2_0 : flag 8256 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8774 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8198 (f 2 2)=true := hit 2 2
  have h2_3 : flag 64 (f 2 3)=true := hit 2 3
  have h2_4 : flag 512 (f 2 4)=true := hit 2 4
  have h2_5 : flag 68 (f 2 5)=true := hit 2 5
  have h3_0 : flag 8192 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8710 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8582 (f 3 2)=true := hit 3 2
  have h3_3 : flag 256 (f 3 3)=true := hit 3 3
  have h3_4 : flag 896 (f 3 4)=true := hit 3 4
  have h3_5 : flag 4 (f 3 5)=true := hit 3 5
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
  have r0_3_1_5 := rect 0 3 1 5
  have r0_5_1_3 := rect 0 5 1 3
  have r0_4_1_5 := rect 0 4 1 5
  have r0_5_1_4 := rect 0 5 1 4
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r0_2_3_4 := rect 0 2 3 4
  have r0_4_3_2 := rect 0 4 3 2
  have r0_3_3_4 := rect 0 3 3 4
  have r0_4_3_3 := rect 0 4 3 3
  have r1_0_2_1 := rect 1 0 2 1
  have r1_1_2_0 := rect 1 1 2 0
  have r1_0_2_3 := rect 1 0 2 3
  have r1_3_2_0 := rect 1 3 2 0
  have r1_0_2_5 := rect 1 0 2 5
  have r1_5_2_0 := rect 1 5 2 0
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_1_2_4 := rect 1 1 2 4
  have r1_4_2_1 := rect 1 4 2 1
  have r1_1_2_5 := rect 1 1 2 5
  have r1_5_2_1 := rect 1 5 2 1
  have r1_3_2_5 := rect 1 3 2 5
  have r1_5_2_3 := rect 1 5 2 3
  have r1_1_3_4 := rect 1 1 3 4
  have r1_4_3_1 := rect 1 4 3 1
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r1_2_3_4 := rect 1 2 3 4
  have r1_4_3_2 := rect 1 4 3 2
  have r1_3_3_4 := rect 1 3 3 4
  have r1_4_3_3 := rect 1 4 3 3
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  have r2_1_3_4 := rect 2 1 3 4
  have r2_4_3_1 := rect 2 4 3 1
  have r2_1_3_5 := rect 2 1 3 5
  have r2_5_3_1 := rect 2 5 3 1
  have r2_2_3_5 := rect 2 2 3 5
  have r2_5_3_2 := rect 2 5 3 2
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p49 : Fin 4 → Nat := ![585,618,1196,1228]
private def n49 : Fin 3 → Nat := ![555,586,1165]
private def bits49 : Fin 4 → Fin 3 → BitVec 16 := ![![386,2,21768],![256,64,21833],![8710,8774,64],![9094,8710,256]]
theorem force49 : Forced ((List.ofFn p49).map board) ((List.ofFn n49).map board) := by
  apply gridClosed p49 n49 bits49 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 386 (f 0 0)=true := hit 0 0
  have h0_1 : flag 2 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 256 (f 1 0)=true := hit 1 0
  have h1_1 : flag 64 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21833 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8710 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8774 (f 2 1)=true := hit 2 1
  have h2_2 : flag 64 (f 2 2)=true := hit 2 2
  have h3_0 : flag 9094 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8710 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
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
private def p50 : Fin 4 → Nat := ![585,622,1196,1228]
private def n50 : Fin 3 → Nat := ![559,590,1165]
private def bits50 : Fin 4 → Fin 3 → BitVec 16 := ![![394,10,21768],![256,64,21825],![8706,8770,64],![9090,8706,256]]
theorem force50 : Forced ((List.ofFn p50).map board) ((List.ofFn n50).map board) := by
  apply gridClosed p50 n50 bits50 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 394 (f 0 0)=true := hit 0 0
  have h0_1 : flag 10 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 256 (f 1 0)=true := hit 1 0
  have h1_1 : flag 64 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21825 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8706 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8770 (f 2 1)=true := hit 2 1
  have h2_2 : flag 64 (f 2 2)=true := hit 2 2
  have h3_0 : flag 9090 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8706 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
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
private def p51 : Fin 4 → Nat := ![585,1196,1228,1762]
private def n51 : Fin 3 → Nat := ![1165,1698,1731]
private def bits51 : Fin 4 → Fin 3 → BitVec 16 := ![![21768,17810,17426],![64,22,86],![256,406,22],![4425,256,64]]
theorem force51 : Forced ((List.ofFn p51).map board) ((List.ofFn n51).map board) := by
  apply gridClosed p51 n51 bits51 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 21768 (f 0 0)=true := hit 0 0
  have h0_1 : flag 17810 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17426 (f 0 2)=true := hit 0 2
  have h1_0 : flag 64 (f 1 0)=true := hit 1 0
  have h1_1 : flag 22 (f 1 1)=true := hit 1 1
  have h1_2 : flag 86 (f 1 2)=true := hit 1 2
  have h2_0 : flag 256 (f 2 0)=true := hit 2 0
  have h2_1 : flag 406 (f 2 1)=true := hit 2 1
  have h2_2 : flag 22 (f 2 2)=true := hit 2 2
  have h3_0 : flag 4425 (f 3 0)=true := hit 3 0
  have h3_1 : flag 256 (f 3 1)=true := hit 3 1
  have h3_2 : flag 64 (f 3 2)=true := hit 3 2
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
private def p52 : Fin 4 → Nat := ![585,686,1254,1612]
private def n52 : Fin 4 → Nat := ![588,678,1549,1605]
private def bits52 : Fin 4 → Fin 4 → BitVec 16 := ![![8,1434,16648,16408],![577,16,16961,16977],![8769,8448,833,577],![8192,9618,256,16]]
theorem force52 : Forced ((List.ofFn p52).map board) ((List.ofFn n52).map board) := by
  apply gridClosed p52 n52 bits52 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 8 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1434 (f 0 1)=true := hit 0 1
  have h0_2 : flag 16648 (f 0 2)=true := hit 0 2
  have h0_3 : flag 16408 (f 0 3)=true := hit 0 3
  have h1_0 : flag 577 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16961 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16977 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8769 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8448 (f 2 1)=true := hit 2 1
  have h2_2 : flag 833 (f 2 2)=true := hit 2 2
  have h2_3 : flag 577 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8192 (f 3 0)=true := hit 3 0
  have h3_1 : flag 9618 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have h3_3 : flag 16 (f 3 3)=true := hit 3 3
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r0_1_3_3 := rect 0 1 3 3
  have r0_3_3_1 := rect 0 3 3 1
  have r1_0_2_2 := rect 1 0 2 2
  have r1_2_2_0 := rect 1 2 2 0
  have r1_0_2_3 := rect 1 0 2 3
  have r1_3_2_0 := rect 1 3 2 0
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
private def p53 : Fin 4 → Nat := ![585,686,1254,1614]
private def n53 : Fin 4 → Nat := ![590,678,1551,1607]
private def bits53 : Fin 4 → Fin 4 → BitVec 16 := ![![10,1434,16650,16410],![576,16,16960,16976],![8768,8448,832,576],![8192,9616,256,16]]
theorem force53 : Forced ((List.ofFn p53).map board) ((List.ofFn n53).map board) := by
  apply gridClosed p53 n53 bits53 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 10 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1434 (f 0 1)=true := hit 0 1
  have h0_2 : flag 16650 (f 0 2)=true := hit 0 2
  have h0_3 : flag 16410 (f 0 3)=true := hit 0 3
  have h1_0 : flag 576 (f 1 0)=true := hit 1 0
  have h1_1 : flag 16 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16960 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16976 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8768 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8448 (f 2 1)=true := hit 2 1
  have h2_2 : flag 832 (f 2 2)=true := hit 2 2
  have h2_3 : flag 576 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8192 (f 3 0)=true := hit 3 0
  have h3_1 : flag 9616 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have h3_3 : flag 16 (f 3 3)=true := hit 3 3
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r0_1_3_3 := rect 0 1 3 3
  have r0_3_3_1 := rect 0 3 3 1
  have r1_0_2_2 := rect 1 0 2 2
  have r1_2_2_0 := rect 1 2 2 0
  have r1_0_2_3 := rect 1 0 2 3
  have r1_3_2_0 := rect 1 3 2 0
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
private def p54 : Fin 4 → Nat := ![585,686,1258,1612]
private def n54 : Fin 4 → Nat := ![588,682,1549,1608]
private def bits54 : Fin 4 → Fin 4 → BitVec 16 := ![![8,1410,16648,16384],![577,4,16961,16965],![8777,8448,841,577],![8192,9606,256,4]]
theorem force54 : Forced ((List.ofFn p54).map board) ((List.ofFn n54).map board) := by
  apply gridClosed p54 n54 bits54 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 8 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1410 (f 0 1)=true := hit 0 1
  have h0_2 : flag 16648 (f 0 2)=true := hit 0 2
  have h0_3 : flag 16384 (f 0 3)=true := hit 0 3
  have h1_0 : flag 577 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16961 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16965 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8777 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8448 (f 2 1)=true := hit 2 1
  have h2_2 : flag 841 (f 2 2)=true := hit 2 2
  have h2_3 : flag 577 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8192 (f 3 0)=true := hit 3 0
  have h3_1 : flag 9606 (f 3 1)=true := hit 3 1
  have h3_2 : flag 256 (f 3 2)=true := hit 3 2
  have h3_3 : flag 4 (f 3 3)=true := hit 3 3
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_0_2_2 := rect 0 0 2 2
  have r0_2_2_0 := rect 0 2 2 0
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r1_0_2_2 := rect 1 0 2 2
  have r1_2_2_0 := rect 1 2 2 0
  have r1_0_2_3 := rect 1 0 2 3
  have r1_3_2_0 := rect 1 3 2 0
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
private def p55 : Fin 4 → Nat := ![585,686,1258,1644]
private def n55 : Fin 4 → Nat := ![235,620,1130,1768]
private def bits55 : Fin 4 → Fin 4 → BitVec 16 := ![![5250,136,20610,17536],![4100,513,20996,16389],![8192,8713,512,1],![13318,8192,4102,1028]]
theorem force55 : Forced ((List.ofFn p55).map board) ((List.ofFn n55).map board) := by
  apply gridClosed p55 n55 bits55 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5250 (f 0 0)=true := hit 0 0
  have h0_1 : flag 136 (f 0 1)=true := hit 0 1
  have h0_2 : flag 20610 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17536 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4100 (f 1 0)=true := hit 1 0
  have h1_1 : flag 513 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20996 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16389 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8713 (f 2 1)=true := hit 2 1
  have h2_2 : flag 512 (f 2 2)=true := hit 2 2
  have h2_3 : flag 1 (f 2 3)=true := hit 2 3
  have h3_0 : flag 13318 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4102 (f 3 2)=true := hit 3 2
  have h3_3 : flag 1028 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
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
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p56 : Fin 4 → Nat := ![585,716,1612,1764]
private def n56 : Fin 3 → Nat := ![588,740,1636]
private def bits56 : Fin 4 → Fin 3 → BitVec 16 := ![![8,1176,16536],![512,144,17040],![8192,9360,144],![8768,8192,512]]
theorem force56 : Forced ((List.ofFn p56).map board) ((List.ofFn n56).map board) := by
  apply gridClosed p56 n56 bits56 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 8 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 16536 (f 0 2)=true := hit 0 2
  have h1_0 : flag 512 (f 1 0)=true := hit 1 0
  have h1_1 : flag 144 (f 1 1)=true := hit 1 1
  have h1_2 : flag 17040 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 9360 (f 2 1)=true := hit 2 1
  have h2_2 : flag 144 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8768 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 512 (f 3 2)=true := hit 3 2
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
private def p57 : Fin 4 → Nat := ![585,742,1166,1676]
private def n57 : Fin 3 → Nat := ![238,740,1165]
private def bits57 : Fin 4 → Fin 3 → BitVec 16 := ![![5258,1176,21768],![4096,1,20801],![8320,8337,1],![12418,8336,4096]]
theorem force57 : Forced ((List.ofFn p57).map board) ((List.ofFn n57).map board) := by
  apply gridClosed p57 n57 bits57 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5258 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 1 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20801 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8320 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8337 (f 2 1)=true := hit 2 1
  have h2_2 : flag 1 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12418 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8336 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4096 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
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
private def p58 : Fin 4 → Nat := ![585,742,1196,1676]
private def n58 : Fin 3 → Nat := ![238,711,1165]
private def bits58 : Fin 4 → Fin 3 → BitVec 16 := ![![5258,1050,21768],![4096,64,20801],![8194,8274,64],![12418,8210,4096]]
theorem force58 : Forced ((List.ofFn p58).map board) ((List.ofFn n58).map board) := by
  apply gridClosed p58 n58 bits58 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5258 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1050 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 64 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20801 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8194 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8274 (f 2 1)=true := hit 2 1
  have h2_2 : flag 64 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12418 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8210 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4096 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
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
private def p59 : Fin 4 → Nat := ![585,746,1166,1676]
private def n59 : Fin 3 → Nat := ![235,744,1165]
private def bits59 : Fin 4 → Fin 3 → BitVec 16 := ![![5250,1152,21768],![4096,1,20809],![8324,8325,1],![12422,8324,4096]]
theorem force59 : Forced ((List.ofFn p59).map board) ((List.ofFn n59).map board) := by
  apply gridClosed p59 n59 bits59 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5250 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1152 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 1 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20809 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8324 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8325 (f 2 1)=true := hit 2 1
  have h2_2 : flag 1 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12422 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8324 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4096 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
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
private def p60 : Fin 4 → Nat := ![585,746,1196,1676]
private def n60 : Fin 3 → Nat := ![235,714,1165]
private def bits60 : Fin 4 → Fin 3 → BitVec 16 := ![![5250,1026,21768],![4096,64,20809],![8198,8262,64],![12422,8198,4096]]
theorem force60 : Forced ((List.ofFn p60).map board) ((List.ofFn n60).map board) := by
  apply gridClosed p60 n60 bits60 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5250 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1026 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 64 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20809 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8198 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8262 (f 2 1)=true := hit 2 1
  have h2_2 : flag 64 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12422 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8198 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4096 (f 3 2)=true := hit 3 2
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_2_1 := rect 0 0 2 1
  have r0_1_2_0 := rect 0 1 2 0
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
private def p61 : Fin 4 → Nat := ![585,618,1166,1196]
private def n61 : Fin 5 → Nat := ![238,586,1165,1581,1768]
private def bits61 : Fin 4 → Fin 5 → BitVec 16 := ![![5258,2,21768,16776,17536],![5128,64,21833,16649,17409],![8320,8708,1,641,133],![8194,8774,64,512,4]]
theorem force61 : Forced ((List.ofFn p61).map board) ((List.ofFn n61).map board) := by
  apply gridClosed p61 n61 bits61 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5258 (f 0 0)=true := hit 0 0
  have h0_1 : flag 2 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h0_3 : flag 16776 (f 0 3)=true := hit 0 3
  have h0_4 : flag 17536 (f 0 4)=true := hit 0 4
  have h1_0 : flag 5128 (f 1 0)=true := hit 1 0
  have h1_1 : flag 64 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21833 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16649 (f 1 3)=true := hit 1 3
  have h1_4 : flag 17409 (f 1 4)=true := hit 1 4
  have h2_0 : flag 8320 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8708 (f 2 1)=true := hit 2 1
  have h2_2 : flag 1 (f 2 2)=true := hit 2 2
  have h2_3 : flag 641 (f 2 3)=true := hit 2 3
  have h2_4 : flag 133 (f 2 4)=true := hit 2 4
  have h3_0 : flag 8194 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8774 (f 3 1)=true := hit 3 1
  have h3_2 : flag 64 (f 3 2)=true := hit 3 2
  have h3_3 : flag 512 (f 3 3)=true := hit 3 3
  have h3_4 : flag 4 (f 3 4)=true := hit 3 4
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
  have r0_0_2_3 := rect 0 0 2 3
  have r0_3_2_0 := rect 0 3 2 0
  have r0_0_2_4 := rect 0 0 2 4
  have r0_4_2_0 := rect 0 4 2 0
  have r0_3_2_4 := rect 0 3 2 4
  have r0_4_2_3 := rect 0 4 2 3
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_2_2_4 := rect 1 2 2 4
  have r1_4_2_2 := rect 1 4 2 2
  have r1_3_2_4 := rect 1 3 2 4
  have r1_4_2_3 := rect 1 4 2 3
  have r1_1_3_2 := rect 1 1 3 2
  have r1_2_3_1 := rect 1 2 3 1
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_1_3_3 := rect 2 1 3 3
  have r2_3_3_1 := rect 2 3 3 1
  have r2_1_3_4 := rect 2 1 3 4
  have r2_4_3_1 := rect 2 4 3 1
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p62 : Fin 4 → Nat := ![585,622,1166,1196]
private def n62 : Fin 3 → Nat := ![590,620,1165]
private def bits62 : Fin 4 → Fin 3 → BitVec 16 := ![![10,136,21768],![64,1,21825],![8704,8833,1],![8770,8704,64]]
theorem force62 : Forced ((List.ofFn p62).map board) ((List.ofFn n62).map board) := by
  apply gridClosed p62 n62 bits62 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 10 (f 0 0)=true := hit 0 0
  have h0_1 : flag 136 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 64 (f 1 0)=true := hit 1 0
  have h1_1 : flag 1 (f 1 1)=true := hit 1 1
  have h1_2 : flag 21825 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8704 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8833 (f 2 1)=true := hit 2 1
  have h2_2 : flag 1 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8770 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8704 (f 3 1)=true := hit 3 1
  have h3_2 : flag 64 (f 3 2)=true := hit 3 2
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p63 : Fin 4 → Nat := ![585,1166,1196,1762]
private def n63 : Fin 3 → Nat := ![1165,1731,1768]
private def bits63 : Fin 4 → Fin 3 → BitVec 16 := ![![21768,17426,17536],![1,20,133],![64,86,4],![4425,64,1]]
theorem force63 : Forced ((List.ofFn p63).map board) ((List.ofFn n63).map board) := by
  apply gridClosed p63 n63 bits63 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 21768 (f 0 0)=true := hit 0 0
  have h0_1 : flag 17426 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17536 (f 0 2)=true := hit 0 2
  have h1_0 : flag 1 (f 1 0)=true := hit 1 0
  have h1_1 : flag 20 (f 1 1)=true := hit 1 1
  have h1_2 : flag 133 (f 1 2)=true := hit 1 2
  have h2_0 : flag 64 (f 2 0)=true := hit 2 0
  have h2_1 : flag 86 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h3_0 : flag 4425 (f 3 0)=true := hit 3 0
  have h3_1 : flag 64 (f 3 1)=true := hit 3 1
  have h3_2 : flag 1 (f 3 2)=true := hit 3 2
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p64 : Fin 4 → Nat := ![585,618,1254,1738]
private def n64 : Fin 4 → Nat := ![238,586,1126,1734]
private def bits64 : Fin 4 → Fin 4 → BitVec 16 := ![![5258,2,20634,17434],![5128,64,20504,17496],![8192,8772,512,64],![12424,8704,4760,24]]
theorem force64 : Forced ((List.ofFn p64).map board) ((List.ofFn n64).map board) := by
  apply gridClosed p64 n64 bits64 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5258 (f 0 0)=true := hit 0 0
  have h0_1 : flag 2 (f 0 1)=true := hit 0 1
  have h0_2 : flag 20634 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17434 (f 0 3)=true := hit 0 3
  have h1_0 : flag 5128 (f 1 0)=true := hit 1 0
  have h1_1 : flag 64 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20504 (f 1 2)=true := hit 1 2
  have h1_3 : flag 17496 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8772 (f 2 1)=true := hit 2 1
  have h2_2 : flag 512 (f 2 2)=true := hit 2 2
  have h2_3 : flag 64 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12424 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8704 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4760 (f 3 2)=true := hit 3 2
  have h3_3 : flag 24 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_0_1_3 := rect 0 0 1 3
  have r0_3_1_0 := rect 0 3 1 0
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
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
private def p65 : Fin 4 → Nat := ![585,622,1254,1738]
private def n65 : Fin 7 → Nat := ![238,586,588,590,1126,1250,1734]
private def bits65 : Fin 4 → Fin 7 → BitVec 16 := ![![5258,2,8,10,20634,21650,17434],![5120,68,65,64,20496,21524,17488],![8192,8772,8769,8768,512,4,64],![12424,8704,8713,8712,4760,4240,24]]
theorem force65 : Forced ((List.ofFn p65).map board) ((List.ofFn n65).map board) := by
  apply gridClosed p65 n65 bits65 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5258 (f 0 0)=true := hit 0 0
  have h0_1 : flag 2 (f 0 1)=true := hit 0 1
  have h0_2 : flag 8 (f 0 2)=true := hit 0 2
  have h0_3 : flag 10 (f 0 3)=true := hit 0 3
  have h0_4 : flag 20634 (f 0 4)=true := hit 0 4
  have h0_5 : flag 21650 (f 0 5)=true := hit 0 5
  have h0_6 : flag 17434 (f 0 6)=true := hit 0 6
  have h1_0 : flag 5120 (f 1 0)=true := hit 1 0
  have h1_1 : flag 68 (f 1 1)=true := hit 1 1
  have h1_2 : flag 65 (f 1 2)=true := hit 1 2
  have h1_3 : flag 64 (f 1 3)=true := hit 1 3
  have h1_4 : flag 20496 (f 1 4)=true := hit 1 4
  have h1_5 : flag 21524 (f 1 5)=true := hit 1 5
  have h1_6 : flag 17488 (f 1 6)=true := hit 1 6
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8772 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8769 (f 2 2)=true := hit 2 2
  have h2_3 : flag 8768 (f 2 3)=true := hit 2 3
  have h2_4 : flag 512 (f 2 4)=true := hit 2 4
  have h2_5 : flag 4 (f 2 5)=true := hit 2 5
  have h2_6 : flag 64 (f 2 6)=true := hit 2 6
  have h3_0 : flag 12424 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8704 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8713 (f 3 2)=true := hit 3 2
  have h3_3 : flag 8712 (f 3 3)=true := hit 3 3
  have h3_4 : flag 4760 (f 3 4)=true := hit 3 4
  have h3_5 : flag 4240 (f 3 5)=true := hit 3 5
  have h3_6 : flag 24 (f 3 6)=true := hit 3 6
  have r0_0_1_4 := rect 0 0 1 4
  have r0_4_1_0 := rect 0 4 1 0
  have r0_0_1_5 := rect 0 0 1 5
  have r0_5_1_0 := rect 0 5 1 0
  have r0_0_1_6 := rect 0 0 1 6
  have r0_6_1_0 := rect 0 6 1 0
  have r0_4_1_5 := rect 0 4 1 5
  have r0_5_1_4 := rect 0 5 1 4
  have r0_4_1_6 := rect 0 4 1 6
  have r0_6_1_4 := rect 0 6 1 4
  have r0_5_1_6 := rect 0 5 1 6
  have r0_6_1_5 := rect 0 6 1 5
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
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r0_2_3_4 := rect 0 2 3 4
  have r0_4_3_2 := rect 0 4 3 2
  have r0_2_3_6 := rect 0 2 3 6
  have r0_6_3_2 := rect 0 6 3 2
  have r0_3_3_4 := rect 0 3 3 4
  have r0_4_3_3 := rect 0 4 3 3
  have r0_3_3_6 := rect 0 3 3 6
  have r0_6_3_3 := rect 0 6 3 3
  have r0_4_3_5 := rect 0 4 3 5
  have r0_5_3_4 := rect 0 5 3 4
  have r0_4_3_6 := rect 0 4 3 6
  have r0_6_3_4 := rect 0 6 3 4
  have r0_5_3_6 := rect 0 5 3 6
  have r0_6_3_5 := rect 0 6 3 5
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_1_2_5 := rect 1 1 2 5
  have r1_5_2_1 := rect 1 5 2 1
  have r1_1_2_6 := rect 1 1 2 6
  have r1_6_2_1 := rect 1 6 2 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_2_2_6 := rect 1 2 2 6
  have r1_6_2_2 := rect 1 6 2 2
  have r1_3_2_6 := rect 1 3 2 6
  have r1_6_2_3 := rect 1 6 2 3
  have r1_0_3_4 := rect 1 0 3 4
  have r1_4_3_0 := rect 1 4 3 0
  have r1_0_3_5 := rect 1 0 3 5
  have r1_5_3_0 := rect 1 5 3 0
  have r1_4_3_5 := rect 1 4 3 5
  have r1_5_3_4 := rect 1 5 3 4
  have r1_4_3_6 := rect 1 4 3 6
  have r1_6_3_4 := rect 1 6 3 4
  have r1_5_3_6 := rect 1 5 3 6
  have r1_6_3_5 := rect 1 6 3 5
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
  have r2_1_3_4 := rect 2 1 3 4
  have r2_4_3_1 := rect 2 4 3 1
  have r2_2_3_3 := rect 2 2 3 3
  have r2_3_3_2 := rect 2 3 3 2
  have r2_2_3_4 := rect 2 2 3 4
  have r2_4_3_2 := rect 2 4 3 2
  have r2_3_3_4 := rect 2 3 3 4
  have r2_4_3_3 := rect 2 4 3 3
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p66 : Fin 4 → Nat := ![585,742,1228,1676]
private def n66 : Fin 3 → Nat := ![238,678,1165]
private def bits66 : Fin 4 → Fin 3 → BitVec 16 := ![![5258,1434,21768],![4096,256,20801],![8322,8594,256],![12418,8338,4096]]
theorem force66 : Forced ((List.ofFn p66).map board) ((List.ofFn n66).map board) := by
  apply gridClosed p66 n66 bits66 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5258 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1434 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 256 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20801 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8322 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8594 (f 2 1)=true := hit 2 1
  have h2_2 : flag 256 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12418 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8338 (f 3 1)=true := hit 3 1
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
private def p67 : Fin 4 → Nat := ![585,746,1228,1676]
private def n67 : Fin 3 → Nat := ![235,682,1165]
private def bits67 : Fin 4 → Fin 3 → BitVec 16 := ![![5250,1410,21768],![4096,256,20809],![8326,8582,256],![12422,8326,4096]]
theorem force67 : Forced ((List.ofFn p67).map board) ((List.ofFn n67).map board) := by
  apply gridClosed p67 n67 bits67 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5250 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1410 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21768 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 256 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20809 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8326 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8582 (f 2 1)=true := hit 2 1
  have h2_2 : flag 256 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12422 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8326 (f 3 1)=true := hit 3 1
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
private def p68 : Fin 4 → Nat := ![585,742,1254,1738]
private def n68 : Fin 4 → Nat := ![238,714,1250,1734]
private def bits68 : Fin 4 → Fin 4 → BitVec 16 := ![![5258,1026,21650,17434],![4096,68,20484,16448],![8192,8260,4,64],![12424,8192,4240,24]]
theorem force68 : Forced ((List.ofFn p68).map board) ((List.ofFn n68).map board) := by
  apply gridClosed p68 n68 bits68 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5258 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1026 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21650 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17434 (f 0 3)=true := hit 0 3
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 68 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20484 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16448 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8260 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h2_3 : flag 64 (f 2 3)=true := hit 2 3
  have h3_0 : flag 12424 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4240 (f 3 2)=true := hit 3 2
  have h3_3 : flag 24 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p69 : Fin 4 → Nat := ![585,742,1702,1738]
private def n69 : Fin 4 → Nat := ![678,714,1698,1734]
private def bits69 : Fin 4 → Fin 4 → BitVec 16 := ![![1434,1026,17810,17434],![256,68,16644,16448],![8192,8260,4,64],![8600,8192,400,24]]
theorem force69 : Forced ((List.ofFn p69).map board) ((List.ofFn n69).map board) := by
  apply gridClosed p69 n69 bits69 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1434 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1026 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17810 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17434 (f 0 3)=true := hit 0 3
  have h1_0 : flag 256 (f 1 0)=true := hit 1 0
  have h1_1 : flag 68 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16644 (f 1 2)=true := hit 1 2
  have h1_3 : flag 16448 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8260 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h2_3 : flag 64 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8600 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 400 (f 3 2)=true := hit 3 2
  have h3_3 : flag 24 (f 3 3)=true := hit 3 3
  have r0_0_1_2 := rect 0 0 1 2
  have r0_2_1_0 := rect 0 2 1 0
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_0_3_2 := rect 0 0 3 2
  have r0_2_3_0 := rect 0 2 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p70 : Fin 4 → Nat := ![585,742,1738,1764]
private def n70 : Fin 3 → Nat := ![714,740,1736]
private def bits70 : Fin 4 → Fin 3 → BitVec 16 := ![![1026,1176,17408],![68,1,16453],![8192,8345,1],![8262,8192,68]]
theorem force70 : Forced ((List.ofFn p70).map board) ((List.ofFn n70).map board) := by
  apply gridClosed p70 n70 bits70 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1026 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17408 (f 0 2)=true := hit 0 2
  have h1_0 : flag 68 (f 1 0)=true := hit 1 0
  have h1_1 : flag 1 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16453 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8345 (f 2 1)=true := hit 2 1
  have h2_2 : flag 1 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8262 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 68 (f 3 2)=true := hit 3 2
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_2 := rect 1 0 3 2
  have r1_2_3_0 := rect 1 2 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p71 : Fin 4 → Nat := ![585,746,1254,1738]
private def n71 : Fin 3 → Nat := ![238,714,1734]
private def bits71 : Fin 4 → Fin 3 → BitVec 16 := ![![5258,1026,17434],![4104,64,16472],![8192,8260,64],![12424,8192,24]]
theorem force71 : Forced ((List.ofFn p71).map board) ((List.ofFn n71).map board) := by
  apply gridClosed p71 n71 bits71 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5258 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1026 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17434 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4104 (f 1 0)=true := hit 1 0
  have h1_1 : flag 64 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16472 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8260 (f 2 1)=true := hit 2 1
  have h2_2 : flag 64 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12424 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 24 (f 3 2)=true := hit 3 2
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
private def p72 : Fin 4 → Nat := ![585,746,1702,1738]
private def n72 : Fin 3 → Nat := ![678,714,1734]
private def bits72 : Fin 4 → Fin 3 → BitVec 16 := ![![1434,1026,17434],![280,64,16472],![8192,8260,64],![8600,8192,24]]
theorem force72 : Forced ((List.ofFn p72).map board) ((List.ofFn n72).map board) := by
  apply gridClosed p72 n72 bits72 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1434 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1026 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17434 (f 0 2)=true := hit 0 2
  have h1_0 : flag 280 (f 1 0)=true := hit 1 0
  have h1_1 : flag 64 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16472 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8260 (f 2 1)=true := hit 2 1
  have h2_2 : flag 64 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8600 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 24 (f 3 2)=true := hit 3 2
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
private def p73 : Fin 4 → Nat := ![585,746,1738,1764]
private def n73 : Fin 3 → Nat := ![714,740,1733]
private def bits73 : Fin 4 → Fin 3 → BitVec 16 := ![![1026,1176,17432],![64,25,16473],![8192,8345,25],![8262,8192,64]]
theorem force73 : Forced ((List.ofFn p73).map board) ((List.ofFn n73).map board) := by
  apply gridClosed p73 n73 bits73 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 1026 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17432 (f 0 2)=true := hit 0 2
  have h1_0 : flag 64 (f 1 0)=true := hit 1 0
  have h1_1 : flag 25 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16473 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8345 (f 2 1)=true := hit 2 1
  have h2_2 : flag 25 (f 2 2)=true := hit 2 2
  have h3_0 : flag 8262 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 64 (f 3 2)=true := hit 3 2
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
private def p74 : Fin 4 → Nat := ![585,1228,1702,1762]
private def n74 : Fin 3 → Nat := ![1165,1698,1736]
private def bits74 : Fin 4 → Fin 3 → BitVec 16 := ![![21768,17810,17408],![256,406,4],![4161,4,69],![4425,256,65]]
theorem force74 : Forced ((List.ofFn p74).map board) ((List.ofFn n74).map board) := by
  apply gridClosed p74 n74 bits74 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 21768 (f 0 0)=true := hit 0 0
  have h0_1 : flag 17810 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17408 (f 0 2)=true := hit 0 2
  have h1_0 : flag 256 (f 1 0)=true := hit 1 0
  have h1_1 : flag 406 (f 1 1)=true := hit 1 1
  have h1_2 : flag 4 (f 1 2)=true := hit 1 2
  have h2_0 : flag 4161 (f 2 0)=true := hit 2 0
  have h2_1 : flag 4 (f 2 1)=true := hit 2 1
  have h2_2 : flag 69 (f 2 2)=true := hit 2 2
  have h3_0 : flag 4425 (f 3 0)=true := hit 3 0
  have h3_1 : flag 256 (f 3 1)=true := hit 3 1
  have h3_2 : flag 65 (f 3 2)=true := hit 3 2
  have r0_0_1_1 := rect 0 0 1 1
  have r0_1_1_0 := rect 0 1 1 0
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_0_3_1 := rect 1 0 3 1
  have r1_1_3_0 := rect 1 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p75 : Fin 4 → Nat := ![585,618,1738,1764]
private def n75 : Fin 4 → Nat := ![586,740,1636,1733]
private def bits75 : Fin 4 → Fin 4 → BitVec 16 := ![![2,1176,16536,17432],![64,1049,16409,17497],![8704,8345,665,25],![8774,8192,512,64]]
theorem force75 : Forced ((List.ofFn p75).map board) ((List.ofFn n75).map board) := by
  apply gridClosed p75 n75 bits75 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 2 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1176 (f 0 1)=true := hit 0 1
  have h0_2 : flag 16536 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17432 (f 0 3)=true := hit 0 3
  have h1_0 : flag 64 (f 1 0)=true := hit 1 0
  have h1_1 : flag 1049 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16409 (f 1 2)=true := hit 1 2
  have h1_3 : flag 17497 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8704 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8345 (f 2 1)=true := hit 2 1
  have h2_2 : flag 665 (f 2 2)=true := hit 2 2
  have h2_3 : flag 25 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8774 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8192 (f 3 1)=true := hit 3 1
  have h3_2 : flag 512 (f 3 2)=true := hit 3 2
  have h3_3 : flag 64 (f 3 3)=true := hit 3 3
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
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_0_3_3 := rect 1 0 3 3
  have r1_3_3_0 := rect 1 3 3 0
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p76 : Fin 4 → Nat := ![585,622,1738,1764]
private def n76 : Fin 4 → Nat := ![620,714,1610,1736]
private def bits76 : Fin 4 → Fin 4 → BitVec 16 := ![![136,1026,16386,17408],![1,1092,16452,17477],![8841,8192,512,1],![8704,8262,582,68]]
theorem force76 : Forced ((List.ofFn p76).map board) ((List.ofFn n76).map board) := by
  apply gridClosed p76 n76 bits76 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 136 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1026 (f 0 1)=true := hit 0 1
  have h0_2 : flag 16386 (f 0 2)=true := hit 0 2
  have h0_3 : flag 17408 (f 0 3)=true := hit 0 3
  have h1_0 : flag 1 (f 1 0)=true := hit 1 0
  have h1_1 : flag 1092 (f 1 1)=true := hit 1 1
  have h1_2 : flag 16452 (f 1 2)=true := hit 1 2
  have h1_3 : flag 17477 (f 1 3)=true := hit 1 3
  have h2_0 : flag 8841 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8192 (f 2 1)=true := hit 2 1
  have h2_2 : flag 512 (f 2 2)=true := hit 2 2
  have h2_3 : flag 1 (f 2 3)=true := hit 2 3
  have h3_0 : flag 8704 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8262 (f 3 1)=true := hit 3 1
  have h3_2 : flag 582 (f 3 2)=true := hit 3 2
  have h3_3 : flag 68 (f 3 3)=true := hit 3 3
  have r0_1_1_3 := rect 0 1 1 3
  have r0_3_1_1 := rect 0 3 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r1_0_2_3 := rect 1 0 2 3
  have r1_3_2_0 := rect 1 3 2 0
  have r1_1_3_2 := rect 1 1 3 2
  have r1_2_3_1 := rect 1 2 3 1
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  clear hit rect
  simp only [flag] at *
  bv_decide
private def p77 : Fin 4 → Nat := ![585,716,1254,1762]
private def n77 : Fin 3 → Nat := ![205,712,1250]
private def bits77 : Fin 4 → Fin 3 → BitVec 16 := ![![5128,1024,21650],![4096,4,20630],![8257,8261,4],![12361,8257,4096]]
theorem force77 : Forced ((List.ofFn p77).map board) ((List.ofFn n77).map board) := by
  apply gridClosed p77 n77 bits77 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5128 (f 0 0)=true := hit 0 0
  have h0_1 : flag 1024 (f 0 1)=true := hit 0 1
  have h0_2 : flag 21650 (f 0 2)=true := hit 0 2
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 4 (f 1 1)=true := hit 1 1
  have h1_2 : flag 20630 (f 1 2)=true := hit 1 2
  have h2_0 : flag 8257 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8261 (f 2 1)=true := hit 2 1
  have h2_2 : flag 4 (f 2 2)=true := hit 2 2
  have h3_0 : flag 12361 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8257 (f 3 1)=true := hit 3 1
  have h3_2 : flag 4096 (f 3 2)=true := hit 3 2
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
private def p78 : Fin 4 → Nat := ![585,1228,1676,1762]
private def n78 : Fin 3 → Nat := ![1165,1250,1698]
private def bits78 : Fin 4 → Fin 3 → BitVec 16 := ![![21768,21650,17810],![256,150,406],![4096,4246,150],![4425,4096,256]]
theorem force78 : Forced ((List.ofFn p78).map board) ((List.ofFn n78).map board) := by
  apply gridClosed p78 n78 bits78 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 21768 (f 0 0)=true := hit 0 0
  have h0_1 : flag 21650 (f 0 1)=true := hit 0 1
  have h0_2 : flag 17810 (f 0 2)=true := hit 0 2
  have h1_0 : flag 256 (f 1 0)=true := hit 1 0
  have h1_1 : flag 150 (f 1 1)=true := hit 1 1
  have h1_2 : flag 406 (f 1 2)=true := hit 1 2
  have h2_0 : flag 4096 (f 2 0)=true := hit 2 0
  have h2_1 : flag 4246 (f 2 1)=true := hit 2 1
  have h2_2 : flag 150 (f 2 2)=true := hit 2 2
  have h3_0 : flag 4425 (f 3 0)=true := hit 3 0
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
private def p79 : Fin 5 → Nat := ![585,716,1228,1738,1762]
private def n79 : Fin 10 → Nat := ![205,581,609,620,714,1098,1222,1224,1250,1732]
private def bits79 : Fin 5 → Fin 10 → BitVec 16 := ![![5128,24,144,136,1026,20482,21530,21504,21650,17432],![4096,528,660,640,6,20998,20498,20484,20630,16400],![8192,8720,8852,8832,8198,518,18,4,150,16],![12297,8729,8849,8841,8192,4608,4120,4097,4240,25],![12361,8777,8705,8713,8256,4672,4168,4161,4096,73]]
theorem force79 : Forced ((List.ofFn p79).map board) ((List.ofFn n79).map board) := by
  apply gridClosed p79 n79 bits79 (by decide +kernel)
  intro f hit rect
  have h0_0 : flag 5128 (f 0 0)=true := hit 0 0
  have h0_1 : flag 24 (f 0 1)=true := hit 0 1
  have h0_2 : flag 144 (f 0 2)=true := hit 0 2
  have h0_3 : flag 136 (f 0 3)=true := hit 0 3
  have h0_4 : flag 1026 (f 0 4)=true := hit 0 4
  have h0_5 : flag 20482 (f 0 5)=true := hit 0 5
  have h0_6 : flag 21530 (f 0 6)=true := hit 0 6
  have h0_7 : flag 21504 (f 0 7)=true := hit 0 7
  have h0_8 : flag 21650 (f 0 8)=true := hit 0 8
  have h0_9 : flag 17432 (f 0 9)=true := hit 0 9
  have h1_0 : flag 4096 (f 1 0)=true := hit 1 0
  have h1_1 : flag 528 (f 1 1)=true := hit 1 1
  have h1_2 : flag 660 (f 1 2)=true := hit 1 2
  have h1_3 : flag 640 (f 1 3)=true := hit 1 3
  have h1_4 : flag 6 (f 1 4)=true := hit 1 4
  have h1_5 : flag 20998 (f 1 5)=true := hit 1 5
  have h1_6 : flag 20498 (f 1 6)=true := hit 1 6
  have h1_7 : flag 20484 (f 1 7)=true := hit 1 7
  have h1_8 : flag 20630 (f 1 8)=true := hit 1 8
  have h1_9 : flag 16400 (f 1 9)=true := hit 1 9
  have h2_0 : flag 8192 (f 2 0)=true := hit 2 0
  have h2_1 : flag 8720 (f 2 1)=true := hit 2 1
  have h2_2 : flag 8852 (f 2 2)=true := hit 2 2
  have h2_3 : flag 8832 (f 2 3)=true := hit 2 3
  have h2_4 : flag 8198 (f 2 4)=true := hit 2 4
  have h2_5 : flag 518 (f 2 5)=true := hit 2 5
  have h2_6 : flag 18 (f 2 6)=true := hit 2 6
  have h2_7 : flag 4 (f 2 7)=true := hit 2 7
  have h2_8 : flag 150 (f 2 8)=true := hit 2 8
  have h2_9 : flag 16 (f 2 9)=true := hit 2 9
  have h3_0 : flag 12297 (f 3 0)=true := hit 3 0
  have h3_1 : flag 8729 (f 3 1)=true := hit 3 1
  have h3_2 : flag 8849 (f 3 2)=true := hit 3 2
  have h3_3 : flag 8841 (f 3 3)=true := hit 3 3
  have h3_4 : flag 8192 (f 3 4)=true := hit 3 4
  have h3_5 : flag 4608 (f 3 5)=true := hit 3 5
  have h3_6 : flag 4120 (f 3 6)=true := hit 3 6
  have h3_7 : flag 4097 (f 3 7)=true := hit 3 7
  have h3_8 : flag 4240 (f 3 8)=true := hit 3 8
  have h3_9 : flag 25 (f 3 9)=true := hit 3 9
  have h4_0 : flag 12361 (f 4 0)=true := hit 4 0
  have h4_1 : flag 8777 (f 4 1)=true := hit 4 1
  have h4_2 : flag 8705 (f 4 2)=true := hit 4 2
  have h4_3 : flag 8713 (f 4 3)=true := hit 4 3
  have h4_4 : flag 8256 (f 4 4)=true := hit 4 4
  have h4_5 : flag 4672 (f 4 5)=true := hit 4 5
  have h4_6 : flag 4168 (f 4 6)=true := hit 4 6
  have h4_7 : flag 4161 (f 4 7)=true := hit 4 7
  have h4_8 : flag 4096 (f 4 8)=true := hit 4 8
  have h4_9 : flag 73 (f 4 9)=true := hit 4 9
  have r0_0_1_5 := rect 0 0 1 5
  have r0_5_1_0 := rect 0 5 1 0
  have r0_0_1_6 := rect 0 0 1 6
  have r0_6_1_0 := rect 0 6 1 0
  have r0_0_1_7 := rect 0 0 1 7
  have r0_7_1_0 := rect 0 7 1 0
  have r0_0_1_8 := rect 0 0 1 8
  have r0_8_1_0 := rect 0 8 1 0
  have r0_1_1_2 := rect 0 1 1 2
  have r0_2_1_1 := rect 0 2 1 1
  have r0_1_1_6 := rect 0 1 1 6
  have r0_6_1_1 := rect 0 6 1 1
  have r0_1_1_8 := rect 0 1 1 8
  have r0_8_1_1 := rect 0 8 1 1
  have r0_1_1_9 := rect 0 1 1 9
  have r0_9_1_1 := rect 0 9 1 1
  have r0_2_1_3 := rect 0 2 1 3
  have r0_3_1_2 := rect 0 3 1 2
  have r0_2_1_6 := rect 0 2 1 6
  have r0_6_1_2 := rect 0 6 1 2
  have r0_2_1_8 := rect 0 2 1 8
  have r0_8_1_2 := rect 0 8 1 2
  have r0_2_1_9 := rect 0 2 1 9
  have r0_9_1_2 := rect 0 9 1 2
  have r0_3_1_8 := rect 0 3 1 8
  have r0_8_1_3 := rect 0 8 1 3
  have r0_4_1_5 := rect 0 4 1 5
  have r0_5_1_4 := rect 0 5 1 4
  have r0_4_1_6 := rect 0 4 1 6
  have r0_6_1_4 := rect 0 6 1 4
  have r0_4_1_8 := rect 0 4 1 8
  have r0_8_1_4 := rect 0 8 1 4
  have r0_5_1_6 := rect 0 5 1 6
  have r0_6_1_5 := rect 0 6 1 5
  have r0_5_1_7 := rect 0 5 1 7
  have r0_7_1_5 := rect 0 7 1 5
  have r0_5_1_8 := rect 0 5 1 8
  have r0_8_1_5 := rect 0 8 1 5
  have r0_5_1_9 := rect 0 5 1 9
  have r0_9_1_5 := rect 0 9 1 5
  have r0_6_1_7 := rect 0 6 1 7
  have r0_7_1_6 := rect 0 7 1 6
  have r0_6_1_8 := rect 0 6 1 8
  have r0_8_1_6 := rect 0 8 1 6
  have r0_6_1_9 := rect 0 6 1 9
  have r0_9_1_6 := rect 0 9 1 6
  have r0_7_1_8 := rect 0 7 1 8
  have r0_8_1_7 := rect 0 8 1 7
  have r0_7_1_9 := rect 0 7 1 9
  have r0_9_1_7 := rect 0 9 1 7
  have r0_8_1_9 := rect 0 8 1 9
  have r0_9_1_8 := rect 0 9 1 8
  have r0_1_2_2 := rect 0 1 2 2
  have r0_2_2_1 := rect 0 2 2 1
  have r0_1_2_6 := rect 0 1 2 6
  have r0_6_2_1 := rect 0 6 2 1
  have r0_1_2_8 := rect 0 1 2 8
  have r0_8_2_1 := rect 0 8 2 1
  have r0_1_2_9 := rect 0 1 2 9
  have r0_9_2_1 := rect 0 9 2 1
  have r0_2_2_3 := rect 0 2 2 3
  have r0_3_2_2 := rect 0 3 2 2
  have r0_2_2_6 := rect 0 2 2 6
  have r0_6_2_2 := rect 0 6 2 2
  have r0_2_2_8 := rect 0 2 2 8
  have r0_8_2_2 := rect 0 8 2 2
  have r0_2_2_9 := rect 0 2 2 9
  have r0_9_2_2 := rect 0 9 2 2
  have r0_3_2_8 := rect 0 3 2 8
  have r0_8_2_3 := rect 0 8 2 3
  have r0_4_2_5 := rect 0 4 2 5
  have r0_5_2_4 := rect 0 5 2 4
  have r0_4_2_6 := rect 0 4 2 6
  have r0_6_2_4 := rect 0 6 2 4
  have r0_4_2_8 := rect 0 4 2 8
  have r0_8_2_4 := rect 0 8 2 4
  have r0_5_2_6 := rect 0 5 2 6
  have r0_6_2_5 := rect 0 6 2 5
  have r0_5_2_8 := rect 0 5 2 8
  have r0_8_2_5 := rect 0 8 2 5
  have r0_6_2_8 := rect 0 6 2 8
  have r0_8_2_6 := rect 0 8 2 6
  have r0_6_2_9 := rect 0 6 2 9
  have r0_9_2_6 := rect 0 9 2 6
  have r0_8_2_9 := rect 0 8 2 9
  have r0_9_2_8 := rect 0 9 2 8
  have r0_0_3_1 := rect 0 0 3 1
  have r0_1_3_0 := rect 0 1 3 0
  have r0_0_3_3 := rect 0 0 3 3
  have r0_3_3_0 := rect 0 3 3 0
  have r0_0_3_5 := rect 0 0 3 5
  have r0_5_3_0 := rect 0 5 3 0
  have r0_0_3_6 := rect 0 0 3 6
  have r0_6_3_0 := rect 0 6 3 0
  have r0_0_3_7 := rect 0 0 3 7
  have r0_7_3_0 := rect 0 7 3 0
  have r0_0_3_8 := rect 0 0 3 8
  have r0_8_3_0 := rect 0 8 3 0
  have r0_0_3_9 := rect 0 0 3 9
  have r0_9_3_0 := rect 0 9 3 0
  have r0_1_3_2 := rect 0 1 3 2
  have r0_2_3_1 := rect 0 2 3 1
  have r0_1_3_3 := rect 0 1 3 3
  have r0_3_3_1 := rect 0 3 3 1
  have r0_1_3_6 := rect 0 1 3 6
  have r0_6_3_1 := rect 0 6 3 1
  have r0_1_3_8 := rect 0 1 3 8
  have r0_8_3_1 := rect 0 8 3 1
  have r0_1_3_9 := rect 0 1 3 9
  have r0_9_3_1 := rect 0 9 3 1
  have r0_2_3_3 := rect 0 2 3 3
  have r0_3_3_2 := rect 0 3 3 2
  have r0_2_3_6 := rect 0 2 3 6
  have r0_6_3_2 := rect 0 6 3 2
  have r0_2_3_8 := rect 0 2 3 8
  have r0_8_3_2 := rect 0 8 3 2
  have r0_2_3_9 := rect 0 2 3 9
  have r0_9_3_2 := rect 0 9 3 2
  have r0_3_3_6 := rect 0 3 3 6
  have r0_6_3_3 := rect 0 6 3 3
  have r0_3_3_8 := rect 0 3 3 8
  have r0_8_3_3 := rect 0 8 3 3
  have r0_3_3_9 := rect 0 3 3 9
  have r0_9_3_3 := rect 0 9 3 3
  have r0_5_3_6 := rect 0 5 3 6
  have r0_6_3_5 := rect 0 6 3 5
  have r0_5_3_7 := rect 0 5 3 7
  have r0_7_3_5 := rect 0 7 3 5
  have r0_5_3_8 := rect 0 5 3 8
  have r0_8_3_5 := rect 0 8 3 5
  have r0_6_3_7 := rect 0 6 3 7
  have r0_7_3_6 := rect 0 7 3 6
  have r0_6_3_8 := rect 0 6 3 8
  have r0_8_3_6 := rect 0 8 3 6
  have r0_6_3_9 := rect 0 6 3 9
  have r0_9_3_6 := rect 0 9 3 6
  have r0_7_3_8 := rect 0 7 3 8
  have r0_8_3_7 := rect 0 8 3 7
  have r0_8_3_9 := rect 0 8 3 9
  have r0_9_3_8 := rect 0 9 3 8
  have r0_0_4_1 := rect 0 0 4 1
  have r0_1_4_0 := rect 0 1 4 0
  have r0_0_4_3 := rect 0 0 4 3
  have r0_3_4_0 := rect 0 3 4 0
  have r0_0_4_5 := rect 0 0 4 5
  have r0_5_4_0 := rect 0 5 4 0
  have r0_0_4_6 := rect 0 0 4 6
  have r0_6_4_0 := rect 0 6 4 0
  have r0_0_4_7 := rect 0 0 4 7
  have r0_7_4_0 := rect 0 7 4 0
  have r0_0_4_8 := rect 0 0 4 8
  have r0_8_4_0 := rect 0 8 4 0
  have r0_0_4_9 := rect 0 0 4 9
  have r0_9_4_0 := rect 0 9 4 0
  have r0_1_4_3 := rect 0 1 4 3
  have r0_3_4_1 := rect 0 3 4 1
  have r0_1_4_6 := rect 0 1 4 6
  have r0_6_4_1 := rect 0 6 4 1
  have r0_1_4_9 := rect 0 1 4 9
  have r0_9_4_1 := rect 0 9 4 1
  have r0_3_4_6 := rect 0 3 4 6
  have r0_6_4_3 := rect 0 6 4 3
  have r0_3_4_9 := rect 0 3 4 9
  have r0_9_4_3 := rect 0 9 4 3
  have r0_5_4_6 := rect 0 5 4 6
  have r0_6_4_5 := rect 0 6 4 5
  have r0_5_4_7 := rect 0 5 4 7
  have r0_7_4_5 := rect 0 7 4 5
  have r0_5_4_8 := rect 0 5 4 8
  have r0_8_4_5 := rect 0 8 4 5
  have r0_6_4_7 := rect 0 6 4 7
  have r0_7_4_6 := rect 0 7 4 6
  have r0_6_4_8 := rect 0 6 4 8
  have r0_8_4_6 := rect 0 8 4 6
  have r0_6_4_9 := rect 0 6 4 9
  have r0_9_4_6 := rect 0 9 4 6
  have r0_7_4_8 := rect 0 7 4 8
  have r0_8_4_7 := rect 0 8 4 7
  have r1_1_2_2 := rect 1 1 2 2
  have r1_2_2_1 := rect 1 2 2 1
  have r1_1_2_3 := rect 1 1 2 3
  have r1_3_2_1 := rect 1 3 2 1
  have r1_1_2_5 := rect 1 1 2 5
  have r1_5_2_1 := rect 1 5 2 1
  have r1_1_2_6 := rect 1 1 2 6
  have r1_6_2_1 := rect 1 6 2 1
  have r1_1_2_8 := rect 1 1 2 8
  have r1_8_2_1 := rect 1 8 2 1
  have r1_1_2_9 := rect 1 1 2 9
  have r1_9_2_1 := rect 1 9 2 1
  have r1_2_2_3 := rect 1 2 2 3
  have r1_3_2_2 := rect 1 3 2 2
  have r1_2_2_4 := rect 1 2 2 4
  have r1_4_2_2 := rect 1 4 2 2
  have r1_2_2_5 := rect 1 2 2 5
  have r1_5_2_2 := rect 1 5 2 2
  have r1_2_2_6 := rect 1 2 2 6
  have r1_6_2_2 := rect 1 6 2 2
  have r1_2_2_7 := rect 1 2 2 7
  have r1_7_2_2 := rect 1 7 2 2
  have r1_2_2_8 := rect 1 2 2 8
  have r1_8_2_2 := rect 1 8 2 2
  have r1_2_2_9 := rect 1 2 2 9
  have r1_9_2_2 := rect 1 9 2 2
  have r1_3_2_5 := rect 1 3 2 5
  have r1_5_2_3 := rect 1 5 2 3
  have r1_3_2_8 := rect 1 3 2 8
  have r1_8_2_3 := rect 1 8 2 3
  have r1_4_2_5 := rect 1 4 2 5
  have r1_5_2_4 := rect 1 5 2 4
  have r1_4_2_6 := rect 1 4 2 6
  have r1_6_2_4 := rect 1 6 2 4
  have r1_4_2_7 := rect 1 4 2 7
  have r1_7_2_4 := rect 1 7 2 4
  have r1_4_2_8 := rect 1 4 2 8
  have r1_8_2_4 := rect 1 8 2 4
  have r1_5_2_6 := rect 1 5 2 6
  have r1_6_2_5 := rect 1 6 2 5
  have r1_5_2_7 := rect 1 5 2 7
  have r1_7_2_5 := rect 1 7 2 5
  have r1_5_2_8 := rect 1 5 2 8
  have r1_8_2_5 := rect 1 8 2 5
  have r1_6_2_8 := rect 1 6 2 8
  have r1_8_2_6 := rect 1 8 2 6
  have r1_6_2_9 := rect 1 6 2 9
  have r1_9_2_6 := rect 1 9 2 6
  have r1_7_2_8 := rect 1 7 2 8
  have r1_8_2_7 := rect 1 8 2 7
  have r1_8_2_9 := rect 1 8 2 9
  have r1_9_2_8 := rect 1 9 2 8
  have r1_0_3_5 := rect 1 0 3 5
  have r1_5_3_0 := rect 1 5 3 0
  have r1_0_3_6 := rect 1 0 3 6
  have r1_6_3_0 := rect 1 6 3 0
  have r1_0_3_7 := rect 1 0 3 7
  have r1_7_3_0 := rect 1 7 3 0
  have r1_0_3_8 := rect 1 0 3 8
  have r1_8_3_0 := rect 1 8 3 0
  have r1_1_3_2 := rect 1 1 3 2
  have r1_2_3_1 := rect 1 2 3 1
  have r1_1_3_3 := rect 1 1 3 3
  have r1_3_3_1 := rect 1 3 3 1
  have r1_1_3_5 := rect 1 1 3 5
  have r1_5_3_1 := rect 1 5 3 1
  have r1_1_3_6 := rect 1 1 3 6
  have r1_6_3_1 := rect 1 6 3 1
  have r1_1_3_8 := rect 1 1 3 8
  have r1_8_3_1 := rect 1 8 3 1
  have r1_1_3_9 := rect 1 1 3 9
  have r1_9_3_1 := rect 1 9 3 1
  have r1_2_3_3 := rect 1 2 3 3
  have r1_3_3_2 := rect 1 3 3 2
  have r1_2_3_5 := rect 1 2 3 5
  have r1_5_3_2 := rect 1 5 3 2
  have r1_2_3_6 := rect 1 2 3 6
  have r1_6_3_2 := rect 1 6 3 2
  have r1_2_3_8 := rect 1 2 3 8
  have r1_8_3_2 := rect 1 8 3 2
  have r1_2_3_9 := rect 1 2 3 9
  have r1_9_3_2 := rect 1 9 3 2
  have r1_3_3_5 := rect 1 3 3 5
  have r1_5_3_3 := rect 1 5 3 3
  have r1_3_3_8 := rect 1 3 3 8
  have r1_8_3_3 := rect 1 8 3 3
  have r1_5_3_6 := rect 1 5 3 6
  have r1_6_3_5 := rect 1 6 3 5
  have r1_5_3_7 := rect 1 5 3 7
  have r1_7_3_5 := rect 1 7 3 5
  have r1_5_3_8 := rect 1 5 3 8
  have r1_8_3_5 := rect 1 8 3 5
  have r1_6_3_7 := rect 1 6 3 7
  have r1_7_3_6 := rect 1 7 3 6
  have r1_6_3_8 := rect 1 6 3 8
  have r1_8_3_6 := rect 1 8 3 6
  have r1_6_3_9 := rect 1 6 3 9
  have r1_9_3_6 := rect 1 9 3 6
  have r1_7_3_8 := rect 1 7 3 8
  have r1_8_3_7 := rect 1 8 3 7
  have r1_8_3_9 := rect 1 8 3 9
  have r1_9_3_8 := rect 1 9 3 8
  have r1_0_4_5 := rect 1 0 4 5
  have r1_5_4_0 := rect 1 5 4 0
  have r1_0_4_6 := rect 1 0 4 6
  have r1_6_4_0 := rect 1 6 4 0
  have r1_0_4_7 := rect 1 0 4 7
  have r1_7_4_0 := rect 1 7 4 0
  have r1_0_4_8 := rect 1 0 4 8
  have r1_8_4_0 := rect 1 8 4 0
  have r1_1_4_2 := rect 1 1 4 2
  have r1_2_4_1 := rect 1 2 4 1
  have r1_1_4_3 := rect 1 1 4 3
  have r1_3_4_1 := rect 1 3 4 1
  have r1_1_4_5 := rect 1 1 4 5
  have r1_5_4_1 := rect 1 5 4 1
  have r1_2_4_3 := rect 1 2 4 3
  have r1_3_4_2 := rect 1 3 4 2
  have r1_2_4_5 := rect 1 2 4 5
  have r1_5_4_2 := rect 1 5 4 2
  have r1_3_4_5 := rect 1 3 4 5
  have r1_5_4_3 := rect 1 5 4 3
  have r1_5_4_6 := rect 1 5 4 6
  have r1_6_4_5 := rect 1 6 4 5
  have r1_5_4_7 := rect 1 5 4 7
  have r1_7_4_5 := rect 1 7 4 5
  have r1_5_4_8 := rect 1 5 4 8
  have r1_8_4_5 := rect 1 8 4 5
  have r1_6_4_7 := rect 1 6 4 7
  have r1_7_4_6 := rect 1 7 4 6
  have r1_6_4_8 := rect 1 6 4 8
  have r1_8_4_6 := rect 1 8 4 6
  have r1_7_4_8 := rect 1 7 4 8
  have r1_8_4_7 := rect 1 8 4 7
  have r2_0_3_1 := rect 2 0 3 1
  have r2_1_3_0 := rect 2 1 3 0
  have r2_0_3_2 := rect 2 0 3 2
  have r2_2_3_0 := rect 2 2 3 0
  have r2_0_3_3 := rect 2 0 3 3
  have r2_3_3_0 := rect 2 3 3 0
  have r2_0_3_4 := rect 2 0 3 4
  have r2_4_3_0 := rect 2 4 3 0
  have r2_1_3_2 := rect 2 1 3 2
  have r2_2_3_1 := rect 2 2 3 1
  have r2_1_3_3 := rect 2 1 3 3
  have r2_3_3_1 := rect 2 3 3 1
  have r2_1_3_4 := rect 2 1 3 4
  have r2_4_3_1 := rect 2 4 3 1
  have r2_1_3_5 := rect 2 1 3 5
  have r2_5_3_1 := rect 2 5 3 1
  have r2_1_3_6 := rect 2 1 3 6
  have r2_6_3_1 := rect 2 6 3 1
  have r2_1_3_8 := rect 2 1 3 8
  have r2_8_3_1 := rect 2 8 3 1
  have r2_1_3_9 := rect 2 1 3 9
  have r2_9_3_1 := rect 2 9 3 1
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
  have r2_2_3_9 := rect 2 2 3 9
  have r2_9_3_2 := rect 2 9 3 2
  have r2_3_3_4 := rect 2 3 3 4
  have r2_4_3_3 := rect 2 4 3 3
  have r2_3_3_5 := rect 2 3 3 5
  have r2_5_3_3 := rect 2 5 3 3
  have r2_3_3_8 := rect 2 3 3 8
  have r2_8_3_3 := rect 2 8 3 3
  have r2_6_3_8 := rect 2 6 3 8
  have r2_8_3_6 := rect 2 8 3 6
  have r2_6_3_9 := rect 2 6 3 9
  have r2_9_3_6 := rect 2 9 3 6
  have r2_8_3_9 := rect 2 8 3 9
  have r2_9_3_8 := rect 2 9 3 8
  have r2_0_4_1 := rect 2 0 4 1
  have r2_1_4_0 := rect 2 1 4 0
  have r2_0_4_2 := rect 2 0 4 2
  have r2_2_4_0 := rect 2 2 4 0
  have r2_0_4_3 := rect 2 0 4 3
  have r2_3_4_0 := rect 2 3 4 0
  have r2_0_4_4 := rect 2 0 4 4
  have r2_4_4_0 := rect 2 4 4 0
  have r2_1_4_2 := rect 2 1 4 2
  have r2_2_4_1 := rect 2 2 4 1
  have r2_1_4_3 := rect 2 1 4 3
  have r2_3_4_1 := rect 2 3 4 1
  have r2_1_4_4 := rect 2 1 4 4
  have r2_4_4_1 := rect 2 4 4 1
  have r2_1_4_5 := rect 2 1 4 5
  have r2_5_4_1 := rect 2 5 4 1
  have r2_2_4_3 := rect 2 2 4 3
  have r2_3_4_2 := rect 2 3 4 2
  have r2_2_4_4 := rect 2 2 4 4
  have r2_4_4_2 := rect 2 4 4 2
  have r2_2_4_5 := rect 2 2 4 5
  have r2_5_4_2 := rect 2 5 4 2
  have r2_3_4_4 := rect 2 3 4 4
  have r2_4_4_3 := rect 2 4 4 3
  have r2_3_4_5 := rect 2 3 4 5
  have r2_5_4_3 := rect 2 5 4 3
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
  have r3_1_4_9 := rect 3 1 4 9
  have r3_9_4_1 := rect 3 9 4 1
  have r3_2_4_3 := rect 3 2 4 3
  have r3_3_4_2 := rect 3 3 4 2
  have r3_2_4_4 := rect 3 2 4 4
  have r3_4_4_2 := rect 3 4 4 2
  have r3_2_4_5 := rect 3 2 4 5
  have r3_5_4_2 := rect 3 5 4 2
  have r3_2_4_7 := rect 3 2 4 7
  have r3_7_4_2 := rect 3 7 4 2
  have r3_2_4_9 := rect 3 2 4 9
  have r3_9_4_2 := rect 3 9 4 2
  have r3_3_4_4 := rect 3 3 4 4
  have r3_4_4_3 := rect 3 4 4 3
  have r3_3_4_5 := rect 3 3 4 5
  have r3_5_4_3 := rect 3 5 4 3
  have r3_3_4_6 := rect 3 3 4 6
  have r3_6_4_3 := rect 3 6 4 3
  have r3_3_4_7 := rect 3 3 4 7
  have r3_7_4_3 := rect 3 7 4 3
  have r3_3_4_9 := rect 3 3 4 9
  have r3_9_4_3 := rect 3 9 4 3
  have r3_5_4_6 := rect 3 5 4 6
  have r3_6_4_5 := rect 3 6 4 5
  have r3_5_4_7 := rect 3 5 4 7
  have r3_7_4_5 := rect 3 7 4 5
  have r3_5_4_8 := rect 3 5 4 8
  have r3_8_4_5 := rect 3 8 4 5
  have r3_6_4_7 := rect 3 6 4 7
  have r3_7_4_6 := rect 3 7 4 6
  have r3_6_4_8 := rect 3 6 4 8
  have r3_8_4_6 := rect 3 8 4 6
  have r3_6_4_9 := rect 3 6 4 9
  have r3_9_4_6 := rect 3 9 4 6
  have r3_7_4_8 := rect 3 7 4 8
  have r3_8_4_7 := rect 3 8 4 7
  have r3_7_4_9 := rect 3 7 4 9
  have r3_9_4_7 := rect 3 9 4 7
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
private theorem excluded0 : NoTemplate [585,686,1166,1702] := grid_excludes [585,686,1166,1702] [207,678,1734] force0 (by decide +kernel)
private theorem excluded1 : NoTemplate [585,686,1196,1706] := grid_excludes [585,686,1196,1706] [237,682,1768] force1 (by decide +kernel)
private theorem excluded2 : NoTemplate [585,686,1254,1258] := grid_excludes [585,686,1254,1258] [678,682,1250] force2 (by decide +kernel)
private theorem excluded3 : NoTemplate [585,686,1254,1706] := grid_excludes [585,686,1254,1706] [238,682,1250] force3 (by decide +kernel)
private theorem excluded4 : NoTemplate [585,686,1254,1738] := grid_excludes [585,686,1254,1738] [238,714,1250,1734] force4 (by decide +kernel)
private theorem excluded5 : NoTemplate [585,686,1258,1764] := grid_excludes [585,686,1258,1764] [235,740,1250,1768] force5 (by decide +kernel)
private theorem excluded6 : NoTemplate [585,716,1254,1258] := grid_excludes [585,716,1254,1258] [709,712,1250] force6 (by decide +kernel)
private theorem excluded7 : NoTemplate [585,716,1254,1706] := grid_excludes [585,716,1254,1706] [205,709,712,1250] force7 (by decide +kernel)
private theorem excluded8 : NoTemplate [585,716,1258,1764] := grid_excludes [585,716,1258,1764] [205,586,709,712,740,1250,1636,1736] force8 (by decide +kernel)
private theorem excluded9 : NoTemplate [585,718,1196,1706] := grid_excludes [585,718,1196,1706] [237,714,1165,1768] force9 (by decide +kernel)
private theorem excluded10 : NoTemplate [585,718,1254,1258] := grid_excludes [585,718,1254,1258] [711,714,1250] force10 (by decide +kernel)
private theorem excluded11 : NoTemplate [585,718,1254,1706] := grid_excludes [585,718,1254,1706] [207,711,714,1250] force11 (by decide +kernel)
private theorem excluded12 : NoTemplate [585,718,1254,1738] := grid_excludes [585,718,1254,1738] [238,714,1250] force12 (by decide +kernel)
private theorem excluded13 : NoTemplate [585,718,1258,1764] := grid_excludes [585,718,1258,1764] [714,740,1733,1768] force13 (by decide +kernel)
private theorem excluded14 : NoTemplate [585,748,1166,1702] := grid_excludes [585,748,1166,1702] [207,740,1165,1734] force14 (by decide +kernel)
private theorem excluded15 : NoTemplate [585,748,1254,1258] := grid_excludes [585,748,1254,1258] [740,744,1250] force15 (by decide +kernel)
private theorem excluded16 : NoTemplate [585,748,1254,1706] := grid_excludes [585,748,1254,1706] [237,740,744,1250] force16 (by decide +kernel)
private theorem excluded17 : NoTemplate [585,748,1254,1738] := grid_excludes [585,748,1254,1738] [714,740,1731,1736] force17 (by decide +kernel)
private theorem excluded18 : NoTemplate [585,748,1258,1764] := grid_excludes [585,748,1258,1764] [235,740,1250] force18 (by decide +kernel)
private theorem excluded19 : NoTemplate [585,1228,1258,1702] := grid_excludes [585,1228,1258,1702] [1165,1698,1733,1736] force19 (by decide +kernel)
private theorem excluded20 : NoTemplate [585,1228,1702,1706] := grid_excludes [585,1228,1702,1706] [1698,1733,1736] force20 (by decide +kernel)
private theorem excluded21 : NoTemplate [585,1228,1706,1764] := grid_excludes [585,1228,1706,1764] [586,740,1165,1636,1698,1733,1736] force21 (by decide +kernel)
private theorem excluded22 : NoTemplate [585,686,1166,1764] := grid_excludes [585,686,1166,1764] [207,740,1165,1734] force22 (by decide +kernel)
private theorem excluded23 : NoTemplate [585,686,1196,1738] := grid_excludes [585,686,1196,1738] [238,586,714,1165,1581,1768] force23 (by decide +kernel)
private theorem excluded24 : NoTemplate [585,686,1738,1764] := grid_excludes [585,686,1738,1764] [714,740,1731,1736] force24 (by decide +kernel)
private theorem excluded25 : NoTemplate [585,716,1166,1614] := grid_excludes [585,716,1166,1614] [207,588,1165,1551] force25 (by decide +kernel)
private theorem excluded26 : NoTemplate [585,716,1196,1644] := grid_excludes [585,716,1196,1644] [237,588,1165,1581] force26 (by decide +kernel)
private theorem excluded27 : NoTemplate [585,718,1196,1738] := grid_excludes [585,718,1196,1738] [237,714,1768] force27 (by decide +kernel)
private theorem excluded28 : NoTemplate [585,718,1738,1764] := grid_excludes [585,718,1738,1764] [714,740,1768] force28 (by decide +kernel)
private theorem excluded29 : NoTemplate [585,748,1166,1764] := grid_excludes [585,748,1166,1764] [207,740,1734] force29 (by decide +kernel)
private theorem excluded30 : NoTemplate [585,718,1196,1258] := grid_excludes [585,718,1196,1258] [237,714,1165,1768] force30 (by decide +kernel)
private theorem excluded31 : NoTemplate [585,742,1166,1196] := grid_excludes [585,742,1166,1196] [711,740,1165] force31 (by decide +kernel)
private theorem excluded32 : NoTemplate [585,746,1166,1196] := grid_excludes [585,746,1166,1196] [714,744,1165] force32 (by decide +kernel)
private theorem excluded33 : NoTemplate [585,748,1166,1254] := grid_excludes [585,748,1166,1254] [207,740,1165,1734] force33 (by decide +kernel)
private theorem excluded34 : NoTemplate [585,748,1738,1764] := grid_excludes [585,748,1738,1764] [714,740,1731] force34 (by decide +kernel)
private theorem excluded35 : NoTemplate [585,686,1702,1738] := grid_excludes [585,686,1702,1738] [678,714,1731] force35 (by decide +kernel)
private theorem excluded36 : NoTemplate [585,716,1254,1612] := grid_excludes [585,716,1254,1612] [238,588,1126] force36 (by decide +kernel)
private theorem excluded37 : NoTemplate [585,718,1702,1738] := grid_excludes [585,718,1702,1738] [678,714,1698] force37 (by decide +kernel)
private theorem excluded38 : NoTemplate [585,748,1702,1738] := grid_excludes [585,748,1702,1738] [714,740,1731,1736] force38 (by decide +kernel)
private theorem excluded39 : NoTemplate [585,618,1166,1228] := grid_excludes [585,618,1166,1228] [555,616,1165] force39 (by decide +kernel)
private theorem excluded40 : NoTemplate [585,622,1166,1228] := grid_excludes [585,622,1166,1228] [559,620,1165] force40 (by decide +kernel)
private theorem excluded41 : NoTemplate [585,1166,1228,1762] := grid_excludes [585,1166,1228,1762] [1165,1698,1768] force41 (by decide +kernel)
private theorem excluded42 : NoTemplate [585,716,1196,1612] := grid_excludes [585,716,1196,1612] [237,588,1581] force42 (by decide +kernel)
private theorem excluded43 : NoTemplate [585,718,1166,1614] := grid_excludes [585,718,1166,1614] [207,590,1551] force43 (by decide +kernel)
private theorem excluded44 : NoTemplate [585,748,1196,1644] := grid_excludes [585,748,1196,1644] [237,620,1581] force44 (by decide +kernel)
private theorem excluded45 : NoTemplate [585,742,1166,1228] := grid_excludes [585,742,1166,1228] [678,740,1165] force45 (by decide +kernel)
private theorem excluded46 : NoTemplate [585,742,1196,1228] := grid_excludes [585,742,1196,1228] [678,711,1165] force46 (by decide +kernel)
private theorem excluded47 : NoTemplate [585,746,1166,1228] := grid_excludes [585,746,1166,1228] [682,744,1165] force47 (by decide +kernel)
private theorem excluded48 : NoTemplate [585,746,1196,1228] := grid_excludes [585,746,1196,1228] [205,586,682,1165,1581,1736] force48 (by decide +kernel)
private theorem excluded49 : NoTemplate [585,618,1196,1228] := grid_excludes [585,618,1196,1228] [555,586,1165] force49 (by decide +kernel)
private theorem excluded50 : NoTemplate [585,622,1196,1228] := grid_excludes [585,622,1196,1228] [559,590,1165] force50 (by decide +kernel)
private theorem excluded51 : NoTemplate [585,1196,1228,1762] := grid_excludes [585,1196,1228,1762] [1165,1698,1731] force51 (by decide +kernel)
private theorem excluded52 : NoTemplate [585,686,1254,1612] := grid_excludes [585,686,1254,1612] [588,678,1549,1605] force52 (by decide +kernel)
private theorem excluded53 : NoTemplate [585,686,1254,1614] := grid_excludes [585,686,1254,1614] [590,678,1551,1607] force53 (by decide +kernel)
private theorem excluded54 : NoTemplate [585,686,1258,1612] := grid_excludes [585,686,1258,1612] [588,682,1549,1608] force54 (by decide +kernel)
private theorem excluded55 : NoTemplate [585,686,1258,1644] := grid_excludes [585,686,1258,1644] [235,620,1130,1768] force55 (by decide +kernel)
private theorem excluded56 : NoTemplate [585,716,1612,1764] := grid_excludes [585,716,1612,1764] [588,740,1636] force56 (by decide +kernel)
private theorem excluded57 : NoTemplate [585,742,1166,1676] := grid_excludes [585,742,1166,1676] [238,740,1165] force57 (by decide +kernel)
private theorem excluded58 : NoTemplate [585,742,1196,1676] := grid_excludes [585,742,1196,1676] [238,711,1165] force58 (by decide +kernel)
private theorem excluded59 : NoTemplate [585,746,1166,1676] := grid_excludes [585,746,1166,1676] [235,744,1165] force59 (by decide +kernel)
private theorem excluded60 : NoTemplate [585,746,1196,1676] := grid_excludes [585,746,1196,1676] [235,714,1165] force60 (by decide +kernel)
private theorem excluded61 : NoTemplate [585,618,1166,1196] := grid_excludes [585,618,1166,1196] [238,586,1165,1581,1768] force61 (by decide +kernel)
private theorem excluded62 : NoTemplate [585,622,1166,1196] := grid_excludes [585,622,1166,1196] [590,620,1165] force62 (by decide +kernel)
private theorem excluded63 : NoTemplate [585,1166,1196,1762] := grid_excludes [585,1166,1196,1762] [1165,1731,1768] force63 (by decide +kernel)
private theorem excluded64 : NoTemplate [585,618,1254,1738] := grid_excludes [585,618,1254,1738] [238,586,1126,1734] force64 (by decide +kernel)
private theorem excluded65 : NoTemplate [585,622,1254,1738] := grid_excludes [585,622,1254,1738] [238,586,588,590,1126,1250,1734] force65 (by decide +kernel)
private theorem excluded66 : NoTemplate [585,742,1228,1676] := grid_excludes [585,742,1228,1676] [238,678,1165] force66 (by decide +kernel)
private theorem excluded67 : NoTemplate [585,746,1228,1676] := grid_excludes [585,746,1228,1676] [235,682,1165] force67 (by decide +kernel)
private theorem excluded68 : NoTemplate [585,742,1254,1738] := grid_excludes [585,742,1254,1738] [238,714,1250,1734] force68 (by decide +kernel)
private theorem excluded69 : NoTemplate [585,742,1702,1738] := grid_excludes [585,742,1702,1738] [678,714,1698,1734] force69 (by decide +kernel)
private theorem excluded70 : NoTemplate [585,742,1738,1764] := grid_excludes [585,742,1738,1764] [714,740,1736] force70 (by decide +kernel)
private theorem excluded71 : NoTemplate [585,746,1254,1738] := grid_excludes [585,746,1254,1738] [238,714,1734] force71 (by decide +kernel)
private theorem excluded72 : NoTemplate [585,746,1702,1738] := grid_excludes [585,746,1702,1738] [678,714,1734] force72 (by decide +kernel)
private theorem excluded73 : NoTemplate [585,746,1738,1764] := grid_excludes [585,746,1738,1764] [714,740,1733] force73 (by decide +kernel)
private theorem excluded74 : NoTemplate [585,1228,1702,1762] := grid_excludes [585,1228,1702,1762] [1165,1698,1736] force74 (by decide +kernel)
private theorem excluded75 : NoTemplate [585,618,1738,1764] := grid_excludes [585,618,1738,1764] [586,740,1636,1733] force75 (by decide +kernel)
private theorem excluded76 : NoTemplate [585,622,1738,1764] := grid_excludes [585,622,1738,1764] [620,714,1610,1736] force76 (by decide +kernel)
private theorem excluded77 : NoTemplate [585,716,1254,1762] := grid_excludes [585,716,1254,1762] [205,712,1250] force77 (by decide +kernel)
private theorem excluded78 : NoTemplate [585,1228,1676,1762] := grid_excludes [585,1228,1676,1762] [1165,1250,1698] force78 (by decide +kernel)
private theorem excluded79 : NoTemplate [585,716,1228,1738,1762] := grid_excludes [585,716,1228,1738,1762] [205,581,609,620,714,1098,1222,1224,1250,1732] force79 (by decide +kernel)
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
  · exact excluded46
  · exact excluded47
  · exact excluded48
  · exact excluded49
  · exact excluded50
  · exact excluded51
  · exact excluded52
  · exact excluded53
  · exact excluded54
  · exact excluded55
  · exact excluded56
  · exact excluded57
  · exact excluded58
  · exact excluded59
  · exact excluded60
  · exact excluded61
  · exact excluded62
  · exact excluded63
  · exact excluded64
  · exact excluded65
  · exact excluded66
  · exact excluded67
  · exact excluded68
  · exact excluded69
  · exact excluded70
  · exact excluded71
  · exact excluded72
  · exact excluded73
  · exact excluded74
  · exact excluded75
  · exact excluded76
  · exact excluded77
  · exact excluded78
  · exact excluded79
theorem price1774 : LocalCase zeroWord usedChart 15 := templates_suffice blockedTemplates
end Choice805.Orbit
