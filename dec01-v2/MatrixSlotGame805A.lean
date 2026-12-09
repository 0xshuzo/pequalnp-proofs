import Mathlib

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


private theorem word_card {w : S} (hw : w∈legalWords) : w.card=4 := by
  obtain ⟨s,_,rfl⟩ := (word_iff w).mp hw
  exact PEqualNP.Outside.L_clb_805_aux.TraceBand.weights s

/-- Every accepted point off the exceptional layer projects to an accepted
point inside the positive support. This holds for every globally sound signed
tree, without a leaf count or restriction on repetitions. -/
theorem general_projection {t : D} (sound : Sound t) (x : S)
    (hx : band x) (yes : t.eval (input x)=true) :
    (x∈legalWords ∧ Finset.univ \ pool false t ⊆ x) ∨
      (band (x∩pool true t) ∧ good (x∩pool true t) ∧ t.eval (input (x∩pool true t))=true) := by
  rw [ordinary_eval] at yes
  obtain ⟨p,n,tr,hp,hn⟩ := (trace_iff t x _).mp yes
  have pools := tracePools tr
  have xn : Disjoint x n := Finset.disjoint_left.mpr (fun i hi h => (Finset.mem_sdiff.mp (hn h)).2 hi)
  have inhabited : PEqualNP.Outside.L_clb_805_aux.TraceBand.inhabited p n := ⟨x,hp,xn,hx.1,hx.2⟩
  have imp : PEqualNP.Outside.L_clb_805_aux.TraceBand.implicant p n := by
    intro y py dy lo hi
    apply (true_good _).mp
    apply sound y ⟨lo,hi⟩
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
    have sub := from_dis xn.symm
    have same := Finset.eq_of_subset_of_card_le sub (ex.1 ▸ hx.1)
    have gx := (true_good _).mpr ex.2
    obtain ⟨w,hw,ws⟩ := gx
    have weq := Finset.eq_of_subset_of_card_le ws (by rw [ex.1,word_card hw])
    rw [same]
    constructor
    · exact weq ▸ hw
    · intro i hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_sdiff.mp hi).2 (pools.2 h)⟩

private theorem distinct_words_six : wordList.all (fun a => wordList.all
    (fun b => decide (a=b ∨ 6≤(a∪b).card)))=true := by decide +kernel

private theorem unique_in_five {u v w : S} (hu : u.card ≤ 5)
    (hv : v∈legalWords) (hw : w∈legalWords) (vs : v⊆u) (ws : w⊆u) : v=w := by
  have chk := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp distinct_words_six v ((list_word v).mpr hv)) w ((list_word w).mpr hw))
  rcases chk with eq|big
  · exact eq
  · have le:=Finset.card_le_card (Finset.union_subset vs ws)
    omega

/-- The four-positive and five-positive cases admit one distinguished legal
word. Every accepted promised input either contains it or is an accepted legal
four-board containing all missing negative coordinates. The physical tree
already accepts either the word or its entire positive pool. -/
theorem few_positive {t : D} (sound : Sound t) (five : HasFive t)
    (small : (pool true t).card ≤5) :
    ∃ w ∈ legalWords, w ⊆ pool true t ∧
      (t.eval (input w)=true ∨ t.eval (input (pool true t))=true) ∧
      ∀ x, band x → t.eval (input x)=true →
        w⊆x ∨ (x∈legalWords ∧ Finset.univ \ pool false t ⊆ x) := by
  obtain ⟨b,size,yes⟩ := five
  have hb : band b := ⟨by omega,by omega⟩
  rcases general_projection sound b hb yes with exc|⟨bh,⟨w,hw,ws⟩,proj⟩
  · have c:=word_card exc.1
    omega
  · have poolSub : w⊆pool true t := ws.trans Finset.inter_subset_right
    refine ⟨w,hw,poolSub,?_,?_⟩
    · by_cases eq : w=b∩pool true t
      · exact Or.inl (eq.symm ▸ proj)
      · have lc:=Finset.card_lt_card (lt_of_le_of_ne ws eq)
        have cw:=word_card hw
        have pu : b∩pool true t=pool true t :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact Or.inr (pu ▸ proj)
    · intro x bx hx
      rcases general_projection sound x bx hx with exc|⟨_,⟨v,hv,vs⟩,_⟩
      · exact Or.inr exc
      · have eq:=unique_in_five small hw hv poolSub (vs.trans Finset.inter_subset_right)
        rw [eq]
        exact Or.inl (vs.trans Finset.inter_subset_left)

/-- A candidate positive cover for this class need only cover its distinguished
word and the accepted exceptional four-boards, while remaining sound. -/
theorem few_positive_cover {t : D} (sound : Sound t) (five : HasFive t)
    (small : (pool true t).card≤5) :
    ∃ w ∈ legalWords, w⊆pool true t ∧
    ∀ r : M, r.eval (input w)=true →
      (∀ x ∈ legalWords, Finset.univ \ pool false t ⊆ x → t.eval (input x)=true →
        r.eval (input x)=true) →
      (∀ x, band x → r.eval (input x)=true → good x) → Covers t r := by
  obtain ⟨w,hw,ws,_,cases⟩ := few_positive sound five small
  refine ⟨w,hw,ws,?_⟩
  intro r yes ex safe x bx
  refine ⟨?_,safe x bx⟩
  intro hx
  rcases cases x bx hx with sub|⟨word,inc⟩
  · exact positive_up r sub yes
  · exact ex x word inc hx

end Choice805.Orbit

namespace Choice805.Orbit
open PEqualNP.MetaComplexity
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


end Choice805.Orbit


namespace Choice805.SlotRelabel

inductive Tree (α : Type) where
  | leaf : α → Tree α
  | fork : Bool → Tree α → Tree α → Tree α

def Tree.leaves {α : Type} : Tree α → List α
  | .leaf a => [a]
  | .fork _ l r => l.leaves ++ r.leaves

def Tree.map {α β : Type} (f : α → β) : Tree α → Tree β
  | .leaf a => .leaf (f a)
  | .fork op l r => .fork op (l.map f) (r.map f)

def Tree.eval {α : Type} (f : α → Bool) : Tree α → Bool
  | .leaf a => f a
  | .fork op l r => if op then l.eval f && r.eval f else l.eval f || r.eval f

theorem Tree.eval_map {α β : Type} (g : β → Bool) (f : α → β) (t : Tree α) :
    (t.map f).eval g = t.eval (g ∘ f) := by
  induction t <;> simp_all [Tree.map,Tree.eval]

private theorem lift_perm {α β : Type} (f : β → α) {xs ys : List α}
    (p : xs.Perm ys) (l : List β) (h : l.map f=xs) :
    ∃ r : List β, l.Perm r ∧ r.map f=ys := by
  induction p generalizing l with
  | nil => exact ⟨l,List.Perm.refl _,h⟩
  | cons a perm ih =>
    cases l with
    | nil => simp at h
    | cons b bs =>
      obtain ⟨hb,hbs⟩ := List.cons.inj h
      obtain ⟨r,pr,hr⟩ := ih bs hbs
      exact ⟨b::r,pr.cons b,by simp [hb,hr]⟩
  | swap a b tail =>
    cases l with
    | nil => simp at h
    | cons c cs =>
      cases cs with
      | nil => simp at h
      | cons d ds =>
        obtain ⟨hc,hs⟩:=List.cons.inj h
        obtain ⟨hd,hds⟩:=List.cons.inj hs
        exact ⟨d::c::ds,List.Perm.swap _ _ _,by simp [hc,hd,hds]⟩
  | trans p q ih jq =>
    obtain ⟨s,ps,hs⟩:=ih l h
    obtain ⟨r,pr,hr⟩:=jq s hs
    exact ⟨r,ps.trans pr,hr⟩

private theorem split_prefix {α β : Type} (f : β → α) (t : Tree α) (l : List β)
    (rest : List α) (h : l.map f=t.leaves++rest) :
    ∃ (s : Tree β) (extra : List β), s.map f=t ∧ s.leaves++extra=l ∧ extra.map f=rest := by
  induction t generalizing l rest with
  | leaf a =>
    cases l with
    | nil => simp [Tree.leaves] at h
    | cons b bs =>
      obtain ⟨hb,hbs⟩ := List.cons.inj h
      exact ⟨.leaf b,bs,by simp [Tree.map,hb],rfl,hbs⟩
  | fork op a b ia ib =>
    have h' : l.map f=a.leaves++(b.leaves++rest) := by simpa [Tree.leaves,List.append_assoc] using h
    obtain ⟨sa,afterA,ma,la,ea⟩:=ia l (b.leaves++rest) h'
    obtain ⟨sb,afterB,mb,lb,eb⟩:=ib afterA rest ea
    exact ⟨.fork op sa sb,afterB,by simp [Tree.map,ma,mb],
      by simpa [Tree.leaves,List.append_assoc,lb] using la,eb⟩

/-- Every occurrence can be given its own physical name while preserving the
entire tree, including both opcodes and arbitrary repetitions of input literals. -/
theorem label_occurrences {α β : Type} (f : β → α) (bank : List β) (t : Tree α)
    (p : (bank.map f).Perm t.leaves) :
    ∃ s : Tree β, s.map f=t ∧ s.leaves.Perm bank := by
  obtain ⟨r,pr,hr⟩:=lift_perm f p bank rfl
  obtain ⟨s,tail,ms,ls,ht⟩:=split_prefix f t r [] (by simpa using hr)
  have te : tail=[] := by simpa using ht
  have eq : s.leaves=r := by simpa [te] using ls
  exact ⟨s,ms,eq ▸ pr.symm⟩

theorem physical_bank {α β : Type} (f : β → α) (bank : List β) (t : Tree α)
    (p : (bank.map f).Perm t.leaves) (distinct : bank.Nodup) :
    ∃ s : Tree β, s.leaves.Nodup ∧ s.leaves.Perm bank ∧
      ∀ x : α → Bool, s.eval (x ∘ f) = t.eval x := by
  obtain ⟨s,ms,pr⟩:=label_occurrences f bank t p
  exact ⟨s,pr.nodup_iff.mpr distinct,pr,fun x => by rw [←Tree.eval_map,ms]⟩

end Choice805.SlotRelabel
namespace Choice805.Orbit.Eleven
open Choice805.SlotRelabel

abbrev Atom := V × Bool
abbrev Port := Fin 16
abbrev Opt := Fin 23
abbrev Mask := Fin 4096

private def tree : D → Choice805.SlotRelabel.Tree Atom
  | .lit j b => .leaf (j,b)
  | .and a b => .fork true (tree a) (tree b)
  | .or a b => .fork false (tree a) (tree b)

private def value (x : S) (g : Atom) := if g.2 then input x g.1 else !(input x g.1)

private theorem tree_eval (t : D) (x : S) : (tree t).eval (value x)=t.eval (input x) := by
  induction t with
  | lit i b => cases b <;> rfl
  | and a b ia ib => simp [tree,Choice805.SlotRelabel.Tree.eval,PEqualNP.MetaComplexity.DMFormula.eval,ia,ib]
  | or a b ia ib => simp [tree,Choice805.SlotRelabel.Tree.eval,PEqualNP.MetaComplexity.DMFormula.eval,ia,ib]

private theorem tree_slots (t : D) : (tree t).leaves=slots t := by
  induction t <;> simp_all [tree,Choice805.SlotRelabel.Tree.leaves,slots]

def fixed (v : V) : List Atom :=
  ([0,3,6,9] : List V).map (fun j => (j,true)) ++
    ((List.finRange 12).filter (fun j => j≠v)).map (fun j => (j,false))
def optList (v : V) : List Atom :=
  (List.finRange 12).flatMap (fun j => if j=v then [(j,true)] else [(j,false),(j,true)])
def extra (v : V) (z : Opt) := ((optList v)[z.val]?).getD (0,true)
def raw (v : V) (z : Opt) (k : Port) : Atom := ((fixed v++[extra v z])[k.val]?).getD (0,true)
def plus (v : V) (z : Opt) := if (extra v z).2 then insert (extra v z).1 zeroWord else zeroWord

private theorem fixedData : ∀ v : V, (fixed v).Nodup ∧ (fixed v).length=15 ∧
    (∀ a : Atom, a∈fixed v ↔ (if a.2 then a.1∈zeroWord else a.1≠v)) ∧
    (∀ a : Atom, a≠(v,false) → ∃ z : Opt, extra v z=a) ∧
    (∀ z : Opt, (List.finRange 16).map (raw v z)=fixed v++[extra v z]) ∧
    ∀ (z : Opt) (i : V), ((i,true)∈fixed v++[extra v z] ↔ i∈plus v z) := by
  set_option maxHeartbeats 0 in set_option maxRecDepth 16000 in decide +kernel

private theorem bring {α : Type} (a : α) (l : List α) (h : a∈l) :
    ∃ rest, l.Perm (a::rest) := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with eq|old
    · subst b;exact ⟨l,List.Perm.refl _⟩
    · obtain ⟨r,p⟩:=ih old
      exact ⟨b::r,(p.cons b).trans (List.Perm.swap _ _ _)⟩

theorem peel {α : Type} (b l : List α) (nd : b.Nodup) (sub : ∀ a∈b, a∈l) :
    ∃ r, l.Perm (b++r) := by
  induction b generalizing l with
  | nil => exact ⟨l,List.Perm.refl _⟩
  | cons a b ih =>
    obtain ⟨rest,p⟩:=bring a l (sub a (List.mem_cons_self ..))
    obtain ⟨none,ndb⟩:=List.nodup_cons.mp nd
    have bs : ∀ z∈b, z∈rest := by
      intro z hz
      rcases List.mem_cons.mp (p.mem_iff.mp (sub z (List.mem_cons_of_mem _ hz))) with eq|hr
      · exact False.elim (none (eq ▸ hz))
      · exact hr
    obtain ⟨r,pr⟩:=ih rest ndb bs
    exact ⟨r,p.trans (pr.cons a)⟩

structure Narrow (v : V) (t : D) : Prop where
  size : t.leaves=16
  pos : zeroWord⊆pool true t
  neg : pool false t=Finset.univ.erase v
  sound : Sound t
  five : HasFive t

private theorem positiveSmall {v : V} {t : D} (ht : Narrow v t) : (pool true t).card≤5 := by
  have c:=List.toFinset_card_le (slots t)
  rw [slot_count,slots_len,ht.size,ht.neg] at c
  have e : (Finset.univ.erase v : S).card=11 := by simp
  omega

theorem identify {v : V} {t : D} (ht : Narrow v t) :
    ∃ z : Opt, ((List.finRange 16).map (raw v z)).Perm (tree t).leaves ∧
      pool true t=plus v z ∧ (t.eval (input zeroWord)=true ∨ t.eval (input (plus v z))=true) := by
  obtain ⟨nd,ln,mem,opts,ord,ps⟩ := fixedData v
  have inside : ∀ a∈fixed v, a∈slots t := by
    rintro ⟨i,b⟩ h
    have seen:=(mem (i,b)).mp h
    apply (slot_mem t i b).mpr
    cases b
    · rw [ht.neg];exact Finset.mem_erase.mpr ⟨seen,Finset.mem_univ _⟩
    · exact ht.pos seen
  obtain ⟨tail,p⟩:=peel (fixed v) (slots t) nd inside
  have lt : tail.length=1 := by
    have lc:=p.length_eq
    rw [List.length_append,ln,slots_len,ht.size] at lc
    omega
  cases tail with
  | nil => simp at lt
  | cons z zs =>
    have ze : zs=[] := List.length_eq_zero_iff.mp (by simpa using lt)
    subst zs
    have valid : z≠(v,false) := by
      intro ez
      have seen : z ∈ slots t := p.mem_iff.mpr (by simp)
      rw [ez,slot_mem,ht.neg] at seen
      simpa using seen
    obtain ⟨i,eq⟩:=opts z valid
    rw [←eq] at p
    have same : pool true t=plus v i := by
      ext j
      rw [←slot_mem, p.mem_iff,ps i j]
    obtain ⟨w,hw,ws,yes,_⟩:=few_positive ht.sound ht.five (positiveSmall ht)
    have eqw:=unique_in_five (positiveSmall ht) hw (by decide +kernel : zeroWord∈legalWords) ws ht.pos
    exact ⟨i,by rw [ord,tree_slots];exact p.symm,same,by rwa [eqw,same] at yes⟩

end Choice805.Orbit.Eleven

namespace Choice805.SlotRelabel
variable {α : Type} [DecidableEq α]

def branchRel (side : α → Bool) (op : Bool) (a b : α → α → Bool) (x y : α) :=
  if side x then (if side y then a x y else op)
  else if side y then op else b x y

def meetAt : Tree α → α → α → Bool
  | .leaf _,_,_ => false
  | .fork op l r,x,y =>
    branchRel (fun k => decide (k∈l.leaves)) op (meetAt l) (meetAt r) x y

def answer (p n : α → Bool) : Tree α → α
  | .leaf k => k
  | .fork true l r => if l.eval n then answer p n r else answer p n l
  | .fork false l r => if l.eval p then answer p n l else answer p n r

private theorem answer_mem (t : Tree α) (p n : α → Bool) : answer p n t ∈ t.leaves := by
  induction t with
  | leaf k => simp [Tree.leaves,answer]
  | fork op a b ia ib =>
    cases op <;> simp only [answer,Tree.leaves,List.mem_append] <;> split <;> tauto

private theorem outside_answer (a b : Tree α) (nd : (a.leaves++b.leaves).Nodup)
    (p n : α → Bool) : answer p n b ∉ a.leaves := by
  intro h
  exact (List.nodup_append.mp nd).2.2 _ h _ (answer_mem b p n) rfl

theorem row_meet (t : Tree α) (nd : t.leaves.Nodup) (p n m : α → Bool)
    (different : answer p n t≠answer p m t) : meetAt t (answer p n t) (answer p m t)=true := by
  induction t with
  | leaf => exact (different rfl).elim
  | fork op a b ia ib =>
    obtain ⟨na,nb,_⟩:=List.nodup_append.mp nd
    have out:=outside_answer a b nd
    cases op
    · cases ha : a.eval p <;>
        simp only [answer,ha,Bool.false_eq_true,ite_false,ite_true] at different ⊢ <;>
        simp [meetAt,branchRel,answer_mem,out,ia,ib,na,nb,different]
    · cases ha : a.eval n <;> cases hb : a.eval m <;>
        simp only [answer,ha,hb,Bool.false_eq_true,ite_false,ite_true] at different ⊢ <;>
        simp [meetAt,branchRel,answer_mem,out,ia,ib,na,nb,different]

theorem column_join (t : Tree α) (nd : t.leaves.Nodup) (p q n : α → Bool)
    (different : answer p n t≠answer q n t) : meetAt t (answer p n t) (answer q n t)=false := by
  induction t with
  | leaf => exact (different rfl).elim
  | fork op a b ia ib =>
    obtain ⟨na,nb,_⟩:=List.nodup_append.mp nd
    have out:=outside_answer a b nd
    cases op
    · cases ha : a.eval p <;> cases hb : a.eval q <;>
        simp only [answer,ha,hb,Bool.false_eq_true,ite_false,ite_true] at different ⊢ <;>
        simp [meetAt,branchRel,answer_mem,out,ia,ib,na,nb,different]
    · cases ha : a.eval n <;>
        simp only [answer,ha,Bool.false_eq_true,ite_false,ite_true] at different ⊢ <;>
        simp [meetAt,branchRel,answer_mem,out,ia,ib,na,nb,different]

theorem success (t : Tree α) (p n : α → Bool) (yes : t.eval p=true)
    (no : t.eval n=false) : p (answer p n t)=true ∧ n (answer p n t)=false := by
  induction t with
  | leaf k => exact ⟨yes,no⟩
  | fork op a b ia ib =>
    cases op
    · have miss : a.eval n=false ∧ b.eval n=false := by simpa [Tree.eval] using no
      cases ev : a.eval p
      · have hit : b.eval p=true := by simpa [Tree.eval,ev] using yes
        simpa [answer,ev] using ib hit miss.2
      · simpa [answer,ev] using ia ev miss.1
    · have hit : a.eval p=true ∧ b.eval p=true := by simpa [Tree.eval] using yes
      cases ev : a.eval n
      · simpa [answer,ev] using ia hit.1 ev
      · have miss : b.eval n=false := by simpa [Tree.eval,ev] using no
        simpa [answer,ev] using ib hit.2 miss

/-- The same physical edge relation works simultaneously across any two finite
families of boards. Each position is named independently even when its literal
agrees with the literal at another position. -/
theorem slots_game {β P N : Type} (raw : α → β) (bank : List α) (t : Tree β)
    (perm : (bank.map raw).Perm t.leaves) (distinct : bank.Nodup)
    (rows : P → β → Bool) (cols : N → β → Bool) :
    ∃ (edge : α → α → Bool) (pick : P → N → α),
      (∀ p n, t.eval (rows p)=true → t.eval (cols n)=false →
        rows p (raw (pick p n))=true ∧ cols n (raw (pick p n))=false) ∧
      (∀ p n m, pick p n≠pick p m → edge (pick p n) (pick p m)=true) ∧
      (∀ p q n, pick p n≠pick q n → edge (pick p n) (pick q n)=false) := by
  obtain ⟨s,nd,_,sim⟩:=physical_bank raw bank t perm distinct
  refine ⟨meetAt s,fun p n => answer (rows p ∘ raw) (cols n ∘ raw) s,?_,?_,?_⟩
  · intro p n y z
    exact success s _ _ ((sim _).trans y) ((sim _).trans z)
  · intro p n m diff
    exact row_meet s nd _ _ _ diff
  · intro p q n diff
    exact column_join s nd _ _ _ diff

end Choice805.SlotRelabel

namespace Choice805.Orbit
open PEqualNP.ReadOnceFormula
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


end Choice805.Orbit

namespace Choice805.Orbit.Eleven
open Choice805.SlotRelabel

def board (m : Mask) : S := Finset.univ.filter (fun i => m.val.testBit i.val)
def H (t : D) (m : Mask) := t.eval (input (board m))
def goodB (x : S) := wordList.any (fun w => decide (w⊆x))
def bad (m : Mask) := decide (4≤(board m).card ∧ (board m).card≤6) && !(goodB (board m))
private theorem goodB_iff {x : S} : goodB x=true ↔ good x := by
  simp only [goodB,List.any_eq_true,decide_eq_true_eq,good,list_word]
private theorem missed {v : V} {t : D} (ht : Narrow v t) {n : Mask} (hn : bad n=true) : H t n=false := by
  obtain ⟨band,wrong⟩:=Bool.and_eq_true_iff.mp hn
  cases e : H t n
  · rfl
  · have bx : 4≤(board n).card ∧ (board n).card≤6 := of_decide_eq_true band
    have g:=ht.sound _ bx e
    have b:=goodB_iff.mpr g
    simp [b] at wrong

structure Game (v : V) (z : Opt) (t : D) where
  r : Mask → Port → Bool
  c : Mask → Port → Bool
  edge : Port → Port → Bool
  row : ∀ p i j, i<j → r p i=true → r p j=true → edge i j=true
  col : ∀ n i j, i<j → c n i=true → c n j=true → edge i j=false
  yes : ∀ p k, r p k=true → value (board p) (raw v z k)=true
  no : ∀ n k, c n k=true → value (board n) (raw v z k)=false
  play : ∀ p n, H t p=true → bad n=true → ∃ k, r p k=true ∧ c n k=true

private theorem game {v : V} {z : Opt} {t : D} (ht : Narrow v t)
    (perm : ((List.finRange 16).map (raw v z)).Perm (tree t).leaves) : Nonempty (Game v z t) := by
  classical
  let obs := fun (i : Mask) (a : Atom) => value (board i) a
  obtain ⟨e,pick,dif,relR,relC⟩:=slots_game (raw v z) (List.finRange 16) (tree t) perm
    (by decide +kernel) obs obs
  let r := fun p k => decide (H t p=true ∧ ∃ n : Mask, bad n=true ∧ pick p n=k)
  let c := fun n k => decide (bad n=true ∧ ∃ p : Mask, H t p=true ∧ pick p n=k)
  have cellDiff (p n : Mask) (hp : H t p=true) (hn : bad n=true) :
      value (board p) (raw v z (pick p n))=true ∧ value (board n) (raw v z (pick p n))=false :=
    dif _ _ ((tree_eval t _).trans hp) ((tree_eval t _).trans (missed ht hn))
  refine ⟨⟨r,c,e,?_,?_,?_,?_,?_⟩⟩
  · intro p i j lt x y
    obtain ⟨_,n,_,hn⟩:=of_decide_eq_true x
    obtain ⟨_,m,_,hm⟩:=of_decide_eq_true y
    have ne : pick p n ≠ pick p m := by simpa only [hn,hm] using ne_of_lt lt
    simpa only [hn,hm] using relR p n m ne
  · intro n i j lt x y
    obtain ⟨_,p,_,hp⟩:=of_decide_eq_true x
    obtain ⟨_,q,_,hq⟩:=of_decide_eq_true y
    have ne : pick p n ≠ pick q n := by simpa only [hp,hq] using ne_of_lt lt
    simpa only [hp,hq] using relC p q n ne
  · intro p k hk
    obtain ⟨hp,n,hn,eq⟩:=of_decide_eq_true hk
    simpa only [eq] using (cellDiff p n hp hn).1
  · intro n k hk
    obtain ⟨hn,p,hp,eq⟩:=of_decide_eq_true hk
    simpa only [eq] using (cellDiff p n hp hn).2
  · intro p n hp hn
    exact ⟨pick p n,decide_eq_true ⟨hp,n,hn,rfl⟩,decide_eq_true ⟨hn,p,hp,rfl⟩⟩

private theorem stable : ∀ (v : V) (z : Opt) (k : Port), k≠15 → raw v z k=raw v 0 k := by
  set_option maxHeartbeats 0 in decide +kernel

private theorem allowed {v : V} {z : Opt} {t : D} (g : Game v z t) (p n : Mask) (options : List Port)
    (list : ∀ k, (k=15 ∨ value (board p) (raw v 0 k)=true ∧ value (board n) (raw v 0 k)=false) → k∈options)
    (hp : H t p=true) (hn : bad n=true) : options.any (fun k => g.r p k && g.c n k)=true := by
  obtain ⟨k,r,c⟩:=g.play p n hp hn
  refine List.any_eq_true.mpr ⟨k,list k ?_,Bool.and_eq_true_iff.mpr ⟨r,c⟩⟩
  by_cases eq : k=15
  · exact Or.inl eq
  · exact Or.inr (by simpa only [←stable v z k eq] using And.intro (g.yes p k r) (g.no n k c))

private def checkCover {m : Nat} (v : V) (r : M) (f : Fin m → Mask) :=
  decide (r.leaves.length≤12) && r.eval (input zeroWord) &&
    (clauses r).all goodB &&
    wordList.all (fun w => !(decide (v∈w)) || r.eval (input w) ||
       (List.finRange m).any (fun j => decide (w=board (f j))))

private theorem escape {v : V} {m : Nat} {r : M} {f : Fin m → Mask} (cert : checkCover v r f=true)
    {t : D} (ht : Narrow v t) (lost : ¬∃ q : M, Covers t q ∧ q.leaves.length≤12) :
    ∃ j, H t (f j)=true := by
  by_contra! absent
  simp only [checkCover,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨sz,zero⟩,safe⟩,coverage⟩:=cert
  obtain ⟨w,hw,ws,make⟩:=few_positive_cover ht.sound ht.five (positiveSmall ht)
  have eq:=unique_in_five (positiveSmall ht) hw (by decide +kernel : zeroWord∈legalWords) ws ht.pos
  rw [eq] at make
  apply lost
  refine ⟨r,make r zero ?_ ?_,sz⟩
  · intro y hy inc yes
    have vy : v∈y := inc (by rw [ht.neg];simp)
    have hit := coverage y ((list_word _).mpr hy)
    simp only [vy,decide_true,Bool.not_true,Bool.false_or,Bool.or_eq_true_iff,List.any_eq_true,decide_eq_true_eq] at hit
    rcases hit with ok|⟨j,_,eq⟩
    · exact ok
    · rw [eq] at yes
      have opp:=absent j
      exact False.elim (by change H t (f j)=true at yes; simp [yes] at opp)
  · intro x _ yes
    obtain ⟨c,hc,cs⟩ := (clause_iff _ _).mp yes
    obtain ⟨w,hw,sub⟩ := goodB_iff.mp (safe c hc)
    exact ⟨w,hw,sub.trans cs⟩

end Choice805.Orbit.Eleven


namespace Choice805.SlotRelabel
variable {α : Type} [DecidableEq α]
def PathFree (e : α → α → Bool) : Prop := ∀ a b c d,
  ¬(e a b=true ∧ e b c=true ∧ e c d=true ∧ e a c=false ∧ e a d=false ∧ e b d=false)
private theorem forkFree (side : α → Bool) (cut : Bool) (x y : α → α → Bool)
    (hx : PathFree x) (hy : PathFree y) : PathFree (branchRel side cut x y) := by
  intro a b c d pat
  have nx := hx a b c d
  have ny := hy a b c d
  cases a0 : side a <;> cases a1 : side b <;> cases a2 : side c <;> cases a3 : side d <;>
    cases cut <;> simp [branchRel,a0,a1,a2,a3] at pat <;> tauto
theorem meet_free (t : Tree α) : PathFree (meetAt t) := by
  induction t with
  | leaf => intro a b c d; simp [meetAt]
  | fork op a b ha hb => exact forkFree _ _ _ _ ha hb
theorem meet_sym (t : Tree α) (i j : α) : meetAt t i j=meetAt t j i := by
  induction t with
  | leaf => rfl
  | fork op a b ha hb =>
    by_cases hi : i∈a.leaves <;> by_cases hj : j∈a.leaves <;> simp [meetAt,branchRel,hi,hj,ha,hb]
end Choice805.SlotRelabel
namespace Choice805.TwelveCut
open Choice805.SlotRelabel
abbrev Atom := Fin 24
abbrev V := Fin 12
abbrev Name := Sum V (Fin 4)
def neg (i : V) : Atom := ⟨i.val,by omega⟩
def raw (e : Fin 4 → Atom) : Name → Atom := Sum.elim neg e
def sees (n : Nat) (a : Atom) : Bool := if a.val<12 then !n.testBit a.val else n.testBit (a.val-12)
end Choice805.TwelveCut
namespace Choice805.Orbit.TwelvePhysical
open Choice805.TwelveCut
open Choice805.SlotRelabel
open PEqualNP.MetaComplexity
open PEqualNP.ReadOnceFormula
abbrev A := Choice805.TwelveCut.Atom
abbrev Key := Choice805.TwelveCut.Name
def atom (a : V × Bool) : A :=
  if a.2 then ⟨12+a.1.val,by omega⟩ else Choice805.TwelveCut.neg a.1
def G (m : Nat) : S := Finset.univ.filter fun i => m.testBit i.val
def stree : D → Choice805.SlotRelabel.Tree A
  | .lit i b => .leaf (atom (i,b))
  | .and a b => .fork true (stree a) (stree b)
  | .or a b => .fork false (stree a) (stree b)
private theorem leaves_st (t : D) : (stree t).leaves=(slots t).map atom := by
  induction t <;> simp_all [stree,slots,Tree.leaves]
private theorem se (m : Nat) (i : V) (b : Bool) :
    Choice805.TwelveCut.sees m (atom (i,b))=(if b then input (G m) i else !(input (G m) i)) := by
  have ii:=i.isLt
  cases b <;> simp [atom,TwelveCut.neg,TwelveCut.sees,input,G,show ¬12+i.val<12 by omega]
theorem stree_eval (t : D) (m : Nat) :
    (stree t).eval (Choice805.TwelveCut.sees m)=t.eval (input (G m)) := by
  induction t with
  | lit i b => cases b <;> exact se m i _
  | and a b ha hb => simp [stree,Tree.eval,DMFormula.eval,ha,hb]
  | or a b ha hb => simp [stree,Tree.eval,DMFormula.eval,ha,hb]
private def fixed := (List.finRange 12)
private def baseline := fixed.map TwelveCut.neg
private def names : List Key := fixed.map Sum.inl ++ (List.finRange 4).map Sum.inr
private theorem concrete :
    baseline.Nodup ∧ baseline.length=12 ∧ names.Nodup := by decide +kernel

theorem inventory {t : D} (size : t.leaves=16) (negpool : pool false t=Finset.univ) :
    ∃ (e:Fin 4 → A) (u : Choice805.SlotRelabel.Tree Key), u.leaves.Nodup ∧
      ∀ m : Nat, u.eval (Choice805.TwelveCut.sees m ∘ Choice805.TwelveCut.raw e)=t.eval (input (G m)) := by
  have sub : ∀ a∈baseline, a∈(stree t).leaves := by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [leaves_st]
    apply List.mem_map.mpr
    exact ⟨(i,false),(slot_mem t i false).mpr (by rw [negpool];simp),rfl⟩
  obtain ⟨rest,pr⟩:=Eleven.peel baseline (stree t).leaves concrete.1 sub
  have ln : rest.length=4 := by
    have h:=pr.length_eq
    rw [leaves_st,List.length_map,slots_len,size,List.length_append,concrete.2.1] at h
    omega
  let e : Fin 4 → A := fun i => rest[i.val]'(by omega)
  have seq : (List.finRange 4).map e=rest := by
    apply List.ext_getElem
    · simp [ln]
    · intro k l r
      simp [e]
  have order : names.map (Choice805.TwelveCut.raw e)=baseline++rest := by
    simp [names,baseline,List.map_map,Function.comp_def,TwelveCut.raw]
    exact seq
  obtain ⟨u,nd,_,sim⟩:=physical_bank _ names (stree t) (order ▸ pr.symm) concrete.2.2
  exact ⟨e,u,nd,fun m => (sim _).trans (stree_eval t m)⟩

/-- A single edge relation and a fixed list of four extra signed labels work for
every accepted row and every rejected column, including repeated literals. -/
theorem path_free_games {t : D} (size : t.leaves=16) (negpool : pool false t=Finset.univ)
    (P N : Type) (p : P → Nat) (n : N → Nat)
    (yes : ∀ i, t.eval (input (G (p i)))=true)
    (no : ∀ j, t.eval (input (G (n j)))=false) :
    ∃ (e : Fin 4 → A) (edge : Key → Key → Bool) (rows : P → Key → Prop) (cols : N → Key → Prop),
      PathFree edge ∧ (∀ a b, edge a b = edge b a) ∧
      (∀ i a,rows i a → sees (p i) (raw e a)=true) ∧
      (∀ j a,cols j a → sees (n j) (raw e a)=false) ∧
      (∀ i a b,rows i a → rows i b → a≠b → edge a b=true) ∧
      (∀ j a b,cols j a → cols j b → a≠b → edge a b=false) ∧
      (∀ i j,∃ a,rows i a ∧ cols j a) := by
  obtain ⟨e,u,nd,sim⟩:=inventory size negpool
  let R := fun i => sees (p i) ∘ raw e
  let C := fun j => sees (n j) ∘ raw e
  let pick := fun i j => answer (R i) (C j) u
  have hit (i : P) (j : N) : R i (pick i j)=true ∧ C j (pick i j)=false :=
    success u _ _ ((sim (p i)).trans (yes i)) ((sim (n j)).trans (no j))
  refine ⟨e,meetAt u,fun i a => ∃ j,pick i j=a,fun j a => ∃ i,pick i j=a,
    meet_free u,meet_sym u,?_,?_,?_,?_,?_⟩
  · rintro i _ ⟨j,rfl⟩
    exact (hit i j).1
  · rintro j _ ⟨i,rfl⟩
    exact (hit i j).2
  · rintro i _ _ ⟨j,rfl⟩ ⟨k,rfl⟩ ne
    exact row_meet u nd _ _ _ ne
  · rintro j _ _ ⟨i,rfl⟩ ⟨k,rfl⟩ ne
    exact column_join u nd _ _ _ ne
  · intro i j
    exact ⟨pick i j,⟨j,rfl⟩,⟨i,rfl⟩⟩
end Choice805.Orbit.TwelvePhysical

namespace Choice805.Orbit.TwelvePhysical
open Choice805.TwelveCut Choice805.SlotRelabel
abbrev Port := Fin 16
def slot (k : Port) : Key := if h : k.val<12 then Sum.inl ⟨k.val,h⟩ else Sum.inr ⟨k.val-12,by omega⟩
private theorem indexes : (∀ x : Key,∃ k : Port,slot k=x) ∧
    ∀ a b : Port,a≠b → slot a≠slot b := by decide +kernel
structure Local {nr nc : Nat} (P : Fin nr → Nat) (N : Fin nc → Nat) (e : Fin 4 → A) where
  r : Fin nr → Port → Bool
  c : Fin nc → Port → Bool
  ed : Port → Port → Bool
  yes : ∀ i s,r i s=true → sees (P i) (raw e (slot s))=true
  no : ∀ j s,c j s=true → sees (N j) (raw e (slot s))=false
  rp : ∀ i a b,a≠b → r i a=true → r i b=true → ed a b=true
  cp : ∀ j a b,a≠b → c j a=true → c j b=true → ed a b=false
  cell : ∀ i j,∃ s,r i s=true ∧ c j s=true
  path : PathFree ed
theorem to_local {nr nc : Nat} (P : Fin nr→Nat) (N : Fin nc→Nat)
    {t : D} (size : t.leaves=16) (neg : pool false t=Finset.univ)
    (yes : ∀ i,t.eval (input (G (P i)))=true)
    (no : ∀ j,t.eval (input (G (N j)))=false) : ∃ e : Fin 4→A, Nonempty (Local P N e) := by
  classical
  obtain ⟨e,ed,rows,cols,path,sym,ry,cn,rp,cp,cell⟩:=path_free_games size neg _ _ P N yes no
  let r := fun i s => decide (rows i (slot s))
  let c := fun j s => decide (cols j (slot s))
  refine ⟨e,⟨⟨r,c,fun a b => ed (slot a) (slot b),?_,?_,?_,?_,?_,?_⟩⟩⟩
  · exact fun i _ h => ry i _ (of_decide_eq_true h)
  · exact fun j _ h => cn j _ (of_decide_eq_true h)
  · exact fun i a b neq x y => rp i _ _ (of_decide_eq_true x) (of_decide_eq_true y) (indexes.2 a b neq)
  · exact fun j a b neq x y => cp j _ _ (of_decide_eq_true x) (of_decide_eq_true y) (indexes.2 a b neq)
  · intro i j
    obtain ⟨s,hx,hy⟩:=cell i j
    obtain ⟨k,rfl⟩:=indexes.1 s
    exact ⟨k,decide_eq_true hx,decide_eq_true hy⟩
  · exact fun a b c d => path (slot a) (slot b) (slot c) (slot d)
private def extraPort (k : Fin 4) : Port := ⟨12+k.val,by omega⟩
private theorem asExtra (e : Fin 4→A) (k : Fin 4) : raw e (slot (extraPort k))=e k := by
  simp [raw,slot,extraPort,show ¬ 12+k.val < 12 by omega]
private theorem choose_atom (e : Fin 4→A) (k : Fin 4) :
    (List.finRange 24).any (fun a => decide (e k=a))=true := by
  exact List.any_eq_true.mpr ⟨e k,by simp,decide_eq_true rfl⟩
private theorem forbid_row {nr nc P N e} (g : @Local nr nc P N e)
    (i : Fin nr) (k : Fin 4) (a : A) (off : sees (P i) a=false) :
    decide (e k=a)=true → g.r i (extraPort k)=true → False := by
  intro sel chosen
  have y:=g.yes i _ chosen
  rw [asExtra,of_decide_eq_true sel,off] at y
  contradiction
private theorem forbid_col {nr nc P N e} (g : @Local nr nc P N e)
    (j : Fin nc) (k : Fin 4) (a : A) (on : sees (N j) a=true) :
    decide (e k=a)=true → g.c j (extraPort k)=true → False := by
  intro sel chosen
  have n:=g.no j _ chosen
  rw [asExtra,of_decide_eq_true sel,on] at n
  contradiction
private theorem unionHit {nr nc P N e} (g : @Local nr nc P N e) (i : Fin nr) (j : Fin nc)
    (opts : List Port) (listed : ∀ k : Port,(12≤k.val ∨ !(P i).testBit k.val=true ∧ (N j).testBit k.val=true) → k∈opts) :
    opts.any (fun k => g.r i k && g.c j k)=true := by
  obtain ⟨k,y,n⟩:=g.cell i j
  refine List.any_eq_true.mpr ⟨k,listed k ?_,Bool.and_eq_true_iff.mpr ⟨y,n⟩⟩
  by_cases h : k.val<12
  · right
    have a:=g.yes i k y
    have b:=g.no j k n
    constructor
    · simpa [raw,slot,h,Choice805.TwelveCut.neg,sees] using a
    · simpa [raw,slot,h,Choice805.TwelveCut.neg,sees] using b
  · exact Or.inl (by omega)
end Choice805.Orbit.TwelvePhysical

namespace Choice805.Orbit.TwelvePhysical
open Choice805.TwelveCut Choice805.SlotRelabel
private def vec {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
private theorem readvec {n : Nat} (f : Fin n → Bool) (i : Fin n) : (vec f).getLsbD i.val=f i := by
  simp only [vec,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
private def one (a : A) := vec (fun b => decide (a=b))
private theorem nonzero (a : A) : one a ≠ 0 := by
  intro bad
  have bit := readvec (fun b => decide (a=b)) a
  change (one a).getLsbD a.val=decide (a=a) at bit
  simp [bad] at bit
private theorem outside (a : A) (m : BitVec 24) (ok : m.getLsbD a.val=false) : one a &&& m=0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let b : A:=⟨j,hj⟩
  have v:=(readvec (fun x => decide (a=x)) b)
  change (one a).getLsbD j=decide (a=b) at v
  by_cases h : a=b
  · have no : m.getLsbD j=false := h ▸ ok
    simp [v,no]
  · simp [v,h]
private theorem rowBits {nr nc P N e} (g : @Local nr nc P N e) (i : Fin nr) (k : Fin 4)
    (m : BitVec 24) (ok : ∀ a : A,sees (P i) a=true → m.getLsbD a.val=false) :
    (vec (g.r i)).getLsbD (12+k.val)=true → one (e k) &&& m=0 := by
  intro bit
  have h:=g.yes i (extraPort k) ((readvec (g.r i) (extraPort k)).symm.trans bit)
  rw [asExtra] at h
  exact outside _ _ (ok _ h)
private theorem colBits {nr nc P N e} (g : @Local nr nc P N e) (j : Fin nc) (k : Fin 4)
    (m : BitVec 24) (ok : ∀ a : A,sees (N j) a=false → m.getLsbD a.val=false) :
    (vec (g.c j)).getLsbD (12+k.val)=true → one (e k) &&& m=0 := by
  intro bit
  have h:=g.no j (extraPort k) ((readvec (g.c j) (extraPort k)).symm.trans bit)
  rw [asExtra] at h
  exact outside _ _ (ok _ h)
private theorem matrixRow {nr nc P N e} (g : @Local nr nc P N e) (i : Fin nr) (a : Port)
    (z : BitVec 16) (diag : z.getLsbD a.val=false) :
    (vec (g.r i)).getLsbD a.val=true → vec (g.r i) &&& ~~~(vec (g.ed a)) &&& z=0 := by
  intro yes
  have hit:=(readvec (g.r i) a).symm.trans yes
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let b : Port:=⟨j,hj⟩
  have rb : (vec (g.r i)).getLsbD j=g.r i b:=readvec _ b
  have eb : (vec (g.ed a)).getLsbD j=g.ed a b:=readvec _ b
  by_cases eq : a=b
  · have dz : z.getLsbD j=false := eq ▸ diag
    simp [dz]
  · cases h : g.r i b with
    | false => simp [rb,h]
    | true => simp [rb,eb,h,g.rp i a b eq hit h,hj]
private theorem matrixCol {nr nc P N e} (g : @Local nr nc P N e) (j : Fin nc) (a : Port)
    (z : BitVec 16) (diag : z.getLsbD a.val=false) :
    (vec (g.c j)).getLsbD a.val=true → vec (g.c j) &&& vec (g.ed a) &&& z=0 := by
  intro yes
  have hit:=(readvec (g.c j) a).symm.trans yes
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let b : Port:=⟨k,hk⟩
  have rb : (vec (g.c j)).getLsbD k=g.c j b:=readvec _ b
  have eb : (vec (g.ed a)).getLsbD k=g.ed a b:=readvec _ b
  by_cases eq : a=b
  · have dz : z.getLsbD k=false := eq ▸ diag
    simp [dz]
  · cases h : g.c j b with
    | false => simp [rb,h]
    | true => simp [rb,eb,h,g.cp j a b eq hit h]
private theorem matrixHit {nr nc P N e} (g : @Local nr nc P N e) (i : Fin nr) (j : Fin nc)
    (z : BitVec 16) (valid : ∀ k : Port,(12≤k.val ∨ !(P i).testBit k.val=true ∧ (N j).testBit k.val=true) → z.getLsbD k.val=true) :
    vec (g.r i) &&& vec (g.c j) &&& z ≠ 0 := by
  obtain ⟨k,y,n⟩:=g.cell i j
  have present : z.getLsbD k.val=true := by
    apply valid
    by_cases h : k.val<12
    · have p:=g.yes i k y
      have q:=g.no j k n
      exact Or.inr ⟨by simpa [raw,slot,h,Choice805.TwelveCut.neg,sees] using p,
        by simpa [raw,slot,h,Choice805.TwelveCut.neg,sees] using q⟩
    · exact Or.inl (by omega)
  intro wrong
  have bit:=congrArg (fun (u : BitVec 16)=>u.getLsbD k.val) wrong
  simp [readvec,y,n,present] at bit
end Choice805.Orbit.TwelvePhysical
