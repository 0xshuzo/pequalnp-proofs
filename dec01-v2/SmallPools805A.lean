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


namespace SmallPools
private def dict : Array M := #[
(.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)),
(.node .and (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11))))),
(.node .and (.node .and (.leaf 1) (.leaf 3)) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .or (.node .and (.leaf 7) (.leaf 10)) (.node .and (.leaf 6) (.leaf 11))))),
(.node .and (.node .and (.leaf 2) (.leaf 3)) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .or (.node .and (.leaf 6) (.leaf 10)) (.node .and (.leaf 8) (.leaf 11))))),
(.node .and (.node .and (.leaf 0) (.leaf 4)) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .or (.node .and (.leaf 7) (.leaf 10)) (.node .and (.leaf 6) (.leaf 11))))),
(.node .and (.node .and (.leaf 1) (.leaf 4)) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .or (.node .and (.leaf 6) (.leaf 10)) (.node .and (.leaf 8) (.leaf 11))))),
(.node .and (.node .and (.leaf 2) (.leaf 4)) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11))))),
(.node .and (.node .and (.leaf 0) (.leaf 5)) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .or (.node .and (.leaf 6) (.leaf 10)) (.node .and (.leaf 8) (.leaf 11))))),
(.node .and (.node .and (.leaf 1) (.leaf 5)) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11))))),
(.node .and (.node .and (.leaf 2) (.leaf 5)) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .or (.node .and (.leaf 7) (.leaf 10)) (.node .and (.leaf 6) (.leaf 11))))),
(.node .and (.node .and (.leaf 0) (.leaf 6)) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 4) (.leaf 11))))),
(.node .and (.node .and (.leaf 1) (.leaf 6)) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .or (.node .and (.leaf 4) (.leaf 10)) (.node .and (.leaf 3) (.leaf 11))))),
(.node .and (.node .and (.leaf 2) (.leaf 6)) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .or (.node .and (.leaf 3) (.leaf 10)) (.node .and (.leaf 5) (.leaf 11))))),
(.node .and (.node .and (.leaf 3) (.leaf 6)) (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .or (.node .and (.leaf 2) (.leaf 10)) (.node .and (.leaf 1) (.leaf 11))))),
(.node .and (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 6)) (.leaf 11)),
(.node .and (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 6)) (.leaf 10)),
(.node .and (.node .and (.leaf 4) (.leaf 6)) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .or (.node .and (.leaf 1) (.leaf 10)) (.node .and (.leaf 0) (.leaf 11))))),
(.node .and (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 6)) (.leaf 11)),
(.node .and (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 6)) (.leaf 10)),
(.node .and (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 6)) (.leaf 9)),
(.node .and (.node .and (.leaf 5) (.leaf 6)) (.node .or (.node .and (.leaf 1) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 10)) (.node .and (.leaf 2) (.leaf 11))))),
(.node .and (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 6)) (.leaf 10)),
(.node .and (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 6)) (.leaf 9)),
(.node .and (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 6)) (.leaf 11)),
(.node .and (.node .and (.leaf 0) (.leaf 7)) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .or (.node .and (.leaf 4) (.leaf 10)) (.node .and (.leaf 3) (.leaf 11))))),
(.node .and (.node .and (.leaf 1) (.leaf 7)) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .or (.node .and (.leaf 3) (.leaf 10)) (.node .and (.leaf 5) (.leaf 11))))),
(.node .and (.node .and (.leaf 2) (.leaf 7)) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 4) (.leaf 11))))),
(.node .and (.node .and (.leaf 3) (.leaf 7)) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .or (.node .and (.leaf 1) (.leaf 10)) (.node .and (.leaf 0) (.leaf 11))))),
(.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 7)) (.leaf 11)),
(.node .and (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 7)) (.leaf 10)),
(.node .and (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 7)) (.leaf 9)),
(.node .and (.node .and (.leaf 4) (.leaf 7)) (.node .or (.node .and (.leaf 1) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 10)) (.node .and (.leaf 2) (.leaf 11))))),
(.node .and (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 7)) (.leaf 10)),
(.node .and (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 7)) (.leaf 9)),
(.node .and (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 7)) (.leaf 11)),
(.node .and (.node .and (.leaf 5) (.leaf 7)) (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .or (.node .and (.leaf 2) (.leaf 10)) (.node .and (.leaf 1) (.leaf 11))))),
(.node .and (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 7)) (.leaf 9)),
(.node .and (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 7)) (.leaf 11)),
(.node .and (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 7)) (.leaf 10)),
(.node .and (.node .and (.leaf 0) (.leaf 8)) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .or (.node .and (.leaf 3) (.leaf 10)) (.node .and (.leaf 5) (.leaf 11))))),
(.node .and (.node .and (.leaf 1) (.leaf 8)) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 4) (.leaf 11))))),
(.node .and (.node .and (.leaf 2) (.leaf 8)) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .or (.node .and (.leaf 4) (.leaf 10)) (.node .and (.leaf 3) (.leaf 11))))),
(.node .and (.node .and (.leaf 3) (.leaf 8)) (.node .or (.node .and (.leaf 1) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 10)) (.node .and (.leaf 2) (.leaf 11))))),
(.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 8)) (.leaf 10)),
(.node .and (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 8)) (.leaf 9)),
(.node .and (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 8)) (.leaf 11)),
(.node .and (.node .and (.leaf 4) (.leaf 8)) (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .or (.node .and (.leaf 2) (.leaf 10)) (.node .and (.leaf 1) (.leaf 11))))),
(.node .and (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 8)) (.leaf 9)),
(.node .and (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 8)) (.leaf 11)),
(.node .and (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 8)) (.leaf 10)),
(.node .and (.node .and (.leaf 5) (.leaf 8)) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .or (.node .and (.leaf 1) (.leaf 10)) (.node .and (.leaf 0) (.leaf 11))))),
(.node .and (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 8)) (.leaf 11)),
(.node .and (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 8)) (.leaf 10)),
(.node .and (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 8)) (.leaf 9)),
(.node .and (.node .and (.leaf 0) (.leaf 9)) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8))))),
(.node .and (.node .and (.leaf 1) (.leaf 9)) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .or (.node .and (.leaf 4) (.leaf 7)) (.node .and (.leaf 3) (.leaf 8))))),
(.node .and (.node .and (.leaf 2) (.leaf 9)) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .or (.node .and (.leaf 3) (.leaf 7)) (.node .and (.leaf 5) (.leaf 8))))),
(.node .and (.node .and (.leaf 3) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8))))),
(.node .and (.node .and (.leaf 4) (.leaf 9)) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .or (.node .and (.leaf 1) (.leaf 7)) (.node .and (.leaf 0) (.leaf 8))))),
(.node .and (.node .and (.leaf 5) (.leaf 9)) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .or (.node .and (.leaf 0) (.leaf 7)) (.node .and (.leaf 2) (.leaf 8))))),
(.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5))))),
(.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4)))),
(.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5)))),
(.node .and (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))),
(.node .and (.node .and (.leaf 7) (.leaf 9)) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5))))),
(.node .and (.node .and (.leaf 7) (.leaf 9)) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4)))),
(.node .and (.node .and (.leaf 7) (.leaf 9)) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 0) (.leaf 5)))),
(.node .and (.node .and (.leaf 7) (.leaf 9)) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5)))),
(.node .and (.node .and (.leaf 3) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7)))),
(.node .and (.node .and (.leaf 4) (.leaf 9)) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 1) (.leaf 7)))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 7)))),
(.node .and (.node .and (.leaf 2) (.leaf 9)) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 3) (.leaf 7)))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 2) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 3) (.leaf 7)))))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 6)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4)))))),
(.node .and (.node .and (.leaf 5) (.leaf 9)) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 0) (.leaf 7)))),
(.node .and (.node .and (.leaf 0) (.leaf 9)) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .and (.leaf 5) (.leaf 7)))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 0) (.leaf 7)))))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 0) (.leaf 5)))))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 6)) (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 7)))),
(.node .and (.node .and (.leaf 1) (.leaf 9)) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 4) (.leaf 7)))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 6)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5)))))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 6)) (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 7)))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 6)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 4) (.leaf 7)))))),
(.node .and (.node .and (.leaf 8) (.leaf 9)) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5))))),
(.node .and (.node .and (.leaf 8) (.leaf 9)) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 0) (.leaf 4)))),
(.node .and (.node .and (.leaf 8) (.leaf 9)) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 2) (.leaf 5)))),
(.node .and (.node .and (.leaf 8) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5)))),
(.node .and (.node .and (.leaf 3) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 1) (.leaf 8)))),
(.node .and (.node .and (.leaf 4) (.leaf 9)) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 0) (.leaf 8)))),
(.node .and (.node .and (.leaf 0) (.leaf 9)) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .and (.leaf 4) (.leaf 8)))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 0) (.leaf 4)))))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 4) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 0) (.leaf 8)))))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 6)) (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 8)))),
(.node .and (.node .and (.leaf 5) (.leaf 9)) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 2) (.leaf 8)))),
(.node .and (.node .and (.leaf 1) (.leaf 9)) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 3) (.leaf 8)))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 3) (.leaf 8)))))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 8)))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 6)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 2) (.leaf 5)))))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 6)) (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 8)))),
(.node .and (.node .and (.leaf 2) (.leaf 9)) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 5) (.leaf 8)))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 6)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5)))))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 6)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 2) (.leaf 8)))))),
(.node .and (.node .and (.leaf 3) (.leaf 9)) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8)))),
(.node .and (.node .and (.leaf 4) (.leaf 9)) (.node .or (.node .and (.leaf 1) (.leaf 7)) (.node .and (.leaf 0) (.leaf 8)))),
(.node .and (.node .and (.leaf 1) (.leaf 9)) (.node .or (.node .and (.leaf 4) (.leaf 7)) (.node .and (.leaf 3) (.leaf 8)))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 7)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 0) (.leaf 4)))))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 7)) (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 8)))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 7)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 4) (.leaf 7)) (.node .and (.leaf 3) (.leaf 8)))))),
(.node .and (.node .and (.leaf 5) (.leaf 9)) (.node .or (.node .and (.leaf 0) (.leaf 7)) (.node .and (.leaf 2) (.leaf 8)))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 7)) (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 8)))),
(.node .and (.node .and (.leaf 2) (.leaf 9)) (.node .or (.node .and (.leaf 3) (.leaf 7)) (.node .and (.leaf 5) (.leaf 8)))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 7)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 0) (.leaf 7)) (.node .and (.leaf 2) (.leaf 8)))))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 7)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 2) (.leaf 5)))))),
(.node .and (.node .and (.leaf 0) (.leaf 9)) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 7)) (.node .and (.leaf 0) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 7)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5)))))),
(.node .and (.leaf 9) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 7)) (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 8)))),
(.node .and (.node .and (.leaf 0) (.leaf 10)) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .or (.node .and (.leaf 4) (.leaf 7)) (.node .and (.leaf 3) (.leaf 8))))),
(.node .and (.node .and (.leaf 1) (.leaf 10)) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .or (.node .and (.leaf 3) (.leaf 7)) (.node .and (.leaf 5) (.leaf 8))))),
(.node .and (.node .and (.leaf 2) (.leaf 10)) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8))))),
(.node .and (.node .and (.leaf 3) (.leaf 10)) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .or (.node .and (.leaf 1) (.leaf 7)) (.node .and (.leaf 0) (.leaf 8))))),
(.node .and (.node .and (.leaf 4) (.leaf 10)) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .or (.node .and (.leaf 0) (.leaf 7)) (.node .and (.leaf 2) (.leaf 8))))),
(.node .and (.node .and (.leaf 5) (.leaf 10)) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8))))),
(.node .and (.node .and (.leaf 6) (.leaf 10)) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5))))),
(.node .and (.node .and (.leaf 6) (.leaf 10)) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4)))),
(.node .and (.node .and (.leaf 6) (.leaf 10)) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 0) (.leaf 5)))),
(.node .and (.node .and (.leaf 6) (.leaf 10)) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5)))),
(.node .and (.node .and (.leaf 7) (.leaf 10)) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5))))),
(.node .and (.node .and (.leaf 7) (.leaf 10)) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 0) (.leaf 4)))),
(.node .and (.node .and (.leaf 7) (.leaf 10)) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 2) (.leaf 5)))),
(.node .and (.node .and (.leaf 7) (.leaf 10)) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5)))),
(.node .and (.node .and (.leaf 3) (.leaf 10)) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 1) (.leaf 7)))),
(.node .and (.node .and (.leaf 4) (.leaf 10)) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 0) (.leaf 7)))),
(.node .and (.node .and (.leaf 1) (.leaf 10)) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 3) (.leaf 7)))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 6)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 0) (.leaf 4)))))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 7)))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 3) (.leaf 7)))))),
(.node .and (.node .and (.leaf 5) (.leaf 10)) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7)))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 6)) (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 7)))),
(.node .and (.node .and (.leaf 2) (.leaf 10)) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .and (.leaf 5) (.leaf 7)))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7)))))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 2) (.leaf 5)))))),
(.node .and (.node .and (.leaf 0) (.leaf 10)) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 4) (.leaf 7)))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 6)) (.node .and (.leaf 0) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 4) (.leaf 7)))))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 6)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5)))))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 6)) (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 7)))),
(.node .and (.node .and (.leaf 8) (.leaf 10)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5))))),
(.node .and (.node .and (.leaf 8) (.leaf 10)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4)))),
(.node .and (.node .and (.leaf 8) (.leaf 10)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5)))),
(.node .and (.node .and (.leaf 8) (.leaf 10)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))),
(.node .and (.node .and (.leaf 3) (.leaf 10)) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 0) (.leaf 8)))),
(.node .and (.node .and (.leaf 4) (.leaf 10)) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 2) (.leaf 8)))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 6)) (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 8)))),
(.node .and (.node .and (.leaf 2) (.leaf 10)) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .and (.leaf 4) (.leaf 8)))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4)))))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 4) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 2) (.leaf 8)))))),
(.node .and (.node .and (.leaf 5) (.leaf 10)) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 1) (.leaf 8)))),
(.node .and (.node .and (.leaf 0) (.leaf 10)) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 3) (.leaf 8)))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 6)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5)))))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 0) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 3) (.leaf 8)))))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 8)))),
(.node .and (.node .and (.leaf 1) (.leaf 10)) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 5) (.leaf 8)))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 6)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 1) (.leaf 8)))))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 6)) (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 8)))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 6)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))))),
(.node .and (.node .and (.leaf 3) (.leaf 10)) (.node .or (.node .and (.leaf 1) (.leaf 7)) (.node .and (.leaf 0) (.leaf 8)))),
(.node .and (.node .and (.leaf 4) (.leaf 10)) (.node .or (.node .and (.leaf 0) (.leaf 7)) (.node .and (.leaf 2) (.leaf 8)))),
(.node .and (.node .and (.leaf 0) (.leaf 10)) (.node .or (.node .and (.leaf 4) (.leaf 7)) (.node .and (.leaf 3) (.leaf 8)))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 7)) (.node .and (.leaf 0) (.node .or (.node .and (.leaf 4) (.leaf 7)) (.node .and (.leaf 3) (.leaf 8)))))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 7)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4)))))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 7)) (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 8)))),
(.node .and (.node .and (.leaf 5) (.leaf 10)) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8)))),
(.node .and (.node .and (.leaf 1) (.leaf 10)) (.node .or (.node .and (.leaf 3) (.leaf 7)) (.node .and (.leaf 5) (.leaf 8)))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 7)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5)))))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 7)) (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 8)))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 7)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8)))))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 7)) (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 8)))),
(.node .and (.node .and (.leaf 2) (.leaf 10)) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 7)) (.node .and (.leaf 2) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))))),
(.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 7)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))))),
(.node .and (.node .and (.leaf 3) (.leaf 6)) (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .and (.leaf 2) (.leaf 10)))),
(.node .and (.node .and (.leaf 4) (.leaf 6)) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 1) (.leaf 10)))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 10)))),
(.node .and (.node .and (.leaf 2) (.leaf 6)) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 3) (.leaf 10)))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 2) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 3) (.leaf 10)))))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4)))))),
(.node .and (.node .and (.leaf 5) (.leaf 6)) (.node .or (.node .and (.leaf 1) (.leaf 9)) (.node .and (.leaf 0) (.leaf 10)))),
(.node .and (.node .and (.leaf 0) (.leaf 6)) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 5) (.leaf 10)))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 1) (.leaf 9)) (.node .and (.leaf 0) (.leaf 10)))))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 0) (.leaf 5)))))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 9)) (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 10)))),
(.node .and (.node .and (.leaf 1) (.leaf 6)) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 4) (.leaf 10)))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5)))))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 9)) (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 10)))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 9)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 4) (.leaf 10)))))),
(.node .and (.node .and (.leaf 3) (.leaf 7)) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 1) (.leaf 10)))),
(.node .and (.node .and (.leaf 4) (.leaf 7)) (.node .or (.node .and (.leaf 1) (.leaf 9)) (.node .and (.leaf 0) (.leaf 10)))),
(.node .and (.node .and (.leaf 1) (.leaf 7)) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 3) (.leaf 10)))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 0) (.leaf 4)))))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 10)))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 3) (.leaf 10)))))),
(.node .and (.node .and (.leaf 5) (.leaf 7)) (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .and (.leaf 2) (.leaf 10)))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 10)))),
(.node .and (.node .and (.leaf 2) (.leaf 7)) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 5) (.leaf 10)))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .and (.leaf 2) (.leaf 10)))))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 2) (.leaf 5)))))),
(.node .and (.node .and (.leaf 0) (.leaf 7)) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 4) (.leaf 10)))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 9)) (.node .and (.leaf 0) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 4) (.leaf 10)))))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5)))))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 9)) (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 10)))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 10)))),
(.node .and (.node .and (.leaf 2) (.leaf 3)) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 2) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 1) (.leaf 7)))))),
(.node .and (.node .and (.leaf 1) (.leaf 4)) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 0) (.leaf 7)))))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 0) (.leaf 7)) (.leaf 10)))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 4) (.leaf 7)) (.leaf 10)))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 3) (.leaf 7)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 3) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))))),
(.node .and (.node .and (.leaf 0) (.leaf 5)) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 0) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7)))))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 2) (.leaf 7)) (.leaf 10)))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 3) (.leaf 7)) (.leaf 10)))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .and (.leaf 5) (.leaf 7)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 4) (.leaf 7)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 4) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 6) (.leaf 10)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 5) (.leaf 7)) (.leaf 10)))),
(.node .and (.node .and (.leaf 3) (.leaf 8)) (.node .or (.node .and (.leaf 1) (.leaf 9)) (.node .and (.leaf 0) (.leaf 10)))),
(.node .and (.node .and (.leaf 4) (.leaf 8)) (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .and (.leaf 2) (.leaf 10)))),
(.node .and (.node .and (.leaf 0) (.leaf 8)) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 3) (.leaf 10)))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 0) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 3) (.leaf 10)))))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4)))))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 10)))),
(.node .and (.node .and (.leaf 5) (.leaf 8)) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 1) (.leaf 10)))),
(.node .and (.node .and (.leaf 1) (.leaf 8)) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 5) (.leaf 10)))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5)))))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 9)) (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 10)))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 1) (.leaf 10)))))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 10)))),
(.node .and (.node .and (.leaf 2) (.leaf 8)) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 4) (.leaf 10)))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 9)) (.node .and (.leaf 2) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 4) (.leaf 10)))))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))))),
(.node .and (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .and (.leaf 8) (.leaf 10)))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 1) (.leaf 9)) (.node .and (.leaf 0) (.leaf 10)))))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 0) (.leaf 8)))))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 8)) (.leaf 9)) (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 10)))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 8)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 6)) (.leaf 10)))),
(.node .and (.node .and (.leaf 2) (.leaf 4)) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .and (.leaf 8) (.leaf 10)))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .and (.leaf 2) (.leaf 10)))))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 2) (.leaf 8)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 3) (.leaf 10)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 8)) (.leaf 9)) (.node .and (.node .and (.leaf 4) (.leaf 6)) (.leaf 10)))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .and (.leaf 4) (.leaf 8)))))),
(.node .and (.node .and (.leaf 1) (.leaf 5)) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .and (.leaf 8) (.leaf 10)))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 1) (.leaf 8)))))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 8)) (.leaf 9)) (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 10)))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 1) (.leaf 10)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 3) (.leaf 8)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 5) (.leaf 10)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 8)) (.leaf 9)) (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 10)))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 8)) (.leaf 9)) (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 10)))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 5) (.leaf 8)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 4) (.leaf 10)))))),
(.node .and (.node .and (.leaf 1) (.leaf 3)) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 7) (.leaf 10)))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 8)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 1) (.leaf 7)) (.node .and (.leaf 0) (.leaf 8)))))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 7)) (.leaf 9)) (.node .and (.node .and (.leaf 0) (.leaf 8)) (.leaf 10)))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 7) (.leaf 10)))))),
(.node .and (.node .and (.leaf 0) (.leaf 4)) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 7) (.leaf 10)))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 0) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 7) (.leaf 10)))))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 8)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 0) (.leaf 7)) (.node .and (.leaf 2) (.leaf 8)))))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 9)) (.node .and (.node .and (.leaf 2) (.leaf 8)) (.leaf 10)))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 8)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 4) (.leaf 7)) (.node .and (.leaf 3) (.leaf 8)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 3) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 7) (.leaf 10)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 7)) (.leaf 9)) (.node .and (.node .and (.leaf 4) (.leaf 8)) (.leaf 10)))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 7)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 8)) (.leaf 10)))),
(.node .and (.node .and (.leaf 2) (.leaf 5)) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 7) (.leaf 10)))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 2) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 7) (.leaf 10)))))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 8)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 7)) (.leaf 9)) (.node .and (.node .and (.leaf 3) (.leaf 8)) (.leaf 10)))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 8)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 3) (.leaf 7)) (.node .and (.leaf 5) (.leaf 8)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 7) (.leaf 10)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 4) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 7) (.leaf 10)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 7)) (.leaf 9)) (.node .and (.node .and (.leaf 5) (.leaf 8)) (.leaf 10)))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 8)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))))),
(.node .and (.node .and (.leaf 0) (.leaf 11)) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .or (.node .and (.leaf 3) (.leaf 7)) (.node .and (.leaf 5) (.leaf 8))))),
(.node .and (.node .and (.leaf 1) (.leaf 11)) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8))))),
(.node .and (.node .and (.leaf 2) (.leaf 11)) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .or (.node .and (.leaf 4) (.leaf 7)) (.node .and (.leaf 3) (.leaf 8))))),
(.node .and (.node .and (.leaf 3) (.leaf 11)) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .or (.node .and (.leaf 0) (.leaf 7)) (.node .and (.leaf 2) (.leaf 8))))),
(.node .and (.node .and (.leaf 4) (.leaf 11)) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8))))),
(.node .and (.node .and (.leaf 5) (.leaf 11)) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .or (.node .and (.leaf 1) (.leaf 7)) (.node .and (.leaf 0) (.leaf 8))))),
(.node .and (.node .and (.leaf 6) (.leaf 11)) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5))))),
(.node .and (.node .and (.leaf 6) (.leaf 11)) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 0) (.leaf 4)))),
(.node .and (.node .and (.leaf 6) (.leaf 11)) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 2) (.leaf 5)))),
(.node .and (.node .and (.leaf 6) (.leaf 11)) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5)))),
(.node .and (.node .and (.leaf 7) (.leaf 11)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5))))),
(.node .and (.node .and (.leaf 7) (.leaf 11)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4)))),
(.node .and (.node .and (.leaf 7) (.leaf 11)) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5)))),
(.node .and (.node .and (.leaf 7) (.leaf 11)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))),
(.node .and (.node .and (.leaf 3) (.leaf 11)) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 0) (.leaf 7)))),
(.node .and (.node .and (.leaf 4) (.leaf 11)) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7)))),
(.node .and (.node .and (.leaf 0) (.leaf 11)) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 3) (.leaf 7)))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 0) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 3) (.leaf 7)))))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 6)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4)))))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 7)))),
(.node .and (.node .and (.leaf 5) (.leaf 11)) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 1) (.leaf 7)))),
(.node .and (.node .and (.leaf 1) (.leaf 11)) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .and (.leaf 5) (.leaf 7)))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5)))))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 6)) (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 7)))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 1) (.leaf 7)))))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 6)) (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 7)))),
(.node .and (.node .and (.leaf 2) (.leaf 11)) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 4) (.leaf 7)))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 6)) (.node .and (.leaf 2) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 4) (.leaf 7)))))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 6)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))))),
(.node .and (.node .and (.leaf 8) (.leaf 11)) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5))))),
(.node .and (.node .and (.leaf 8) (.leaf 11)) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4)))),
(.node .and (.node .and (.leaf 8) (.leaf 11)) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 0) (.leaf 5)))),
(.node .and (.node .and (.leaf 8) (.leaf 11)) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5)))),
(.node .and (.node .and (.leaf 3) (.leaf 11)) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 2) (.leaf 8)))),
(.node .and (.node .and (.leaf 4) (.leaf 11)) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 1) (.leaf 8)))),
(.node .and (.node .and (.leaf 1) (.leaf 11)) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .and (.leaf 4) (.leaf 8)))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 4) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 1) (.leaf 8)))))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 6)) (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 8)))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4)))))),
(.node .and (.node .and (.leaf 5) (.leaf 11)) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 0) (.leaf 8)))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 8)))),
(.node .and (.node .and (.leaf 2) (.leaf 11)) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 3) (.leaf 8)))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 6)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 0) (.leaf 5)))))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 6)) (.node .and (.leaf 2) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 3) (.leaf 8)))))),
(.node .and (.node .and (.leaf 0) (.leaf 11)) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 5) (.leaf 8)))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 6)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5)))))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 6)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 0) (.leaf 8)))))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 6)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 8)))),
(.node .and (.node .and (.leaf 3) (.leaf 11)) (.node .or (.node .and (.leaf 0) (.leaf 7)) (.node .and (.leaf 2) (.leaf 8)))),
(.node .and (.node .and (.leaf 4) (.leaf 11)) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8)))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 7)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 8)))),
(.node .and (.node .and (.leaf 2) (.leaf 11)) (.node .or (.node .and (.leaf 4) (.leaf 7)) (.node .and (.leaf 3) (.leaf 8)))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 7)) (.node .and (.leaf 2) (.node .or (.node .and (.leaf 4) (.leaf 7)) (.node .and (.leaf 3) (.leaf 8)))))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 7)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4)))))),
(.node .and (.node .and (.leaf 5) (.leaf 11)) (.node .or (.node .and (.leaf 1) (.leaf 7)) (.node .and (.leaf 0) (.leaf 8)))),
(.node .and (.node .and (.leaf 0) (.leaf 11)) (.node .or (.node .and (.leaf 3) (.leaf 7)) (.node .and (.leaf 5) (.leaf 8)))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 7)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 1) (.leaf 7)) (.node .and (.leaf 0) (.leaf 8)))))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 7)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 0) (.leaf 5)))))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 7)) (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 8)))),
(.node .and (.node .and (.leaf 1) (.leaf 11)) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 7)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5)))))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 7)) (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 8)))),
(.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 7)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))))),
(.node .and (.node .and (.leaf 3) (.leaf 6)) (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .and (.leaf 1) (.leaf 11)))),
(.node .and (.node .and (.leaf 4) (.leaf 6)) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 0) (.leaf 11)))),
(.node .and (.node .and (.leaf 0) (.leaf 6)) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 4) (.leaf 11)))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 0) (.leaf 4)))))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 4) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 0) (.leaf 11)))))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 11)))),
(.node .and (.node .and (.leaf 5) (.leaf 6)) (.node .or (.node .and (.leaf 1) (.leaf 9)) (.node .and (.leaf 2) (.leaf 11)))),
(.node .and (.node .and (.leaf 1) (.leaf 6)) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 3) (.leaf 11)))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 3) (.leaf 11)))))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 11)))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 2) (.leaf 5)))))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 9)) (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 11)))),
(.node .and (.node .and (.leaf 2) (.leaf 6)) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 5) (.leaf 11)))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5)))))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 9)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 1) (.leaf 9)) (.node .and (.leaf 2) (.leaf 11)))))),
(.node .and (.node .and (.leaf 3) (.leaf 7)) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 0) (.leaf 11)))),
(.node .and (.node .and (.leaf 4) (.leaf 7)) (.node .or (.node .and (.leaf 1) (.leaf 9)) (.node .and (.leaf 2) (.leaf 11)))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 9)) (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 11)))),
(.node .and (.node .and (.leaf 2) (.leaf 7)) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 4) (.leaf 11)))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4)))))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 4) (.node .or (.node .and (.leaf 1) (.leaf 9)) (.node .and (.leaf 2) (.leaf 11)))))),
(.node .and (.node .and (.leaf 5) (.leaf 7)) (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .and (.leaf 1) (.leaf 11)))),
(.node .and (.node .and (.leaf 0) (.leaf 7)) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 3) (.leaf 11)))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5)))))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 0) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 3) (.leaf 11)))))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 11)))),
(.node .and (.node .and (.leaf 1) (.leaf 7)) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 5) (.leaf 11)))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 9)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .and (.leaf 1) (.leaf 11)))))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 9)) (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 11)))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))))),
(.node .and (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .and (.leaf 7) (.leaf 11)))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 0) (.leaf 7)))))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 0) (.leaf 11)))))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 7)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 6)) (.leaf 11)))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 9)) (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 11)))),
(.node .and (.node .and (.leaf 2) (.leaf 4)) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .and (.leaf 7) (.leaf 11)))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7)))))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 1) (.leaf 9)) (.node .and (.leaf 2) (.leaf 11)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 3) (.leaf 7)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 7)) (.leaf 9)) (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 11)))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 4) (.leaf 11)))))),
(.node .and (.node .and (.leaf 1) (.leaf 5)) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .and (.leaf 7) (.leaf 11)))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .and (.leaf 1) (.leaf 11)))))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 7)) (.leaf 9)) (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 11)))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 1) (.leaf 7)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 3) (.leaf 11)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .and (.leaf 5) (.leaf 7)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 7)) (.leaf 9)) (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 11)))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 7)) (.leaf 9)) (.node .and (.node .and (.leaf 4) (.leaf 6)) (.leaf 11)))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 7) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 5) (.leaf 11)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 4) (.leaf 7)))))),
(.node .and (.node .and (.leaf 3) (.leaf 8)) (.node .or (.node .and (.leaf 1) (.leaf 9)) (.node .and (.leaf 2) (.leaf 11)))),
(.node .and (.node .and (.leaf 4) (.leaf 8)) (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .and (.leaf 1) (.leaf 11)))),
(.node .and (.node .and (.leaf 1) (.leaf 8)) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 4) (.leaf 11)))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 4) (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .and (.leaf 1) (.leaf 11)))))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 9)) (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 11)))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4)))))),
(.node .and (.node .and (.leaf 5) (.leaf 8)) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 0) (.leaf 11)))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 11)))),
(.node .and (.node .and (.leaf 2) (.leaf 8)) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 3) (.leaf 11)))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 0) (.leaf 5)))))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 9)) (.node .and (.leaf 2) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 3) (.leaf 11)))))),
(.node .and (.node .and (.leaf 0) (.leaf 8)) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 5) (.leaf 11)))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5)))))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 9)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 0) (.leaf 11)))))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 11)))),
(.node .and (.node .and (.leaf 1) (.leaf 3)) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 6) (.leaf 11)))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 6) (.leaf 11)))))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 2) (.leaf 8)) (.leaf 11)))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 8)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 2) (.leaf 8)))))),
(.node .and (.node .and (.leaf 0) (.leaf 4)) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 6) (.leaf 11)))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 8)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 1) (.leaf 8)))))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 0) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 6) (.leaf 11)))))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 8)) (.leaf 11)))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 4) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 6) (.leaf 11)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 8)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .and (.leaf 4) (.leaf 8)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 3) (.leaf 8)) (.leaf 11)))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 0) (.leaf 8)) (.leaf 11)))),
(.node .and (.node .and (.leaf 2) (.leaf 5)) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 6) (.leaf 11)))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 8)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 0) (.leaf 8)))))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 2) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 6) (.leaf 11)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 5) (.leaf 8)) (.leaf 11)))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 3) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 6) (.leaf 11)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 8)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 3) (.leaf 8)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 8)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 5) (.leaf 8)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.leaf 4) (.leaf 8)) (.leaf 11)))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 8) (.leaf 9)) (.node .and (.leaf 6) (.leaf 11)))))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 8)) (.leaf 9)) (.node .and (.node .and (.leaf 0) (.leaf 7)) (.leaf 11)))),
(.node .and (.node .and (.leaf 2) (.leaf 3)) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 8) (.leaf 11)))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 0) (.leaf 7)) (.node .and (.leaf 2) (.leaf 8)))))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 1) (.leaf 9)) (.node .and (.leaf 2) (.leaf 11)))))),
(.node .and (.node .and (.leaf 1) (.leaf 4)) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 8) (.leaf 11)))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .and (.leaf 1) (.leaf 11)))))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 8)) (.leaf 9)) (.node .and (.node .and (.leaf 2) (.leaf 7)) (.leaf 11)))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 8)) (.leaf 9)) (.node .and (.node .and (.leaf 3) (.leaf 7)) (.leaf 11)))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .and (.leaf 4) (.leaf 11)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 4) (.leaf 7)) (.node .and (.leaf 3) (.leaf 8)))))),
(.node .and (.node .and (.leaf 0) (.leaf 5)) (.node .or (.node .and (.leaf 7) (.leaf 9)) (.node .and (.leaf 8) (.leaf 11)))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 1) (.leaf 7)) (.node .and (.leaf 0) (.leaf 8)))))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 2) (.leaf 9)) (.node .and (.leaf 0) (.leaf 11)))))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 8)) (.leaf 9)) (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 11)))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 3) (.leaf 7)) (.node .and (.leaf 5) (.leaf 8)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 8)) (.leaf 9)) (.node .and (.node .and (.leaf 5) (.leaf 7)) (.leaf 11)))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 5) (.leaf 9)) (.node .and (.leaf 3) (.leaf 11)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 4) (.leaf 9)) (.node .and (.leaf 5) (.leaf 11)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 7)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 8)) (.leaf 9)) (.node .and (.node .and (.leaf 4) (.leaf 7)) (.leaf 11)))),
(.node .and (.node .and (.leaf 3) (.leaf 6)) (.node .or (.node .and (.leaf 2) (.leaf 10)) (.node .and (.leaf 1) (.leaf 11)))),
(.node .and (.node .and (.leaf 4) (.leaf 6)) (.node .or (.node .and (.leaf 1) (.leaf 10)) (.node .and (.leaf 0) (.leaf 11)))),
(.node .and (.node .and (.leaf 1) (.leaf 6)) (.node .or (.node .and (.leaf 4) (.leaf 10)) (.node .and (.leaf 3) (.leaf 11)))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 0) (.leaf 4)))))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 10)) (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 11)))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 10)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 4) (.leaf 10)) (.node .and (.leaf 3) (.leaf 11)))))),
(.node .and (.node .and (.leaf 5) (.leaf 6)) (.node .or (.node .and (.leaf 0) (.leaf 10)) (.node .and (.leaf 2) (.leaf 11)))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 10)) (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 11)))),
(.node .and (.node .and (.leaf 2) (.leaf 6)) (.node .or (.node .and (.leaf 3) (.leaf 10)) (.node .and (.leaf 5) (.leaf 11)))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 10)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 0) (.leaf 10)) (.node .and (.leaf 2) (.leaf 11)))))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 1) (.leaf 3)) (.node .and (.leaf 2) (.leaf 5)))))),
(.node .and (.node .and (.leaf 0) (.leaf 6)) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 4) (.leaf 11)))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 10)) (.node .and (.leaf 0) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 4) (.leaf 11)))))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 0) (.leaf 4)) (.node .and (.leaf 2) (.leaf 5)))))),
(.node .and (.leaf 6) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 10)) (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 11)))),
(.node .and (.node .and (.leaf 3) (.leaf 7)) (.node .or (.node .and (.leaf 1) (.leaf 10)) (.node .and (.leaf 0) (.leaf 11)))),
(.node .and (.node .and (.leaf 4) (.leaf 7)) (.node .or (.node .and (.leaf 0) (.leaf 10)) (.node .and (.leaf 2) (.leaf 11)))),
(.node .and (.node .and (.leaf 0) (.leaf 7)) (.node .or (.node .and (.leaf 4) (.leaf 10)) (.node .and (.leaf 3) (.leaf 11)))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 10)) (.node .and (.leaf 0) (.node .or (.node .and (.leaf 4) (.leaf 10)) (.node .and (.leaf 3) (.leaf 11)))))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 2) (.leaf 4)))))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 10)) (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 11)))),
(.node .and (.node .and (.leaf 5) (.leaf 7)) (.node .or (.node .and (.leaf 2) (.leaf 10)) (.node .and (.leaf 1) (.leaf 11)))),
(.node .and (.node .and (.leaf 1) (.leaf 7)) (.node .or (.node .and (.leaf 3) (.leaf 10)) (.node .and (.leaf 5) (.leaf 11)))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .and (.leaf 1) (.leaf 5)))))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 10)) (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 11)))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 3)) (.leaf 10)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 2) (.leaf 10)) (.node .and (.leaf 1) (.leaf 11)))))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 10)) (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 11)))),
(.node .and (.node .and (.leaf 2) (.leaf 7)) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 4) (.leaf 11)))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 4)) (.leaf 10)) (.node .and (.leaf 2) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 4) (.leaf 11)))))),
(.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))))),
(.node .and (.node .and (.leaf 1) (.leaf 3)) (.node .or (.node .and (.leaf 7) (.leaf 10)) (.node .and (.leaf 6) (.leaf 11)))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 0) (.leaf 7)))))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 10)) (.node .and (.node .and (.leaf 0) (.leaf 7)) (.leaf 11)))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 7) (.leaf 10)) (.node .and (.leaf 6) (.leaf 11)))))),
(.node .and (.node .and (.leaf 0) (.leaf 4)) (.node .or (.node .and (.leaf 7) (.leaf 10)) (.node .and (.leaf 6) (.leaf 11)))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 0) (.node .or (.node .and (.leaf 7) (.leaf 10)) (.node .and (.leaf 6) (.leaf 11)))))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 7)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 2) (.leaf 7)))))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 6)) (.leaf 10)) (.node .and (.node .and (.leaf 2) (.leaf 7)) (.leaf 11)))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 7)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 3) (.leaf 7)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 3) (.node .or (.node .and (.leaf 7) (.leaf 10)) (.node .and (.leaf 6) (.leaf 11)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 10)) (.node .and (.node .and (.leaf 4) (.leaf 7)) (.leaf 11)))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 10)) (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 11)))),
(.node .and (.node .and (.leaf 2) (.leaf 5)) (.node .or (.node .and (.leaf 7) (.leaf 10)) (.node .and (.leaf 6) (.leaf 11)))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 2) (.node .or (.node .and (.leaf 7) (.leaf 10)) (.node .and (.leaf 6) (.leaf 11)))))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 7)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 1) (.leaf 7)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 10)) (.node .and (.node .and (.leaf 3) (.leaf 7)) (.leaf 11)))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 7)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .and (.leaf 5) (.leaf 7)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 7) (.leaf 10)) (.node .and (.leaf 6) (.leaf 11)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 4) (.node .or (.node .and (.leaf 7) (.leaf 10)) (.node .and (.leaf 6) (.leaf 11)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 6)) (.leaf 10)) (.node .and (.node .and (.leaf 5) (.leaf 7)) (.leaf 11)))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 7)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 4) (.leaf 7)))))),
(.node .and (.node .and (.leaf 3) (.leaf 8)) (.node .or (.node .and (.leaf 0) (.leaf 10)) (.node .and (.leaf 2) (.leaf 11)))),
(.node .and (.node .and (.leaf 4) (.leaf 8)) (.node .or (.node .and (.leaf 2) (.leaf 10)) (.node .and (.leaf 1) (.leaf 11)))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 10)) (.node .and (.node .and (.leaf 1) (.leaf 4)) (.leaf 11)))),
(.node .and (.node .and (.leaf 2) (.leaf 8)) (.node .or (.node .and (.leaf 4) (.leaf 10)) (.node .and (.leaf 3) (.leaf 11)))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 10)) (.node .and (.leaf 2) (.node .or (.node .and (.leaf 4) (.leaf 10)) (.node .and (.leaf 3) (.leaf 11)))))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 1) (.leaf 4)))))),
(.node .and (.node .and (.leaf 5) (.leaf 8)) (.node .or (.node .and (.leaf 1) (.leaf 10)) (.node .and (.leaf 0) (.leaf 11)))),
(.node .and (.node .and (.leaf 0) (.leaf 8)) (.node .or (.node .and (.leaf 3) (.leaf 10)) (.node .and (.leaf 5) (.leaf 11)))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 10)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 1) (.leaf 10)) (.node .and (.leaf 0) (.leaf 11)))))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 2) (.leaf 3)) (.node .and (.leaf 0) (.leaf 5)))))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 10)) (.node .and (.node .and (.leaf 2) (.leaf 3)) (.leaf 11)))),
(.node .and (.node .and (.leaf 1) (.leaf 8)) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 4) (.leaf 11)))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 5)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 1) (.leaf 4)) (.node .and (.leaf 0) (.leaf 5)))))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 10)) (.node .and (.node .and (.leaf 0) (.leaf 5)) (.leaf 11)))),
(.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 10)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 4) (.leaf 11)))))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 8)) (.leaf 10)) (.node .and (.node .and (.leaf 1) (.leaf 6)) (.leaf 11)))),
(.node .and (.node .and (.leaf 2) (.leaf 3)) (.node .or (.node .and (.leaf 6) (.leaf 10)) (.node .and (.leaf 8) (.leaf 11)))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 0) (.leaf 10)) (.node .and (.leaf 2) (.leaf 11)))))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 1) (.leaf 6)) (.node .and (.leaf 2) (.leaf 8)))))),
(.node .and (.node .and (.leaf 1) (.leaf 4)) (.node .or (.node .and (.leaf 6) (.leaf 10)) (.node .and (.leaf 8) (.leaf 11)))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .and (.leaf 1) (.leaf 8)))))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 8)) (.leaf 10)) (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 11)))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 2) (.leaf 10)) (.node .and (.leaf 1) (.leaf 11)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 8)) (.leaf 10)) (.node .and (.node .and (.leaf 4) (.leaf 6)) (.leaf 11)))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .and (.leaf 4) (.leaf 8)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 4) (.leaf 10)) (.node .and (.leaf 3) (.leaf 11)))))),
(.node .and (.node .and (.leaf 0) (.leaf 5)) (.node .or (.node .and (.leaf 6) (.leaf 10)) (.node .and (.leaf 8) (.leaf 11)))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 1) (.leaf 10)) (.node .and (.leaf 0) (.leaf 11)))))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 2) (.leaf 6)) (.node .and (.leaf 0) (.leaf 8)))))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 8)) (.leaf 10)) (.node .and (.node .and (.leaf 2) (.leaf 6)) (.leaf 11)))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 3) (.leaf 10)) (.node .and (.leaf 5) (.leaf 11)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 8)) (.leaf 10)) (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 11)))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 5) (.leaf 6)) (.node .and (.leaf 3) (.leaf 8)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 4) (.leaf 6)) (.node .and (.leaf 5) (.leaf 8)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 6)) (.leaf 10)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 4) (.leaf 11)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 8)) (.leaf 10)) (.node .and (.node .and (.leaf 5) (.leaf 6)) (.leaf 11)))),
(.node .and (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11)))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 10)) (.node .and (.leaf 0) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11)))))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 8)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 0) (.leaf 7)) (.node .and (.leaf 2) (.leaf 8)))))),
(.node .and (.leaf 3) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 7)) (.leaf 10)) (.node .and (.node .and (.leaf 2) (.leaf 8)) (.leaf 11)))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 7)) (.leaf 10)) (.node .and (.node .and (.leaf 1) (.leaf 8)) (.leaf 11)))),
(.node .and (.node .and (.leaf 2) (.leaf 4)) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11)))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 0) (.leaf 7)) (.leaf 10)) (.node .and (.leaf 2) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11)))))),
(.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 8)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 7)) (.leaf 10)) (.node .and (.leaf 3) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 7)) (.leaf 10)) (.node .and (.node .and (.leaf 4) (.leaf 8)) (.leaf 11)))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 8)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 4) (.leaf 7)) (.node .and (.leaf 3) (.leaf 8)))))),
(.node .and (.node .and (.leaf 1) (.leaf 5)) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11)))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 1) (.leaf 8)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 1) (.leaf 7)) (.node .and (.leaf 0) (.leaf 8)))))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 7)) (.leaf 10)) (.node .and (.node .and (.leaf 0) (.leaf 8)) (.leaf 11)))),
(.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 7)) (.leaf 10)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11)))))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 8)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 3) (.leaf 7)) (.node .and (.leaf 5) (.leaf 8)))))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 3) (.leaf 7)) (.leaf 10)) (.node .and (.leaf 5) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 7)) (.leaf 10)) (.node .and (.node .and (.leaf 3) (.leaf 8)) (.leaf 11)))),
(.node .and (.leaf 0) (.node .or (.node .and (.node .and (.leaf 4) (.leaf 7)) (.leaf 10)) (.node .and (.node .and (.leaf 5) (.leaf 8)) (.leaf 11)))),
(.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 8)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))))),
(.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 7)) (.leaf 10)) (.node .and (.leaf 4) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11))))))]
private def tab0 : Array Nat := #[
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
87088674444139668488434526903612235952701833216,
88520020472498000722053862566162574481419141120,
87892238452583447138852838491729040513171456,
42859285552186911736302050347313173389901824000,
92861737677060171593016927518842440802081177600,
94240251490309034785831781337707811099742605312,
90686651877750507230505819840563052129849344,
97094749597933159199163363619334318201214337024,
101845245756063926584009698140559199158927360,
108820979787369931880166614649633196434558976,
94375287937971948047327322383810859008,
62860225528415365022274099027035070309544755200,
119950197209790664427805254529998341885248191488,
121434598799241825883018867184377050793456435200,
118589836559592583710306028876961499842657280,
124231876314827457099009645110370064009541976064,
128353173045324790698143707798845728699235328,
135329006767509529312805003822456303914057728,
131593690852039756483997255036754246656,
145721472780466582018705844025911242150798950400,
149280553252017580097271220451913853379329024,
156256448117252705596726860019359370040086528,
146215211511890394328392934771811009536,
142259847434263324636370972009770704066052096,
94375319646568114288077585414085458944,
146215198788342670526729393410345570304,
108851734103040,
0,
0,
0,
0,
21429642776093455868151025173656586694950912000,
177151565107731460927230140028243347713241907200,
178427038698017747581990479160418771539905762304,
173000936574072930103912376215211447993521152,
41430603189182854219226110722364023613109043200,
182728168323344357710982601029719983750792642560,
184294803890700094542162600416138017844808908800,
179976755670806177861191734479667550685790208,
187152055532711830002780115706234212639047680000,
189740106778178122152046117243520337154441216,
196716060129389285561390122534333707207070720,
184762860187420622433999369165753956352,
61371709314979202531382683473038823784791932928,
209873907011166341098677113874657332995416915968,
211305194471136578278080513893515919237916393472,
207875841017418688111543872417625821478387712,
214108265043931994362250572357904497917657350144,
216248286618002216435976954572775331622551552,
223223891714249723151965941862845937902179328,
203372087641195351656283526841794319360,
235536347925937046590990324096569229121150779392,
237175513964711655403047994766634939400093696,
244151287871754431874414915700431474047057920,
235273573496569335526662967321360891904,
182791540885761037336529759279751623597883392,
203372052159357945643729485790565138432,
184762909644363131954194809495090123776,
194613727082496,
0,
0,
0,
0,
256925736658939004062154095960064189165123665920,
258103057665059694197073188646178209839185920,
265078622884429388217201940631271912572474368,
243248965581399035903462580980580111360,
278585131283567820076158106520126046623865241600,
279030219879810191113621131686454502479659008,
286006238363112036914528874641057133057052672,
269833533126521815494648088363856508928,
297167510642327333946445443025517632821395456,
292430436958033870835716562969050513408,
301735041810748063826725037521861047296,
252887914745856,
329755602593239713112957215895428291601304125440,
329255922539209598245185754805821959846280192,
336231716384736879966859892196517472590888960,
323002704965017440870457031562155310080,
347392927519218742543828689144739972662689792,
340282690486278291932331722603392711680,
349587295338992484923339958563705476096,
292470371131392,
376691259277073474311094101675844185895206912,
368196505044420870905356861490005818368,
377501109897135063896365568038916886528,
315560137356288,
280467445877860759784157036964093100032,
275977643244544,
306764013859840,
0,
0,
0,
0,
0,
20000980849950343416178122417692976916673331200,
421057605639890779492729067721306840153538446336,
422877912163705132736876063724407870950316441600,
412968072579912167536748417095361002821665792,
39962973507428317927411979935932257348236607488,
426794856225569817422364815214231466691279192064,
428225916397074130730733185422476425163170643968,
419939792341415849064579896527942892487966720,
431048354461265729714549218206348451985823367168,
428312099703600175800448947049645444180231168,
435287873610835446996164762547599607432478720,
417377982756832826922114282487842620416,
64288928328280367604453075520969760084852736000,
454308054902019712300248883984000659491704012800,
455355169079253722211060708274749408057724292096,
443661571351691721785532960903675433373977600,
458593979369818138811844769321145079653466112000,
454820110733303994563062557186551559841924096,
461796276760734670893201156250625230143278080,
437316420475377289332800237792431255552,
479618402994426135077457828892206256521910157312,
475747867109796919538494337104312175083651072,
482723264846420288356544545752309010671913984,
450608730870458193988793850518754610176,
447866100253958372983273185145034885681905664,
450608700398564126964118612892977218560,
437316402741886226538591037948395834368,
345247015317504,
0,
0,
0,
0,
500983453292296274343152053349876532193395736576,
496674807343202473512674207309459010558641152,
503650601188919701040156348362734925196034048,
482510216725832177859173511999931827200,
522414967640926919625853095751206288682460905472,
517602638156835435772008837041854389846802432,
524577976078218046166049332416430621867413504,
490485608810661878235972937642889220096,
535739237723580275423993517022526043305541632,
519728641217194871044637763095942415360,
529033246069909064035645817636962471936,
440904582577152,
574313940001607430713176975474405491654157926400,
567827884892994386501494816890369007960505344,
574804158587828034091006337547028913962667008,
544983990913927236800183806012858725376,
585964935066771792668476160012253837310033920,
567580894745439292141252264125188707328,
576885499598153485132261168586145451008,
480487038962688,
615263770599983618910636746378652739298131968,
595494709303581871114277641605148097536,
604799314156296064105286116157735502848,
503576805187584,
583531619231533518344161608324874240000,
424411952223232,
471690899817472,
0,
0,
0,
0,
0,
655746464016817058636320886883209896971678515200,
647351834239640281045609658854956886573204480,
654328223577199276320582266282821036948870144,
620750059000314236869824038563274512384,
676555864555537739495445595699010057075272187904,
668279225079533972836711550716187657080176640,
675255018925387989024714732827624407863132160,
646005416280667283272607904448700776448,
686416249998545602494552586833004398653734912,
663285401801928134334482089715679343616,
672590006654642327325491056848845952000,
559651951733760,
727959738361810002486558764278032876247904681984,
718505539182730617864198881997596442159480832,
725480705633701931698356691868226911557700608,
681894622923639562622432572331409853440,
736642606636412447839929654799976222265704448,
711137655330172555431097010757812896768,
720442260182886748422105435832301674496,
599234408119296,
765940279098216547164376077712873925044600832,
739051469888315134404122923697944166400,
748356074741029327395130813312377342976,
622324174344192,
699174546339924522201397475690250502144,
605831462106112,
550855910121472,
0,
0,
0,
0,
0,
639997651581092060285071960836228654754168832,
243249308052559144031965149536580551680,
620749928081965382110686290466637370368,
399122921641984,
272288545984428071261557926611548739507060736,
490485380761061661186194943186308202496,
269833893346028267184890465961999634432,
534363046623232,
280467727463415915754610506343586463744,
424411713221632,
550855736783872,
0,
561000459256771404655982513383422441220472832,
681894474256944364747228982584732072960,
544983780612673362793401875635187534848,
267181872280576,
699174454697699293983266485457882447872,
275977973699584,
471690758348800,
0,
583531429288203590591839129177748930560,
605831370652672,
306764328666112,
0,
0,
0,
0,
0]
private def tab1 : Array Nat := #[
3987686523893888114455604449146568704,
6597075013632,
9895613045760,
0,
19938437683897857324423730231472302080,
20890739819536,
25288790529044,
0,
39876876670109844902887126485024399360,
37383429980191,
41781480689699,
0,
0,
0,
0,
0,
59815315640229820896460194893575265280,
53876120140846,
58274170850354,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
39876895650242795000925973099018508288,
20890755578938,
58274139377723,
0,
20890743996476,
20890720927763,
23068694,
0,
39876839873583743961702683669034995776,
34603041,
36900,
0,
0,
0,
0,
0,
55776679602778156767812790565971,
48175,
58274116272181,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
19938456752017637499834987472232764416,
53876088668281,
41781496403066,
0,
19938419936791871980851341834519073915,
18874386,
21525,
0,
36761902465467421509431931732095,
32800,
41781441855526,
0,
0,
0,
0,
0,
53283405499514834751299038354,
53876069761073,
54526004,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
59815277592443735989381762312150745088,
37383445693732,
25288806288677,
0,
17747125328156686251051072898342,
17425,
25288767438871,
0,
34696171022939894697501421866,
37383395344418,
38797349,
0,
0,
0,
0,
0,
59815259810375615942554025503550917949,
50331696,
52275,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0]

private def fetch (negative : Bool) (u : S) : M :=
  let v := mask u
  let tab := if negative then tab1 else tab0
  let entry := ((tab[v / 16]?.getD 0) >>> ((v % 16)*10)) % 1024
  dict[entry]?.getD (.leaf 0)

private def test (negative : Bool) (u : S) (k : Nat) : Bool :=
  let r := fetch negative u
  decide (r.leaves.length ≤ k) &&
  wordList.all (fun w => !(if negative then decide (u⊆w) else decide (w⊆u)) || r.eval (input w)) &&
  (clauses r).all (fun c => wordList.any (fun w => decide (w⊆c)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem posTest : ∀ u : S, u.card ≤ 7 →
    test false u (if u.card ≤ 6 then 6 else 9) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem negTest : ∀ u : S, 2 ≤ u.card →
    test true u (if 3 ≤ u.card then 4 else 8) = true := by decide +kernel

private theorem test_ok (negative : Bool) (u : S) (k : Nat) (h : test negative u k=true) :
    (fetch negative u).leaves.length ≤ k ∧
    (∀ w ∈ legalWords, (if negative then u⊆w else w⊆u) → (fetch negative u).eval (input w)=true) ∧
    (∀ x, (fetch negative u).eval (input x)=true → good x) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨price,all⟩,safe⟩ := h
  refine ⟨price,?_,?_⟩
  · intro w hw hw'
    have z := all w ((list_word w).mpr hw)
    cases negative <;> simpa_all
  · intro x hx
    obtain ⟨c,hc,sub⟩ := (clause_iff _ _).mp hx
    obtain ⟨w,hw,goodw⟩ := List.any_eq_true.mp (safe c hc)
    exact ⟨w,(list_word _).mp hw,(of_decide_eq_true goodw).trans sub⟩

/-- On any accepted promised board, the branch's positive pool contains a legal
word witnessed on the board, or its missing negative coordinates lie in a legal
four-word equal to the board. -/
theorem pool_alternative {t : D} (st : Sound t) {x : S} (hx : band x)
    (yes : t.eval (input x)=true) :
    ∃ w ∈ legalWords, w⊆x ∧ (w⊆pool true t ∨ Finset.univ \ pool false t ⊆ w) := by
  rw [ordinary_eval] at yes
  obtain ⟨p,n,tr,hp,hn⟩ := (trace_iff t x _).mp yes
  have pools := tracePools tr
  have xn : Disjoint x n := Finset.disjoint_left.mpr (fun i hi h => (Finset.mem_sdiff.mp (hn h)).2 hi)
  have inhabited : PEqualNP.Outside.L_clb_805_aux.TraceBand.inhabited p n := ⟨x,hp,xn,hx.1,hx.2⟩
  have imp : PEqualNP.Outside.L_clb_805_aux.TraceBand.implicant p n := by
    intro y py dy lo hi
    apply (true_good _).mp
    apply st y ⟨lo,hi⟩
    rw [ordinary_eval]
    exact (trace_iff t y _).mpr ⟨p,n,tr,py,from_dis dy⟩
  rcases (PEqualNP.Outside.L_clb_805_aux.TraceBand.classify inhabited).mp imp with norm | ex
  · obtain ⟨w,hw,wp⟩ := (true_good p).mpr norm
    exact ⟨w,hw,wp.trans hp,Or.inl (wp.trans pools.1)⟩
  · obtain ⟨v,valid,eq⟩ := PEqualNP.Outside.L_clb_805_aux.TraceBand.four ex.1 ex.2
    have mem : PEqualNP.Outside.L_clb_805_aux.TraceBand.word v ∈ legalWords := by
      rw [← words_image]
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,valid⟩,rfl⟩
    rw [eq] at mem
    have sub := from_dis xn.symm
    have same := Finset.eq_of_subset_of_card_le sub (ex.1 ▸ hx.1)
    refine ⟨Finset.univ \ n,mem,(le_of_eq same.symm),Or.inr ?_⟩
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_sdiff.mp hi).2 (pools.2 h)⟩

/-- The two small pools together give a positive formula with at most fourteen
leaves on the entire promised band. Repetitions of either signed literal are allowed. -/
theorem fourteen {t : D} (st : Sound t) (pos : (pool true t).card≤7)
    (neg : (pool false t).card≤10) (total : (pool true t).card + (pool false t).card≤16) :
    ∃ r : M, Covers t r ∧ r.leaves.length≤14 := by
  let u := pool true t
  let a := Finset.univ \ pool false t
  have cn : a.card + (pool false t).card=12 := by
    have eq := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (pool false t))
    simpa [a] using eq
  have p := test_ok false u _ (posTest u pos)
  have n := test_ok true a _ (negTest a (by omega))
  simp only [Bool.false_eq_true,if_false,if_true] at p n
  refine ⟨.node .or (fetch false u) (fetch true a),?_,?_⟩
  · intro x hx
    constructor
    · intro ht
      obtain ⟨w,hw,wx,small | big⟩ := pool_alternative st hx ht
      · exact Bool.or_eq_true.mpr (Or.inl (positive_up _ wx (p.2.1 _ hw small)))
      · exact Bool.or_eq_true.mpr (Or.inr (positive_up _ wx (n.2.1 _ hw big)))
    · intro hr
      rcases Bool.or_eq_true.mp hr with hp|hn
      · exact p.2.2 _ hp
      · exact n.2.2 _ hn
  · change ((fetch false u).leaves ++ (fetch true a).leaves).length≤14
    rw [List.length_append]
    have ps:=p.1
    have ns:=n.1
    dsimp [u] at ps
    split at ps <;> split at ns <;> omega

end SmallPools
end Choice805.Orbit
