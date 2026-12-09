import Mathlib
import Std.Tactic.BVDecide

namespace Choice805.Source
open Lean Elab Command
private def digit (n : Nat) : Nat :=
  if 65 ≤ n && n ≤ 90 then n-65 else
  if 97 ≤ n && n ≤ 122 then n-97+26 else
  if 48 ≤ n && n ≤ 57 then n-48+52 else
  if n=45 then 62 else 63

private def inflate (alphabet data : String) : Option String := Id.run do
  let mut table := (alphabet.toList.map String.singleton).toArray
  let bytes := data.toUTF8
  if bytes.size%3 != 0 then return none
  let mut previous := ""
  let mut pieces : List String := []
  for j in [:bytes.size/3] do
    let i := digit (bytes[3*j]!).toNat * 4096 + digit (bytes[3*j+1]!).toNat * 64 + digit (bytes[3*j+2]!).toNat
    if table.size < i then return none
    let value := if i = table.size then previous.push previous.toList.head! else table[i]!
    if value.isEmpty then return none
    if !previous.isEmpty then table := table.push (previous.push value.toList.head!)
    pieces := value :: pieces
    previous := value
  return some (String.join pieces.reverse)

elab "inflateProof " alphabet:str data:str : command => do
  let some src := inflate alphabet.getString data.getString | throwError "invalid proof encoding"
  let env ← getEnv
  match Parser.runParserCategory env `command src with
  | .error message => throwError "{message}"
  | .ok stx => elabCommand stx
end Choice805.Source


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
def usedChart : S := board 3510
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
def atoms : List Atom := [(1,true),(1,false),(2,true),(2,false),(4,true),(4,false),(5,true),(5,false),(7,true),(7,false),(8,true),(8,false),(10,true),(10,false),(11,true),(11,false)]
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
private def lbl : Fin 16 → Atom := ![(1,true),(1,false),(2,true),(2,false),(4,true),(4,false),(5,true),(5,false),(7,true),(7,false),(8,true),(8,false),(10,true),(10,false),(11,true),(11,false)]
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

private def rowsU : List S := (([1, 2, 4, 5, 7, 8, 10, 11] : List V).sublists).map List.toFinset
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
private def g0 : Fin 24 → Nat := ![2196, 2198, 2210, 2214, 2226, 2228, 2230, 2322, 2326, 2354, 2358, 2450, 2452, 2454, 2466, 2470, 2482, 2484, 3220, 3222, 3234, 3250, 3346, 3474]
private def cover0 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 10) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 7)) (.node .and (.leaf 8) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))))))
private theorem cert0 : checkedCover cover0 g0=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g1 : Fin 24 → Nat := ![1314, 1318, 1330, 1442, 1458, 2210, 2214, 2226, 2322, 2326, 2354, 2358, 2450, 2466, 2470, 2482, 3234, 3250, 3346, 3362, 3366, 3378, 3474, 3490]
private def cover1 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 2) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 7)) (.leaf 10)) (.node .and (.leaf 4) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11)))))))
private theorem cert1 : checkedCover cover1 g1=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g2 : Fin 14 → Nat := ![1314, 1318, 1330, 1442, 1458, 2196, 2198, 2228, 2452, 2484, 3220, 3222, 3362, 3366]
private def cover2 : M := (.node .and (.node .or (.node .and (.leaf 0) (.leaf 9)) (.node .or (.node .and (.leaf 2) (.leaf 10)) (.node .and (.leaf 1) (.leaf 11)))) (.node .or (.node .and (.leaf 3) (.leaf 6)) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))))
private theorem cert2 : checkedCover cover2 g2=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g3 : Fin 14 → Nat := ![1300, 1302, 1332, 1428, 1430, 2210, 2214, 2226, 2466, 2470, 3234, 3250, 3348, 3380]
private def cover3 : M := (.node .and (.node .or (.node .and (.leaf 0) (.leaf 6)) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8)))) (.node .or (.node .and (.leaf 3) (.leaf 9)) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 4) (.leaf 11)))))
private theorem cert3 : checkedCover cover3 g3=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g4 : Fin 24 → Nat := ![1300, 1302, 1332, 1428, 1430, 2196, 2198, 2228, 2322, 2326, 2354, 2358, 2450, 2452, 2454, 2484, 3220, 3222, 3346, 3348, 3350, 3380, 3474, 3476]
private def cover4 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 5) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 7)) (.leaf 10)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11)))))))
private theorem cert4 : checkedCover cover4 g4=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g5 : Fin 24 → Nat := ![1300, 1302, 1314, 1318, 1330, 1332, 1334, 1428, 1430, 1442, 1458, 2322, 2326, 2354, 2358, 2450, 3346, 3348, 3350, 3362, 3366, 3378, 3380, 3474]
private def cover5 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 7) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 5)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))))))
private theorem cert5 : checkedCover cover5 g5=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g6 : Fin 14 → Nat := ![1188, 1190, 1204, 1206, 1444, 2322, 2326, 2354, 2358, 2450, 3236, 3346, 3474, 3492]
private def cover6 : M := (.node .and (.node .or (.node .and (.leaf 0) (.leaf 3)) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))) (.node .or (.node .and (.leaf 6) (.leaf 9)) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11)))))
private theorem cert6 : checkedCover cover6 g6=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g7 : Fin 24 → Nat := ![1188, 1190, 1204, 1206, 1444, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2452, 2466, 2470, 2484, 3220, 3222, 3234, 3236, 3238, 3250, 3252, 3492]
private def cover7 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 8) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 10)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 4) (.leaf 11)))))))
private theorem cert7 : checkedCover cover7 g7=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g8 : Fin 24 → Nat := ![1188, 1190, 1204, 1206, 1314, 1318, 1330, 1442, 1444, 1446, 1458, 2210, 2214, 2226, 2466, 2470, 3234, 3236, 3238, 3250, 3362, 3366, 3490, 3492]
private def cover8 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 4) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 8)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8)))))))
private theorem cert8 : checkedCover cover8 g8=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g9 : Fin 24 → Nat := ![1188, 1190, 1204, 1206, 1300, 1302, 1332, 1428, 1430, 1444, 1460, 2196, 2198, 2228, 2452, 2484, 3220, 3222, 3236, 3252, 3348, 3380, 3476, 3492]
private def cover9 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 1) (.node .or (.node .and (.node .and (.leaf 5) (.leaf 8)) (.leaf 10)) (.node .and (.leaf 11) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))))))
private theorem cert9 : checkedCover cover9 g9=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g10 : Fin 24 → Nat := ![1188, 1190, 1204, 1206, 1300, 1302, 1314, 1318, 1330, 1332, 1334, 1428, 1430, 1442, 1444, 1446, 1458, 1460, 3236, 3348, 3362, 3366, 3380, 3492]
private def cover10 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.leaf 11) (.node .or (.node .and (.node .and (.leaf 2) (.leaf 4)) (.leaf 7)) (.node .and (.leaf 1) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))))))
private theorem cert10 : checkedCover cover10 g10=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g11 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1314, 1318, 1330, 1442, 1444, 1446, 1458, 2196, 2228, 2322, 2450, 2452, 2484, 3346, 3362, 3366, 3474]
private def cover11 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 8) (.leaf 4)) (.node .and (.leaf 11) (.leaf 7))) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.leaf 5))) (.node .or (.node .and (.leaf 10) (.leaf 2)) (.node .and (.leaf 11) (.leaf 1)))))
private theorem cert11 : checkedCover cover11 g11=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g12 : Fin 21 → Nat := ![1188, 1314, 1330, 1442, 1444, 1458, 2196, 2198, 2228, 2322, 2326, 2354, 2358, 2450, 2452, 2454, 2484, 3220, 3222, 3236, 3492]
private def cover12 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 7) (.leaf 5)) (.node .and (.leaf 10) (.leaf 8))) (.node .or (.node .and (.leaf 1) (.leaf 5)) (.leaf 4))) (.node .or (.node .and (.leaf 11) (.leaf 1)) (.node .and (.leaf 10) (.leaf 2)))))
private theorem cert12 : checkedCover cover12 g12=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g13 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1300, 1332, 2210, 2214, 2226, 2322, 2450, 2466, 2470, 3234, 3236, 3238, 3250, 3346, 3348, 3380, 3474]
private def cover13 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 11) (.leaf 4)) (.node .and (.leaf 8) (.leaf 10))) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.leaf 5))) (.node .or (.node .and (.leaf 7) (.leaf 2)) (.node .and (.leaf 8) (.leaf 1)))))
private theorem cert13 : checkedCover cover13 g13=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g14 : Fin 21 → Nat := ![1188, 1300, 1302, 1332, 1428, 1430, 1444, 2210, 2226, 2322, 2326, 2354, 2358, 3234, 3236, 3250, 3346, 3348, 3350, 3380, 3492]
private def cover14 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 10) (.leaf 5)) (.node .and (.leaf 7) (.leaf 11))) (.node .or (.node .and (.leaf 1) (.leaf 5)) (.leaf 4))) (.node .or (.node .and (.leaf 8) (.leaf 1)) (.node .and (.leaf 7) (.leaf 2)))))
private theorem cert14 : checkedCover cover14 g14=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g15 : Fin 21 → Nat := ![1300, 1302, 1314, 1318, 1330, 1332, 1334, 1428, 1430, 1442, 1458, 2196, 2210, 2226, 2228, 2452, 2484, 3234, 3250, 3362, 3366]
private def cover15 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 11) (.leaf 4))) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.leaf 8))) (.node .or (.node .and (.leaf 10) (.leaf 2)) (.node .and (.leaf 11) (.leaf 1)))))
private theorem cert15 : checkedCover cover15 g15=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g16 : Fin 21 → Nat := ![1300, 1314, 1330, 1332, 1442, 1458, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2452, 2466, 2470, 2484, 3220, 3222, 3348, 3380]
private def cover16 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 4) (.leaf 8)) (.node .and (.leaf 10) (.leaf 5))) (.node .or (.node .and (.leaf 1) (.leaf 8)) (.leaf 7))) (.node .or (.node .and (.leaf 11) (.leaf 1)) (.node .and (.leaf 10) (.leaf 2)))))
private theorem cert16 : checkedCover cover16 g16=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g17 : Fin 21 → Nat := ![1188, 1300, 1302, 1428, 1430, 1444, 2210, 2226, 2322, 2326, 2354, 2358, 2450, 3234, 3236, 3250, 3346, 3348, 3350, 3474, 3492]
private def cover17 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 9)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 11) (.leaf 7)) (.node .and (.leaf 5) (.leaf 10))) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.leaf 8))) (.node .or (.node .and (.leaf 4) (.leaf 2)) (.node .and (.leaf 5) (.leaf 1)))))
private theorem cert17 : checkedCover cover17 g17=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g18 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1300, 1332, 1444, 2210, 2214, 2322, 2450, 2466, 2470, 3234, 3236, 3238, 3346, 3348, 3380, 3474, 3492]
private def cover18 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 9)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 10) (.leaf 8)) (.node .and (.leaf 4) (.leaf 11))) (.node .or (.node .and (.leaf 1) (.leaf 8)) (.leaf 7))) (.node .or (.node .and (.leaf 5) (.leaf 1)) (.node .and (.leaf 4) (.leaf 2)))))
private theorem cert18 : checkedCover cover18 g18=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g19 : Fin 21 → Nat := ![1300, 1314, 1330, 1332, 1442, 1458, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2466, 2470, 3220, 3222, 3234, 3250, 3348, 3380]
private def cover19 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 9)) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 8) (.leaf 4))) (.node .or (.node .and (.leaf 2) (.leaf 10)) (.leaf 11))) (.node .or (.node .and (.leaf 7) (.leaf 2)) (.node .and (.leaf 8) (.leaf 1)))))
private theorem cert19 : checkedCover cover19 g19=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g20 : Fin 21 → Nat := ![1300, 1302, 1314, 1318, 1330, 1332, 1334, 1428, 1430, 2196, 2210, 2226, 2228, 2452, 2484, 3234, 3250, 3348, 3362, 3366, 3380]
private def cover20 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 9)) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 4) (.leaf 11)) (.node .and (.leaf 7) (.leaf 5))) (.node .or (.node .and (.leaf 1) (.leaf 11)) (.leaf 10))) (.node .or (.node .and (.leaf 8) (.leaf 1)) (.node .and (.leaf 7) (.leaf 2)))))
private theorem cert20 : checkedCover cover20 g20=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g21 : Fin 21 → Nat := ![1188, 1314, 1330, 1442, 1444, 1458, 2196, 2198, 2322, 2326, 2354, 2358, 2450, 2452, 2454, 3220, 3222, 3236, 3346, 3474, 3492]
private def cover21 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 9)) (.leaf 6)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 5) (.leaf 7))) (.node .or (.node .and (.leaf 2) (.leaf 10)) (.leaf 11))) (.node .or (.node .and (.leaf 4) (.leaf 2)) (.node .and (.leaf 5) (.leaf 1)))))
private theorem cert21 : checkedCover cover21 g21=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g22 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1314, 1318, 1442, 1444, 1446, 2196, 2228, 2322, 2450, 2452, 2484, 3236, 3346, 3362, 3366, 3474, 3492]
private def cover22 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 9)) (.leaf 6)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 7) (.leaf 11)) (.node .and (.leaf 4) (.leaf 8))) (.node .or (.node .and (.leaf 1) (.leaf 11)) (.leaf 10))) (.node .or (.node .and (.leaf 5) (.leaf 1)) (.node .and (.leaf 4) (.leaf 2)))))
private theorem cert22 : checkedCover cover22 g22=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g23 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1300, 1302, 1332, 1428, 1430, 1444, 1460, 2210, 2214, 2322, 2450, 2466, 2470, 3346, 3348, 3380, 3474]
private def cover23 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 8) (.leaf 1)) (.node .and (.leaf 11) (.leaf 7))) (.node .or (.node .and (.leaf 5) (.leaf 1)) (.leaf 2))) (.node .or (.node .and (.leaf 10) (.leaf 5)) (.node .and (.leaf 11) (.leaf 4)))))
private theorem cert23 : checkedCover cover23 g23=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g24 : Fin 21 → Nat := ![1188, 1300, 1302, 1428, 1430, 1444, 2210, 2214, 2226, 2322, 2326, 2354, 2358, 2450, 2466, 2470, 2482, 3234, 3236, 3250, 3492]
private def cover24 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 7) (.leaf 2)) (.node .and (.leaf 10) (.leaf 8))) (.node .or (.node .and (.leaf 4) (.leaf 2)) (.leaf 1))) (.node .or (.node .and (.leaf 11) (.leaf 4)) (.node .and (.leaf 10) (.leaf 5)))))
private theorem cert24 : checkedCover cover24 g24=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g25 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1314, 1318, 2196, 2198, 2228, 2322, 2450, 2452, 2484, 3220, 3222, 3236, 3252, 3346, 3362, 3366, 3474]
private def cover25 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 11) (.leaf 1)) (.node .and (.leaf 8) (.leaf 10))) (.node .or (.node .and (.leaf 5) (.leaf 1)) (.leaf 2))) (.node .or (.node .and (.leaf 7) (.leaf 5)) (.node .and (.leaf 8) (.leaf 4)))))
private theorem cert25 : checkedCover cover25 g25=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g26 : Fin 21 → Nat := ![1188, 1314, 1318, 1330, 1442, 1444, 1458, 2196, 2198, 2322, 2326, 2354, 2358, 3220, 3222, 3236, 3346, 3362, 3366, 3378, 3492]
private def cover26 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 10) (.leaf 2)) (.node .and (.leaf 7) (.leaf 11))) (.node .or (.node .and (.leaf 4) (.leaf 2)) (.leaf 1))) (.node .or (.node .and (.leaf 8) (.leaf 4)) (.node .and (.leaf 7) (.leaf 5)))))
private theorem cert26 : checkedCover cover26 g26=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g27 : Fin 21 → Nat := ![1300, 1302, 1314, 1318, 1330, 1332, 1334, 1428, 1430, 1442, 1458, 2196, 2198, 2210, 2214, 2466, 2470, 3220, 3222, 3348, 3380]
private def cover27 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 11) (.leaf 1))) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.leaf 8))) (.node .or (.node .and (.leaf 10) (.leaf 5)) (.node .and (.leaf 11) (.leaf 4)))))
private theorem cert27 : checkedCover cover27 g27=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g28 : Fin 21 → Nat := ![1300, 1302, 1314, 1318, 1428, 1430, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2452, 2466, 2470, 2484, 3234, 3250, 3362, 3366]
private def cover28 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 1) (.leaf 8)) (.node .and (.leaf 10) (.leaf 2))) (.node .or (.node .and (.leaf 4) (.leaf 8)) (.leaf 7))) (.node .or (.node .and (.leaf 11) (.leaf 4)) (.node .and (.leaf 10) (.leaf 5)))))
private theorem cert28 : checkedCover cover28 g28=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g29 : Fin 21 → Nat := ![1188, 1314, 1330, 1442, 1444, 1458, 2196, 2198, 2322, 2326, 2354, 2358, 2450, 3220, 3222, 3236, 3346, 3362, 3378, 3474, 3492]
private def cover29 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 9)) (.leaf 0)) (.node .and (.node .and (.node .or (.node .and (.leaf 11) (.leaf 7)) (.node .and (.leaf 2) (.leaf 10))) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.leaf 8))) (.node .or (.node .and (.leaf 1) (.leaf 5)) (.node .and (.leaf 2) (.leaf 4)))))
private theorem cert29 : checkedCover cover29 g29=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g30 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1314, 1318, 1444, 2196, 2228, 2322, 2450, 2452, 2484, 3220, 3236, 3252, 3346, 3362, 3366, 3474, 3492]
private def cover30 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 9)) (.leaf 0)) (.node .and (.node .and (.node .or (.node .and (.leaf 10) (.leaf 8)) (.node .and (.leaf 1) (.leaf 11))) (.node .or (.node .and (.leaf 4) (.leaf 8)) (.leaf 7))) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))))
private theorem cert30 : checkedCover cover30 g30=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g31 : Fin 21 → Nat := ![1300, 1302, 1314, 1318, 1428, 1430, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2452, 2484, 3220, 3222, 3234, 3250, 3362, 3366]
private def cover31 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 9)) (.leaf 0)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 2) (.leaf 10)) (.node .and (.leaf 8) (.leaf 1))) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.leaf 11))) (.node .or (.node .and (.leaf 7) (.leaf 5)) (.node .and (.leaf 8) (.leaf 4)))))
private theorem cert31 : checkedCover cover31 g31=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g32 : Fin 21 → Nat := ![1300, 1302, 1314, 1318, 1330, 1332, 1334, 1442, 1458, 2196, 2198, 2210, 2214, 2466, 2470, 3220, 3222, 3348, 3362, 3366, 3380]
private def cover32 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 9)) (.leaf 0)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 1) (.leaf 11)) (.node .and (.leaf 7) (.leaf 2))) (.node .or (.node .and (.leaf 4) (.leaf 11)) (.leaf 10))) (.node .or (.node .and (.leaf 8) (.leaf 4)) (.node .and (.leaf 7) (.leaf 5)))))
private theorem cert32 : checkedCover cover32 g32=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g33 : Fin 21 → Nat := ![1188, 1300, 1302, 1428, 1430, 1444, 2210, 2226, 2322, 2326, 2354, 2358, 2450, 2466, 2482, 3234, 3236, 3250, 3346, 3474, 3492]
private def cover33 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 9)) (.leaf 6)) (.leaf 0)) (.node .and (.node .and (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 2) (.leaf 7))) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.leaf 11))) (.node .or (.node .and (.leaf 1) (.leaf 5)) (.node .and (.leaf 2) (.leaf 4)))))
private theorem cert33 : checkedCover cover33 g33=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g34 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1300, 1332, 1428, 1444, 1460, 2210, 2214, 2322, 2450, 2466, 2470, 3236, 3346, 3348, 3380, 3474, 3492]
private def cover34 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 9)) (.leaf 6)) (.leaf 0)) (.node .and (.node .and (.node .or (.node .and (.leaf 7) (.leaf 11)) (.node .and (.leaf 1) (.leaf 8))) (.node .or (.node .and (.leaf 4) (.leaf 11)) (.leaf 10))) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 1) (.leaf 5)))))
private theorem cert34 : checkedCover cover34 g34=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g35 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1300, 1302, 1332, 1428, 1430, 1444, 1460, 2210, 2226, 2322, 2326, 2354, 2358, 3234, 3236, 3250, 3492]
private def cover35 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 5) (.leaf 1)) (.node .and (.leaf 11) (.leaf 4))) (.node .or (.node .and (.leaf 8) (.leaf 1)) (.leaf 2))) (.node .or (.node .and (.leaf 10) (.leaf 8)) (.node .and (.leaf 11) (.leaf 7)))))
private theorem cert35 : checkedCover cover35 g35=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g36 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1300, 1332, 2210, 2214, 2226, 2322, 2326, 2354, 2358, 2450, 2466, 2470, 2482, 3346, 3348, 3380, 3474]
private def cover36 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 4) (.leaf 2)) (.node .and (.leaf 10) (.leaf 5))) (.node .or (.node .and (.leaf 7) (.leaf 2)) (.leaf 1))) (.node .or (.node .and (.leaf 11) (.leaf 7)) (.node .and (.leaf 10) (.leaf 8)))))
private theorem cert36 : checkedCover cover36 g36=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g37 : Fin 21 → Nat := ![1300, 1302, 1314, 1318, 1428, 1430, 2196, 2198, 2210, 2226, 2228, 2452, 2484, 3220, 3222, 3234, 3250, 3348, 3362, 3366, 3476]
private def cover37 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 9)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 11) (.leaf 1)) (.node .and (.leaf 5) (.leaf 10))) (.node .or (.node .and (.leaf 8) (.leaf 1)) (.leaf 2))) (.node .or (.node .and (.leaf 4) (.leaf 8)) (.node .and (.leaf 5) (.leaf 7)))))
private theorem cert37 : checkedCover cover37 g37=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g38 : Fin 21 → Nat := ![1300, 1314, 1318, 1330, 1332, 1442, 1458, 2196, 2198, 2210, 2214, 2466, 2470, 3220, 3222, 3234, 3348, 3362, 3366, 3380, 3490]
private def cover38 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 9)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 10) (.leaf 2)) (.node .and (.leaf 4) (.leaf 11))) (.node .or (.node .and (.leaf 7) (.leaf 2)) (.leaf 1))) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))))
private theorem cert38 : checkedCover cover38 g38=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g39 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1314, 1318, 1330, 1442, 1444, 1446, 1458, 2196, 2198, 2322, 2326, 2354, 2358, 3220, 3222, 3236, 3492]
private def cover39 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 11) (.leaf 1))) (.node .or (.node .and (.leaf 8) (.leaf 4)) (.leaf 5))) (.node .or (.node .and (.leaf 10) (.leaf 8)) (.node .and (.leaf 11) (.leaf 7)))))
private theorem cert39 : checkedCover cover39 g39=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g40 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1314, 1318, 2196, 2198, 2228, 2322, 2326, 2354, 2358, 2450, 2452, 2454, 2484, 3346, 3362, 3366, 3474]
private def cover40 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 1) (.leaf 5)) (.node .and (.leaf 10) (.leaf 2))) (.node .or (.node .and (.leaf 7) (.leaf 5)) (.leaf 4))) (.node .or (.node .and (.leaf 11) (.leaf 7)) (.node .and (.leaf 10) (.leaf 8)))))
private theorem cert40 : checkedCover cover40 g40=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g41 : Fin 21 → Nat := ![1300, 1314, 1330, 1332, 1442, 1458, 2196, 2198, 2210, 2214, 2226, 2466, 2470, 3220, 3222, 3234, 3250, 3348, 3362, 3380, 3490]
private def cover41 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 9)) (.leaf 0)) (.node .and (.node .and (.node .or (.node .and (.leaf 11) (.leaf 4)) (.node .and (.leaf 2) (.leaf 10))) (.node .or (.node .and (.leaf 8) (.leaf 4)) (.leaf 5))) (.node .or (.node .and (.leaf 1) (.leaf 8)) (.node .and (.leaf 2) (.leaf 7)))))
private theorem cert41 : checkedCover cover41 g41=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g42 : Fin 21 → Nat := ![1300, 1302, 1314, 1318, 1332, 1428, 1430, 2196, 2210, 2226, 2228, 2452, 2484, 3220, 3234, 3250, 3348, 3362, 3366, 3380, 3476]
private def cover42 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 9)) (.leaf 0)) (.node .and (.node .and (.node .or (.node .and (.leaf 10) (.leaf 5)) (.node .and (.leaf 1) (.leaf 11))) (.node .or (.node .and (.leaf 7) (.leaf 5)) (.leaf 4))) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8)))))
private theorem cert42 : checkedCover cover42 g42=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g43 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1314, 1318, 2196, 2198, 2228, 2322, 2326, 2450, 2452, 2454, 2484, 3220, 3222, 3346, 3362, 3366, 3474]
private def cover43 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 9)) (.leaf 0)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 2) (.leaf 10)) (.node .and (.leaf 5) (.leaf 1))) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.leaf 11))) (.node .or (.node .and (.leaf 4) (.leaf 8)) (.node .and (.leaf 5) (.leaf 7)))))
private theorem cert43 : checkedCover cover43 g43=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g44 : Fin 21 → Nat := ![1188, 1190, 1314, 1318, 1330, 1442, 1444, 1446, 1458, 2196, 2198, 2322, 2326, 2354, 2358, 3220, 3222, 3236, 3362, 3366, 3492]
private def cover44 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 9)) (.leaf 0)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 1) (.leaf 11)) (.node .and (.leaf 4) (.leaf 2))) (.node .or (.node .and (.leaf 7) (.leaf 11)) (.leaf 10))) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 4) (.leaf 8)))))
private theorem cert44 : checkedCover cover44 g44=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g45 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1300, 1332, 2210, 2214, 2226, 2322, 2354, 2450, 2466, 2470, 2482, 3234, 3250, 3346, 3348, 3380, 3474]
private def cover45 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 9)) (.leaf 3)) (.leaf 0)) (.node .and (.node .and (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 2) (.leaf 4))) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.leaf 11))) (.node .or (.node .and (.leaf 1) (.leaf 8)) (.node .and (.leaf 2) (.leaf 7)))))
private theorem cert45 : checkedCover cover45 g45=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g46 : Fin 21 → Nat := ![1188, 1204, 1300, 1302, 1332, 1428, 1430, 1444, 1460, 2210, 2226, 2322, 2326, 2354, 2358, 3234, 3236, 3250, 3348, 3380, 3492]
private def cover46 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 9)) (.leaf 3)) (.leaf 0)) (.node .and (.node .and (.node .or (.node .and (.leaf 4) (.leaf 11)) (.node .and (.leaf 1) (.leaf 5))) (.node .or (.node .and (.leaf 7) (.leaf 11)) (.leaf 10))) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 1) (.leaf 8)))))
private theorem cert46 : checkedCover cover46 g46=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g47 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1314, 1330, 1442, 1444, 1458, 2196, 2198, 2228, 2322, 2326, 2354, 2358, 3220, 3222, 3236, 3252, 3492]
private def cover47 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 0)) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 5) (.leaf 1)) (.node .and (.leaf 8) (.leaf 4))) (.node .or (.node .and (.leaf 11) (.leaf 1)) (.leaf 2))) (.node .or (.node .and (.leaf 7) (.leaf 11)) (.node .and (.leaf 8) (.leaf 10)))))
private theorem cert47 : checkedCover cover47 g47=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g48 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1314, 1318, 1330, 2196, 2228, 2322, 2326, 2354, 2358, 2450, 2452, 2484, 3346, 3362, 3366, 3378, 3474]
private def cover48 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 0)) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 4) (.leaf 2)) (.node .and (.leaf 7) (.leaf 5))) (.node .or (.node .and (.leaf 10) (.leaf 2)) (.leaf 1))) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11)))))
private theorem cert48 : checkedCover cover48 g48=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g49 : Fin 21 → Nat := ![1300, 1302, 1314, 1330, 1332, 1428, 1430, 1442, 1458, 2196, 2198, 2210, 2214, 2452, 2466, 2470, 3220, 3222, 3348, 3380, 3476]
private def cover49 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 0)) (.leaf 6)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 8) (.leaf 1)) (.node .and (.leaf 5) (.leaf 7))) (.node .or (.node .and (.leaf 11) (.leaf 1)) (.leaf 2))) (.node .or (.node .and (.leaf 4) (.leaf 11)) (.node .and (.leaf 5) (.leaf 10)))))
private theorem cert49 : checkedCover cover49 g49=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g50 : Fin 21 → Nat := ![1300, 1302, 1314, 1318, 1428, 1430, 1442, 2196, 2210, 2214, 2226, 2228, 2452, 2466, 2470, 2484, 3234, 3250, 3362, 3366, 3490]
private def cover50 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 0)) (.leaf 6)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 7) (.leaf 2)) (.node .and (.leaf 4) (.leaf 8))) (.node .or (.node .and (.leaf 10) (.leaf 2)) (.leaf 1))) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 4) (.leaf 11)))))
private theorem cert50 : checkedCover cover50 g50=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g51 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1300, 1302, 1428, 1430, 1444, 2210, 2214, 2226, 2322, 2326, 2354, 2358, 3234, 3236, 3238, 3250, 3492]
private def cover51 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 3)) (.leaf 0)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 2) (.leaf 4)) (.node .and (.leaf 8) (.leaf 1))) (.node .or (.node .and (.leaf 11) (.leaf 4)) (.leaf 5))) (.node .or (.node .and (.leaf 7) (.leaf 11)) (.node .and (.leaf 8) (.leaf 10)))))
private theorem cert51 : checkedCover cover51 g51=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g52 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1300, 1302, 1332, 2210, 2214, 2322, 2326, 2354, 2358, 2450, 2466, 2470, 3346, 3348, 3350, 3380, 3474]
private def cover52 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 3)) (.leaf 0)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 1) (.leaf 5)) (.node .and (.leaf 7) (.leaf 2))) (.node .or (.node .and (.leaf 10) (.leaf 5)) (.leaf 4))) (.node .or (.node .and (.leaf 8) (.leaf 10)) (.node .and (.leaf 7) (.leaf 11)))))
private theorem cert52 : checkedCover cover52 g52=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g53 : Fin 21 → Nat := ![1300, 1302, 1314, 1318, 1330, 1428, 1430, 1442, 1458, 2196, 2210, 2226, 2228, 2452, 2466, 2484, 3234, 3250, 3362, 3366, 3490]
private def cover53 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 3)) (.leaf 6)) (.leaf 0)) (.node .and (.node .and (.node .or (.node .and (.leaf 8) (.leaf 4)) (.node .and (.leaf 2) (.leaf 7))) (.node .or (.node .and (.leaf 11) (.leaf 4)) (.leaf 5))) (.node .or (.node .and (.leaf 1) (.leaf 11)) (.node .and (.leaf 2) (.leaf 10)))))
private theorem cert53 : checkedCover cover53 g53=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g54 : Fin 21 → Nat := ![1300, 1314, 1330, 1332, 1428, 1442, 1458, 2196, 2198, 2210, 2214, 2228, 2452, 2466, 2470, 2484, 3220, 3222, 3348, 3380, 3476]
private def cover54 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 3)) (.leaf 6)) (.leaf 0)) (.node .and (.node .and (.node .or (.node .and (.leaf 7) (.leaf 5)) (.node .and (.leaf 1) (.leaf 8))) (.node .or (.node .and (.leaf 10) (.leaf 5)) (.leaf 4))) (.node .or (.node .and (.leaf 2) (.leaf 10)) (.node .and (.leaf 1) (.leaf 11)))))
private theorem cert54 : checkedCover cover54 g54=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g55 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1300, 1302, 1332, 1428, 1430, 2210, 2214, 2322, 2326, 2450, 2466, 2470, 3346, 3348, 3350, 3380, 3474]
private def cover55 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 6)) (.leaf 0)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 2) (.leaf 7)) (.node .and (.leaf 5) (.leaf 1))) (.node .or (.node .and (.leaf 11) (.leaf 7)) (.leaf 8))) (.node .or (.node .and (.leaf 4) (.leaf 11)) (.node .and (.leaf 5) (.leaf 10)))))
private theorem cert55 : checkedCover cover55 g55=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g56 : Fin 21 → Nat := ![1188, 1190, 1300, 1302, 1428, 1430, 1444, 2210, 2214, 2226, 2322, 2326, 2354, 2358, 2466, 2470, 3234, 3236, 3238, 3250, 3492]
private def cover56 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 6)) (.leaf 0)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 1) (.leaf 8)) (.node .and (.leaf 4) (.leaf 2))) (.node .or (.node .and (.leaf 10) (.leaf 8)) (.leaf 7))) (.node .or (.node .and (.leaf 5) (.leaf 10)) (.node .and (.leaf 4) (.leaf 11)))))
private theorem cert56 : checkedCover cover56 g56=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g57 : Fin 21 → Nat := ![1188, 1190, 1204, 1206, 1314, 1318, 1330, 1442, 1458, 2196, 2228, 2322, 2354, 2450, 2452, 2484, 3346, 3362, 3366, 3378, 3474]
private def cover57 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 6)) (.leaf 3)) (.leaf 0)) (.node .and (.node .and (.node .or (.node .and (.leaf 5) (.leaf 7)) (.node .and (.leaf 2) (.leaf 4))) (.node .or (.node .and (.leaf 11) (.leaf 7)) (.leaf 8))) (.node .or (.node .and (.leaf 1) (.leaf 11)) (.node .and (.leaf 2) (.leaf 10)))))
private theorem cert57 : checkedCover cover57 g57=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g58 : Fin 21 → Nat := ![1188, 1204, 1314, 1330, 1442, 1444, 1458, 2196, 2198, 2228, 2322, 2326, 2354, 2358, 2452, 2484, 3220, 3222, 3236, 3252, 3492]
private def cover58 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 6)) (.leaf 3)) (.leaf 0)) (.node .and (.node .and (.node .or (.node .and (.leaf 4) (.leaf 8)) (.node .and (.leaf 1) (.leaf 5))) (.node .or (.node .and (.leaf 10) (.leaf 8)) (.leaf 7))) (.node .or (.node .and (.leaf 2) (.leaf 10)) (.node .and (.leaf 1) (.leaf 11)))))
private theorem cert58 : checkedCover cover58 g58=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g59 : Fin 24 → Nat := ![1300, 1314, 1330, 1332, 1442, 1458, 2210, 2214, 2226, 2322, 2354, 2450, 2466, 2470, 2482, 3234, 3250, 3346, 3348, 3362, 3378, 3380, 3474, 3490]
private def cover59 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 8) (.leaf 1)) (.leaf 7)) (.node .or (.node .and (.leaf 10) (.node .or (.node .and (.leaf 8) (.leaf 4)) (.leaf 5))) (.node .and (.leaf 11) (.leaf 4)))) (.leaf 2)))
private theorem cert59 : checkedCover cover59 g59=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g60 : Fin 24 → Nat := ![1188, 1204, 1300, 1302, 1332, 1428, 1430, 1444, 1460, 2196, 2210, 2226, 2228, 2452, 2484, 3220, 3234, 3236, 3250, 3252, 3348, 3380, 3476, 3492]
private def cover60 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 7) (.leaf 2)) (.leaf 8)) (.node .or (.node .and (.leaf 11) (.node .or (.node .and (.leaf 7) (.leaf 5)) (.leaf 4))) (.node .and (.leaf 10) (.leaf 5)))) (.leaf 1)))
private theorem cert60 : checkedCover cover60 g60=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g61 : Fin 24 → Nat := ![1314, 1318, 1330, 1442, 1458, 2196, 2210, 2226, 2228, 2322, 2354, 2450, 2452, 2466, 2482, 2484, 3234, 3250, 3346, 3362, 3366, 3378, 3474, 3490]
private def cover61 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 11) (.leaf 1)) (.leaf 10)) (.node .or (.node .and (.leaf 7) (.node .or (.node .and (.leaf 11) (.leaf 4)) (.leaf 5))) (.node .and (.leaf 8) (.leaf 4)))) (.leaf 2)))
private theorem cert61 : checkedCover cover61 g61=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g62 : Fin 24 → Nat := ![1188, 1204, 1300, 1314, 1330, 1332, 1428, 1442, 1444, 1458, 1460, 2196, 2198, 2228, 2452, 2484, 3220, 3222, 3236, 3252, 3348, 3380, 3476, 3492]
private def cover62 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 10) (.leaf 2)) (.leaf 11)) (.node .or (.node .and (.leaf 8) (.node .or (.node .and (.leaf 10) (.leaf 5)) (.leaf 4))) (.node .and (.leaf 7) (.leaf 5)))) (.leaf 1)))
private theorem cert62 : checkedCover cover62 g62=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g63 : Fin 24 → Nat := ![1188, 1314, 1330, 1442, 1444, 1458, 2210, 2226, 2322, 2326, 2354, 2358, 2450, 2466, 2482, 3234, 3236, 3250, 3346, 3362, 3378, 3474, 3490, 3492]
private def cover63 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 5) (.leaf 1)) (.leaf 4)) (.node .or (.node .and (.leaf 10) (.node .or (.node .and (.leaf 5) (.leaf 7)) (.leaf 8))) (.node .and (.leaf 11) (.leaf 7)))) (.leaf 2)))
private theorem cert63 : checkedCover cover63 g63=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g64 : Fin 24 → Nat := ![1188, 1190, 1204, 1206, 1300, 1332, 1428, 1444, 1460, 2196, 2228, 2322, 2450, 2452, 2484, 3220, 3236, 3252, 3346, 3348, 3380, 3474, 3476, 3492]
private def cover64 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 4) (.leaf 2)) (.leaf 5)) (.node .or (.node .and (.leaf 11) (.node .or (.node .and (.leaf 4) (.leaf 8)) (.leaf 7))) (.node .and (.leaf 10) (.leaf 8)))) (.leaf 1)))
private theorem cert64 : checkedCover cover64 g64=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g65 : Fin 24 → Nat := ![1300, 1302, 1314, 1318, 1428, 1430, 2196, 2198, 2228, 2322, 2326, 2450, 2452, 2454, 2484, 3220, 3222, 3346, 3348, 3350, 3362, 3366, 3474, 3476]
private def cover65 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 8) (.leaf 4)) (.leaf 7)) (.node .or (.node .and (.leaf 10) (.node .or (.node .and (.leaf 8) (.leaf 1)) (.leaf 2))) (.node .and (.leaf 11) (.leaf 1)))) (.leaf 5)))
private theorem cert65 : checkedCover cover65 g65=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g66 : Fin 24 → Nat := ![1188, 1190, 1314, 1318, 1330, 1442, 1444, 1446, 1458, 2196, 2198, 2210, 2214, 2466, 2470, 3220, 3222, 3234, 3236, 3238, 3362, 3366, 3490, 3492]
private def cover66 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 7) (.leaf 5)) (.leaf 8)) (.node .or (.node .and (.leaf 11) (.node .or (.node .and (.leaf 7) (.leaf 2)) (.leaf 1))) (.node .and (.leaf 10) (.leaf 2)))) (.leaf 4)))
private theorem cert66 : checkedCover cover66 g66=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g67 : Fin 24 → Nat := ![1300, 1302, 1332, 1428, 1430, 2196, 2198, 2210, 2214, 2322, 2326, 2450, 2452, 2454, 2466, 2470, 3220, 3222, 3346, 3348, 3350, 3380, 3474, 3476]
private def cover67 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 11) (.leaf 4)) (.leaf 10)) (.node .or (.node .and (.leaf 7) (.node .or (.node .and (.leaf 11) (.leaf 1)) (.leaf 2))) (.node .and (.leaf 8) (.leaf 1)))) (.leaf 5)))
private theorem cert67 : checkedCover cover67 g67=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g68 : Fin 24 → Nat := ![1188, 1190, 1300, 1302, 1314, 1318, 1428, 1430, 1442, 1444, 1446, 2210, 2214, 2226, 2466, 2470, 3234, 3236, 3238, 3250, 3362, 3366, 3490, 3492]
private def cover68 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 0)) (.leaf 9)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 10) (.leaf 5)) (.leaf 11)) (.node .or (.node .and (.leaf 8) (.node .or (.node .and (.leaf 10) (.leaf 2)) (.leaf 1))) (.node .and (.leaf 7) (.leaf 2)))) (.leaf 4)))
private theorem cert68 : checkedCover cover68 g68=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g69 : Fin 24 → Nat := ![1188, 1300, 1302, 1428, 1430, 1444, 2196, 2198, 2322, 2326, 2354, 2358, 2450, 2452, 2454, 3220, 3222, 3236, 3346, 3348, 3350, 3474, 3476, 3492]
private def cover69 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 2) (.leaf 4)) (.leaf 1)) (.node .or (.node .and (.leaf 10) (.node .or (.node .and (.leaf 2) (.leaf 7)) (.leaf 8))) (.node .and (.leaf 11) (.leaf 7)))) (.leaf 5)))
private theorem cert69 : checkedCover cover69 g69=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g70 : Fin 24 → Nat := ![1188, 1190, 1204, 1206, 1314, 1318, 1442, 1444, 1446, 2210, 2214, 2322, 2450, 2466, 2470, 3234, 3236, 3238, 3346, 3362, 3366, 3474, 3490, 3492]
private def cover70 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 1) (.leaf 5)) (.leaf 2)) (.node .or (.node .and (.leaf 11) (.node .or (.node .and (.leaf 1) (.leaf 8)) (.leaf 7))) (.node .and (.leaf 10) (.leaf 8)))) (.leaf 4)))
private theorem cert70 : checkedCover cover70 g70=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g71 : Fin 24 → Nat := ![1188, 1190, 1204, 1206, 1314, 1318, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2452, 2484, 3220, 3222, 3234, 3236, 3238, 3250, 3252, 3362, 3366]
private def cover71 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 5) (.leaf 7)) (.leaf 4)) (.node .or (.node .and (.leaf 10) (.node .or (.node .and (.leaf 5) (.leaf 1)) (.leaf 2))) (.node .and (.leaf 11) (.leaf 1)))) (.leaf 8)))
private theorem cert71 : checkedCover cover71 g71=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g72 : Fin 24 → Nat := ![1300, 1302, 1314, 1318, 1330, 1332, 1334, 1442, 1458, 2196, 2198, 2322, 2326, 2354, 2358, 3220, 3222, 3346, 3348, 3350, 3362, 3366, 3378, 3380]
private def cover72 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 4) (.leaf 8)) (.leaf 5)) (.node .or (.node .and (.leaf 11) (.node .or (.node .and (.leaf 4) (.leaf 2)) (.leaf 1))) (.node .and (.leaf 10) (.leaf 2)))) (.leaf 7)))
private theorem cert72 : checkedCover cover72 g72=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g73 : Fin 24 → Nat := ![1188, 1190, 1204, 1206, 1444, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2322, 2326, 2354, 2358, 3220, 3222, 3234, 3236, 3238, 3250, 3252, 3492]
private def cover73 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 9)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 11) (.leaf 7)) (.leaf 10)) (.node .or (.node .and (.leaf 4) (.node .or (.node .and (.leaf 11) (.leaf 1)) (.leaf 2))) (.node .and (.leaf 5) (.leaf 1)))) (.leaf 8)))
private theorem cert73 : checkedCover cover73 g73=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g74 : Fin 24 → Nat := ![1188, 1190, 1204, 1206, 1300, 1302, 1314, 1318, 1330, 1332, 1334, 2322, 2326, 2354, 2358, 2450, 3346, 3348, 3350, 3362, 3366, 3378, 3380, 3474]
private def cover74 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 0)) (.leaf 9)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 10) (.leaf 8)) (.leaf 11)) (.node .or (.node .and (.leaf 5) (.node .or (.node .and (.leaf 10) (.leaf 2)) (.leaf 1))) (.node .and (.leaf 4) (.leaf 2)))) (.leaf 7)))
private theorem cert74 : checkedCover cover74 g74=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g75 : Fin 24 → Nat := ![1188, 1190, 1204, 1206, 1300, 1332, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2466, 2470, 3220, 3222, 3234, 3236, 3238, 3250, 3252, 3348, 3380]
private def cover75 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 2) (.leaf 7)) (.leaf 1)) (.node .or (.node .and (.leaf 10) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.leaf 5))) (.node .and (.leaf 11) (.leaf 4)))) (.leaf 8)))
private theorem cert75 : checkedCover cover75 g75=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g76 : Fin 24 → Nat := ![1300, 1302, 1314, 1318, 1330, 1332, 1334, 1428, 1430, 2210, 2226, 2322, 2326, 2354, 2358, 3234, 3250, 3346, 3348, 3350, 3362, 3366, 3378, 3380]
private def cover76 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 3)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .or (.node .and (.leaf 1) (.leaf 8)) (.leaf 2)) (.node .or (.node .and (.leaf 11) (.node .or (.node .and (.leaf 1) (.leaf 5)) (.leaf 4))) (.node .and (.leaf 10) (.leaf 5)))) (.leaf 7)))
private theorem cert76 : checkedCover cover76 g76=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g77 : Fin 24 → Nat := ![1188, 1190, 1204, 1206, 1300, 1302, 1314, 1318, 1330, 1332, 1334, 1428, 1430, 1442, 1444, 1446, 1458, 1460, 2210, 2214, 2466, 2470, 3348, 3380]
private def cover77 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 0)) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 5) (.leaf 10)) (.leaf 4)) (.node .or (.node .and (.leaf 7) (.node .or (.node .and (.leaf 5) (.leaf 1)) (.leaf 2))) (.node .and (.leaf 8) (.leaf 1)))) (.leaf 11)))
private theorem cert77 : checkedCover cover77 g77=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g78 : Fin 24 → Nat := ![1300, 1302, 1428, 1430, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2322, 2326, 2354, 2358, 2450, 2452, 2454, 2466, 2470, 2482, 2484, 3234, 3250]
private def cover78 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 0)) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 4) (.leaf 11)) (.leaf 5)) (.node .or (.node .and (.leaf 8) (.node .or (.node .and (.leaf 4) (.leaf 2)) (.leaf 1))) (.node .and (.leaf 7) (.leaf 2)))) (.leaf 10)))
private theorem cert78 : checkedCover cover78 g78=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g79 : Fin 24 → Nat := ![1188, 1190, 1204, 1206, 1300, 1302, 1314, 1318, 1330, 1332, 1334, 1428, 1430, 1442, 1444, 1446, 1458, 1460, 2322, 2326, 2354, 2358, 3236, 3492]
private def cover79 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 0)) (.leaf 6)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 8) (.leaf 10)) (.leaf 7)) (.node .or (.node .and (.leaf 4) (.node .or (.node .and (.leaf 8) (.leaf 1)) (.leaf 2))) (.node .and (.leaf 5) (.leaf 1)))) (.leaf 11)))
private theorem cert79 : checkedCover cover79 g79=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g80 : Fin 24 → Nat := ![1188, 1190, 1204, 1206, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2322, 2326, 2354, 2358, 2450, 2452, 2454, 2466, 2470, 2482, 2484, 3346, 3474]
private def cover80 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 0)) (.leaf 6)) (.leaf 3)) (.node .and (.node .and (.node .or (.node .and (.leaf 7) (.leaf 11)) (.leaf 8)) (.node .or (.node .and (.leaf 5) (.node .or (.node .and (.leaf 7) (.leaf 2)) (.leaf 1))) (.node .and (.leaf 4) (.leaf 2)))) (.leaf 10)))
private theorem cert80 : checkedCover cover80 g80=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g81 : Fin 24 → Nat := ![1188, 1190, 1204, 1206, 1300, 1302, 1314, 1318, 1330, 1332, 1334, 1428, 1430, 1442, 1444, 1446, 1458, 1460, 2196, 2228, 2452, 2484, 3362, 3366]
private def cover81 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 3)) (.leaf 0)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 2) (.leaf 10)) (.leaf 1)) (.node .or (.node .and (.leaf 7) (.node .or (.node .and (.leaf 2) (.leaf 4)) (.leaf 5))) (.node .and (.leaf 8) (.leaf 4)))) (.leaf 11)))
private theorem cert81 : checkedCover cover81 g81=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g82 : Fin 24 → Nat := ![1314, 1330, 1442, 1458, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2322, 2326, 2354, 2358, 2450, 2452, 2454, 2466, 2470, 2482, 2484, 3220, 3222]
private def cover82 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 9) (.leaf 3)) (.leaf 0)) (.leaf 6)) (.node .and (.node .and (.node .or (.node .and (.leaf 1) (.leaf 11)) (.leaf 2)) (.node .or (.node .and (.leaf 8) (.node .or (.node .and (.leaf 1) (.leaf 5)) (.leaf 4))) (.node .and (.leaf 7) (.leaf 5)))) (.leaf 10)))
private theorem cert82 : checkedCover cover82 g82=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g83 : Fin 29 → Nat := ![1188, 1190, 1204, 1206, 1300, 1302, 1314, 1318, 1330, 1332, 1334, 1428, 1430, 1442, 1444, 1446, 1458, 1460, 2322, 2326, 2354, 2358, 3346, 3348, 3350, 3362, 3366, 3378, 3380]
private def cover83 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 11) (.leaf 7)) (.node .or (.node .and (.node .or (.leaf 2) (.leaf 8)) (.leaf 4)) (.node .and (.node .or (.leaf 1) (.leaf 10)) (.leaf 5)))) (.node .or (.leaf 1) (.leaf 2))))
private theorem cert83 : checkedCover cover83 g83=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g84 : Fin 29 → Nat := ![1188, 1190, 1204, 1206, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2322, 2326, 2354, 2358, 2450, 2452, 2454, 2466, 2470, 2482, 2484, 3220, 3222, 3234, 3236, 3238, 3250, 3252]
private def cover84 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 3)) (.leaf 6)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.leaf 8)) (.node .or (.node .and (.node .or (.leaf 1) (.leaf 7)) (.leaf 5)) (.node .and (.node .or (.leaf 2) (.leaf 11)) (.leaf 4)))) (.node .or (.leaf 2) (.leaf 1))))
private theorem cert84 : checkedCover cover84 g84=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g85 : Fin 29 → Nat := ![1188, 1190, 1204, 1206, 1300, 1302, 1314, 1318, 1330, 1332, 1334, 1428, 1430, 1442, 1444, 1446, 1458, 1460, 2210, 2214, 2466, 2470, 3234, 3236, 3238, 3362, 3366, 3490, 3492]
private def cover85 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 11) (.leaf 4)) (.node .or (.node .and (.node .or (.leaf 2) (.leaf 5)) (.leaf 7)) (.node .and (.node .or (.leaf 1) (.leaf 10)) (.leaf 8)))) (.node .or (.leaf 1) (.leaf 2))))
private theorem cert85 : checkedCover cover85 g85=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g86 : Fin 29 → Nat := ![1300, 1302, 1428, 1430, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2322, 2326, 2354, 2358, 2450, 2452, 2454, 2466, 2470, 2482, 2484, 3220, 3222, 3346, 3348, 3350, 3474, 3476]
private def cover86 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 6)) (.leaf 3)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.leaf 5)) (.node .or (.node .and (.node .or (.leaf 1) (.leaf 4)) (.leaf 8)) (.node .and (.node .or (.leaf 2) (.leaf 11)) (.leaf 7)))) (.node .or (.leaf 2) (.leaf 1))))
private theorem cert86 : checkedCover cover86 g86=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g87 : Fin 29 → Nat := ![1188, 1190, 1204, 1206, 1314, 1318, 1442, 1444, 1446, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2466, 2470, 3220, 3222, 3234, 3236, 3238, 3250, 3252, 3362, 3366, 3490, 3492]
private def cover87 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 9)) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.node .and (.leaf 8) (.leaf 4)) (.node .or (.node .and (.node .or (.leaf 2) (.leaf 5)) (.leaf 10)) (.node .and (.node .or (.leaf 1) (.leaf 7)) (.leaf 11)))) (.node .or (.leaf 1) (.leaf 2))))
private theorem cert87 : checkedCover cover87 g87=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g88 : Fin 29 → Nat := ![1300, 1302, 1314, 1318, 1330, 1332, 1334, 1428, 1430, 2196, 2198, 2322, 2326, 2354, 2358, 2450, 2452, 2454, 3220, 3222, 3346, 3348, 3350, 3362, 3366, 3378, 3380, 3474, 3476]
private def cover88 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 0) (.leaf 9)) (.leaf 3)) (.leaf 6)) (.node .and (.node .and (.node .and (.leaf 7) (.leaf 5)) (.node .or (.node .and (.node .or (.leaf 1) (.leaf 4)) (.leaf 11)) (.node .and (.node .or (.leaf 2) (.leaf 8)) (.leaf 10)))) (.node .or (.leaf 2) (.leaf 1))))
private theorem cert88 : checkedCover cover88 g88=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g89 : Fin 29 → Nat := ![1188, 1190, 1204, 1206, 1300, 1302, 1314, 1318, 1330, 1332, 1334, 1428, 1430, 1442, 1444, 1446, 1458, 1460, 2196, 2228, 2452, 2484, 3220, 3236, 3252, 3348, 3380, 3476, 3492]
private def cover89 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 11) (.leaf 1)) (.node .or (.node .and (.node .or (.leaf 5) (.leaf 2)) (.leaf 7)) (.node .and (.node .or (.leaf 4) (.leaf 10)) (.leaf 8)))) (.node .or (.leaf 4) (.leaf 5))))
private theorem cert89 : checkedCover cover89 g89=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g90 : Fin 29 → Nat := ![1314, 1330, 1442, 1458, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2322, 2326, 2354, 2358, 2450, 2452, 2454, 2466, 2470, 2482, 2484, 3234, 3250, 3346, 3362, 3378, 3474, 3490]
private def cover90 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 6)) (.leaf 0)) (.leaf 9)) (.node .and (.node .and (.node .and (.leaf 10) (.leaf 2)) (.node .or (.node .and (.node .or (.leaf 4) (.leaf 1)) (.leaf 8)) (.node .and (.node .or (.leaf 5) (.leaf 11)) (.leaf 7)))) (.node .or (.leaf 5) (.leaf 4))))
private theorem cert90 : checkedCover cover90 g90=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g91 : Fin 29 → Nat := ![1188, 1190, 1204, 1206, 1300, 1332, 1428, 1444, 1460, 2196, 2198, 2210, 2214, 2226, 2228, 2230, 2452, 2484, 3220, 3222, 3234, 3236, 3238, 3250, 3252, 3348, 3380, 3476, 3492]
private def cover91 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 9)) (.leaf 0)) (.leaf 6)) (.node .and (.node .and (.node .and (.leaf 8) (.leaf 1)) (.node .or (.node .and (.node .or (.leaf 5) (.leaf 2)) (.leaf 10)) (.node .and (.node .or (.leaf 4) (.leaf 7)) (.leaf 11)))) (.node .or (.leaf 4) (.leaf 5))))
private theorem cert91 : checkedCover cover91 g91=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g92 : Fin 29 → Nat := ![1300, 1302, 1314, 1318, 1330, 1332, 1334, 1442, 1458, 2210, 2226, 2322, 2326, 2354, 2358, 2450, 2466, 2482, 3234, 3250, 3346, 3348, 3350, 3362, 3366, 3378, 3380, 3474, 3490]
private def cover92 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 3) (.leaf 9)) (.leaf 0)) (.leaf 6)) (.node .and (.node .and (.node .and (.leaf 7) (.leaf 2)) (.node .or (.node .and (.node .or (.leaf 4) (.leaf 1)) (.leaf 11)) (.node .and (.node .or (.leaf 5) (.leaf 8)) (.leaf 10)))) (.node .or (.leaf 5) (.leaf 4))))
private theorem cert92 : checkedCover cover92 g92=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g93 : Fin 29 → Nat := ![1188, 1204, 1300, 1302, 1332, 1428, 1430, 1444, 1460, 2196, 2198, 2228, 2322, 2326, 2450, 2452, 2454, 2484, 3220, 3222, 3236, 3252, 3346, 3348, 3350, 3380, 3474, 3476, 3492]
private def cover93 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 9)) (.leaf 0)) (.leaf 3)) (.node .and (.node .and (.node .and (.leaf 5) (.leaf 1)) (.node .or (.node .and (.node .or (.leaf 8) (.leaf 2)) (.leaf 10)) (.node .and (.node .or (.leaf 7) (.leaf 4)) (.leaf 11)))) (.node .or (.leaf 7) (.leaf 8))))
private theorem cert93 : checkedCover cover93 g93=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
private def g94 : Fin 29 → Nat := ![1188, 1190, 1314, 1318, 1330, 1442, 1444, 1446, 1458, 2210, 2214, 2226, 2322, 2354, 2450, 2466, 2470, 2482, 3234, 3236, 3238, 3250, 3346, 3362, 3366, 3378, 3474, 3490, 3492]
private def cover94 : M := (.node .or (.node .and (.node .and (.node .and (.leaf 6) (.leaf 9)) (.leaf 0)) (.leaf 3)) (.node .and (.node .and (.node .and (.leaf 4) (.leaf 2)) (.node .or (.node .and (.node .or (.leaf 7) (.leaf 1)) (.leaf 11)) (.node .and (.node .or (.leaf 8) (.leaf 5)) (.leaf 10)))) (.node .or (.leaf 8) (.leaf 7))))
private theorem cert94 : checkedCover cover94 g94=true := by
  set_option maxRecDepth 20000 in set_option maxHeartbeats 0 in decide +kernel
inflateProof "\n &()*,.0123456789:=>BDFHLMNR[]_abcdefghiklmnoprstuvxy→∨" "AAwAAkAAxAAfAAtAAuAAxAAoAAtAAsAABAArAAgAA0AAcAAkAAiAAWAAkAA9AAnAABAAMAAIABPAAIAABAAoAAsAAAAA4AA6AA8AA-ABAABCABEAAYAAkAAgAAvAAxAAhABeAAxAAwAABABRABTAAAAAuAAvAAoAAzAAgAAxAAkAABAAxAAnAAkAAtAAvAAkAArAABAAwABuAABAADAAgAABAASAABAAbAB7AA2AABAAVAAtAAtAAqAAEAB8AAvAABAAiAB_AABAAaAAgAAwAApAABACEAAXABTAABAAJAAOACVACFACHACJAB8AAkAAjAAmABwACAACXABBACaACcACmACZACbACEACGACIAAEAAAAABACyAB8AAzABRACAAB-AANAAQAANAATAAxAAvAAyAAkACwACzAC0AAJACPAB-AAKAAJAARAAOAC8AC-ABwAA3AABADGADIAAQADLAC_AABADOADGADHAAIADTADNADPAABAAKADHAAMADaADVADcADeAAKADKAC9ADUADWADdADeADSADnADbADXAALADZADtADiADGAALADeADhADpAAKAD1ADmADMADzADdAALAANADgADyAD4AD_ADsAD8AD4AAMAANADxAEGADjAEIAAKAD3AEMAEAAEPADGAAMAAOAD7ADoAEMAAPAEKAEXAETAAQAEOAECAEMAAQAEBAELAB-AD1AAKAEaADuAABAElAEeAEjAEpAD5AEiAEbAEtAEJAESAEpAALAEUAEzAE1AAPAEvADAACxACzAADAAzAAKADFACZAALAAJAE6AD9AAJAFDAEFAEwAFHADwAEzAFEAAMAErAFKAEIAFJAEoADeAAJAEnAD9AFVAFFAD4ADeAEWAFUAElAEzAD5ADlAFgAD_AFaADjAEEAFgAEIAFXAEHAEVAFoAEZAFoAEdAE3AEuAFxAEyAEfAEkAE1AFdAD9AALAALAAOAFQAEoAF6AFsAF1AE0AAPAFTAF5AAMAE5AE3AAMAARAEnADBAE9AAzAALAFBAFHAFEAFNAFIAGTAFMAGBAFOAF9AFGAFSAFgADIAF4AD4ADRAFgADrAFoAANAGZAEHAEhAFxAEmAGoAGlADcAF_AGrAF2AGAADMAGMACyAE-AAMAGQADwAFqADcAFHAAIAGuAFCAD1AFNAFPAGEADpAFEAGWAEsAFVAG4ADXAGSAGBADkAGeAEMAGwAEwAAKAGGAHHAEtAE1AFzAHSAF6AAMAHBAGsAALAAQAGLAE8AGzAAzAANAG2ABPAGTAG7AGVAG8AFEAAKAHZAB-AHDAHSADHADJAGcAARAHqADqAHpAFjAD2AHKAD6AFjAERAH3AC5AGjAHtAENAGjAFlAEcAIBAEtAGpAGBAEqAE3AF3AIIAHYAIIAF0AEsAF6AHcAGIAGHAIGAGGAFdAGyAC0ACbAC3AFCAHjAGXADwAHnAFDAIDAGRAHyAFLAHSAFLAIeAHUAGXAHAAG_AHEAFRAFPAG_AH8AH3AH2AHFAH4AH7AIDAD5AIvAHFAFpAIKAHMAF2AILAIGAD_AHWAF7AG8AF_AI7AGCAHyAIPAHWAGGAE6AIWAE-AAPAGQAAJAAQAIiADIAIkAEmAIgAEmAJEAFOAI1AFfAIwAJEAI2AJZAI3AHPAI5AIGAD5AJEAHXAJkAJJAGIAARAF9AJLAAzAAQAJOAJQAFNAJSAFNAJUAJyAAIAJXAAMAJ3AHwAJcAGgAHKADYAGhAHJAHFAFcAGhAH0AJ8AIrAFUAH_AHKAEUAJcAHRAFvAIDAElAHWADkAFxAInAIOAJjAKRAJGAAKAINAEwAD1AGkAJoAJqAHeAC0AARAJuAJRAGKAJ0AJVAJ1AGTAJ_AFKAGUAIcAKFAGaAItAIoAJ4AKvAJ2AJfAFUAJ9AJ8AKoAK0AFiAKIAHOAKGAFuAJiAKSAKZAKUAK-AKWAKYAF-AJBAIIAK7AGFAKjAITAJpADaAJrAFWAKhAJwALKAEsAAJAJzAGXAJWAHkAIkAIdAHmAG_AKDALTAAMAKsAHCAJ3AIgAEUAHtAGdAHwAHyADkALoAKHAI4AGnAJiAIFAKTAIxALAAF7AFzAJCAE1AJGAHbAJIAAPAJmALMADtALOADEAIZAAJAJPAKiAJTAAIAKlAJXAG3AHkAIeAK3AFGAKqALTAF6ALZAG-AKrALjALdAFRALgAG5AJ3AHnALiAG_AE2AIoAKzAGaAAOAKPALzAI-AI9AIOALGAI-ALIADpAJHAKcALNAKeAE-ALUALQAGXAJxALWAMFAJ0AMHAMLAHCAMNAKpAMWAHrAMYAMbALjAMcALeAMeAGfAHvAJ8AMUAFeALxAKGALEAFYALrAJgALtAMlANAAKZAMmAMlAMoAGsAJnAL9AMtAAzAFHAMwAMOAM3AG5AMPAMbAMZAKwANBALoALmAHKAJ7AKAANGAFYAJaAIyAK5AIyAH6ANuALqANKAEHAKbAKIANvANNAKNADeAKPANIAF5ALBAIOAGJAKdADCAMuAG1AMAAMCALRAMEAMGALYALbAK2AHtADfAKCAJcANrAJgANyAHNAKKAK9AKTAK_AF-AN9ALyALDAJAANQALFAMkANRAIQAITAISAGxANYAAJAHhAOEAJvAIcAIbAMOAHlAKrAMZANpALhAM7ACZAMaAOLAOOAH1AG8AFhAOPAN2AFeANCAGsAFyAK-AJkAKXAOcAJkAL2AIMAJAAOhAN-AL8AOkAOBANZAIYANeAOrAKpAOtANcAIgAM5AEoAIjAOKAMOAOXAGaAOwAMXAOyAGYAIuANkANEAKAAFWAO2ANFANxAO4AHYAN4APaAMpAPCALHAL1AK7ALOAJNAMAAMIAIcANdAHrANfAOuANgAPgAJ5ALnAJ-AOMAP2AHzAJcAGiAKEAH-AN0AI4ANUAETAOVAN3AGoAN6AL1AOfALFAPIAC_ALOAJtAOoAIiAP0AOsAOvAIiALfAIkAO0APjAOMANtAHPAOQANHAO6AJeANxAMhAPqAPBAOSAI8APEAQPAF5AI_AIRAKNAN_AMsAPMADIANbAFKAMyALTALVAQ5AKmAOqAMQANhAI1AK1APjAJZAN7ANzAH-AQIADdAKLAK-AQoAKVAI6AIKAL3AQRAF-ANWAPJAOAAGNAEmAHiALZAQAAPXAP5AKvAMZAO9ADQAPiAHPANnAHPARBARjAQAAHLAKCALoAD5ARGAOUAN6AQNAKRAN4AQqAE0AQtAMpAL4AQzARVAL_APPALZAPSAKpARZAPVAMMAPeAF6AImAMTAQaAOyAHuAQCAPkANFAQCAPcAETAQGAQLARKAHVAROAPuALHAPEARQAJrADeAQ2APWAIfAGVAQcAKuALeANiAFRAReADdANlAHFARiANHAO4AIzANuAQlAH9AGjAPoAO7AN8ALvALAAREAO-AMiANPAJmAOjAKZAQyANXAPMAD5ASYAFGAQ4AFKAQ6ATAAQ8APTAKnAQaASdAIsAM_AJ6ARgAK4ALoAQiANLARxAHQASNAKGANOALyAQsAPEAF8ASTAQwAMrAS6ARVAODAG5AOFAMxALSATCAOIAQ9AMJAPYAFRASLAOzAPeAQdAFRAMgAP-AJ-ARDAStARrAFtAPDASRAI-ARQAGFAS3AE7AS7AOnATfAOpAOsAR6AQZAIqAScARAASIARCAPlANsASnAQgAO8ASqAN1ATzAKIAQKATTAJCAO_AOWAQpAJIAPKAQSANYADlAS9AHCAS_APWATBAUfATDAR8APUAJPAP8ANmAHxARoAO3ASrAN1APoATUAOYASwAUvAUTAS0ALAATSAQuAOdAQuATYAMnAS2AJKAUaAPyAT-AQWAR9AUlAKrAScAQ_AP7AUnATKATNASyAD0AULANqASuAEDAShAKOAGqAKRATWASSAU6AIIAGDATbAPLARVAQUAR5ATmAP1AUkAQWASAAMRAPZASDAUDAP6AMdAPhAVIATvAK2AI1AKJAT0AQMAVSAMjARPAHdAS7AKgAPzAPQASZAR7ASZAVBAQaATpAHsAUmASkAUoAO1AVsAUIARjATpADeASFANMAKGARHAHQAURANLAUuAN8APrAO-ARxAGtATZATcAHfADwAUcANeAR9ATrATHAPWATsAWfAShASGAP9AIwAUKAQkAH5AQmAVwALuAUyAVUAMnAL1AVYAOiAQxAUYAT7AGNAFDAWaAHrAUeAFGAUgAW6AUiAV7AVgAM-AWAAWGAVJATyASsAKMAWqAUVAL0ARNAWuAWWAN-AT6ALJARUAWYAFAAV3AUBAKnAW_AIoAV-AQbAXBAFUASlAFYARkAK0ARmAKBAPmAGhAWJAU1AGmAN4AUwASvAUyARwAJAAU5ANTAIVANYAF6ARXAVeATEAP1AVhAQ-AGVAM_ARdAVpAWkAQeATwAFoAWMARJALwARuAVyAVVAXuAIIASVAXwATeAW4AT_APRAXUAXXASEAUEAVrANoAOPAVKAD-AVMAVPAUNAI4ATQAVuAKIAFwASPAPAASQAMjAU7AVZAUZAPMAD_AW3ACZAW5AHCAW7AYrAW9AMMAV4AR_AUCAKvALjATuAWDAUHAWlAUrAQHARsAVTAXKANPAVzATaALLAXQAC0AF7AYoAMBATiAUhATkAUAAXzAM6AYyALeAWdAY0AP_AQfAYUAWmAH5AYZALyARLAJiAWUAS5AVaAWYAU-AYLAMDAKkAM1AOJARbAX9AWEASJAUqAJbAZVAWoAY5AJgAYAAWOAGmAQOAQsAY_AWxAR2AWYAVcAP3AYwAM4AV6AMMAV8ALcAYQAXaAFYAXcAFbAUGAWGASKAPnAXGALuAYDAOWAXrAT2ANTAPvAS2AXvAYmAV2AVdAVfATFASbATnAWfAWeAGaAWiASjARhAWCAZlAY3AY6AVvAaJAVxAaLAaNANRAXtAaoASUAUXAV0AGNABOAZFAYqAG5AYsAayAYuAM4AZ9AVDAVnASeATJAVGAWBAVqAY4AZpAI0AZrAakAWrAY8AZBAZ1AC0AAMAR4AZfAOGAZhAMzAM2AXWAa9AX8AXCAZoANsAWnAH7AWpAUsAIAAaIAS1AYFAaqAZAAZcAbIAXSAaUAX0APZAX3ARcAa8AaeAa-AagARlARAAYXAOTAajAYCAalAZXAYhAY-AbdAQQAasAbHAG0AGPAXTAZLAW-AaWAZkAToAZ_AVHAYSAaFAUpAbZAYdAXnAQnAb0ANRARzAHaAapALFARHAMqAOiAaRAauAYKAYpAYMAPWAaxAHrAazAcbAa1AWbAbQAbpAbSATMAbUAQhAbuASMAQFAStAVtAWQAPsAXoAcsAZxAb2AU4AYjAWXAbIAT9AbLAThARYAcgASZAWdAVFAKxAboAXbATLAaBAafAclAZUAbBAbXAXHASxAWsAcwAR0AcRAZbAYlAauAPOAc2ALTAcaACZAccAdUAceAZ4AbmAbrAXfAbtAZTAZqAUOAX_AY7AYdAXqAcLAOeAZyAYHAL5AU8APMAGGAZFAdVAG6AYOAPZAZNAMVAYRAIoAY1AdaAXdAcmAYWAdEASpAbCAamAYgAZZAOcAZzARTAb5AAzAHYAawAZHAW8AZJAUjAaXAbnAYzAc-AdBAbqAbTAa_AbVAdeANwAdHAUxAbFAKTAXlANVAWzAJrAGJAeGAOHAZiAaVAX1AeLAbRAXiAeSAclAbWAeVAdfAcHALsAKNAIJAXLAVWAI-AWwAXNAdpAGNAEJAXyAOqAMKAPUAViAdxAWfAc7AeOANDAeQAXfAP_AVtAeaAETAZuARtAbyAOeAeBAS4AL6AeDAANAbKAIaAdvAeKAejAYPAVmAeMAelAd2AaDAdcAcGAYaAPoAfIAbbAbzAd_AdKAcOAL7AatAHfAGkAefAbNAQ7AMHAZ5APPAe9AGaAZPAcEAdbAWFASmAH1AepAQhAVQAUUATVARMAfjAbGAczAE-AANAb7AU_AbMAMzAeJAV5AfTAc6AO4AXeAXdARmATOAEDAd4AJdAd8AORAUPAI4AZvAHaAU3AR0AcNAF2AWUAR1AZ0AgAAHgAcWAduAb9AZ8Ac5AR_AQcAXYAe_AVoAaAAaDAZSAfdAORAffAKKAcrASzAaMAewAYGALLAfnAC0AANAc1AfSAXVAekAZMAZ-Aa5ASgAX7AUnARpAaEAf0AemAfeAdgAbwASOAbxAbEAYEAT3AL5AcUAfoAdQAcXAZgAgGAehAZKAe5AaYAPbAcCAfaADjAONAenAQjAZsAWLAdhAbcAhQAMlAgdAT4AMpARSAdOAfoAZeAhWAgFAhaAQYAhBAIoAfyAY2AbsAf1ANqAYVAO5AeUAf5ALqAfgAYfAXIALCAdkAXPAfPAZ3AhxAc3AfrATCAbPAb_AblAhCAWhAhEANoAXDAh-ANJAcoAfhAdlAfkAGvAPEAezAfNAe1AfoAaTAdRATjAg-Aa4AfYATIAfAADjAadAc_ARpAWHAgPAFmAgRAFkAgTANJAUtAcJAfKAWRAQpAJCAdNAW0AHfAMgAe4AbkAM6AdZAIsAX6AfzAgNAfcAhiAVNAfFAgVAJgAgXAEcAdjAf-AhnAb1Ag2ANRAidAb3AbfAS4AZHAJrAAOAfRAMBAcYAeIAZjAh0AcAAWfAgpAdzALeAd1AchAh4AK4AaGAXFAcIAeWAWRAZYAeZAKPAfGARyAfMARRAfOAf_AbgAE-AF8AG2Aa3AiPAimAiRAgsAhgAhHAd3AjqAjHAYYAhkATPAgxAFvAi0ARvAiFAgaATXAaPAVXAJGAhtARRAjYANYAAOAgDAiiAZIAjfAfUAj9AdwAh1ASeAc8ANjAG_AjmAc_AfCAd3AaHAjsAbDALwAdJAZZAQOAj0AT5AL7AZCAj5AgiATgAi_Ac6AVEAXAAgrAjoAkDAckAhjAdFAeqAYaAjKAUSAkMAd-AjwAY9AaoAWvAkSAXOAhsAeHAlMAkyAAzAAOAg8AjcAhXAQ7AgHAYvAjBAjiATGAZQAkAADXAitAh8AJhAhKAkpAhOAiDAeZAcvAhoAOgAdoAIRAkxAeDAEVAi-APRAe6AiOAcBAfXAfZAaeAisAiUAbAAlBAjrAYaAcqAi1AhPAjQAcMAL3AgdAcPAcxAjWAj1AhTAIXAhwAlTAhyAkcAR8AX2AiQAKtAa7Ak6Al0AirAjEAfbAhLAUQAfJAl-AfiAlkAOaAiaAE0AdMAlNAebAlPAAOAiIAgjAhbAjhAhdAlzAjnAWBAhGAfEAk9Ah7AKKAYbAjyATRAVtAiBAljAdIAlHAfLAPGAdnAmFAkwAlsAihAiJAdSAmhAdYAgkAa2AgmALhAjjAmPALhASfAaZASHAmuAZnAK6AhmAmbAf8AiEAjPAlIAXMAjXAUXAlPAEZAZFAQXAlvAkfAdyAk5AmTAdBAl3AeTAk_Ah_AkHANzAcpAjtAcuAeYAcMAdmAI-AZaAlLANVAj2AeCAggAAPAjbAk1AQ3AnDAdWAlWAnGAlxAaZAkhAIsAnOAX-AkFAEQAlCANLAjMAHTAjvAmdAYiAmeAJDAm9AlMAnaAeDAAPAbiAkZAS-An8ALUAM0AbOAikANcAiSAl1AmVAkBAjGAiTAXjAiXAliASxAaKAnTAOYAUzAorAObAXJAjSAcQAmHAJMAkYAg9AmnAk2AZ8AmOAmoAM4AWSAM8AaaALhAacAdAANDAnlAeoAiVAVNAKWActAO-AYVAJlAanALFAmCAkQAeyAj0AJrAE5AfqAhYAocAeNAcDAhFAohAHIAojAeRAKAASFAiuAVLAf4AO8ApHAopAorAoMAotAkNAWTAi5AecANYAAPAlSAn6AcZAoZAdtALXATlAo2AmMAV7Ao5AkeAMSAmvAgQApiApGAnpAgYAnwAhpAXsApPAMlAjUAQuAhrAn0AifAC0AL6ApUAlVAhZAYNAhcAfBAciAgNAnPAYTAgvAK0AWJAm2AooAi2APsAo8AHTAPBAHbAppAEkAKXAkuAm8An3AmJAneAV5AlwAfVAkdAhAAp7AfWAh2AZRAh6AgQAd6Af5AZWApmAqjARyAqCANRApOAnYALFAqHAR0AYIAPMAGDAqOAijApWAhzAnfAeiAoeAg_AgKAX4AngAe-Ak4ApXASeAKyAQaAkkAqVAoFAaiAmYApMAqIAg5AJMAnAAmmAjgALeAnJApYAmsApaADqAXgAgRAQDApeAHtApgAYWAp-AVPAbYAlhAl7AmXAgWAH-AYeAetAlEAlGAggAHcArGAkaArIAqRAp2Ab-AqtAjAAqSANeAqfAHoAheAjCAniAoDAioAM8ArXAq1Af3ApFArxAnuAkUAlPAAQAn5AjdAUdApyAobAfsAlcASiAdCAfDArZAcFAhJARjApfAh8ASoAq3AiyATPAomAr0AnRAhMAlDAonAiZAgfAj4AJsAoWAnBAn7AegAsAAgIAnFAcfAoAAgnAsGAP3AsIAIpAqyAnKAMXAnMAKtArVAkjALlApBAhgAWHAWKAWPAeuAmDAdLAoyAJsAo0AGRAe7ArSAkiArlAogAk7AmWAnQAokAQEAp8AivArwAFmAWiAlgAgwAbaAsvArbAdiAiYASvAplAJrAEhAr-AjeAs7AlXAs9AP3Aj8AsFAo6AsHAVlAtFAj-AmQAMbAtKAd0ArtAsoAiwAVOAtmAL3AgZAgYAmBAqEAq_AQuArBAHaArDAGNAC6AtzAYtAn-AipAtNARfAmtAsjAjpAqYAXdAsnAq2AUMAsrARFAl6AORAm1AnSAsxAr5AkqAm4AiCAnUAOWAouAktAeDAAQAhVAmKAiKApVAseAp1AriAp3Ao4ArNAYxArPAqxAZOAtaAinAc9AmSATtAqzAZmAraAr2Ar6AuuAoNAaOAuOAoSAYkAi7AC0AAQAqpAfuAZ4AfwAOxAtMAkmAgtAucAk8AslAqZAuEAuhAjIAujAoHAulANJAunAswAWPAkLAurAeXAoOAlnApNAlpAcTAuyAmlApwAoYAs6Au4Ao3Aa2ATGAoCAnNAsfAHuAubAvIAskAthArsAr1AjLAmZAkrAvLAorAqhAuwAllAoPAF7AfmAvRAtxArgAqqAYvAqsArMAilAp6AVkArQAfxAvaAqUAsRAl4AsqAdGAerArzAumAnsApJAlmAjRAqDAwOAcRAALAuQAF2AqJAEkAkTAm-AggAGKAuVAa0AuXAnEAsCAglAs_Ao7AlYAR_At9AvBAtGAo9AmRAtbAjlAwdAvfAkIAtuAcsAMhAi4ArcArCAhSAwRANYAARAjbASaAwYAsLAvFAklAweAkBAqWAwCApdAsmAvhAsSAnnApjAqAASMAnrAtrAvKAttAsyAjuAq6ApLAowAuPAlKAWyAreAAzAJpAw2AcdAw4Ao1AwZAlyArTAvGAv-AaCAxbAvdAFbArqAWHARqAvmAtRAwmAqkApKAf7AwKAf9Ar7AwNAvvArdAlqAxRAPMAARAtXAwUAZ6AwWAmNAu9Ao7ASCAxCAOzAWiAgMAyBAddAwgAuiAwiAl5AxnANNAjOAyNAnvAxOAHaAq-AexAqGAkvAhsAnzAwxAkVAyTAk0AsaAw3AkbAqrAtBAOzArkAa6AtLAx9AshAknAtjAphAxkARIAmzAEIAl8AyHAIEAksAyOAl_Am6AnxAPHAvxAXNAlrAw0ApvAy4AW4AoZAxVAwXAquAoBAsMAv9AxYArYAwBAudAoGAD0AuHAcnAwFAK8Ar3AypAvMApoAnWAszAvOAyvAjTAxwAJoAoTAw0APOACMAC5AHhAAJADhACEAz5AuUAALAz9AABAChACjACZAEpAeDAARAU-Az_Az7A0CA0LAABAC7ADyACEA0EABwADEA0QAs1AHxACPA0OAz8A0RAABA0OAAPA0CA0TA0GA0fAw0AaTA0aA0NA0PAuUAARA0gACiA0UAABA0qAggAFWAC2A0dA0oA0MA0cA0aA0bAD8A0SA0sA0GAMBAeDAFWAR4A0mA02A00AFCA0rA0FADEAFHA0-AG7A0ZA1DA04ADUAz-A1MA0WA1OA0DA07A1HA1RAvSAMuAAIAgDA0OA0BA1CAz6A0PA1FABwAGPA1WALOAMFA1LA1eA1cA05A0zA1eA0jA1pA0hAGPA1sAhuADDAAIAT9A1bA0nA1eA0vA1tA07AGPA14A1xA1YAz4A1DA1oA1SA03A1gAEpAYpA1JA0KA2AA12AuUA1IA0cA1uA1EA0wAAIAVcA11A1dA2LA1WACcA2OAOmA1JA0lA1DA2WA1PA1rA2EAHhA1wA1XANZALPACAA0OA2dA1qA0pA2gA0uA0-AMBA1mAuUA2oA2DA2NA07Az7A1NA2jAMBAbiA2nA2KAz7A2BABwA06A0FA28A2tA1aA2cA27ACZA2oA0hAz7A1jAOlAFEA2vA2hA3FA18A2-A1TA0FAJNA3QAL-A10A1DA2iACcA2yA15A3TA2GA0wACoA2mA3YA3FA2MA3cABwAJNA3kA19A2kA2IA2fA2UA3JA2EA3nA3KAQ0AJPA3NA2sA3tA3eA3lA0uA33A3pAZGA30A3QA3aA1MA29A2XA07AKgA3oA23ARWA3hA13A3jA3HA4DA3GA0-ADHA30A09A32A4FA4CA1GA1HA29ALOASXA4IA2LA22A3_A1eA2ZA2zA4VA4NA0wAS8A4aA3BA4SA4LA1GAGPA4fAs1ALUATeACMAlTACZA0nA4wAGZA2_A0tAlPALUA3XA4wA4cA1PA4wAF4A41A0GAtVALUA1_A46A4yAMCAABAGEA4_ADEAFTA4YA2IA5EA1CA46A40A3SA0tALUA4OA2SAhWADdA5FAJQA1fA4gABwAFAA3xAGNALUA2bA4zA5ZAJtA4-A5SADdAABA5BAWZA3hA5jA5PA5GA5IA5nAFAA5LAOlAW2A5sA5GA5RA4vA5GA4RA34AFAA57A37AD1A1LA5tA1pA55A5aA5UA5cA5oA6GA4sAXxA52A5aA54A5XA4rA1SA0hA59A5fAHfAFHA4uA5XA2xA5XA5mA3IA5pA0-AYnA6MAJtA6ZA4wA5wA6cA5zAQ0AZEA6gA5bA6DA6PA5RA6cA6JA5_A5NA5GA5mA6EAJtA6kA07ACbA6mA5gAHbA6BA6yA5kA36A3RA0hACbA5-A23AALA5iA69A5uA6FA6tA63AdUA0-AavA6pA6zA6PA4oABwA7CA6UADDAbJA68A5aA5wA60A6_A4UABwAJtA7DALOAFPA7YA61A6-A6vA7AA07A7fA43ALfA7jA5HA7lA7SA5HA4iA4sAJ3A7sA7DA3_A5QA2EA2uA7mA7hA45A56A6OA46A7vAMvA6QA23AEUA68Aw1AFXA48AJSA5YA6HABRA7qA6xA8GA5FAw1A6bA07ABRA5BAeFA52A8PA5uAw1A62A0FABRA65A6VAeeA8XABRA8HA0zAZGABRA7mA7dABmA7MA0wAe3A8hA8KA6rA8lA6qA6RA07A5eA0-AfQA8FA8MA8QA8UA2EAFAA5BAfpA8tA7-A8JA8bA5dA7tA8rA3DA8wA9AAw1A71A4_A59A22ALOAEAA83A8uA2CAYpA9JA7KA0FA59A43Ag7A9QA9IA8mA7vA6TA81A5DA8JA6iA8JA8SA3AA6dA8rA8OABRA9iA8aA2rA8eADDAC5A9QA9qA8mA9VABwAz7A9YA7GA8RA85A9EA34A64A0-Ai9A8tA7QA8wA9KA5nA7CA9NAOlAjaA9QA-AA8JA8nA4_A7CA43Aj6A9_A95A8CA8oA7UA99A9GA9BA-RA47A5nA7fA-FAQ0AAOA6XA8wA7aA9TA9yA2EA7pA99A78A9rA8ZA9cA-kA7xA37AltA8tA-CA55A9UA74A1HA-OA9oA8qA8vA-KA8AA9eA0wAmkA6BAJUA4xA5PA-_A9zA0GA-OA5iA-_A-ZA4vA-_A9kA0tA5BAncA5sA_HA4yA-_A9CA0GA9tAMuAn4A--A1lA_IAn9A-3A8yA1GA_cA23AoVA_YAG1A7-A-_AFFA9LABNA0-AAPA9GA_CA_RA1lA_LA5oA_NA-fA_sA_BA1lA_TA5yA_pA45A_zA8vA_HA-ZA6SA6_APxA5DA_6A9SAoaAG1A-LA5xA_fAPxA5NBACA3RA_JA_ZA9dA-sA_gA5WBAEA_oA_0AG1A_vBAWA_pA_GA1lA_mA8kA_SA2EAG1A_VANZAr9A_PBAbA_tBAFA_DBAnA0-AsYA_iA9mA_7A_1A2EA98A0wAEdBAsA-AA_8BAwA__AOlAAQA_rA_uBAmA_fA-TBAIBA5A_yBA8BAVBAQBA_A8CAQTA_5BAvBBEA-CA0hA-bBAqBABBBKBAuBApA6HA-lBAyBAKBBRBADA_HA7vA7fA7VAMuA5aBAkBAFA_aBATBAGA0hA75A43AAQBAaACbA8jBANACbA_DA84A0wAw1BAkBBqA_tBAxA34A8dA0-AxTA_YBBzA_0A-NA2EA-jBBwA25AdWBBtBB0BAtA_dA9DA5BAyUBB6A9RBAMBCCA96BCGA5oBAhADIBBCBCDBB8BA-A_nA76AOlAARBBJACbBAcBBsBCFA7nA0FBAYBBwBBQBCcBCEA_TBAgBB4BBXBClBCVBBkA07BBTA4sA0YBByBCfA72AJWBCOBCgA7TBC2ALOAARBBpBCzA48BC1BCtA0FBB9AggAEmA0yBCeA-hAoaBDCA34BBVAs1AEmA1ABCNBDHBC_BBbBAQASWA1KBCyA-wBCNBDAA0UA-0AeDAEmA9GAG3A_AA8vBDfA_DADEAlPA-_A5sBDfBBiBDfBAcBBlBAUBDMA1zA6BBDoA4yBDoA8jBDsAhHBDUA5DBDxA5PBDoBDjBBAAS7AAIA5NBDiBDyABPBDtBCPAFAAqLAE-AEmBASBEBBD6BEDA3ZA_nA2iBDUA5iBELBDhBEDA3-A_nA3VAUaA2lA8kBETBADBDzA87ACZAxyADHBDOAduBCLA72BD7BEfBCYAS7AMvBDnBEDA7-BDoBAPBBHBEZBDeBEDBCdAfSAABBEOA5nAG1BEQBEZA-fBDqBECABRBEWBE5A31BDMAOmBDwBE0BE_BEgBAfBFJBDDA3gBEbBFHBEMBB_A34BCvA3pADHBEABFPBEUA-qA6HBAFBBdAE_A3zBEsABRBE4A4vBEeA6HA3nBEhAQ1BFfBE3BFIBDZBE3BD9ARVA4HBFOBFABFqBD0A4MBD2AUaA4PBFoBFBBFiBEDBFrA4EBDlA4ZBFwBFLBFYBCWA5nALPBEpBFuBEzA8mBBrBE2A-SA5JBFZBDMAHQBFGBFRBEdBF7A-6BDTBF2A45AIdABmBECAFABBuBCLASWAUbBEsAFABGKAG6BEGBB-BEEA2jADeBFWBGiBGbBGBBCPBGJBDcAHpBFGBGrBEMA9XBGmBGGAHfADeBESA1KBEuA1KBDrA8zBGnASWA5rBFOBGcBGsBE4A_-BE7AS7A51BHDBElA48BGZBFBA_-BEYBHJBCBBGkBHMBHLAkCBCXBEhA6LBHLBG8BG1A6HBHdBDMAE1BGyBHVBF6A-7A58BGWBHJBGYBG9BHFBFKBHIARVA6oBHLBE1BHUBHPBCuBFDBFUAwtBHiBHxBGZBHXBFCBF1BHJBEKBHqBG0BGDA0hBFTBGoA7FBH4BGsBGMBH8BFcAHQBDFAIaAFABFhBIOBGtBC3BFsBH9ATdBEjBGZBIQBHUBFrA3nBDlA7iBGhBH1BCMBIaBFzA0FA4EBEhA7rBIfBF5BIRBF8BFtBG4A7zBIfBH7BHkBICA1UBGSBGoAEIBHiBIwBIqA8ABGOBFUA8EBIvBHcBBFA5JBHlBI8BEAA3MBGjAIfA0HA8LBJIBDMA8WBEbBJFBDyA3MA7vA9pBDcA8gBJNAG1BJGA3MA_vA86BDDA8sBJVBGaBD6A3MBHzA8cBIgASWA82BDnBJOBJfBAFBIjABwBGvBJbBHTBJHBJXBIEA8oBI0BJkBDeBJnBDhA3MBIJA0hBI7BGoA9PBJmAG1A4BBHNBJYA2EAGPAtVAKXBGYA3MBKABJdBH7A2YBEhAANBD4BKIBJPBJxA4_A4qBDlAANBJEAG1A6iBJHA_vAHhBKFA9vBJ-A8xBIhBJHBKLA20BISBJkBESBJQBKRBIyA9lBG3AC0ADlBINAtYBC9BJdBJhBC4BHRARVA-HBKfA-ABKiBJqA5pBKlAUaA-PBJdBK5BJ4A_DBDJBFUAkXBDwBKCBJoBJAA-DBHnBK2BE9BJgBKpBKjBIkBK9AS7AlRBLHAG1BIpBKwBIrBKsBEIA-uBKKBJwBKqA0UBJzBK-BKXBISBEmBJ4BI6BLMBG4A-9BKfBAGBFiBLnA74BJCBGoAAOBKnAJtBJXAJtBGdBDlA_OBJNBL1BJPA6hBGmBILA_XBJmBL8BJfA5lBGmBKFA_hBMCBJeBJ3AJtBKzA8pBK1BG4A_qBLHBMDBMLBLlA4_BJsBDMApTBMJBL2BLgA8pBLbAE_ApuBMSBMKBEdA3zBJ5A8TBLpBKtAqNBMJBEuA3zA_vA88BDcAAPBJEBL3BL9BMVBAHBIVBMQBEKA3zBKZBMsA2rBMHBL0BKgBLmA7fBK7Az7BEhBAjBL7BM_BKBBDLBCPA91BDcBArBMJBLBBMMBA3BMPBKtBAzBNOBMzBLRBC4BM2BNTBJ1BMFBMEBMcBLEBGoAtyBNVBNdBMlBDBBMnBEIAuUBMJBLYAFIBM0A0hBIlBNMBKPBNQBNjA_DBF9BNMBMxBM0BLuBNJBITBGFBDlBBfBNGBI4AIhBLKBBlBJ7ASWBBoBMhBLtAFCBMkBGVBExAV1BKvAMPBMiBKhAWZBKJBJ6BJKBFUBB5BDnAWZBJGAWZBG-BJiBEHAE_Ax0BOXA8iBDyAWZBJZBCfASWBCJBOgBOPBEmAWZBMNBFxBDDAARBE9BOYBOiBMXBGuBLTARVBCaBDwBOxBD6AWZBFrBLiAV1BD4BO5BDhBO7BJRBNmBOeBEABORBOyBKxA2OBKFBCxBEbBPHBO6BOzBITA4qBEhBC7BO4ABRBKJBFiBO7A_DBKUAeDBDfBOoBH5BOjBFKAtVADwBIXBOaBPIBNXABNBO1AWYBDVBPNABRBPfBI0A8oBIEAJrADwBDeBPgBPPBIgBA_BNSAE-ADwBOwBJaBPBBPQBBGAxyADwBGYBP1BP-BNeBIsAZDAJ1BPVBKxBPYBJ7BBGBFcADwBPGBOtBQFBPnBNuAggADwBEKBOrBPmBNzBQHBP6AAIBESBO7BOZBPvBGNBQcAGOBEaBQMBN3AG9BQNBQjBOLAW1A2uBOXA59BOiBHEA6HBDkBPcBErBPNBQwBO6BGlBQzBHAAXwANaBQvBDgBEdA6ABPnA1HBQBA3MBQ_BDpBRCBD8BMeAFDBQDBQyBPBBQ6BHmBOdAFDBO_BROBRBBMuBHeBOlBQ9BPGBRVBOQAFABMNBReBQ1BQYBRcBOqA59BK7BRlBQ1BQfBRjBHNBRJBEoAlPAD1BONA6ABEuBRCBEwBQPBF3BQ3BGnBRkBPJBH0BPiBF_BPYBRQBRWBP3A4_BLXBPcA4kBR3BPfBRnBFaBPpAZDBGQBQ_BSHBMcBPxAXwAKXBO4BR_BRdBOBBH0BQsAXRBRUBQLAG9BSIA97BSKBP6AAKBRbBSbAIlBQGBRLBGxBQ_BNqBRCBK7BQVAs1AD1BRpBSBBR3BLaBRuBHCBR-BQoBSkBFrBN7BPcBHKBS1BN_ASBBSWA1GBODAXwA6ABRHBRyBLxA8oA8BBQPBHaBPYBJWBOiA_jBGmBSzBOwBTMBO6AG1BObBJrBQ8AYmA6fBPNBTSBPBBSDBJJBP5AGOBHvBTLBOpBRrBJpBG2BQBBH3BOXBTbBRBBKSA5nBO9AW1A67BTpBTjBTaBS_BTWBSYAZDBIGBTxBRyBCiBHmBPiA7OBTzBT6BSwBHQBPcA7XBT5BTNBNsBG_BNZBP6BIeBT_BUGBFrBHfA3pAE1BP0BTOBTTBT0A6IBQPBIuBTzBPfBT7BCPBUbA2jAE1BQDBTUBUGBMNBTdBStBI9BUZBUNBK7BTlBQWAdrBTxBUaBSPBQkAL2BO4BUhBUUBNkABwBFbBUDBQfBUdBOqBUkBCPACbBTfAI_BUyBSjAHXBUHBNlBUJAGOBJlBTzBK5BHhBFrBNfBPyA8-BVJBUNA7vA-UBQWAgCBVBBSpBUqA34BSsBUQBJ9BTzBVXBMcBN0BVUBUgBS2BVDBS4BTuAWYBKOBVBBS9BVLBLoBT2BP6BKWA6BAHABRABIhBVxBD8BRuBKeA8kBVxBBiBVxBTVA0GBRSAANA5iBV5A4yBV5BK7BREBPcA9-BV4BGxBV6BWJBRKBRuBK3BWIBMyA5PBV7BEfBRSBK_A4vBV0BWCBGxBHGBG_BHtAWYBLGA5sBWXBWRBGxA_2BC5AXwA-eBVwBGxA7-BWDBEoBQBBLVBWfBWoBWYBN5A8oBUPBUeBLdBWWBWvBWhBBcBEoBQPAAOA5NBWSBW4BFpBSJBWcAZDBLrBWPBR4A48BVxBCnBWkAYmBLzBWnAJtBHxBWqBSJBVGAwtBKvBW-A8vBV5BAoBUwBMBBXFBXPBWJA7vBU3BQWBMIBXFBIZBXQA34BFlBPcBMRBWuAJtBXjBWLA3vBXZA-fBXIBWwBVEA7eBSfAGOBMgBXpBC2A72BXXA-rBRLBMpBXFBN_BX6BQzBVmAZDBMwBXNBS2BV5BVsBQPArFBWfBPABADAQbBHVBOTBRuAAPBWABYMBVzBPlBJJBRSBNFBWWBYUBX5BPZBG2BRuBNNBV4AWZBWpBYWBRRBPcBNUBYhBBvBXWBQgBWrBYmA9GBYOBYjBQiBM1BYfBXvBYkBYNAWZBXJBAhAHbA45BYOBXPBYrBXRBQBAuzBVwBY1BYVBYxBIDBUwAvUBZCBPtBWCBPCBFKBVtAGOBN9BYaBFgBZLBZFA07BIcBYmBYTBB3BWRBY-BDKBX0A7FBXUBY3BZTBMcBN5BPyBOWBYoBYGBYdBYBBUwBOfBV4A7iBGjAMYBNHBTtBKgBZkBYuBZtBWCA7iBOkBPiBOvBVwBZ1BWRA7iA_TBZZBStBO3BWfBZ8BXWA7iBPnBPQBZkA5DBZvBZuBaGBGdBRLA0JBZ7BGzBaFBTGBMWBPEA7FBASBZvBPXAOzBZ3BKDBRZAaSBWAA7iBaaAGYBXyA2FBVGABOBXUBahBZ2BWzA8oBPbAggABOBEjBZvA6iBZvBKbBaeAauBPrBWWA7iBayBaGBNCBX0ABOBZ0A80BZ9BarA4_BNLBauA1lBaDBRXBaTBX4A-MBXKBa2BY7BacBbBBakA7CAxyABOBaKBbPBbJBVMBQkABOBW9BbWBYNBaGBVSBPEABOBaYBZ-BaqBakBNBAeDABOBagA_3BbQBFrBZjANYAbJBaoBSdBbdBbCBGEBYCAG0BQuBZsBbxBVzBbeA74BTBAdqBQ2Ba4BbzBcABUVBTIBbnBQ-BZsBAFBZ2BUTA34BQ0BauBRGBcHBVyBX5A7zA_vADEAtVAbJBbOBcIBZ9BCoBQ7BAhAbJBbVBcYBaFBTsBD1AlPAbJBbbBcKBbdBKYBEfBFcAbJBbiBcmBb6BU6A_nBcVBFnBcPBWpA7zBWjBccBFvBa4BctBcRBVYBEFBa9BR2Bc5BHjBabBchBUIBcjBR9BdCBdBAJYBUVBLxAedBSFBdABa6BcvA5nBKcBbnBSMBcPBdPBbKBdRBbMAHfAFPBcXBZwBdABFrBbEAs1AFPBceBSjALiBdXA7BBdZAbhBclBdkA7zBPnBbSBdTBcsBdrBdDBVFBdFBagBdQBdeBbfBZOBYOBaDBcaBcgBblBa9BS7BdHBDHBdlBbsBbZBTDBcPBeCBdsBDSBd5BTKBdHBX_BdsBDjBb1AeEBHhBd7BGDBd3BLwBbgBTZBa4BB7BaFBCUBB2BGeBbuBThBabBebBbdACbBPDBcqBToBZsBejBb6ACbBZ4BbnBTwBepBTyBeaBdmBMmBccBT4BewBaMBduBJJBamBT-BeyBe4BMcBeRAJ3BawA8EBe-BU1BMdBcqBULBeyBc0BelBcpBbnBInBewBfKBR6A9WBa1BdaBUYBfJBZ2Be5BHmBe7BbOBedBekBMcBWzAedBUmBfWBZ9BVTBfZBfHBbbBfLBfjBezA9lBccBJMBeyBa6BfYBNKBa9BJUBfuBfXBMcBdgA3pAFpBZ7BesBf1A_TBB1Bf4BVIBeyA-AAJ3BfwBITBgEAedBVPBgBBf1BbYBMeAEIBZ0Bf-BerBd-BamBVcBeyBeIBNfA8oBbtAdqA9ZBaDBgPBcRBfkBCPBW5BauBVoBgbBYGA8EBVlBbZBVvBgjBeOBgeBN6Bb9AauBV3BeyBOHAFOBgrBTHBdLBbuBV_BVwA9vBZuA9vBV8BZKBauBWHBWWBg5BWCA9vBetBg-BawBhBBWRA9vBZ_BdoAG0BWVAyeBMTBYNA9vBaHBa9BWeBV4BhHBXWBhRBaOBcjBWmBWfBhWBhQBggBeeBd5BWtBhVAJtBaiAFSBMcBatBdhBW1BhOBXGBhjBfRBU2BfTAbIBW8Bg4BXOBhCBWxBSCBbZBXEBhABNcBhXA7kA6HBgPAedBXMBhcBh7BheBbRBa9BL6Bh6BdkBhYBA3BgMBXaBiIBeCBhRBK7BbmBauBXhBiOBh1BZiBbZBXoBhtBX_BiKBZpBiMBXvAi9BV6Ai9BV1BbnBX2BV4BigBWCAi9BV8ADEBOdAIUBVwBinBWRAi9BcTBhwAG0BYEBWfBivBXWAi9A_TA5KBikBaYBi3BYNBigBWEBiGBWABiiBioBg9BYlBauBYZAOzBjEBiwBP9Bc9BcVBYgBWWBjLBi4BaABc9BccBYnBjRBYpBi_BP_BHYBbnBA6BiuBjZBVzBigA_DBffBbuBNhBimBjgBX5BigBR0BjdBY7BipBjFBhuBPoBjPBaKBjuBjMBfqBhvBjWBW9Bj0BjTBUvBgMBZQBjKBjGBjaBUVBXfBdhBOFBi2BjNBjhBjbBLLBamBBxBjnBdkBjiBiLBcjBZlBjYBkOBQqBkKBcqBZrBkTBeCBjABX7BbTBOnBkNBkaBZUA0FBgYAauBZ6BkGBdXBkTBfFBhfBf4BaCBkNBX_BkPBidBkRBjzBkJBkoBYIBbnBaQA3hASGBcQA1PBk5BijBauBPMACMBk5A_aBk5BiqBTXBkkA2bBlBA0nBk5Bi6BhLAHgBEDBk4AGdBk6A0zBlBBlEAK3AJrAEJBDOBk8BlJBlQBV8BSUBlWBa3AsgBfcBCMBk5BWaBfSBXCAgBA1ZA1LBlZA1CBlKBEfBAhAEJA6XBlqA6rBlBA_9BUIA-cAe2BDvBlPADJBdBBlBBOSBUIA4XANYAEJA1_BlxA9SBlTBEoBOdAEJA2IBlDBlaBl6BlkBhvBlmBlNA5WBmKBlrBlQBY4AfPBQeBlpBlbBmLA-EBZNBl2AfoBQmBlgBhsBlABlQA4TBh3A4FBlWBb3BmiBl6BE1BmFBXRBmHBb_BmgBIQBlsBFkBlMAfQA3DBljBmaAOzBXtBlVBmABcOBmpBgcBk7BmjBl0BkiBA4APMAfQA3XBmyBlyBmjBl9BnDBmmBm8BmCBmUBm4AMLA4_A7fBmuBmJBnBBnRBiqA1HBmuBmRBnKBnYA74A4qBmuBlHADRBexAsgBWQBeeAlPAGkBINAv_BnkBnrBg8BlFAfoBc_BnlBnsBnjBhKBluBdGBnrBGKBnrBnSBZxBm7BnFBdNBnyA6OBntBWTAfPBdUBmpBnmBmEBnjBmNA5oBmPAGkBnHBnjBoBBn0BltBoEBnPA0YBoQA0YBBMBl1BoEBnWBoVBmLA7fBnLA9DBnNBn-BncBocBmTBoXBlcBm5AggAGkBniA0YBmrBoJBHsAfPBS0BnyBotA0YBmVBopBeABoCBolBBOBXRBmdAg6BeGBoGBmhBnyBmkBH8Bl_BnFBeMBo4BnJBomBZNBmHBeTBlSBouBo5Bj2BFsBluBeZBnyBmxBnjBn7A0hA3nBpLBoUBh9BpIBo6BZcA7gBmABeoBo_A-hBn6BofA7wBohAe2BevBpjBodBooBpfBpLBorBpeBoIBpJBQzBnaAfPBe8BpBBaaBn6BiqBngBp2BlYADYBnsBp_BpmBPWBp2BCBAHGBqAALPBemBp2Bm2Bp_Bn5Bp_BhEAs1AEABlwBqMBlJBp_Bn1Bp2BnHBqTBlrBp_BoYBJiBpgBnFBfhAroBOhBqaBGFBqCA2PBqQBUsBlSBqZBlyBqbBnuBn9Ae2BftBqhBOUBliBqOBadAtVAEABlHBqBBqUALPA_TAGPBluBJcBlABq5BqjA8mBV8Bp8BopBgABqxA6ZBqGBa0Bq2BgIBrIBq6BjUBITAHhBq-BqLBqIBrPBptBfxBquAfoBgTBqxA7QBqGBf9Bm0BgaBqpALPBrdBqbBnCBNYBo8AgBBgiBriBkHA3_BqGBpCBdnBpoBraBmJBq0BrCBrXBgFBr2BlWBgvBqxBpkBrlBX7BroAHgBg3Bk4BqVBrWBrvA7oBqmA3pBKOBnqBsDBr1BpXBsGBrZAg6BWOBrABGFBlCBqsA-zBr4BmABhNBruBp5BsVBQzBrFBqQBhUBsSBTqBqzA3MBL4AfPBhbBriBsiBrtADfBZwBOTBFcBKOBqYBJ2BmEBsrBqPBsIBhqAFZBqHBd8BO0BluBhyBsCBsxBsjBBhBG2Br_BKOBmRBsrBqNBJ4BqlBrxBsQBq4Bs-BsqBJ4BqtBmHBiHAroBc6Bk7BszBEfBq2BiNBtSBl7BsrBc2AfPBiUBtZBoBBsrBsNBfSBsPAgBBiZBshBddBtZBrLBtdBqSBKoBqjBs5BrRBm0BilBtnBrJBthBV8Az7BtQBmCBtVBtuBpQBh_BmABi1BsoBSbBs3BqcBrnBtdBtEBLIBqrBtHBiLBpEAe2BYSBlpBt6BuIBAFBV8A7CBmHBjJBs3Br8BJ4BrmBpnBtCBjQBtZBuXBAFBpmBoeAiHBqFBtbBq6BuRBX7BuUBrUBtABt7BtiBDaBsXBnFBjmBrAAUbBqNAUbBqlBuLAfoBNoBqpBuyBqUAUbBnuBuUBt5Bu6BqaAUbBs0A2jAC5BrzBvABqrAUbBqWBopBj-AHLBqAAUbBuDBMdBubBq4BvHBsyBvPBtIBu2Ag6BkMBuxBeqBsqBvPBtPAfPBkSAQBBqyBvdBf7A6HBKEBvgBujBu0Bu7Bm_A5nBq9BvgBqLBvqBvBBuTBadBtkAHgBklBu5BCrBvIBvlBFSBizBv2BqYBu8BvrBpQBtvBlWBl6BsCBwABvyBr2BPwBuuAe2Bk3Bv4BuBAFcBt8Bm0Bk_BviBrkBvPBuZBmbBopBPUBwGBv7BvVA7CBpmBweAlsBlOBwOBwVBvzBh-BwLAi8AAIBp-BvJBwBBvQBpxA2jAMgBvpBvsBvbBsHBITBuhAggAMgBvwBwyBviBusBpnBOdAMgBqSBvWBwsBp7BwnAIXBl4Bu5A7fBu7BoHBN6BefAPMAMgBu_BxIBvBBh0BQ7Bw-BD_BuOBWJBxJBpQBi7Bw3A2RBxWBxQBvIBnUA74BxEAj5BmXBwGBxKBvdBxSBjHAs1AjaBsKBW3BxfBjwBbIA3pAjaBwqBxmBtUBWiBoSBw3BmvALpBtaBWJBuZA9MAlsBcGBuxBx0BxHBw0BWyBw0AjZBm9AHzByCByBBwJBCXBw-BFFBxlBpABx6BAXBv9AjaBxPByRADrBwCBlMAjaBvGBxoBvVBwuBwKBqeAGNAjaBtEBGxBmrByYBsFBChByGAkWBcyByLBymBWJBV8BumBw3Bc4ByJBwPBx2BwmBAhAF8BxzBy1BxgBwmBv1AF8BvpBpcByeA7cBnTBnEByiBn_Bx6Br8BWJBugByqBxNBoFBy0BzJBy8BpuAlsBSSByQBDXBx6Bw8A75Bw-BGgBqpBYbBtUBYiBTPBzTBrzBzdBzcBkABITBzlAjZBSnBzkBqABZgBJJBy4AAKBq4BzjBrABO7BuZA8mBr_AkXBsKBzxADqBO7BvXAlsBo3ARqBzrBrDBG2Bw-Bo-Bz6BjoBzeBrsBcwBz9BqLBzfBqaBzsBHmBy4BpMBzyB0GBzqBvQBx-Bw3BpTAWIB0TB0SByEBCXBvYAj5BehB0ZBtaBO7BonBy-BpiB0FByXBQEBUcByUBpqB0nBymB0OB0qB0QBzwBzlBsqBzzBmcAlsBp3B0hB0uA8mBpmBufB03Bp-BZDB00B0BBmtB03BujB0pBqzB0vBr3By4BfOB0bBrkB01By9Bz2BfVB0nB1NB07BuKB03BqYB1GB1BByMBkKBw-BqgB0hBr8B0jBunB03BmJAElBnsB1kBu1B03BmRB1kBn5B1kBu9B03BlHB1qBlJB1kBoKBZSBw3Bq_Ad5B1lASXBOsBJjAkWBrHAFhBaSBmEB1kBhSBVGAlRBqFB1wBlrB2BBz8B11Bm2B2GBlyB2BBvfB11BlwB1mB1xASXBrEBnvAIXBrhBlAB2SB2HASXBPnBPSAlsBrqB2ZASXBp5B2OBv0Bw-BgoBlSB1sB2TBIPBovB11B1pB2UB2qBUBBH0BTfAlRB1vB2vB2bBb5BygAxyAEVBnqB2pB23B0cBpDAlsBsRB13BmrB2kB1DBw3BsZB1yB2wBPnBXmB3HB2LASXBmxB3FBXlBxiAlQBsnB2hBRgB2-BQUBX0AEVBnHB1kBIpB1-B1aBNtB3TAEVBmCB2BB1rB2cBpmBqkB3BB1jB2cB3mA59BiqB1CBxqBh5B13BpCB3WB3gA1UBseBxxBiBB2oBvUBliAD6BYPBMmAmjBtRAO5B14Bv5BO0Bw-BtYB4DB3mACbB1zBXABxqBteB4JB2TBU-BGmB2zBtmArvB4EBakBaIAkWBMZB37BvcBk7B3-ByoBT1B0eAlQBtyB4WB4KB32BqdB4HB3kAUbBoBB3-BonB4HB3rBlhBrtB4fBRmB3aBYKB4cBl7B4fB0kB4HB21B4FB39AUbBoKBE6AlsBuVB4tB4RB2xBypB2zBucB4DB3EBvPBUpB3aBjXB4WB5LBwlBv8By-BjeBk4B3-B3QB5MBm6B26BuwB4WB5YB5SBCPBpZB5CB3cAUbB3eB4zA2EBVaBwvBZBB5WB5kB5FBw8A4EBw-BZIB5rBgEB4yBxBBidB4iAmkB2uB5zB4eBveBb8B3iBkFB43B30B4WBzYB34BwvBvaAD-A9PB1rA9PB1nBw3BvhAJdB1lA9PB1tB6MB2FB6IB1xA9PBvDAjZBkeB2ZB6UB2HA9PB16B2zBv3B6aBspB4eA9PB2CB26BksB6hB6PB09Be6B53BwFB2oB6bB2NB6kB2PBxqBwNB6oB2jB6QBadBw-BwTB6OB62BdQBPKAm_B1vB6KB6VBc8BPRBX0AEZB28B7BB6cByxA34B6EApSBwpBlpAFkByRB7QByTAtVAEZB6TBUzB6wBU8BITB7ZB7NB2LB63B7JBakB7DB7NB2RB7eB7YB2_BZGBtJAJMBxGB6oB3EB6xBpKAoUBQJB5WB6WB7CBiFBVGAEZB1jB7yB7fBw8B5fA2jAEZB1pB6dB7zB3ZB71BxkB6uB7ZB4yB7tA6HB5vAoUBmfB6OBI4B8MB3oB1UAn3BmoB6HB7DB8GB7KBCPBGFBOdAn4B7WB2_B6oB6DB3TAn4B7dBhPB39A9vBslB8RB7jB8iB8GBydBzmB2WAJMByPB6uB8oB6jBiSBhgAxyAn4B3kBhdB8jBzRBO0Bv1An4B73ByKB6HB8yBc9B71BFeB8vB44BhRB46B8KB7AB8qB8pBjwBUdApSByzAI2B9KB8xB7gB7FBnxB9QB7RB9GB7uAn3Bn3AEEBuBB9cBdtB9UB8hB9dB9YBy9B8ZBzOB9WB5lB9jBVZB8fBzUB9EB8NB9eB8PBzMAGNAoVB82B9AB84B4nBLhB9rBmJBf5Bn5Bf5B6LAs1AoVBmRB97BlJBf5B6RB9_BzvBlpB-CBlrBf5B4MBmPA_qBnqB-JBlyBf5BvKB9_Bo3B-QBmEBf5B6lAoUB0EATRBqiB-RAe3B4gBMdB4iA_qBm2B-WBliB-YB6yA3pA_qBlwB99B-DAe3B2VB8ZB0YB-sB-KB-fBK7B2eAn3B0gB-yB-eB3wBCPB7MAptB0mB-cByRB-LB2sB-UB-BB-uB-tBrQBwKBAhA_qBlHB-EB_HB9TB71B04B_NB-zB8QB5TB-iBUEBlSB_SB-6B93BPoB87BfIAzHB10B_aB3LB7FB1LB_fB4NB-XB-fBV8B5hAn3B1RB_ABpkB-YBiRB_jBnHB-SB_OBw8B85B78B1dB_vB_0B9wB7oAAzAE5B96B-0B_0B3vB8fBqwB_AB6BCAFBxDB_dB_MAfpBlCAENB3_A_eAnbB12ATRBQ4B-eBSUBTHB8sB_9B19CANCAMAfpBlLB_KBrNCASBlRBlACAaBlUB8ZBVVBk4CANBoBCANB4uAoUBrbCAgCApAfpBoKB2rAn3B2YAzHBRqB_YCAcBx3B9_B2gCA1Bl7CAaB40B71B2nCAiAfpCAvA59BpmCBFCAsB_FCA2CBCB3uBmGCAsCAKCAVBk7CANB5AB_mB78Bg_CA8BmrCANBo1B9_B3CCAgCBYCALB08B9xAHfAL6BqFCAqB-tCBMB3GCBbB-kCAwCBmBpQAJNB_KB3VCA8BmxCA-B5aAoUBhiCBLCBUBrtCAjBm6B8ZBs2CBZCBsBPnB91ApSBs8CA3BbqCAUB7mBsOB-iB3yCAgB_uCALBV8B_2CCCCBPBQoCAgBzYB-7B78B4CCAaBp5CB6BsdB8fB4IAzJBnsCCeB8lB9_B4PCCeB98B7kB4GAoUB4VAm0CCfA9PB-MCCoB-rB6vB_nBtvBJyBlMBMwB_yCCwB-mB8HBhgB8ZBX9CBCBtTCA3B7XBc9CC7B__CC-CC9BakBb5ApSB42CDFCAvB6qBfZB-iBuNCAnA9PCDLB_bCBnB9_BuVCCeCBeCCyBh3B_KB5JCDXB-tB8UBmlB80B5PCCqCDYB_bB8WB78B5VCC_CB4CBRA9PA_TCBuAoUB5cCCqCCMCDfA-aB7FBu4CDFCDyB_bCCPAptB5qCDpB8NCCeB-gB3pAn3B5xCD9CClCDmBTHCCVApSBvMAKJCCfAltB9-B-pB5_CAiAltB98AltBqJAn3B6GAHQCESB-DAltB6XAptB6NCELCETBvsBOTB_KBkYARICEZB-KAltB-ZCEWB-kCEmB-RCEoB2JB9_B6gCElB4dB_YCEoB-oB78B6nCEyBvjCBRCEbBq1AoUB6tCERACbCCZAltBq8CC0B60CE5CFCB77BasB8fB66CELBrJCELBtqCEWB_MCEUCEaCEhBKkBAhAHcB-PCFTCEnCFJBbDB3TAHcBlYCFPCFUBwRCFXBlfCEYBwcB-mCEoBK7BgGANYAHcCErCFnCB5CEuB1VAr8BbGCE0CFvCE7CFcB1bAuyB7qCE5B_uCFpBkcCF6BmCCELCF9BwgBBUCBhAvTBxVCAnCFDCFiB_1CFeBxcCGJB56CF1B_bB8YCF6CFSCGECEtCF4BBlB-9APMAsYB-PAncB98AncCChA3pAsYCFgCGeB-DAncCEcCGbBx5AHRCCfAncB-TCGiByAARICGlB-KAncBw8CEICFsByIAWNB0aCGxB0IBAHAtVAsYB_yCGgCGmBkJA_-BVGAsYCGBCHBCGzCCVByFBv1AsYB96AncCFOCG0Bt2CFeB9DCAiCGnCHCCFjAuyBysCG7BuBCGrB9fCHFB9PCGrBrdCHdBwfCGGAE-AEdCGkCG8CHVCHKBbLCHMBn3CGrB_uCG0B_wCHfB-kCGtCHXCGMCHtB-rCHxCH2CACCHtB_yBAzB98BAzB-FCGiBzbCAiCH_B-DBAzCGoAuTBShB-ICIGB-KBAzCGuA2jAEdB-BCINB-RBAzCEpAs1AEdB_MCIUB-XCIWCEvCGiBoxAHQCIbB-mCIWCE2AtxB-VBAzCCZCIBB64AuyB-bAHYAFACIpBxwB7ECG-BpGCIuCE6B_YCIPBadCFXB0RARICIoCIHB24BKTBX0BA6CH-CIvCI-B_bCGaAuTB-4CIqCIOCIxBwKCIzB96CJKCIVCCFB0wCIsCITCBQCI3CBHBXRB4iBA6CIaCJWCIFCDUB0qCHMB_RCIICJFCHeAxyAEhCFgCJjCJLCCHBVFCJaB_eCIhCJMCBRCIkBiLBOdAEhB-kCI4CJqCCACJBB_sCI1B_uCIdBX7CJtCJDBknCI8CJfBw1CFeB_4CIWCIACJYBcLB_UCGiBqoCJeCCSCI1CCUCKGCJVB8cCKDCGSCJHAHfAEhCIaBcfCIcCEGA5JCFeCARAPpCA9AtyCArAr8CAZAtyCApAtyBMtBv9AC6CBkCKoCIHCDZBAHCFXCAmCI3CDECI8CDzCHECJmCAtCKiCKpCDMB9BCJaCA0CIhCK2CLCCDTCKgCGBCKkCKwB9MCKsCBBCK3B_BAtyCBaCGiBr6CLECBYAtyBw8CDmAtxBsBCK1CHcCLVBuSCFeCBWCLECJ9CK4BsOCJmCBcCKiCLhCD5CLeCKuCDzCIFCKeBb0CLeA3DAKOCAhAIEB0TBDsAsXCBwCLxA_aCLxBlECJ0CB2CLzCLyCLxCAdAuyBhqCL4A0nCL4CAkCMCA2ICLxA6OCL6BoDAr8B3yCMKCMFAN5CDqBAHBmPAuzA2bCMQA1CCMACA5CGiBtRCMYA6rCL4Bx9BzFCKZBtYCMeA9SCMGCBNAr8BteCMMCMZCMSCLQCIRB4VCMrCMfCMSBvQBuqCIYB4bACMCMxCMmCMzBXYBMeAvUA3XCM5BCMCMnCBoCMcA1_CLxBIQCMaBmzCFXBt_CM4CMSCNHCMzB_pCFeCDJCL-A-hCMgBr-AuyCDPA0zCNICMyARWBeECM9BjJCNaCM6CNcCCOCFeBucCNVCMsCNiBsWCHMB5PCL4CMLCNPBeXCNqCLwADkBnkAEqCAOBTWAsXB5cCN0BGKCN0CICCIRCD2AzMCNzCNyCIQAtxCD8CNMASXCNtB22BxpCGiCEDCOFCBKCN_BtcAr8Bj-CN0COHCKECHLCJ0CEQCN_BE1CN0CMuAwSBINCN7CMRB2cBuZCM1CGiBvhCOeCNnBbzB7nAsXCEkCOlCNbCOUBmlCJ0B6ZCN_CNOASXCDtBlMBBoA6XCOaCOfCOnBsOCOpCM_COBCO5CLoCHMCE_CN_BOHCN0BzYCKEAwSCMJAEuCOABHhCEOCIRBwTAD1BHhCN6CPKCEVCIYBwaCNZCPKCPSBHhCIJAHfAGKCOdCPYCMRBHhCOCAxSB7OA3hCPQB6iCPXBVLBz0CMiAKfBlfCPmCPLBdyBT1AlPAGKCNxCPRCPgCLtBOTBv1AGKCO3CPKBaaCPuA_vBvnAw0CF7CPuCP9CPKCFEBAhAGKCNFCP8CP2CJGB3TAGKCPJBHhA6ZCP-BM8A0ICGOCPoBcoCMsCPhA9sCQUCMXCPTCQLBw8Bt3A0IBmfCQSCQYCKxBdnCQHB8SCQjCMyCPpBiLBr_AxTBCBCQpCM6BVLBLDBQkAxTCP0Bd2AoLB_bB77AJrAxTCP7CQZCQkBzDCD0ByhCPcB8uCNMCQ-CQqCPwBpnCPyBFNCRFCKxCRMCPABOdAxTCQPCOiCNBCPKBzYBp1Aw0CHUCQ4CPECRVBiqCPHAxSCHaCPQA7CCPgB4xCKfCPyByzCRhCL_AJjBjwBcUA0IBnxCRoCL5CRqCMBAw0BdGCRvCRjBMcBDbCRzCP0CRkCPoBfoBHmBFcAJpCQ9CR7CRFCF2CG9CRtCO9AZECNtAZECOPA0XCIEAqgBdBCRvCMhCRCAKfCILCPlCRqCSJBgWBCXCRmA5WCRoCSXCLFCP5B-HCSVAZECQRCRqCFQA0XBoxCRoCSjCSKCQaAw0BeACSoCR2BdfCQ0B0ECRoA7QCRoBrfCQHBeMCSzCSvBwXCPrAE-AyUCSBBSbCRvCQzBMeAyUCSHCSECSDCQ5CQNBehCS1CS6CNWCSsCQPBw6CTBBX7CPyB0sCTLCQYCGYBsOCRQBe2CTHBDXCTRBp0CQ0Bp3CTdCQqCTXA1GCReAy2BDOCPQB8wCPoByCBYQA0IB_eCToCPLBL-BJJCR_B_kCTvCPZBiDB8rAtVBOvCQ9CTpCRFBzBB8rCQHBI2CShCT8AHTByfBaVCSSCS9BqgCT1CPgBh2Bn8CPyCKOCUECSPAD5CTxCR-CTtCSbCUSCURA67CKrCT5BfzCUQCSJCT-ByFCQHB12CTvCUeCRACHECQtBrHCUjCULCSeCRQBrNCTvCSpCT3A8oBdSAzWCP0CUTCQxCUfCFdCUhCT7BtoCTvCSwCTDCA0CUuCUqCQfCQNCA7CTvCS0CUXCS2A0ICLMCVFCVBCS7CUHAxzBr6CVLCQYCUMBrwCPyCLZCT9CTACUXB76CQNCBWCTvCNUCVZBuZBwuCQ7B3CCVdCVBA_DBkjCPcBhNCVkCVSCRPA0IBsgCUQCTcCVZBDjCR4A0XCL3CVfCVBBnZCVbCSHCUMCVXCPGCVbCQJAe3CPSB_GBYXCVtCPJCWACMRAe3CPbAKfCMPAPCCOAAe3CPiAyTB36CNMCWGCMsB-fCPqCVOA0JCPeCWTCMyB-fBhZA0ICMkCWMCWBCHrBn8CRQCMqCWMCQECWOCI5CWeCNxCWCCWbCG8BZGCT5CM3AExB0zA1PAKaB_ICDaCWeCO9CWICWHCW2BLLCQHCC8CWyCVYB_oCJzCWeCWFCW8CWSBkhBXzCTDCNSCW1CKCCXMCH3CWkCQcCWcCW7CGSCTlAGNAHxCWZCATCM6AfpCL7A0ICNlAqlCRpAfpBiyCT5CNrCXfCRwCCNBxhCP5CDoCWSCONAKaCJWA_-CRQCN4CXfCNtCXhBtWCXdCW5CXsCXfCSLA3pAHxCV_CX4CALBjjCQ0COLAExCX-COtBM1CXwCUWCXbCWHCJwBFCCXjCXRCJdCYDByZCQHB6GCXtBpACYUCM0CS8AxzCOkCXfCOZCXlCM8CPyCOqCXfCVGCA4By3A0ICOwCYUCYiCYFBrwCRQCExCYUCVeCX_CTSCYlCX3CXNCXlCNjCP5CPCCYWCXmCO6A4hCTDCFGCY4CYKCGSCRXA0XCPPCYdCY_CV9CY2CMXAF3CNzCZJCPNA1kBwiCM4CZJCN6CZJCN8CZNCTnCZQCMFCZJCCtA2QCPtCZWCMZCZJB6eA1JBloCPlCZcCMfCZJCIXA37ABPCO3CZjCMmCZlCWdCZaCM_CZqCNBCZlCIlAOlABPCNFCZLCZXA8EB-vCZgCMJCZ3CZdBglB-1BX0A0xCSbCZ9CZkBglB2VBv1A0xCZICZ5CZ4B4SBSJBTfA0_COdCZSCaMB_PAxyA0_CZVCaLCZ-CSYBH8A43BwpCQvCaSCaZCDlB3TA0_CLwCZYCaTB_iBVGA0_CZpA8ECNHCZyCB7A1JCREAq7BSwCZPCZ_B5nCaBBwpCZ2A8EBIpAJlB_bB8JA2QAAJCZ8Ca0CagBgmBMeA0_CaDCbBCaFCTjB94CaIBwpCaKCaaCazCbJAdUCaiAG7CaRAeFCL5BUxCXcA2QCRuBUxCbWCbVBjBCaoAG7CaeCbVCZ4CVTA1UBQkAFWBn_AHXB8-CbpBhsCXvA1JBzOCbrCMLBUxCAxCBUA1kB9sCazCbqBUxBRfB17AQ0AG7Ca4Cb4CbdBYsCbZCbACb_CbkBtjCacBzpCb3CSPCbbB9HCbZCaKB9RCNZCbyB_DCZnCSnCbXCbjB5GBhvCaPA1ZCaXCcPCcJBPnB7hCZ0CSyCcVCZ-CcFBhvCbEA1ZCakAeFCOZCcLB9ZA4sA1ZCaqBXqCcWCanCaVA1ZCZvAeFCasCbVA_DBZWA2QCTKCb5CcxBSrCa2B0mCbrCa6CbbBQbCcmCTUCbbCZRCc4B59CdGCcOBQoCbrCKSCbLCTgCdECcxCRdCbSB_XCZPCWaCZrAe3CGhA23AMFCaeCdZCZxCWsCCnA2QCT0BVACZRAe3CZZCctB1RAF6CdgA3_CdsBQSBO0CcZCUBCcQCdtCW0BVACZmCddCUJCdmCZXCXSBe6CacCUPCdvCcKCdiBITBldCZ0BqwCeBCbxCdoBEfBmPAFWCUcCeICd8CdwCeECb7A5gA1zCaRCdbCeQCDGCa2CUoBVACeJCWiCHEBOdAFWCUtBVACcqCAABY_A1JCK0CdYCWzCd0CXIB_cCacBrbCeBCekCeeBSXCegA1zCZvCeKCZdCd9B3SCcmCVEBVACasCXCBmzCbLCVKBVACdDCe5BCPBVgCctCVQCfDCeYB5uCbSCVWAE0CelCZkCfFBgsCbmAJ1CeWBkzCfPCeyBTACbSCVjCd3CedCXUCfbCaeAj6CZRAj6CZMCZ0CVuAGtCZKAj6CPUCZnCL3AJBCfpCYLBOTA5BAJ1CZvCfiCZXAj6CZfA2QCMDCfuCfjCI_Bn8CczCCDCZPCf1CZdAj6BO8CfUCMPCf7Cf2CYpBMmCbLCWRAmfCJECgDCfwA16Bv9AFWCMdCfuCP9CfuB2dCa2CMkCgWCgJBhnCfUCMqCfuCQRCfuCSlCZnCMwCghCgdBPnBNDA2HCZpCfqCgoA_DBf3CddB4kCfoCS0CfuBMNCaNCctCW_CgzCgoCFqCgaCZ8Aj6Cg0CgECTCCacCXLCgjCgoCLdCbLCNYCgBB3XCZkChBCa1CcmCNfCgYCf8CR3BeRAFWCNlChRChGCdLCe0CNrCgYCbxCgECdVCbLCXqAmfCEzCgBCR7CTsA2QCN4AwPCfpCSECfxA1JCN-AJDChqB4YCa2COEChiChwCgFChPCg-CSCCh0CUaChtCaDAltChdCGQCK5ChtCZICh-Cf2CaaCHECacCYTChpCgiCF-A6HCgqA2QCOkChpChACg3BU9CeTA6VBQeCfhCTGCh0CJlA2aCakCE8CgDCiGA7LCcmCYsCiRCiFCTICbLCE4ChvBI4CipBeQCfUCY3ChpCiqCivCH8Ce0CY9CivCh_CffCinCaDArFCZRArFCflCb8CPWCZPCi6CZXArFCZTA3LCZOAJFCZKArFCWJAMuA0_A1LAF6CjBCZdArFCf4A4sCbnCjNAwtCUDCjOB91CCzCaoAFWCakCjPCZkArFCh2A43CeNCjVCjeCZrCjgCZzA3yCQCCjWCI2CjACcPA2OCegAFWCZ2Ci8CjCCUwCJAA5BCgUCjkBhkCj0CgeCbEChVCj5CYVCjrB7TA2tB8DCjtCkACjgB5NCjbCQiCjrCcqCjgCYeA2tCQoCkBCj7Cg2CiVADDA24Cj_Cg0CkHBiLCaVAMBCjdCj1CcQCjnCXDA3fByICjYCayCjHBSyCkPCZvCjRCj7CfMCaIAMBCjyCjZCd2CkNCdLCjiCa_Cj_CiwCkgBidCjwCRZCkkCPECjrCZGCk6CZIAr9CbWClCCbeCkbCRnAL4CcKAr9CKlCjTCbaAr9CbxAr9Ch7A3fCR0ClIClPCeRByFCaPALUCakClOCZXClECcBClMCZpClbCZdClCCYACj9Cb2AE0ClhCZkClCCcMClMCZ2ClKClcCWuBR7A2tCSUCcQCluCliCHDBSXClGCaDCl1ClpCesBSQA3yCSgCl0CHpClnCl3BVFCkbCcUCldCl2ChTCbmAGRCjVCmICl8CGSCG2A3yCchCljClvCi3CjwCS4AJJCNzCmZCjECmSCO3CmZCN6CmZCdpA37AFHCM_CmfCMFCmZCWPA5gAFHCNFCmmCMZCmZCd4AL-CdBCmtCMfCmvCZtCjTCTUCmzCMmCmvCjoCmqCTaAEpCmZCP9CmbCIrA3fCTgCnCCmuApTCObA3LCdXCm_ApTCOZCmvCkICkbCTuCnGCm0ApTBFrCl-CmqCT0CnTCm6CnVBywCaiAFOCjNCmoCmnCnVCHyCnRCmlCnjCniCP3BIzCneCUJCm1CnoCmWA2tCeABitCL5BitCbYCjTCeHCnyCniCiACblCjbCeOCn4CnHCbQCZBCmjCUiBitCMLCn0CMNCjTCUoCoECn5BpQCJSA23AOmCQvCoKCn_CeZCjbCeoCnMCh5AE4CigCcGA2tCevCoRCnUCbQCXVA6VAOmCnmB49CduBitCnJA3yCVECoGCoSCceCaBAOmCMJCoqCoeBj8CjiCVQCowCnbCbQCLXA3LCfOCoYCMTCM4ComBXtBCRACaCOdBitCNHCnyCc5CmLCVjCo-CorCnkA2tCVpCpJCoxCNdCjiCfnCnyCmgAqNCdQCjwCL3CpFCoLCk_CpMCmlA8YCm0A94BJJCj3CMDAGJB-dCm6A-oBeeCpACgACm_CpeCpmCmEBT1CkbCMPCpkCmaA-yCd-CpMCMXCpyCmgA9JCm8CohCMdCpyCnBCpgB7LCgTCa_CTnCp-CmnCpnB-8BlMAMBCMqCqFCmuCp0CqBCj9CMwCqMCpfCfZA1hCneCWxAE1Aw1CQRCpyCgkCoOCgyCpyCqaCqHBtwCpACg5CqfCqGCpuA0PCotCNLCprBJSCqNCqUCqoCktCXLCqbCqmCHYA3fChJCqrCTACpyCibA3fCNfCqyCqtBSlCjiCNlCq9CqTCimCjwCNrCpyCNUCq5CpLCq7CLwCrHCqzCpQA2tCN4CrJCrOCiyCrQCpdBYxCo9Cp6CNvCrFCmsAx0CnzAx0CXiCrQCovAx0CoFAx0BAPBFcA4wCPlAN_CSPCrqClRCjTCOXCqYCXsCrqCX6CoOCYTCrqCrkCf9CiBA3fCOkCr2CqGCY6BogCjiCOqCr8CqNCgKBtjCjwCYmCrsCr9Cq0CjTCYsCsICsDB70CkbCioCsNCpfCr-BK8Cj9CY3CsSCpmCsEBNYCsGCriCoNColCrdCrKCsLCSbCryCsJCrPCr6Cp3CrdCr3CnvA4jBwiACOCpBCTpCsuAMgBw2BhgA0BAAlAAgAAqAA4A4YCPkACNACrBxcA5mCsxBxcB-gBwgCs2Cs4A4GBPrCtACU3Cs8CsvCJrCXJCs1Cs3Cs5AOlBDdACPCtIB2_CtUB8eAGSCtECtQAQ0BDmCtKAuzCPnCsuCteCUlCgLAz8CtZCtGAT9CtgBWmA8jCtoCK-B8rA1ICtlCs6APOCtrBHVCtyB0VA2GCtvCtRCGICtdBWmA5RCt0CBGA1ECt3CtbCQVCtyBAcCt0COhCt2CtPCtGAaTCuDA0CCt9BZNCtOCtFA4YBEaCtyCs_ACZCthBvQBmbCuAA5gBEiCtTCuVBWmCuUAJPBWmCtCCt_CuICuRAbiCtyA5wCuFCNWCuZA6VADHAgDCunCuMCudCtsBgXCujCuQCtRBcOACOB8aBTyCu4AMvCZfCurADDADHCtnBE3AMvCuUCu5CkTA0qCu-AMuADHCtxCvCChLA1SCu7Cr4BF0ADZCvIANZBFVCucCvFCuwCu5CksADgCvTALUB9DACOBShAi9CtqADdAL6ClwBJiADKCvcAHuCucCvgCplA3RCvfCvkCcXBMOAATCvoBFvCvuCvhCuwCvrBe_A7MCvzAR4Cv1CvsACcCv9BUVA-qCvzCumCvjBjSCvOCwFCeqCbtCvzCuuCwICtzCwNCb6CvHCukCtRBdUCwACt8CwNBfFA9eCvzCvBCv4CuECwPBFKCwRCu1CtbBzbCwACwdCv4CnWCv6CwSCwiAU-CwkCv3CvvBfFBU3CvzAVcCwACuUCv4CvGCvyCwpCuaCmACwzCwtBjqBiLAC7CvoBHCCwABFBCwAB8BCvSCw4CusBHKCxCCw8CesBN0CxACwECwmCviCwmBk1CxACwMCwmCwWCxSCNvCw_CxHCu_BpMCsxAavCviACaAavCCtCxACvBCxhCv-ACECxeCKMCttCuPCtaCuaBHvCxpCwOCxmCMTBHHCw3CwhCxuCwrACrAavCwWCxyBtcCxACwyCx5B0TCxwB-gCBHCxACuKCyABhsCxwCBTA0fCvoBT-CxwCwdCxyB-gB09CyMCv8CyHBE4CxwCO0ADSCyMCwECxyCyWCyHCcyCx1CxtCusBfOCyJCuwCyQCNQCtYCxbCvJBUYCyXCylA-eCxqCuzCtuCypCvUCdzCyCCxgCyuCtMBEgCu0CyhCu_BUmCyCBKJCyCCAICvbCyyA4tCx4AJPBl6CxgBBoChlB4ACygA4GBJMCtgCzHCylCzJCbsBMmCzCCx2CyiCyGCzGCEzCzPB4LBGmCyLCzDCWMACACzbCu6CuVBl6BqWCvoBVICziCzIBl6BvQBz1CzMA4YBVPCzpCzRCzrBvfCznCwMCzZCxxCzSBw8CBMCznATeCziCyPCz5CndCyoCzWCu_BrhCziCuoCzkCbQBxgCznCvLA7FAZECviC0NCzKBJiAEOCznCx4C0QCzjC0WB1tCznCx_C0WC0PAyUCFVBJiCyZCzfCLZCu4A7zCviAE5B5BBJJCzeC0DCvJBWHC0kCtfBE3A7zCu9CzfBWOC0uCzjC0nB_bB0BCvoBK_C01CwWC03CbzC0qCy7C0sCwMC03C09C0xBEfCwgC1BCvUBsnC01CwdC0-BovC06CvBC03C1NC1GCaOCzuCtRBLdC1MCvYBdsCnQC1WCtbCCDC01CydC03CyfC06Cx_C1OA0cC01BIbCwoC0rC1KCyGC1mA1pC1oCynCzVC1JALUBL6C01CxDC0wCLiBLSAPkCvoBXaC12C1aCRICxNCzfBXhC1-C1nC14Ca8Bm5C18C1DC1bC1_CmQC2IC2CCz9CvjAx0CxRBYSCA2CTsC18CwbC2UCzjBShAx0C0ZC2CCvLC2bB1_CvtC2RCAyBeeC1AA4GBt_CvuC2SCwtCsgBTmC1dCuaB42C2pC2hCv_C2jCv5A5UC18CyGC2gC2aC2ZBfFCwCCzfBNFCsuAL6CswACZC3BCN1A8pC0TC2-CyUCa_A-9Cx7C3ECArCvoBYnC3AC3LCylC3ECwQC2uCusCDoC3RByCC3ZCoTCxGC1rALUBjmC3bC3MA-9CyDCy6A4GBu4C3hC3TC3jB9HC3PC0MAHcC3CAL4CTrCzLC3PC0VC3uC0XC31C2dC3eAHpC0bC31C0PC31B-ZC3PCyGC3wC32CtBBPDA2ZCvoBkMACOC4CCwWC4CC3OCzfBZlC4JC31C4LC31C3VC4HCwEC4KCuwC4CBPnBRnC4HCwMC4XC2FC4ZBjrC4HC2QBP7CxnCs8C4kC3FA84C4HCvBC4nC0PAMFCwJCzUC3WCu_B6tC4JC4uC0XC41CjhC4xCvJBwNCvfCa3C2aC49BslC4HCx_BDNCzaADdC49C34C1zBzvC24C49CxRC49CG1C2OC3eBPdCs8C5DCwOC5TC4NC5QCs7C48ACoCxXC49C4UCzDBGZCzhC5FC5aCv3C5NCt-CyxC5XCxVC4_C5jACoCz6C5PC1zBP7CucBanC4lACOC5xC4oA5YCvcBQCCvqA-eC3CADlAeFBqJC53B7wC5SC56C2aC6CC28A4NC5_Cx4C58C3aADdC6CCrmC45ANZBQXC55AeFCxXC6CCx9C5eB8DCvfC6CC6TCbVC4hC5eCuSC6LC59Cv3C6CBtqC53Bb3C6YC6gC2FC6JBpQBrSC6OAGRCxPC6MC6hCcACiNBFJC6kCxVC6vC6oC6ECgvC1qC5uCu3C6fCkeC6mBkqBr3C4GC6dCwbC6UC6wC7ACywCxaC5QBFNC6_BM0C7MBfFBGFC7JC67C6IC64C7GBcDCwZC6dCx_AC6C5EC7aBssBMmC7RA7EBcyACOC7cCviC7cCzsCuHC5QCv0A5HBVoC7kBVoC5OC0CC5uBR2C7iBVoCwWC7cC6NC53BF_C7yCR7C75CtiBtjCtkC5eBSFC77C70C7tClkC3HC7oC2QC71CuwC7cC6jC7_CvBC8IC2FC7cA_TC6rC73CvLC8OC1vC7qCoZA90C66A7EClzC77A2oC77CVCC7vC8bC7ZBVoCuUC7lCVNC7-C7oCyGC8QC8JC7tCVgC7nC5uCxBC8XCRAC8fCVyC8aALOAF6CyUC8mC8sCoABp1C53BeGCvfCP6C2aC9BC5AC5eBHaC9AA1lCxRC9BBetC8-C2QBzvC9ICv3C9BCzmC9FCwbC9BC9JA_ZCWWC8oC8wC2fC9VC9QA_ZCWdC8-C6IC9cC6oC9BC6FC7CC5QBevCtgAr9CzICloBO0C8FC8wCzYAJQC5yCuVAr9C9SC5QCyNC9zCyBC94C7dBfSC7fC83B_XC9pC95AMCCvlBCHC6sAE1CybC9xCz4C90BoSC53CyjC96Cx7C-IC3kC5mC5uCyrC-OCzRClqCBNC-MCxlC-ICufC-ICVIC-MCvLC-CBdXC-ACVsC-MC0VAJpC9yA7FARWC9EC92C0bC-nC0XC-uC9LC5eBJUC4JC-uC0dARWC91C5uBJcC-0ARWC-2CztBe6C9ZA7ECzoAEpC-uC4LC-wCX1C53CzwC_DC-qC4YC-uC6VC5QCK0CvuAqNC2TAqNC-rC-5C9NBMwC5EBShCpVC9fC5eC0FCvjC_UCwtAqNC72C_dC2fC_YC5UC_mCh7C_IC6IC_mCxXC_mC5dC_PC5CC_sC_hCn6BtjC3dC-5C24C_yC6oC_mBUOC82A50C0tC_fCSEC_RC8YCsVC9uA7EC00DAAC7NDAICbDDAFC83C07AEpC2ZC0PC2ZC_VDAGC4dDASC4YC2ZC_pC5eC1LDAPCrjDAXC2sBRYC17DAaC4rAG7C0vAIdCC-C2WDAaC0MDAkC42BGQC5-DAaC0VDArC4tBGQC-xC5QBXEC40BGQDAyB8FBaVC1IDAGC4BDAxC4YDArC7mA09C53C11AEpDA_C4fDBBC_cC5QC19DBGDA4DBABGQC9lC99A50C2DDBNCC-DA3B69BG_CvnC5eBiZDBXCwODAmCvwBRgDBEC4jDArC4LDBJBRtC-FBilC48BEDC5MBEtBzgDBEC2fABQC5UDBxC5sC8hC83C2oC_DAtyC0dCKvBJJDAMDBTC-tDB5C_MCKqBMGDBoC24AJpC57DCGC51DB9A6nC2_ADdDCIC9JBy2CpoC-FBYgC9ABGxDCPCckBMdDCKA66C3QACZC9iC8WAJSDAnC3yC5eC3YDCcC9PC2FDCfBpQBB3C53C3gDCkC0vDCnC7uC1yA7EC3nDCsCxxC9BC_jC5QCD8CsuC9DCylC9RC-LDCiCzFDC6DCmC9kC3rDCiC37A5aC39A6NDBuDCiC24CFYC2aDDMDATC83C4IADdDDMCxRDDMCxjC5eC4PDDSDBrCv3DDMC3_DDXCxPDDTDDbBF7DBKC5uBkeCvfDDODDhClWBEXC-FBv3DDmDBtC6oDDcCA_C_2A7EBksDDtC95AHpDDiDBnC53C4zC3DC_SC3TC_gDB8DDrCzFC_5DCeC_7DDxDDrC0bCvvDARCwGB8rDCZA6VA7FDCFC2qC9jDAdDEACvcBanCvqBC7CA2C9ACspDD5CzDBavCucAGdC3CDEgDCJC6sABOCwEAC5Cj6C2FDEnBjwBvnDEVCZhCs8DEqCy_A0oCtJA2OC0hC3eABOC2QDEwCuwDEqCgZDAhDE2BxGACODE5DEpA7JBv0DENA7WC6ACtAAHhCy2BDvB1nDEtCzFAMgDFJCytBDvC5HA8DCuCCs9DFQDCmDFPDCoA7tDEtCzYDFZDFKA4mCs0DEkC6eCpBDFXDCeDFZDCvDFiC3JDFZDExDFkCzTA0FAGPDCwA7hBQ2DFICI2DF0CP_A6dDEVBcGDF0DFsDFZCQGDFiC2QDFtDF8BDvDE8DDyDFyCxlDFrDFRCQgBvmC5tA8DC7LDFWCyIDGPCyRC3lDFyDFOBDvCufDF9BA3DE1C1zBcrDEfDFZDGXDGDCHkC-SDGNDFdBDvC0HDFtB-gBuhDEVC7pDGnDFfCy4B3pDGqDFqDGgDGJCKXDGMA7hC74CudADECzIA-HDFTDG2Cz2AuzDG5CzRA-HDFoDGqDGADG_DF1DG4DFuCqVDFxAOlBdbDEfDHGCz_A-HCkCDGqC-gDHPDHBBxaBv8DGaA8DC8cDHIDHQA1HCuGDBDDEdBzpCtoBirDHWCahDB1DHMCw6DHIC-cDHCChHDHLAQ0Bd6C4mAGKC3vDHyDHJA8pDHuA5gALfCyUBZeCcPC-0Cs-BPhDEkC8_C_DBxcCwdDH7CYRDIAC1DBmXC0mBmXDFMDEdCxdBE3DIJCvYBmXC0yDE2BTZCu4DILDIRAKgCZ6DEVCxvDIPAKgDExAEZAKgDF3DBaDIUCx4DIgDHHDImDGEDIAC1lDIXC2FDIoBPaC_9DHvBe2DIWDIeDIYCQMDHnDHvC93DImC1NDISCwfDEkC9_DIdDGQDIoC0BDH3A8fBULDIzBKxDJHCw2DEVC-NDImCvEBmXBgLDFFAOCC-UDImC13DIoCc_DE9DGbCy0DJADJVDJPCdFDJRANZBgDCvWDI8DItDJPBV8B8JDJLC_rBVvC2TBVvDG8DHMCzOCvjBVvDExBShDJsCIrDJLC_4DJ0C_6BVvDHSDEdC-6DJwAJNCwlApuB3MB5TDGFDHMC_CDJzDJ_CwtBVvCwnC22DJ8CxPDKBDGQDKHBkCC6GDJ8Cz2B-jCzjCa_AXxDA0DGbBVcC3AAXxCyPDKWDJ7DE2C_eDKYCQADEEAXxDJKDJ8C-gDKgC3TAXxCibDEVB2nDKdDKlCwHDKkCy4CtDDJ8Cx_DK0CufDKWCVaDI3DH4C0jDAPC9qDAXCl7CCnDEVC__CjWC-oAGDC-DA8pDIjDGbDAHDLHDHHDLPDIaDEdDAODLRDLCDLKBAYDLFDAVDLDC2iDLPCosDJYA8DDAbDLVC4fDLJCy4CySDLTC4rDLkDIEDLkCwvDKTDE2C1YDLACG8C4JDLkDKoDLuC0VDLkCuUDLdCg8DLfA7hDA2DLwDJIDL-CuiDGiDL8DA-AMvC4tAMvDJtDHvDBFBPjCJWC40CvDDH_DEVDBMDMLDGQDMSDKLDJfAFEDBUADRDEhAHxCjuC4wDMQCz2DMbDKXDMgDKaA8DB4bDC5A5aDFsDMgDLSDE2DBpDCcA5aCyPDMiDMPDEdBX9DMmDH8DMtB_2BygDJEA7WDB3DMZDL_DM8DMBCxsDMkDK4DMwDDBA6FDHtDEkCNYC-0A_hDIEA0JCgRBypDLMA8DDCMACaC0OCytCSqBztDEkDCTACrAZEDF8DNVCqBDHZA7hDCbDNSCokCxoDNZC0fBj3DNXCz2AkXCzcDFYDNcB5gDFbDEdDCrDNhC-iDNkBgRDKEDHvDCyDNxDGmDNpC-kDNvC0MAF8C3vDN-DFaDNeDHMCEDC4JDOADIEDOABmVDEVBN9DOFDCQCwHAJBCkwCRBDN1DH4B5_CsuClICxgClIDMIDH4DDRAFHDLBDCmClIDDWDE2DDYDOcC9yDOjDOBDEkBZrDOVDOdDCeClIDBCC_AA7hDDlAFCDOqDKzDOsBz8DEVDDsDOxDOkDOsCz0DEdDD0DO4DHHDOlDMqDGbDD7DOlDFsDOfBadC2mDOvCzFClIDPFC-KDGLDOCDHvBPMDOpBqDDOeClCBuZA4qDOuDHMCPWDPSDO_DO0Bv0DNAA9OCstDO-DPMCquBp8CvcBlXDEfDOYCylClIDOJCzDAEJCybDPpDPUC--B5TDPYAQ0AEJCz2DPwDOrClCCBgDMCAOlBlvDPoDLbC2zDOlCLWDG1DP9DE_DO-CydDOlCyYC6sBmBDP_B_gDOzDPVBm6DP0A5gBmIDQNCMTDPbB-gA3nDPfDQFDK4DPGDPxB_bB5hDPmC6XDO-DGmDPdCGFDP8DP1DFjDPrDPqC-XDQmDM5AMuAfQC3JDOsA-ZDQXB3oA4WDQLDFzDO-A-CDQXCV4DK9A6VBm1CucAF_DAlAF7CDAB8rDQuANZAfQC4jDRDC0XDRKDOgC1zBnGDRADRKC0PDRKC-4A23AfQC0MDRRC4YDRKDOtDQ3C0VDRYC4fDRaDO1DPtCveAmfBJ_DRZBWmDPBDRVC7hDRkDLQDRMDPHDQLC7pDRBDRsBWmDF-DPmC7xDRrDExDRxBvQDPXDRvC4WDRKDR4DRgDPeDRvC4dDR-DRmBkDCqIC9mDROCwUDRrDIEDRTBFKDPPDQTB9sC4JDRKDSMCuhDHfDQSDQ-CwjDSLDSFDLlDGTDP9DHbDRxCydDRxDQKDR1C0bDRtDRfDSVDQRDRvC4BDSmC8WDR5BpmDQZDQLC8xDSgDSbBfFA3wDSxDH6DSNDSnCuyBzEDQnDQTDIBDR5DQzDRrCEADQ2DPmC9GDTCDTBDR5A8AA1VDSxDRJCuhDR_CuhA8AA4qDBSDP1DIVC0wC9yAE5CesA-jDTFCvLDTYDInAavBFrBPbDTFDIlAavC1TCl9DIwDS-C1lCxiC1aCesBZWDTFC1tDTfC0mDTfCisDKMC3eAEAA0yC0kBYxDT4CnvDPmDI_BShDBOC_6BGQDIMDT1DJGCvjDT_C8WDT-DRECCzDRGAOmC-NDUIC26BGQDRNDRVC-UDUOC2TBGQDITDRODJaDUUCwtDBQBK7BGvDT8C_lDUGCwHDUOC44DT8C_rDUhC2iDUjC4FDTTDQTDJvDUODJyAoVDUJCJADULBq3CvqDUwDHHDUOBoKA1vDQLDJ9DUuDUbDA6BvtA2sDPmDKGDU2DUvDUcBv0DOSDQ-C_JDU9DUACRIDThDPtC_QDUFDRlDVMBUVDTSDU7C_XBGQDKADUWDI9DVCC2YDVYDU-CaUDU7DUgDUxC5SDU2DMVDU7DUmDVjCvuDBQBXeDLtDROBV3DVqC0oDUHDU2BMNA3UDU7C_4DUQDVfC1jDPtC__DU4DV5CpGDT0DRODAHDV9DVTDS1DVtDRVDAODUOC13DUjDJeDQLBhUDVwBSwDWPBfFA4EDUrDQ-DAbDUjDUVCRIBS5DPmBhiDWRDWYBcDC29DT1DLvDWLDV5BOKDWUA9uC1fABNDERC8WCrqDUkDV7Cx_CrqCwdDWsCkODWbCyGDWyCuwDWsChfDUzDBFCEYC57AEUDMcBOcDQLDBMDW8C2aDW-CxzBMmDPIDP9DBUDXDCxRDXFDUXDRVDBcCElDW9C3jDDjDXPC9NDXFDXMC3jDUqDXBCwbDXFDJyDXFDRoA9ODMzDXRDU3DXFDU5BFpDPmDB3DXDDXeA-9BMNA17DXBC5CDXdCv3DXFDR6C8vDXPC24DXxC6oDXzDIvDWADRVDCMDXqDXyDXZBv0DWmDQvDNYDXDCwlDXNDVbDPtDCbDYGDYADCXBApDPmDCjDYMDX5DYBBXRDYDDRHDCrDXDCydDXDDV0DVBDYKDXcA-9DYaDXzBuZA3nDSXA9uDC4DXjDYhDXTBm6DMWBvFCvqDXlDYNBUVDS2DYQDXwDXsDYwBvQA4EDYlDYEDX3DY1DYTDCXC2BDT1DDRDYbDY2A7vDWTDQLDDYDXDDQ6DXjC7PDTLDPmDOoA0PA7XCviAEAADEDUCDRODOwDZSCzjDZXDAuDZADE4A7XDExDZXDIiDZGCvBDZXDZeA7XDR0DPtDD7DZjDE6A7XDIpDZNCx4DZpDEpDZrDX7DYsDPRDZPDZTDZqCoBB7EDQ9A9uDPaDZ1BZwDFAA7XC8LC3eAMgDT3DZ9C8eDZ9C8RDNuDaCC5YDaFDZ3BakCgqCvcBwwCucDZZDaNCU9DMWBw4DaSA7XDaGDZXC8gDULBw_CvqAC5AKgCxRDagDOmDaQDQGAKXBOFDJyDajDZmDaKC2fDajCw0DaqDGZC6sAMgC6IDawC6oDajCJ5DL7A-GDFVDanAKgC0HDa8BiXDX8ALOAMgC24Da1DUHDa3BeKDYWACaDFjBsvDKXDbMDDdDaCC6lA3GBLVDaGAOmBLVCgpC6zCzDAjaCybDbMCufDbODL6DVIADDAjaCz2DbMDGmDbeCF_DaQC68DbVCiODCeDbOB_7DQaA-dB8uCsuDbmDCmDbOCrUDboDN9DMFC4YDbaDakDbZCk1C5gAF7Db5C4fDb7DbPC1zByjDRADb7DR4Db7DarDcFDRqDcABbADStDcDBa8Da5A-dDRwDb7DL4DcKDaxDaQDR2DcODL_DccDKuDbZDG3DccC0HDceCpLDcaC1DCzQDItBl6DMjDbCDSKBYSC5EDcuC21DaWDSRBE3Bl6DIfCzrDZyDayDSZDcwCvEDc3BkQDc5DIlCzlCvYDc9DQmDcyC1lCzrDTBDcwBS4BDbDcaC1tDdDC8WDdJDW5DayC8xAHpDNTDDvCSiBL_DdSCyUDdUC_ZBA6ChrBMmDNPDbCDIBDdbDDNDNsCT_DdSCxVDddDdkBwYBhgDY5APNDIODdjDDUAZEDWtDaCDTVDdwDDbDdyDXaDaQDIcDdjDJyDdpA7vA1iDdSC6IDdpDd9AZEDZgDd6C5CDeDDd3DNlA2FDSPA6VAkXDDLDNaDeKC78CqVDHgDaCC93Dd8DeSDTgDTnDeODT9DeJDdWBgzCJADSIA23A-eDDfDdXDefC6qDaJDcFDUNDd-DeZBuZA21DayDUTDesDenDaVDewCwbDeyDUHDdpBfFA3uDaQCy9DDSDeFDeSC-eDbZBqoDDmDe_DezC8nDewDeIDfFDe4DdyChCDewDeQDABDe-DegBkWDayDU8DdpDa-De5CVmDebDbhDKGDfWDeZDbIDfUDelDdrDUiDfYCNpDaWDVQDdjDZJDfoDTKDWGDbCDKcA5pA-HCviAEVCRsCphDfUCvBDfyCzjDf3DdzDcFBrqACODf3DfxDHsB0CDfUCx4Df3DaGDf5CHSDZ6AMuAlRCx_Df3CuUDgGCXDDaQDK_Df3C13DgOB8IDQEA-dC__Df5Df_DZ4CEHDgWA5gDf3C5gDf5CwWDgUBcLCz7DbZDAOACaDCADFYAtyDZaDcFDWOACrDgpDFmDCCDf0DaQDAbDgoDCtAmkDU_BOTDA8DbCDWcDgvDg3CLVDUdDbYDaCDLvDg2DKXDg4Cy4B1UDg0DFODgwDKzDhHDHDDgmDK4DhHDF8DgrBadDbJAEVDFdAtyDhTDBYDFvDF4DbZDBFDhFDhaCvwDXuDaQDBMDhgCytDhADVHDayDMYDhSDhnDS7DVADS9DeODXQDhmDgqCnpDhcDgIAPNDMlDg-DZ-Dh6BMNAHhDg7A-GDMsDhFDbUDhODcSDbgDgJDXiDiCDhtCy4A3BDhkDhLCQXDgxDh1C8ZDh3ACaC2wDh6DGXAtyDL0DcFDNIDiWDiKDcfDaCDNRDhHDiXDhuBrwDbvDgeDNYDhFDiiCrEDayDNgDhHC13DhFB-gA4EDilDeODCjDhFDiuDhODJmDgdDizDGADiEDidDbuDirDGHDhoDh0C2NDiTAmkCvLAxTC5EDjHDcxDirCx4DjJCviDjJDhPDifCx_DjJDExDjPDc4DaQDOUA0uACoCuUDjVDc-DaQDDRDjJDjbC5rDNGDjeCyUDjJC13DjPDi4DjEDZODjPDTBDjoCNpDadDOwDjcC2FDjuBQzDglDaCDO3ADlC-8C6hC-3BGmDeNDbhDO9Dj5CW8C6YCNcDclDbZDD7DkBDNyDkICrPDjeCzFBV_C5EAOmDdBDNWDjeDK4DkODbNCzrDhBDcTDgeDZ8DkQCFBCylDkVDcLA_gDPhDkcDh7DkjDbXDkZA6VAEZC3JDkVDQIDkVDV6C3eB7VDEfDkfDkeDkXDbnCzDAEZDbjDkRDbsCzzB1hCvcAEZDGADktCxgDktDi-Dk9DQGDklDlBDk7Ck5C6sAEZDN9DdlC2zAF7DdyDkFDkvCt5C4QC-oCmUCp1DlEC37DkCAEpDlWBpfDMWDImDb_DlcDOODQsDgkDi5ADDAn4DaEAI2C_ZAD_CR9BO0DbJAn4DdaDlrC2aDlxDRUAPxDQ4DlpDlyC8tBtBDlKDF6B6HDlqC8DBYeDl7C9NDlxCxRDlxDBRDl7CwbDlxDJyDlxDd_A1fDk9DGODl3DmKBVoDXmDXIAQ0B88CvqDmJCv3DlzCWpDmOC5CDmYC6oDmFDPWDX1Dl1C24DmeDUHDmFDjWDk2C7pDmQDmZC7tDmMDeiAPxDR2Dl3DaGDl3BoKA3ODk9DG3DmyDmsDeLC8SDmpCxVDmLDm6DeTCqvDdtCa_DSKDm5DmfDl_C6yDbBAOlAoVDmIBVoDmzDmFA7vDe7DmpC2fDlxDYaDmgDSpDm3C6IDnVDnADWFDmvDnLDHiDl9DkJDmnCYwDm3DmkBVoDa-DnQBX7DluDdTDnXDnHDADBBmDlKCxJDnhDfpDnpCTeDneDmVDIBBLzC2yDNjDn6DjKDk9DTGDn9DfxCrdDO7DkvDIODn9DgTDoDChODULA_qDf2DAfC8WDn9DALDnxCvLDoQDoCCsaCy5DiTA_qDgDDEbC2FDoQDdRDn_Cx_AEJDT5A0PBF7DoeDk2DIyA0oCRiDFCC0RA42DlKC93AC5DopC8WDovDH1DHkDk9DI_DoyDTBDoyCrgDo1DEmBZBDo4BZBCMBDo1CwMDo3DE6Do9ClFDotDE4Do9DpEDnvDfaA_WDJaDpDDoqCGSDllDpNC2fAF8A3nDj7AJNBijDo1C7TCILDTBDj5DKIBxTDotC5CDpVBlRDkDAJNDo6Dk2C-zC6LDpcDpXBxZDepA_gDU8DpjDpdDpxDpGDk9DKGDpxDpsBS4DpMANZApuC6uCILC6TDpcC6cDkvDfnDpjCwlDpzBZNDiGDp7DfuDpeDKQDpxDWzDk2C_eDqLDqFDqABZNDluDf8DpqDpmDpsDfBDqCDpbDqYC63DqTBy9DqVDpiCILDa-DpxDffDp1C24DqGDqeDS2BidDluDV8DqNDp4DWlDlKDAHCJCDpkA5HAYnDpZDk2DAODq0DTBDq0CXcDk9DguDq7C8JAYnDpnDkvDAbDrBC8PAYnDpADq5C8NAYnDq8DrNBWMDqyC8UDrNDrCDGKBcLDpSDp7DWoDq0C70DrNCSRDnDC3EC5gDq9DrUDnBBtADq_C8qDrDDriCuXDmiDnLDBFDq0C0HDq7C8uDeVC1zBMwC85DrcDroC81DnKDmVDBUDrvDroDQ8DoLDXQC36AGPCxXAJQDFwBoDDk9Dh5DsADKQDsDCLKDdgDrrDe2BjeCwlDsKDPsDkvDXiDsIDsQBjeCYXDrxA_gDXpDsKDsWBhoCJgDleDiVDsVDDbDsXDVsDn3A5gBMwC9wBg3DTBAJPBg3DrEDryDNRAC6AKgC-PDstC_HDk2DinDsxCz4Bg3C_ODsvC-HBg3Cz_Ds0BSJDsMDmVDi0Ds4Ds_Da9DSODlKDNwDs4C-cDs6DcZDs2C-aDtADCeDs4DM_DtJDHUDtRDKzDtTDjjDs2C-mBQJDTICQICRrDhdDkvDOLDICC76DtkDH1BGlDk9DjYBZeDtlDtrBxvDthDryDDRDttDNLBQJDKhDtwDH6DtfDtzDeLBCoDk9DZODtyC_MDtdDSWDlKDOwDt-C4fDtfDLsDsmDkoDO3DttDL4DtfDqaDtwC4rDtfDuMDtdDGhDiyDlmDD7DuLDt_DfSBrwDluC47DJwA01DVyA9ZDsuA_gDZ0DJzAHhC_tDuhDs1DkvDZ8DulDKQApuCUyBv8DtCA5gDDMC5gDusCw0DuuCvwB4SCvcCFfDU1DuoDJ5DbrCiUDknADDAHcDKODu9DugCgwBBGDMWCFtDRABMwC6KAwtCjJDupC1zAHcC4jDvMDMTDvUDt1A23AHcDLoDvPDLjCkZBy9DqIAJPDFHDBGALPDBlALPC5WDvRDlTDviC95BPjDLKBMuDu6DFVDvrDMTBwpDLXDtvDvYDQiDvwDIEDvyDrjDrqAQ0CGcDRADv5Dv4BS5BXRDvJDbRDvwDL4Dv5DJQC6sAsYCybCX8DC0BZBDAZC3eAsYDMfBZBDMvDwODMxDwQDbpDwMCufDwMDK8DULCG_DRACWYDMTDwgDvXAQTDGOAg7DufCwHDwmC3FBQ0Du6Db-DEvA9ZDo4A9ZDq-CzDAsYDogDwvDE6A9ZDrKDwXCyGDwpDwwDu_BxLDvBBBeC7pDw8Dw3DvHCKfDr4DuyDR2DxDDEpDwvCMHDu6DG3DwpCwWDwpC0_DwJC8AA0PDwxDxEDXGBypDmUDxIDE4A9ZCydDwpDSjDwzDczDxSDxYDkuDvRDSZDxkDxLDxFA5nDTtDxiDZuDxeDxlC1xDxUDpiBloC6TBloDs7DvYDHpBKuDsEC63Dx3DtIDu6DdTDaXDYaDaXDxhDwQDnyDx7DkJDaXDa4DvfBA6C6uDx-Dx9DseCKFDxHA6VBA6C61DyPDUHDyKDqmDwzDIOCouA4EDkeBuNBRDDhCDvRDTVDydCxxBKWB5oCHLDyMDIcDylCyPDynDVgDyADkNBuNDblDygDlRDyjDkUDy0DyfDixCdLDuVBBeDonDylBH7DbyDygDb2DwzC93AJBDowDOOAF8C_0A5TDyMDI_DzGDBeDzJCoMDpuAQTDUEDzOC4LDzQC4aDyiDvYC-NDzODOHBwrBSJDj-BBeC-UDzcDb6B5ZCemDu6DJaDzODShDzQDyFDvRDe9DzODcjDzXDy1DzaC0VDzrDzkCGWBgfDSdDv8DJvDzvDz2BUVBW5DznC4BDzxDz9CEADhJDwzDJ9DzODzAAEpDzXCxTD0GC85Dx1C8JBloC_8DyTDvCC_JDvKCwdDvKDVmDu6DVQDvKCydD0YDV_DvJDfuDvKDruD0RDfZD0TBBeC_eD0YDq8D0kDflDwJDqWD0eD0QB6EBg0DrXDssDeCB-fDDbCeDCAWDwdDVvDDSD02DDvCe3DrWDxbDyUDK_AHpD09De4CWoBcbDwJDV8AC6A8mD03DPyB8XDv7DuyDWCD1LDq1D1ECesDdLDwzDWID1TDpdD1aA8ADfsBA5DguD1VC5UD1TDvmDvYDWWD1TDsCD0_Bc9D1BDvCDg9D1hD1oCW8A_-DzgBAiDWiD1nD1NDnBBx-Du6DWoD1uD12D0SDvJDL9D17D0-BkVCHEDbJCMWCvqD1jD12CyKDwJDW7D2HD2BDIGDu6DXCD2MD1GD1OB7aD1QDyUDXKD2RDfjCfSBygDvJDr_D2YDUoD1cDqUD2KC9ND1TDYaD1TDzsDvYDMsD1hD2lCWVDnYDwzDsUD2kD18D0fD2KD01DQOD2fB-fA7vDYyD2uDeID1HD2SDbAD2cDDLD28D2ZD2CBsOD2EDX-D1aD1bD2aA5JD1XDwQDYFD3HD18DfrDuIDvCDCbAmkCXZC2iD3UDpRDiTDsKDggBAzDgiCJQCDBDwJDCrD3XD3dDoWDj2DvRDCyD3XCwdD3XDLeDyMDYnD3oCuwD3qDqOD3MDgDD3eD3WCJyB1DDu6DtjD3XDgTD32B9qD3ZDjYD3qDfxD38B8XC05DwzDDRD3wD3vD4CBN6D3lDvYDOiBLzBxeDhNBokDrWDvJDZOACaBoXCytBosBxhDwdDOwD4VD4PC2iD4cDxZA0tD1rBBeDO3D4fDsrD4OCvwADEDh_Dv8DO9D4lD4XDOQBD1DyMDPDD4nD4mBoXB3oDz5DuyDudD4tDFYBpzDrWD3ZDZ0D4fCx7D4nD1kAQTDkbD4nD5BA0YDxTCvcCPdDGdD4RD4QBNxBHmD4qA5gAGKDFqD5ND4eD4zDEGD5KCtHACrD5VDQBD4zC5lDy8ANZCPzD5MC6KD4lDDDC3eC9BC5gD4fCyPD4nBUjDYdD5nDlFD5CD4uDyvCzDDtfD5pD5xD47CszCJgD5gAJSDFOD4YD54DHmDULDH0D52D5ID5yDYcD5RA6VAGKDFdD6ED5_DxmA23AxTDaED4fDQID5eBm6D57AxTD5UCcwD6MDxyD5KDQ4D4fDi2D41ChOD6VDl8D6dD5yCvaC6sCQ8D5jDAJD4lDlDD50DbxD5bDOQCsxD48D4DD0zDjJC5gAyUD1MDjzBZoD49DMWCRRCucD62Dq1D6-BzYD6zDRjD6-CwWD7AC8ED6mDRqD7ECuwD7AD5mC1zC-uD61B1ADNjD7GBZND67DR2D6-CwdD7MB7uD5KDG3D6-CydD7TCfAD7VCwMD7dD7LB1gCfAD6BDSKD6-DjnD65CfGDp6ADIDczD7pD7kCquDJnD50DSZD7ADjtD7rBN6D3LD7ODHbD72D7xCZAD6zDngD7fC8WD7ZDj1D8ADqoBaGC6wCvQA_eDxAD5hDyBA7iC6aD8KBogDvfAyUDdaDekC5UD8WD19D6mDdiD8WDmzD8YDiFD8aC61BbcDUoD8eCkaD8aC9ND8WCw0D8YDfND5KDd1D8WDqkBa7Dk1D5nDd7D8uD8JD2-D8aC7TD8wC63BaNCkzD8aC0bBxrDzPBGFD5YD50DonDcADLxD0KD9BD8lD5KDzFD8_DzwD9IDQmD8TDI_D1aC8sCquC89D50DUED11C8PCe_BfZD6BC-ND1TDaGD1aDgHD9cC8HCW6D9ZD1wA7LD1yBCSC8ND9kC8WD9gDgPD9WC8UD3BC2iD1aD0lD67DfDC7qDlaD9tDQtD6mDJvD9zD9TDT7D9WC9wBGFCzRBrVBQ7DbJBCaD6QDv9DsrDv9DuiBC6C_CAJPD-CDCmDv9Dw5D7OC_JD-PD63DtSBsTCXoDnDBCaDG-D-QD-YCyvDxGD6VDfuD-WDq1D-kD7BDiTBCaC-aDvjD-DCqsCUUD5KDqWD-kC-PBrjDvQD6ODKwCuVD-rD-RBq7DC9D5nD07D-xD-sD13D2VADDBCaD-BC-BD-JD5fD6mC__D--D-5CquD4LBC6DAHD-kDbUD-SCQaD5KDgnDv9D_RD-ZDnJD-bDguD_QD-_B-gDiMD50Dg1D_WD_dD9hD_ID-qD9GD-kDuOD6ODhED-LD_dDfHD_UCzFD_sD_LDK1D43D6IDL9D-kC-cCGTB9kD_ID_EDNyD-mBzLDhwD_CDhfD_SD_yCXPD6mDhlD-JD-KCEBBcLDTED50DMYEAID_jDjvEAGCxVDanD1UEAUDq4D5nDsHEAUDpdEAUD1dD-GD2pEAaCv3EAUD-MBCZDsUEAgC6oEAUBMND4pEAGC6IEAmDUHEAaDp0EANC5CEAtDUiEAaDrQD5KDibADeBhREAhBhRD1dD3RAMuCXXCvqEAWEA7CU1CeSD-GDYFEBCEAnBhDD-0BC6DYLEBIEAuA9vC_vD7ODYREBOEA0BiQBYsD5KDYYEBUDUoEA1DEcD5nDCyEA5C6KEBgBdKD1eAQ0DwMDu0EAcEBDCvwDh-D6mDOEADqA9vDmzEAvA2rD8MDM8EBnEBvEBpDe0EBYC24EBoEBJC7HCFdEA-D5hDZBEAiEBpDiZD6ODZHECCEB8CsPD6mDZOEBiCw0EBcBy9D67DOwECMEB3Bd4D-GDj4EAoEB3DWMD5KDkAECXECIDWSEBkD5SDkHEBxECdDTzECQEAsEBWECdD0MD5nDZ0AD1BMkC4YADHEBECAWECVC4BECvDq1ECsCkeBDsDuxBG4DBxDb_EC0DTIEC0EApD5uC1JBDEDH6EC9ECuBMkEAwC1rBDEC4WEDFC4fEC9D42EAABEIABPC4dEDMDStEC9EA9DYWBDEC4jEC0C4LEC0DC2EDCABPC4rEDbEDGEC3DBZC6OBDEC0MEDiEDNA3zEBRBGoABPC0VEDpEDVEDHEBXCyyBDEC0bEDwDOOEDWBW6EDmABPECzBM5EDjEBqEDBEDtC6eEC2Dh7EEEDkmDqIBDNEDEED-EDqD55BtwEDQAE_CadDRAEDdED_De6ECfEC6Dl8EEEDL4EC_BNRED7C68EEZEEUDbfEEdEDhBM7EEMBUVA-UCvTC5TEC8EDrEEUBpmDy6EEoBwpEDvEErEElECeEB_BDNED2EDyEEzECpEDfDcNEDOEEUDTREEWBKtCbTC5wApTCwWCm7C-YED0AG7CyUCmZCuUEFGD_6EEvDG3CntC2FEFNDlkDh3AEmDxVAHoDzHD4eBdiC97A0tEDYDArD5pEFbDsrEFbEAjBD-DczEFYD-lEFbEDAD6HEFBDSZEFnEFiBwWD-aED7DHbEFuCylEFhEDPD5gEFWDK4EFhEF1B58BQ7EFVAG7CzYEFbCx7EFbEDeEDtC8xEFnEGDBvCEBLAUaCcaDEfEGCEF8DfiCeSDsZBDUDIBEGIEGQCy4CyEEFIDTGEGWDCmEFhD7NEGGDGAEGEEGXDh9EEBEGUCxlEGiEGdEFwD_ZED7DyrEGoDCeEF2EByEF4A1ZCzFEGuDKzEGeEByDRGBDdEF6EGKEGpEGRBBGDdtBDdEGBEG8EGvB51BSeEEPAJUD6QEFjEGXDwcED7DI_EFnDiuEFhBuZDY4EHNCybEFpEHLEEtD_0EFBC-NEFuEFvDz3D75EHZEDRC-UEHcEHLDr9EHNC7EA3zC6TA3zDx4BDUDe9ADlEHoC6hEE4BfZEEIAMFC7TEELDyYEHxBrYEHzDUtDcGDyDEHqCo_EHNDqoA3zEH9D4vBZVDzZBDUDpwEH-C63EH4DySEHzDp2EIJEH3DCXA-lEEvDVKDcGDqkBOJDnqED7DqDEILC2zEHuDCXDWaEFID-jBV_DBWA3GBZ6DzYD8MAEmDKjEIiD_9EIqDyLEIZC-gEIsDlHDiRDoXEG5A1zDz0CRGDzIBVLDzyEIHC7ZEHvC8PBMkD7HEITC8qEI9D9sBMkEGfBD3DaEDw0Dh7EJJDacED7DqzEIPCwHEJLD90EJNCwEEJJDruEJFDk8EFIDrABMkDq8EI_D0sEEvDrGEJdEI-DM3BJBDrXAJWCwbCeXDa2D_MEJlAJ1DatBkJCvfD9aD6yEF_D16D3JC5SEJwD4KEJrD_2EFWD-lEJ6EAdEJNCzYEJ6DsrEJ6BoKADED4iEEQDhfEKACylEJ6EFqED7DhlEKIDCmEKAEDIEDfDMYEKODCeEKAEF3EKMCz2EKUDKzEKADxNEFIDh5AoaDEZAdWC2kD1qEKMCxlEJ6Cx7EKKC1HEKMC-gEKnEKJA1KEImEHzDM7EKtEKPEKvD_HEEvDiVEKgCxxEKcEFHEDJBD_EJ_A1KDbUEKCA2rEKFBEJD6QEJ8EKuCvNBtwEFrEDRDinELHEK0CKKBrYEGyDNgELCELPCvwDV1EEvDi0ELUEKVEKvBK7BXmELYDGAELaEKbEK1D6UED7DN3ELhD4eEK7D7mELlEKsA1KDiuEKWD6gELlCzFEKpELVD6lELYDK4EKQELIDGuD0FEK9DjYEK5D0JEL-DzDEK9DDRAGJC6KEMECUrED7DDYEMGBAGC5zD6xEJ3EF_ECLAJQDNiC5SEMRDsLEMIDdoDwTDsjDt6DzSEGMDj4EMUDsWDADDYPEFID4sAuzDMMCudDNNBhvEC5EFBDPDEMkDGQCugCseCW3EEvD45EMsDHQB0WDPzEMIDK4EMzDHBDoWBumEMxC9wCg_EM6CHYEEoA0xDHOEM_D-RCgEDuUEDmCjMD5pEMsDHrDoWBvzENCD5aAHbCaYDStAEhDdeDNOENJDEuCvuEA6DJ5DW_A0tEG5CjjDu0ApuDEoDugENdA2FENfDamENiDutEBKDtBENYC_lBg7DKJEIEBypEInCj4ENhENvENcCoyENYC_xENrENkECJENQDJ3C6-DJwDCXBB9ENCDFjB-qEMtEOGDwjBEZDbRDKYBdQDKdC15BNYEEICkWD5pEOIDKsEIyENPED0CkcDvLA3zDLqEEkDuwENJC68BzvD04DNjEOhDvzEMpBEIAMBCxlAJpEMSDC5EHDB0qEOmBFdDmPBxODqMBQJDsSEDCCqKC55EO0C6hDtdEI6EOKDx0BvsC6YDtdEJSEOECzYAC5D3VDQBEPFCI2BDsEF4AoaDkxCIWDkeCJ3DrWD1yADHDR2AOmD30EPHEPQCJTENCDG3EPVEMlEPcD5zEDJClZEPNEMvCtKEPIEItEPaDk_EPYD4eEPlCY1ENfEFmEPlDlBD4JDgcEFVA5CDcHCOzDzkD8RBpnEORDSfAltDOHEMgDp6EPTD8-EO_D0KDADEISEOYDHpCi1Db6CoAD_NBEyDloC-GD1UEQOD42EPLDyHEQODpdEQODwyEPgDdiEQUDmZA7iEKDDXnEOYDTGAEuEPGEOjEQOD-TBGoA6WDmXD8IDmfBaGBuZDHeENJDd1EQaEQqCsUD76EQmDd7EQwDmmBb7EF-EDYAFHDnaBapEQxD4gA2FELEDOcEQoCgPEQ3EM1DSHEHAAFHDmkEQ9ERFDVUEFAEOnDeXEQWEQbEPjBZGEPSAFEDlwA7iCwlEQUDuBENCDUEEQhDKQEQUD3xEO2DUNERREQ-DuHEQ6DUTEQODnWBbjCNJENJDUZERpERSDnBDYkERtDnUEQcERwC1pD0mBFdD92EReERqBaUDxsEROER5DmdERrERMDkLEOYDppEReDnoEQ4BpfEQ6DU8ERaER2Dr3DJfCvAERXERGDUoEQUD3QESLCwEBW8DM1ESZEN4ENCDVQESbD3pCk4B5TENfDfuESbCydESbER3ESQCoiCucESnDfxCkyBkwENJDqWESsD3vEShEJxESjDgDESuDoPES0EMOESjDWvDo9EFFDo9DolEPgD1DBV_D-XDUiETEBakBWFENCDV8ETHDapCqhCFKERVDWCETHDavETOBbLETQCxPETSCv3ETHDieEO2D1gETHDa-ETaEO8BEqDWWETeETZCqODz4ER4CvKEJnA9JDaiETmCfTEToACaEIvCieDbsCiMEHGEORDWoDbVEQCET4DN0ENJD_2BKOCGQDbyCE1ChZET8D0BEO5DcCEO7D8xEO2DBFBYSETFC2iEULD3YENfDBMEUODaGEUOEJMENCDBUEUODc8CesEODEOYDXQEUYDdCCquEOXEPgDh5EUOC0HEUUEPCEUcC1RETUCs8EUUEPsENJDXiEUmEUfD9_EUiEAsCYLCvfB2cDtaEUiEAyCf9EU2DoWCGTEUWEB6BbzEU8EUyEO2DNRCa_CKcD4eEVGEPJCblEPLDinEVJDsrEVJEJ9ENCDNgEVOCylEVJEKLEVSCz2EVUDCmEVOEKXEVSDGAEVJDFsEVQDhVENJDN3EVgEVVApTDeGEOYDYnCqKDVSDCeEVWBadELLBFdEBtEVsDO_EVOCaAENzDtjEV0EVhCnVBpmA4qEVMCzYEVmEVbCncB2lENJDObEViEWCDg5BKkEVxAHuC3JEWHEVuCnnDnJEORD4UEWODKzEVcEGxEWFEVZApTDbUEVOD_kENCD4kEVJCufEVvBwmEWLADICxlEWgEVnEOPCsVEWSC-gEWnEWID_zEHHADICzFEWtEWPEOWEJlBnjD5pEWiEW0Cy4EEuEOYDkbEW5EWVEWDDgVEFVBDEDEfEV2EWoEL6EHgAE_BDNEXFEWQEW6CpWEDmEJ6C5gCHdEFFCHRCraEXQENZC6LA3MEIWEWpBbmEEoCtcDbyEUqEXgCqnEXdED0EIoDkxEXhEIkD-gCRBEF4BC1D5pETkDb0CrZD96EXeDvoAwtBTsDLyEIyA8BEG5BEJDYuCaaCvfCaGEXWEXzAnAAz6A0CAADAADAAdAOmAAeACPAAZAAoAAwAAxAB8ACqACaAAEAAEAAHAAgAAsAA1AB8AAlAAyABBACUAATAAUA2pAHhACUAACAACC6BA6AAApEYSBGwBEaAC4AC6EYEEYGAFHEYJACAEYLEYNEYPACYEYREYTEYVEYXAADEYZEYbAABEYdEYfAABEYhEYjCtUEYmAAEEYoAfREYDA0cEYFEYHAAJEYvAABEYxEYOAADEYQAAOEYSEYUEYWEYYEYaEY_EY8EYeA0OEZACs8AEhABREZDEYoAs3EZHA1pEZJAMBAAGAFCEZMEZOEYzACnEZSEY2EZVEY5EZXEYcEZaA1DEZcCtyEZgBDDCutAFBEZjA1SEZJAAREZpEYMEZPEZREZTEY3EZWEY7EY9EZbAABEYiEUrAMvEZ3BGPBcOEYqA2oEZ9EZnEYIEYKEaAEZrACrEaDEZvEY6EZYEaHEZ0EaJEZBCwNEaNBFUCvAEZ6EYrEZIEYGAAPEZ_EYyEZQEY0EZtEZUEY4EabEZyEY-EZ1A5pACoEaiBGoCvKEalEaREYtAALEZnEapEaVEarEaCEZuEawEZxEZZEazEafCtKCy3Ea3BGfDwtEaQEYsAAdAAREa-EaqEaBEatEaZEbEEaGEZzA1eEa0C03EbLBF2B9DEbOEanAAdAANEbTEaXEY1EavEaFEacEbZAuUEa0DaDEY_EYnEZ4BcyEbgEZkEYGAANEaTEbjEbAEbUEZsEbWEboEayEaIEaKC7MEbdAS7CMSAIZEZ7A3REZlAAJEZnEb3EYwEaWEasEb6EbDEb8EbGEb-EagC7cEcBBFuBR2EbyEZ8EYGEbRAYpEcJEb2EbkEcNEaYEcPEZwEbYEbHEb_DBVEbuEZEEZ4BF_EcYEcGEYGAALEcfEbCEbnEcjEbpEclEagDEqEcVBG4AWIEa6EbPEa9EZoEb4EblEauEaEEczEb9EaeEcmDFtEc4BKtADeAcWEcFACcEaSAEpEcwEbVEciEaxEcREdFEagDImEdIBEIEA5Ec7EbhEc9EcKEZNEcMEcxEdCEdTEadEbaEbIDZ_ADEEdYEXKBzbEcsEdNEYtEdQEcOEcyEdjEbqEYgEdmDooEcoBGwClzEdsACEEZlEceEc_EcgEbmEdiEbFEdkEbrEd1DqLEdpBx6EcEEamEbzEYHEaTEZLEd-EdhEaaEeCEdzEZYEcmDq0EeHBG5EdbEeLEcIBE3EdvEchEdxEeSEc1DwuEYgEbvBGPBHCEd6AB8EYtEeNEZnEcbEa_EcLEbBEdREefEckEcSCs8D6-EeXBHKAoXEd7EYGAAQEZnAAKEedEeAEeREeyA5XEa0CxyEe2As3Au1EeLEe7ADdEeNEe-EdBEfAEc0A7bEfDCzSEe2AtXAv1Ee5AAdAAKEaTEe9EePEewEeBEfBA4wEbbA7zEe2Ay3A5wEZJEfYAdUEd9EeuEb5EeeEfdEfPEfCEeFC2ZEe2AzXEfkEYGEfaEfpEdAEb7EdDEdUEffEd1C3KAJtEe2Au0EfVEeoEfXEfoEdfEevEdwEfsEdEEf7EcmC4CEe2AmJEgBEflEfLEfbEgHEfOEgJA5GEa0C5TEe2Av0AjdEfWEfJAAOEfMEf4EdyA8kEgWEf8DFZEe2ArgEgPEe6EeqA5pEgfEdSEegEfQEf8DHGEeXBT-Ee4EgCALUEZnEgeEgSEfrEgUEf6EgjEcmEdXEekEajB_XEg0EZlEfmAAOEgEEZqEd_EfNEbXEftEgKEagDKREgyEfGEgoAAdEg4Ef2EhJEggEguEfuEdGDKWEgyEfUEgbEgCEhGA3GEgsEexEhMEg9EagDLPEgyEfjEbPEZmEgrEg5Ee_EhLEgVA5aEfDDMgEgyEfyEbPAAQEhiEgIEg8EhxEgkAZEEgyEgAEheEZJEfJAMBEh4Eg7EadEhNCtKClIEgyEgOEiAEgpEccEhhEhtEhKEcQEiGEhlC4mDRKEgyEgaEfzEYHEf1EgFEfqEhuEiSEZzEiHDT6EgyEgnEiMEiaEhHEdgEfcEiFEigEiUDWPEeXBJcEhDEYtEebEg2EiPEhVEeQEhvEh6Ef-EeFDXFEiuAsZEiZEfJEb1EhsEi1EipEi3EiTEh7EdGDbMEiuEhREilEizEjAEhUEicEf3EgtEfeEisDfvEdoEhAEa4CK0EiwEbiEg3EiEEjEEirEjGEagDhFEiuEhpEbhEhrEjMEjbEiQEhXEjSEjfEe0Ea2EjWBGfBrhEjZEi_EjcEifEgiEjrEXgACbEiuEh_EiZEjMEjzEf5EjFEi5EcmDn9EiuEiLEi-EaTEe8Ej9EghEgvEjHBuNEiuEiYEhqEe8EfZEkIEhYEihA5pBAzEiuEikEj7EkHEjoEjREhkEj2D6uEd3EZ4BWHEjZEebEfmEdeEhIEi2Ej0EkKEjgEJ6EeXBWOEjxEaTEkSEjqEkAEjgEPIEktEjKEkZAdUEkxEkdEkzCs8ESbEktEhdEk4EjNEk6EhwEk8CsuEVJEktAk0AeHEfWAAIEZnEfJEibEknEjDEkpA-iEeUEjgEbKEjuBF2BhiAzZA8jEZJElMEfKEk5EkbEhjEgVAw1EfgAG1EktEgAElKEgCEldEgdElDEg8EljEgkBDvEktEgOEloElcElNEgqEjOElQEgTEjdEgiEluEdGEgxElXEcCBXEElaEbPEldEizEl3EioEl5ElSA8wEbbBmXEktEgnElzEYGEmEEhFEinEgGEg6El6A-xEZfEfvBVvEeXBL6EmCEbhEldEmGEmUEieEj-EirEl8EjgEhbEl_BFuBXaEmdEeLEmfEmTEidEiREmjEl7EmYEgLDLkEmbEhREmPAAdEmEEebEmgEmvEjpEhkEmlCtKEhzEmoEc5BiZEmrEcZEm5ElNElsEiTEnACsxEh9EnDEdJB4bEnGEctEnIA5HEgREjCEmIEmxEmXElUEiIAr9EmbApvEm4ElqEgqEaUEnXEmVEmJA8JEa0DRxEmbElnElbEmQEkRElgEh5EnLEmzEdWAavEmbElyEnsEnUEizEnjEjPEhWEkcEliEnyDVkBGQEmbAv0EngEniEfmEn6El4EnlEnZElTEgXEi7EnPEdZCNYEnSEdtEnUElCEnvEiqEmyEnbCsxAtyEeXBNFEoREgcEkQElfEnkEmiEkJEoLEd1DwpEobAn5Em4ElOEnKEmkEn_DzBAKgEobEm3En3ElOEmuEjQElhEltEotD0KAUbEobEfUEm4EfmEiCEiyEoGEkmEmHEoJEojEmKEeFD1TEobElJEn3EoGElPEpDEoiEkTEnnEd1D3XEobEnfEpLEorEoXEfDD4nEobEnrEbPEoGEpAEpXEnaEa0Ee1EoOEXKCEDEodEgCEklEg3El1AYpEpgEokEl9ALPEobEoDEpLEcdA5pEfZEo0En8Eo2EnxEoYEBuEf-EpkADrEmOEpzEiOEoUEohEmwEpFEpREdGEFbEeXBkMEpnEgQA0PEptEpGEdGEksEp-BzvEooEqBEjlEklEqPEqHEagEMGEqKEoxEh2El2EqZEnMEMmEkgBGPBkeEqMEYtEmSEi0En7EkoEoKEqQEhOENpEqKEpKEbPEm8Eo1EnwEosEp7EOMEqkEajBksEqnAAdEh3EoVEmWEpuEk0EkWEqTB6tEq9Eo_Ep2EqqEoIEpPEjSEqiEReEqKEn2EhqEpNEmhEqFEpQEqiEk-ErFEpyEbPEqDEqrElREqtEqaCtKElHErFArgAW7EoeEleAAMEqPA-_EpZEn0Ep-C5RAx2EqfEleEhrEroErAEmJErqEgwBl6EeHBPjAGQErlEpoEZnAAMEnuEqEEm-EgJEr2Eg-EfhErtBPrErvEbhEfmEr_EfnErKEpOErVEfeEsEEqvAx0Er5DEuEsJEeLEsLErpA1lEfDC3EEsVAgiEr8EqNEsMEoHEsPEsCEf6EsSC4mC31EsVAlSEsgEf0EgqErzEsBEn9EsmEsbEeFC49EsVAu0EssEq-EofEiDEr0EqtEsnDC5EsbEsHAmJEs4ErTEm9EsxEiGEs-DD8Ej4EsHAmlEs4EfJEsMEq0Ep4Eq2BAdEszEdGEglEsHErkAsdEnHEsiEhFEsaEllEd1Eg_EcpBHgEYpAn9ErwEsvErdEnYEpFEtIDNxEr5Bb3EsXEnHErIABNEtdEq4EiJErtBQ2EtuEnTEtwEsiEpCErUEslEtHEtUEhmEiWEt1AtXEs4EtbEtyEfgEZfEt1EsfEtZEnTEtbEp3EqsEtpEt_EoAEllEt1EsrEuLEoSEryErJEsjEt8EtGEigEtIDXDEtsEs3EuWErmEmFEuGEolA7XEtsEtCEuiEgCElrEs8EuQEteEjHBLVEtsEtMEuqEiBEpqEsOEubEp5EudEuRDOFEaMEt1EtYBAcEZJEhgEtwEn5Et7EtFEu5EtTEuvEhODdpEr5BFvEt3EuXEtcEutEkTEtIDf3EvMAjbEs4EtQEuPEvSEu7Dh6EvMEfGEs4EqXEjnEswEvHBANEvJEjsEtKEthBH2BSFEvOEgcEulEjHEr4ErtBdUEvrEg1EtEEq1EoWEvkEp7EkCEvwEuVEvAEepErnEvtElVA0YEvMEuhEv8EeMEleEvCEnWEtnEpEEvaEvlCtgEpwEvwEupEwEEkkEu2EvEEv_C5SEAUEvMEuzEwREofEhgEuaEvGEtSEv3EnoEC0EvMEu_EkPADdEwVCsuEqSEvoBIFEemEtkEjkEvhEwJErMEhMEtqEriEwqBHBEe3BCCEmDEofEuFEvREsRBQJElkEq6EwrEveAYuElLEprEtPEsaEj4ElvEejEw1AUaAF6EuDExDElpEr-ErJEvYEreEuQExIEg-EmMErtBpMAcdA5mEl0EnVEiOEtmErLEsQEwyEw-Ef8Et0ExLBHJBTZExbEw5ABNEuZEvFEv1ErBBDIEp7DUOEr5BHvExqEmeEprExTEtoEvaExWEk0EuxExZEupExcEntEsNEx5EwKEw9Ex8Ek9A-HEx0EuzEyBEnUEyEEwxEsDExkEtVEoaExZEtYEyMElqExHEq4DkVEr5EgzEw4Ex3EogEwwExiEyQEyHDf9EsUErtEhCEydEfIEw6EyYEfDDyuEybExCEyMEsLEsAEygEt9Eu6EyjEkVAFAEybExOEywEr-EyrEgkEwBEymEuKEyMEozEiOEyOEyhEsyEy2D-kEybEuVEy7EyDEuOExUEx7ExyEwXEymEuhEzMEwcExuEtREv2BCNEwhA3zEybEyAEpdEqgEw8ExjEzIEqJEymEyLErwEv0EzYExwBC1EysBZ6EybEyVEzfEyfExhEy0EtTEy2CWMEr5EivEyoEnHEzoEvZEyGEq4EwpBDcAD_EvWExPEu1EtxEzhEyiEyZErEExnBHuBVPEx2EeLEw7EviEwfEzaEpSArFEz3Ey6ErwEzFEzzBCeEysAltEz3EzBErSEwvEzyEucEz0EzREy4ErtEjwEz5EnTE0YE0iE0aEf8Ew0E0ABrqE0NEtvEy9EvuEuIE0KBG4AD_EzeEjkEz7EzPEz9EoMEvnE0vAmlAwUEfWEsZE0GEf6BDfEfRBWmEz3AwTAYwE1DExREecE1FEiGE1HEr3E0_BDDAF7A0yAw5EeLEcbEyxE1PE0QEzZBEkEgXEs1ErtEkuAx4Ez6EyyE0hEvjBE2Ea0EcUE1iEfGE1CEr9EsNEwdExvEmJE1SEcmC9OEuTE02BKtDlPAluEnTE07Ex6EfeE10EjgC-IEr5BsnE1YE1lEu3EweE1eE2ADHxARWE2DAlSE1uEqNEetEyzE0rE1pEf8C9BE2DAu0E2PEYtEldExgEskE2TE1fExJExABHBCCDE2FEuMEqPE2KDHjE2hExMEmBE1kEnTEcbAFWEy8E1QEigE2nC3DAXxE2DE1LEn3EcbE2cEu4E0RE2fEdGEnCE14BEIBXTE17EuXE2bEbSE2xBGAEpZEnOE3AAE_AwtAxUE1MEgCEsME2RE1nE28E2zDOlEr5BXhE2kEoSEt6E3GE1dExwE2zEnpErtEnFE2sE3EE1mE2dE1oE29Ec2EunE3hAgiE2ZEYHEmREzOE1-EhME2zDa_E3XE2OE3PEZlAAIE2mBEDE0bExKE0ABX9E3ZEfWE2vE2HE1yEqtE3fDb7E3XAvVEn3ALUE36Eo4DcwE3XE1BE33EqoE3wEyFE3yE37EpHE3KE3-E23EbPE2uEmRE4MEv4EyJErtEocE3jEfWE4cE4eEpZEyTE3LCUSE3OE24E3lE27E2JE4WEcmDjJEr5BYnE4AEg1EldE3SE3mE3UE4wEk0EvvE4pAHbAyVE4REimA3GE3cE2SE3nE3zDlxE4zE3sE5BEwSE0FE3dE1zE47CtdBg3E4zE32E4KEs6E19E4UEgJE2zEpIE4hE2YE5LEkaE5OE4FE5QEwNE01E0AEpmE4jEg1EofEZ-E3HBF6Eo4EFnE4zE4QE5VE5NE5FE46E5tEMsE4zE4aEwuEzxE45E4vE4NEljErtEqLE5nEd8BEgEerE4mE0tApTEr5BZlAvXExrE1EE5gEpFBGZE1IE13E0ABZrE6KEyeEpME36Ey4Ed1E1rE4-EqmBIOExrE4CE26E2IE3eA1KEpZElwE5_E5KA5RExdE6gE4EE6OE6jEgwE4gE6bE32E6oEyCE6fE5EE3TE4vE6YEtVE4YE1VErGE6dEyeE3RE6XEtzEndE5_AvVE6yEnUE3bE1cE5zE63Ep7E3gE6bE4QE7FEmEE4dE5rBIREa0DZXE6IE1LE7PEaTE3vE4DEzpE5PE64EhODajEeHDEWAV3E7YBEgE7AE38E2pAS7DEeE7jE6eEmEEzXEz8E4VE7eC4mE4HEp-DElAHiE7kE4LE7SBHUEbbE49BJTEsWE69EmsExtE7mE4XE1UBJLCF0E6UE8AA0uE7ZE8CEySE6RBDDABOE6xE7sE61E57E6iE7xEj3E7oATdC6AE8HEnHE7aAOmE8SE4uE8UExyE5IE70Ct5E8aE18E2wE6NEkTE6PEgwE5SE8jE7OEzwEt6E8LEhmDtfE7hB8DE8lEoSE1bAAPE8BE75E8qE11E5bE4pBbvE72E8vEa-EerE8KE87E6tEtVEy_E8_EttE7_E2GE74E8oE1_E9HEcTAe3E7hEt2E9ME18E8xCtdEwOE9KE5AE7FEfmE4cE86E9PE7wEzRA9vE9UE6nE4bEs6E7tE9YC4JEwiE70B8uE82E4kE5fE7JE8gEfDEzkE9KE5dE9dErJE44E8fE7dEp7EJJE9UE7EEbPE6qE7cE5hE8VEqjE9UE8uEjkE3FE7IE62E9zEf8Ek1E9tE7XEhqE8cE7uE08E9iEgXETHE7hEvNE9WE3EE9qDbSE8EBI8EcXE-bE4BE9pE9GE-FE1WE-fBI1EcrE-iEvzE-dEUOE-ZE9cE9nE7lE-lEq4E0uE8OEvxBOIEwEEmfE2mA3ME6QE8XBItB9sAt4E-5E9FE9hE5ZE-8EgkErsE8_EdrE-4EmDE-7EwMC0IE--BKtAFPAqpBn7ExdE4lE87E_GEhaA-9E-ZE1BE_UEyCE9fE7bE7vE_FE_OEgME70CmAE_BExrE5qE_EE1GE_YEhOE1hE8_EwsAtYExrErcE-ME1zE_sCtdE7CE_vAxUE_dEoTE_NEq4E2WE70BeGE_nEyeEc9E0qE5GE_2E2oE7hBHaFACE8IE4CEcvE_XE_OEtrFAAE3sE_7EldFAOE_qE1RFAHDO-FAJE2OFAUEZnEc9E1xE-DE6OFAZE7MBJTEx1E_LE06E0gE8TE_1E_OEeWFAAE_TEwREqpFAgE_hE_rE_ODsIFAJE_cEwEFAFE3UFAZDssEovFAAAwTE_7EzWE_9EnoE8zE70EycE_xE-JE4tE6hFArEp7EomFBGE_6EwRE-TFBDEeFDaXE7hBULFALEnHAFWFBTEkLFA-E8_BfOFBYEnTE4CFAyE-VE_iE7LDzQFBWFATFAwFBbEcTBloFBWFAcFAwE4TEyPFA0ExyE8-BJTBUmFBgEoSE_fE9OE9yFBMEbsE0JFB2FAvE-xFBaFAPEq4EpaFBGFA4FCCE5XFByFAYE_OEpjFBeFBAFBwA0PFApE97E4FFAZFB1E8OEz4FBIEeLE_zFAqFCVFAQDv9E7hBVIFB4E9wFCSEjBFB8FCeEq4E91BJTE0MFAnEeaE7aEjAFBjE3xFBlEgXDcGFChAyVE_7Ej8FCEE1qEzcE70BVcFCjEgCE_fE-UFCyFBzEfDEz_FCYFBvEc8FCTFBLFCoE1IE0lE8_E0wFCtFBZFAVFBrEPkFB_FCYFCBEdcE9gFCnFAiFA1EQOFChE_cEiZEldEvQFAXE2yEzcE6uE8NBJLCLZAt4FDhE9oE-7ElFCyHE7hEkiBOIFDsE6DFCmE_0FCVFDvEdHE70E1jAIhExrFA6E2JFDmEl9E6vBJTBK_FDrE_oFDKE6rE8pFEBEjgE2_FEEFC3FD0FCDFDkBNGE3JE-oASWAEUFATFDhFDuE7BE5kE8OElZFDzE6eFDCE5YE_rFDvFAkFEdE2YAVCE8IFB6EpBFEaEgXDU2FDxE_TFD0E2uFErE_XFDvEufFD7FDgE_yEwTFEzFESBN4FB0E66BJLB36FEGEyeE4CFEhFCLFDlFD5EyaE70EmcFEfEsKE7ZExSFEsEolBZBE7hEmqFFMEsYFFPFE0E99AYnFFTE1tFEoE2GFD_E3eFELE5RFBdBJTE3iFD9FFNFD1FB7FD3FAiFDvFBOE8_EnRFFVE9NE35FFYEysEkMFFKFAcEiZE6WFFzE6ZFBtFFKFEnFF4FDaFFqFEKFE1FCXBJLBt_FFCE1ZE9oFBKFEJE1_FFhDf9FDWFGFFE4EbhE1aE_DFDbFGCFCFE9JFFkFBAEiZFGTE56FCUFFrEp7FCOBJTE4iFFmFFWEsNFCcFGeFGWE1qE9TE70BYgFGHE2GFGnFDLFGfEfRE9aFGiFFcFGbEofFGwFGLE3yFGNAy9FEVAUaAHYFEPEzwFC5FE8FDzE99FC8E8_BjmFGuE2tFGJEqOFF6EqRE6jFGsFF3EqzFFQFECFDOFGiFF-E-SFHUErDFHWE8OE5mFGkFBZFCKEzGFAYFEkE0cFGsFGREeaFE7FGVFGMFE1FDeFGsFGaFCCE7RFHEBOAEbsE0UE70E6AFHfFBhEppFD2FCdFGyEtfE5-E8_E6JBQpExrExGE87AWZE-9E7hE6TFICFFDE2bE2mFIGE_HFEcBJLE6cARaE8IE-CFAzE1RFIOEl9E78E8OBv3AtCEn3E7aFFfE1zFIYE9SFG-E7pEq8FIKE8IFIgE4FFIiE_3FIQBI8E68FITE8bFINE5tE__FIAAqpAKsExEFD1Ec9FIVFBkE1GFIrEnNFIkATdBPMFIdExrFI6FIyFEbE_QBEIAGJAwTFI3ExQAEpE1OFCxFEiFIXEo4FElBDMDohAG2FJMExdFAEFGAFH8E8pFI-DfRFJIAE_DPnAPzFJYEyCFJaE8JE-yFHyBOOE4nFDoBFUDPuFJXFIeFFOEdPFIFE5tFFJE4pDP2FJvFJEFJbFGoE1_FJeDl3EeHDP-FJjEn3EuNFH7FJ7E3yFJeFAtFJ2BxGFJDFBJExsFGdFGxFJdEo4FFtBDcDQMFKBE-SFJPFHpFGBFJ8Eo4DyIFJ_E8kFInFDSE8nFHqFKGFJ0FF1FKJE1BFJkE3uFJPFFFFHiE2yFJeDzOFKdFJLFKCFGKFAhFKQE99FF8FJ2EtjFIwEuMFJ6FKPFKaFB0FGrFK4AxUFKoE_fFI7FDDFJSFGXEp9FK4E1tFKoEukFJzE99FLAFKTBcGFKLEeLFIpE6OFJeEzJEp-DRIFJ4EbhEhgFEqFBxFKsBPsE9jFLJFLRE2OFLDFJxFBCFLOEzbFLjBJbBFNFLTEnHEcbFLVFK1E90Eo6FLZEbNFKfFBhFBSFLpFBUFHHFLRFKnE4KFFyFJpFLXEIqFJ_EbxFL3E3kE_gFI8FLHEnoAkXFJsBJ8E-aFK6EvPFJGFC7FLrFJVE-hFMQFCkFERFKiE5ZFLXFDGFMVFLLFL_FAeFKhFKZFKjE0IFHcFMVAyVFKoFI6FK8FG6FMbFKbFHtFJ2E-3FMXEgCFAfFDjFMaFI9E59FItFMOFLlFMgFJyFMBFJ0FH_FKTE_KAIlE9CFKEFK9FKGE-FCugFMNBJkEd5BScFHCFIMFIFFNIElWFMwFKnE94E5yFMjFMbFNIEfSFLZE_mFNNFGSEyqFNQExyE_uFKTE_wASBFHCFM1FNXFI9E-FE6aFNjFLCFNVFLxFJ8FNZE_4FNjFLLE9dFINFNIFI0FNjFMoE7FE60EyDFN2FBNEhxFLZExaFNdFCuE1OFNvFNHFCFE6lFJ2ExpFODFKgFNWFJcFNwFCFFE_FJtFAmFNDEbhFLFFJRFKtFNIExmFNjFI2E7FE8wFNgEnoEuBFOKFNUE-BE9EFFoFKYFOPFOHFEtEoBFOBFJLE7FE25FMrFK0FOQE0-FMUFJtFBHFNlFKMFLNFMBE-FE7VFLZEynFOVFOEFNFFMsFNpEyZEx-FJ2FBXFOMFH5FEIFOyFOqFH-FJABG4AEAFN6E0fEp1FMIFLGFOZFE-FPPBKtBqRFJXFOvFJxFO6FM2FIXE-FEvUFO-FLlFPdFD1FOGFNYFCFE4oFKTFB3FPJFB5FFXFO7FGgEjtFPHFOdFHZFOgE-OFIaFJVBJMAtCFN7FHhE0ZBScE7LFNyBJbBJUFP8FPTFJQFFGBR3EgXE8iFJ2FCZFO4FGIFOnFN-EbsEylFQMFNtEwlE1bEwUFP3E89FLQBJbFCsFPAFBZEw6FOmFMZFNoFPhFLIFJgBKGFPSE55EpMFPLFIWFPXFGqFM5BJkFC-FPuE4BEwbFQREgwFG0FQcFPlFQWEu2E_pFPgFQtEf8FCqFQcE2YAVjFQfErxFP-E2eBS-FMTFQmAg7FP1E55E6fFQ1EjHFGPFJtBV3FQFFRNFNnFOpFPpE77FQvAUaAg7FOuEwlE4CFLdFRPEjgE-1FJVFDyAFLE_CErxFNPFMBFAQFNSFKTFD8AHXE6LFPwFQ9BTzFGqFPZBEIBKOFLLFRnFRGE5GBHhEhyEtAFJ2BhUAtCFRnFN8FPoFI9FRrFOJFRtE3sAPaFI4FROFIFFRrFOSBJ8FEeFRmFIDFINFAQFObBJbBLdFSBFIDFLfFP_FRmE7LFOiFRtFI2FRnEsMFLeFPVFOYFRzEfvFOsFR_FKnFSCE-6FSNFPFE39FSXFJLFSCFRWFKFFMbE_OE4OFLZFFLFSSFFDFAxFKrFScBVDEgXEvLFS5FLCFRnE_fFSEFIXFRrFPrBJbE3YAG9FSsFSUEyZFP5FJtFFlFRvFS8FSbFRHFR8EeFFQLFKTFFvFS7FGlFKDFTHFKtFAsFFaFS5FLlEwEEoGFRpFRyBTiFF0FFjFTLFRCFTmFKXFTPE1qFK3FTbFShFNEFQYFRqFK_FRaAT8B42FSZFNeFRoFMiFRXFSFFQlFJ_EoQFTNFNmFQrFMJFThFLPFT6ARVAC5E1XFUGFFnFTgFSnEpvFUMFPQFGtFUQFGlFLdFPeFOoFS1FUCEgXEzSFJ2E40FUYFLvFQ0FSuFLzFR1FJhCDoFT9FGlFFpFUBFTIFHGFO1BJ8FHJFUjFHLFRoFTxEf8FMdFJtBu4FUrEtaFUIFPWFUTE2BAj6FJ_CD8FU8FL4FUAFUdFUvEysFRRFUyFT1FOWFOxFQsFVAC5SFMvFKTBN9FVFEvPFU-FSmFTqFH-FUVFPaB5_FVWFMYFStFT4EfDFRjFJtFH3FTUFCuFU3E00FRKFIBFTdFHgFVpEhmE6HFLZFIJAsJEznFVHFNGEgJBVxFIHFVyAtXAtEEypErnE8eFV3Ef6FV5E1TFVrAgiFV9E2GE6_E75FWDE11FNiBJbFImFV0EbhEzDFUtFVIEigFWLFIjFVrAu0FWHEt4E5WFTWE3nFWWC5SFN4FWOAmJFWaEoSEoqFWKBGxEfRFQCFJVFJCAy9EkFErxFS-E2eFWfC-7FVcFR2CPWAM8ANpE1NE1wFWwFWeFWoEd1DBfEeHEbtAMAFWkE1DEqPFWyC5FE37Ep-AMgAjbFXDEurEofE96FWBEiGFXGDCnFXAEsIFWtErwFSMFHyFXSEtWE4pDaXFXCFW4FXNFOOFWUBXFE1IEjVFXcE8GFXWFKME0PFTpFWtEp7EtgBDcDFZFXeEj7FToFQjFWVFW9EhaE21FXJE8ZFXoFPBFOfFXZFX2FVwFWqBLFFKeFWQE0OFXFFX_EnBFOAFXmAmlFXME0EFWJFX-FD5FSWBDMDbDAGQFYMEiNE7HFXPFPDFXRFYHDSSE1JFXJFK5FYVAAdE3RFUbFWdE28FXGExzFYeFXLFXfE0EFBiFR6FYlFYbDZ9FXAE9VFYEEtvFKzFVQBW2FDvFS4FXcFLSFX7FY0FW6FYGFGDFSPASWAjaFWGFYqE2aFY1FUJFXjEpSFEDBDDAjaAlSFYgFQiFUuFX1FD5DhHFYxFWZFZFEiaFY_FPyFUoEHuFWjFZXEiCEpBFWAFYZFZSE8hBVoFYxFYLFZXFYsFZhFPMFV4FYvEv5FY6ArgFZPFQgBE3FGUFX0FZJE9IFUxFZCFMPFYgEiCE9xFZ1FY3Eq4FCgFXJFMWFZxFT_FY-FWnFE1FUgFXvE-qFYzFBhFZ9FZRFZ2EjgFRAFYSEvqFY8FaNFaFFYYFZrFWCFYvEK5FXAFMxFaEFZQFXiFZ_FVjFVxFXcE_AATqFJwExeE6MFXrAHsFaAFYdFalFWZFKoEnhFRFFXFFKHFZlFaCFWjFaxFJxFOXFQIBZREq4EmnFalFYLFa5FXhFXQFWVFLXFENFZMFNcAV_EyeEtOFZqFY2FanFJHFXAE_wAXZFbLFUbFa0FKRE3qFXcEw3FbKE8IFZfFYkE1eBYOFTBFZBBK-FABFanE8RFKOFZiBZmEbsFZLFYSFAKFblFILFbWFPqFNKFbjFWGFbCFWTFbEFbpEd1E4yFXJFOLFbbFY9FaqFZ-FbPEfRE8sFbZFawEqBFa7FLgFa9EhyFFSFb7Fa4EqWE-KFaYFbOFasEpZFGYFZMBevAM8FKoFWSFYtFbfFa1FW0AE_DePFYUFcYFaOFahFcBFQ2FcdC58FUPFb9E8mFOnFbeExwFbgEeFFaJFZMFO_FbTFUsE-kFXZFKuE9sFXcFPIFcpE83FZHFU_FcJEd1CmZFXAFBfFbuEsYFbwFUnFQmA-eFb0FcOFbNFZIFc_FHPFMmBLFCdzFcXEqWEfmFcQFdNFckEcmEqcFXJFPtFc7ErmFcHFScFcuFHVFdIBqoFdTFKWFbDFboFdOEmmFR8FdbFbBFKCFdGE2VFL0Fc5FZwFchFbnFaZFXRFJeE-uFXJFCZFczFONFb2FdoFdYEhOASXFXAFCiFdEFDSFdvEdGFVkBLyFQdFd8FH5FeHEqbAncFeDFV8AaaFI4EusFXZA7iFV6FXcFQxAPfFbUFJoFarBZvErrFcmAlRFZOFeTFJNEq_FeWFNZFTRFeKFWZFekExdFagFb3BcCEscE_aFd6FWjFesE6zFc1FeeFeXFW-EspFd6FYLFe1Em5FXFFe5FWMFPzFXvFDqBabE7kEfJFAEFfAFNZFbrBLFFRlAM9FADFVYFa8FfGE_-FYJFXvFD8FfPFbcFAeFfKFbQFXJFEFFfGExrFfIFcsEmJFefFW-FSfFZMFSAFffFfQFClEwcFMAFe4FNRFTKFYSE2EFfpFV-FPfFcABajE1qFTjFXcFSRFfYFY9EmFFfiEqtFfkE89BjeFXAFSYFfzFY9FUSFewE8rFTsFfxFe0E7FEgdFf_EpFFgBE8yEw-FfdFe9E7FFgIFfTFcKFZbDhXFYUFe-EiCFHxFfuFBNA9ZFXAFS6Ff8FWbFd1FcRFgSEZdFTzFZMFFUFebFf0FUcFevFgZEpHFQbFYSFTMFgvFd9FcaFctFfBEagEpTFXJFFlFgmE-cFWKFg8EbJFcUFg2FWGFe-Fd-Fd2FWVFhEACOFGhFgtFejFgOEp0FgYFf3FclFdIE3_FgGEnTEjNFYjFSlFfSFhVE11FcwFg2FgNFdmFhbFhdFcIFgzEgLFc4FXvFT8FhZEoSFG5FhLBb4FCpFdxFhrFZwFhJEldFW7FYlFhNEKiFdIFGjFhBErmFfJFhDFfLFdQBLyFUXFg4FgnFM0FgQEkTFgqCvfFVTFZMFUiAJYFV1FedFf2BdlFegFh8FeSEwEFWmFeWFCfFepFZCFUzFiQFFnFYsFfAFS3EsGFXcFU7BdCFNOFiiFa-FeyFilFerFTmFipE1gFfDFiOFe0FiYFG4FivE2VFR-FXvFVVFinFWRFhcFhUFiUFFRFZ4BK-FVeFi7Ff0FVhFe4FSGFSwFYSFH3AWgFWlFfRFhnBdJFXkFdIFVsFjME-jFRxFiTEfhEtfExYFXcFVzFjUE42FjOFdgFjYFX3AGPFXAFISFjdEvBFi2E2-FfVFZMFIcFjEE0yFhDFSVFYBBLyFWPFjmEiNFQHFjPFi_EgLFfmFjKFitFdmFhKFgpFjhEnzFehBwNAxDFj9FgxFd_FjQFSoFbyBLUFWsFifFHoFjoEqbFQTFXvFW2FjtFPKFhmFjgFA1EoNE4pB7GFgdEwEFhlFbdFkWFWxFkAEMTFbiAS7DkpFkcFkFFhTFkPEyIFXlBMvFXVFkNFONFhvFj_FTJFkKARVDk3FknFAoFfrFkqFhOFixBMYFXnFkvFVGFGmFk6A5pFkRBDDAEZFejEwaEleFkfFj2FkXFT5FQmDlLFk3EeaFHMFj-FdXFkIEkBFVLASWB72FlQFREFTnFlCD4fEeHB79FlaFaWFF5FiaFGgFIGEp-DlfAtHFlIFTnEcJFldFU5BGoDlnFlhFjNACZFVPFlUFj4EhOFiNBMYE9LFk_EuXFbVFjvEv4FH1FkaFYyFj0EwFFFEFjfFkhFAQFeJFlYFY7BgyFfgFUlFeWEzICthFlfEaPBeiFRwFQQFhDEy2EbcFlnE9uFmUE6VFfAEz1FWNFl5FerEyWEprFRfFmeFOIFjJBFUDmWFXCAU3FeUFmGFWeA8EFjRFmSFe9FmjFPnFmmEscFX4FmBFh1Fm0Fi-FmwE2VFjqBMYFZ6FmsFelFm2ExlFjxFlYFaDFnCExdEiCFh4FbfFm9Fj5FauBMvFaLBgDFbmFlTFc-BeiFXtE_IFnRFeSFm0FZpFkgFmvEz1FEuFlnFaeFnJE6zFkGFhwBeyFO0FlOFamFmMEyeFkeFl0FnWBgyFPYFnqFmiFbmFkxFl1FnOElVFfwFmpFNMFnsFV-FS0FgyFnxFcCFgLFn7FmzFiRFihFmXFgiFmoFlvFbJFnTFi8FazFoIFTyFjjFlnFbSFnkEs5FRFFiJEfeDJhFTBFg1FmpFbaFoNFc0Fc9FVZFnXFB-FiDFlYFbkFn9FFxFnEFZ3FlOFbtFooFcqFnVFoiFoBFb5FlmFkaFOCFouFlyFH6Fm8FmQFQ3BMYFb8FofFGvEwTFL5FmPFLiFosFn0FFnFn2FnwFoaFQ_FhzFlFBeoAo9EzCFWcFHNFpDFRJFlfFcWFmcFogFpSFe4EzIFluFomFm6E0XFoqFVBFolAU9FBHFo_E0pFpgEnBFpMBMYFcyFoVFgfFpnDbyFlXFpjEfGFplFlyFT3FpaE8hFeXFlnFdDFo3FjVFgoFn3Ey2ErYFkaBUYFpPErSFpuABNFcLFqBFejEyMFmFFPCFnnFojE6GFk0BMQFdcAGbFecFXYFeeE9kFIPFlOFdkBhOFbmFdfFWxFqXE_ZFjBFklFP7FqbE6-FXFFqfE_tFk8FmpFQEFqkFfZFqMFgpFqnFIsFlOFd7AMeFeUFqmFD5FWhBMYFeEAFEFq0FJNFeuFkHBhmEscAqNFlfFeLFq8FetFnmFqvFE1DEYFqyFV8FrFEmQFq2E_-FirBMvFeaFqTFqtFJFFWKFqwDPbFrDFZOFrNEn4FAVFmuFYlFrYEvcFlnFDQFq7FWuFTfFrPFf4FoKFlYB2nAM8FrcFgfFTwFrXFFsFgjFrjFYLFruFKXFoYEhMFrAFg0FcmApuFZwFrcFN8FowFheFr6FlWFpiFklFfOFr_FXzFaPBiIFcTFqhFk1FfXFrcFXqFiTFrhFhPBMYFfeFrlFXXFn_Fq_FrhFGEFmpFfoFsXFoOFi-FrhFLYFkaFfyFsfFPBFf-FneFrgFaIE9kFlnFf7FsIEwTFnMFctFrhEEEFlfFgFFsmFHgFrfFbfFrhFdBFstFWjFrcFshFD5FaSFsdFr1FWuFsBFj3FsbFL8FlFFFBFqsFg5FroEeFFocFlvFglFsIFtOFdPFlOFguFrUFVuFrxEp7FdaFkaFg3FtYFlAFiAFXZFsiFmJAU9FhAArXErmE1bFi-Ai9FeYBMvFTcALkFoGFsJFcjAFEFtrFqYFlfBilAsPEoyFNfFXZFt0FIZFZbC_mFXCFtnE1vFqVFiTFt8EmmFrRFlFFGGBj_E8vFXFFuFC5SFmgFmpFhsFtzFt5EwGFuME51FnGFtlFZwFuBE0EFg6FfjFuNEs_FqQBMoFh9FuaEf0FuVFrQFsNBM3FXLFujFKpFKNFf1FsKBj_FXtFjaBMvFiPFtvFVOFquFl1FueDM2FlOFUqFuKFoOFqdFWeFu4E3WFlnFieFu0FV-FX9FeeFu4FJUFmpFimFuSFdmFsRFuuFuSFnYFr8FVEFu8FX8FnvFoxALkExyFnhFkaFHeFvEFU9FaGFt7FKbFkZFuyFYLFuqFrvFN9FWKFu4FO9FvbFuZFuTFutFtyFvYE77Ft-FjLFvlExSFr4FV4Fu4DdjFlfFjTFuqFndFtqEo4FPjFkaFjcFv8FjGFuEE5tFZUFlnFjlFv8FsZFqNFvQEpiFqpFlvFjsFvMFoOFq-FwMFvwFP4FvyFZOFv0FvfFvHFMuFa2FwBFWZFwDFohFsCFu4FZuBMvFkDFvUFtZFvgFBNFXIFwBFvkE5xE1bFlKFsxFudFKbFscFwQFvsFQ6FD1Fu-FYlFvAFCGE4pDuzAMXFwaE5MFv-FaAFo8BFUDu7FuAFwvFpBFvWFwjFKbFhhFxGFkuFvdFliFs5FctFvAFtCBNgE7-FwSFlRFU2FvoE5tFpcAUaDvSFYUFxBFjWFvPFwWEg-FNABDDDvZFxhE5xFmlFxcE-0FakBNMFX6AWjFFnFw6EzZBk5FEtFtrEp-AHcAhwFxyFTeFdMFnWFx2EfvFlEBDMC31AIZFx8Fb-EptFyAE11C6CEeHAHcAnAFyGFgnEpeFyIBlQEgXFq4FxGEtjFyPE83FySEr4EfvFrCFx5E9LFyYFW5Es7FHEFyJEhmDArFyME9VFygE1vFdWFx_FyTEpHFwsBNMFY7FypEZJEsiFx0ErBFykEUrFuxFxoFmTFyyEYGFy1ElSFy3ENaAJNFynAg8Fy8FYhEaTFAfFy-EoKFzAE20FoSFw-FLtBlgFOlEc-FyjFytEm0FuXAS7CHNAFBFzFFy0Fx-FoiFzLDTdFynAiIFzaFzcFfSFzLFYnFzOFyOAiqEuXEebFYOFXrFzlFviFxoE-aFzFEiCFzJEojFzLFvqBNME-hFzyFyaEz1E7gFx5E-qFzyFzHEaTFz0EhYFzLDbqFQmAEdAo0F0AFzSFztFzUEhmE7zFw-E-3F0KEjlF0DEfBFzeFicFxfFamF0SEeOFzTFybE89FkkAVbE_KFzFAFEFz7E4fFksFzwFx7FzpE4BFzIF0kFJrF0HBzpARfFqKEiyF0UEftFzLFb6F0QFzoAdAEujEebFyrFzdF0NFVSFweBNMEwsF0iFt6F0MF0dEqvFrzFw-Ew3F0SFciFgyFzlD8WFyMFbkF1DEwmE7SFzlFxOBNgFbtF1SEoGFAWF1FEy2Fs0Fx5FOCF1SF0zEdEFzlEqwF1fFzEF0pFXgF0bF1cExyE-YF1fAhVF1SAFHF0CF0sFqPF0HFpOBnlFmVF1iEdUBnrFx3FcmBA6FzhAXcFmtF1TF0cFE1FyLF1fF04FD0Fy0FyaFY4Fy5FyDEycAv_FSTF1UBnjFEtEmaFx5EynF2PE6-F0CFzjFhnF17EtfFnZFxoFPIF2XFIUF2aFP_F2cE11FvaBNMFdDF2hE8bEsuF2jE2TF2lEhOFzvF2NAcWF2qEnTFayF0jF2REwBEumF0mF2NF1nAzCFq1F24FE1Fz9Fw-FPtF20EoSF22F0yF2KFXtF0XFzXFqaF3FF2BFyiF1FFZAFZbAEhF1_F2-Fq9F15EadF2vFkrF0HFqrF3OFq9F0rF3AFbxF0HEz4F3eFetF3IF3hFwOF3TFeEF3lEyCEtwF08FzkF2SFTZF1AFxoFCsF3sEn4FzsFcAF3aEykFsFAVbEjYF13FoOFb_FuuF36DqXF3jF2zF2AE1vF3YEZzF4DDusFyME0nF32EpeFV2Fd_F4DDvwF4NF1vF4HEshE9DExeF3QF35F3xFQaF19FrsF3_Fx9FZzAFCF1yF3oEy-FunBNTFRTF4hFyHF4mFyKFp4Fw-FfFF4PFmkEiyF3gF2DFxEF19FDyF4PF3JFUfFssFw-E1jF4yF0LF4cF25FhpFtJFyDFfeF32EzDF3vF2bF4dEhOFC1Fx5FfoF5AF1xAOzF2tE1oF4DFacF5PF4GF3WFyzF47EmZF4oBNnFEeF32FzbE-LF4CF5MEk9FmABNvF4WF5aEe6F5cE11F1tF4-F0oF5qFoWF0TF5sEdWFxnF5GF3VEj7F4JBpNF5DFeBF38BG4D2FFyFF4XEa8F4lF42FajFugBNnFFLAHGFD-FyIBp_F18F0HFFUF6KFFDF56BsSE4NFikBN1As3F6REmsF6MEpwFyBF5-BNTE3iF6ZF2rF4kAOzF6bE5tEsdFx5FFvF6hF21FzHF6lFQBBxcFyMFt3BqhFE5Fu2Fx_F6NFycF3TFhYF6qF3GFlsF1UF62E89FyvFxoFuJF66FI4FthFztF6-F1HFzCF6oFzhAgMF7EF6EF7GF6cEsFF19FUFF7DFJNF1bF35F7HEuSF0HE4iF7UF3mFfaF69F7QF2wFuHFyDFUXF7cEiNFgYBqGFC0CILFyMFUiF7lF5yEm7F6tFTBFgDFx5Fu7F7tF7nF7YENaFrqFxfFUzF7tEhrF72F7gC4mDv5F7rFzEF7MF1pF6TBqxE7UF1IBNMFvTF7tFemF7PFKbFBVF7zFx7F8EFYrF41F8OEyZFKlF8KF7LBH7F8UF7wFW-FBnF7zFyOF8TFj1F3nFyjF73A5HFgsFyDE6AF8MEwIF7XF7_DDmFtQBOEFIBF78F8GF7oEpSFpwFzXFIJF78F8VF8tFwGFhGFxGE6cF78F8kF8WEpiFo0BNMFjsF8rFk5F7fF8PF4vF9GF8DF8bEb0FxTFy_F8mEBiFyME68F86FkpF9KE7LFhqFxoFwnF9IFwyFzKF9TF5OFw-FWsF9XFClF23F8lF8uFh7F9VF8hF9PAAdF7FF88FvZF49BDcD5LFyFF8iFoWFAfF87F4CF8mEPeEeHD5TFzZF92EtwF7WF96F9pErPEp-AGKF6YF92F95FcjF81EkBF5nBOuE7-AFZFmVF7-FA1CvvF99FXnF-RE6VF7OF8tFijF6HBOeFKKBtSFD-F-aF-DFS3F2MBOVFxxAhhFIoF6bF-UF2UE4pCQOF9_FAdF6jF-TE7LEm1F-GCQVApbFmNEiOF5SF9nF7PFjwFcmD6JF-vFRnEvDF-CF-LBsrFOhFnQBOuFyXF-oF6iF-7F-bFvRFQmD6WF_AE_MF7fF-UFSpF9zFyoF_KF6rEpsF_TExyF2xBOVFyxF_YF67FfrF4zF-qFnyF99Fy7F_gFI4FhlF-6F80F_FEgkFn6BGoAxTF9OFRnFCwF_sFAZFwlF_IF1vF_oFXgFwLFbOBs3F7pF7JF-tFL2F-YFUZF_kF2TF75AV1EbfF-gF4AF-iF_EFAZFKSF_IF9sFi0F2CF-8ExyF8QF-tFzxF_6FubF0BF6kF_bFTrF_PFz5GAZEiNF1aGAFF8eFppBOVFz_GAhFoWFyRGAdFr7GAfF0JGApEoGF_1E_OFg-GAXF2zGAwGAbF_MF-jFUDF-GF0ZGApEzDFpIFzdF_tF4uF6eBEIEOqF_RFpHF9RF9gFAZF9UGA8F8SE_7F1aF9YF9oE_jF9bBDMDCIF91E_7GA_GAkFyKF5FGAnGARFHCEddGAMF1NGBCEkrFHQF-tF1CGApF-yF2TF5eBOeF1KGA-GBaF5NFgUGBmF-IGBYGA4GAyFMlF_PF1YGA-F8sGA6FQKF9MBOuF1gGApGA5GANGAzF-OGBVFOLGADFY9GBAFzkGBjEJ1F52BOVFAmARnF2YF60GBBEo6EfvFx4GBmF8SAVMFI4F2JF69GCVEsFF-dBzvFpWGCRFIUF6MGCeEsTGBEGBsF8hGCaFelGBJFz1BwQFC0AeFF99F2OAXhF-pGCdFngFydF-tF2WGC0F_LF7vGC2E7LFymF-GF2gGC7F21GClEz1DDMGCyGAvGCrFJZFJPF_sGCmEUrF2eGBVFqCAQBFJ5FdnFqNBvNFOrGCgBOvF8DGDKE6zEebFrWF8lGDOEX-F7iBOVF3EGDDF_hFJmEo_GDFF_lGDBGCZFm0FJmF_rGDqF0tGCyF7LGDcEnUF-KGBiGDhFlDGCoBzvF3dGDmFdeEwTGDNEy2DoyF99F3kGD-FXgFIEGDgEz1DpjGEEAfRGCjFY9GCcGEJFoJF_PF31GEGFYNGDxFBUF8oBOVF3-GEOFgnEuYGAcGERFoRGETGA2GD1Et5GEXF4eGETGDbEyMGEQF7GGD5GA0F9zFDQGEcE3aGB1GEmEwAGBrEOhGDtEhqFzrGBhF4SGCvFozF--F4qGExErmF72GD5C58GD7D_DF9_GD1EwHF-5GD3GE8GD5FsjF9zF45GEVEYGGFDEz1F1WBOmF4_GFSEYHF9vF96GD5F1eF-tF5HGFZF8NF7XGFEF9iGFQGDJFpQF-5GEBFUwF_PFfyGFBEg1GFqE-XF--F5gGFZGDwGC-FDFGBlGFQF_5GEkEgqGDfGEsEz1Fl4BOVE2jGDTFDZFusGFwE0TGE2ADJGD0EyMF94GEAGE0ErhFxvBOuFtLALpFNEGFDFE1F-VF-GF6JArrFWIGE7GDWByYEw_F99F6QGGaFcqGDNGGWFyCBOVFTMGGTFxzF6sGCdFEkFe7F-tF6gGGiFo4GCtF0EGGeFBUGCxGGYGEjFF_GCTGCLFYvC_aFZbA0JGDbFF4GClFGDF7AGBVF65GGxEfWEtPGGcF_9GG1ExXFoDF_wF7CGHIE3QF4zGEzGGsFfcGGvGD0FtFGE6F5BGFcFEkFj6GGnGCqEiZGErGFjFY4GDQBOVF7bGHSF5bGHWGDYF_PF7kGHpEixF4RGGdGG9F_dF_wF7sGHvFoWEwcGGkFBNFbYF9zF70GH3FeVGEsF3BBOFF99F77GH_GAbGH5GHDFSvGHtGHBFXXGFbF_EFYvDccGIEGF6GHaGGzF0VGHNEvKF0fBG4AHxGCZEiZGIIGHrFZKF27GHnGHZEhqGDvGH6GDyF-GFjDGGpEfIGIJF7pF--F8qGIGF6jGCCGD4FFIF3LBO2F8yGIwF4bGHdFZkGG_F85GH3GIyGFNFDvF_3GBVF9AGI-FZyGDpGIfGEnF99F9HGJFFV_GIxGImF4nF_PFImGIqFf9FmOGIBGAVGB-GJDGITFw4GGVFpEGJKGIcFw4F5SGJcFLqGJRGIjFwTEsuGIsFTZGJYBOVFkTGJTGEdGIVF00GIXGCNFcdAG3FUPGJtFl8F-xGHLFdXBx6F6GFJgAG3GENAyEF-ZGGFF6MFd4F6WBQWABPF-IFbCEzDF72FJ9F2FE3LAG3GAvFbCFucF9gFJ9GDHEpkAG3GA2FbCGHKGEfF7GFd4F-lBUeEDgF9_GKZGHUGJOGKDE5tFYRBUQCZ1GKhFaoGHjF96GKEGJzEDuGKqF2QF8lFJ9F2nGKGF-2B0FE6eFzrGKlF_cGDjGKfE81GK4FecGKLFKbF3CBPcDv5F91GKJEzgGKzFw0GIZBQIFyfGKAFIoGJ5F61FJeFwAGLFF_XFb1GIlGK7GInGKOBwpGKQFaoF79GLRGBBFJeF02GLVGKYFaoGJHGLKGI7GJ9BwpF8DFb1F_sGLTGGmGKfFzPB0ZFiRGEIGKcF8PF7qGKWEEwGKxGALGDVGHMGKMGEZGLxF7LFd0F4QGL9GJ6Bz_FobGKvFMFGLzGGqGKbF7XGLTF83AW1EFCGLHFcGGHVGLoFsMGLqGAgGMDGJvF1jGMHGG2GCoAIdGKIEqBGFKEjlGFMGGdFLXFaBGLbFaUGMLGAEF69FJ9GFWAXwEFfAhgFKoGBQGG7F2bGMdF5EGBrAIdGLsFuTGKSGCuGKMGBcGKfF0hGLPE9NGMlGL-FxdGF4GKGFNMGMrFveGLCF9xGM5AG7GMCFvtGK6GMtFMuGJqGNBF8hFKoGKsF_EGLTGCFGKoGBnFd0GNNE-XGCOGKfGBtFLMGLYGNUFxuF-dBPzGMhEh2GLZFL7GNqCcnGL7EeaGLuFvhFUoBPzF2zATOFSLFftF35B1kGCwGNPGCHGN5F3XFyIGN9E6ZF3zBStA1ZF1vGOBElcGODFeCEeFFyVGNkFx7GOKE6zGNFGJ6GOEEl9FzWGMRGCiGOSEn4F_DF1NGOWE8yE2MGL5Be2AVLE7kE_WFyjGOfDVkGC4GLFF2OGObEldFQ8GN8GONEgLGDAGLbF2WGOtFJxGOdF4SGOoEJvGIDGL5F2gGO2FJOGMNF4CGO6Dc0GN2AMFF0JGO_GO4GDWGPDFv5GO9GN4AN7F7NF5jF-LGPLFTaGKGFdSAd5FvNGOME-FEeGGO9GOJGPPGHTGPBGPSGOxEcTFf5GOrGORGPeGHqGOnGPiEMTF7yGO0FzhGObEsiGOUFx_GPDFA9GLqF3dGPvGGrGPpE-mFBFGLbF3kGObFLEGPZF9xGAHGMRF3rGP-GHxF_9GPDF4UGL5F31GObFN8F5KF2kGPLGAWGLFGEbGQME-KF5SGQOF2uGQIF8fGP8GPOFOeF2ZGPRGOeGPqC7iGMABPyCe1FzZGP3GQfGO5GQhD08GKvGEwGQUGQAGCwGMfEI1GQmGPnEYtF80GPDFw1GQkGFAGQMGPxFzdGPzGMoGQSFyOGQFFiSGPCGQqGBMGLbF45GRCFBiGPJGQHGQqGFeGLFF4_GRJGQ8FzkGPzFxWGQkF5HGQUF5UE0RB3fFC0GNAGRWGPHGQ0EYHF34GREFNqGRdGMwGFtGObFMqGKkF1UGQ-FVCGL5F5gGRoE1OGQXF5VGPTGNWGRWGPdFN7FDTGRrGRFF5uGRPGPmE7FGRSF2bGPDFd5GRHGPuGD1FDiFZ0GREGEKGG3GRHGRBGSGEs6GQ2GD5FNrGKGF6JAspF_ZFYiGRqGPpEzIGKnGKfF6QGSVF_hGPwGRZFx1B3-F_GGNwGGoGSeGCbF4ZGOmFztGSjFkJGLqF6gGSnFJNFOwGQoGPKGFEGH0GQkF6pGSwFetEmEGSQGECGH8GSTFzEGS5Fe2GOMFz8GO8GLbF65GTBF33GTDF3KGPFF7CGTIGN7GSJGDrGTGGSFFm0FB6GSAGQPGFOFwHGTGGSNFm0GRyGRaGSsE11GPUGOHF7bGTIFlrGKCGR6GECFqHGLFF7kGTkFa6GTKF__GLqF7sGTsGTmGSZFFZGQCBPqF70GTyGS8FB0GPsGTqGPOEzMGSgGPgGQgFmQFcDGTqGTAGD1FQXGRLGOVGFdGP7GTqGPdEyMFGcFuDGTQGAGGTwGPmGUPF1EGOwF1dF8BGL5Fi6Ah9GMMGTdGSiGFEGQ4GMwGIpGTyFwUGRMGSKGQxF8qGUlGT6FQuGLqF8yGUlGTWGQYGFOGQ_GKGF85GTIGUQGTPGPhGFVF9yGU1GRfGUWFaFEYuGTnF9aGRlAYmBQeGT-E-xGM0GI_GS0EzjGAmGKfGJSGTIGUsEpHGTpGU1GUOFzRGF1GT0FDNGUuGUVFHwGQGGUKFngGU8GOHF9kGVQGShFy2GTfFl3GR1GMwGJsGTIGUmGVeF1sGNjBPyENDFyFGVrGVRFxmGJzENKAtmFSsGMbF16B7QGN-GJ9CjUGVyASuFI4GIeGOnA9PFR0GV-F-QAixEyeF7nGV8GOOFi4BQWENgGV4E6eGNnGWEFCfGOYAWYCehGQmGWBF3fGV6F3ZGWMEgLC-uEdpAFDFxxGWJFEpFLnGODGWFF63GWHGORGWaE_VGWcF4KGWeFylF_VGWPGK3AgSEmeGWnFA1DCIGWhAFWGRBGWsGOTGLgGRTGWoE2-GWOBStAMBGJ1GWkF6iGSqGN8GXBEvKGHFBUQAMBGENGXHF_ZGRpGVXGSrGXLEncGV2FyoGXRGDnE1OGXJGPCGXWEitGKWEOZGWAFTFFMhGMFGPyGXfDXjGW6Fy7GXaGPQGWLGXoGPMGKOEOoGWZFRnGUJGXnFDdGOGGXOGLyGXsFjeFKNGXuFA1GELGXhGACGX7FyzGGNGRrGXoFKIBQ1GAJGW1FX8GW3GAVGQjBQ9GMKGYDFZGFusGX1GQ9GXoFKvGXhFzxGYSFzGGUBGO5GYHGYPAYmCvdGXzE-BGYNGMIGV-Fz_GYbFSjFPeGUxGRzGXoFleGYZGPHGW9EbQGDMGYlGE-GYnGN4GYyFxsGWUGJXGMfA44GYjFLcGW_GSBGYHF8wBQ9F0hGYbGJhGZBGQPGYuGU0GXEGNKGYbFTGGY1FhgGVgGXOF0vB8TGVcF-xGZREhmGBUGZUGW8EwEE2uGWTGXVFAQGRVBQ9F1CGZHGU5GOeGXvGFlGWPF1KGZHGQ2GYHGVEBQtF1RGYbGF9GXKFDdGVoGYhF1YAFnGKBGY6GXVF2EGSLBQ1F1gGZ6F2iGSYGZ9GHXGaAGTAFrcGQVGYVGXAGHeF_HGXEGCQGaCGXIGTtGYGGGWGWyGaPGWrFExGVdGXnFE1GS2GZkGPuGaJGWmGaUF1sGTFGaAGW8FD0GWDGaFFvxGV-GOsGagGM1GZKF3SGarGXQGatGVsGabGAVGOhGXxGO-GazGZuGGtGV2F2pGaRGDEGaiFQKGX4BUeCnfGWAGG6GKaGVKGQHFsbGPkGWPGPWB9QFNOGaaGYWF2EGYgBQtF3EGa_Fc8GTzGapFF7FzNBQ1F3NGbXFW5Ga7FlNGW6FqjGbPFigGZgGXKFD5GZMGXOGP2FrcGU4GWuB9EF48GM5AOmGXGFrcFlcGbBFL7GbyGQEGb1GZJGQYFtIGb5F6YGbfGX8GbhFC0GBxBQ1GQTFsQGb8GYtFHkGN2DUMGWZGHiGWnFHsGZ3BQtF4OGcBE34GbvB6aF3BGVvBQ9GQtFs_GcJGTeFrhGSDGcGGaYFP2GWEF2EE-8GXhGQ6FsvGaEGboFTQGV2F4xGcVGQ1GcQF-zGNqCpBFzZAtoF_ZGURF-LBf5F6OGW6F4_Gc3F_hFptF1UGc7GG2GbyF5HGc_F3PF80GdDEeVGbDGVwF5QGdHFnDGdCE9TGWNGc0GFtGdPGS6FyIGdKEqvGOqGWPF5gGdWFrOGdRFJTGOzBQ1FgFB-cFbmGUfFy2GdZEMTGXNGbEGGCGdlFfqGSXGa0FzdGdpGXgGXxE2rGduFrVGceFx1GdzGPEGV-GGSGdeEnUFfIGdYGdSF0eGcMF6JGd_FreFFoGYsGRaGd7EjhGXhF6QGeHGXlGbJGJ6Gd7GLjGWPGGoGeQExeEc9GdnFy_Gd7FJ-GeOF0JGd_FvmGdJGeDF5NGL4GXxF6pGehGY0GdgGT1GV-F6xGd3GEPGeCFw0GT8GeWF1vGd_Gc5F1NGedDu3GW6F7CGd_GejGdhFxFGbEFhsGevFgnF5iGebFzKGd7DvKGe7FyOGepFKNGfGFz1GedGUiGYhF7bGe9F4ZGRKGd5GdoGekFhFGbyF7kGfUF5TGSzF_9GeUF9FGWPF7sGfMGeSFx_GfIGZEGfSGegANKEujGeKGd6GfZE5jGV-F77Ge2GZnF4SGedGMvGfSFzEGf0GP4FztGd7GROGfjGe1GfsGFvGexFtbGGQGXEE5mGfDEuXGfuGfYE5tGZjGfSFzhGflGRiGc6GfwA5HGZwGWXGIpGf7GJOGVkGecGgUF5XGXxF8qGgZGZ0F4CGe5GZTGbEF8yGfMGRpGfOF0EGedGGAGgmF6YGgoGfXGgcFM4GV-F9AAtQFyhFtxGe4AfpGc8GXhF9HGg2F_7GSIGgTGPaGKNBRoGf6AU1FtoGgxGfHGg6GOFGcMF9WGg-FubGeCGPaGOPGVwF9dGhOGAiGf8F35CANFBEGa3BRoGgQGhGFuCGf1GDWGhZGWpGW6GJsGhVEfXGhQGC_GaWBUQEXEFyFGhmFsAGejE-FFXuBQWEXLGhtGheGcWGXmGdyGhKF2mF-sBSEFXVCASFvNGMVGf9Gh6FdqGbcGhzF-QGhuGaKGhoEnoF-0GKOCtcAxlGYkGdRE-mEERGWhEXmGh1GQdGcrGgjGiDFYIGM5EXtAEQGiXGVBFyjGhiGWfA_hGiUFKeGh_Fu1E85F4aGgLGgcFOaGWWBSLGW0GiIGRxGiKGStGilGfLGh2Fy9GgbGhJGPaGadAYmBp_GiWFXXGS7GizEcmFz3GhzFyfGhmFzzGjCF51GN2EPTGc2Gi3Eq-GjJFkjGjLFyxGixGYdGhhGiaDf9FfMBUeBsrGi_FO5GirGi6F3iGiUFmbGinGNzGjQFk7GjSGgBFhSGffGeTGjXDnhGjhFx7GhuFHMGhwGQBGJ9EC0GjcFxaF4BGhBGC_GfABPyCvpGj2FlbGRxEnJGiRGbiGKWEcDGieFw4EiCGjeGfPGjsGFPGhzFz5GjwFxbGihGjsGRGBSEFz_GkPGTlGigGiCE-mGZbGjaGMqGkPGe3Gf2GkSF1lGiNF0RGjHEkGGfNGjlAD-GcSAXRF0ZGkeEmEGkJGgrGkLFtkGi9F0hAzJFmVGkfGjWF-UGCXGkUGjvGYyFayGAxGeCFAsGdMBSRGZVAm0E6LGlAGhpGNqEeYGh1GV5Gh4FzkCCeF2TGAABSEF1CGk1GCSGipGkIGhIGkKF-9Gj0F1KGlUGaDGlWGhXGiZE_jGHfGjaF1RGldF_LFcPGlHGHsGiUF1YGlmGSWGi5GlZGK8GicF1gGltGdAFPeGejE_OGjEBStAI2GjNF_BGlYGkwFS3GI1AXRGCQGl0F2_GkRFA1FTCGiNF12GlFFILGl-F0VGlPGIgGlbGhdGlMGXUGhYGYuGTZGlSGi2FSCGl3FZaGj0F2OGmEGCsGjqGfnGXvGThGhrF2WGmfGAaFw5GlpFBUGemBSEF2gGmnGhWGlNF2bGmPFgCGiFGl6F2pGmvEgDGmpGdRF-rGT2BSLGDSGmLFTeGmqGOyGj7BSRGbOGm4EzDGgSGg5GmHGfpAW1CEYGl8FNEGipGfWGjVGfgGmWF8-GjaF3NGnHGSPGnCE9SGJzCIhGnPGL8GmUGlhF43GmdGmZFioGm7GJdGkEF3kGm4GkXGaLGmyGYXGkbGj8F3rGnrGiBGmVGZiGVNGnxGgvGY5Gg4GkgF-rGicGEbGm4GmbFyUGnMAXRFQxGnAGEPGlvGl_Fp3GMfBKGGnfFjFGnbGJyGj0GEwGnZGnTGjrGmAGndF4gGoGFlAGnhGgTFmIGgGGhrGFAGm4GfmGh5E_OCGrGiUF4xAYcFAMEmtGoUGfnE0cEtfEu9GiNF45GooGlnGcXCE5Gg7GowGENGoyGc4GjBGdCGotGCfGj0GdGALIGN6GdYGo9GCnGo_GegGpBFq9GkuGmNF00CELFexGicGdVGpIGS6GlgGc6GpEEsoF6vGkEGddGpRGdfGihGpVC40GHmGjaGdkGo5F_hGobGe4GpdC5hGjLGdtGpiGN6GBRGf9GpmGG-Go_GgQGpaEoTGo0CFmGlIGo_GfLGpyE7QF68GpcGDGGdrGj8GeGGp5GXlGlXGorGdyGpmFvBGiNGePGqBGeZGpTGplF1dGljGp_GgvGqKFANGpDFngGhqGjaF6gGpqF7VGqUGlxGj0GeoGqKGBgFPUGFiGgjGpuGmIBSEGeuGqZFnKGXlF9fGfPGpuGmkGqXGe1GpyFvmF7nGpNGmrGlRGhzGe8GqxGYFGp8GesGiUGfCGqoF7mGqbF7xGm1GhrF7TGq_F5yGIOGqNE7LGUMGhzGfTGpyGZ8GhYGpuGe6GkEGfcGpyGqzGpmGQJGiNGfkGrOGrIGf2GrXDwgGiUF70GrGFvmGoiGlOGpmGAPGl6GfzGq5GqEGrlEy2GfJGrTGf6GqxGrBGAtGrgGqwFqKGo7Gq7FokGj0GgIGrGGnSGrkGmyGqGFw9BSEGUcGr8GdJGpmFsUGhrGgYGpyFnuGiYGpUFo7GndGggGrOFh3Gp0Gq0GZSGicGgnGsRGAbGCKGr_F1dGnwBSRF85GriEp0Gr-F2kGsUEcTGgWBSLGg1GsYF6jF_0GryFtVGiUGg9GsKGpLF1jGskCs8FtcBSEGJSGsgFM9GptGF_GkqGsnGe1AWOFI4GTlGqzFeQGCWGsPGjvGs_FJNGkXGdJGtDGo-GsuGgQGtHGpSFPUGsiF2uGolFjZGHPGj8GhlGtPFe2GsTGtLF7IGJ9EruCG7F6LGdCGtcF8AGovBS6Cs7AQJGLmGn0GgjGtjFrZGKWC5fAEYGtpGHcGc6GtsDRrGWhBPzGc2GtZFrdGsxF16GtUF7RGteF-XAYBGlnGdYGt0FzmGtmGf6Gt5Gr3Gf9Gt0CrqGt2FxxGuBGbAGihGuEGi8BTvGimGuPGl1F9JGuRGLLGN2C6QGhtGuIEprGqrGgrGuEGquBPyADwGfLGt5FWSFwEGtrGL3Gq2BStGWiGt4GM8GtbGeyGrDBUeAFDGo4Gt5F_8GeTGt0GrYBS6FyoGuWGhHGrrGmyGt0GruGKOAFDGegGunF1MGf2GuEGfRBTvFy7Gu-GhfGtqGtzF89GM5BRMGuvFHCGtKEo4GsHGu0GLyGvOEqNFqLGtCFxNGglGukGACGvcGrAGtiGeyGubGYKGvkFurGvfGNOGteGMKGvqGvsGoCGJzBRvGvVFwTGvXFBmGubGkOGunGuDGNVGMfB1kGudFM8GtSF5VGt9Fg9GNdGu0GkdGt5GwCGeLGuLGVTGutGkkAr4GozGX9GdYEkWGtEGteGksGwQGo6GbRGlOGwUF2mGLwGukGk0GwYGpjGiJGdCGwcEhmGGuBS6GNKCIuF-4GrPGgjGwlC6BGZ_BQWAD1GgQGwhF2BGqzGwuC9HGNqBSuGc2Gw0GpJGsTGw3DAIGt2GlTGw8ExdGw2GiSGqWGukGlcGxDGTCGwkGPaGKVGvEGllGxKFe_GxMExyFrKGxBGegGxRGeIEsMGqDGwKGd6Gw_GqHBS6GlzGxYGO3GwaGmyGw_GuFGwxGCHGwqGdvGwTGi7GK9GxIGe1GxiGqLGauGtTGxmGqlGxoGjvGxxGDvGpKGvAGsjGxeGmXGxoGwzFfHF7eGihGxmGujBTCGOjCKDEtlGq6Gf9Gw_GYIGwxGmeGxRGL1GhYGw_Gu7GyPGo4GxRGeiGt7F3ZCI1F8IGm9BP6EQOGhtGyYGeqGyEFNqGbUAWYBURGw7GjpGdJGx1GoDBT3Gm_GxqFvVGx8Gx0FPiGMQGynGnGGxRFsAGkvGmOGx-GnWGukF3EGywFveGxcGdoGw_GvZGy-Gx4GjpGaoGyTFNqGytGyfGbkGzAGEdGbnGwtFNZGnEBTYF3dGzPFMHGxFGnoGvEGnqGy4Gx7GzZGJjGt2GnyGy4GzRGc6GxeGgOBTvF31GzXEujGhgGfgGxmGZqGutGn_GyiGyyGwDGyNGsmGyfGoFGzqGX8GpkGf2GxeFxeBTYF4OGz5EZlGyrE-FGs1GwxGoSGzyGgiGzlGPaGgtGukGoYAPpGbQGmxGx9F-UGweBTCGogAWQGbgGwTE_jC41GzhGfLG0XGg_Fm1GwkGX_GwwGutGoxG0eGmoGw2GW4GXDBUQDcAGw7FTvGxzGz0G0aGxHBTCGdGG0mGAiG0ZGxUFWoGtuGdOG01Gm5GdxGwbGmHGp-G0zF2zG0PEsKG03FyUG0UBTYGddG08FSDGyaF4KCKiEmLGtWG0zGxwGASGUAGzCGecEoaFnFGvzGppG08FbMGtyGe4G1YFnPGw5Gd2G1EGyxG1WGfHG1gFkBGteGd-G1LGn7GhhG1oF7ZGt2GeGG08GNaG1fGokG1IBTvGePG1zG1GEi6GxuBTCGeXG1cFLnG1NCLaE7UGS-GutGqYG2AGtRGyrGmAGubGeoG2IG0oGTRBS6GqnG1sGIHG2CCLsGjgGtuF65G1kEnHGzJGwtFCNFwPGukGe8G2IG1mGfPG1vDlUGteGq-G1cG17GTgGlCBTYGrFG2TGzzGeLG2lGD6GteGfTG1LG2KFwrGvzGfcG2iGUXG2dGkDGvEGfkG1LFHMG2PGbxG20GxXFlqFxKG1eGz8GBTGz2BTgGfzG27G0RGx0GZ2Gv-FimAVRGMMFtGFP_CLxGo2BS6FvTG3VF4iEizGgqEfBG3ZF6dG20AhwG3dGGbGmhFoiG3iEgLGwnGwxFi6G3mFyQFwiFhnG3qF5NG0jG0rFjDG3vGGyF-5GM9EhYG3zFWgG0qGu0E6AG34Gu_GI5FcjG39FWzGteFIBG4CFuCG37G3hCMSFEtGdbGutFIJG4KEflEptG4GDAcGv-E6cG4TEstG36G4VG4OFW-GdiGwxFjsG4aG09F1qFcAG4WBaXGw5FImG4jFQqG3oFfSG4WDD3GvzE68G4jG1dG2jG38G4eEtVFSHG4hG3lAN5GVWGk_E7SG4WGhyG4RAiIG4jFvOG4FG43GtdGt2FkTG5EG2VCL-Fm3GuzBPyE7iApJFduG4_G5HC4mGiMBUDGtnCLzG49GoIG4NE2MGi0GKWE71AIZG4jGEeG3fG4dG5eE11GuTAWYBa-AFBG4zEuZF8GG4WGl5BUQDE3G5sG48FwTG4MEftG4vGLEBUrF-fG5tG2wEzZG4WF0GGWhBbUG50AXoEvsG5UG5nF0OGtlG57G47G6FF1pEpfG6HGuaGJ9BbhG6EE4KG5vG5VEoZGNqBboG6UFXXGnJFd_G6AFJ1BUDEtjG59EvgG4tG3yG6XGjtG5gE9LG5jFZyGnRG6WG6IGfaG6SE9VG6rFlJEniG6uE51GzUAW1AbJAo0G6zFljFXrG4vGf4G65FmTG68G5mFJTGsdAYmBcWG6bFRNG62GNpG6xAhVAIHGKBG5FFgyCN0G3aBUrFL2G7PFqtG69G4mCNyGV9G6CGAJG7XF6iFKDG41G5dGhxGKeG5QFMFG7fGluG5-ErBG7TEf8Fa_BUDE-aG7oGSfG5mE-mG5XBUrE-hG7xGSoEsNG3gG54G7bG5fGKOAFPAs3G74GmgEn5G6uFO8G2FG5yFaUG8CGqpG7qElSG7sEuwGyeAGOAFPAcWG8KF3tG7zFBmG6KBUlFamG8UGeAEoFG8WFbhGN2EFbG5iAKQF6SG8eF_uG6ZFNMG8bFQXG53EdEG8OF1HG8QC-GG5DG8jGnBG6HG70GwGG5QFNcG8pGDMG5cG78GQqGYvG7_EwsG8bFcZG8lGBDG6SEw3G9BGvIFqNG8tE7yG64G5qFbkG9HErxF9CG7aG89GbqBUeALfG67G8yE9NG8rEdUG9KEU2GvhAYJFOCG8pG9DGZaG3MBURAg8G85GFpG9iCtKGznG9NG7OG9YFovG6dG9JG79GstG5gF12G8bG7RG6eG9yF1HGM5ALfG8xGRgG10G94G89EOGG6CGyIG92G9pDLyG9kAJ3FUPG9PG3XE2TG9cADdGR8BUrEynG-LG8FFPFG8gFPIG9BG-GD0KGcFG-RG9XGRgG7iG88FNIGkyG65GDSCPmE6eGu4FnWCPuG7UBUlGPWG-lFTVG8MEoKG-pF2dG6ZFPtG-tFAMG9aEadG-xGwdGMfAJ3G47FSKGOCG5UFTYFqgG6SFqjG-1FIxG_AE_jG3sG-rAnAG_FGc4G9RFuuG-5FqoG8gEz4G_MGpjEqYG_HFB0G1BG7HFeEG_UGPQFvuG7SCPKGlQG6SFCsG_cF7VGo0G_QG5WGiuBUKF3-G_kGDLF4aG_OG5GG_BEjgGSbG5QFQxG_sF3tGeRG4lG_PG_gFflGaOG5yE0nG_2GD2G3xG3YG_7F2mG0yG_aG9tG--F7dGPAG-ME1oG_nGDiG97F4gHAAGeIF_qG6WG_xEbJF_vG_0G8xHAJFj1G-nG3pHAEGelGusG_-G_LAyKFp0EpAG_mHAfGPrG5PAYJFDyHAAEtwFgYHAODtmG6CE1jHAAG_eG94HAWF74G6SFfeHAAHAvHAoDLyG82HArG9XHAbEZKFxjG_wG0aG9MAZDFEXG50HBCFlKHAVGl4F8JBUrFEeHAtHACG-NHA9C6LGymHBIFgFHBSG-vEojHAwDylHAyG-9FiYG4dHA3Eo5G8gE2rHBaEqXHBiGnLGJzAEUHAjHBCG-fG8sHBVG8-BUDFFLHAAGsLF5zG_XFGzHBrFFUHA0Fo5HBpGzaHBzG8BHAkEfWGsaHADHBjGf_BUlE3iHBnG_WFHEHAwEIdG6SFFvHB1G5MHBdGz-G65F6xHAAFiIG0vE0RHCNGkiHBzHAIGASGy6G78HBjF98G5gFuJHBnGDeHBTHANHBVF-FG7_FhsHCXFhTHCSHBxG-iG5qFUFCRhFoGHAVEzIFRsBUrE4iHC1FigG4-HCMCRqGGfG5gFUXHC8FUsG-3EZzCRoFEtG13G5qFUiHDEE9NHC3FiqG97Fu7HDNE9XG_AF1dG_JG5yFUzHDTGbYFHDG6-HDAFyuHBrG3UAOZFgnG2cG_wHC4G45BUlG3cHDiFVXG2JHBiFmYG7lAYJE5mHDaE4BHAdG4uHDeGh7HAhG9VG3uHDqEfWHDkG_fEh9G7tFm4BUDG33HD7EhfHDtF-zG_pG8RG4BHEEFYrHDPFEUG6SG4JHELF5rHDVFBmG05G7_G4SHERF7uHCwHD_EdGG_zAYJG4ZHEYGLnHDdHEbEuAG_9G9VG4iHEYHAMHCaHD2EqvHAGG65G4qHEoG6PHC_HEjC5SG5pHBIG4yHEgHCvHBbG42HEzEUAG8vAGJG-9GFoHCEHBUHE8D9HG-7FWsHDyEgCHB2HExHEiGDGGLMBUKG5KHEYHAUHEGGLaBPcFJWG8iAosFlyGsrHETEzsGN2FJiASzGFoG6kGugG4NHFEGeeGKOFJuHFXHFgGnaHFbE-OF8YBVUE7-HFIFYrG9IFbOHDIGAlHFdFXnHFwEv9Eo-G8dHFrGJJGKWAEJG9mHEoHFqHEyHC4Gy9AXwFKUHFfFw4HFaHGDEz-GNIBStDQUHFoFReHD0G6mHFkHCcHFuHAaHFpHE6HFjEzIE-PHFmGK_HF4EwFHFSHF8FRiGoeBUeAfQG-KCUSGk2HGSHCFGGWGk6BVUG6qHGoFecHC-HEiFZTGpfBVOG6yHGwE8IHDGCTqF6uGM5DQ_HFXFEQFAxHAVF2LG1RAYmFLaHG_G-mHAnA67G_hGWhDRPHHHGWKHEaFD5G7uHGuHAIGanHBiFEkG71HGOG7WHG4F6iGjIG_AFZTHFOBVHG7eHHbF_ZEvDHHCGaGHGuHBtFD0HEhG7aHHKG_8GNqBnpHBKHHAHHWFvZHEtBVnG73HHjGpjHFLHHsGacG19HHFE-qCToF6zGMjHH6G_6HHtGeEGJ9AGkHBBFD0HGhHEyFZTHAYHGGE-3HIAFecHGKHGzFTQHFdG8aHH4FyhHGqHFDGGWHBPHGOE_KHIRFUsHAmHCZG5_CUXEnoGUaHFmG8oHIYG0fG8EHHzGydHIHGZVHIgFb-HCoHEqHIFGBwHAqHH-HHpHC2HItHFsHHEAW1AgCHGnAqiF4AHI7EgLGQaHFVG9GHIqGmoHBoHHeG2-HJGHCBHJBFUsHHmGMXHHMFbtHIxFcqHFKHHQGnjHJTG8THJIG4bEjmHIjG7rHIlFcvG9eHHFFOLHJVGbYHFCHCpHI1C4mG7GHI-FAmHJmFW5HITHH7HGMGMfAgCG-9Ej7HIaHJpHIcHG9FpWHJvHEFHJLGiLG9kAgCHI5Gv2HJDFHbHIHEycHJ9EiBHKFE7yFeCHF-G-SHJcHEZFp9G-oHJhGTgGs8BVuG-XHKQHIsHJ_GGHHKHHIJErbGyLHJyGJ8HHMG-kAPtGCSHA1G9xGgUCv4HKjHGAGgCE6pHCwGgdF6nHFmG-0HKlGCkG5UGgUE_kHKyG47HKtFnlHAnHKpC_mHKjG8xHK7EyNG4dHK3EfwHKOHAjHLCFggG7aHKpGxOHFVG_THK0G_GHC_HLFHGtHGOG_bHLQGXSFrwHLSFKbGK1HLVHCBHLJGXlHD9G94GgdGx_HLVG9XHLCG40HJ4HEqHKpGYAHFmG_1HLXFlyG7hG6WGgUGrnBVbG__HLvGD_HGZG78GgdEytHF-FDQCW1EtlHLEFJTHJFBVhHK6GNSHLZHDdHLMGzMBVHF4qHL_Fu1HBvG9bEz2GJQHHMFfFHMNFgwHK9F9LHJ0HAsHL3FXgHA8HK3D8_HHMHAzHMbFYrEm7HKvG63GJzFR3G50HLCHKnHFzHMRGsVHIHFfoHMVG2bHMBGVDHG9FfyHMxFBhHMkHL5HBwGgdG9rAZDDbMG8iHLnHIzHIkHLrHKBHBZHMiFj1HLyFM_HHvGGCHM3FWlHMzFMLFdrHFmHBmHNHGRhHNPFU4HGNBVbFtLHNNEfWGzkG_fGgdHCyHM-HB0AqlFT2HLpHNDGPaGGXHFmHB7HNjG3WHGyHLLGhxGKFHGOFTMCXtHNkHLEHNnHDKHNhHLmFNVG9_HKoFNIHKxHFVHCQHNrG8zHLSE-mHDXHGlHCWHOBG9ZHK9HNnG4QBVbFhYHNzHC9HN1G_YHMnHClHOIHDUHODF-zHLUHONHLBGyqHKgG_6GkLFXbHN_HLIGiXHMdG70HEIAEEHGnGjOG40HLyFNRHHgAEEAfRHOPFf0GHbHMPG-4CXfEfDHEdHHFHDMHOVHAlGxkHADGjsFvJHGlHDSHO6GHJHNCHJgGkhHH1HM-HDZHPCEg1HOyHG6CXrGqcHHMHDhHOpFv1HM6HMQGjsG5xHPAG9tHPSFvnHOXE-XGakBVUHDxHPKE0EHLhHN8GIKHPQHObFpfHK2E-mF0PHFVHEDHPaG6kHOkG2QBVUHEKGjOHPjHMsHOfHIOHHFHEQHPuHOrHIVHIHHEXHOpHORHNQHFdHEfHPuHIDG5GGkSGyGHP5HJbGjOHKaHPcEpSHN3BVuHEvHQMGJGHF7HQOHF9HFmHE3HQTGJNHOzHDHHO1HMSHF-FwnHOwGj_GqhG61HQBFhWHHMHFHHPhHF5HBEHNeGPaG7ABVnHFQHQaHNlHPFGkaG9kFXBApqGJgHP8GF3GMfFXKHMpGjpHOyHQ6E-OGy1BXDFXVHQiFaWGxaHQVHMIG0LHKWAGOFXdHQ4E55HP1FdXCYUHKiGKWDaeG5iAevGopHPEG8NCZJG7cHRVG58HRYF_LHNtG_PHRcGhLGJ9EOyHRXFoVHLKHRjFn4G3-GNqDazG5sHRgGc4G5vHRkGOXGJzCsyHRwHRpG4VHR0GOgHR2HGeHRxGpjG9wHFzHR7EnBG3_BPyD8_HRoFncGeIHEpG5_HSDGO7HI9BWdG6qHR_GprGs5G4mHSNHFFHRmG6yHSSG_lHKSG3pHSWGXwBWGFY7AxtE8IEc9FB6HRzHRsG6YHSYG8THSaG_tG5lG4_HSeHQJAW1FZNHR4Gr2HMHHSVHSnF4EGWhByVHSzG5bHPUG-4HSWGyOBStBybHS7HMOHPNCaxGrCHSYG5DHSrGi4HS9HDHHSWGP0HS5G7nHTKFYhHR6HS3DttHS5G7wHTSFsAFdVHTUGEKHBXBP6By5HTDGyxG77G8sHSWGYYGKOBy_HThGzBHTbHSuHS3D1hHTXG67HTSGSXHSlHTcGA7HTnHIQHTZHRqG4FHSeF1PHRVG8aHT4HT0FMLHBHHTfHIfHTZHSmGsOHRmG8oHTSFEqHUAHJiGM5DOAHSIFHwHUMGM4HUIG_LHUKHCSHTOHM9HTfG9AHT4E95HUSF5NHQ2G9GHUcG6lG3YHTlFMMHRmG9OHTSGXTHUGFatHQ8HJUHUpFr3HUjG-NHSvHRMDlPHSqFoVFANHRaG-wHSeG-QHTBHJlHUWFI5HUXHS3EV0HS5HJuAPFG3WHSmGbpHElHSGG91HVGFpYHSLG7rBUxHRdHTnHJ8HVNHOJHTMCcQGCxHRlHVEHUVAQtHIZHTUFrJHSFBWlHKIHVVG9vHVfFaAHOmA-eHOvHVkFyZHTsFEkGWgHRVG-XHVrFCkG7ZHRrFEkG4gHTBFdDCbpGvWG87HTkHVZGXCHRuG-kHVyGcCHVBFZTHDnBUQA-eG9mHWCGYEHVXCcJFmxHVwG7OHWKFy9HVmFBEGpXHTnFqaHV6FT-GhvHWTHEAHI3HSxG_EHWRGYzGm6HCMHVRFW-HHYHWHFqrHWYFQPHN7HSCHV-FEMFm_HWHG_THWgE25HWbGijHQ8G_bHWgGfFHW0G_yHVoG_jHW4HV8G9bHWkG1hHRmG_rHW-F4jHULHVtHH0HRuG_1HWgFndHQcHVYFFsG8HBW0G__HXMHT5G7SHXBE7fHPeHTBHL-HXUHWEHPlHRVHARHXUHW6G9LHW2HTJHVdE-sHXIG8fHXDHVcFG3FFoHVIG2XHTnHAsHXMHTrHWjHWtF0_GN2DgfAuLFw4HWrHRSHXXFFiHRmHA6HXMG28HT6HX1DH9HX3HMwHYBGJNGnRHTFCbrGYmHS5HM2HYIHRiHYDGbpHUCHRNHBRHYQFQhHXuFdHHYOHWQHXmE6CHX7G-oHX9CtoHQ8HNMHYIE4CE2uHYZF10HYOHTJHLfHQbHRzGgdFmRHRVHNaAQvGZ7HXVG6eBVAHVSBWGHB0HYzHG5HR6HK3HVvHTnHB7HY7G7gHUXHYvGjZHSGHNyHZCG7pAFEHW_HS-GgdHO3HSxHCJHZJGSfHZMHTNHK3GqPBWlHCQHZSG75GipHXHHWjHK-HPHHTfHCWHZaGw9E1wHYuFbXGIhBW0HOOHZjGtQHVPHRbHKpG56HTBHClHZrGtaHWMCfYHXeHZAHYrGLeGzsHX8HMeG8YHWHHC0HZzEn4HYLHY3E8DHRmHC7HaBGOuGl2HY9FwGHP4HSxHDDHaBG8qHZEEo4HTAHWHHDMHaQHS1HRjHLMGezHTBHDSHaXGbZHSVHYvGUEBQWDhHHRXHLCGj4HXWHY-G-bHacHWJHLCFGcG93G9JHaEGnDHR2G3cHaeFKDHTjHXAHMJHazG3lHa1GSpHaKHSuHLjHGFBXLG3uHaeFoHHZeHMYHaGHUVHamHaSHJZHRVG4BHaBGbuHScG4uHaxFeBHJjHSxG4JHbPFDtHa_G7FHQ2G4SHbYErxHZmFhyHX3G4ZHaBHYfHSdHZFHQ8G4iHbkHaLFQBFmwHbNHasFKyG76HbrGB9HboHWQHMqHY1HawHZvGcaBXLHQhHaBG0-G3yHbTE7yHaqHWHHFHHb9HYRHaoGgzHS5G5KHbeFBiHbgHRUGKOFkbHRXAmDGWCHUXFVCFDnGJ9FkmHcRE73GuJHSVHcVEtVHG1AXwDkwHcZE6eHRzHcdE2BGmBBYDHFvANSHLRG6-CfuFBEHOtDk-HRwHcSGSxHa-HWjHclCtKHN-BXgHRfHcyGWtGRDHT6Hc2DlUGM5FlPHciEyeHYnHR6Hc_GpnHcXFKeAWVHdEHdGG0EDBxGWhFlgHdDE8IHILHcsHdHC-hHdQHR-Hc7EyCHJoHCaHctFW-HY_BXnG6iHcqF_ZHJxHRjHdWGhSHcgHSRHdaHABHZ1CfoHO2HOmCu5HdSF6iGntHUkHdHHO_BPyB8gHcxE7kHSkFl9Hc1HNnHZgBX1G7CHdjF_hEcbFM0HdNHPPGKWAn4HWJHdrHATFE6HeHHXpHdQFzPHdLHSjErJHFiG54HdeG2rGN2FmqAcOGR4HQsHY2HdHGPbHcPG7eHeDHDzHOdHc-FNqGbMBStAn4HUVHdrHMrHX8HegDsKHdQHTYHdrHRRHYgHdWDs4HeyHVqHe0HePHdfHcCBUeAoVG8BHekFDAHeeHawHd2HInBXnG8JHfCGh3HQNHdVFO8HIdBUQDU2HdyGoaHaDHegGQRBXgHT-HetHcbHdmFNIHL8HcPHUEHfZHe8HJEGn3HcgHUJHetHfUGxNHMKAwtHIwHfKEcaHc0HfNHT1HfIHesE7FHdUHccGzTGJzB-OHd6HKfFPUHZdHfvG3EHdQHUhHdrEcbHf0HfbHbhHcXHUoHfZHeVHfhHUfHdBHUuHgBFJxHdlHenHJzHgGHSqHdrHeGHSuHegG0MHcgHU-GqKHHBHdGFmQHVKHgaHWQHgcHfuHccHC4HcfAYmDoZHcxFm7HcUHgfHZoHd4HVUGqKHAvChpHWUHgMHesHSJHgsFORHeaHVjGqSHZ7He2F1dDOAHdQG-SAwPHcjHgeHHnHeqHVxGp5HhFGSkHcXHV5HhDHdEHd9HdVGqVGNqC03HcRGTUHU5HBcHgzG18HdBG-sHhOG-2GpsHglHPxHhHHgiFncHCLHhRGLpHhBHa7GpyG4sHe1HSdGpmHaUHe_HWfHhqHfEHSCGqkHabHfQHWoHhdFFeHhKHe9HeaHWxHhyFmWHc1HTdHWdAZdHW3Hh_Hb-Hd1Hg_HfjHgoHW9HiGHfUGDGHfpApuHTwGpyHbQHXOChkHfwBXgHXLHh_HgDHc-HUHHdQHXTGrOHQzHRbHh1Hh9HhjEqzHg4GVZHieHhpEyMHgyGrXENVHcXHMMHh5HfTHh7FyKHe-Hd4HMUHixFMHHiVCh0FVKGMfCvvHhVGckHhmFMLHKNHcPHAzHi4HDzHizGVnHi9HYAAqHG75HhsHbSE0UHcWHdQHYHHjMFJNHblHjPGbpHcnBP6AL6HSqHjUFrGHemHXWHjQGdLHeaHYWHjdHK8HJfHRbHjhEhOHdoHgoHBZCjWF-hHdtCjrFWpHf3HYkHjlHLDHSuHjpE2LHjzHTJHj1HfaHT6Hj4FufHcXHYyHj8HR6Hj_DlbHWvHe_HY6Hj8GXlHjWHb_HkFGxfBXgHZBHkKGPAHRzHkFHd3HcgHZIHkSGRpHf8HSVHkFGxnHeqHZRHkZHhzHX8HkdGx2HkfHjcFD0FJmHTzHj3HINHhTHZiHkhHbRHkNFHsG2sAW1Ft_AHaHj1HTaG_mHjxGq1HcXHZyHj1GySHRjHkVGrLHkfHj7FXyHUwHi6CkkHIuHdQHaAHk3GQVHaDHkdHfWHeqHaHHlMGyjHcsHkOHfdBXnHaPHlTG3QHANHk6HfiHeaHaWHk-HhXG38HldEvKHiQHadHj1FLEHUXHkOGsBBXgHDZHjuFO5HihHU6HlPHU0AGDHWJHj1HjOHkxHbMHcPHa0HloFi9HkEFsrHdBHDxHlvFQPGwsHj-FEkHJsAZdHbDHl9HDsHkrHgFHdQG33HmDFtNHmNGRcHdBHbOHlMHl_FBmHNRBXnHbXHk3HcGHY2HkFE9-HeJHbdHmLHcMHmYHQ7HcXHbjHlaHUqHmmHRCHi9HbpHj1GXTHlOGcRHmuHl2HlFHALHlxHhYHkdHU8HfQG4yAgeG3eHRzEndFWEHdQHb8AT4G0YHSuHnBGWfHcvHcEHnFG4LHjfHY2HnIFWXHnDHUVHnMGvdHm4HljHnQHRtGJ9Fw_AwvGMiHR6HnYG4HGWhFxHAuRFdUHneFKbGW5GKWDvDHRwHnUHJdHnAFIzHVhAYmDvKHRXHnrGhnHnHFJTAJQGM5FxgHnyFM8GbIHntFmnHnaHRfHnzHWaHn1Hg5Hn_HWQHoBG1tHSCHnfEo5Hn4HdKHm-GzBHn9HdvGJzFyEHnjGiQHWjHoKHkWHnwHR-HnzHlpHkwHUkHoKHkeBUQDv9Hn6E-xHavHoJGN1Hn4HSRHoHHPTHlHEiJF26HnaHSZHoqHPbHcsHofHZwHohHShHoOFlAHgyHoXHPrBQWAsYHSqHoBHnWG3hHotHIGHnhFmbAcSHmEGoqHosHoKGeNGKOCHGHnqGwBHaDHofAF8HoSG7WHo4Hi5HoQFwXHovHTJHoHHnlHmZGN2AsYHnTE4KHpRFwdHpfHTYHoBFZyHZtHU6HofGvLAZ2G73HpWFQzEwGHUXHpLG9UBPyAEdHfBHpnFusHpjGoKHnaG8JAwyF3PHb3HFzFdBGdEHp8G8THp-G8DHmeG9JHqCHjiHp8G9mHqGG8LHlHHqKE2BHOmAEdG7OHqOG8VG4_HqRHj5Hp8G3lHqWGt6HodG-NHqZDACHp8G5DHqdE7QG4VHqhG4XHp8G_LHqlHliG3hHqoFW_HnoG9AHqsHdtHqoBDEHoSG9GHqlHqnE6HHdfHaNAZ2G9OHqzFfhHqfHANHq1HklHohHJUHqzHU4Hq0Hq7E8MHnaG9gHqdGyZHrCHCaHq1HLsBYtHqNAXOHL4HfMG4mHqoHhvHp1HJuHrPHlUHraHrLE2BHaiBStBA6HqcHrXGEHHq6E_jHlCHrGHqkHroGh3HolHRSHq1GrSHpNG-EHqdGk3HqBHriG5WHA_HnwHKIHqdHrxG-oHqvHfHHo9G-SHr_HCSHqoADRHpfG-XHr_HrqGrKFeQHnoHV5HrfHp5HZUCNZHrEHfpAEhHqFHrvGYTHW5HqYHr6D6wHn4G-sHsSHqQHseD-3HoSG-0Hr3HqAHryHskGkTHsEHrnFBRHsNGzgHsQHruEwRG5vHsIHUZBZPHWoHsoGQeHa3G-4HsIHCUAZ2G_THs6HALHs1HskHVDHnoG_bAIUFtwHqtG54BitHY4Ho9G_jHtJGngHqIHr5GrtHkzHtAG67HtRFn-HtLG8sHtNGdTHnaG_1HtZHIyHrKFmQHqTG__HthFyQHq6F1dHdgHtPHqVAn1FFxHtbG9bHtdF2mHOMBUeAC6HrnEzMHppHBcHtyGWxGNqAC6HruEywHtpGrKHq9AZDDs4G5iHtnFp0GQVHtEHDmG8vAuzG-KHuHHrYHuKFatHguAXwDHGHuGHtuFlAHLxHuBG1QHnaHA6HuPHWDHrRG5_Ht7DVkGh8Ho9HMwHueHrwHsHFrCHWcHucHsZHS0HlbHrSHuqFzVHoSHBRHunHTLHsjEzIFbHHrlHBZHu1HTTHsdHtqGikHnoHNMHu8HOqHsUCo9HuxHW7HuzHt_GyKHUxHrDHvHEiVHggHnwHNaHu8Hk4HvMHuwHhSHnaHB0Hu8Ha2HuaHhaHvYHOvHvDGhAG7SHuiEu8GMfAvUG8BHvgHugG7rHvjFJfHnhHCJHvTHj9HviHvOHSoHvtHutFQGHuRF3pHvYHrWHFgHXzG6-HvrHFlBYmHOOHvTG6sFmkHYLHv-HpsHuEHClHwCHYJHgkG_PHvrHByHo9HCtHvoE5MHu3Hl6HwAHqrHuXGJ3GkXHwFHvyEp8HnaHC7HwKGb2HCMHvrHCHHohHDDHwgHupGVMHpfHDMHwKHmlHu-G7MHnhHDSCpkHjvGrjHs1EqiCtLHwwHqFEoEF4aHvwG6eCpyFiVHwwHqNHw6HHdHwiHw2FNaHpNG3cHwyGmMHZlHqnEqiFmZHxHHqcHw6HbFHv9ErOHLGHxHHqkHxRHw8HqJHw2Hc4HrlG33HxJGopHxMHn2HWVBZXHuOHxRHw1FKbFuPHt1G4JHxfHcrHraEqiC50HnhG4SHxsHHkGeRHxnHhGHohG4ZHxzGuXHd0HqgEqiHoYAW1CO2G5sHx6HSTHgWHxEHLbHeAAHbG4qHyDHSbHt5G38Hw-HvdHxxHqVHw6GqgGMjHwFErOHrFHxqHxQFaoHyUHwMG4FHyPHrMHxxHxXFvtFIfHxhGa2HD4Hp1G5KHyLFYrHgdHqYEqiHrcAXwF90AebFvtHpBHtMHyXHh2BUeF9-HuGEopHnOHxaE51HrkBUQF-HHyCHy7HjnG-wHyfFgTGN2D5iHy6HpQG_mHzGHujG8vD5oHyyFPTHAvHzNDMNGJzAGKHxBEn3HzTHx-GrfGKWD51HzRFwTHg9G3pHzUHBkGJ9F-uHzKFsYHylHYNHzdGK3CqYGwBHx2HJSHzrHqrEm4HrZHwNEqiGzFHywG6iHyqEiNHibHviHxFHYUA7FG6qHz6FurHJeHzaGvgGM5CQuHzCFM8HdcHuhHx-HmIAZDCQ1H0JHf6Hl4G3YHzjE5uHzdG7CH0CFqLHqQHw2Hs_H0PHpGH0CHrBHyNHquErOHgZAaSHeSAi6G35HwtHxEFNRHgnAW1D68Hy6GjpHtTHryEsUHnCH0XHxXH0xHxMGP6HOtAxTHzyFNVHXNHw1HNvGNqD7PAmiG0QH0iHy1HN2GMfAJpHvfAWzHDbHzhG4uGuMFe6HxjBQWAJpHvnH1MHVeHytGiSH0tAWYAJpHtYH1WFuCH1AFNhG2fHywHIQH0oFXEH1YFtbHdPHzdG8aH1lE1vH0LHvqH00GWfHuDBP6GBGH0wGjAHy8HqBH1wElVHWGHy4G8oH1sHPiHsHH15Ct6HuTAaSHIwH1-GvlH0rGrKH1SBaBG84H2GH0DHysH2IHubGWhD6-H11HlwHzMH2BFzBHzlHq4H1eGh3HzaHOlHzWHq_H2bE4SHzEHt6H2XDviH1JHrHH2hEhTH2AFN3HkHBZzHw5FgXH05HsOH2nHxBHQ_H1gHoRH2ZHySFgOH2xHhLH2SG91H2NHxSHxuHd_H1CHJ8H2_HyWGxtH0HHr2H2pFkfH1uG8NH1QHpEHzdHr-H2pGveH2rHXvBPcBOvH1LHQ_HhlH3BHhnH3QH1VHQ_E5WH27GrzH3QH1dFN7FlSH22HQfGKOCT6HzCH3fHvpH3NH2lHCrAbHAClCuIAB_AATAABAAhAA1AE8AAwAAoAArAAuAABABAAAqEYXAAdEZOEavAAfAAiABAAAwAAGH4DEY3AAfAAsAAoAAqAAGACuAAqAAHAB1AAfCtlEYJAB7AAFAE8AAhAAzAAfAAjABHAAoH4eAAA"
inflateProof "\n ()+,.0123456789:=>CDEHLORSW[]_abcdefghijklmnoprstuvwxyz·∈⟨⟩" "AAxAAkAAyAAfAAuAAvAAyAAoAAuAAtAABAAsAAgAA2AAaAAkAAiAAVAAkABCAAnAABAALAAHABUAAHAABAAoAAtAAAAA9AA_ABBABDABFABHABJAAXAAkAAgAAwAAyAAhABjAAyAAxAABABWABYAAAAAyAAnAAkAAuAAwAAkAAsAABAAvAAwAAoAAiAAkAAKAAMAAIABWAARAABAAYAAuAAiAAgAArAAUAAgAA9AABAA4AAkAAwAAuAAcAByAAjAABAAzAA9AAjAAUAAnABkAAyAABAAIAAMAABAARAASAABAAhAA3AAAAABAABAAiAArACIAAxAB5ACFACjABXAAtAAyACNAABACZAAnAAyACsAChAAfAAiABFACvAAgAABAAtAAuACsACXAA0AAkACtACpAAjADCACeAC8ABkACNAA1AAfAAhAAgAAtAAqACxAABACzAC_AAgADBAC8ACRADHAAvAAnAA3ACpACEAArAAfABzAAgAAjABAAAtAB6AABAACAChAABADFAAiAAoADFAABAAEAAqACMAAtAAkAArACdACKACMACOACQAA6AArAAkAAmACFACPAAwAAjAAxAADACsACkADoAA3ADqABMADtADCADwADyAD0AD2ACTAAkACVACXABlAAGACEAEBAASAAPAADADSAC0ACkADAADCAAuAAlAAlAAJAEkACdACfABzAApABMAAyAESADRACzAABAEkAAJADnADpADrAELADvADxAAwADzAArAEEAEeADVAEgAEiAAJAALAANAEmAABAEoAEqAEsACyACZAFAAFCAEHAEJADsADuAENAE4AD0AE7ADSAE9AABAEhAEjAAMAB_AEnAAkAEpAAiAErACRAFIAEvAFZAEyAEIAE0AFPAE3AE5AFTAEfAFWAEiAAKAANAFCADHAFFAFeAFHAEcAABAFuAFLAEzAEKAFnAEOAE6ADUADWAFXAAKAAOAALAFDAFyAFfAEtACZAGBAGDAFMAFmAEMAFoAFSAF-AE-AAlAAKAAPAFaAFEAFcAFGAFgAF1AGTABWAGLAF6AGNAF8AFqAFVAFXAALAAOAGVAGFAF0AEuAGkAGcAF5AFOAGfAFRAF9AE8AF_AEiAGkAGDAFxAGXAFzAGZAGpAGCAFkAFNAE1AFQAFpAGQAFsAAlAALAAPAFwAFbAFdAGGAFhAHEAF4AFlAGeAE2AGgAHBAGjAAQAExAG2AHIAGoACZAALAHTAG8AGMAHPAGvAGhAGyAHDAAQAAPAGEAG3AHJAF1AHZAHjAGdAGtAHdAHAAGxAGRAFZAGmAHlAHXAABAHwAHbAHOAG_AGPAHuAHCAAMAALAAIAHkAHWAG5ACZAH8AH-AHqAG-AGOAGwAFUAHgAAMAILAH_AGYAGHAH0AIMAIFAF7AHeAHRAEiAAMAHFAINAG4AIPAIXAHMAG9AITAHtAIJAHvAAPAHjAHVAIOAFhAIXAHpAGsAIGAHQAH6AFXAANABUAIZAHmAEuAIvAGrAHNAHrAH4AIIAFrAIuAAIAHGAGWAIAAIPAANAI8AH2AI3AIHAHfAGRAFvAH-AIlAIaAFhAJIAJDAIrAIUAItAEiAANAAOAIkAHHAImAF1AJTAIpAI2AJPAIgAI6AJSAAPAHUAJWAJLAJYAJgAJOAIfAH5AIhAHCAANAHaAJKAIyACZAJrAExAISAGuAJdAGiAEiAGlAAQAIxAHzAJ3AJmAJzAJoAJeAAlAAOAAIAJhAI-AJXAEuAKBAJxAIqAJnAI5AJ1AKAABTAJ5AIBAABAGCAI1AIeAJ9AKLAHgAGCAG1AJiAJuAKRAALAGKAKJAKVAJGAHCAAOAAQAHxAI_AFhAKjAKTAHcAI4AKhAFXAKjAI9AGnAKQAKuAJ8AHsAJ-AKMAGUAAKAKPAIPAK3AKzAKrAIVAAlAAPAAIAJVAKEAJjAEuALAAJaAKUAK0AKWAGRAAPAB8AK5AFhALMACcAJyALJAKsAEiAAPAKOAJtAHzALWAKpAH3AJFAK-AAPAFjALYAKQALfALbAJEAIsAJpAFXALfAKvAHyALiAAMAIdAKqALdAJRAAlAAQAJCALhAIPALzALuALcALmAJ_AAQAAKAKlAKFACZAL8ALkAJcAK1AHgAAIAAIAG7AL1AFhAMGAG7ALSAK9ALxAKCAAHAKDAKwAIPAMQAKIAJbAKKALUAAlAAIAGbALOAF1AMbAGUAK8ALwALnAEiAAIAALAAJALqAKmAMeAMmAL4ALlAJQAMjAMaALtACcAMJAMeAMxAMhAL6AKMACbAFvAMdAEuAM5AMsAMDALKAHCACbAKjAM7ACZANCAJ4AMNAMiAJ_ACbAJlAMzAM8AIXAMWALIAMOAMvACbAKkANEACaAAMANVANIAM3AMFANYAKZALDAKbANUAKeAMXAKgAK-ANUAMoAL_ANXAAQAM-AMYANlAIvAMyAKaAHzAI8AAHALRAKfALTANtAAHALCAMTAMKAIvALHALvANbAGRAI8AFuANWAOBANrANkAMPAANALXANwAKQAI8AKOANaAMuANKAANALWAODAORANiANRANJAM4AJrAN5ALrAMUAOZAM2AOPAM4AAOAAKAK4ANNANFAOhAK4AOOAJ0AMFAOhANeAN6AMeAOrAOeAOpAOAAAOAORAODAOzAN9AL5AOfAOqAOzAO1AO7AOoAMEAOAALAAL-ALEANFAPBAOwAO_ANBALfAJ4AOkACaAPJAPGANAAFXALBAJBAODAHFAIEAN1ANSANKAHFAMSAObAMKAPZAPOAMZAPRAOsAPbAMeAHFAOVAN-AO5APAAMgAPLALBAMgAO-APPAMkAAPANqAPTAPxAPtAPfAKkAPhAMpAM8AP2APeANlAHTANnAPDACaAP9AP7AMPANqAOaAP4ANFAQEAQCANTAHiAP-ANgAQLAQJANKAHiAQFANoAAIAQRAQPAKMAAJABVANWAQYAIwAP0AK-AQYAL0AOKAIPAQfAOFAN2ALxAEkAIXAQaAAJAQoAQdAQmAAKAMmAQaAQuANQAPmAOxAHCAAJAB8AQMAHzAQ2ALtAQWAHgAFKAQSAP_AQ-AQ8AGRAQqAPwAQaAIXANHAPWAOXAQ9ANYAPCAKbAQqANZARJAN_AQ1AIvAOjAQhAFhAMnAAHAOnARRAPnARTAAHAQ4AKQARYAQkAPXAQXAJBAP3ANoAMnAMlARCARTALBAQaAJBAO3AMtAQ0AFXAMnAQYARtAR0AQsAMvARzAAOAR1AR6AR3AJ_AMnAAKAPaAQGAEvAANASAARqARyAOIASBARnASIASGAE_AOIAQ_AROASOASMAEjAAOAFAAQaASUAPlAO4ARxAE_AAOAIMAPLAAJAScAN0ANjAQlAR4AScAR6ASeASlASSASfAQoASnAQrARbASaASTAIvASWASxAR9AQXAAOAO7ASnAO9ASuAPHARyAKjASJARAAS9ASpAGUARNAQ5ATCATBAOCASeALMARiARKARDALjAQaATNAS0AQ9AIjARVANfATEALMATBAIYATIAIYATQARDAP6ASeAP6ATbAQ1AHTASPAQ5ATiASpAAQALgARWAF1AAJATnAMCANsAQmAAQAJsATpAEuATrAHaATgAGAAAHAB-ANWAL9AT5AT2AFtAT4AS-AKbAT7AQyASZAS7AT-ASVAPLAL9ASVAT9AGSAAHAOJATUAKQAL9AONAS6APuAGSAAJARsAUIAUWARvAM_AMZAOiAOIAT6AFuASYARwAUFAGSAIvARfAIPAFuAReASSAFuAT5AUIAJBATtAOGAMvAUrAUAAHzAUyAUqAANAElAUtAElAULAFuAMnAT6AU3ATKARSAGAAU3ATjAUQAVDAU2AQuAU-AVIAU7ASEAUmAFhAFuAOCAU7AKBAVEAUnAVSAUqAOzATDAUQAVXAVWAJUAT6AS2AUaATuAUxAJUAVYAVUAPsAUTAUcATAAUIATAAU7AGUAVTAVOAVsAUqALWAVNAGaAVxAVwAIjAT6AIjAVfAUwAJ_AAKAKkAVyAEuAV8AUpAU7AKkAVtAGaAWDAUqAHTAVjAVOAWIAWHATHATyAGIAL8AVAARcAGAAAQAGlAT6AWUAUvASjAV7AWUAUzAUQAWbAWHAOSAUIAHiAUhAUbAK-ABTAIwAPLAWmAWYANSAAuAAhAAyAAgABYAABAA7AA0AAHAAFAAjAWzAA8AFDAAkAAxACEAAvADCAC4ADBAAwABWAAmABWAB6ABlABWAFhAC9AHBACFAAyAGVAAlABYAAoAErAAZAAwAUKAAlAAzABGAAoAABAASAATACxAAGAAkAA0ACFADnABYAAvAAzACZADoAAuABkACRAACAXDABXAADAXtAEbAWzADqAWzACsAWsAWuAWwAWyAAIAW1AA0AAIAW4ADHAW6AW8AW-AAuAXAAH-AAmAH-AXFAAyAH-AXIAC-AH6AXLAJJACfAXOAAtAXQAAkAXSAXUAXWABXAXZAXbAAyAXdAXfAD1AACAXiAXkAEyAXnAEBADnAYEAXsAXuAABAX6AXxAAIAXzAWtAWvABGAWyAAJAX5AAJAX8ACfAX-AAgAW9AClAYBACMAExAAmAExAYGAExAYJAXKAArAAyAKDAYPAYRAXSARpAACAXVAXXAYXAXcAXeAXgAYdAAtAXjAXlAAhAYhAXpAY8AYlAXtAYnAExAW2AAJAYrAX1AYuAA0AAKAX5AAKAYzAABAY1AY3AW_ACMAK4AAmAK4AYGAK4AZAAYLAZCATTAZFAXRAAwAZIAZKAYWAXaAZNAYbAXhAZRAYfAXmAXoAYjAK4AAoAXuAXvAK4AW2AAKAZeAYtAWxAA0AALAX5AALAZlAZnAYAAXAAGDAAmAGDAYGAGDAZwAJpAXLANeAZ0AYSAXTAGKAZ4AXYAZ6AYZAZOAYcAYeAZTAZVAYjAGDAaEAYmAaNAXxAALAaKAX2AA0AAMAX5AAMAaRAW7AY2AaTACMACcAAmACcAYGACcAaaAFrAXLANvAABAaeAYTAahAYVAajAYYAYaAZPAaoAYgAaBAXqACcAatAZZAa0AXxAAMAayAZgAANAX5AANAa4AX_AY4AXAAFCAAmAFCAYGAFCAbCAFVAXLAI9AbHAZ2AbJAZLAakAbNAanAZ-AapAbRAbjAZYAXvAFCAW2AANAbZAaMAAOAX5AAOAbeAa6AbgACMAR6AAmAR6AYGAR6AbnADWAXLASmAYOAXPAZ1AYUAbuAbMAamAZ9AZSAbQAYiAXqAR6AbUAXvAR6AW2AAOAb7AWyAAPAX5AAPAcAAZoAY5AAwAHjAAmAHjAYGAHjAcJADCAXLALCAbrAcQAZ5AcSAZ8AZQAcVAaAAcXAcpAb2AYnAHjAW2AAPAcfAA0AAQAX5AAQAckAa7AAwAJ4AAmAJ4AYGAJ4ActAABAXLAPKAcNAYQAcPAbtAczAZ7AbOAbyAcWAZWAJ4AcaAYnAJ4AW2AAQAdAAB-AX5AB-AdFAcCAZ2AXCAT5AYGAT5AdNAYMAXNAcOAafAcyAbLAdWAbxAc3AZUAb0AT5AdcAX6ABWAW2AB-AdhAX4Ad8AX7AW5Aa5AclAYCAYDAMGAClACMAYHAYIAF1AXJAZxAeKAFDAcxAIEAaiAZMAalAc1AbPAc4AZWAeHAd5AeHAeAAdhAYwAd8AYyAeCAbfAZpAZ2AY7AKCAeIABlAenAdsAZCAenADHAeRADnAeTAbvAcTAc2AZ_Ad2Ac5AenAebAZbAX6AZdACkAX0AaLAX3AZiAd8AZkAeiAcBAekAMbAABAYEAZtAeJAfHAerAYHAZzAdvAYTAeSAbKAeUAbwAcUAe1AaqAXqAfHAebAaHAX6AaJAe9AYsAazAMlAdjAaQAfEAeEACMARpAYEAaXAfLAaZAeMAYKAabAesAadAfQAXTAfSAcRAdzAfWAbzAe3AasAaFAYnARpAd8AaxAffAZfAaMACbAdjAa3AflAdGACbAfIAgIAdqAbBAftAZBAYHAbFAevAZJAfTAeyAeWAdYAeYAYjAgIAebACcAd8AbYAgAAe_AX6AbbAd8AbdAgGAdmAJCAYEAbkAfLAbmAgNAeOAQgAbGAfyAUWAewAgTAc0AdXAd1AfYAgnAc7AggAYpAb6AgeAfhAb9Ad8Ab_AgkAfGAcEAMHAeoAYHAcIAgrAfvAhGAeQAgvAf0AdVAeVAg0AfXAd3AcZAf7AX6AccAhVAdhAchAd8AcjAhBAcmARsAYEAcqAfLAcsAhIAbDAesAcwAhMAgxAf1AhPAd0AhRAe3AHjAebAc9AX6Ac_Ag8AZgAQUAdjAdEAhcAYCAdIAQUAhFAh7AfNAh7AeuAhnAgSAhpAfVAe0Af4AeZAdbAhUAh7Ad8AdgAhzAaMAQYAYxAAHAdlAekAR0AY8AXEAeJAR0AfNAR0AiAAdSAdwAhNAdyAhqAf3AdZAYjAR0Ad5AR0AZcAAHAdAAUWAYxAeBAX9AeDAdGAgwAY8AYFAiXAeLAEuAeNAhJAgwAibAZGAfzAhoAhOAiEAeXAe2AZWAgwAilAH-AZcAYqAiNAYvAefAA0AEkAiSAcmAElAY8AY9AiXAY_AhjAboAZCAU4AdRAi6AgwAiCAi9AezAi_Ag2AElAilAe6AEkAipAfBAjKAfDAitAejAjNAZrAQ2AhFAjrAiZAfPAicAfRAi8AifAi-AgWAjAAijAaDAhUAjrAZcAfeAFWAfgAZgAFAAYxAfkAjnAfFAjNAaVASVAY-AfsAi1AfuAhkAZDAfxAjwAi7AjaAjzAjcAj1AjeAf6AauASVAZcAf_Aj9AgBAYvAa1AZcAgFAkDAfmAXTAa9AQqAjsAgMAkKAgOAklAi5AcPAieAfUAkTAg1Ab0AklAilAgbAjKAgdAkbAgfAMnAYxAgjAkhAivAbiAU9AY-AgqAkoAeOAU9AkrAidAjyAkuAgVAkwAc5AU9AilAb4AjKAg7Ak3AazASfAYxAhAAk8AdmASfAfIAlYAY-AhHAlCAi3AcMAguAkPAjZAexAgzAhrAiGAijAhTAkXAhWASfAipAhZAjKAhbAlWAiTAcoAAJAhgABlAlzAIPAi2AkMAl2AlFAjxAkRAlIAhQAlmAXqAl2AilAhwAlzAipAdCAZcAh3AlwAjNAdIATrAjsAdMAjTAcKAjVAdQAlgAjYAktAgUAl_AiiAmBAiIAkXAdeAjKAiMAlRAZgAL9AZjAiRAh4AZqAXCAL9AhFAmoAfNAmoAl7AkQAljAf2AiFAmZAZsABsAhUAmoAaIAioAjHAZhAd_Am6AjMAXAAAKAYDAm_AmpAi0ACZAl4AjUAAyAnBAmtAliAgyAmwAjdAb0AnBAd5AnBAaIAjGAmgAaMASAAZjAehAmKAm-AY7ASFAZuAjSAldAkMASFAnJAmWAlkAihAgXAXqASFAnQAe6ASAAdAAOiAZjAjmAY0AiuAdmAOiAfIAnzAZuAZvAmQAcuAZyAjvAmVAlHAmXAllAmyAnzAnQAfcAOiAnsAaOAaIAkCAnwAjoAm-AaVAVIAZuAkJAnEAkLAnGAVIAniAn9AnkAmxAnmAZsAkWAbVAVIAoHAnsAkeAZhAkgAoJAkEAm-Aa9ALNAZuAknAoQAgOALNAoUAl9An-AnlAj2AnnAbTAm1Ak0AB8AnsAghAZhAk7AoiAkiAOCAZsAgoABlAOCAmrAbqAiBAmvAigAoXAowAo9Ag4AOCAaIAlQAe-AazAGBAZjAlVAo6AdGAGBAn0AcGAeJApUAmrAlfAgRApEAj0AlKAZWApUAnQAhWAGBAnsAltAGTAm9AZqAcoAGTAmpAhiAnfAoSAhmAlhAnjAnMAkUAnOAhuAm1AhwAGTAnsAmHAZhAmJApSAnyAdIAV8AmpAmPAptAmRAnHAmTApbAnLApFAnNAc5AqAAnQAmdAV8AdAABTAaPAmkAnZACMAKOAaWAiWABlAKOAfNAUOAqHAiDAkvAhsAZWAKOAd5AKOAW2ABTAqQAm7AH9ApnAAwAH9AfIAqsAaYAnDAC8AoRAqEAqsAosApcAqfAmAAaWAH-AqjAjEAaNAnTApNAZgAMmAaPAnYAp9AekAQvAaWAjQAqZAneAopAeOAQvAq1AqIApdAqgAarAExAqjAe6AMmAqQAjkAALAnvAZmAnxArFAZrArZAhFArfAqbAn7AksAoVApyApeAarAj4AauArfAqlAj8Aq_AaMAKdAaPAoIArbAoKAqVAaVAKdArgAoPAqxAgOAr3ArOAqeAlJArRAXqAr3AqjAGDAqlAkaAruAWyAALAofAsJAqqAsJAqtAa_AeJAsNAqbAgQApDArPAq3AmyAsNAqjAk0AsJAqQAo3AFBAsMAbiAFBArgAlBArLAhJAshAr9AjbAr_Aq4AshAqjAlOAFBAqQAg-AaNApRArzAojAqVAcEAGkArgAlcAskAkMAs3AsnAkSAspAsXAloAbVAs3AqlAceAm5AHEAaPAlvArEAcmAHEAqtAl0AAyAtMAqbApvAn8AotAoWAqKAqhAp1ArqAhwAHEAqQAp6AHZAsMAdIAHZArgAqCAs6AnGAthAs9Al-An_AoYAthAqjAmdAHZAdAAFZAa2AqTAtKAXAAFjAa-AqYAAyAFjAfNAToAmUArkAtUArmAsAAt2Ag4AFjAW2AFZAtvAm7AB9AqqAB9AfIAuKAbAAqwAnFAqEAuKAtnAouApGAg2AuKAd5AuKAuEAq-Aj-AaMAAMAjJAudAuJAY7AudAhFAuiAt6AZEAsUAr-AmYAoYAuiAuXAe6AudAtvAjkAAMAraAaSAdmAuxAuLAfKABlAu1At6ArjAlGAt-AqJApzAc5Au1AuXAfcAuxAtvAoGAa0AryAuzAekAH8AuLAfqAu4Ar5AuPAn5At4AkOAtTAq2As_AuqAoaAXvAvLAuEAsGAubAWyAILAa2AohAszAkiAIMAa-AsPAu4AooAr6AeOASdAjXAt9AvVAupApHAIMAuXAk0AILAtvAo3ALtAuJAbiAQ7AbAAsjAvpAhJAQ7AuSAtVAu_AZWAQ7AuXAlOALtAtvAswAAMAsyAvJAcmAwKAuLApWAu4As5Av9AkMAwOAwAAt_Aq4AwOAuXAhWAwKAtvAltAIXAuJAcoAQoAbAApsAtkAuQAtSAvtAsVAvWAvwAtYAbVAQoAuEAhyAnUAveAp6ANYAuJAdIANYAujAtjAwTAnGAw3AnJAdUAs-AvvAuVAmbAwtAmdANYAdAAIvAbcAtyAviAdGASxAbjAt3ASxAfNASxAw9ArlAu-ArnAXqASxAd5ASxAb5Am4AwxAA0AJBAbcAisAtzACMAPSAbjAiyABlAPSAxQAYNAt8AdwAw-AtoAovAg2APSAxYAq8AJBAxGAjJAU3AqqAU3AfIAx4AblArKAw6AqEAx4AxSAu9ArQAq4Ax4AxYAe6AU3AxGAjkASEAx3AZrASEAhFAyNAxQAu7AbIAxTAyCAmyAyNAxYAfcASEAxGAvGAOIAx3AaVAUeAblAvPAqyAvRAUeAyAAvuAtpApHAUeAxYAsEAxdAvcAkcAxdAofAANAvhAwMAbhAa9AyxAyOAvoAvQAdOAZCAy2AylAwpAxAAb0Ay2AxYAk0AyxAxGAo3AFvAx3AbiAM6AblAv8Ay5AbpApCAlhAxsAuTAtWAYjAM6AxYAlOAFvAxGAswAJTAx3AcEAJTAyOAwSAzNAy7ApaAgvAzRAwBAxVAbjAtBAb3AhWAJTAxGAltAORAx3AcoAO0AblAwkAx9AyjAwnAxrAyTAsWAoYAO0AxYAhwAORAxGAp6AJrAx3AdIAJrAyOAw5AzhAAyA0FAy9AuoAynAxvAxCAb3AmdAJrAdAAGlAb-AxJAyzAcDAXCAWVAcHAXHAn4Ay6AAyAWVA0LAsoAy_Ac5AWVAd5AWVAcdAxbAsHAA0AKBAb-AxgAxKAdmAKBAfIA0xAcHAuOAyiA0eA0xA0hAw_A0NAb0A0xA0mAq8AKBA0TAjJASUAqqASUA0yArIA0fAx8A0IA1FA05AxtAuUA08ArTAhUA1FAcdAe8AxcAOhAb-AuyArcAcmAOhA0yAu3A0fAn3AqDAvRA1bA1MAzSAwCAYjA1bA0mAfcAOhA0TAvGAGCA1EAaVAG7AcHAyhAgOAMIAvsAz4AyBAz6ApHAG7A0mAyrAGCA0TAofAScA1EAa9AScAhFA2DAfNA2DA1jAzmAuAA2DA0mAk0AScA0TAo3AOzA1EAbiAO7AcHAzMA02AcLAzPAjYAzlAwXAmyAO7A0mAlOAOzA0TAswAS2A1EAcEAS2A2EAzgA2XAZCA2nA2IA2cAoYA2nA0mAhWAS2A0TAltAJUA1EAcoAVcAcHAz0A1KAz3AySA13AwqAg2AVcA0mAhwAJUA0TAp6AKjA1EAdIANDAcHA0HA2qA0fAqGAzkAz5A3AA08A0PAYnANDAcdAmfA0qAGUAciA0WA1ZAXAAMgAcpAt3AMgAfNAPpA11A2-AymAxuAb0AMgAd5AMgAc-A0pAvdAA0ALAAciA0uA0XAcnAYDALAAhFA34A3kAxpAcxA2bAxUAuAA34A3sAq8ALAAdAAJgAciArDA0vAekAJlAcpA1HAJlA3kAumAzQA3SA0jAZWAJlA3sAe6AJgA4FAjkALMAqqATWAcpA1dATWA3kAyRAXTANHA3oA1OAc5ATWA3sAfcALMA4FAvGALWA4cAaVAOSAcrA1yAeOAWgA3mA4jA4SA07A4nAvYAc8AyrALWA4FAofALfA4cAa9ALfA35Ay4A3OA5EAnJA4kAy-A45A4UAoyAauA5EAc-Ak2A3aAo3AHFA4cAbiAIYAcrA2WAgOATYA42AmNA2_A4TAYjAIYA3sAlOAHFA4FAswAAPAwLA3eACMA5oAfIA5sAcrA2pA5bAzjAlhA5KA0MA3pA4nAzpAc8AhWA5oA4FAltAIjA4cAcoAV2AcrA27A5HA29A43A5fA5MA5hAwsAXvAV2Ac-AwwA3aAp6APwA4cAdIARFAcrA3NA5bA3QA5zA44A52A4UA3VA3xAmdAPwAdAAKkAdDA3dAr0AdHAXCANVAdLA0cA1gA0eANVA5JA6aA4mAdaAm0AauANVAdfA3vAyuALzAdDA30A5qAdHAYDALzAhFA6-AfNA6-A6uA6HA6bAYjA6-Ad5A6-AdfAuaA63AjJAHTAqqAHaAdJA1HAHaA7BA4QAjYA50A0iA6IAXqAHaA7IAe6AHTA6hAjkAL8A7PAZrAL8A6_A1fAwlAvRA7kA7DA4lAzTA7aArpAbVA7kAdfArtA3wAAQAvGA70A7PAaVA70A6_A4zAhJA75A7qA5LA7FA7aA47AdBAyrA70ACsAY2AAvAArAEIAAxAAgAXlAZ4ABGA1kArnAAtAYmAACADKAAbAAkAAkABGAAtA8MAAZAAlADIAAyA8cACxAEbAACAC4AArA8WA8YA8eA8gA8aA8fA8dAAyA8iAeTAApAZMABzACnABeABGAXlAArAAhAD1AaEADnA83AD1AApAXtACsAA5AClACXAAtAAmADCA3_AlmAIXAAMAXtAASACvAAzAAkAEFAFEAA1AABAAdAAxAAnAAuA9SAj2A9JAXZAD3ACNAEAACRAUTAAeA9QAAkAA2AAgAFeADSAXQAAWAEcA9AAZmA9kA9mAXLAxbA9BA9jA9lACZAYMA9rA9yA9uAjVA92A9tA90AZyA96A9zA0eAkaA9xA97A0eAk2A-CA9_AbpA9-A94A0fA-JA98AAyAwwA-GA-KAmfA-QA-NAd9ACkA-TA0eAMGA-MA-YA1UA-XAYMAj8A-dAfwA-aAYMA-FA9sA-HAesAlQA-gAhGA-iAhlA-rAYHA-SA-lA-KAQYA-tAUWA-zA-cA-wA-NAQ2A-zA-BA-3A0eAQqA-zA-oA-8AXLAlrA-WA_BAjVA-PA_FAZDA-vA93A-NAL9A-tAm_A_OA-2A_LA0eAoEA_EA_SAXLAQuA_OA-kA_WAZyA_AA_bAnHAtFAABA-pAp4A_VA-DA_XA_KA_lAZCAqmA_kA-mAtPAnTA-pArWA_rA-KArZA-tAKdA_0A_aA_oAtPA_dA_4AGkA_0A_HA_eAtuA_xA-NAuFBABA-EA_uA_IAuuBAEAbEA-fBAHA-7A_eAv0BAJAZCAwHBAQAt4A_gA-pAIXA-tAxFBATAIvA-tAxzBAaA_RA_4AyZBAaBANBAgA_3A_sAzYBAaBAVA_IAz_BAaA_nA_sAGlA-tA1ABATASUBAwBALA_eA19BAyBAlA-KA2hBAyBApBA2A_-A_4AKjA-tAGUBBCBAGA_eA4YBATA4rBBIBAjA_sALfBBCA_6BBMBA9A_4AIjBBCBAtA-RA9wA_IALzA-tA7eBATAL8BBaBBLA9mADKAAWAAjA9FA8oA8dA8qA8gAnEACRA9aAH-ARaANjAFTA-XBBhBBjADCBBnBBmA8bA8sADXAH0A5EAH-AShAKUBBvA-8BBxBBkBB0BBlADRAAtBBqBB6AKRAJ8BB-A_SBCABBzBB2BCDBBpBB5ACcAH-ARIBBuA-aBCMBCDBCCBCQBBrACaAPVBCVBAEBCXBCCBCZBB4BCbAfHAJyBCKA-DBCgBCOBCiBCFBCRACaANXBCJBCWA9XBBiBCBBCqBCOBCaA5EAK4BB8AGMBCnA9_BCpA8rBCPBCjBC4BCIBCmBCxAA1BCzBCNBC_BCrBCGACcAK4BCUBB9BDFBDHBCYBC2BDBBDMBCcBCwBCfBCyBByBDSBC_BC3BDVBClAKfBC8BBgBDZBC0BDJBDTBCsA9aAK4AgIBDEBDYBDGBDaBChBDmBDLAH0BDDBDgBDQBDuBC1BDcBDUBDyBDOBC7BD1BDkA8pBDwBCtBCSBCdBDPBDsBDRBDvBD4BDnA5EBCSBBtBEEA_hBB_BDjBDIBD_BEIBDxBCSBC6AGeBDhACZBC-BESBBoBD5AR6BD7BEXBD9BERBB1BETBCtAR6AeHBDrBEOBCLBEQBDbBEcBEJACcBEmBEMBD8BEFBD2BDlBEkA9aBEmBEWAGtBEYAFEBErBEHBEtBDxAJ4BEnBD0BEzBD-BEjBE_BCtBFBBExBEgBFEBEiBDABEuAABBFBBE5AELBE7BEaBFGBB3BFPAeHBDfBCeBEpBCoBE9BD3BFHBBrAH-BDqBFDBFcBC9BFeBE1BFgBB6BDpBFSADFBFUBFnBEbBFXACRAMGAV2AH-AUDBE6BEhBEsBFxBCcBF0AABAOFBFuBDtBFFBFOBFyAPrBCuAV5BF_BEGBFfBF6BFzAHjBFiBF2BFTBF4BE-BGKBGEAExBFsAAkBGHBE0BFwBCEBGDAV2AExBF-BGQBGJBGaBF7AHjAExBGGBGfBFoBGSBGcBDWBEoBBwBFvBFWBGhBGLAEvACaBGOBFtBGmBGZBCQBGwAExBFjBFbBGsBGABFNBDKBGiBDyBGeBFMBF5BGvBGEACcBGlBHDBGRBHFAV2BCSBGzBGWBG1BGuBG3BGEAFCBHIBFlBDiBG9BHEBHSAV2AFCBFCBG7BEPBHYBHKBHaAHjBHcBHOBGXBGBBG_BGwBHcBGVBHmBG-BEABGwBGMBEDBEyBHWBEZBGtBGCBHABGMBHlBHQBH2BHvBCvBGrBHfBGIBGnBHLBHwBGyBDXBHzBE8BHgBGgBHiBIEBG6BENBG8BIABG2BB4AMGANVABWBH5BHJBIJBIRAQUABWABWBHCBIGBFVBH7BIZABrAABBHVBIOBGYBHRBIYBITBIEBH-BEqBIIBIBBHSANVBGUBIFBIkBHnBHuBIgBGdBIxBH_BIlBIfBIvBIiBI3BIrBIPBImBCsBISBIUBGqBFkBIyBHtBEkBJCBGxAenBIqBFdBIsBIQBJBBI1BH9BJFBI4BIzBJIBIgACcBIcBJGBHZBInABWBHHBI9BJNBI_BI6BJdBIpBJTBI-BI5BHoBIgBHUBJfBFmBJOBJABGDANVBHcBHxBFLBIdBH1BJoBJwBJkBHeBJmBJVBFHBJJBHqBJrBHXBJhBJ2ABWBIDBJMBJsBKBBI0ANVBH4BJ_BH0BJtBJiBI8BIMBHyBJaBHhBJcBDWBJLBJlBJgBJnBKIABWAenBKQBJzBKSBIXBJBAQYAGDBF1BKLBIHBKHBJIBKiBCuBJZBJUBJHBJ8BKpAH-BIjBKsBJbBKhAUNBCuBKWBJ5BKYBJ7BGKBKpAExAWjBG0BIWBItBIRBK8BF9BKlBIeBHoBLDBKxBJ6BKtBK7BK1BG5BJyBF3BLABJPBFyBLDBK3BINBKyBKTBK0AGDBG5BHrBH6BLHBK1AGDBKrBLKBKzBLTBLfBI8BKFBKABKZBKoBLlBLVBKRBLXBKgBLkBLgBLmBKXBKGBLpBKuBK1BJxBLFBJ1BHuBKpBHkBL5BKNBLeBLxBKdBLQBJ0BL_BL7BK1BKEBLzBLoBK6BGvBKpBKKBLnBKMBKnBL2AGDBGMBLcBLRBJuBGyBK1BFZBIVBMEBMRBLMAFCBJDBMPBKmBL1BMeBIhBLJBK5BLLBMMAUpBKbBMbBKfBLBBK0AFCBI2BMhBLGBMGBMwBLyBK4BL0BMLBG3AQYBM1BLsBKeBLuBMuBLkAFCBLxBMyBL6BLqBNCBM2BLWBLiBLYBNBABSBJ4BNJBMnBLjBMYAFCBJqBNEBMFBNGBLEBM9BMDBMtBLSBNSBKPBMsBM_BNcAMQBJqBMCBGPBMWBH7BM7BKVBNfBNKBLvACaAL9BKbBGxBNVBMdBGvBNuBCuBK-BHPBNmBHoBN0BFiAUvBHsBNRAMbAIwBGNBL-BNyBG3BN0BK9BOCBMjBNzAIwAExAR8BMJBMQBOIBOEBOKBFQBOHBM5BIRBOFACaBN8BLdBHuBOWBNZBNlBMcBOPBOVBORBNkBK_BOeBOUBJBBN0AGDBOMBM3BMKBMoBOQABWAGDBEfBNaBNgBMXBN_BOuBOXBOTBOsBOgBO1BOcBOjBNbBOzBOnBJSBOqBOOBOlBFyBN0BEmBOYBN4BOaAIwBEmBNqBNQBNLBNtAIwBFBBPHBOkBO4BOmBPQBNOBLtBNrBNABPPBKbBMrBO3BN-BN6BKbBMVBPTBPfBOABLbBPeBPOBN_AExBMgBONBMiBPDBPPBPqBNNBNxBOfBPVBPwAT8BPsBMzBJIAUJBIhBO7BN3BPjBPoBP6BOGBPyBPuBPpBGxBOpBNPBM4BPUBPEAMRBGxBOwBOdBO9BH7BQABO2BQCBQJBPvBJKBPMBQIBPkAExBPmBQTBQZBNNBQGBPYBPNBNsBQEBOvBPnBQiBP6BKjBPSBQPBN5BQLBKjBQXBOrBQdBKjBPiBQqBPJBOLBQSBP3BNFBJ8BP6BPLBQlBPaBQEBPRBQ8BNhBP6BFBBQuBPCBQUBQEAT5BP8BN9BP_BQLBRIBQyBOyBQQBRMBQbBQ3BNWBQ5ARpABWBFKBOxBPZBRBBRWBDyBQcBP_BRcBLhBQhBQ9Am_AGDABWBQNBO8BRPBN5BRcBP2BPBBPtBRGBRkBP7BREBRuBPfBRrBROBRaBO-ARpAK4BRhBQYBRfAGDBDpBQpBRpBOaBR5BPXBM-BR3BQQARpBJYBRABR4AGDBCSBSABSGBRqBSMBSEBRZBRiBRbBLxBRnBP9BQzBP5ARpBHcBSOBSUBSLBNYBRyBP4BRVBMBBR2BSeBSHBQkBRsBQHBQvBR9BOSBRJBOZBSaBQoBSSBQOBSBBSwBO2BOiBSYBS0BSjBILBSlBR8BQmARsBPrBRtBSiBGKAm_AHjBJjBReBS-BTFBLEBTHBRjBS_BOSBTLBRbBTJBSpBQgBS9BTMBTRBShBQ4BTDBTNBS3BRKBTIBGxBR7BSrBTdBG5BSdBTUBTQBHBBSKBSHAHjBSNBTnBRqBTpBSyBRoBSPBSCBHjBTOBRTBODBOVARsBScBTrBTxBSgBT5BSaBTyBTbBSvBRVAHjBQ_BTPBR4BUCBTuBS4BTwBT9BS2BTXBRUBTZBGMBPhBT8BUBBS7BURBTDAmoBRXBUUBNzBUWBPxBT0BPzBPEBUaBTfBRFBPfBUaBSXBTcBRjBUaBTSBSFBSmBN5BUnBUMBT1BOmBUnBS8BTgBUmBUXBUgBRzBP_AmoBR_BUYBOEBU4BUHBUlBRBAmoBNDBUcBQDAOiBO6BTjBUyBU_BO6BUtBUdBNtAmoAFCBUkBUABUVBIbBQ2BTBBTYBUZBVSBSuBPIBP5BVNBPABSqBUhBU3BRmBVTBVdBU2BQmAmoBRDBU6BOVAmoBRIBVKBVDBVpBUQBUEBQQASFBKkBVvBUrBG5BUbBVUBUNBUZBV1BUoBSTBTkBO-BVxBU9BVQBV5BGxBN2BU-BV-BQaBTKBVCBRvASFAExBVPBVZBQ5BWLBVhBTTBVHBWGBQWBVnBUvBWHBT_BWOBUVBOGBU1BTCBWCBQkBVzBOaASFBSxBWhBVaBOGBVYBP-BVkBWnBUxBVeBWqBNYBVGBWtBUmBI2BWoBSZBWPBWMBWRBUpBV9BVwBW3BW0BS5BWbBULBWWBUeBTiBVcBWSBWxBU_BG5BRSBV3BUuBUeBRlBNwBWJBUiBXNBWEBWBBU7BXNBWNBWpBUmBXNBV7BSzBUJBWPBXZBVrBWKBXZBWsBVjBXYBTeBXBBVMBLaBTzBXKBVLAMbAVIBXDBWlBXdBWVBXvBUVBXoBWZBXXBU_AGDBVBBXqBVsBX4BXpBViBWeBXUBNNBXaBTvBUqBWiBX8BW9BXcBXzBYBBXiBX_BVoBSWBXmBXsBMBBWwBXjBX3BT7BXyBUZBSkBYPAOiBSoBYSBYMBUvBSoBXfBXQBXABYWBYABRNBYPAMmBGMBXOBX6BRGBYnBN1BYmAl2BN7BYuBYoBYHBYEBJIBYsBQBBXPBPoBY2BDzBYqBN-BY6BMmBW6BHoBY6BYCBUIBY0BJ8BZCBYgBY5Al2BXJBX-BVVBG3BYsBOoBYxBNNBY_BWTBH7BZPBW4BV8BZUBZBAl2BQtBZRBQxBZRBPGBZfBWABWaBGvBYsBUPBZRBMOBY4BQiBYsBVqBZRBYlBYjBIRArZBIaBYpBZMBV4BZOBUaBXSBZjBZ2BZyBYzBZABHuBZxBWDBYmAmoBXuBZpBQ9BZ_BXIBaBBO1BZTBXGBOzBZ_BWkBaEBNhBaNBZiBX2BaMBVABXEBW5BZZBZ-AmoBQ7BZvBJBBZ_BZmBacBFyBaeBaSBW1BGKBZ_BZsBagACaAKdBPwBYLBZNBZwAQvBVSBaoAMlBavBNIBXFBYTBaMBazBZDBWFBZVBa4BZIBZqBa4BasBZ1BauAExBR6BYmAQvBU5BaxBaqAF2BajBW-BZkAQvBSJBbIBbOBZXBXbBZFBalBbRBZ8BaYBY1AQvBNUBaPBa3BWzBYcBatBadBbaBbLBYIBbNBWzBbABXLBapAQvBafBbcBa7BGkBbjBbUBblBYiBbsBZBAQvBZuBbzBZ-Bb1BZLBa1BYdBahAr3BVyBb3BbZBKjBWIBY8BY5Bb-Ba0BaXBaLBa7BcCBbXBcJBb0BXoBbnBXrAKdBXoBWdBbgBb9BXoBaKBa2BcKBJKBbfBbBBbhBX0Ba9BaFAr3Bb6BcIBcZBcOBTmBbQBSRBcYBb8BbpBSRBcMBclBb4BLxBcqBcVBcsBWvBbFBMBBcgBaQAr3BJ-BcoBKPBccBboBayBMTBbvBZ9BcBBKPBcQBQDBcSBbyBcEBa-BZcBX1BakBbNBMfBZzBb7BczBayBdQBdGBYrAshBawBcABZGBdYBcHBZYBcNBb4BdQBa5BXTBauBdhBc4Ba3BdhBdWBY9AshBIwBbQBM1BcUBcdBb9BM8Bc-BcRBdrBdCBbYBdbBM8BdpBcFAFCBJeBdtBDyBdiBZ5BdkBd_BdmBa7BNTBddBbTBdDBd4Bc1Bd-BL9Bd-BbrBdKBchBNjBeEBb0BNjBd6Ba-BT4BcuBcrBdUBS2BeWBeRBUTBbIAQoBO1BegBTJBdvBc_AsJBTJBcyBdwBapBehBbSBYDBeJBalBesBeZBdTBenBP7BedBaQAQoBDpBeTBZ-AQoBX5BZ0BemBe8Bd2BdfBY1AQoBbbBeQBe3BT-BdzBdHBfEBfBBcvBfDAHjBePBe-BcRAQoBZoBfGBaMAQoBanBdaBalASxBb_BfVBZVBfbBV2BfRBdHBffBelBcRBffBepBemBffBeABaTBfeBJDBZ4BfrBZBASxBMxBfZBZkBfxBeHBeuBd3BfaBJDBfqBdOBZOBf1BeyBeqAMlBf-Be2BaMASxBe9BdSBgAAFBBaJBYmBgFBfMBeaBgJBYKBgLBVXBfJBYrASxBeNBfzBf9BVXBgDBfsBc9BgRBNeBgdBMUBgdBfYBfdBfwBPcBaWBdeBfNBFHAUWAPxBfcBfhBQUBgqBHcBfgBgHBboBgvBGFBXmBg0BFiBfuBf8BB4Bg0BY3BgjBEABg8BY7BgtBNRBhABfnBVLBhABHdBhCBPOBhHBRYBeIBf4BGhBhHBg5BbMBCQBg0BZQBaoBhUBf2BZEBevBhPAQUBNHBhIBgyBhGBhcBYBBhMBf3BfCBgpBhhBKjBhRBbkBhTBhhAR6BhFBPuBg0BEmBhpBbwBhrAPxBMIBg-BEkBg0BGMBhjBhZBhOBh0BNjBhyBhaBh-BKVBiABh9Bg7BhhAfHAZIBgXBiGAHiBIhBe6Bh4AQUBTJBiEBhlBF6BgqBeoBg2BiQBP7BiSBgoBiUBiYBg9BhJBNsBiVBQFBiXBiMBbuBhWBidBJEBh3BhmBikBNtBijBGjBapBitBQeBiwBdBBimBiMBKjBLPBhNBiTBhbBi1BisBi0AHjBhoBiwBhtBjABivBi9BKPBi3BhkBibBi6BfPBi8BiKBCsBihBGMBiaBcrBihBFZBjQBczBjSBDpBjUBeqAEkAT5BUXBhWAUWBZyBgaBG_BjaBZyBfkBhvBjeBMlBg2BjmBKbBjGBh8Bi5BhTBjpBjLBipBiUBjvBiJBjxBhPBjmBbEBjdAT5AK4BhuBguBj3BjDBjMACRBjiBcnBkAAEvBjmBd9BkEBkCBCSBjYBgzBjmBfFBifBPaBkCBL4Bj5BVXBh7Ba6BjhBkNBj_Bj1BjuAT5Bh2BkPBNcBkCBh6BjoBkcBkZBkeBMXBkCBjTBkiBKbBjXBkiBXNBiOBgpAUWBXNBjgBg_BkwBIhBjkBj9BRcBj8BhDBk0BjqBksBP7BkVBdjBjNBk7BkkBhfBjlARpBfyBkaBg7Bk0BilBkIBlKBlDBckBjRBk0BbPBlMBSIBhYBkWBkzBlUBj0BklBH2BjaBcxBk9BkSBlTBMBBk_BeBBlBBSbBlOBgnBlQARpBkdBlEBk3BdBBFaBlaBkXBlpBlmBi4BjIBkbBi2BlyBjHBlQAU9BjcBlMBl6BgxBlPBjVAEkBdQBk2Bk6Bl9Bk5BhKBmBBP7BjrBlWBh4BmIBkqBjoBl9BlZBlrBmEAFCBj4Bl8BmUBlVBlABkBBmIBkrBjdAU9BgGBl_BjZBmIBizBmWBYBBkLBhGBmIBkOBmSBmHAU9BlfBlIBlBBmsBjwBlvBkzBmwBmRBmgBkMAU9BlqBm2BmnBm4BmxBmqBigBmIBjPBmPBHcBmcBl8BYoBkuBjyBYvBl-BlnBmABnJBmGBm_BnJBm1BnLBmhBZKBnKBlzBl5BiuBmDBmrBiuBnOBkQAEkBiuBheBm6BjlBnUBluBm-BndBnjBmmBniBi-BcDBmyBmMBZbBmYBljBmaBnuBngBnSBm3BnqBnkBnhBj9BnyBnoBn5BTyBncBkfBneBNYBn7BmEBjKBnzBnWBnMBoEBliBfvBmzBoEBoCBnaBiDBjoBUaBnHBj2BZ3BoQBZyBn-BkmAQ2BZ7BmKBmZBkFBUnBoJBg6BlBBUnBoNBm_BaCBnrBnlBn_BolBoXBlbBoZBJKBobBnwBodBf6BofBhSBlJBolBnRBoGBmhBaVBnZBokBgKBjdBaVBoFBl4BmABo-BoyBhqBo0BO6BojBndBVbBoqBkXBVbBo_BjsBl0BpFBNYBpDBhzBpQBHcBpHBooBKDBl3BpOBjRASABPwBpSBiBBg7BpcBIhBpWBkmBphABWBQfBn4BhDBplBX9BonBpkAElBglBhWBpqBn3Bn0BhGBpxBpjBlbBphAK4Bp2BjhBp4BetBpaBjVBp8Bo2BpABjZBphBhVBkIBqEBprBpoBhKBqHBf7BozBjNBqLBpeBiFBqOAElBi_BpwAElBZgBqVBQ1BqBBp-BqDAElBUDBqGBqdBpZBmLBgpBphBRIBqQBjtBpgAElBRIBp6Bg_BqkBnEBmuBkBASABdQBoSBhTBqxBpiBg2Bq1BpmBq3Bl9BXWBogBqwBmQBgTBppBmQBqmBpPBqSBdhBqrBh4Bq1BieBpsBp3AU9BaDBqvAEvBrJBqhBocAQ2BmeBhBBrLBp7BrVBq8BqNBq-BhdBrABqKBrVBqaBqiBiUBq1BqXBqfAFCBhxBq6BVOBp9BriBhPBq1BFBBrHBqjAU9BqlBrpBS2BrwBrjBryBquBnsBqjAvLBl7BrPAQ6BXRBq3Br8BomBqJBigAB8BXVBsBBXZBreBsFBsCBpyBo3BgzBsGBiZBsIBbKBr2BrtAvLBmVBr-BsQBbHBqGBsWBrSBovBr_BNNBo6BkQBsQBWgBsbBYGBsKBsiAvLBKjBrDBpbBspBsdBoKBrIAvLBT4BpwBsxBsuBq9BrQAvLBqeBsYBs4Bs1BrbBs3BSxBsNBqCBsPAvLBqqBsSBiIBsUBq0BesBqzBpgBesBtHBtLBTRBsnBkfAB8BTRBtNBqOAQoBrOBr6BrjBtWBs8BpEBtVBnqBshBtRBfABqMBtcBqwBthBtUBtkBfIBsBBT-BtmBs3BUGBrhBrTBtSBS2BsrBp_BfXBKbBtrAFAAFjBr9BtYBhPAsJBZyBt2Bt8BIhBpnBpzBhvBt_BpYBhWBuEBrrBrTBuHBtABqbBgzBuKBt-AFjBp5Bg2Bt_BsaBr-BuTBtbBpTBjNBt_BqFBuVAFjBmjBucBVFBuSBudBm9BsEBkQBuaBuXBpfBuZAFjBrlBufBCIBtuBseBt_BfQBrXBg_BuwBunBqRBkBBt_BrzBuGAFjBtEBu6BmOBuuBsvBgpAsJBV1BtKBupBV1BuPBV1BpKBuzAuiBg4BuhBWHBvHBiiBu6BWHBvJBh4BvCBcbBvNBJKBtyBjZBvVBG5BvPBubBt6BhTBvVBueBvfBg7BvhBujBuCBguBvlBu_Bs2Bt3BQ1BvTBvBAuiBurBvjBvFButBvPBuxBukBkfBvVBkhBvRBKPBvPBu8BkIBvVBtGBuhBktBwCBq2Bu6BXNBuBBsOBhGAsJBXNBvuBiUBwLBsRBwGBaABwRBtXBuyBvUAvLBG5BvZBuNBwXBu1BqnBupBX8BwNBt7BstBtiBuYBu3BwiBuPBZQBwgBvgAvLBv2BvnBhDBwPBnBBwRBu5Bv_BtDBt1BuSAM6Bt5BwVBvBBw3BRdBv_Bw7BtfBkmAFBBdQBwpBvkBw7BwjBuoBu3BxFBwZBwKBxFBt-AM6BsXBvyBxIBmXBxDBuZBxOBwcBrEBxRBkDBuVAM6BkHBxaBd8BxWBjRBxBBLEBxTBxYBsyBw9BeGBuLBrsBvgAM6BpVBw2BNjBtQBxAAM6Bv6BxmBv8BxtBr1Bx1BwBBuGAWVBTABxQAEvAGqBk1BuSBx6BnvBvABwOByBBvqBs9AFAAWVBlHBx8ByIBf6BxvBlbBx-BvcByABJjByGBtjBx9AWVBmpBv3BxAByXBuIBuvBybBxoBuJByeBt-AWVBwsBwJBuDByjBxfBjVBx-Bv-BuVAJlBeiBv_BytBsDBwtBhKAHEBPwBxjBx9BywBxGBu2By3BP1BxKBuDBy4Bt-AJlBuRBuGBzBByxBylBvoBzEBy2AFABzEBy5BwdBu3BzLBzABWcBuSAJlBviBw5BwOBzTBvmBzGBwuBzXByUBwkBy7BeLByvBWzBy9BzHBWzBzQBgcBzDBbuByfBuvAJlBwwBzgBtxBzSBXDBzcBxHBzeBx4ByvBcLBzABXoBz3BXlBzDBcXBzSBX0ByOBjhAHEBX0BziBzaBX0Bz5BmfByyBigB0BBZSBz9BmlB0MBxsBz7BzmBz1Bx0B0QByrBx8BpcBNvBvEACRB0XBYtBaoB0bBKwBXmB0eByoBeqB0bBrKByZBH2B0kBrWB0mBG_B0oBy2B0oBpNBxpBB4B0uBtrB0bBzUB0qBEAB00BioB0WAEkBVJB0gB07B0NB0dB0-BjBB1AAR0BroB1DBpYB0vBocB0bBfUB06AR0BzsBrPB0eBvMB1GBILB0zAEwBiNB09BpuBnVBtBBVLBpcBy1B1XBvOB1eBGxB0tB1VByRB1DBOGB1iBqTB05BzVBGhB1cBYBB0ZAF2B1VBqUBkEB1sB1CB1yB1VB1LB1qBCQB1sB1OB1MBaHBzxBy6ASAAVIBw4B02BEkB2ABkxB09B2BBzFB1aBPuB2FBjnB1AB2IB1IBovB2MBPdB2OBXZB1UAVIBxPB14B0xAQ2BR-ByCBs2B2MBr5B2ZBCsB2MBlSB1PB2bBDyB1iAVIBkKB2HBldB2UBNYBouByDB1rB2mBgWB2lAVIB0PB11AVIBm5B0IBPaB2MB13B2DBFHB28B0iBboB2MBkoB2tBKcB2WBgwB1uB2ABgwBw_B0nAQ2BgwB2oBgwBf_B3CB3OBGxBkyB2EB3UByKB2hB0aB3YB2dBs9B3KBotB2HBM8B3JB3cB1-BzNB1vAOCB2kB06B3oB3dByVB3fBHNB3hBxiB3wBmtB3qBxnB3jAOCB22B20BNjB2vB2eB3UB29B26BNcB3fB17B3aB3nBL4B3SB1bB3UB3GB2HBTJB32BTJB3WB2_AQ2BekB4KB2NB23BTRB37B3eB4QBRxB4SBdsB4UBz6B4cBlLB20BnfB4WB3tB4YB1kB4cB3pB4DB2ABTtB2oBTtB4GB2LB4YB2qB2OBn9B4SB3zB4oB4YB2zB3qBtqB4SB25BzZBPOB4pBgeB4xB0TB4cBMaB4SB3EB5CB4lB2lBt4B1ZBuMB4HB5JB3MB0rAQqBoWB09B5JB2QB2wB15B5QB4ZB1AB5TB1UBuQB3sBzdASABuiB5OB03B5XB01B3_BMXB5fBVSB1iAFjB34B06AFjB3-B48BNsB5nB5BB5IBPdB3lBxXB1vBvLB5KB0wB2iAQqBV1B5hB3XB54B51BcrB5fB1fB5ZBWHB5-B4PAuiB4fB5sBWYB3jB6JB3BB5MBzRB6FB0LB6SBl2B6UBgNBczB6DB3xB6SB5rB41AuiB5uB2KBQUB6ZB4CB2-BF6B6ZB5DB6SB5FB5IB19B0zAQuBdQB0DB49B6tBwFB1yB6xBq5B0dB60BqIB5lB0nB63BzMB52BYaBdlB0gB67B6sAshBzCB6zB7DBycB5VB0xB6xB2gB6kB1rB6xBskB1PB7OB7HB2eB7RB4tB6hB7UB7CBrnB7SB3eB6xB1FB7FBrqB68B6CB6xBrvB7AAshBgiB0WB6xB0VB4oB7oB5HB7nAtMAH-B7CBYyBz_B03AQuBYyB3JB70BwSB7FBiuBwIB6gBNRBYaBiuBraB3tB73BwUB7MB15B8CB6XB0jB8GB6BB6YB73BveB7qAtMB7PB7tBn2B7yB2EB8MB8HB3CB8VB8KB8IAtMBvxB8OAHjBabB75BStB8TB2_B73BVmB62B7uB2TB8gB7pB8EB7JB7uB7sB7qB5JB72B5JB6sB5JB77B5LB2LAB8BZyB8AB5eB84BP7B8iB6lB88B8oB7QAFjB0lB65B0rB88BQ1B62B9DB64B5vB27B9HB7aB8BB9KB8ZB8XBuiB7gB8LB9UB8xBpGB7ABuqB8WB1bB88B7dB9CBVgB7VB79B88B7jB9JBglB9iB6wBu7Bw1B9mB1TB7AAx4B2CB9FB7zB9vBw8B7QB9zB6HB8_B9zB86BzyAUdBP1B8-B7NB9zB9oB5wAU8BwQB6zAx4B2YB8rB2iB-DBuUB7nB-GB9cB83Ax4B4nB-IB0aB-DBTqB62B-QB-OB7WAx4BrqB-WBbeB9uBWzB72B-aB6PB-PBW8B-gBzwB-lBx2B-cB9tB-WBqyB9uBmCB-tB89B-vB9BB-MBduB-vB8DB9xB8UAM6BaHB-rBd_B9-B8FBxrB9LB78B6wB-_B9VB8IB_DB-gBxnB6sAM6B7mB7qB_KB9rB-FBL9B9SB9dAVcB9wB9MB4AAGBBiRB7AB_TB2JB82B7WB_aB96B1_B_XB-wB62B_aB-BB9NB_kB6sAVcB7EB7QB_pB_bB56B-TB_sB_lB_WAVcB0HB_VB5mB_hBaOB_rBn2B72AVcB-bB6zB_8B9PB87B__B_RB83AVcB8lB_-BttB_oBZmB_xB_2AVcB8qB-3B8jCANB8uB-SAF2AMcBYwB62AMgB9EB_1B66CAYB_tB1JAMcBW3CAXByNB7ACAcCALCAbBf6B6sAMgB_0B_BB-CCApCAAB97AMcBZcCAhBzfB7QAMgB_LCATAOiCA1B_OCA0B50B0zAG0B6yB1PCA-B61B1yCBBB5dB97CBEB_EB3CCBHB3JCBHCA9AG7B_qB0WCA-B5kCAaB0rCBRCAuB1_CBVCAlCBUAG7B1xCBAAG7BykCArB27CA-CAOCBTB03CBiCASCAPB6lAGkBgwCBNB3RB-9B0xCBqBK2CBsB74CBdBM1B0tCBwB-2CBkB2ECB3B-YB79CB7CADB6hCBwCBSCBgB4ACCBCBWB3mAQuAO7CAxCBDCCJB-iCCAAO7B10CB0ButCBLAO7CBfB_cCB9CCUCB8B49CBwCBjCCDB5mCCbCBnCB5B2_AHZBjjB0gCCjB4TCBABIoCBIB1bCCmB-yB4oCCsCCNCB9ANVB-HCBoB1rCCmBj7CClCCyCCZB5wCC2CCwCCaANVB-RCC0B15CCmBxcCBQCC_CCGB69CDDCC9CC7BJ3CB2BJ3CCqB2LCCmB43CCuCDOCA9BKJCDHB6CCCmB6fCCWCC-B9nCDVCA8CC4B59CDgB3VCDiB3ZCA3AHZBvSCDkCDXB6YCDnBXxCBDAHaCCgCCdB0nCDsByYCDBCBvAHaBxlCCoB-fCDiB6cCDmAHaCCVB_uAF2CDsCDaCEAAQuAHaB4JBMhA8kBc_AN8Bk-BKlCEJBXrCELBnDCENAAuAArCEKAN4BKPBrDCEOBQDCELBz0BRtCEZBRGAPkBmJCESCEUBXrCEgBmOCEICETBc_CEgBLOCEiCEpAUeBwYCEsCEkAUeB6VBPsCEeBN-CEgBsqCEwBQDCEgB40BckCE1BPoCE7BzYBjHCE-BQiCEgB47CFCCEoCExBltCEYCFIBPuAKHBIhB_fACZCFDBPaCFOB_9CEdCFMBQUCFOBs5BViCFSBNcCFZBxWCFcBkmAVaBdZCFWCEjBhvCFiB_ABpOCFgBlbCFnBcuCFqBjhCFsBXiCFuBg_AVaCAZCFHCFlBguCF0CFoBE7CFyBh4CF5BdNA-8CF8BgpAVaB8QBa1CGBBiUCGDBfMCGGBhPCGICF_A_SCGKBhTAVaCFVCFbCFXBhDCGRBgmBlzCGPBg7AVaCFaCGFCGUBhKCGbCGJCGeBigAVaBb2CFkBgzCGkBcjBgnCGZBJBAOIBZyB81CF7CGiBQ9CGtCEMCEnCF3BN-CGzB9ICE0CGxBNhCG4CBFA9mCGrBFyCG9BzpBIGCHAACaCGzB8NCE9CG7BOzCHHCFBCFpCHKBH7CGzCCQCGTCG2BPoCHRCDHCHFAOMBq5B51CHYCGzBxyCGmCEPAKOBwyCHfCEaCHhB7LCGqCHPBHoAPwB-sCG1CEpAPxByuCHjCEfCHuB0pCHnCHUCFECHyBcYCHYCHqCEhCHsCEkCHyCHbCHoBHuCH6CDwCHOCH1BQ9CH6CBcCHTCHtBh_CE5B6hAWQB1WCH8B2LCIOCHvCIJB1bCISCG-CFRCIABEkAKYBuACIMBNRCIbBVgCIQCFYAr3CA6CIUCFNBciCHzCGYCIZBFHCIbCAgCG6CIFCFdAr3CHICH0BboCIbCGECHJCIvBMXCI1CHXCIqBF6CIbB8cCI3CI0Ar3B8fCHwCIeCJCCFfCI8BGhCIbCGcCJABVLCJKCGhCI4BH2CJOCH_CJQBG_CIbCCcCIECGnAHaBx7CGdCJUCFzCJaB55A-aCHFASfCJfCGvCJhCJICGQCJfB68CJiATACCtCJMCFmCJpCFxCJnBIRAO2CIPCIuBc_CJ0CF1CJYBXrCJ4CF6CJmCJdBJICJ8CJqCJyBJBCKBCFLCJ_BJ8CKBBiaCHFAGbB4LCIdB49AVvCITCJcB3CCKQCI7CKHB6lCKUCGNA-DCKLAVvCJ5CGwCKWB1rCKcCJ9BAECKbCEWCB4CF2CKTCKlCGXCKnB1bAUNBZyBRyCKLCKtCA_CIlB6hCKxCJtCIzBhGAT4CHrCJ2CK4AJCCKRCJuBguCK5B-ECJEBhKCLBCKdCJ-BgzCLFCKiCHECKDBkBCLJCHDA-XCJiCLOCKKCLMABSAQZCJbCK_BhDASRBTGCK7BhvCLaCKqCJ6CLdAtMB4bCLDBigASRB6KCKSBhGCLmCLfCKeBgzASRCDACIpCKfBhTCLuCIXAY4CLxBg7CLzCKCCL2BjNCL4CKvCLUAMnAtMBc7CLcBguASRBggCIhCLZB8nCLrCLHCLpB8tCMJCKjCLUALpBIhCJxCL6ACRCMQBk8CMGBPOCMVCJHCMTBIiAQ7CLjCKzBNRCMQCErCMXBNsCMhCJPBboCMQCLvCKrBPuCMoCL0CHFCMsCFtCMPAQ7B4wCMCCMgAQ7CE8CK3CMrAQ7CFGCLgBQUCMQB6nCM0CMYAQ7B6pCMfBhKAP6CLXCM4BguCNGCAdCMOCMbATrBK1BuFCNABigCNKB5UCLQCL-CNTCL9CNNCNTCMSCEpAMgCNHCLwCNcB5RCMjCIGCAcCNbCEkCAcBU1CH5CAcCH4CLUAPrBoxCKOCFECAkCLTCMbCNtB6aCNRCNjB1HCNyB3CAWLCNeCMqCINAR0CFjCNEB5wCN7CMtCLUAV8CN_B1pCLYB49AWLCDlCNIB79COLCOECNNAS2CK6CLkBkQCOSB5YCN2BkfCOWCMeCLoCFmAO7COMCNfBhGCOaCLKCNVCORCOeCKVCGnCOmCMwCOlB31CNvCOVAO7CA2CONB49CJsBdRCOJB5wATACOfCN9B79CO3COnCKsASVCN8CM8B79AMRB2GCNiB4ACPCBx_CPEB5mCPGCIgCOYCPJCO-COICOxB5wCPKCMmCO9BXhCOtCPFASVCO4CPAB49CPGCItCOUCPXBcfCPWBkmCLWCO0CPQBkQAQZCIDCLsCIVAOSCO_CPpCIRCPrCNLCLLCNZAl2CPsCMKBhvATlCNQCPeBkmCP3CPTBQDCNKCNYBc_CNKCNrCNzCNTCN5BXrAP6CObCO1BQ9CQHCOQCQABLNCMaCKTAV2CP0CNMBgzATFCQSCPxCQUAIwCBCCP5BlbCQVCO8BhvCQdCOqCQYBJDCFQCL1CQiBvWCPICQcBOhCP_CJ7AO7CQWCOkCJ3COpBYSCKLCFnCQrCP2CJfCQ1CNJCDvCP8BRGAQICQuCGACLUAIoBbKCNoCRAAV2CC3CQoBG_CRBB-LCOcBQUCRJCQ7CG3ANzBIhCKGCEVACcCK-CPlCG8CRQCP4COBCGyCRYCHNCPtBRGANuCLCCRaCRXBDVCQFCEaCRQCCzCOgCRmBDVCQCCRTBbKCL5CRtCHmCRpCRfCRQCE4CRHBHuCRgCD0CRyCRPBSJCLPCQ_CNzCRgCHeCRiCHLCRQCHiCSCCHQCSECRxCO5CE_APSCRVCR6CSLAH-CIkCRLCE2APSCBPCSSCSPBsgCPhBH7APUB6TCPMCSaAPSCEzCQbCHpCSfCQPCExAH-CD8CRWB5mAWGCSNCSKCOCCEWCAqCPaCStBnqCRsCJNAAHAJ4B_UCSsCFTCS1CFPCSZCJVCS6CSVCQJCFdCS-CPwCQvCS0AJ4CRKCTACI5CTCCQhCTFCRuCRlCFYCS6CI2CSoCJRCTQCSkCFNCS6CGSCSWBNsAJ7CDSCTICTTAJ4CJLCTSCS9CTfCROBPOAJ7B9lCSdCFvAwOCSrCSwCOVAwOCS_CThCFzAwOCSvCReCGVCTyCQeCF4CT2CTLCFmCT5CNlBQDAOmCPHCToBHuCT_CTzCP1BRGCT_CTYCTdBHoCUHCT3BN-CULCR9CGOCNsCUOCTOCO6CNdCJgCQTB1bAViCUACShB03CUZCTvCSOCO2CAtCRDCMbB_XBugCR2B2ECUZCR1CUBCUnCAtCKZA9_CQzAMgCUICTwCUrBgSCS8CUcCUwCRdCUFCPBAenCTrCT0CPbAenCUECUXB2LAT_B1tCU1BJIAQVCU8CU5BPoCVHCTDCR-CQACRFCUWCQXCQGAV2CVACVRCP9CVTCTVCQ8BHbCU4CVBCVZB45CUmB2_AWeCVUCTECEaAOCCRZCTZCGyAOCCRGCUqBJ8AVMCScCUbBJICVtCHSCVnCG8AOCCD_CVJBQiCVtB6jCUyB2_AVGCVmCUJB03AVGCCCCTsB4AAVGCV2CVcBPfCUVCUTBP_CUVCJlCWHCWLCNhCVrBTDCUVCNUCVNBXrAMcCEmCWRBNzCWTCWKBQmAMgCUeCS4BRBCWeCIoCWgBO-CWiCSzBVDCWiCWUCUQCNzAMcBDpCRSCWWCWpCWcBRjCAtCWnBRvCUsB4iCKaCNsCAwCVbCVVCW2B9ZCVfCWSBq5CW1CWICHaCW4CUuCW6AMgBEwCVFBQ5CXJCVYCXECEXCXLCXBB5yCSGBN5CA1BFiCWvCWoBk8CJTB8XAUeCVICWOB-CCXdCWjCWDB_2CXhCXDB_CBXZCXGCG_COFAUgCG0CWZB--B2cCWyB_WAUeAK4CWNCW9B9jCXzCQMB9dCX4CWqCW5CUjCXsCWuCXRB9_B2cCUtCXqCX-CEyCX5B-PBYGCXpCIYCYGBYGCXYB-ZBwoCYBCXvButCYLCQlCX6BZQCUPCX9CXcCYYCT9CYQCXQCXACYCBKVCYPCX3Bl2CYECYMCYbBisCYmCYWCImBZ7CQ4CJFBUXCT6CIiB08CYgBCQAKSCCSCYSBB4CY2COwCUfCFTCHhCPoCV3COVCPOCYjCGfCPOCXxCFhCPOCX1CVjCF4CPOCQkCJrCPOCRvCOhCZPCYuCZECPVCY0CGaASVCWfCXjCFrCZYCXiCU9CGjCZcCZNCL-ASXCRuCQyCZiCZcCYxCGVCZnCYdCZpBX8CZhCORASVB_4CXUCFzCZwCTkCZfBYGCZrCZUBCICZuCGnASVCI_CV7CGHCZ9CZ1CZBCYcCY4BjNCZjCAGCVvCGCASVBFRCaFBkBCZjCY7CWkCZbBs_CZ4CZ2BefCXuBB4CDsCK2CY8BNcCDsCCKCaJBF6CDsCEHCaXBxUB_YCZWCakCIcCamBxIBTJCZ7BxLBTWCaNBx9AO0BVuCajCaqBsTCavARBCX0Ca2AFBAHjBDNCa5AO0BDpCYVCJiCa6CRuCZTB0JCa-CMNCX2ByzAO0CTRCabBxwB_6Ca9Bn2CaUBulAO0BEeCbPCYUCbVCJDCZyBvUCbTCbHCZKBwuAO0BFBCbACL-CbCCaICbZBw6BttCbRBv4AO0BFZCboBMXAIDCRRCavCbuCLbCafBGhCbuCRoCaRCRIAqsCVqCbzBCaCb5CUMBPOCb1CaCBNcCcACXbBVLCbuCMpCZaCb4BB7CYICRMAqsB-VCazAH0CcNCcBCbtCcRCcEBhvARHCCnCblBiUCcXCb6CcZBhPCcXCR5Cb3Bg_CcXCWGCbIBigCcjCcSBlbCcnCYqCHYAM1BpvCcPAM5ACcCcOCb7BIRAM1CD4CcdBG3AM1CckCbdBPoAM1CSFCVzBOzCc9CSRCV_B2EAJBB1dCapAF2CdFB_iCcPAU1CccCc_B0nCdJCcyCc3B0xCdJCcgCcICWAAenCc2CdOB0rCdJCc6CWVCFNCHyCUiCI0CH-CbECFTAPxBe5CavAKyCTcCZ_CJJBh1CcoCJVBgrBOBCdHAKyCaiCczBjNATJCMRCa2Cd3COACdaBg_Cd6CcLBhDCd-CX8CXHCNNCeBCdkBkfCeBCbsCQcCVpB90CdSCd2CeLCdhBhGCd3CdNCdDBgpCeSCPPCbMCeKBmXCZoBhKCeWCcrCL-Cd3CDECd8Bh4CegCeXCchCejB3rCebBigCekCeeCeEB33Cd_CecCeuCeCCYFCQUCexCeGBkmCd3CMBCd1BkBCd3CEDCZACeHCV1CbcCdeBguCd3CM_Ce6AEvCfEBFiCeJBG_AJNCd7CeUBF6CfMCduBEACfQCcVBQUAJNCMzCfGAJNCSnCeYCfLAPSCTnCfYAPSCJXCZeBPaAJNCd0CeNCHBCPvCfKCR3CPvCeQCEaCPvCasCftBsJCavAI8CPvCYZCeDCEKCf0CZGCHQAOSBC5CfyAOUCRCCf9Cf7COjCfCCG3CgBCZQCfwCRuCZDCV4CgFCf5BHoCf-ACcCfvCRfAOSCdRCeiCVsCgSCW8Cc7CgKBctCgMCfqBYOCdHCfzBYRCgABlhCghBoBCgjBFJCglCXOCHVAOSCc-CfOBGvCf-CfhCe-BMXAL3COXCfGCgyCdCCdrBCQCgyCdnCdHCgyCdqCfbBEACg8CgoBNsCgyCfeCfmBFQAJCCNDCgUBF6CgyCflChJBhPAU3CWQCfGARzB1HCZlCNNChPB4_CcvANYBxCCfyChZCdKCfGANmBbKCXmBQiChcCgTCgsCc4APxCZ-Cg-BJIChcCddCWrBc_ChrChBBQ9ChcCgrCg3Cc0BgrCg2ChpCV8CfACgGB6hCWTCe2B0nAMgCe9CXfB27CA1CY_CiCBtgBdVCa2AQ3CcYChNBtIBdhCbhCNNCiKCaaCemBr7BdoCiJAQ7Cf8CdHAQ6BmXCZJCgDBqKCiXCevBsLCeaCiPBtCCeaCh-Bp7CifCesCikBDyCicChtBp0CMyCigBsoBxeCeyCYnCiuCiyCimBqsCivCipCi1CbWCiZCiKBE4CiWBeSCjABdFCjCCfFChFCiaBKVCfpBEkAJwCgzChFCjLCh3CiTCfPAHaChECiMBB4CjLCaQCdWCjKCEGCjPCjYBFHCjWCiFCclBPaAH1ChMChlBDBB3ICbwAIYB7vCjnB3LCjqBg1CdHAIcBK2ChUBboCjvCdxCcPCjzChwBkfAU3BEmCPkCh4BiUCj5B0cCcPAR5BKqCa2Cj-B0fCiZCkECb-CLlAlYCj0ChRCj-CGpCj8ChOAlYCZxCjUCL7CkRCfRBh4Cj-BZeCkGAlYCdVCfiCj4CkbCfBCitCLdAlYCMFCkACkECayCkMCkKCkOCjQBGhALQBCuCi3BEkCktCjpCdHCkxCVMCkhCM9ALNCkFCcPCk0CepBPaCk7CgbCkwALNCMiCk6ALNCSgChFCktCM3CkPBCQCktCM7CkdBMXCkxCkLClGCk4B1RCkAATSCBzCjGClVCViCidCeqATWCWCClNCQcClcCelCjcBiUClYCkWCeVClgCi6CE6Aw3CSmCfyAPNCPZCleCHpAw3CLnCjkBJBAPNClZCk2CE2Aw3CldCgwCSaAw3CkcCl7ClwAJ4CERCgeAPNCfaCkrB15AV9CkCCdHAWABM1Ck_CVgAUpCluCl_B03CmICl2CYaCIVAUpCl6CiGCSpCmXClhClvCmSCmbCloCINAUpCl-CmZB0nCmICmCCdLCmmCkgCmVCT7BCSCk1CmrCT4ACcCmQCmkCTpACcCmUCf2COhAIMCUxClJCGaCm5CkICTtCR8CkvB2_AVeB4dCfGAGBB_zCmuCm3B2LCnDCdZClzB0aAT4BftCavAT7BJDCfsCK0AT5Cm2CezCKsCnWCmcCmRB2ECnPCVECmKCneCg9CmGBIRAQOCmyCjgBNhAQOCnXCi0CVWB_ICnRAWXCSYCjuAIMBgsCkTBBqCnyCVQCgYCjhCn2ChhCn5CmtCh7BNRAILCn9CnBBF6CoACBxCbwAIMCG5CfGCoECIyCm7BDnAIMCVyCnNAIQBEvCm-CcCCoOCllCoDCoVCfUCLZARZB1hCkDCobCmYCnnBkmARUBCICn7Cj4CobChsCmvCoaCC3Ck8ColCoqCjJBJ8AwKBFBCoTCdAANDCKmCliBGvCowBYBCjxBXrCo4ConCnJBRGCo4ChzCoMBFyCpACjbCmdCdEBryCoyCdPBrNCiwCWECpLCn-B49AU_CVuChFAU8BrdCnRCpRCoPCh0B2iCpRCo9CnYB2LCpbCgXClaB27CpfCmgB79CpRCpBCnjCpaBryCknClGCobB-6Ck6CoeCoWCksCobCbYCn0BIiComCpxClKCobCjFCp1AK7CjjCpZCe7Bu7Cn3CphCeHCqBCisCooCecCqBCokCe3CqBCizCYrCfDCqMCoCBhPATNCfJCd5B9KCmNCljB9KCqGCo-CeAB9KCqKCQcB9RCijCeRB9RCqRBhTATNCkqCo2CqlBuiCqaCpdCqPBo8ClUB9UCqhCQfB9XCqVBO6CouCqYCXCCq0Ci8CqvCHaCqkBg7ATNCi_CiZATNCiBCogCqfB1HCq2CqSBu7ClQCp1AlzCrJCmqCqbBPOAORBV6CqXBGhCrRClWCp1CrVCjfCn4BNcCrVCkSCoQCrcCp4CjVBzbCrTBCQCrVCjTCreAJlCgvCmzCfSCroCrZCqDCHLBiMCnzCoQAI8CrwCqCCl3CHVCr0CqrCnrCRfCr0CgQCG3Cr0CpPCV4Cr_CgJCGyCr_CrjBIRAOdCLGCrqCVwBirCr5CqOCr-B7_Cf9BirCsACsEBnfCsDCG8CsSCsGCGsBi7Cr9Cr3B8SCsRBn2CsWCrvBn2CsZCHBBiMCbUCgeAOdChoCpoCslB8eCpgCr2CsBCstCoZCsdBStCshCHQBiMCrmCp_CHGCrwCWYCheAOdCrpCrEBG_AMBBK2Cq9BCsCtCClTCg0Bo1CtEACRCtCCrtCsvBPaCtCCaeChFCtQCj3CgxBaaCrgCtFCtWCsyChCBVlCtXCtLCtcCtaCtPBVpCrKCoQCtGCtHCtSBVpCtNCqHCLlBb1CpJBjhASLCo1CpGBgpCtvCtdASDBbWCo6CLhB-dCkGBbiCorCohBbqCttBg_ASLCrDCraCt9B-mCpWAT5CtwCncCV8AT5CnMCs5AUrChTCavCqTCtUBH2CqmCuSBG_ATNCfXClGB5qCpMClOCuaCtgBNcCrCCt0CugCueCucCDfCmDBRICeMCp1ALBCunCnUCE2CunCqeCHpCunCqNCH5CuxCs1CuwBNvCujCSaCuHCuoCryAPFCnmCuDCu5BJDCuvCIBCu6CuyCNsCu9CsuCtqCIGCvECskAPMAT5CehCu8CvOCnbCsKBJ8APFBELClsCvRCu4Cu2CN1CheAPFClICsrCvNBkUCvXBVXCvMCuqB1HCu1CvDCN4CviCYiCvqChICoQAQnBnGCa2AREBCuCrHBjuBfXCnICqsBk6Cv2CscBm_Cv2CsTBn_Cv9CtKBkFCv9Cv0BlJBtaCwEBlBBtaCusBmHBtaCv7BndBtaCv-BoYCwPCwBCvvBJKCwHBmaAQoCgPCvxCwYCt_BmMCwbCt8BorCweCwWCwCBTyCwNCv_BtoCiZCvyCniCqoCwFBT-CwiCwUCbkCrLCvyCaMCwoBt0Ct0CwUCGlCpTAUZCvzCnRCw6ClrCmKCw9CgCCtOB4ACxACwQB3NARsCXXCw8CxHCrOCv4B49Cw6CQICuNCxOCv3Cr6B79CxRCwlB5mCxRCxFB5PARsCqnCtxB6lCw6CwZCw_ARsChkCxQCxiCvICrPB5wCxfCxLCxTCxNBT3CxBCvJCxDCxtCxZB5iCxxCwiASAARsCgmCxhCbnCxJCAKCx1Cw9BFrCavCA-CtpCxnBPaCA-CmFCwrBCsCBmCuVBZ-CpICwiAMlCpICwKBZqCpICxWBZVCpICvFCNzAMrBK2CvnBY1CyVCvkCyYCxPCpCBapCpLCyQBaFCpOCqxBYrCpOCyaBZGCpOCydAU9CxgCcvCyYBECCfyCywCxmCxMCyRCiyCysBxnCymBY9Bm0CypBalBm0Cy4BStCy6BZJB7fCy9BZkBryCxICgeCyYCvtCs5ARoBnbCkDCxbCwcCtyCxlCxyCkXARsCpYCygCzNButCt3CMDARsCpcCxrCLlCzdCw2ARuCjDCkGCxHCiSCyHCpDA75CuICvTBGKANdB0RCheCzuCs_Cu_CdbB24CzRBF6ALGCDtCfGCz4CyCCy1Ck9CzTCvMCz4CuCCruCuTCzhCvZBEACz4Cp7CoQC0ICz8CzfBkQB9RCvMB5XCzyC0DBjhBu7C0MCsOBPoAQYBV1CyNC0ZBCuCsNCHYC0cBCTCfyC0gCz2BMpBV6CzFBM6BRMCyKBLqBWHC0eCNsC0cCPdChFAMVCQnCcvC0vCy0C0NBNhC01C0GC0rCirC0iBQLCyuCheC0cCvWCgeC0cCsnC00BQLCsqCzoBMYBqZC0nBLCC1HC0qBL2BW8C1MBK0BW8CvkC0gCs8C0xC1WC1PCagCsYCyACrwC0WCJiAIjBNHCyjCeHAIYCofCzzCd9C1lCt0APRB6RCcvAPdC1mC0TCIBAx4ClFCupC1uC1aBGvAPdCmjCtAC1xBzhClsB-hC06B2_AV0CnqC0XCGjCv2C0QAScCa7Cr1CxvCFhBfAC1jC2LCseCiZC2HCnfCkAC2RCuMCzYC2UC1qAOvC2CCHYAOvC2VCvfAMHB21C12B15AVVC2aCNWB5gCfyAQBC2kChVCmbCvCCkXAUpCzeC2DBkQAUlChXCzwCroBbKCgeANPCjtChYBzXC2sCovBzbCzbBN-C24C2vCcsBzrC2hCc0CroCpFCuJB6lAU3BzoC2_CpQBhdCwBAF3C2zCpTB_KC1fCL-AQxBCuC1SBqwCtsC0QC3XAH-C0tCiQCtsC28BrjCtsCyWBsPC3kCwTC3dCxqC2wBtRBbGCZdC3JBrtC3tC3lBp0C3xCwuC3XC1vCxCBpkAQvC1zCvuC32Cw2C39CpkBqKAQvCzXCvfB2bBqZCzCBsFC4CC3-C4JC4AC4IBzoC3oCt-C4MBsiBb1CtjCzMC3dCqUCdHAJZC2SCfYCnHC1_CfPAVcCp0CreCANCznCxdCrUC4iC3FBCsC4ZCp-CygAHLB-qCkAARMCjwCa2C4vCeTCzMC4vC15C1nBh4C41C0kBhTC4vC3CCL-C48Cw2C4vCjXC4kCc4B_DC3NChiBxxC46Cc0B_NC4nB0aC2yC49CMbAKoCoFCdyCDGC4dCdsBVXCwBC5RCyGC5DCY5CDWCwfCdvCvpC5TCulCkAAElC5aC3vBjuBzwC0QBqpC3VCNzAMHBcCC3ZBCcAG7CcKCgeC5tBCuCyTBJoC5xC02C3rBOzC50CiYCcvC58CxSC56BIfCBOCxuCyDBNhC5_CzUBJ8C6HC5vAMLCYDCvkC50C0_C0xC6PC5JBJQAG7C1CC5-C6VC5MC5wCgdC6XCggC5zAG7CmnCheC50C5lCzsBHFAG7Cx4C6cBStC6OC5xC1XCupC50C0SC34BH2ByqC5rCLtBlxC6ICztC5dC5GChxC5dC6LC4_C5VC2iBdMC0QB7lCrtABYACvAAuAABAA3AW6A9iA-DABFAAkAAUAD0AD1ACZABYADEADCA9aAR_AExAAdACbAAeAPeC7HAW6ARTAnrA_EC7EACwC7IAAxC7KA9_C7MC7OAArC7QADDAE1BBrCELC7YAAKC7aAP0C7cABqAPQAN8A9rC7hC7GC7jC7lA9mC7nC7PADRC7SC7sA5EALaA9TAMGC7xAVmC7zAHCALaC73ACuC7iC7JACkACkA_SC79C7pC7_AAtC7TBCtAPgC8EAX4BNtC8GASiAKrC8IAPQAPkC8LC7FC7zC77ACZC8SC7qC8AADuBE3AenAAdAAQC8cAOWAGgC8fAJ2AKCC8iC8NC7kC8PA-8C8nC8UC8WC7VAVaC8tAAFANXC8vAQzAFSC8yASwBBXC74C8kC84C8RADzC7oC8oC8VC8BBJYAJCAAdAAOC9CAUEAE6C9FAJBA_AC9IC76C9KC7LC9MC7-C7RC9PC8qBB6CGzC7vC9AC9UC7bC7jANBCGtC81C75C8OC8PC9LC7NC9gC7rC9jBEvAr3C8_AKRC9VAUiC9XC9qAKtA_1C7gC8MC9uC83C9wC9eC9yC8TC9hC88A5EAI0A9TAAMC96AUbC9YABUC9tC9JC-EC7mC9fC-HC90C7UA5ECL_AHjAAdAa1C9BC9pC7dASHAtbC-AC8jC9cC-UC78C-WC9OC-JBHHAQ7C7YC8aC-NC-gC70ALVBASBEOC9bC9vC8QC-FC9NC87C9QAF2CPGC94AMGC9AC-eC7ZC-xAHCAUJA-7C-2C-DC-4C-VC-GC-qC-8CRBAAdC7wC_EAFXAIoC-SC-mC_KC-oC_MC-7C91CHGCRQC_QC9AAMbC-OAMYC9FANyA-kC_IC8lAFWC-pC_aC-ZBEvCS6C94C_RC7yC99AJ2CS1C_VC-3C85C_pC-IC_OAqsC_eAH0C_hAKgC9FAIDC_0C_JC_2C_ZC_4C_bCjvC7YC_9ALTC__A5lC-kC82C_nC86DAFC_rASDAlYC7YC_fC-wC_wC-hASNA_DC-1C-BC-TC_XC8mC_3C-YBCtCktDAVBCcDAJC8eC_xAK_Ao1DANC-CDAPDAhC8pDASCoEDAlC9oDAYC-yAAlCoADABDAuDAEDAiA9aCtCDAlC_ABFQC9nDAnAJFC9FAMBDA5C9dC_LC-6DARBHACHZA9TAchAEvDBDC8xDApCHZDBHC-nDAgDA7DAwDBMCH6AAdDBPAYwDAmC_SAPvANqDBVDAfC_oDBYC9iADCBGwCIbAAdDBeAKCDBRAHeC9FAKYDBjDADDBKDAiBG4ATADBrC_fDBsDAXC8HDApCJjA-2C_mDBIC_YDB0DBZBGwAMHAO0DBrDBuAFpC_jAO2DByC9xDCDDBnBHACKMA9TDB6DCJC9EDApCKMDCNC-5C9zDCEBGTCLBDB4DBfDA1AQ1CK5DCZDBJDCbDCQDCFCRgDBcC9AAANDCVC98DAZAMaANuDCkDCCDCmC8WDCFCSbDCqBCcDCrDCtAEbDBTAPUDCyDBXDCPDC1BGEAJ7C7YDBeDCsDBgAKAC_zDAsDAeDBzDC0AE1DB2AwODDFDCrDAWDC7C9FASqBApDCADBWDBlDDBDDPBGEC2fAK4AAdDDHDChAPQAOmDC_DDbDDOADuBGwCUkA9TAbbC-fDDjAFtAViDDmDAQDB1DDeAQVC-uDC6DDIBiQA_HDDZDBkDDzDCcBF0CVtDBcDDVDBTAVMDDyDAvDCnDDeAMcDC4C8FDD5AGbDEGDBmDDCCRFCXsDELC8aC_DDDvAGSAUgDEPDDcDDpDDDAKODDFDEDDCvAKSDEaDDoDBoBGTCZjDDSDDuDB8DCvASfAFADEjC-XDD_BGjCbCDD3BGyDDUDDIAQ-DEuC_NDEcBF0AM1DC4C-eDDiDEqDA2CcwDE4C_qBHAAJNDEoDE-DEgDA2AJIDFDDBLDCoAOSC-dDD4DEXCgfDFMDD0AV2CgyDEzAKCC_BDFRDFAAHCAL3DFUDEwANpAFCDE9DFJANBChZDFfDEIBHbAHaDFHDFkAIuBBbDAcC-lC_1DCODEkDBMCo4DELC9AAAJDFsAMkCowDFnDERBHjAJlDAlDBsDF4DDICrRDF8DDdDEABiMDGADF5DCwAHiDGFDE6BH4BQLDGAC_BDGKAMVDGNDElDE7DF_DBPAAIDGTANPDGVDFFAVcDA_DGCDEXAJZDGdDCFC50DAlDFIDD5C5tDGkBIgDBNAAdAW0BIiDF3DGTC9sDDLC_WDDNDEvDEIANVDBqDGvDGBDGKDBxDG0DFxDCaDG3DDCANVC_kA9TDGvDBPDE_C8dDBEDEEANzDGrDHEDC3DHHC_fC8aDHJC8wDBvDC9BAdDFvDAODCBDDADFzBJJDDEDGvDFZBF9DG9DDKDHZDAtDHbDDnDHCDDdBIvASoDGuDB5DDTDEpDHKDBSDErASlDHOBKbCT_DHtDHiDD5DDlDG_DACDFyDHpDEcCCyCUZDH4DDtDEWDFcAGADDxDH8DA6DEbDElDHEDD2DHgDHTDGTAQRDH1CHGAOCDH4AAPDGyAFuDITAMfABWDIWDHSDGTDEODIJDHnDD-DG4BRXDETDHRDC5DHwDHVDCKDCXDEZDIhDDaDIjDHDBpmDEeDHgDGhDIGAJ2A_qDHlDDMDH-DE5DIMBIUDEnDI0DE1DEXDEsC_HDAdDG1DI7DFEBJJARBDH4DBADHhDIFDHxDHWDErCa6DIaCf-DH4DGoDFSAOUDITDAyDBdDB5DGKDA4DIuDD9DEHDIxANXANDDC4DI1DJPDIrDCvANGDITCpUDBODF3DJBDI2AUkAMnDITCrMDIcDBeDGZDEVDCUDE2ALjDITCrVDCfDBtDGDBBHDI5DJGDHBDI8BCcDHEAOdDCIDD5AOZDITDA-DBsDJ4DGKDBGDJfDG2DKFBJJCvlDCTDFaBF9C9ADJ3DGTAPBDJzCvyDCfDE-DHuDIpC9DDCuDA2CvvDIaCyYDJ-C-vDFbDJnDCWDJpAMrDIaC0cDKgDGTC0ZDITAHoDKXDIoDHhDB7DKtDKlAHCAHoDIaAPdDEUDKsDIqDKuDFBAPZDJzC2RDEoDIEDK7DLEDK9AS8BAXDKSDJHDFNDGsAOvDDhDGTAOrDIaC24DECDD5DGcDLRDKEDJIBI1C3XDLCDE0DKjC9WDC8DErAQxDJ8DGfDJ_DGiA3FDLeDClDH_DI9C6aC-MDLDDKkDLnDFBDGqDLvDCzDLxBMYBKjC9lDJbABSDGyDI4A9BDD8DKTDJIBKvDBbDMADBAAALDKcDBiDL6DHcDL8AMQBOoC93DBeAaOBGyDG9C9_DKCDHADLwDKUBK8DB3DMVDKiDJODLNDL3AQ1AS9DGkBKvCJ0DCfDMMDH6BArDMaDH9DLfDFNBKpDCSDMqDJvDK8DMkAGAAVsDMnBLNDCeDKOC9ADMrDJCDCjDMPDHoDMdBMZAP6DJlDIeDD5AP2DM6BKjCOWDKJDFSCOSDNLC_cACcDC4DMWDHUDL2C_jDCxDNCDIwDDPBKpDDEDMWDHhDNWDLmDBwDHkDMEDJFDMbDL7DNEDL-DIVDBPDM_DJwAOEDNRDIbDJtDIoDNtDM2C_jDIgDMuDIKDHdDMyDETDJ3DM-DM1DMjC9FAUdDJEDFwDMvDMcDMHBK1CY2AAdDNfDJmDOADApDEiDNaDJhDNcBLNDEnDOLDN_DNXDB9ASXDNRDJKDMLDMhDLMDOXDJRDMtDNlDOEDN5DMRBKpCbuDELDDGDJdAH9DNwDE8DHIDGbAzEDOQDEQDOSBR-CdJDC4DLLDGKAUyDOaCd3DDhDKaDHSDOdDGKAlzDIZDOxDILDL9BF9APSDLKDGKDFLDPDDN6BMZDJUDNhC97DM3AMkDJYDPLDOlBK1DFXDJMDOpDDIDFeDPUDNpDFhDBODGbDMODN4DIiDORDDpBL8DFqDLsDJwAJwDNwDKIC8aDMVDGyDGMDPcDOHBKjAPFDGRDKZDGwDCgDNuDKdDPxDMxBLNDKfDPtDHvDJNDOeDNiDB9AREDNRCx2C-cDP_DP2DMiDOfDA2DQHDNwDKyDPtDK0AMRDNwDGmDIQDGpBA3DPiDIvDPkDBoBNoDG6DJuABSDJcDDIDG-DQZDJgDOyDPlAUpDHFDIdDQgDH5DJXDHNDP7DB1DQdC_tDGvDOVDQsDJwAJ3DM6BnDAMgDQqDMLDIfBBDDQvDCEBNoDJDDHGDN-DLkDQLDQDDHzDEtDQ_DCnBNoCcwDRDDP3DPPC-PDBTAMxDQ4DPGAH-DJLDPZDGiDHYDOiDHaDQaDQmDQcDQoDJUDGvDRQC_iDEEA4-DRKDC1DRMChcDIWDPgC9aDNmDOFDNoDOHBNTDFqDI0DPJDFuDRbDHmDRdDPEBNiDJjAJ4DNHDMBDLcBBBDRnDOSBNTDF_DMgDMXDKADB_DRuDOkDNEBHcDKIDPuDKKDPwDQkDMGDP8BHcDP0DMKDQWDFSDP6DSSDLSDQwCmPDKfDGBDQADQCDPQDDWDQFDSCDQnBmUCw6DCfDO3DDIDQODSmDRfBpVAU9DKqDL1DRHDFBDKwDSuBNdANhDNyDOMDQMDFlA8FDS3DR7B5XDJ-DS7DS0AQ1BADDSbDMwDSdBHkDGQDTDDSjDBTDK1DS_DRpDGYDM-DGbDKBDR3DI6DTIDRACmiDGfDOLDPJDLuDTHDOGDSUANXAM6DO2DOvDRtDOjDPjDReBNdB1VDPIDE2AjiDTQDQoDGmDRjC_-DBTDL5DTfDRwDThANUDIcDIXDLcAKkDRUAFKC8EDTMDRRDOgDGkBN6CEgDMqDKcAOIDUEBOADBbDSGDA0DP5DPhDTWDKDDTgDB1BOFDCeAdCAEvDREDUODN1DB9DNBDT2DMQDKUBN0CMQDTCDGKALpDUKBIUDNGDSgDLlDTNDErDNKDS_DUFDQ6DUBDRkDJpAIjC9HDSKDToDR6BN0COGDJ1DOWDTEAWTA-yDUuBOADUoDBCDNJAUNDUmDNSC8EDQzDGyDQuDUeDNDDJIDUFDPHDN0DONDUzDRaACtDTnDR5DHdBN6DH3DUXAdiDR_DNPA_UDVMDNbDDpBN6DD2DUXDVRDS8APQDISDVABKbDEBDVcDMWDUaDVSDFBDEFDVqBNtDQ6DVuDQ9DU1DVWDQlDU4AIwDOCA9TDNfC-eDVvDVnAFtDItDVgDQbBPbCcQDRWDVcDPoDUbDCvDAADVzAREDR9DWKDJ5DJCARHDVGDRNC7YAAHDOvC_lDU2DVXDMRDU5DO1DWKDSiDUCDQNCdFDVGAKyDEfDQiDUQDVVDRcDV6DVYBOKDO7DQBDPAATJDVGDFGDVbDR0DGDDVUDMFDScDCEBN6DJUDW2DGyDRmDWFDTpBO0ChGDFiDVbDUxDTzDCvDPbDXCDV7BPhAPxDWYDVDDFSDFmDWPCiKDEoAgDC95DE2AQ3DWWAPNDP1DVmDU9APvBAZDXMDWuBKDAFjDP1DWLDVwC8JDTGDURDNnDUfDVODULAT5DGJDD5DSaDXrDRvDXtDFNBN6DKpDQJC8uDD5DS2DXiDWeDULAx4DAlDXeDUrDLGAyHDVzC5RDGgDG9DT9DVzC6MC8EC_fDGvDX7DFSDT1DX0DSLDXuBG5DUGDG7DTTDXyDUJDVABGkC-tDYZDSHDEXDUlDYdDVHDJLDVJDKKDVLDYUDU3DWuDYXDPHDYnDSZDW5DWcDWtDX_BG5DEBDHgDQzDXRDNuDVyDX-DUgBRMDEKDY4DXYDFSDN3DYqDWdDY9BbDDImDREDXXDWBDXfDEYDYcDY8DYWDWIDRODWSDOqBAGDW6DTYDCnBQACcXDYmDO_DE2DWVDYkDWXDY3DWaDUKBbDDO1DY3DU8DYEC_FDWlDYkDWnDW3DEXAKuDZjCfHDIVDJADUqDWjAQ1DWzDZfDRhC9ADW_DKKDXBDZEDYzDZGDPeDZbDZBDNuDXTDZPDX3BQLCjHDRXDAWDY5DWMDKmDXaDZfDXcDSPDSZDXhDZ-DSTDUUBQLCmLDK4DV_DO4AV9DZwDJ0DaaC9nDZcDJCDJ7DZ4DGIDUNDZ6DYPDPvDD7DYyDaWDW8BQLATNDUjDDIDakDaGDaXDYXDXwDXIDAKDC9A-VDa0DauBQaDSfDaoBOXDaiDJwDKnDYkDQHA9TDUXDBsDHgDWiDUyDQNAUZDZwCyODXGDGxDX8DJyDYkCz4DTCDaMDXoALoALBDbPDLBDYDDZ1C8gDYGDa8DZYBRMDLaDVtDbYDWCAMwDTVDWrDR4DZ_DZQARPDIcDWSDZnDbfAE_ARMDbPALtDFiAB-DTlDZwAUoDb4DbKDO4AUlDZwDYIDXnDboAKoDbPDGmDZ7DYSDQYDaVDW7DZYARpC8YDIDDUIDODDWsDatDcNDL-DIzDapDKKDMDDbrDTXDUTDW8DcODBbDWZDXyDWqDZWDcdDcVACaDMpDYQDcYDNPDOhDcbDUSDT3DUUBR5AVvDH4DW2DbyDbMC_FDM5DUuBlGDCeDYQDPADUdDcLDZXDC1BRwCN0DJVDSzDZoC8gDQ-DbiDdBDcODNGDGvDbLDXJDFBDUtDdJDDPDdCDHQC9AAZiDQ1DaNAPIDYxDV5DcUDdKDNqDFiDZmAF2DIYDTmDcTDcMDdeDV0DIcDGvC_vDNuDZDDctDXsDVNDX3BR5DZIAF2Dc1DdPC_FDWEDc_DclDdnDAkDNgDUkDArDdSDViBlGClVDLKDd1Da5DErATSDUEDcfAw3DLWDXyDaUDduDX1DdwDcwBR-CmIDO8DZ0Dc2AWTAReDeJBSMAIMDXQDYhDJwDJeDeADBoBRwARYDDgDbxDeWDd2ASHARZDeaDR8DVIDGbDSBDehBNtBR5CpRDedDRGDdGAFtAU_DerAK7DWoDYiDeqDc5BLaDawDWxDJ6DXqDePDYVDdxBLgDF_Dc0DeeDdZAIuDbqDckDcvDceDL-DGIDcIDY6DSRDd5DfPDcmDA-DXHDKQA_NDe-CMcDbwDBeDJWDJwDazDfWDX2DeSCvgDL0DdYDbZAPvDa7DfkDeRDfQCyhDbRAH0DdFDbzAMaDX9DftDVhDeiBlGCzjDe0DfgDeFDAoDErARuDe5ARsDFrDayDbbDfdC0yC-_DdNDQSDSJDdcDdmDdTDcfDYBDdXDTyDeGDYFDgMDdlDdADgPBQxDF_DVcDdrDfLDF6DfNDasDgODeBBLaDLiDdXDfBDJCDLpDc5BGMDYYDQfDgTDf_DYFDcSDbsDddDgPBGMC9lDYgDb5DcZDV4DgXDd6Dg0DYlDdhDguDHLDJpDNZDewAMbCxHDdVDfpDboAPRDZVDghDgYDeBBGMDIODbADhADHyDdQBBTDgqDIUDdgDcqDY6DPCDhEBTEDdoDHGDV3DeJCa7DdzDe1Df0DOCDhhAEvDI_DbADemDhkDeXASbDRJDhcCxbDEyDcpDRFDdODgUAQ1DJSDhWDPBDhYDfyDQKDWTDbDDZ3DhwBMUDXPDdhDh1DgvDS9DdkDgyDgiDf5BTpAIYDJ-DZzDhSDJQDA2AIcDhnDAkDUpDiQDJoDA2ALQDhnALBDeLDRYDP5DeODfODflDceBTpDecDbJDQhDEXDegDf3DWGDhFBMUDJkDbJDeuA-vDihDfuDcNBfPCobDaxDe8BALDiyDf4DexBGjDawDUpDhsDeoAE_DfjDfEDYrDWeBT3DfIDQfDZTDSIDibDKIDbIDhZDgeDGLDarDgNDhNDiLBFQAmoC94DG8DPaDfcDiBDfeDK4DK6DfzDhtAK_DfDDi6DirDhdDKWDKgDjgDjBAMaDXzDjEDZFDVOCxHDKpDjODh8DiXDLFANBDf2DjtDbtDdxBfPDgDDUpDiFDhBDiZDgGDjcDgIDjyDVcDj-DhTANBDTPDkCDLBDj0DLOAPvDbhDiqDXDDjmDblDchDXSDggDjTDg8DhOCdIDb4Da4DiGAVCDiIDccDfXDdKBGjDLiDgnDbDDgpDjcC4ZDgJDinDPpDTeDkQDU4CzWANVDFHDjpDh2AKtDYLDhcBVpDgsDQrDkMDPRDjrDZODkuDVYBVpDg2DYPDYaDJXDcaDjkDkRDk4DiDDlEDUPDkfDcuDiiDZYAmoDUiDiPDUkC-0Dk_DWeDk4DQ6DRiDKcDdIDlWDUgBVpDdMDIRDVFDUuDlBDZyDlDDd0DVdDhaDlNDdvDi7BXsBkqDlZDdWDlLDjQDIbDUEBU4DdzDdXDabDSsDd4Dj4DgzDViBaCDO7DdqDQADh-DjQDh6Dl0DVrDFPDmADP2DfTDlyDPTDk3DXODh7DgcDRsDmFBs3Dh7DgmDmCDfqAEjDaPDmNBIiALNDOKDKiDk7C9FDiaDljBJdDecDbmDfKDmXDipDl7DiKBVMBIUCoiDedDQ0DjADk0ASNDe9DmaANGDVIDlxDmXDJqDmiCdIDSxDmlDmwDkdDe3DbUDmaDe6DTcDayDmzDldDVODl-DXlDmvDkGDiRDZ2DjjDhMDkYDeiDlBDfSDlmDbeDjhCrzDjSDg7DkhDdTDlRDXlDd9DayDnPDkXDnbDl9BKbDP0DmfDa6Dg6DiJDjUDmrCwjDDsDhqDZzDm-Dj_AQ1DSlDmaDbGDkqDQKDnMDiYC_FDbODm6DbQDbHDkzDm_Df1DnBDnHDX3BaCDf7DhrDn5Dj1ASHDkBDoEDUUBVpCzuDWYDPgDgxDkgDlPDdBBU4ASEAGDDe0DoJDkNAUkA_YDm6DbWDcDDZMALGDmSDkDDjPDm4DkJDoNDW8DoPDgbDmIDnWDjqANLDgWDnqDnRDnsC4FA9TDl3DbCDmDDknDopDlQBpmDkxDmVDoADnyDk1DnpDoUDizDoWDXODbwDdqDPgDpDDlODpFDncDYtDoZDSGDnnDVTDoTDpMDlsAOiDY1DEeDimDloDmLDlGDnQDnjDnSDYXDXPDaSDlMDl0BQaDUWDQfDouDmxAEjDc-DmpDnrBXsDYeDFiDiWDlUDlqDeQDpWBVxDU0DK4DpSDLGDlcDptDozDpvAQABK1DNODNuDdRDo7DoWBGUAV2DmuDmeDJdDhVDk3DY1C_dDmlDp6C9rDYpDp9DpfBVMDY1DIVDVtDdjDplDheDOKDhgDljDZHAUeDmdDenDpqDhmDqfDhoASVDqiDfJDklDmDDOZDqmDJKDVlDo4DmXDE3DqmDOnDemDqRC_TDOrDqmDWXDVcDq3DF6DOwDqNAKRDXPDnfDZuDcjDpeDoVDpODZxDkbDShDWyDhbDqFDrIDW1DlmDrDDPpDdbDnaDrHDl9DY1DFPDfJDq9DCwDZ9DqUDrWDpgDXFDn_DLkDrbDXLDrODrXDaBDg4DXSDrFDniDrfDqWAF2DQ6DohDe2AGSDp8DlHDU4BWLDXVDqrDqyDmZDrmDrgCjLDn3DrxDf0DPqDquDfADpoDqxDboDJ0DqbDnYDYODUYDQrDmKDm4DKLDqmDsEDsMDrSDjQDjDDr1DlADa2DbwDgtDKcDfsDreDpNDrnDn-DP1DDtDYRDNuDj3DsXDlXBGkDgDDQJDsADjhDojDq6DblDnVDTUDoxDpEDp2BOLDkxDJ4DpADkHDpCDsJDQVDlmDsjDGTDYTDseDp2DcWDdpDjJDYvDY6DpdDrsDsfDnSBMTDYfDjJDieDsVDlVDtCDjlAVIBIZDoZDG7DlhDpUDlrDtUDL-C_dDdhDNVDVKDWbDtKDtDDhXDZSDtHDmLDrNDtTDlIBsqDlvDpbDm4DdtDsnDleBR-DdzDl4DEXDqlDk3BLaDhpDsNDrRDmWDsHDqtDt4DTiDNTDg_DZiDljBOoDlKDrjDYKDp0DfFDoODe_DllDrjDf-DpBDjCDtpDtxDnIDL-DmHDnvDs5DnNC71DrdDuUDoFBQxDuHDrpDaEDrrDrVDtLBXnDmTDZSDt9DZMCiaDl0BMTDmcDSGDsUDmXDmhDuADm1DiODm3DhJDF7DuFCp2DDgDuvDkcDuRAK_DnGDtqDr2De_DXlDu8DuQDs6DjCDnhDukDtkDsKDjYDsxDSQDnZDoyDqVBYQDjdDbXDhIDoiDvJDvRDrtDvTDjnDtQDm4DjsDudDuMDntDSqDuYDh0DPADn0Dr8DumDshDjyDrbDbQDusBIiDj8DkrDsVDoMDvBDlABQtDGQDkEDkUDNuDooDv0DlXDPzDYBDtgDYbDszDpVDtcANXDosDu2DZMDowDvuDo1DqiDr5DsHDo6Dv8DtyDrBDffDuZDn6Ds7Du5DYNDn3DvsDtBDvgDoqDufDpIDpKDvuAGJDUADO4DcKDwQDJIBZrDUGDMADppDoBAPgDGkDwoDXPDwqDbnDwICHqDwuBZKDM8DUZDc9AI8Dw1BfPC-tDMKDu9DvHDjiDuKDjFDKUBY2DNGDw-DvGDuaAE_DqEDwmDFNDwoDQ6DBdDlbDpLDtbDXDBYsDU6DS6DxIDwVAFtAWIDw7C-9DqoDi_DobDk8C_GDxcAQbDJ1Dc9C-RDS_BZrDxGDQfDZLDryDtWDxcDQpDGZDtnDsPDqTDwcDCnDwoDPHDNsDUIDhLDtjDirBYsDDEDm9Dw_DxJDDJDixDrGDulCyOBGMDH3DqZDH6DVfDvoDyHAF2DICDm9DxgDOBDIIDhEDxpDqIDwrDu-DD6DxvDEKDNsDwyDxtDtwDyFDlsDxVDN8DZJDWADO4Dl6Dx1DC1BY2DOUDahDbBDvlDE2Dt_DyNBYsDOnDxxDvxDmnDq5DyVAl2DWnDGZDyBDxZAKADujDvZDyGBY2DO7Dy8DxYDoKDuSDxCDjuDxNAl2DFGDjKDRZDx7DvKDx9BYvDJUDuhDmLDucDyhDzSBUCC9SDssDjqDrlDxMDB1BY2DXVDzFANXDyeDf0DurDxoDzMDPnDZzDxsDsBDR2DzfDCEBZrDPsDsFAKRDomDhJDsQDy5DgrDXwDGZDbSDSZDsdDypDDPBY2DP-DtGDsGDuqDvnDzvDx2BYvDX5Dz8DslDoDD0HDyqBYvDQQD0DDaDDlyDv7Dz_DDpBZrDs9BOXDtADwlD0WDBoBamDk5DwqDcRDwuDndDh7Dw-DpzD0jDH2AnzDaCDyYDxADDfD0oAQADqIDxyDhJDVpDyVBVpDY_DO9DQrDzsDnXDygDx8DxUAmoDOnDInDzODefDy4DyyDl-DuODzjDnxDxADmEDxoBVNDYuDt8DPJDrUDzBDyiDlBDuXD0aDZ8DtaDp1Dx9BVlC9SDZtDJwDzeD0dBapDk4DeLD0hDeNDyED09DR6BamAQODUHDNJDAMD01DVrDamDnVDzlDnXDz3D1FDXkDT6DtPDlUDxSD1ZD0-DnlDz6D0LDlyDvfDzYD18DviDpaDwND0FDLQD1uB1vDvwDyuD1JDyCDStD2JCA-Di3DJwAG0D0vDshDy9DzHDoCDzJDj5DzgCtoDTLDlmD06DovD0VD2CD1oBVAD1wDLkD2gDpqDK_D1MDnlDYBDx5DwBD2VDLVDyKDVeD1YDuLDzwDlfDSxD0sDyCAQUD0ND1gAMlBaaDkxDy8DYKD16D21Dx2BaCAElDf8DvmDwCDxTD2kBjqAG7DoRDQXD20DxDDwnBVAAWVDe7D2TBAvDxoBb1D0gDwUD2YDwtD3ZDpYDtFDP3DzVDsPDtJDzRDxUD3aDuHDT7DSZDzADs0Dx9Bb1DcoDz1DwIDCMD3fDrvCEWDaCD2NDy-DCYD30AQjDhfDE2DpsD29BbJDhKDRODBPDgSDx6DwuBb1DhQDlnDvsD00DyyBb1D03DP3DgdDtvDr0D2jDHdBbJDV9DQqDgmDySDIsDk-D0OD0ABb1DZ5DlnDKhD1WDJXDzXD1nD4VBbqDmcDzjDrbDuyD4NBQaDeDD4qDzGDocAlzBBJDyVD3aD1jD3cDocDicD1mD3mD1oBbGDeUDHID4xDxhDadD30BiQDFiD4LD1tD4tCoRDNyD1CDjQDmoD4ABbqDi2D3BDnFDi5D4UDMRBbJDafDOoD5BDDWDsWD5VDxEBbaDwGDmmDboDGED5EDPsDv5DmLDfVD4dD0XAQvDA-DzcDpqDKRD41DsZDNyDfhD2ADz-D5dDwnAQvCwUDFQDQKDnwD4aDErD0GD5PBbDDSpDkFDrLDSsDn8D5wDfwDfoDvsDsmD52DxNBb5DGQDkFDgLD4HDYtC7XD4ED44Dk8C1rD6SBrQAQvDC4Do_DqjDoBC4FD4HDtEDxXD4jDtID3DD3SD6NDPzDwwD1_DveD3sDwDD3nDMTDpQD1PDQiDMZD4NDNMDCHDivDMsDvQD3tD6vAEvDM8Dw5D2aDl8D0eBb-DxqDsMD59DdQDliD41BSMDqIDy1DuIDDIC_UD3ZDtdDNTD7MDvsDhDD61APMDx4D6WC_jDC-D7QAKRC_tDq2DHjD47D1SD3uDNMD0qDq8DLXDyMD5pD7CBKjDD2D5HD66D6uD49DtsDT6DqeD7JCAUDqhDGZD7GDd3D4cD5PDMTDpIDy2DcED3lD7iD68DRCDf8D5aDOYDhvD7WCDsD3WDjQCDnD6hCawDQIDupDryDqzD70Dh6D6JD04D2GD8RDiAD7WDzNDZzD5zDmXDPKD70CgfDm2DjzDXAD3RDzKDzgAr3DPXDf9DvWDryD1fD6MD8nBLgDzqDKiD74DFtD3KD17D7wCfHDneDQfD1ID8zDvID6mD8mDzwBc6DgbD0SD5tDoBD5jD8gDzyDsTD5mDsPD5oD77DjWDsaDsTD2XDocD5vD7WDgIDsrDgKDD5D2iD4mD5WBciDLiDz7DyvDgoA_wD70DkpDEVD1dDjQDGjD7cDwYD9kDKYDwaD0cD8uD9ADSVDqhDInDvdDhJC8hD3ZBrnC93Dg3D9lDmXDQjD4NBMwDc7D6rDsHD3_D9uDx2B7lDCpD1BDlaDYoDtiD48D4nD9wDRWDInDvsD7bD41BHcDH3DuDDyLD5UD9aD5eBHcD4JD7tD4HDQ5D3hD3qDdsD4TD-YD53BmUDdzD73DynD76D-DDyqAshDOJDdhD9EDu-DOPD-SDqnDtXDt8D8FDRID8lD2bD9vD8ODuoD-2DKmDh4D-yD8UDdEDP2D87DrMD7ADmqBebD8hDaCD8dDz2D4lD-LD9bDSVD43DsMD-QDigD-qD4eBd8DecDMKD96DboD5OD_VD5qBHUD5RD14D5TD-dD84D13D9QD-9DnOD8-D-5D-EDSEC7XD2FD9RDk8D9GD99Cs6C-cD64DJXD9MD_dD7CBVODjXDjZDEXD9TD7pBbpDSVD1-D7FD7ZDnoD_jD55D8qDIED58DvmD2ID_yD2WD9rDGTD6LD-jD6NBHUDgDDxHC_8DgFD7uD3LD-MC1KDjeD9XDFSD9ZD_OD-ZD7XD6UEAEDVTD81D3ED-rD-aDSxD4LD28D_4EAADwFEAkD6kDlyDLdD_AD9dD0ED8RDwPD5PBNTDLrD_aDZMD9nD-yC4sD8KDmXAHLD_jD9pDdNEAlDL4D9tEASDzgBfXDlCD3iD0yDwIDGzDyVBfXD3wDyuD25Dy-DCGEAZD82D4VBtWD9_DtuD-BDw6DxoBfXDp4DQqD-QD-iEAhDwnBfXDdMDKaDtZDwuEBUAO7DYmDLXBA7EBTBGjATwC7XEAKDE2EB2EBuDhPDCHD9KD0zDcsD4ABfXD4PD6VEBfDwID08EBoDxNEBND1VDgcEBIC9rD_ND8BD1oBfTD4pDZJD9zDoiDd_DyyCwYD_YD1xD5hDZMD_cEBLDzwBtWDawDydD9fDh_DvYD67ECRDF-C7XDyADPJDkWECIEBMDg1DGID2yDfUEBaEAoD0AAQoDA-DnED_9DjbECYDw8D_lDuwDboD5cECfDx2EBjEACD-QD51EDCDyqBtWDP-DiPD_nARyD5_EAuAMlBe4D6CDRiEDNAFtD6GEC8ABSD3OEC_DZMD2UEBiBjPEArEAQEAtEDIEC2Dj7C-cD5SDYiDvzECBBGjDneEA9D8RECmD7vEBcDGPECqEB-DwIEAgECQEDxABSECxD_vC9FD2qEB0DLzDedD4FD3QDwuBfbDwpDzzD-QD-pEDjD0XBfbDL_D0SEBXD3dEBSDyyEEED6qDsMEEOD45Dw0DxoBfbDMpDpaEEVD6XD3zDyVBfxDw3ECFD8RD-CEEJD0eEEEDxPDsbDXyEBnED3D5WBfbD7EED7DBTDxLD4AEEuD63DIRECAEDQBgPDx_DZAEDbDryDQ3EEYBKbDD2DwADFSD4MD__BgBDluD_lEEcDN2EErECnD4VASxD4XECjD34D2YDt3EERDIyD79DQrD-vDxAD-xEFUD-zD8iDnLDPADyxEFFBgPDJKEFeDE2D-_EFbDy0D-1D8rDf0DWOEEfDo9DFiD4qDuJEEDBIUDzEDmeEDVAEjD8ZEFhBgVDPHD7fDW4DzQEEsDxEEELDFPD7mD1XEFyDrhDTsD_9EBhEFtDaBDxxDmREE_DunD5ZD6eDu-DznEGKDr-D5MD8eDzuEEzBJdAIwEBCD_bDxnEGKD5YDQJDMWD_EDfCD_pD7BBapEELECxEENDaqEGFDjnD9eECVDxtD2BEElEGnBIUD0CD_SEFpEFRD4yEDPEGyEFGD6IDsiEDhD_GDpuBgPD9VDtGD6REGODYID9eEE8Df0DcFEGOD9pDs-D0bD-4EGmBg8C8-DpjDqsBAbDS3EHSDFqDUNEFfEGYEAuBg8ASRDJlDPAASODGdBg8EEvDNIDJCEEyEHdBhhASfEBwEEwDHzEBzDvoBg0C_GDjeDGaDSsCPCEHjEHqATFDCfD2oD6fATCEH3ChnC_tDNfEFJDOODNkD__EHSDDREICDHzAwcEHXBiHDH3DNfDgmEIIDFBDH7DewEHxDICEIODwkEFLEDwDL8BhwDEeEIBD1yDjqEFaEIFEHqDysD0TDqyEFgD1gBg8DEyDOcEIkDsHEFmEIhAPxEFoBapDZUEH-BMwDZaD-gDmDDZeEITBiHDOtC_fEIPDuEEI5CdmDO1DGZD4RDboDO5EILChnEETDJMEIQAKiD6tEAaEIaEH4DNrEHmDh_DuTEHpAPxDzNEJKAIuD1REFMEJOBgrDzUEI9EGEEJGBVODzbDEVEJXAEiD8tEGyBg8DziDO-EIrDuqDr7EIuBMwASgDsLEHUEIlBAPEI_BMwASLDF2DBQDE2ASIEIzDviDQRDTtEAMEJuD2KDQIDjJEJDDZMD2PEHwEIiAQoDYCEFfEKAEInEHqC4vDELDPADb1EJgED_DEVEJeDcJEHQDmqBihASfASxDH4EJyDt-EHWEI_BGjEHfD9yEHhC-jEKiD7dDR9EE7EJkDyDEH-BGjDHsEBQD8RDH0EJGB8eDcXEFXDV2D6zEGlEKaBidDt6EK4DJCEImEJUDExEB9EJqEK-DbDEItEKOBiMD1AD8WEKsEFsEKIBikDZaDHHEKSA6gEK0DrBD0lEJqAMlEFxELUD_BD1BEH0DajEJTEJnBiYDFGDHgEKsD8fELODg1ECLEKXDY6ECPEJaDKFBihDFXDIPC_fEKsEJmECuDBZEKbDXVELcEIeDpqEGTELmBF9DRzELxEL5D9FEHcELgBikCj-DR-EKsAR5EKuDhoDilDwHEKyEJ0EL8CnSEHzEMMDhlCnPEMJD5YDanD3iELdEClEK6DnrBjSDSODUZEI8ELxEGrELaEJ3DxQEJ6D9hEL8DvcD8WEKWEMhDXyEDHEL0DCQEKbDSfEALEC0D6nDAiBihDn2DBsEKFDryEKHEIuEKjEAVDxrEHhEDpELBEAcDJ-EIPEMADyZED2ELsDFEEKbDLJEMHC2HEMJDkpEIdEJrDryEA_EL8DbvDPfDZdDk2EL8EHHELXEKsEHLEKoDTrELYDTtEAnEM1EL1BiYD9pELpDlyDwbEHdBjmEKcD3hDrbENuEHjBjmDQeEIxD6zEKZEMcENtDB3ED0EKyEMCEMvC8WBknEBVAMbEMsDcrEM0D8_EMwBj3DcyDHgEM6DhlDc4EITEN5EBwEBHEFqDjhEHrEHADozBkCAlzEGbEAeDh_EGeEHwEN5DDRDmIENwEKzEOOAT5D-tDlwEN1DZuD8AENKDBLEOXDt6EOLEOTELAEJnENtDhyEJqEOuDjqD8SEOdCuHEMFDOuEJ6DAbEO4EFzATWDLjENwDeIEHXEOeDNTEOhEMOEIFBj3CneDEzDrbCnSENyCvOECaEOnDefEPIEInENtDmtEI2DqyARUEPPBPhDJkEJCEODDaEDevEO-Dm7EFvEI8Db_EDiEN-AE1BkgD_gDK5EKsAK3EPbD_kD5LEMZDmDEDBEPoADuBkRDgbELkECtEF_ENLBjmDvMEOCEPSD5nEOFD_qEN_BjmD5sEJjDfbEMbEOWEPWD6bDBPD_LDuqEJ7EPECuHDKfEQOD8REG6EP1ADCBkCDn2EP_EQUDhlEDXEPJEO5EM_EAXDJCDgBEQRBMrD6PDdXC_CEKsDGUEQlEMKC-cEEBEK_EKNENsBRNDTSDlnEP_ENiDkVENkEOGEQECuHEA2DIoEO1EL6EA5EQyBIbDGfENpD8eDktEQfDt5EKdDYgEOhEKhEO4D6wDRODBsENeD60ERIEKpDRODIEENeEIEEPVBlGEKwECNDLPDDYEQyBR-DICEOKERdDDwEIYEJNELtBk0DNxDQ7EMrEQAD4SEQJDqVBlcD71D-0EMYEPlDl5EEIEQXBkFARpEOlERtD7_ERvDrtERxD8DEN7DzmEOwER4ESAEOzDP4DmDELHERgDrJDROD4iDKbDJ6ELfESFERpD4gD4iEQ2EQqDmMEROEL9EB3DKYEQ3DPpEN9EP7EOrBlKEO6EEpEQjEO9ERUASqDNTEGvESDEPUESLDJaDjJELMESsEOxDf6EPrEHtDKmEPaEQRBQxEPdEKEEPfEAzEPhERUDJsDR-C_gDSsDe4ES4EPwETBEPyDqyEP0ESgEM2Bk0DJ9ERRECsEQ5EQDEPpESTD2mESWEMiEOjBLaEMkDQfEQcEOTEQQETYD2EEAPEJ_EQCEHRBk0EM4EMgD8jD6FENCESyETZEQhDfgENBETjEKaERpDKyEM5EScEQqENJEIZERoERbEKKEPHETwEN4ESzEFvEHhDeZETFDowD5LERFDu3EP6EOqETMBlGEQ9DEMD9gETRETkBSbDLrELkERHERaBLaEKQEQNERkAFYENaEPJBrNC8-DZAERMER-DulAEwD93ERzEIBDMYEN3EQKEUdEL-EEiESDESfEUJEL1BmIC-bD4DEUZC-bENyEUdEOQEU0DNQEPEAU9EHyDJLDSYDJwDxiEU7BMwEH5ESCEOTEH9EVCAKcD3hDo3ER8DZMEIgEPVEUdDqoDotEFfD8HEUcBMwESHDBADl3DPAESKEOxBrNDl_EOmDDtESPELeEOVERwBmID_JEOgETnESdDzWEUoEVkBmsEUrEUGEA-EUuET4EP8CytDiNECjERXDqLEVjER_EUxESjDk6EHhESmEVPD_XD7SDZJESwD-KETLEUwBrNEPXEMSETdDvAEWADu6EPxEWDDUkEWMENsEVdDXlDN9EUsEVGEDvERnEVzD_sDV-ES8D8eEUIEVyEShBryDKIEIOEWeDz2D_3EVcD_6DbwC8aEUmDjaEUhDi7EUjCt1EAxENwETeEOdBryDnmEMqEVoEQqEGxESSBrNDKfENwEQWEWGEOHEU8D6CEQvEVAEQeEWNCzZDLbEQjETqEW9EAUEDmENdDUkEXNEXCEQEBrNDneEMHEWZEBbEIaEVlDQQEVvDxtET3EWaEWiBMwEUMC8aEVZDXZEMnEVVBF9EREEWQDGDEUUEWTBJxD3ODgmDgSEWmDwIENrEVcEKvEKdDpREFfERNEUcEK1D6xEK3EUnEU2EKvEHZEWKEO2DMmEU7Ca7DcyDuvEQ_DoBD36EOOBZKEHfDMAEW0EKnEW2EKvEHsEU5EHvEX9CfHEGbES1DZ2EOcEYaDNeDQAERYD7hEUvEXDBh6DV1EW5BNtEX0DyfERmEXaERoAl2EFPELEER1Dt2DyoEWTEK1DIcEWtEOoEWvDWGAEwEKvDqoENOEVUEVPELCDQIEWsEVaEE3EX3DZRDO2EYrEFrD1EEYaDWQDNyENwEI4EYVDuBEUFEYiEI-EZTAU1DELEXGDjQEJFEYPDi9EJQDIoEPCESREXUETTDzMDPHEV3EF9EYCCHGEGCEXzEVMDxtESYEZOChWEXLDbDChPEZqChfEZaEZLDnXDaFEZTDaJEVhDkmDtSEZCESaC8EELkEVxEXhETMBZKDsSDSGEZ-EPzEXZEC1EP2BoAEP-DzzETWDvPEZqCL_EAxDQJEYTEUPETxBZKEG1ESqEOTEXBEYlEXVCa7D6CES7EOSDjqEM8EaBDwLEHIEZFEXnEaaEN4BZKEUXC_fEU0EKTEZeEKVETnEZoEKYENyBaaD94EaSERSEVrEV6DoGAtMDQqEaeEO2EHiEPEDl-EOZD-ADuqEVHEOOBaaDQyDREEa4DQ2ERZENsD02DttEGiELXEXeDf0DlzEbHEFVDROEY5DQ2EOpEWhETMBaCEK9EVTEa_EUiBosDJKELwEWXEO2EVbESSBaCELQD04EZRELTEbNEFzD1HEJqEZiEV5EboD1ND-OEZWEZpEbcEZrERzEP_EbREVqEa6BRmD1cEb4EZ5DzdEGJEOdBaCEL3EMqDPAEJtEPVBVNEUrEVpEGXEauEQKDoGDAUDwxEamEL6Cj5EcGASDES0EYFEceEWSEOxDnJD_lDM9EbsEL6ETKEahETTBVNDSFEXsDGiEWgEaGEUwDnTD_0DZJEbZD1zEWoEbvDmsEQMESkEZ0EXoEcTD19DU7D_DEbYEcKDpqCvlEcgEAHEU0EagEbiEc1BRXDSpET0EcdEYNEXIEbUDmsETtETvEcgDgIEdSEcWDhJEXgEYuEP8EbkEKKEFCDbDENPEcAEaqELEEcREdBEdWEXqC-cEbfD9mEXuEcmBIUEaxEdTEGSEa0EcND3NDoZEcDEdHDwsEX2Ec8ASDARpEZzDmDARlEdKAshC7YEMHAsuEHXBphEUyEBxEMmET9EOWBphDlSEd8Du-DYjEITEeLDlgEB5D7IEHwBqkEBkERjEZuEbaDU0EHjBp4AWLDJLEYMDu-DU6EeiAElEOUDRODsODt-EYZEInBp4C--Dc8EH1EZBEHdEeLEbxDyuEemD1KEZSEIFBphDZsEOmEddEVNEJMEdgEOrEeLEVeDdiESQEb6EWwEeLEcPDlnEH7EGSEcSEe2EeqEMFECyEeDEV_EfSBGkDmcEdvDuxECXEe9EeqDeDEMHEPDEeWBqpDXcEWlEefDnXAPJEepBbDDeUEIWDSsD5DEfjBQaEJwDn3ENOESxESFEexDXwDVlDO4EMUEeKEfTDi2DmlEfPD1KES3EfwEPjEFdETnEgAD2OETEEgDDnDEL_ENTDf0EPuEf8D4uDnKENHD1KEcsEdOEMwEeLEJ3D3jDsHEW1EfeDYeDbwEPtEaNENlEgXEfkDXwEaTDz9EY7DTpBrUDa-EKKEetD2HEePERwBp4DSpDqqEe6D2OEdVEJnBqkDjxEW6EG_EfqEeADQIDGvEgHDy-CzNEg8DogELFDvyEgvER_EecDgREc4EeTD0tDLHEgQD6aC7XEVLEhAD2YD6gEhPENXEEAEKSEUbEewBqWDo-EhMDyCENfEebEWIEbCD95EKmEhHEUiBq1EeSDsTEggEfKEY8Bq1ERqDZAAb9EYqEfnDovECHEZkEP2Bq1D4XEE7DdXEhTDocEFTEfeEJvEVREMfDBBEAyEIlEe1Eg3BrNESHDqwEgNEOTEbuEh2EQYBq1ELKD2MELMEZNEhbEI0ARFEeNDWUEb0EhhBrnDugENeEfDEaOEiPEVdDZyD_FEepDSND1VEgzEheEBYEZwEiVEGPEg_EcREaAEfSBd8DiNEEbEipD2YDiTEf8EJ2DAUEEbEV-ERfEiHBHUDuuEcxDfiEfdEisD4zDu7EcjEH8D40EibAPMDidEhLEhzEdIEfpEi4AF2DeUEYLDacEUCEfjEJvDecDv4EjHEGSASgEilC-9Ef4DpoEf6EMuEiOBrQEWUEdEEhFETJEghEQ6EPpBrJEJ3D_1EdAEcYEgwBm4DvEEi1DocEgVEc0EgjEABEdEEgmDP5EjjEctEh3EW-EgsEHEETiEjeDn2EjaC8bETpEhmEfLBryEg5DsTEc5DovEAREf2EVdDiNEfhD5IEh_EAjEWdEhyEfBEGwDkPEkXASqC-cDfJEf0EkKEhtBrNDLiEjoDwOEdrEi-AFiDs3EVFEO2Ed3EkXDcCEieEgoDPEBsfEeMD-VEQjEYUEe9BwrDtODQKEhrEeiBwXEBrEd1D1KEHoEg3BtDEedEa3Ej1D6XEehEeKBsWEekEeeEPNDxbElMDt5EU4EiDEGDEK_EevEe2BsWEeyDhREf6EiGEf2ElAAl2DGuDPAATiEk_D7rDqBEeeEkbEbaElEElfDe_EbJElVEktEcrEYfEewBtDD4PEVLEj8DlyEh1Ej_EiPBwXEOtDREEgtEKyEleEjkEk1EiJEOmEeIEZHElsESMDH4EZbETJEZjEl6Bs-EitDdWEivEhsEgpBsQCkBDqJElCDyCEMIElSDmbDNTDNVElJDmgEjDElZETZEf-EKxDzmEgCEebBsWDezDm9Eg0D35EgJEmoBMTDi2EfbEDAEclEmID5YEfhEjqETSEh3BtDEWkDvkEl3D9LEkjEmUBs4DjXEiKElpDjhD_-ElzETZD6bElWEjwEllDvUEcEDuxEm4EHRBsQDjnEd7EjODwsEW8EmCEmVDKfDraEMzEnNEkGDrREmLEJEEg2EmIDvqElIEnWDyZEkREnZBwXDoHElwD6fEQkEeWBwrDsqEPtEXTEmOEk1DglEjbD1KERBElFEKjEhjD0SEYTEnAEk0BtwEhvEjNEnFEh0EYtEigBtsERyEbeEYzEVAEY1En7EFcDczDvOEK_EmBEn1BtwEbqDbAEmGEoADFzAQ6EDrEiXEk3DbDEe8ElzB8eDuHEnPDcEEifEgiEN_EoWEfHEb5Ek_EKjAR0EiYEZ0DU_EnwEYJD3hEoFDqkEoHEooEjsBtWEL3EmSEotEmcDagEk9Dd-EWFEoVBtWDmtEi7EJ6Em0EnqDi1EjGEYAD_iElMDi9Ej0EcqEH8EnREKaEoCDP0EdSEolDwzEj-EgWEopEDKEkCD9JEdMEQxEoPEXKEjvEeDEn0EpcEo6EDlDjeEnzEoaEIaEoWC2yDmuEUBEmTEoBBe4DTjEmyEKGBAnEozEhQDV-EdqEjxEhIBtWEKQEnLEI3EhaElZEojDIcEpZEE9EqEEpjARlDetEJ6AMlEo-DT5D8iEm-Du3EqKElfCa7EDaEKsAGJEHjBt_ENuDtmEn4EmZAVXEqbB9DEKkD8WEntEGSEbGEITBuwEk8DGZEk-EHXEqcElBEPYDsHElrEmCEqcDNNDZhDywElYEJnBuTEeyEldEbnEWwEqcEVED2fDWyElyEHdEq1EiBDlnDVuD3xEmAEq-EY8Bt_Ee_D4QEmfDOOEonEjrEP2ErAEb3EfIEViEqiDmGERzDgmEloESXELrEpoErVAFjELvEfAELyEcMEIFEqcEfNECEEh8Dk8EL7EroEqjEcbEoSEoxEi9ESFBuwECTEpNDYiEmhEq6B9DD4vEqfEhBEfiEHwEq1DmkEmlEOvEf1Eq0BuQEPLEqZEf7EqpB5tEPrENSErsDmgEpJEn1ErAEWVDw4EGkEraD_zEkZEhxDWKEkPEdID10ErvBRmDjXEsPEQIEsYECiErRDCvEj3EfEEM2Bu4DSWEg6EMtEkzEobEqcEDLEndEquBuQEDTEoMEZcEnjEsHBOuEqYDGKEDdEsMBt1Dm8EsdDwsEnpEsTB5tEQhAfiEiLDjqDsuEtAENEEscEgMEsQDTODQTEs1DI-EKKECMEpSEjcEpiEr1B9DEQ9EhSEp9EsYENcEQ1EkyEqiEfxEX5EryEHVEswEIaBvbEYREkDEk4EptELtBv5Dw9ESvD0nEs1BQaEEvEljEeaErvEfrEovDMKEmsEFSElREsMEfxEYXEiEEeuEpzEsxAuiEU9EYdAT3EoUErhEQYBvVEE6EjBDjQEE-EuBEMKAR6EpxDywEIKEuUDDfEgFEkaEQqEISEsBEuIDyQEh6EIXEtpEtwEuICVDDqdEH1C80Et1D0wEduEsuEFDDqMEugEfrA1FDwMEt-Eh9AWbEtkDqcErJD3iEtDDyZEl5EuNBx9B6JDEnEf_EbmEu5EFjEgTEmZEiNEtGBGUC_6D7MEo2DoBELNEt6ELVD5LEieEuGEtqB6JDzEEikEusD8bEsnDFKEJZEvABvsEcBEqSEu9D0tEirErFAuiDPXErmEvWEumBQaEJpEtKERAEiwEr7EfxDmkEGqEuYEpDEvgBvVEMQDXdEjiEulENLBvbEaJEiCEqxEbLEpUEMcBwADP0DQJEPeEnnEhNEpbEj4EN_BvbEadErKDzmEdNEwNEPpEv5EakEpgEkIDt2Es6EvLEQtDsLEfVEJzEtvEv-B6JEUMEsWEUOEu5EHND2MEvkD26Ed-EsHERJD3hEpHEK_EX8EInBwvEqrEtzDngEvrEwiBR-ElbEJ5Dt2EH2Es1Dt5EOfEtnEJzEr0EwtDqcEhwD8WEwqEBYEu_EwUEriDtzD9xEwBEs4DmXEh-EwzEl8ErHEvEDywEuMExMEuOBwXESHEknDuqEvKEv4AvLEiREvOEiTEF-EtGDuGELWEwKEhfErTEm5ExbDuND0lEvaEsMBLgD1OEiSD1QExmExhDuWEcCEreD8kEqiBOvEcIExqDy-ELzExFDaJDInEtRDLoEvxEtbETZErxEwYEMHEcfEw_CfHEPAD1kDajEjJErvExAESpExCDt-EsGExnEjfEjnEv8Ex9ETGEccEyGDKmEspEoIBt3DfREc3D05EngEvdC9rEc7ExFEsmEhqD15EyfEGtEalEvPDyZEnYEybEdLEuEEguEyfETmEwpDO4EwbEx4EG9EdcEQqEtFEzBEkfEFdEKMEwhEOrBwPATrDnKEljEwEEOWEzMEQ9ExeEA4EkpEyJEkrEC-EqmEe7EqVExFEthEy1EFZEzcEybEBGEuvDNuEwsEybBx-EeHEs-D3YEqpAM6CFODaCEqIEHKEurEzsEJvERKEHODywEwyErFEztEa8Ex1EN2EqbB-5EN6EwREOvEaFEsqEL1BxhEBZEqeEudDLXEmHEq0BxOEOJEngDO4EONEsBBxOCKxEliEH1EbhExaCawD9-Ex_EqTDuqEEkEr1Ez_ElUD6DEmYEhBEU6EzzDxdERzETcEanEw-E0mEOYEo1EOaEPzErEEq6B_KEl1ExIEyrAPQExLE0EEMwBxhEh5D04EXyD-oErMEgpBxhESBDlmEu2ErtESEE0MEVWELDErYELGE0LEsTB-5EfHEQoDHvEwCD8YEmNEv4B-5ErqEOmD88DmYEyIE1IDATEuWD7TEi8Ez-Ei_EWCEpBDayEr6E0fEVDEyREU0EsAEroBxOD4_Ea3EjVEw4EzLEz_EsDEU5EyaE1WBmUEPLEPNEsLE0SBmUCnvC9mE0jEt_EzrE19D5KDELELjDJdE13E0YAFKD_fDDgEqsEWRD-XE1oEygDWyEzQERwBxhDJ9DWKEP5Ep-EUiE0GD5lEzkEQBE1iD9OEaDEskEquB_KDP0ESOE2eDveEwME05EwOB-5EDLEThDJCEwTE2rEwVBxOEs3EhyE0pDqkEzAE2KBxhDbWEUYEyAD2YEtME2ED9VEeeEQpEHFE0mDK3D56EzfDyCED9E2EEdoE1LDo5EzWEq0ByJEUeEn-EX7Ev9EzLAWVEN0D2FEa-EqbE3YEbPDyuEzwDjhEuTEsBE3SExBE3fEKMExEEsTAWVAUCERWEjiE2aEq_AWVEoDEu8E02AMkE04EylBx-E08Eu8E0_E3cEbdD33ERSE3WEsrE3SExWEzaEqgExZE2yErVAWVD8JE2HDDID8MEquByJDhyEZGEzKE4AEb2ExpE23EH8E1VE26ByJE1YEQiEZ_E1yE4SE1eD6jEqCEPZEfXEq6ByJEr9D_SDWyEyUEwzE3qEPLEbEDqkE18EroByjEciE2-Ej2EsSEv4E4lEsVEw8EMaE37EsZDu1E0JEaUE4NEshEj7ELyEC7E4wEG0EKKDpaE4VEGSE2xE32E4lEV1E1rEkWE4qEtVEg-E12E4RE0FByJATsDDsEzPE3_E5WBRXDTjE2OETDE4dE5cEp7EeCDr6E3QE3pERDE5TE4zD_wEdxEr1E4IDiNE3JDy-EBEEquAJlEqdD0rEU5Ez4Eq6E50E0AEBWEHbE3uErNBzBE0OEBWExREJEE0REroE50EqkEBPEU0EqoEsBE50EqwEU0EqzEsTE56E0hD-IElXE5hE06BzBEw7E17E4FE32E50ErBEy6D8YE0xEr1E6NDRzEljE0DE6cBwYDttEVLEwJE5wD3dE31Eo5ErVE56E4CEmFEvFE5zBQaESHEXmDJCExgE26E6dErXEnhEbLE4XE4GEuOCroD4gEZtEtPE5qDNYErgE67EvtEw1E3ODr6E1cE6REfZE1kEmeE7HDApD4sE6GBbDEsJEUZEPOE61E2FD7MEp3DryECeE6iBGkEsOE3zDu_E2QEq0E6dE44Em3E5bE6XBGdD5gE7fDsBEczE7BBzzE2dEFXExJEEPEytE7QE2hDwME5DE7sEwOBzrE44E3gEtLE2UER_By0DfnEZ4E1lEgnEqbE50E2uE2BEG5EtaE7oD6BDsqElPEy_EpnE7KEG9EnVE6sD45EzFE8XEXKEGMEqOE5VE7tDvvEXQE7UEsoE8WE7zBzKBXID6PEx7D9YEtTEqpBzTECxEKsE3LE7XE5jECEEMHEn6E6iDt5EYEE58DywE6mE6vE7CEw6DpZEr-EFSCKtE8LEnJE8kDpaEn_E9GAEvEHlE8OErtE6QEv4Cf7C--E4tEYNE0rE6MBLaATlEHgEB5AmFE5zEltEj7E4DEr_E6hE7oE9YEHZE6lE5-E1BAOSEuQDk6E7lE3iE6GD7xDNyEfmE8aD6XE6uErUE9AEoKDNUE6DEKGEoOE85EVJEucE9yDBwE0XE8oB0KD8DEwfDt-E6bE8_By3BX4DFqE7wDjhE4ME8vBLaDEyEoZE9LEIwDq8E7lEvREwzE9pEETE8CDpqDZvE9dEmJEO7ErZE-eD_JE7GE-bDwsEvmE55Ex-D5GE7lEyCE6RBR-EEoE8lDQNEo4E91E-JEGPE1TDzmEfRE-oEaCDe0EaEE9nEk0B0KAH1EzpD7OE9iE-tEygEayEEUE2TE7-EwVAOSD55D9WEphE8hE7_BR-EwXDDGE0PEkJE9LE3NEasEwmDS3B0kEHTECUE3VDGdE_bE87DQ0EyiDMlE8-E-zB0bDMzEHaDSsE6FD1gB0kEtsD9QEhlE_fB0-CNODoZDSXD7-DuqE9QE0YE_nEekDSXDacEoyDvoE_bEuDEFYEqgEq5ER4E_nDMfDwkE_lExtB1vAR0EuJELXEuKAUGE1ADPEE_6DFPDKODacE7JE7zB0kEH5DUpE_jARyEbME__B0-DxwEuRDxzEv3E_5B1BEIADMhEYjE_xAR0DDXEkZFACE0kEuZFAfAR0EubE78D7nE7nEmOFAGDV1EukFAqDI-EY_DKiFAcDhuFARDFzB0kEIpEWsFA-E4QFA7EZJD1IExlFBIEZPDOoELSEYkEvAB0eEI7E-wDFlDq_FAxE5dC8sE-2DjhEZdFBXE-fFAOExxFBdE-jErfFBBDL8FBSEJIEzUEbaEZ7D__B0kEvuDPYEvIEhBE-4FAFFAgD9IEMXE9_DEEE75FBRFAgEwHD86EXREsvFBMEwQECcEQVE8QFA3B0-EQaEbKEM7E25FAYFAgD0ZFB2DJpEzmFB5EeqE3TEEUE_2EKyE54FByEfTEn9DP3D_8EdAE_PAE1B1zE3eDmvFApE_aB1VFAzEKrFA1FAqBbDERiE9DEh9DyUFAxEfxErHE_iE60DewB1sExjFAoEIyFCjBqpDE8D1BEQqDRTFC4DZkC8sELRETDEzyFCuEmJEL4FCBDzmEF4E_sFCkD4gFCNDVxFAXEoIB1sESoEpAFAuEhUEjdFC-DyPDGfEKfEKGAVeFCoE48DuvFBoEc6FCdADuFDRETaE_vEMmE-9FBCB1VCuODS6Db_E2qFDQFCkEstDsTEQHFB-FDXEy5FDUE8PFDiADCB1sEM4E8VFD5FALBvcDSxEcpFDNDj2EPnEjkB1sEdbEtQE3FFDEEzHDwMFAPASTFCDFCQBG5DLVE-MDovDLYFDXAGBDgDEqZAVSFDdEhXEDnEogEzhFERDTiEPkFBUAPQDb3FDdDb8ENYDt2DcAFDXD9pEQqFCPFAlBXtFCSEHJEOvFCWFEGB2mEN0DJNE3bFCjFExEcVFEODB-E_xDtVEOBEueE1NFB5B2XEOJE0QAN4FFABLaEBeEJJD6_FFKEYbEo1ETuDJ6E_DFFFExAEuWDmIFEzEYGFAwFBrB2mDDrEmKE7aFCtFFcDtVE00ER0FEkE30E-yFAKB2fD-mEfAETIEJEE97FE2FExErHDmVFCyFAfBXtEVXEXlFCUDzmE66FCKDtVE7ED9rE7lDFTFE7EyKE1fDqKEO8E3oFFVEyQE2NFAOE5PFA2FGIDaZEPBE1xFFPFDSEGHEdlE2JFF8ERhDGfEPNFDcFGCEycC8ZFGFEw9FDuE-IB2jEPRFE5E2IFAkFGXEchFGKFDHEWLFGNFEwES5DR9E5fDXSES-FDKB2XDezFBaEanEmuFFiDvDEC-DKPEsXFGcEP-ESXFB4FGuE8HE2nEPsDscE_JFDjB2mE_MEAIEs0FCzFFdDSpE5JDxAEaoEAuB2ME8eD8yEdZFG_DKyE3EE8tFDoFBlFHKDLJD6dET8FFPEUED6cFGAEA0FF1DgkEc-EQ-FF5EOTE84FFwBi2EXxFF_FFmAMaFEvFF8DSNDEeDMKESXE-BFDvAOCDBqDi_FE6FHOAOCDB-DjeFE-EYHFIBD-TD63FGAEEeFF1BmUEYKFFIFD-B3fE0tFIEDGSFFTFHIFD6B4IDCpD5AFHzC_kFFABrnD7eE_TFHzE9tFG0EjYEuWFFZEL6EOiFIMDcnD0qE-lDyZEufFFiBmUDICFGaFFoEGmB3fAOEEvUDqaFE7BmUAVGE5kEJEAVDFIdDqcEWWFEDE03FIzDmqB3fEYxESIExSFFvFCEFICEvDFIFE-HE_mB3YFBEFHsEbtFFEFEwBHqAy2DE9Eb-DXSFBWFIvCdIFBZE2vEVADZqFIHEmJFHFDPYFBgFJdD_JESVFBjFI_EZ3E29FJCDF6ExsFI0B3YFBtDs4E4bDo5E7PFFFBHqES6ACaEw2FGyFBQFJWEgEEJ4FEOCpUFI_EGgFB8DK5FE-EykFGiFIYEGpEywE4_FJjEHDEADFIbEdfFH8EjYEKDD7NEQwFIQB4IDLaEHIFC8E7yFKVEa2DjzFGAFH1FH8EX4EwvFGfEdlFE1FJLDg1EK2FH5DMCFIWB3nEo0C-cDtYE_qFFJFE7B8eE3eDNgE9sEbTEGyB4-FAsDaKE9ODDWFIoFFiDyID0qEDUFIbFIuFG0EqXDttFIyFKwB4-FI2DQ7ESXE7AFKlExGEYpFJvAMaE90FFpB4YE34EaLFJJER3FFwEY-EcCFJOFBkDKFFK-FF3FJTEL6FF7FLUELbFHyFJBFKJFLTFKLApqEVmFHyFLXFGBFIBDiCE4UFHmFJxFJFB4kEfyDpyEv2FFACa7E4sFGLFLBDCXE4vFLKE7dDtPE-WFGWFLrEWJFDmEQjE41FEwDitFGwFJ9EPgFJ_FF8Ca7FG2FCHDhlFG5FMID5YE_1FGrEO2FKKFJQFLyEMeFIbEsfFMIEMpFKiFFlFL1Ey3FFFBGjDa_DLkFHREmZE5LFLxEajD2LFMzD35FCJFLUFEIDh8FL1FKUFM2EwdFGUDqsFEQFMSDyPDgDFGaE8nFM8FKcFHmFKfFNBAU8D6UEPmFHdFLlB4kEXkFLoD6fFHuFKrEdtDUAE7lENVFLEED_FJqEHPE_xB9DFCSDQ0EUgFNjDH2E1KFEUEdIFILFFcBuQE6BEqZE_rFHUB5XEerFLAEOhFAEFE2BuQE57FGaFAJFJyEr8EluFD3ErtFAeFNuBRXEUeDwkFKqFB5FNkFFyE_dExYFLkDFEB5xFLzD4KFGAE-nFByErwFGEEFXE9UEqnE4jFOVDmjE7SFC2D7OFMMFKLBu7DF1EFQFC8FGzFNzBuQFMaEtYFHSFMdFOoEFzE44EIqFOBD5bE8EDulFOQEm8FMnFHCFCKEqjFHqFImEnuE5mFOJFBYD_lEPNAUuFNoE8HEWWFIsEwLFLOFN0DP-FOZD1KFM1FJQEs2FNIFD9FPFDshDBAFPID26E8cFO6EdXE8kFOyDB9EnvFAfFOjA75DELFC8DS-FHOFOpAVIFI8Ep4DoeFPmEQmECqET2E8uFPgEd5Do2FJaEzlEBKFOVEtlEjnFKoEtoFNjBOLDMUECUE9sERTFDKEvCE_hFNXEjcFN9FL8BvLEEaFAiDhJFNtFQCBbDEYKFCrDxhFNyFK9B58DhoFABFPNFADE6WC8WB6ZFISD2SE0wFPKEuhEX5FOHFQgDqOFOeE8JDY6Dx0FOoFCpEYoFMFDCvCUkFP8DtlE94FMnFLwFPQE6oFG8FQLECGFJEDnrB6ZFJHDQ8ER2FOODBLFQcEIjFPdD-3FQwDObFBFFMhFLpFJVFO6EvMDRWD4wFHzE-XFQqAFiEiXEFwDZdEiaFNuBLbFJYFIaFL1FC9FPmFC_EWzFDtFNTFOPFQVD_BFLuE1rFQ0FLaBvLDPOFOTFDPFOiBLbFBnEGNFReCdIDNrDb_FRoFN-E7LFEjFJmDXZFJ4FAlAuiEGVETPDGDFQHFQ7FRkEwADQrFLuE_IFQwEaRFCTFO4FKaBvLFB7EG2FMsEW7FGhFQ1EJ9FMKFQtDKmFPPFRpE8SFKXFQYFM6FNKFRuEtOFMVD0UFPwFRYEAwD5LFQ4DxtFHnFSlDwLFRIFSHEatFSJD0ZFPXEBYFKkFGiB6xEk2D6yEtuE_fB6xEhpFGlEw3FS6BdrElBFREDKmE_4FAYB7oElHFIbElLFCzB7KElOE_9FLOB7oFTBFDgDovFTEFDQFS2Ee4EtXFTCDTFFRXE_sB7KDZlE1EFRhFS_EVDDuOFFzEfJFTgEviFFfElvFRsFRADAiB6-EmQEQ1DBeFA_E1bFQaFCeFS2EfUEE7FE-EyOFTKAshDAkFChEpCFTlEjFFAtFKJE4pFHUFTGDeLFNrEnXD_UFK9FTLAUpEupDt2EfvE__FT0EmkFP_EvvEnuFMRFTFB7DEmqEhwEPmFTyFDjFS2DawFCxFG-FT5DSNDGIEu7DqqFHBFIQFT0EnKEDtEmmFO_E_5FTcEglE9gEFSFPEE_aFTGEglFSSFTOBdrEnbFS4DbDFSZFI0B7KEgyE0BEanFM7FS1B7lEkNFL1FPZFTUBdrEnsFBGE8gFTlAVPEd6EiuETDFPrFUPB7lDLBEl2EW7EkdFTbBdrEn3FOYFBvEhUFNZFBRFTVEksEfAFE-EkvFVZEXwDoZDfJE73D45FS0E_mB73DcPFDfD0iFUzCLiEHfD_uE_wFVyDw8DpxFOfDYiFR8FUWEB1DqBFCbDmDFTTFVDDgrDUwFGAFTJFVTCa7EekFKDEuAFWIE0nDriFWAExSE9WFBrFVuDVCBapFVdD45FWCFVtB7uDCpDm9ESXFQpFUJB7uDC3FUGEy2EvfFUtAtMAWAEduEjVFUnB7uDVaECbFL1FLJFUDFWnDICEkhFA6FV3EutDriFWjD0tEFEFVZFWJEu0Ef5EfuBAzFW2ERqEsjDENFQ6DozB7-E93FTRDqkFJKFVgCLiEIjEhxDqqFLjFS_BTpC_6DhrFBLFW2FBNEGWDsHEohFWxBMUFJYE2YEZXFWTFWnDWgFUwEh9FJiFWND_BFTYFAdFR2FJFFVuDW-DrRFJrFXYDr4FTvEo9FXCDXcEGhFWGFUIFAFB73FGPEGhFGRFXYFSFEu7FXqD89FXTE8HDsrFU2FYFFPVDQfDVbEzEFEFFA3FVuDLBFRIFMtFVYFXdFKhDVcFYMFNiFUzBu7Dk5FVwDYbFTqDBZAOiFO7FKzD9DFT3Ek5FTbBuQElOFMbFBbFWMFWTFYbEx0FW5D26D-RFUPBu7D4PFXEDZCFXGDqVFYhDIlExPD05E36FYaFA8EUlDytFXRFF0FYtBJdC_6D-uFSADioEiUFUDB9DFTWFUqEOTFXcFUJFOjFJYD-uFC8FJcFYnFBYESbE6fFMcFDDFZFFDFFQFEgUFXsFQ7B88FORFUlEx8FY_Eo_DM0DRFEPtE1nFEGB9HDeDDu8E4oFGtFTFFYbEjMEr4DifFMXFTUFYoFULFDaEM7FUOFZeEv6DjyEC5EVAFMHFZMFOvFP5D2nFSIFZoDvMEMXFZmFKPFYzEc9D_tFU6EeDFUsFZ0EdDEprFHHFS6B9DFU5EwYFYDAEjFU8FXtFPREkgEttEXHFSfFVtBu7EkNFZJD0MFUbFD6FZkDbdFWGFYUFZSBRXAV0FUMEVAAVxFaaBIUEkmFVLE_ZFTKFZNFViFRJD6fFVlFaGCdIFULEgaEp4EjWFaQDwSFNcFIhFEgFUtCrJD3OFaOEa5FUzAx4DcPFLHFYTFYfDCQB98CHGEK2FXgDg5FS6FbUDcgFWGFL7FZjB-GCIOE0VFUNFZiFXHB-DE0HEoREz8EOEFbfFQPD32DhzFbGEM7FQTFX7Ax4D38FbtFLXAQjFbwCLVEluDskD8LABVFb9DdDEORFSyD3dFWHFWTFblEovFcFFTNFcDElBFHbEFDEt5FTbFbUFFkFL1FLZFU9B-GDl2FY-FTKFb4El9FToFbAEjcFJPFFpB-DEoXEiDFTjE65FRLFTUFb4E1QFL0FLvFasD71FR4DROD6dE1aEruFcTBQaFT1FP6E4iFGHFUtAx4Dd8FIgFLXE7WFc2FGJFbLEPCFUCFUJFbgDeLFcGEEWFX6FZuFblFULElQFbIFcJE7YEjgFKYFaEFSTFcjB-QE11FZrFGmFb9DekEqSFT3FUVFcqBLbDJkFbdFJ-Fb9ETAFb0FMcFYOFVgFcrDneFKJFO0Di7FbaDvMFbRECzFcDE2mFP0D50FTOFb4EQTDHvFZDEkEFbTFEADfxFNhDbTFcvFbaEXKDemFc0FPfFdSENEDfJFcQDv6FSkFdCDwLFcnDkmFaVFcqD9wERzFc_FVXFbYFQbC3RDGtD95FOTFH7FS1E2lEx0FdKElKFWlFTFE1uFbyE7aAWDFbfDSNDuOFdlDlpFetDm7FYjFZbFBbFI-FbTD-eDZSEQqFcXFXtBxODImFcbFUPEz_ErHFd-EoTFebFTzB-5EmEFcgD1KFLqFeiFThDmPFHMFTkFe4FTtDK6FX1FccE1jFITFQnDsVFZtFYPE1PEPAFL_EyTFZzFeWEjSFZ8FerFdRFcTEJ2Di2FV1EpIFfhFfNFKBEplExSFOtFdHEVDEpRFaeDsIFfSFdzD9DFUmFeyFMqFeDE8KFfSD4zDrKFSXDZ2E5QFUDFejC7XFelD7aFaxFb3FINEeGEPNFa3Ff_EpwFXaEQPFfmFgFBHqD5gFRcFNOFVtBxOC3LEqNFEqDTuFfWE5jFf1FVfFUtCANDk5E7TFbXFS6FglDuHFYwEBYEEXFTKAVcFS8FeZEt0FgvFV-FLiE6PFcSFUDFglFLMFWGFY4DrtAOiB_pFYpFgCDU-FTOCANFTQEBtFUzB_pAV4D39Dt2AV4FgpEYnEVKFSoEbaFe8FZjB_pDl2FQRDOBFXMFgkFLhFcyEl-FaTEiFFfGFUcAVcFLsFTuFRnFeFB_hFOREZtFd0EcFFhIDkjEk8FeTFJ3FhmFhiFc4FVcFhCDAaFc7FTFFhAFULEdkEZcFZ_FTbAVcDAyDyAFMLFGnFTUFhyFURFOYEUBFfsFVtCANDF1FWdDiwFhOFKBE-FEp4FdrFhaETGFaDEaMFhEECwFajE6CFSMFiPEaWFdfE6KFeVFS1FglDXwFgIEAFFhsDviFXRE_OFiPEnfE3mE_VFinEnlFfZDm4FVHFiiEM-E5pFf1FeKFh-FMZFPoFdpFe2FVSFWTFgwDsqFaqEhGFiPDolFbuFePFRiFRBFhnDkTEmFFNNFjIFTrB_hFeSFOMFa8FUPFhiEqBFFYFSdEhUFbCFUJCA1DUMFhREfoFbjFbqCWeFbmFZ9DhlAWQFS6CiAC-tDiWE7lEeVFUPCAYFWVFO9EGSFWZFcjFjiEovFjYEu3E_-FWTFjuElhFWQEqyE9cFTKCA1FjvEQqFjyFU9CWeFhKDqCEZcFhNFUzCA1FWcEUfFOTFWfFX7FkLDqYFCmDKKFbpFY5CWtFI7FiREM7Fe3Fj_EFHFAtFe7Fg9FO1CWtDETEqZFhZFTFCAYDEnEkhFZgE4EFhgFatCAYDEyEnEFE-FfMFVtAMgDq1EDMFRQFZLFjbEdzEiXEF8EiZFZ5FS1CWeFXkE7aFXnFj5E4TFdEFJnFTbFkLDrZDs-FTpFjnDmsEovFgSD8REZ1FkKDmOEqSFPkFhmFlAFkSFR1FlXFa5C-tFgiFV8FTUCAYFYBFkqEr_FdwDWGCA4FaXDsiFWGFdXFkEFa5EnKFjSFeUFjOFYgCyBE6IEvOFYlFIQCA-EhpFBKFgzE__CBiFTHFGxDP5FkgFdxCA-DxWDRrEfuFj4E_sCyBEq2FheEuFE_fFmDE57Fi8EanFIGFl8CBOEw7FaeEVBFCzCyBAQZDJLEMHFcCE_aFmDAWiFhLEVAAWiFmNAG7FhjECEFf1FDJFHUCBiFDMFFYFXxFmYFmlEV8ECrFGGFmkDutFQmFS9Er5FiDFGiFl9D_RFgsFcHFdMFA3FmfFULD2uFUNFgUFK9FmJFdaFiWEJzFm5E_mFmOEA8FhXDCXFGbFmvEw6DXwFnJEJEFaFFnGC5xD1qFm9FWYFgEFnYDeTD3VEqZAWXFm0E_FFh0FTwFf2FnSE48FWdFWXD6XFMoFmqC5xFDxFMtFlrFJFCyBE8NFf1FagFQ7FmDEDTFPTFmeC5xDX5FYNFeFCBmE8rFEJFHcFnjEzjEtiFYZFmvEJ2EbCD_ZFljEhUE6LFBrCBwDUiEAWFdAFlfFm6COeE9NFf1FkDFnzCOvEBkFKuEEqFLOCBwFmEEMlFUNFmHFnuEJvFABFZPEYGFN4FnAAO7FANFfKD2OFWSFmIFotFmgFkHExSFmjFn8DSNC_dE7eFkOFnLFFpCCbDC3FOlD4GFo4ERVEmXFm3EbSFk-FnMCOeDHsFmyEQwFh3FDQCCbDyJFkTDVeFiJFo-FotEuiFnPFQuFFhFoyD-aDyXFGAFW7FomEjSEu0FnhFXBFoJFJAEWDFnrEFKFogFotDykFY9FQ_FmkEiAFVPFUSFnmE1HFosE1JEuuFaJEFlFcpFoWFI6FJfFe1FG4FZdFpbFBeFovEr_FkVFg-CCbDzUE4KD4kFksCEBAO7D8pE-rErnFqBEZ9Fa7E4cFpvETGFX4Dz0D3iFdvFpqFUiFScEiCFewE2fFpDEyzFJ8FKOFf-FplE_MFYkFHNFmTDSoDsqFakEs5FamFpVDSwDb4FSiFiyFiTFAYCCbFCMFqJFP1FqLCEFDVrFeqEdFFjGDmLFK2FmYDKHFKtFXwFKvFmNDHPD3pFbiFoADG5Ez7FXWEYBFmeDHrEcVFopFInFSCFXHCCmFbsFZVE0KFl3CCyE6BFmQEo3FrCFl8BIvFFMFmcFqQFmqANVAWpFmhFcBFFUE_5FrYECDErlD7zFriFY7ERzD4EFfAFoQDHrE6yFTuFZEFmIBIvE63FoND4yFkyFo-BIvFcsFMrFEeEPzFqFFO1FrYFF-FMrFqfDsPFRtFnMBIvFmxDlTFmzFrRBKDEr3FK6FHzFdBFrnEO_FGqFjwEgUFdGFAFFrYDXcFRbEW7Fm_FBRCC2E1vFh1AGSFh9FsbEMKDNTFk8FGVFo9FI0CC2EPLFseFowFnyFn4CCyE1_ElQE2DFr3E5dDSxE8fFgeFrMFaHD5LFqaFrID1vFi2Ff6FsVE77FpGDjQEnHFstFqiFf9Ej9FogBIvFn1FfQE2wFNFFq2CCyE21FM5EFSFVCFsQEtBDFiFtSDlyFizFtgEtOEORFM_FeQFstE3NFhvE5lFlxFbZCahEEMFadFH6FtUDphFEjFjCD6sFrMEfrEZgFWLFsIFmCAHaFH-EG3FIAFriEfxE87FlQEUtFtvFQbCDsE_oFVAFrgFrcE7YE9CFqDE9EFehFsQDpmC9SFt4EBgFt6Fb-DxlE4LFmdFrDEfrFAUFJgFh8FsPFsCFQlD5LFbWFWeFsyFnzCEGFpAFd4DveFenFpPAHaFWoEZQFWqFrIBOLD7eFk2FLXFIiFrnEvzFIlFsTFpNFu2DyPDrwE6UEVAFpaFu8EjfECqFj2DxhAT_FvBDD6DnuFIbFpfFnGFuyAWeDeMFUNFpkFuEFpmFIbFhTFrXFuyDN8Fr2Fr8FCvFpxFuSD4yFp0FsnCDvEIpFkxFp6FuVFqCDjfFsqD1LFufFTmE0iFilDhCFukFszCDvFBtFFSDgoFoVFvrFMfE_GFj8EwDFt1FnpFf5ETXFvYE_XFr_ErtDLp"
end Choice805.Orbit
