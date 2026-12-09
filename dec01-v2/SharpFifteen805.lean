import Mathlib

namespace SharpMixedControl805

inductive Formula
  | var (i : Fin 12)
  | both (f g : Formula)
  | either (f g : Formula)

def leaves : Formula → Nat
  | .var _ => 1
  | .both f g | .either f g => leaves f + leaves g

def eval : Formula → BitVec 12 → Bool
  | .var i, x => x.getLsbD i.val
  | .both f g, x => eval f x && eval g x
  | .either f g, x => eval f x || eval g x

def pos (a0 a1 a2 a3 a4 : Bool) : BitVec 5 := BitVec.ofBool a4 ++ BitVec.ofBool a3 ++ BitVec.ofBool a2 ++ BitVec.ofBool a1 ++ BitVec.ofBool a0
def pSet (t : Formula) := pos (eval t 1190) (eval t 1314) (eval t 1332) (eval t 2196) (eval t 2214)
private theorem posAnd (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool) :
    pos (a0 && b0) (a1 && b1) (a2 && b2) (a3 && b3) (a4 && b4) = (pos a0 a1 a2 a3 a4 &&& pos b0 b1 b2 b3 b4) := by
  unfold pos
  bv_decide
private theorem posOr (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool) :
    pos (a0 || b0) (a1 || b1) (a2 || b2) (a3 || b3) (a4 || b4) = (pos a0 a1 a2 a3 a4 ||| pos b0 b1 b2 b3 b4) := by
  unfold pos
  bv_decide
def neg (a0 a1 a2 a3 a4 a5 a6 : Bool) : BitVec 7 := BitVec.ofBool (!a6) ++ BitVec.ofBool (!a5) ++ BitVec.ofBool (!a4) ++ BitVec.ofBool (!a3) ++ BitVec.ofBool (!a2) ++ BitVec.ofBool (!a1) ++ BitVec.ofBool (!a0)
def nSet (t : Formula) := neg (eval t 438) (eval t 1174) (eval t 1202) (eval t 2342) (eval t 3126) (eval t 3462) (eval t 3504)
private theorem negAnd (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : Bool) :
    neg (a0 && b0) (a1 && b1) (a2 && b2) (a3 && b3) (a4 && b4) (a5 && b5) (a6 && b6) = (neg a0 a1 a2 a3 a4 a5 a6 ||| neg b0 b1 b2 b3 b4 b5 b6) := by
  unfold neg
  bv_decide
private theorem negOr (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : Bool) :
    neg (a0 || b0) (a1 || b1) (a2 || b2) (a3 || b3) (a4 || b4) (a5 || b5) (a6 || b6) = (neg a0 a1 a2 a3 a4 a5 a6 &&& neg b0 b1 b2 b3 b4 b5 b6) := by
  unfold neg
  bv_decide
private def row : Fin 32 → Nat := ![0,
  3522835809043741198666001001140755882215628443761187324137282282076301258594750605658166315636940104698290446977219915742291692773763403853274234105176336,
  3575415447972450408711546501302274460642740842197277944247159904204139212757980422297020405699126840145486133537287525207264961770754442285292203003683088,
  5363109533045377182477847826371241792771997508962541693468552074213271133694897380683208924647051713882717448830646093346730768893323338688865222953935120,
  3522835809043741198665989910292749070943424427044270418313558746574383390765414564377199968708449711446883719944292515252291014026003750518807470673043728,
  4469269309968623548586237077310553199573299619613518038661470448196276454086612316659145366517901639973090852056657313854593823670915702854212155611357456,
  4469269309968623548683148167849330869141365230236770836095397333785590148096209167944529537830558830592487678222529710598537511253948249776120585395446032,
  6256963395041550322400994317332560991067267827091743343652910773623584973664677476465910468305643109813574682869217903982719354778700144513991297001988368,
  3575210857949902865825597443460740895290942580272974478753767866394945617074022040024127011479755533762516477326607585393181758663501433793638737602744592,
  5310338943001297784596851026460424419876650368067950022870800133396804602932118176233681937938620753651973200078967230982919931585756261133066220571013664,
  7150626305922353274537143944763015355933683422470252423000927770599084829832002462321147417178882373908002610863895110600446720434255876078930940606427680,
  7150626305922353274537143944763015355938772284611223803283477933982680099210766802351607047295411600538281154473823258643779580029383289527129937681723936,
  5310338943001297784593812134106514233049757857138854489894630047714339667625022103091985497333468923453390161692357519435509668162480337766414253347123744,
  6256772443926180134517087102630221737236793826661439669771361774230092068504089406839290326691138597108071574018178540640795460347517894048192102522761760,
  7150830892835394417506655206012246121365771312090194844875837206205785383846392800559713324338686326406608761985514912814254260240029718845280412180296224,
  8044466528999106908331844342652229528730762034139664974762802099657400588082154566646055428478880066948555404830739130768920991455302335707971243913392672,
  3522835809043741198711606568144763823392084693208034539629461855579734218027377365229191191027839872754483274122207857494924968298053620859480864600428816,
  4364110032098962977508408136659640443157958544915616035868918323189928494884141439785831110275780301042994279207323594319159837164521068679861940905914656,
  5363122369675419070647194181851452018980952223266722246736730108179046698544103861475812697940756312867294548854886051109504381040088830798260072654975264,
  7045657978959946321276550503040378741660008568952470662974344714198222246294261619467208444393718086006442747167866615053313992035140197798998961578717472,
  5310543533023845327431494560767188256836849489829128423797220272185638763359318668657757971786720394410273623442750460416337745518434359235370658252796192,
  6151817755883192687384939753979690148461310679603447008167263088181227566685976555443144886264568012096816150393877835561177046812732561964345894236139808,
  6256976231671592210615945543952288591585261666017374477310630073802732931113972503119767322083934523382087643936751636933032622375742266546069110489493792,
  7939511840956119461199696994001697939955278887081672313158703413608536086264041715249909988052309481937299981206438425689302577920517003624125035626770720,
  4469064719946076005845655024949555741289541512336462019687670158269136742254769855801754702427591201971998083705573145561137675253468357943144133094871312,
  6148339725499884459241605237588200511478916984511767456950710301159712402954827079090020469089599527679233332287183150458626145393496211986278280598729248,
  7150626305922353274585600552872197485030617041942672926633285344862678916822267253903763402518629530302299675708748584754359642656282706396160263770485280,
  8829901311280287309138193697041043835484247577149382562761171225903599505463339590259650965682660242163264783929382109703627474723573100749700069087916576,
  6256772443926180134610960040170449381218873344580692830255734817735066786011781703097979420742882014104942487553648685365342814711924458486438176991818272,
  7936047449284114169118125764060243405512527164211171538057851934206638372651505520692141695002908133578284906239109152719448959674153469118878087237415456,
  7150830892835394417555111814121428250462704931562615348508194780469379470836657592142329309678433482800905826830368386968167182462056549162509735344353824,
  9723741534357040942932894094930258008276237326677823734240495391578319994334727354554099346866128708573539034286297981828768886149492146930541375319585312]
def price (p : BitVec 5) (n : BitVec 7) : Nat :=
  ((row p.toFin) >>> (4*n.toNat)) % 16

private def pBits (p : Fin 32) : BitVec 5 := BitVec.ofFin p
private def nBits (n : Fin 128) : BitVec 7 := BitVec.ofFin n

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem pricesPos : ∀ (u v : Fin 32) (w : Fin 128),
    price (pBits u &&& pBits v) (nBits w) ≤ price (pBits u) (nBits w) ∧
    price (pBits u &&& pBits v) (nBits w) ≤ price (pBits v) (nBits w) ∧
    price (pBits u ||| pBits v) (nBits w) ≤ price (pBits u) (nBits w) + price (pBits v) (nBits w) := by
  intro u
  fin_cases u <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem pricesNeg : ∀ (u : Fin 32) (v w : Fin 128),
    price (pBits u) (nBits v &&& nBits w) ≤ price (pBits u) (nBits v) ∧
    price (pBits u) (nBits v &&& nBits w) ≤ price (pBits u) (nBits w) ∧
    price (pBits u) (nBits v ||| nBits w) ≤ price (pBits u) (nBits v) + price (pBits u) (nBits w) := by
  intro u
  fin_cases u <;> decide +kernel

private theorem joinBound (a b : BitVec 5) (c d : BitVec 7) :
    price (a &&& b) (c ||| d) ≤ price a c + price b d := by
  exact ((pricesNeg (a &&& b).toFin c.toFin d.toFin).2.2).trans
    (Nat.add_le_add (pricesPos a.toFin b.toFin c.toFin).1 (pricesPos a.toFin b.toFin d.toFin).2.1)

private theorem meetBound (a b : BitVec 5) (c d : BitVec 7) :
    price (a ||| b) (c &&& d) ≤ price a c + price b d := by
  exact ((pricesPos a.toFin b.toFin (c &&& d).toFin).2.2).trans
    (Nat.add_le_add (pricesNeg a.toFin c.toFin d.toFin).1 (pricesNeg b.toFin c.toFin d.toFin).2.1)


def neighbours : Fin 4 → BitVec 12 := ![1752,609,539,123]
def distinguished (t : Formula) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => eval t 585 = true ∧ eval t (neighbours i) = false)

private theorem mem_distinguished (t : Formula) (i : Fin 4) :
    i ∈ distinguished t ↔ eval t 585 = true ∧ eval t (neighbours i) = false := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

private theorem dist_union (t a b : Formula)
    (h : ∀ i, i ∈ distinguished t → i ∈ distinguished a ∨ i ∈ distinguished b) :
    (distinguished t).card ≤ (distinguished a).card + (distinguished b).card := by
  apply (Finset.card_le_card (show distinguished t ⊆ distinguished a ∪ distinguished b from
    fun i hi => Finset.mem_union.mpr (h i hi))).trans
  exact Finset.card_union_le _ _

private theorem both_dist (a b : Formula) :
    (distinguished (.both a b)).card ≤ (distinguished a).card + (distinguished b).card := by
  apply dist_union
  intro i
  simp only [mem_distinguished, eval]
  cases eval a 585 <;> cases eval b 585 <;> cases eval a (neighbours i) <;>
    cases eval b (neighbours i) <;> decide

private theorem either_dist (a b : Formula) :
    (distinguished (.either a b)).card ≤ (distinguished a).card + (distinguished b).card := by
  apply dist_union
  intro i
  simp only [mem_distinguished, eval]
  cases eval a 585 <;> cases eval b 585 <;> cases eval a (neighbours i) <;>
    cases eval b (neighbours i) <;> decide

private theorem leaf : ∀ i : Fin 12,
    price (pSet (.var i)) (nSet (.var i)) + (distinguished (.var i)).card ≤ 1 := by decide +kernel

theorem price_sound (t : Formula) :
    price (pSet t) (nSet t) + (distinguished t).card ≤ leaves t := by
  induction t with
  | var i => exact leaf i
  | both l r hl hr =>
    have h : price (pSet (.both l r)) (nSet (.both l r)) ≤
        price (pSet l) (nSet l) + price (pSet r) (nSet r) := by
      simpa only [pSet, nSet, eval, posAnd, negAnd] using joinBound (pSet l) (pSet r) (nSet l) (nSet r)
    have hdist := both_dist l r
    simp only [leaves]
    omega
  | either l r hl hr =>
    have h : price (pSet (.either l r)) (nSet (.either l r)) ≤
        price (pSet l) (nSet l) + price (pSet r) (nSet r) := by
      simpa only [pSet, nSet, eval, posOr, negOr] using meetBound (pSet l) (pSet r) (nSet l) (nSet r)
    have hdist := either_dist l r
    simp only [leaves]
    omega

inductive Signed
  | lit (i : Fin 12) (positive : Bool)
  | both (a b : Signed)
  | either (a b : Signed)

def evalS : Signed → BitVec 12 → Bool
  | .lit i s, x => if s then x.getLsbD i.val else !(x.getLsbD i.val)
  | .both a b, x => evalS a x && evalS b x
  | .either a b, x => evalS a x || evalS b x

def countS : Signed → Nat
  | .lit _ _ => 1
  | .both a b | .either a b => countS a + countS b

private def p (i : Fin 12) := Signed.lit i true
private def n (i : Fin 12) := Signed.lit i false

def exampleS : Signed :=
  (.both (.both (.both (.either (p 2) (.both (n 4) (n 7))) (.either (p 5) (.both (n 1) (n 10)))) (.either (.both (n 2) (n 8)) (.both (.either (p 1) (p 4)) (.either (p 10) (p 11))))) (.either (p 7) (.both (.either (n 5) (p 8)) (n 11))))
def exampleP : Formula :=
  (.either (.both (.both (.both (.var 0) (.var 3)) (.var 6)) (.var 9)) (.both (.both (.either (.both (.var 5) (.var 10)) (.both (.var 11) (.var 7))) (.either (.var 8) (.both (.var 7) (.var 2)))) (.either (.both (.var 4) (.var 2)) (.both (.var 5) (.var 1)))))
def words : List (BitVec 12) := [585,2185,1289,2129,1169,785,1121,673,2337,2122,1162,778,1106,658,2322,610,2210,1314,1100,652,2316,596,2196,1300,2148,1188,804]

def good (x : BitVec 12) := words.any (fun w => (w &&& x) == w)
def weight (x : BitVec 12) := (Finset.univ.filter (fun i : Fin 12 => x.getLsbD i)).card
def band (x : BitVec 12) := decide (4 ≤ weight x ∧ weight x ≤ 6)

def Fits (t : Formula) := ∀ j : Fin 4096, band (.ofFin j) = true →
    (evalS exampleS (.ofFin j) = true → eval t (.ofFin j) = true) ∧
    (good (.ofFin j) = false → eval t (.ofFin j) = false)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem controlFits : Fits exampleP := by unfold Fits; decide +kernel

private theorem yes (t : Formula) (h : Fits t) (i : Fin 4096) (b : band (.ofFin i) = true)
    (s : evalS exampleS (.ofFin i) = true) : eval t (.ofFin i) = true := (h i b).1 s
private theorem no (t : Formula) (h : Fits t) (i : Fin 4096) (b : band (.ofFin i) = true)
    (s : good (.ofFin i) = false) : eval t (.ofFin i) = false := (h i b).2 s

def exceptionalEval : Signed → BitVec 12 → Bool
  | .lit i positive, x => !positive && !(x.getLsbD i.val)
  | .both a b, x => exceptionalEval a x && exceptionalEval b x
  | .either a b, x => exceptionalEval a x || exceptionalEval b x

theorem exceptional_and_weight_five : exceptionalEval exampleS 585 = true ∧
    weight 1190 = 5 ∧ evalS exampleS 1190 = true := by decide +kernel

theorem exact_replacement : countS exampleS = 16 ∧ Fits exampleP ∧ leaves exampleP = 15 ∧
    ∀ t : Formula, Fits t → 15 ≤ leaves t := by
  refine ⟨rfl, controlFits, rfl, ?_⟩
  intro t h
  have h585 : eval t 585 = true := yes t h 585 (by decide +kernel) (by decide +kernel)
  have h1190 : eval t 1190 = true := yes t h 1190 (by decide +kernel) (by decide +kernel)
  have h1314 : eval t 1314 = true := yes t h 1314 (by decide +kernel) (by decide +kernel)
  have h1332 : eval t 1332 = true := yes t h 1332 (by decide +kernel) (by decide +kernel)
  have h2196 : eval t 2196 = true := yes t h 2196 (by decide +kernel) (by decide +kernel)
  have h2214 : eval t 2214 = true := yes t h 2214 (by decide +kernel) (by decide +kernel)
  have h438 : eval t 438 = false := no t h 438 (by decide +kernel) (by decide +kernel)
  have h1174 : eval t 1174 = false := no t h 1174 (by decide +kernel) (by decide +kernel)
  have h1202 : eval t 1202 = false := no t h 1202 (by decide +kernel) (by decide +kernel)
  have h2342 : eval t 2342 = false := no t h 2342 (by decide +kernel) (by decide +kernel)
  have h3126 : eval t 3126 = false := no t h 3126 (by decide +kernel) (by decide +kernel)
  have h3462 : eval t 3462 = false := no t h 3462 (by decide +kernel) (by decide +kernel)
  have h3504 : eval t 3504 = false := no t h 3504 (by decide +kernel) (by decide +kernel)
  have h1752 : eval t 1752 = false := no t h 1752 (by decide +kernel) (by decide +kernel)
  have h609 : eval t 609 = false := no t h 609 (by decide +kernel) (by decide +kernel)
  have h539 : eval t 539 = false := no t h 539 (by decide +kernel) (by decide +kernel)
  have h123 : eval t 123 = false := no t h 123 (by decide +kernel) (by decide +kernel)
  have full : distinguished t = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    apply (mem_distinguished _ _).mpr
    refine ⟨h585, ?_⟩
    fin_cases i <;> first | exact h1752 | exact h609 | exact h539 | exact h123
  have z := price_sound t
  rw [full, pSet, nSet, h1190, h1314, h1332, h2196, h2214, h438, h1174, h1202, h2342, h3126, h3462, h3504] at z
  exact z

end SharpMixedControl805
