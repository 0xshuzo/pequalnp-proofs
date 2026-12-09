import Mathlib

namespace FiniteSignedControl805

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

def pos (a b c d : Bool) : BitVec 4 := BitVec.ofBool d ++ BitVec.ofBool c ++ BitVec.ofBool b ++ BitVec.ofBool a
def neg (a b c d e f : Bool) : BitVec 6 :=
  BitVec.ofBool (!f) ++ BitVec.ofBool (!e) ++ BitVec.ofBool (!d) ++ BitVec.ofBool (!c) ++ BitVec.ofBool (!b) ++ BitVec.ofBool (!a)

def pSet (t : Formula) := pos (eval t 1188) (eval t 1300) (eval t 1318) (eval t 3220)
def nSet (t : Formula) := neg (eval t 438) (eval t 1174) (eval t 1202) (eval t 3126) (eval t 3364) (eval t 3462)

private theorem posAnd (a b c d g h i j : Bool) :
    pos (a && g) (b && h) (c && i) (d && j) = (pos a b c d &&& pos g h i j) := by
  unfold pos
  bv_decide

private theorem posOr (a b c d g h i j : Bool) :
    pos (a || g) (b || h) (c || i) (d || j) = (pos a b c d ||| pos g h i j) := by
  unfold pos
  bv_decide

private theorem negAnd (a b c d e f g h i j k l : Bool) :
    neg (a && g) (b && h) (c && i) (d && j) (e && k) (f && l) = (neg a b c d e f ||| neg g h i j k l) := by
  unfold neg
  bv_decide

private theorem negOr (a b c d e f g h i j k l : Bool) :
    neg (a || g) (b || h) (c || i) (d || j) (e || k) (f || l) = (neg a b c d e f &&& neg g h i j k l) := by
  unfold neg
  bv_decide

private def row : Fin 16 → Nat := ![0,
  30423686050817239062351193890718816934477658042240579829673150575459193397520,
  22704331223003175466538483245227977568471482443429513917549643902817912561936,
  45862631282452404951081313931290760592226191805233435462290081943500183646736,
  30423803838824227843077989727280040346835998153236604555716139956514395857168,
  45862631280662068674350615905468636866668991407120776335544537068281354330384,
  38143276454645334855929474464027253231318427770634411361735934957970480242960,
  61301576512297234563079107644682882682857484325811861921745891724260328682000,
  23158417818705962633894886266172928351426408606503906321259253496835745059088,
  45832594424032079075915893063081176656563274012454568978086030814615995232784,
  38143275994521918236316157547565681181582647690328629945512971598895803085328,
  61271539653869915187252815598245966742096154968820953625972480908264562836240,
  53582221226164050307760396363530271150142476886722310832912136118859032769040,
  61271539653876908687915315077830996588754607377334765483957417307438156165648,
  53582221226164077625707148766364956844429593017533527389699262654048370766352,
  76680448025294418923669971597215555305061688397499763300742492620988992275216]

def price (p : BitVec 4) (n : BitVec 6) : Nat :=
  ((row p.toFin) >>> (4*n.toNat)) % 16

private def pBits (p : Fin 16) : BitVec 4 := BitVec.ofFin p
private def nBits (n : Fin 64) : BitVec 6 := BitVec.ofFin n

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem pricesPos : ∀ (u v : Fin 16) (w : Fin 64),
    price (pBits u &&& pBits v) (nBits w) ≤ price (pBits u) (nBits w) ∧
    price (pBits u &&& pBits v) (nBits w) ≤ price (pBits v) (nBits w) ∧
    price (pBits u ||| pBits v) (nBits w) ≤ price (pBits u) (nBits w) + price (pBits v) (nBits w) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem pricesNeg : ∀ (u : Fin 16) (v w : Fin 64),
    price (pBits u) (nBits v &&& nBits w) ≤ price (pBits u) (nBits v) ∧
    price (pBits u) (nBits v &&& nBits w) ≤ price (pBits u) (nBits w) ∧
    price (pBits u) (nBits v ||| nBits w) ≤ price (pBits u) (nBits v) + price (pBits u) (nBits w) := by
  decide +kernel

private theorem joinBound (a b : BitVec 4) (c d : BitVec 6) :
    price (a &&& b) (c ||| d) ≤ price a c + price b d := by
  exact ((pricesNeg (a &&& b).toFin c.toFin d.toFin).2.2).trans
    (Nat.add_le_add (pricesPos a.toFin b.toFin c.toFin).1 (pricesPos a.toFin b.toFin d.toFin).2.1)

private theorem meetBound (a b : BitVec 4) (c d : BitVec 6) :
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
  .both (.both (.both (.either (.both (.both (n 2) (n 7)) (n 8))
            (.both (.either (p 4) (p 5)) (p 10))) (.either (p 2) (n 10)))
        (.either (p 8) (.both (n 1) (.either (n 4) (p 11)))))
    (.either (.either (p 1) (p 7)) (.both (n 5) (n 11)))

def exampleP : Formula :=
  .either (.both (.both (.both (.var 0) (.var 3)) (.var 6)) (.var 9))
    (.both (.both (.both (.var 2) (.var 10))
              (.either (.both (.var 7) (.either (.var 5) (.var 11)))
                (.both (.var 8) (.either (.var 1) (.var 4)))))
      (.either (.var 4) (.var 5)))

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

theorem exact_replacement : countS exampleS = 16 ∧ Fits exampleP ∧ leaves exampleP = 14 ∧
    ∀ t : Formula, Fits t → 14 ≤ leaves t := by
  refine ⟨rfl, controlFits, rfl, ?_⟩
  intro t h
  have h585 : eval t 585 = true := yes t h 585 (by decide +kernel) (by decide +kernel)
  have h1188 : eval t 1188 = true := yes t h 1188 (by decide +kernel) (by decide +kernel)
  have h1300 : eval t 1300 = true := yes t h 1300 (by decide +kernel) (by decide +kernel)
  have h1318 : eval t 1318 = true := yes t h 1318 (by decide +kernel) (by decide +kernel)
  have h3220 : eval t 3220 = true := yes t h 3220 (by decide +kernel) (by decide +kernel)
  have h438 : eval t 438 = false := no t h 438 (by decide +kernel) (by decide +kernel)
  have h1174 : eval t 1174 = false := no t h 1174 (by decide +kernel) (by decide +kernel)
  have h1202 : eval t 1202 = false := no t h 1202 (by decide +kernel) (by decide +kernel)
  have h3126 : eval t 3126 = false := no t h 3126 (by decide +kernel) (by decide +kernel)
  have h3364 : eval t 3364 = false := no t h 3364 (by decide +kernel) (by decide +kernel)
  have h3462 : eval t 3462 = false := no t h 3462 (by decide +kernel) (by decide +kernel)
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
  rw [full, pSet, nSet, h1188, h1300, h1318, h3220, h438, h1174, h1202, h3126, h3364, h3462] at z
  exact z

end FiniteSignedControl805
