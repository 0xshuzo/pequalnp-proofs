import Mathlib

namespace ModThreeResidual805

inductive Formula
  | var (i : Fin 6)
  | both (f g : Formula)
  | either (f g : Formula)

def leaves : Formula → Nat
  | .var _ => 1
  | .both f g | .either f g => leaves f + leaves g

def eval : Formula → BitVec 6 → Bool
  | .var i, x => x.getLsbD i.val
  | .both f g, x => eval f x && eval g x
  | .either f g, x => eval f x || eval g x

def pos (a b c : Bool) : BitVec 3 := BitVec.ofBool c ++ BitVec.ofBool b ++ BitVec.ofBool a
def neg (a b c d e f : Bool) : BitVec 6 :=
  BitVec.ofBool (!f) ++ BitVec.ofBool (!e) ++ BitVec.ofBool (!d) ++ BitVec.ofBool (!c) ++ BitVec.ofBool (!b) ++ BitVec.ofBool (!a)

def pSet (t : Formula) := pos (eval t 54) (eval t 45) (eval t 27)
def nSet (t : Formula) := neg (eval t 15) (eval t 30) (eval t 46) (eval t 51) (eval t 53) (eval t 57)

private theorem posAnd (a b c g h i : Bool) :
    pos (a && g) (b && h) (c && i) = (pos a b c &&& pos g h i) := by
  unfold pos
  bv_decide

private theorem posOr (a b c g h i : Bool) :
    pos (a || g) (b || h) (c || i) = (pos a b c ||| pos g h i) := by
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

private def row : Fin 8 → Nat := ![0,
  30847736246411800194605234501554945540452448138480784255525769708319838114064,
  30423692952563587459434552509681028722165712858963294356370504134952558334224,
  46314833244887309323089193814130145392560507927687243946604807456065385009424,
  30395533825664795874986619761184535440264340355805252934605072739933512343824,
  46256755045770884791226151005045107811958422784691107871811164416424539140624,
  45408661987687257698226819457747310371465701904062693132845071809112406307104,
  76228017819957970812644683636110652810973108779879251971928965349811338490400]

def price (p : BitVec 3) (n : BitVec 6) : Nat :=
  ((row p.toFin) >>> (4*n.toNat)) % 16

private def pBits (p : Fin 8) : BitVec 3 := BitVec.ofFin p
private def nBits (n : Fin 64) : BitVec 6 := BitVec.ofFin n

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem pricesPos : ∀ (u v : Fin 8) (w : Fin 64),
    price (pBits u &&& pBits v) (nBits w) ≤ price (pBits u) (nBits w) ∧
    price (pBits u &&& pBits v) (nBits w) ≤ price (pBits v) (nBits w) ∧
    price (pBits u ||| pBits v) (nBits w) ≤ price (pBits u) (nBits w) + price (pBits v) (nBits w) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem pricesNeg : ∀ (u : Fin 8) (v w : Fin 64),
    price (pBits u) (nBits v &&& nBits w) ≤ price (pBits u) (nBits v) ∧
    price (pBits u) (nBits v &&& nBits w) ≤ price (pBits u) (nBits w) ∧
    price (pBits u) (nBits v ||| nBits w) ≤ price (pBits u) (nBits v) + price (pBits u) (nBits w) := by
  decide +kernel

private theorem joinBound (a b : BitVec 3) (c d : BitVec 6) :
    price (a &&& b) (c ||| d) ≤ price a c + price b d := by
  exact ((pricesNeg (a &&& b).toFin c.toFin d.toFin).2.2).trans
    (Nat.add_le_add (pricesPos a.toFin b.toFin c.toFin).1 (pricesPos a.toFin b.toFin d.toFin).2.1)

private theorem meetBound (a b : BitVec 3) (c d : BitVec 6) :
    price (a ||| b) (c &&& d) ≤ price a c + price b d := by
  exact ((pricesPos a.toFin b.toFin (c &&& d).toFin).2.2).trans
    (Nat.add_le_add (pricesNeg a.toFin c.toFin d.toFin).1 (pricesNeg b.toFin c.toFin d.toFin).2.1)

private theorem leaf : ∀ i : Fin 6, price (pSet (.var i)) (nSet (.var i)) ≤ 1 := by decide +kernel

theorem price_sound (t : Formula) : price (pSet t) (nSet t) ≤ leaves t := by
  induction t with
  | var i => exact leaf i
  | both l r hl hr =>
    simpa only [pSet, nSet, eval, leaves, posAnd, negAnd] using
      (joinBound (pSet l) (pSet r) (nSet l) (nSet r)).trans (Nat.add_le_add hl hr)
  | either l r hl hr =>
    simpa only [pSet, nSet, eval, leaves, posOr, negOr] using
      (meetBound (pSet l) (pSet r) (nSet l) (nSet r)).trans (Nat.add_le_add hl hr)

theorem ten_leaves (t : Formula)
    (pa : eval t 54 = true) (pb : eval t 45 = true) (pc : eval t 27 = true)
    (na : eval t 15 = false) (nb : eval t 30 = false) (nc : eval t 46 = false)
    (nd : eval t 51 = false) (ne : eval t 53 = false) (nf : eval t 57 = false) :
    10 ≤ leaves t := by
  have h := price_sound t
  rw [pSet, nSet, pa, pb, pc, na, nb, nc, nd, ne, nf] at h
  exact h

def pair (i j : Fin 6) : Formula := .both (.var i) (.var j)
def control : Formula :=
  .either (.both (pair 1 4) (.either (pair 0 3) (pair 2 5))) (.both (pair 0 3) (pair 2 5))

def positives : List (BitVec 6) := [54,45,27]
def negatives : List (BitVec 6) := [15,23,29,30,39,43,46,51,53,57,58,60]
def fits (t : Formula) : Prop :=
  (∀ a ∈ positives, eval t a = true) ∧ (∀ b ∈ negatives, eval t b = false)

theorem exactMinimum : (∃ t : Formula, fits t ∧ leaves t = 10) ∧
    ∀ t : Formula, fits t → 10 ≤ leaves t := by
  constructor
  · refine ⟨control, ?_, rfl⟩
    simp only [fits, positives, negatives, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    decide
  · intro t h
    apply ten_leaves t <;> first | apply h.1; decide | apply h.2; decide

end ModThreeResidual805
