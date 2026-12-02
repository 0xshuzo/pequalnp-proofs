import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9743_aux.DoubleStar
abbrev V := Fin 42
abbrev Pin := Fin 43
abbrev Board := V → Bool
def edgeList : List (ℕ × ℕ) := [(0,26),(0,28),(0,38),(0,41),(1,21),(1,22),(1,27),(1,29),(1,39),(2,22),(2,23),(2,28),(2,30),(2,40),(3,23),(3,24),(3,29),(3,31),(3,41),(4,21),(4,24),(4,25),(4,30),(4,32),(5,22),(5,25),(5,26),(5,31),(5,33),(6,23),(6,26),(6,27),(6,32),(6,34),(7,24),(7,27),(7,28),(7,33),(7,35),(8,25),(8,28),(8,29),(8,34),(8,36),(9,26),(9,29),(9,30),(9,35),(9,37),(10,27),(10,30),(10,31),(10,36),(10,38),(11,28),(11,31),(11,32),(11,37),(11,39),(12,29),(12,32),(12,33),(12,38),(12,40),(13,30),(13,33),(13,34),(13,39),(13,41),(14,21),(14,31),(14,34),(14,35),(14,40),(15,22),(15,32),(15,35),(15,36),(15,41),(16,21),(16,23),(16,33),(16,36),(16,37),(17,22),(17,24),(17,34),(17,37),(17,38),(18,23),(18,25),(18,35),(18,38),(18,39),(19,24),(19,26),(19,36),(19,39),(19,40),(20,25),(20,27),(20,37),(20,40),(20,41)]
def edge (x : Board) := edgeList.any fun e => x (Fin.ofNat 42 e.1) && x (Fin.ofNat 42 e.2)
def rect (x : Board) := ([26,28,38,41] : List V).any x && ([0,5,6,9,19] : List V).any x
def val (x : Board) (p : Pin) : Bool := if h : p.val < 42 then x ⟨p.val,h⟩ else true
def negTable : Array Nat := #[268435489, 268435490, 274877906980, 268435496, 268435504, 268435488, 268435552, 274877907104, 274877907232, 268436000, 268436512, 274877909024, 268439584, 268443680, 268451872, 268468256, 268501024, 268566560, 268697632, 268959776, 269484064, 270532640, 272629824, 276824096, 285212704, 301989952, 335544352, 402653216, 268435488, 805306400, 1342177312, 2415919168, 4563402784, 8858370112, 17448304672, 34628173856, 68987912224, 137707388960, 275146342432, 550024249376, 1099780063264, 2199291691040, 268435488]
def test (p : Pin) : Board := fun i=>negTable[p.val]!.testBit i.val
def dyad (e : Fin 104) : Board := fun i=>
  let cell:=edgeList[e.val]!
  decide (i.val=cell.1 ∨ i.val=cell.2)
set_option maxHeartbeats 0 in
theorem separators : ∀p : Pin, p≠0 → p≠26 →
    rect (test p)=true ∧ val (test p) p=true ∧ edge (test p)=false := by decide +kernel
set_option maxHeartbeats 0 in
theorem saturated : ∀ e : Fin 104, ∀p : Pin, (p=0 ∨ p=26) →
    val (dyad e) p=true → rect (dyad e)=true := by decide +kernel

/-- An AND gate which globally rejects all negative boards and whose left arm
receives the double star through ORs can only have primitive right pins 0,26. -/
theorem opp {left right : Board→Bool} {p : Pin}
    (major : ∀ x, rect x=true → left x=true)
    (raw : ∀ x, val x p=true → right x=true)
    (safe : ∀ x, left x=true → right x=true → edge x=true) : p=0 ∨ p=26 := by
  by_contra absent
  obtain ⟨hr,hp,hn⟩:=separators p (fun h=>absent (Or.inl h)) (fun h=>absent (Or.inr h))
  have yes:=safe _ (major _ hr) (raw _ hp)
  rw [hn] at yes
  contradiction

/-- On any hypothetical fresh positive, the right arm would have to be lit by
a primitive pin. The upstream double-star gate already lights that positive. -/
theorem noFresh {left right : Board→Bool} (raw : Finset Pin)
    (major : ∀ x, rect x=true → left x=true)
    (visible : ∀ p∈raw, ∀x, val x p=true → right x=true)
    (safe : ∀ x, left x=true → right x=true → edge x=true)
    (e : Fin 104) (fresh : rect (dyad e)=false)
    (primitiveActivation : right (dyad e)=true → ∃ p∈raw,val (dyad e) p=true) :
    right (dyad e)=false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨p,hp,on⟩:=primitiveActivation hit
  have allowed:=opp major (visible p hp) safe
  have yes:=saturated e p allowed on
  rw [fresh] at yes
  contradiction
end PEqualNP.Outside.L_meta_9743_aux.DoubleStar
