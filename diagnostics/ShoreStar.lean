import PEqualNP.Defs
namespace ShoreStar
abbrev I := Fin 31
abbrev J := Fin 19
abbrev Physical := J → Finset I × Finset I
def matrix : List Nat := [1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736]
def source : List Nat := [15, 112, 73857, 0, 0, 132114, 0, 82952, 7168, 141316, 73986, 0, 896, 147522, 132228, 0, 135681, 69700, 57344, 215041, 196900, 0, 200728, 66068, 67656, 139304, 99329, 229506, 164360, 131393, 66082]
def enabled : List Nat := [283397, 284758, 277044, 287057, 348320, 314508, 428304, 458752, 300808, 318024, 524287, 305252, 303529, 267059, 295636, 278746, 279609, 265381, 307242, 308241, 362768, 289538, 265576, 271794, 265874, 266700, 271936, 276611, 311846, 312769, 413856]
def free : List Nat := [0, 0, 0, 282784, 327680, 0, 493840, 0, 0, 0, 0, 327680, 0, 0, 0, 393216, 0, 0, 0, 0, 0, 393216, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def bit (p c : I) := (matrix.getD p.val 0).testBit c.val
def src (p : I) (k : J) := (source.getD p.val 0).testBit k.val
def en (c : I) (k : J) := (enabled.getD c.val 0).testBit k.val
def allow (p : I) (k : J) := (free.getD p.val 0).testBit k.val
def Covers (B : Physical) (p : I) := ∀ c : I, bit p c=false → ∃ k : J,p∈(B k).1 ∧ c∈(B k).2
def Legal (B : Physical) := ∀ k : J,∀ p∈(B k).1,∀ c∈(B k).2,bit p c=false
def Fixed (B : Physical) := ∀ p : I, bit p 10=false → ∀ k : J, (p∈(B k).1 ↔ src p k=true)
def FiniteRows (B : Physical) := ∀ p : I,bit p 10=false → Covers B p
def Alone (u l : I) := ∀ k : J,allow u k=true → en l k=true → k=18
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
theorem blocked : ∀ l : I,∀ k : J,en l k=false →
    ∃ p : I,bit p 10=false ∧ src p k=true ∧ bit p l=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
theorem privateCell : ∀ u : I,∀ k : J,bit u 10=true → allow u k=false →
    ∃ p l : I,bit p 10=false ∧ bit p l=false ∧ bit u l=true ∧
        ∀ j : J,src p j=true → en l j=true → j=k := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
theorem forcedCell : ∀ u : I,bit u 10=true → u≠6 → ∃ l : I,bit u l=false ∧ Alone u l := by
  unfold Alone
  decide +kernel
def separation (a b : I) := ∃ l : I,bit a l=false ∧ bit b l=true ∧ Alone a l
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
theorem conflict : ∀ a b : I,bit a 10=true → bit b 10=true → a≠6 → b≠6 → a≠b →
    separation a b ∨ separation b a := by
  unfold separation Alone
  decide +kernel
theorem usable {B : Physical} (s : Legal B) (f : Fixed B) {k : J} {l : I}
    (m : l∈(B k).2) : en l k=true := by
  cases h : en l k with
  | true => rfl
  | false =>
    obtain ⟨p,hp,seed,bad⟩ := blocked l k h
    have same := s k p ((f p hp k).mpr seed) l m
    rw [bad] at same
    contradiction
theorem possible {B : Physical} (s : Legal B) (f : Fixed B) (allp : FiniteRows B)
    {u : I} (hu : bit u 10=true) {k : J} (m : u∈(B k).1) : allow u k=true := by
  cases h : allow u k with
  | true => rfl
  | false =>
    obtain ⟨p,l,hp,hl,inc,only⟩ := privateCell u k hu h
    obtain ⟨j,hj,hc⟩ := allp p hp l hl
    have same := only j ((f p hp j).mp hj) (usable s f hc)
    subst j
    have contra := s k u m l hc
    rw [inc] at contra
    contradiction
theorem central {B : Physical} (s : Legal B) (f : Fixed B) (allp : FiniteRows B)
    {u : I} (hu : bit u 10=true) (ne : u≠6) (cp : Covers B u) : u∈(B 18).1 := by
  obtain ⟨l,hl,only⟩ := forcedCell u hu ne
  obtain ⟨k,hp,hc⟩ := cp l hl
  have eq := only k (possible s f allp hu hp) (usable s f hc)
  exact eq ▸ hp
theorem twoShore {B : Physical} (s : Legal B) (f : Fixed B) (allp : FiniteRows B)
    {u v : I} (hu : bit u 10=true) (hv : bit v 10=true) (cu : Covers B u) (cv : Covers B v) :
    u=6 ∨ v=6 ∨ u=v := by
  by_contra! h
  obtain ⟨nu,nv,ne⟩ := h
  have impossible {a b : I} (ha : bit a 10=true) (ca : Covers B a) (mb : b∈(B 18).1)
      (ex : separation a b) : False := by
    obtain ⟨l,la,lb,one⟩ := ex
    obtain ⟨k,ak,lk⟩ := ca l la
    have fixedK := one k (possible s f allp ha ak) (usable s f lk)
    have bad := s 18 b mb l (fixedK ▸ lk)
    rw [lb] at bad
    contradiction
  rcases conflict u v hu hv nu nv ne with left|right
  · exact impossible hu cu (central s f allp hv nv cv) left
  · exact impossible hv cv (central s f allp hu nu cu) right
end ShoreStar
