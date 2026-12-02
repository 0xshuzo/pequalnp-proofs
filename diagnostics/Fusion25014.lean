import PEqualNP.Defs

namespace PEqualNP.Outside.Fusion25014

abbrev V := Fin 8
abbrev Cell := V × V
def edge (i j : V) : Bool := (14500150567228511850 : Nat).testBit (8*i.val+j.val)

def fits (p : Cell) (prior : List Cell) : Bool :=
  !(edge p.1 p.2) && prior.all fun q => decide (p.1=q.1) ||
    (decide (p.2≠q.2) && (edge p.1 q.2 == edge q.1 p.2))

def branch (a : List Cell) : Bool :=
  decide (a.length < 6) ||
  (a == [(5,0),(4,1),(3,6),(2,5),(1,3),(0,2)]) ||
  (a == [(6,0),(4,5),(3,3),(2,1),(1,6),(0,2)]) ||
  (a == [(5,4),(4,5),(3,3),(2,1),(1,6),(0,2)])

def check : List V → List Cell → Bool
  | [], a => branch a
  | r::rs, a => check rs a && (List.finRange 8).all fun c =>
      !(fits (r,c) a) || check rs ((r,c)::a)

set_option maxRecDepth 8000 in
theorem finiteCheck : check (List.finRange 8) [] = true := by decide +kernel

def add (pick : V → Option V) (a : List Cell) (r : V) :=
  match pick r with | none => a | some c => (r,c)::a

private theorem checkedPath (pick : V → Option V)
    (negative : ∀ i j, pick i = some j → edge i j = false)
    (relative : ∀ i j k l, pick i = some j → pick k = some l →
       i ≠ k → j ≠ l ∧ edge i l = edge k j)
    (rows : List V) (a : List Cell) (consistent : ∀ q∈a, pick q.1 = some q.2)
    (h : check rows a = true) : branch (rows.foldl (add pick) a) = true := by
  induction rows generalizing a with
  | nil => exact h
  | cons r rs ih =>
    change (_ && _) = true at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨skip,take⟩
    cases hc : pick r with
    | none =>
      simpa [List.foldl,add,hc] using ih a consistent skip
    | some c =>
      have hf : fits (r,c) a = true := by
        simp only [fits,negative r c hc,Bool.not_false,Bool.true_and,List.all_eq_true]
        intro q hq
        by_cases he : r = q.1
        · simp [he]
        · obtain ⟨hd,hs⟩ := relative r c q.1 q.2 hc (consistent q hq) he
          simp [hd,hs]
      have allowed := take c (List.mem_finRange c)
      simp [hf] at allowed
      have ok : ∀ q∈(r,c)::a, pick q.1=some q.2 := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl|old
        · exact hc
        · exact consistent _ old
      simpa [List.foldl,add,hc] using ih ((r,c)::a) ok allowed

theorem rowSeparated : ∀ i j : V, i ≠ j → ∃ c : V, edge i c ≠ edge j c := by decide +kernel
theorem missing : ∀ i : V, ∃ c : V, edge i c = false := by decide +kernel

def selected (pick : V → Option V) := (List.finRange 8).foldl (add pick) []

theorem fusionClass {α : Type*} [SemilatticeSup α] (row col : V → α)
    (eval : α → Prop) (mon : ∀ {u v : α}, u ≤ v → eval u → eval v)
    (rep : ∀ i j, eval (row i ⊔ col j) ↔ edge i j = true)
    (pick : V → Option V) (link : ∀ i j, pick i = some j → row i = col j) :
    (selected pick).length < 6 ∨
    selected pick = [(5,0),(4,1),(3,6),(2,5),(1,3),(0,2)] ∨
    selected pick = [(6,0),(4,5),(3,3),(2,1),(1,6),(0,2)] ∨
    selected pick = [(5,4),(4,5),(3,3),(2,1),(1,6),(0,2)] := by
  have neg : ∀ i j, pick i = some j → edge i j = false := by
    intro i j h
    have same := link i j h
    obtain ⟨c,hc⟩ := missing i
    cases he : edge i j with
    | false => rfl
    | true =>
      have pos := (rep i j).2 he
      rw [←same,sup_idem] at pos
      have clash := (rep i c).1 (mon le_sup_left pos)
      simp [hc] at clash
  have rel : ∀ i j k l, pick i = some j → pick k = some l →
       i ≠ k → j ≠ l ∧ edge i l = edge k j := by
    intro i j k l h h' diff
    have a := link i j h
    have b := link k l h'
    constructor
    · intro e
      have z : row i = row k := a.trans ((congrArg col e).trans b.symm)
      obtain ⟨c,ne⟩ := rowSeparated i k diff
      have eq : (edge i c = true) ↔ (edge k c = true) := by
        rw [←rep,←rep,z]
      cases hi : edge i c <;> cases hk : edge k c <;> simp_all
    · have eq : (edge i l = true) ↔ (edge k j = true) := by
        rw [←rep,←rep,a,b,sup_comm]
      cases hi : edge i l <;> cases hk : edge k j <;> simp_all
  have cert := checkedPath pick neg rel _ [] (by simp) finiteCheck
  simpa [selected,branch,or_assoc] using cert

theorem fusionCap {α : Type*} [SemilatticeSup α] (row col : V → α)
    (eval : α → Prop) (mon : ∀ {u v : α}, u ≤ v → eval u → eval v)
    (rep : ∀ i j, eval (row i ⊔ col j) ↔ edge i j = true)
    (pick : V → Option V) (link : ∀ i j, pick i = some j → row i = col j) :
    (selected pick).length ≤ 6 := by
  rcases fusionClass row col eval mon rep pick link with h|h|h|h
  · omega
  all_goals rw [h]; decide

end PEqualNP.Outside.Fusion25014
