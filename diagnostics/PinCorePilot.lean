import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_121814
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b

variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w

def isNotOp (g : Gate) : Bool := match g.op with | .not => true | _ => false

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev PinCell := ℕ × ℕ
def pinNext (m : ℕ) (w : List PinCell) (g : Gate) : PinCell :=
  (gv m (w.map Prod.fst) g, gv 3 (w.map Prod.snd) g)
def pinTrace (m : ℕ) (gs : List Gate) (w : List PinCell) :=
  gs.foldl (fun z g => z ++ [pinNext m z g]) w
def pinQuiet (m : ℕ) (w : PinCell) : Prop :=
  w.2.testBit 0 = w.2.testBit 1 ∨ w.1 = 0 ∨ w.1 = m

theorem pinRead {α : Type} (f : PinCell → α) (w : List PinCell) (i : ℕ) :
    (w.map f).getD i (f (0,0)) = f (w.getD i (0,0)) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[i]? <;> rfl

theorem pinAll (p : PinCell → Prop) (hz : p (0,0)) (w : List PinCell)
    (h : ∀ a ∈ w, p a) (i : ℕ) : p (w.getD i (0,0)) := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega)]
    exact hz

theorem pinTraceFirst (m) (gs : List Gate) (w : List PinCell) :
    (pinTrace m gs w).map Prod.fst = ex m gs (w.map Prod.fst) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (pinTrace m gs (w ++ [pinNext m w g])).map Prod.fst = ex m gs _
    rw [ih,List.map_append]
    rfl
theorem pinTraceSecond (m) (gs : List Gate) (w : List PinCell) :
    (pinTrace m gs w).map Prod.snd = ex 3 gs (w.map Prod.snd) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (pinTrace m gs (w ++ [pinNext m w g])).map Prod.snd = ex 3 gs _
    rw [ih,List.map_append]
    rfl

theorem pinAbsorb {a m : ℕ} (h : a &&& m = a) : a ||| m = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  have v := congrArg (fun z : ℕ => z.testBit i) h
  change (a &&& m).testBit i = a.testBit i at v
  simp only [Nat.testBit_and] at v
  rw [Nat.testBit_or]
  cases h1 : a.testBit i <;> cases h2 : m.testBit i <;> simp_all

theorem pinBin {m : ℕ} {S : Set ℕ} (d : Bool) (x y : PinCell) (hx : pinQuiet m x)
    (hy : pinQuiet m y) (mx : x.1 ∈ S) (my : y.1 ∈ S) (hnx : x.1 &&& m = x.1)
    (hny : y.1 &&& m = y.1) (hz : 0 ∈ S) (hm : m ∈ S)
    (bad : ¬pinQuiet m (op d x.1 y.1,op d x.2 y.2)) : op d x.1 y.1 ∈ S := by
  rcases hx with hx | hx | hx
  · rcases hy with hy | hy | hy
    · exfalso
      apply bad
      left
      cases d <;> simp [op,Nat.testBit_and,Nat.testBit_or,hx,hy]
    · cases d <;> simp [op,hy,hz,mx]
    · cases d <;> simp [op,hy,hnx,pinAbsorb hnx,mx,hm]
  · cases d <;> simp [op,hx,hz,my]
  · cases d <;> simp [op,hx,Nat.and_comm m y.1,Nat.or_comm m y.1,hny,pinAbsorb hny,my,hm]

theorem pinNot (m : ℕ) (x : PinCell) (h : pinQuiet m x) : pinQuiet m (x.1 ^^^ m,x.2 ^^^ 3) := by
  rcases h with e | e | e
  · left
    simp only [Nat.testBit_xor]
    rw [e]
    rfl
  · right
    right
    simp [e]
  · right
    left
    simp [e]

theorem pinSkipped (m : ℕ) (w : List PinCell) (g : Gate) (S : Set ℕ)
    (legal : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp))
    (quiet : ∀ a ∈ w, pinQuiet m a)
    (mem : ∀ a ∈ w, a.1 ∈ S) (norm : ∀ a ∈ w, a.1 &&& m = a.1)
    (hz : 0 ∈ S) (hm : m ∈ S) (bad : ¬pinQuiet m (pinNext m w g)) :
    isNotOp g = false ∧ (pinNext m w g).1 ∈ S := by
  let rd := fun i => w.getD i (0,0)
  have readF (i) : (w.map Prod.fst).getD i 0 = (rd i).1 := pinRead Prod.fst w i
  have readS (i) : (w.map Prod.snd).getD i 0 = (rd i).2 := pinRead Prod.snd w i
  have qr := pinAll (pinQuiet m) (Or.inr (Or.inl rfl)) w quiet
  have mr := pinAll (fun a => a.1 ∈ S) hz w mem
  have nr := pinAll (fun a => a.1 &&& m = a.1) (by simp) w norm
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at legal
  rcases legal with rfl | rfl | rfl
  · refine ⟨rfl,?_⟩
    match l with
    | [] => exact hm
    | [i] => simpa only [pinNext,gv,readF] using mr i
    | i::j::_ =>
      simp only [pinNext,gv,readF,readS] at bad ⊢
      exact pinBin false _ _ (qr i) (qr j) (mr i) (mr j) (nr i) (nr j) hz hm bad
  · refine ⟨rfl,?_⟩
    match l with
    | [] => exact hz
    | [i] => simpa only [pinNext,gv,readF] using mr i
    | i::j::_ =>
      simp only [pinNext,gv,readF,readS] at bad ⊢
      exact pinBin true _ _ (qr i) (qr j) (mr i) (mr j) (nr i) (nr j) hz hm bad
  · exfalso
    apply bad
    match l with
    | [] => exact Or.inr (Or.inr rfl)
    | i::_ =>
      simp only [pinNext,gv,readF,readS]
      exact pinNot m _ (qr i)

end PEqualNP.Outside.L_meta_121814

theorem PEqualNP.Outside.L_meta_121814 : True := True.intro
