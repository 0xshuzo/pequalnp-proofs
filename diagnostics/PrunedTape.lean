import PEqualNP.Defs

namespace CliquePruned
open PEqualNP.CircuitLowerBounds
def slot (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map (fun i => w.getD i false))
def depth (w : List Nat) (g : Gate) := (g.inputs.map (fun i => w.getD i 0)).foldr max 0+1
def values (w : List Bool) (gs : List Gate) := gs.foldl (fun v g => v++[slot v g]) w
def depths (w : List Nat) (gs : List Gate) := gs.foldl (fun v g => v++[depth v g]) w
def dead : Gate := ⟨.or,[]⟩
def kept (D : Nat) (d : List Nat) (g : Gate) := if depth d g≤D then g else dead
def prune (D : Nat) (d : List Nat) : List Gate → List Gate
 | [] => []
 | g::gs => kept D d g :: prune D (d++[depth d g]) gs

theorem read_append (w : List α) (a z : α) (i : Nat) :
    (w++[a]).getD i z = if i=w.length then a else w.getD i z := by
  induction w generalizing i with
  | nil => cases i <;> simp [List.getD_eq_getElem?_getD]
  | cons u w ih =>
    cases i with
    | zero => simp [List.getD_eq_getElem?_getD]
    | succ i => simpa [List.getD_eq_getElem?_getD] using ih i

theorem max_mem (s : List Nat) (i : Nat) (hi : i∈s) : i≤s.foldr max 0 := by
  induction s with
  | nil => simp at hi
  | cons v s ih =>
    rcases List.mem_cons.mp hi with e|h
    · subst i; exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

theorem mono_inputs (s : List Nat) (x y : Nat → Nat) (h : ∀ i,x i≤y i) :
    (s.map x).foldr max 0≤(s.map y).foldr max 0 := by
  induction s with
  | nil => rfl
  | cons i s ih => exact Nat.max_le_max (h i) ih

theorem maps_eq (s : List Nat) (x y : Nat → Bool) (h : ∀ i∈s,x i=y i) : s.map x=s.map y := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.map_cons,List.cons.injEq]; exact ⟨h i (by simp),ih (fun _ hi => h _ (by simp [hi]))⟩

theorem preserve (D : Nat) (gs : List Gate) (d : List Nat) (v a : List Bool)
    (lv : v.length=d.length) (la : a.length=d.length)
    (old : ∀ i,d.getD i 0≤D → v.getD i false=a.getD i false) :
    ∀ i,(depths d gs).getD i 0≤D →
      (values v gs).getD i false=(values a (prune D d gs)).getD i false := by
  induction gs generalizing d v a with
  | nil => exact old
  | cons g gs ih =>
    apply ih (d++[depth d g]) (v++[slot v g]) (a++[slot a (kept D d g)])
    · simp [lv]
    · simp [la]
    · intro i small
      rw [read_append] at small
      rw [read_append,read_append,lv,la]
      split_ifs with h
      · simp only [h,if_true] at small
        have inp := maps_eq g.inputs (fun t => v.getD t false) (fun t => a.getD t false) (by
          intro t ht
          apply old
          have low := max_mem (g.inputs.map (fun j => d.getD j 0)) (d.getD t 0) (List.mem_map.mpr ⟨t,ht,rfl⟩)
          change (g.inputs.map (fun j => d.getD j 0)).foldr max 0+1 ≤ D at small
          omega)
        simp [slot,kept,small,inp]
      · exact old i (by simpa [h] using small)

theorem cutoff (D : Nat) (positive : 1≤D) (gs : List Gate) (d t : List Nat)
    (len : t.length=d.length) (mon : ∀ i,t.getD i 0≤d.getD i 0) (cap : ∀ i,t.getD i 0≤D) :
    ∀ i,(depths t (prune D d gs)).getD i 0≤(depths d gs).getD i 0 ∧
        (depths t (prune D d gs)).getD i 0≤D := by
  induction gs generalizing d t with
  | nil => exact fun i => ⟨mon i,cap i⟩
  | cons g gs ih =>
    have next : depth t (kept D d g)≤depth d g ∧ depth t (kept D d g)≤D := by
      by_cases h : depth d g≤D
      · rw [kept,if_pos h]
        have a : depth t g ≤ depth d g := Nat.succ_le_succ (mono_inputs g.inputs _ _ mon)
        exact ⟨a,a.trans h⟩
      · rw [kept,if_neg h]
        change 1≤_ ∧ 1≤D
        exact ⟨by unfold depth; omega,positive⟩
    apply ih (d++[depth d g]) (t++[depth t (kept D d g)])
    · simp [len]
    · intro i
      rw [read_append,read_append,len]
      by_cases h : i=d.length <;> simp only [h,if_true,if_false] <;> first | exact next.1 | exact mon i
    · intro i
      rw [read_append,len]
      by_cases h : i=d.length <;> simp only [h,if_true,if_false] <;> first | exact next.2 | exact cap i

@[simp] theorem same_len (D : Nat) (d : List Nat) (gs : List Gate) :
    (prune D d gs).length=gs.length := by
  induction gs generalizing d with
  | nil => rfl
  | cons g gs ih => simp [prune,ih]

theorem getD_zero (n i : Nat) : (List.replicate n (0:Nat)).getD i 0=0 := by
  induction n generalizing i with
  | zero => simp [List.getD_eq_getElem?_getD]
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

def circuit (D N : Nat) (C : Circuit) : Circuit := ⟨prune D (List.replicate N 0) C.gates,C.output⟩

theorem physical (D N : Nat) (C : Circuit) (positive : 1≤D) (ch : C.depth N≤D) :
    (circuit D N C).size=C.size ∧
    (∀ x : List Bool, x.length=N → (circuit D N C).eval x=C.eval x) ∧
    ∀ i,((circuit D N C).depths N).getD i 0≤D := by
  constructor
  · exact same_len _ _ _
  refine ⟨?_,?_⟩
  · intro x length
    have l : x.length=(List.replicate N (0:Nat)).length := by simpa using length
    exact (preserve D C.gates _ x x l l (fun _ _ => rfl) C.output ch).symm
  · intro i
    exact (cutoff D positive C.gates (List.replicate N 0) _ rfl (fun _ => le_rfl)
      (fun i => by rw [getD_zero]; omega) i).2

end CliquePruned
