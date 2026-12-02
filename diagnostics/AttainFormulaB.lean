import PEqualNP.Defs
import PEqualNP.Defs.TopForm
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_lib_2549_aux.Attainment
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

set_option maxHeartbeats 2000000

inductive Tree where
  | leaf (w : ℕ)
  | join (useAnd : Bool) (l r : Tree)

def op (b : Bool) : GateOp := if b then .and else .or

def Tree.leaves : Tree → List ℕ
  | .leaf w => [w]
  | .join _ l r => l.leaves ++ r.leaves

def Tree.sz : Tree → ℕ
  | .leaf _ => 0
  | .join _ l r => l.sz+r.sz+1

def Tree.root : Tree → ℕ → ℕ
  | .leaf w, _ => w
  | .join _ l r, n => n+l.sz+r.sz

def Tree.emit : Tree → ℕ → List Gate
  | .leaf _, _ => []
  | .join b l r, n => l.emit n ++ r.emit (n+l.sz) ++
      [⟨op b, [l.root n,r.root (n+l.sz)]⟩]

def Tree.value : Tree → (ℕ → Bool) → Bool
  | .leaf i,v => v i
  | .join b l r,v => (op b).eval [l.value v,r.value v]


def row (k a : ℕ) : ℕ → Tree → Tree
  | 0,t => t
  | b+1,t => .join false (.join true (.leaf (k+a)) (.leaf (k+b))) (row k a b t)

def tri (k : ℕ) : ℕ → Tree → Tree
  | 0,t => t
  | n+1,t => row k n n (tri k n t)

def someWire (k : ℕ) : ℕ → Tree
  | 0 => .leaf k
  | n+1 => .join false (.leaf (k+(n+1))) (someWire k n)

def tree (k q : ℕ) : Tree := tri k (q+1) (.join true (.leaf (k+(q+1))) (someWire k q))

theorem row_sz (k a n : ℕ) (t : Tree) : (row k a n t).sz = t.sz+2*n := by
  induction n with
  | zero => simp [row]
  | succ n ih => simp [row,Tree.sz,ih]; omega

theorem tri_sz (k n : ℕ) (t : Tree) : (tri k (n+1) t).sz = t.sz+n*(n+1) := by
  induction n with
  | zero => simp [tri,row]
  | succ n ih => rw [tri,row_sz,ih]; ring

theorem some_sz (k n : ℕ) : (someWire k n).sz=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [someWire,Tree.sz,ih]

theorem tree_sz (k q : ℕ) : (tree k q).sz=(q+1)*(q+1) := by
  rw [tree,tri_sz]; simp [Tree.sz,some_sz]; ring

def inside (k n w : ℕ) : ℕ := if k≤w ∧ w<k+n then 1 else 0

theorem row_count (k a n w : ℕ) (t : Tree) : (row k a n t).leaves.count w =
    t.leaves.count w + (if w=k+a then n else 0) + inside k n w := by
  induction n with
  | zero => simp [row,inside]
  | succ n ih =>
    simp only [row, Tree.leaves, List.count_append, List.count_cons, List.count_nil] at *
    rw [ih]; unfold inside; simp only [beq_iff_eq]; split_ifs at * <;> omega

theorem tri_count (k n w : ℕ) (t : Tree) : (tri k (n+1) t).leaves.count w =
    t.leaves.count w + (if k≤w ∧ w<k+(n+1) then n else 0) := by
  induction n with
  | zero => simp [tri,row]
  | succ n ih =>
    rw [tri,row_count,ih]; unfold inside; split_ifs at * <;> omega

theorem some_count (k q w : ℕ) : (someWire k q).leaves.count w = inside k (q+1) w := by
  induction q with
  | zero => simp [someWire,Tree.leaves,List.count_cons,inside]; split_ifs at * <;> omega
  | succ q ih =>
    simp only [someWire,Tree.leaves,List.count_append,List.count_cons,List.count_nil,ih]
    unfold inside; simp only [beq_iff_eq]; split_ifs at * <;> omega

theorem tree_count (k q w : ℕ) : (tree k q).leaves.count w =
    if k≤w ∧ w<k+(q+1) then q+1 else if w=k+(q+1) then 1 else 0 := by
  simp only [tree,tri_count,Tree.leaves,List.count_append,List.count_cons,List.count_nil,some_count]
  unfold inside; simp only [beq_iff_eq]; split_ifs at * <;> omega

theorem tree_below (k q i : ℕ) (hi : i∈(tree k q).leaves) : i<k+(q+2) := by
  have h := List.count_pos_iff.mpr hi
  rw [tree_count] at h; split_ifs at h <;> omega

theorem row_value (k a n : ℕ) (t : Tree) (v : ℕ → Bool) :
    (row k a n t).value v=true ↔ t.value v=true ∨
    ∃ b<n, v (k+a)=true ∧ v (k+b)=true := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    simp only [row,Tree.value,op, Bool.false_eq_true,if_false,if_true,GateOp.eval, List.any_cons,
      List.any_nil,List.all_cons,List.all_nil,id_eq,Bool.or_false,Bool.and_true,Bool.or_eq_true,
      Bool.and_eq_true,ih]
    constructor
    · rintro (h|h|⟨b,hb,h⟩)
      · exact Or.inr ⟨n,by omega,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨b,by omega,h⟩
    · rintro (h|⟨b,hb,h⟩)
      · exact Or.inr (Or.inl h)
      · by_cases he : b=n
        · subst b; exact Or.inl h
        · exact Or.inr (Or.inr ⟨b,by omega,h⟩)

theorem tri_value (k n : ℕ) (t : Tree) (v : ℕ → Bool) :
    (tri k n t).value v=true ↔ t.value v=true ∨
    ∃ a<n, ∃ b<a, v (k+a)=true ∧ v (k+b)=true := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [tri,row_value,ih]
    constructor
    · rintro ((h|⟨a,ha,b,hb,h⟩)|⟨b,hb,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a,by omega,b,hb,h⟩
      · exact Or.inr ⟨n,by omega,b,hb,h⟩
    · rintro (h|⟨a,ha,b,hb,h⟩)
      · exact Or.inl (Or.inl h)
      · by_cases he : a=n
        · subst a; exact Or.inr ⟨b,hb,h⟩
        · exact Or.inl (Or.inr ⟨a,by omega,b,hb,h⟩)

theorem some_value (k q : ℕ) (v : ℕ → Bool) :
    (someWire k q).value v=true ↔ ∃ b<q+1, v (k+b)=true := by
  induction q with
  | zero => simp [someWire,Tree.value]
  | succ q ih =>
    simp only [someWire,Tree.value,op,Bool.false_eq_true,if_false,GateOp.eval,List.any_cons,
      List.any_nil,id_eq,Bool.or_false,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨b,hb,h⟩)
      · exact ⟨q+1,by omega,h⟩
      · exact ⟨b,by omega,h⟩
    · rintro ⟨b,hb,h⟩; by_cases he : b=q+1
      · subst b; exact Or.inl h
      · exact Or.inr ⟨b,by omega,h⟩

def active (k u v w : ℕ) : Bool := decide (w=k+u ∨ w=k+v)

theorem tree_value (k q u v : ℕ) (hu : u<q+2) (hv : v<q+2) :
    (tree k q).value (active k u v) = decide (u≠v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [tree,tri_value,Tree.value,op,if_true,GateOp.eval,List.all_cons,List.all_nil,
    id_eq,Bool.and_true,Bool.and_eq_true,some_value,active,decide_eq_true_eq,Nat.add_left_cancel_iff]
  constructor
  · rintro (⟨huv,b,hb,hw⟩|⟨a,ha,b,hb,hw,hw'⟩) <;> omega
  · intro hn
    let a := max u v
    let b := min u v
    have hb : b<a := by dsimp [a,b]; omega
    have ha : a<q+2 := by dsimp [a]; omega
    have h1 : a=u ∨ a=v := by dsimp [a]; omega
    have h2 : b=u ∨ b=v := by dsimp [b]; omega
    by_cases he : a=q+1
    · exact Or.inl ⟨he ▸ h1,b,by omega,h2⟩
    · exact Or.inr ⟨a,by omega,b,hb,h1,h2⟩

end PEqualNP.Outside.L_lib_2549_aux.Attainment
