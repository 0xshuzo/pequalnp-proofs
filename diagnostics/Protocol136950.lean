import PEqualNP.Defs
namespace PEqualNP.Outside.Protocol136950
inductive Expr (V : Type) where
| var (v : V) (neg : Bool)
| both (l r : Expr V)
| either (l r : Expr V)
def Expr.val {V : Type} : Expr V → (V → Bool) → Bool
| .var v b, x => if b then !(x v) else x v
| .both l r, x => l.val x && r.val x
| .either l r, x => l.val x || r.val x
def Expr.leaves {V : Type} : Expr V → Nat
| .var _ _ => 1
| .both l r | .either l r => l.leaves + r.leaves
structure Box (V R C : Type) where
 v : V
 neg : Bool
 rows : R → Bool
 cols : C → Bool
def boxes {V R C : Type} (x : R → V → Bool) (y : C → V → Bool) :
 Expr V → (R → Bool) → (C → Bool) → List (Box V R C)
| .var v b, A, B => [⟨v,b,A,B⟩]
| .both l r, A, B =>
 (boxes x y l A (fun j => B j && !(l.val (y j)))) ++
 (boxes x y r A (fun j => B j && l.val (y j)))
| .either l r, A, B =>
 (boxes x y l (fun i => A i && l.val (x i)) B) ++
 (boxes x y r (fun i => A i && !(l.val (x i))) B)
theorem length_boxes {V R C : Type} (x : R → V → Bool) (y : C → V → Bool) (t : Expr V)
 (A : R→Bool) (B : C→Bool) : (boxes x y t A B).length=t.leaves := by
 induction t generalizing A B with
 | var => rfl
 | both l r h g => simp [boxes,Expr.leaves,h,g]
 | either l r h g => simp [boxes,Expr.leaves,h,g]
def cost {V R C : Type} (i : R) (j : C) (ls : List (Box V R C)) :=
 (ls.filter (fun b => b.rows i && b.cols j)).length
theorem cost_boxes {V R C : Type} (x : R → V → Bool) (y : C → V → Bool) (t : Expr V)
 (A : R→Bool) (B : C→Bool) (i : R) (j : C) :
 cost i j (boxes x y t A B) = if A i && B j then 1 else 0 := by
 induction t generalizing A B with
 | var v b => cases ha : A i <;> cases hb : B j <;> simp [cost,boxes,ha,hb]
 | both l r h g =>
  simp only [cost,List.filter_append,List.length_append,boxes] at *
  rw [h,g]; cases ha : A i <;> cases hb : B j <;> cases hc : l.val (y j) <;> rfl
 | either l r h g =>
  simp only [cost,List.filter_append,List.length_append,boxes] at *
  rw [h,g]; cases ha : A i <;> cases hb : B j <;> cases hc : l.val (x i) <;> rfl
theorem valid_boxes {V R C : Type} (x : R → V → Bool) (y : C → V → Bool) (t : Expr V)
 (A : R→Bool) (B : C→Bool)
 (pos : ∀ i,A i=true → t.val (x i)=true) (neg : ∀ j,B j=true → t.val (y j)=false)
 (q : Box V R C) (hq : q∈boxes x y t A B) (i : R) (j : C) (hi : q.rows i=true) (hj : q.cols j=true) :
 x i q.v=(!q.neg) ∧ y j q.v=q.neg := by
 induction t generalizing A B q with
 | var v b =>
  obtain rfl : q=⟨v,b,A,B⟩ := by simpa [boxes] using hq
  have p := pos i hi
  have n := neg j hj
  cases b <;> simpa [Expr.val] using And.intro p n
 | both l r ih jh =>
  have P (u : R) (hu : A u=true) := Bool.and_eq_true_iff.mp (pos u hu)
  rcases List.mem_append.mp hq with h|h
  · exact ih A _ (fun u hu => (P u hu).1) (fun u hu => by simpa using (Bool.and_eq_true_iff.mp hu).2) q h hi hj
  · apply jh A _ (fun u hu => (P u hu).2) _ q h hi hj
    intro u hu
    obtain ⟨hb,hl⟩ := Bool.and_eq_true_iff.mp hu
    simpa [Expr.val,hl] using neg u hb
 | either l r ih jh =>
  have N (u : C) (hu : B u=true) : l.val (y u)=false ∧ r.val (y u)=false := by
   simpa [Expr.val,Bool.or_eq_false_iff] using neg u hu
  rcases List.mem_append.mp hq with h|h
  · exact ih _ B (fun u hu => (Bool.and_eq_true_iff.mp hu).2) (fun u hu => (N u hu).1) q h hi hj
  · apply jh _ B _ (fun u hu => (N u hu).2) q h hi hj
    intro u hu
    obtain ⟨ha,hl⟩ := Bool.and_eq_true_iff.mp hu
    have hh : l.val (x u)=false := by simpa using hl
    simpa [Expr.val,hh] using pos u ha
end PEqualNP.Outside.Protocol136950
