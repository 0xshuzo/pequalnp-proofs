import PEqualNP.Defs
namespace PEqualNP.Outside.Protocol136374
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
def Expr.positive {V : Type} : Expr V → Prop
| .var _ b => b=false
| .both l r | .either l r => l.positive ∧ r.positive

theorem positive_boxes {V R C : Type} (x : R → V → Bool) (y : C → V → Bool)
 (t : Expr V) (pos : t.positive) (A : R→Bool) (B : C→Bool) :
 ∀ q ∈ boxes x y t A B, q.neg=false := by
 induction t generalizing A B with
 | var v b => simpa [boxes,Expr.positive] using pos
 | both l r h g =>
   intro q hq
   rcases List.mem_append.mp hq with u|u
   · exact h pos.1 _ _ _ u
   · exact g pos.2 _ _ _ u
 | either l r h g =>
   intro q hq
   rcases List.mem_append.mp hq with u|u
   · exact h pos.1 _ _ _ u
   · exact g pos.2 _ _ _ u

def feed {V : Type} (x : V→Bool) (h : Bool) : Option V → Bool
| none => h
| some i => x i

theorem oneShare {V R C : Type} (x : R→V→Bool) (y : C→V→Bool)
 (H : Expr V) (G : Expr (Option V)) (hm : H.positive) (gm : G.positive)
 (rows : ∀ i,G.val (feed (x i) (H.val (x i)))=true)
 (cols : ∀ j,G.val (feed (y j) (H.val (y j)))=false) :
 ∃ (inner : List (Box V R C)) (outer : List (Box (Option V) R C)),
 inner.length+outer.length=H.leaves+G.leaves ∧
 (∀ i j,cost i j inner=if H.val (x i) && !H.val (y j) then 1 else 0) ∧
 (∀ i j,cost i j outer=1) ∧
 (∀ q∈inner,∀ i j,q.rows i=true → q.cols j=true → x i q.v=true ∧ y j q.v=false) ∧
 (∀ q∈outer,∀ i j,q.rows i=true → q.cols j=true →
   feed (x i) (H.val (x i)) q.v=true ∧ feed (y j) (H.val (y j)) q.v=false) := by
 let X := fun i=>feed (x i) (H.val (x i))
 let Y := fun j=>feed (y j) (H.val (y j))
 let A := fun i=>H.val (x i)
 let B := fun j=> !H.val (y j)
 let topR : R→Bool := fun _=>true
 let topC : C→Bool := fun _=>true
 refine ⟨boxes x y H A B,boxes X Y G topR topC,by simp [length_boxes],?_,?_,?_,?_⟩
 · intro i j
   exact cost_boxes x y H A B i j
 · intro i j
   simpa [topR,topC] using cost_boxes X Y G topR topC i j
 · intro q hq i j hi hj
   have e := valid_boxes x y H A B (fun _ z=>z) (fun j z=>by simpa [B] using z) q hq i j hi hj
   simpa [positive_boxes x y H hm A B q hq] using e
 · intro q hq i j hi hj
   have e := valid_boxes X Y G topR topC (fun i _=>rows i) (fun j _=>cols j) q hq i j hi hj
   simpa [X,Y,positive_boxes X Y G gm topR topC q hq] using e

end PEqualNP.Outside.Protocol136374
