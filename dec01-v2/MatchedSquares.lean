import Mathlib

namespace ParityTree

inductive Prot (X Y O : Type) where
  | leaf (o : O)
  | alice (q : X → Bool) (no yes : Prot X Y O)
  | bob (q : Y → Bool) (no yes : Prot X Y O)

namespace Prot

def run (t : Prot X Y O) (x : X) (y : Y) : O :=
  match t with
  | .leaf o => o
  | .alice q a b => if q x then b.run x y else a.run x y
  | .bob q a b => if q y then b.run x y else a.run x y

def leaves (t : Prot X Y O) : ℕ :=
  match t with
  | .leaf _ => 1
  | .alice _ a b | .bob _ a b => a.leaves + b.leaves

end Prot

section MatchedSquares
variable {X Y O : Type} [DecidableEq X] [DecidableEq Y]

def criticalRows (f : X ≃ Y) (A : Finset X) (B : Finset Y) : Finset X :=
  A.filter fun x => f x ∈ B

def squareBill (f : O → X ≃ Y) (w : X → Y → Nat) :
    Prot X Y O → Finset X → Finset Y → Nat
  | .leaf o, A, B =>
      let s := criticalRows (f o) A B
      ∑ x ∈ s, ∑ z ∈ s, w x (f o z)
  | .alice q p t, A, B =>
      squareBill f w p (A.filter (fun x => q x=false)) B +
      squareBill f w t (A.filter (fun x => q x=true)) B
  | .bob q p t, A, B =>
      squareBill f w p A (B.filter (fun y => q y=false)) +
      squareBill f w t A (B.filter (fun y => q y=true))

private theorem cutSum {V : Type} [DecidableEq V] (S : Finset V) (q : V → Bool)
    (v : V → Nat) :
    (∑ x ∈ S.filter (fun x => q x=false),v x) +
    (∑ x ∈ S.filter (fun x => q x=true),v x) = ∑ x ∈ S,v x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      cases h:q a <;> simp [Finset.filter_insert,h,ha] at * <;> omega

theorem matchedSquares (f : O → X ≃ Y) (w : X → Y → Nat)
    (P : Prot X Y O) (A : Finset X) (B : Finset Y) :
    squareBill f w P A B ≤ ∑ x∈A,∑ y∈B,w x y := by
  classical
  induction P generalizing A B with
  | leaf o =>
    let s:=criticalRows (f o) A B
    have sa:s ⊆ A:=Finset.filter_subset _ _
    have sb:s.image (f o) ⊆ B := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    calc
      squareBill f w (.leaf o) A B = ∑ x∈s,∑ y∈s.image (f o), w x y := by
        simp only [squareBill,s,Finset.sum_image (fun a _ b _ h => (f o).injective h)]
      _ ≤ ∑ x∈s,∑ y∈B,w x y := Finset.sum_le_sum fun x _ =>
        Finset.sum_le_sum_of_subset_of_nonneg sb (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sa (fun _ _ _ => Nat.zero_le _)
  | alice q p t hp ht =>
    exact (Nat.add_le_add (hp _ _) (ht _ _)).trans_eq
      (cutSum A q (fun x => ∑ y∈B,w x y))
  | bob q p t hp ht =>
    apply (Nat.add_le_add (hp _ _) (ht _ _)).trans_eq
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => cutSum B q (w x))

/-- Fourth Walsh moment of the matching squares using the five even distances
    on their eight remaining bits.  Missing cells cost at most ten each. -/
theorem fourthSlack (r a b c d e : Nat)
    (ha:a≤9*r) (hb:b≤84*r) (hc:c≤126*r) (hd:d≤36*r) (he:e≤r) :
    70*(a:ℤ)-10*b+6*c-10*d+70*e ≤
       256*(r:ℤ)+10*(256*r-(a+b+c+d+e:ℤ)) := by omega

end MatchedSquares
end ParityTree
