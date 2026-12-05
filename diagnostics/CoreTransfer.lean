import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_151_aux.CoreTransfer
open PEqualNP.ProofComplexity Finset
abbrev V := Fin 4 × Fin 3
def pigeon (m n : Nat) (i : Fin m) : Clause (Fin m × Fin n) := univ.image (fun j => ((i,j),true))
def collision (m n : Nat) (i k : Fin m) (j : Fin n) : Clause (Fin m × Fin n) :=
  {((i,j),false),((k,j),false)}
def raw (m n : Nat) : Finset (Clause (Fin m × Fin n)) :=
  (univ.image (pigeon m n)) ∪
    ((univ.filter (fun v : Fin m × Fin m × Fin n => v.1≠v.2.1)).image
       (fun v => collision m n v.1 v.2.1 v.2.2))
theorem raw_spec {m n : Nat} {C : Clause (Fin m×Fin n)} : C∈raw m n ↔ C∈PHP m n := by
  simp only [raw,mem_union,mem_image,mem_univ,mem_filter,true_and]
  constructor
  · rintro (⟨i,rfl⟩|⟨⟨i,k,j⟩,ne,rfl⟩)
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨i,k,j,ne,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,k,j,ne,rfl⟩)
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨⟨i,k,j⟩,ne,rfl⟩


abbrev Hint := Option (Clause V × Clause V × V)
def valid (prior : List (Clause V)) (row : Clause V × Hint) : Bool :=
  match row.2 with
  | none => decide (row.1∈raw 4 3)
  | some (P,N,v) => decide (P∈prior ∧ N∈prior ∧ (v,true)∈P ∧ (v,false)∈N ∧
      row.1=P.erase (v,true) ∪ N.erase (v,false))
def replay (prior : List (Clause V)) : List (Clause V × Hint) → Bool
  | [] => true
  | x::xs => valid prior x && replay (x.1::prior) xs

theorem sound {π seed} (hist : IsDerivation (PHP 4 3) π)
    (has : ∀ C∈seed, C∈π) (xs : List (Clause V × Hint)) (check : replay seed xs=true) :
    IsDerivation (PHP 4 3) ((xs.map Prod.fst).reverse++π) := by
  induction xs generalizing π seed with
  | nil => simpa using hist
  | cons row xs ih =>
    obtain ⟨C,h⟩:=row
    have both : valid seed (C,h)=true ∧ replay (C::seed) xs=true := by
      simpa [replay] using check
    obtain ⟨hv,more⟩:=both
    have next : IsDerivation (PHP 4 3) (C::π) := by
      cases h with
      | none => exact .ax hist (raw_spec.mp (by simpa [valid] using hv))
      | some hint =>
        rcases hint with ⟨P,N,v⟩
        simp only [valid,decide_eq_true_eq] at hv
        exact .res hist (has _ hv.1) (has _ hv.2.1) ⟨v,hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2⟩
    have incl : ∀ A∈C::seed,A∈C::π := by
      intro A ha
      rcases List.mem_cons.mp ha with rfl | mem
      · exact List.Mem.head _
      · exact List.Mem.tail _ (has _ mem)
    simpa [List.reverse_cons,List.append_assoc] using ih next incl more

def seeds : List (Clause V) := [{((1,0),true),((2,0),true),((3,0),true)},{((1,1),true),((2,1),true),((3,1),true)},{((1,2),true),((2,2),true),((3,2),true)}]
def tail : List (Clause V × Hint) := [
 ({((0,0),true),((0,1),true),((0,2),true)},none),
 ({((0,0),false),((1,0),false)},none),
 ({((0,0),false),((2,0),true),((3,0),true)},some ({((1,0),true),((2,0),true),((3,0),true)},{((0,0),false),((1,0),false)},(1,0))),
 ({((0,0),false),((2,0),false)},none),
 ({((0,0),false),((3,0),true)},some ({((0,0),false),((2,0),true),((3,0),true)},{((0,0),false),((2,0),false)},(2,0))),
 ({((0,0),false),((3,0),false)},none),
 ({((0,0),false)},some ({((0,0),false),((3,0),true)},{((0,0),false),((3,0),false)},(3,0))),
 ({((0,1),false),((1,1),false)},none),
 ({((0,1),false),((2,1),true),((3,1),true)},some ({((1,1),true),((2,1),true),((3,1),true)},{((0,1),false),((1,1),false)},(1,1))),
 ({((0,1),false),((2,1),false)},none),
 ({((0,1),false),((3,1),true)},some ({((0,1),false),((2,1),true),((3,1),true)},{((0,1),false),((2,1),false)},(2,1))),
 ({((0,1),false),((3,1),false)},none),
 ({((0,1),false)},some ({((0,1),false),((3,1),true)},{((0,1),false),((3,1),false)},(3,1))),
 ({((0,2),false),((1,2),false)},none),
 ({((0,2),false),((2,2),true),((3,2),true)},some ({((1,2),true),((2,2),true),((3,2),true)},{((0,2),false),((1,2),false)},(1,2))),
 ({((0,2),false),((2,2),false)},none),
 ({((0,2),false),((3,2),true)},some ({((0,2),false),((2,2),true),((3,2),true)},{((0,2),false),((2,2),false)},(2,2))),
 ({((0,2),false),((3,2),false)},none),
 ({((0,2),false)},some ({((0,2),false),((3,2),true)},{((0,2),false),((3,2),false)},(3,2))),
 ({((0,1),true),((0,2),true)},some ({((0,0),true),((0,1),true),((0,2),true)},{((0,0),false)},(0,0))),
 ({((0,2),true)},some ({((0,1),true),((0,2),true)},{((0,1),false)},(0,1))),
 (∅,some ({((0,2),true)},{((0,2),false)},(0,2)))]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked : replay seeds tail=true := by decide +kernel

theorem transfer (π : List (Clause V)) (d : IsDerivation (PHP 4 3) π)
    (s : ∀ C∈seeds,C∈π) :
    ∃ ρ, IsRefutation (PHP 4 3) ρ ∧ ρ.length=π.length+22 := by
  let ρ := (tail.map Prod.fst).reverse++π
  refine ⟨ρ,⟨sound d s _ checked, List.mem_append_left _ ?_⟩,?_⟩
  · exact (show (∅ : Clause V) ∈ (tail.map Prod.fst).reverse from by decide +kernel)
  · have h : tail.length=22 := by decide
    simp [ρ,h,Nat.add_comm]

theorem at_most_55 (π : List (Clause V)) (d : IsDerivation (PHP 4 3) π)
    (s : ∀ C∈seeds,C∈π) (short : π.length≤33) :
    ∃ ρ, IsRefutation (PHP 4 3) ρ ∧ ρ.length≤55 := by
  obtain ⟨ρ,r,k⟩:=transfer π d s
  exact ⟨ρ,r,by omega⟩
end PEqualNP.Outside.L_pcx_151_aux.CoreTransfer
