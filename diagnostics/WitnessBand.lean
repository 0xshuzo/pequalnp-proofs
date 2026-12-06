import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_694_aux
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
def row : Fin 17 → Finset (Fin 8) := ![{1,2},{2,3},{2,4},{3,4},{2,5},{3,5},{4,5},{0,6},{1,6},{3,6},{4,6},{5,6},{0,7},{1,7},{3,7},{4,7},{5,7}]
def col : Fin 4 → Finset (Fin 8) := ![{0,1,3},{0,1,4},{0,1,5},{2,6,7}]
def tag : Fin 17 → Fin 4 → Nat := ![![3,3,3,2],![3,0,0,4],![0,3,0,5],![5,4,0,0],![0,0,3,6],![6,0,4,0],![0,6,5,0],![7,7,7,1],![7,7,7,2],![7,0,0,4],![0,7,0,5],![0,0,7,6],![8,8,8,1],![8,8,8,2],![8,0,0,4],![0,8,0,5],![0,0,8,6]]
def links : List (Finset (Fin 8)) := [{0,2},{1,2},{2,3},{2,4},{3,4},{2,5},{3,5},{4,5},{0,6},{1,6},{3,6},{4,6},{5,6},{0,7},{1,7},{3,7},{4,7},{5,7}]
def andGate (j : ℕ) : Bool := (![false,false,true,true,false,false,false,false,true,false,false,false,true,true,true,false] : Fin 16 → Bool) ⟨j%16,Nat.mod_lt _ (by decide)⟩
def literal (j : ℕ) : Fin 8 := (![2,2,6,7,0,1,4,5,3,3,4,5,0,1,4,5] : Fin 16 → Fin 8) ⟨j%16,Nat.mod_lt _ (by decide)⟩
def polarity (j : ℕ) : Bool := (![true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true] : Fin 16 → Bool) ⟨j%16,Nat.mod_lt _ (by decide)⟩

def truth (S : Finset (Fin 8)) : Nat → Nat → Bool
  | 0,j => if polarity j then decide (literal j ∈ S) else !decide (literal j ∈ S)
  | k+1,j => if andGate j then truth S k (2*j) && truth S k (2*j+1)
                            else truth S k (2*j) || truth S k (2*j+1)
def levels (j : Nat) := if j<2 then 4 else if j<4 then 3 else if j<8 then 2 else if j<16 then 1 else 0
def value (S : Finset (Fin 8)) (j : Nat) : Prop := truth S (levels j) j = true
def graph (S : Finset (Fin 8)) : Prop := ∃e∈links, e⊆S
theorem graphMono {S T : Finset (Fin 8)} (sub : S⊆T) (h : graph S) : graph T := by
  obtain ⟨e,hm,hs⟩ := h
  exact ⟨e,hm,hs.trans sub⟩
theorem nodeFacts (j : Nat) (hj : 1≤j) (hu : j<16) :
    levels j = levels (2*j)+1 ∧ levels (2*j) = levels (2*j+1) := by
  interval_cases j <;> decide
theorem gates (S : Finset (Fin 8)) (j : Nat) (hj : 1≤j) (hu : j<2^4) :
  value S j ↔ ((andGate j=true ∧ value S (2*j) ∧ value S (2*j+1)) ∨
   (¬ andGate j=true ∧ (value S (2*j) ∨ value S (2*j+1)))) := by
  obtain ⟨a,b⟩ := nodeFacts j hj (by omega)
  unfold value
  rw [a]
  simp only [truth,←b]
  cases h : andGate j <;> simp [h]
theorem leaves (S : Finset (Fin 8)) (j : Nat) (hj : 2^4≤j) (_ : j<2^(4+1)) :
    value S j ↔ (literal j ∈ S ↔ polarity j=true) := by
  have h : levels j=0 := by simp [levels,show ¬j<2 by omega,show ¬j<4 by omega,
    show ¬j<8 by omega,show ¬j<16 by omega]
  unfold value
  rw [h]
  cases eq : polarity j <;> simp [truth,eq]
def graphBit (S : Finset (Fin 8)) := links.any (fun e => decide (e⊆S))
theorem graphBit_iff (S : Finset (Fin 8)) : graphBit S=true ↔ graph S := by simp [graphBit,graph]
theorem bandCheck : ∀ S : Finset (Fin 8), 2≤S.card → S.card≤3 → truth S 4 1 = graphBit S := by
  decide +kernel
theorem agree (S : Finset (Fin 8)) (a : 2≤S.card) (b : S.card≤2+1) : value S 1 ↔ graph S := by
  change truth S 4 1 = true ↔ graph S
  rw [bandCheck S a b,graphBit_iff]
theorem rowFacts : ∀r, (row r).card=2 ∧ graphBit (row r)=true := by decide +kernel
theorem colFacts : ∀c, (col c).card=3 ∧ graphBit (col c)=false := by decide +kernel
theorem cellFacts : ∀r c, tag r c≠0 → (row r \ col c).card=1 ∧
    ∀ z : Fin 8, z∈row r → z∉col c → tag r c=z.val+1 := by decide +kernel
end PEqualNP.Outside.L_clb_694_aux
