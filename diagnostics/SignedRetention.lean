import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_166.PivotBill
open PEqualNP.ProofComplexity

inductive Part (V : Type) [DecidableEq V] : Clause V → Type where
  | input (C : Clause V) : Part V C
  | resolve {C D : Clause V} (left : Part V C) (right : Part V D)
      (v : V) (positive : (v,true) ∈ C) (negative : (v,false) ∈ D) :
      Part V (C.erase (v,true) ∪ D.erase (v,false))
namespace Part
variable {V : Type} [DecidableEq V]
def inputs {C : Clause V} : Part V C → List (Clause V)
  | .input D => [D]
  | .resolve l r _ _ _ => l.inputs ++ r.inputs
def pivots {C : Clause V} : Part V C → Finset V
  | .input _ => ∅
  | .resolve l r v _ _ => insert v (l.pivots ∪ r.pivots)
def cost {C : Clause V} : Part V C → Nat
  | .input _ => 0
  | .resolve l r _ _ _ => l.cost + r.cost + 1

theorem budget {C : Clause V} (s : Part V C) : s.pivots.card ≤ s.cost := by
  induction s with
  | input => simp [cost,pivots]
  | resolve l r v hp hn il ir =>
    change (insert v (l.pivots ∪ r.pivots)).card ≤ l.cost+r.cost+1
    have a := Finset.card_insert_le v (l.pivots ∪ r.pivots)
    have b := Finset.card_union_le l.pivots r.pivots
    omega

theorem keep {C : Clause V} (s : Part V C) (v : V) (b : Bool)
    (fresh : v ∉ s.pivots) (src : ∃ D ∈ s.inputs, (v,b) ∈ D) :
    (v,b) ∈ C := by
  induction s with
  | input C =>
    obtain ⟨D,m,val⟩ := src
    have e : D = C := by simpa [inputs] using m
    simpa only [e] using val
  | resolve l r z hp hn il ir =>
    have ne : v ≠ z := by
      intro eq
      exact fresh (by simp [pivots,eq])
    obtain ⟨D,m,lit⟩ := src
    rcases List.mem_append.mp m with ml | mr
    · have skip : v ∉ l.pivots := fun hm => fresh (by simp [pivots,hm])
      have keepLeft := il skip ⟨D,ml,lit⟩
      have apart : (v,b) ≠ (z,true) := fun eq => ne (congrArg Prod.fst eq)
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨apart,keepLeft⟩)
    · have skip : v ∉ r.pivots := fun hm => fresh (by simp [pivots,hm])
      have keepRight := ir skip ⟨D,mr,lit⟩
      have apart : (v,b) ≠ (z,false) := fun eq => ne (congrArg Prod.fst eq)
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨apart,keepRight⟩)

theorem needed {C : Clause V} (s : Part V C) (rows : Finset V)
    (lost : ∀ v ∈ rows, ∃ b, (∃ D ∈ s.inputs, (v,b) ∈ D) ∧ (v,b) ∉ C) :
    rows.card ≤ s.cost := by
  apply Nat.le_trans _ (budget s)
  apply Finset.card_le_card
  intro v hv
  obtain ⟨b,src,gone⟩ := lost v hv
  by_contra skip
  exact gone (keep s v b skip src)

theorem balance {C : Clause V} (s : Part V C) : s.cost + 1 = s.inputs.length := by
  induction s with
  | input => rfl
  | resolve l r _ _ _ il ir => simp only [cost,inputs,List.length_append]; omega

theorem unfoldPhysical {F : Set (Clause V)} {π : List (Clause V)}
    (d : IsDerivation F π) {C : Clause V} (mem : C ∈ π) :
    ∃ s : Part V C, ∀ B ∈ s.inputs, B ∈ F := by
  induction d generalizing C with
  | nil => simp at mem
  | @ax π A prev h ih =>
    rcases List.mem_cons.mp mem with eq | old
    · subst C
      exact ⟨.input A,by simpa [inputs] using h⟩
    · exact ih old
  | @res π A B R prev pa pb h ih =>
    rcases List.mem_cons.mp mem with eq | old
    · subst C
      obtain ⟨l,hl⟩ := ih pa
      obtain ⟨r,hr⟩ := ih pb
      obtain ⟨v,hp,hn,rfl⟩ := h
      refine ⟨.resolve l r v hp hn,?_⟩
      intro K m
      rcases List.mem_append.mp m with a | b
      · exact hl K a
      · exact hr K b
    · exact ih old



def hits (v:V) {C:Clause V} : Part V C → Nat
  | .input _ => 0
  | .resolve l r w _ _ => hits v l+hits v r+(if v=w then 1 else 0)
def occ (v:V) (b:Bool) (C:Clause V) : Nat := if (v,b)∈C then 1 else 0

theorem occurrenceStep (v:V) (b:Bool) {C D:Clause V} {w:V} (p:(w,true)∈C) (n:(w,false)∈D) :
    (if v=w then 1 else 0)+occ v b (C.erase (w,true) ∪ D.erase (w,false)) ≤ occ v b C+occ v b D := by
  by_cases e : v=w
  · subst w
    cases b with
    | false => by_cases h : (v,false)∈C <;> simp [occ,n,h]
    | true => by_cases h : (v,true)∈D <;> simp [occ,p,h]
  · by_cases a : (v,b)∈C <;> by_cases d : (v,b)∈D <;> simp [occ,e,a,d]

theorem occurrenceBalance {C:Clause V} (t:Part V C) (v:V) (b:Bool) :
    t.hits v+occ v b C ≤ (t.inputs.map (occ v b)).sum := by
  induction t with
  | input => simp [hits,inputs]
  | resolve l r w p n il ir =>
    have h := occurrenceStep v b p n
    simp only [hits,inputs,List.map_append,List.sum_append]
    omega

theorem positiveHits {C:Clause V} (t:Part V C) (v:V) (mem:v∈t.pivots) : 1≤t.hits v := by
  induction t with
  | input => simp [pivots] at mem
  | resolve l r w p n il ir =>
    simp only [pivots,Finset.mem_insert,Finset.mem_union] at mem
    rcases mem with e|a|a
    · simp [hits,e] <;> omega
    · have h := il a
      simp only [hits]
      omega
    · have h := ir a
      simp only [hits]
      omega

theorem twoReads {C:Clause V} (t:Part V C) (v:V) (b:Bool)
    (retained:(v,b)∈C) (absent:(v,!b)∉C) (opposed:∃D∈t.inputs,(v,!b)∈D) :
    2 ≤ (t.inputs.map (occ v b)).sum := by
  have pivot : v∈t.pivots := by
    by_contra no
    exact absent (keep t v (!b) no opposed)
  have paid := positiveHits t v pivot
  have flow := occurrenceBalance t v b
  simp only [occ,if_pos retained] at flow
  omega
end Part
end PEqualNP.Outside.L_pcx_166.PivotBill
