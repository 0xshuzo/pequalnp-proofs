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


def selected (x:V→Bool) (C:Clause V) : Finset (Literal V) := C.filter (fun l=>x l.1=l.2)
theorem erased (x:V→Bool) (C:Clause V) (l:Literal V) :
    selected x (C.erase l) = (selected x C).erase l := by
  ext z
  simp only [selected,Finset.mem_filter,Finset.mem_erase]
  tauto

theorem inspect (x:V→Bool) {C D:Clause V} {v:V} (p:(v,true)∈C) (n:(v,false)∈D) :
    (selected x (C.erase (v,true) ∪ D.erase (v,false))).card+1 ≤ (selected x C).card + (selected x D).card := by
  have eq : selected x (C.erase (v,true) ∪ D.erase (v,false)) =
    (selected x C).erase (v,true) ∪ (selected x D).erase (v,false) := by
    rw [←erased,←erased]
    ext z
    simp only [selected,Finset.mem_filter,Finset.mem_union]
    tauto
  rw [eq]
  have bill := Finset.card_union_le ((selected x C).erase (v,true)) ((selected x D).erase (v,false))
  have psub := Finset.card_le_card (Finset.erase_subset (v,true) (selected x C))
  have nsub := Finset.card_le_card (Finset.erase_subset (v,false) (selected x D))
  cases e:x v with
  | false =>
    have read : (v,false)∈selected x D := Finset.mem_filter.mpr ⟨n,e⟩
    have step := Finset.card_erase_add_one read
    omega
  | true =>
    have read : (v,true)∈selected x C := Finset.mem_filter.mpr ⟨p,e⟩
    have step := Finset.card_erase_add_one read
    omega

theorem tariff (x:V→Bool) {C:Clause V} (s:Part V C) :
    s.cost+(selected x C).card ≤ (s.inputs.map (fun D=>(selected x D).card)).sum := by
  induction s with
  | input D => simp [cost,inputs]
  | resolve l r v p n il ir =>
    have pay := inspect x p n
    simp only [cost,inputs,List.map_append,List.sum_append]
    omega

theorem leafTariff (x:V→Bool) {C:Clause V} (s:Part V C) :
    s.inputs.length+(selected x C).card ≤ (s.inputs.map (fun D=>(selected x D).card)).sum+1 := by
  have := tariff x s
  have := balance s
  omega
end Part
end PEqualNP.Outside.L_pcx_166.PivotBill
