import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18847.Affine
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def labels : List (Fin 26) := [2,4,5,6,7,8,10,11,12,14,15,16,17,18,19,20,21,22,23,24,25]
def pick (i : Fin 21) : Fin 26 := labels.getD i.val 0
def ap (p : Fin 13) : Fin 21 := ([0,0,0,0,1,2,3,4,5,0,6,7,8] : List (Fin 21)).getD p.val 0
def bl (p : Fin 13) : Fin 21 := ([0,9,10,11,12,13,14,15,16,17,18,19,20] : List (Fin 21)).getD p.val 0

def good (p : Fin 13) : Prop := p.val ∉ ([0,1,3,9] : List ℕ)
def inc (p l : Fin 13) : Prop := (p.val+l.val)%13 ∈ ([0,1,3,9] : List ℕ)
instance (p : Fin 13) : Decidable (good p) := by unfold good;infer_instance
instance (p l : Fin 13) : Decidable (inc p l) := by unfold inc;infer_instance
def board (s t : Finset (Fin 13)) (q : Fin 26) : Bool :=
  if q.val<13 then decide (Fin.ofNat 13 q.val ∈ s) else decide (Fin.ofNat 13 q.val ∈ t)
def desired (s t : Finset (Fin 13)) : Prop :=
  ∃ p ∈ s, good p ∧ ∃ l ∈ t, inc p l
theorem listed : List.ofFn pick = labels := by decide +kernel
theorem asInput (x : Fin 26 → Bool) :
    List.ofFn (fun k => x (pick k)) = labels.map x := by
  rw [← listed, List.map_ofFn] <;> rfl
theorem coordinates : ∀ p l : Fin 13, good p → inc p l →
    (pick (ap p)).val<13 ∧ Fin.ofNat 13 (pick (ap p)).val=p ∧
    ¬ (pick (bl l)).val<13 ∧ Fin.ofNat 13 (pick (bl l)).val=l := by decide +kernel

abbrev V := Fin 21
def pointSet (x : V → Bool) : Finset (Fin 13) :=
  Finset.univ.filter (fun p => good p ∧ x (ap p) = true)
def lineSet (x : V → Bool) : Finset (Fin 13) :=
  Finset.univ.filter (fun l => l.val ≠ 0 ∧ x (bl l) = true)
def E (x : V → Bool) : Prop := ∃ p l : Fin 13, good p ∧ inc p l ∧ x (ap p)=true ∧ x (bl l)=true
instance (x : V → Bool) : Decidable (E x) := by unfold E;infer_instance
theorem exclude0 : ∀ p l, good p → inc p l → l.val≠0 := by decide +kernel
theorem projection : ∀ k : V,
  (if (pick k).val<13 then good (Fin.ofNat 13 (pick k).val) ∧ ap (Fin.ofNat 13 (pick k).val)=k
  else (Fin.ofNat 13 (pick k).val).val≠0 ∧ bl (Fin.ofNat 13 (pick k).val)=k) := by decide +kernel
theorem recover (x : V → Bool) : labels.map (board (pointSet x) (lineSet x)) = List.ofFn x := by
  rw [← asInput]
  apply congrArg List.ofFn
  funext k
  have h := projection k
  by_cases q : (pick k).val<13
  · rw [if_pos q] at h
    simp [board,q,pointSet,h.1,h.2]
  · rw [if_neg q] at h
    simp [board,q,lineSet,h.1,h.2]
theorem recoverEdge (x : V → Bool) : desired (pointSet x) (lineSet x) ↔ E x := by
  simp only [desired,pointSet,lineSet,Finset.mem_filter,Finset.mem_univ,true_and,E]
  constructor
  · rintro ⟨p,⟨hp,ha⟩,_,l,⟨_,hb⟩,hl⟩
    exact ⟨p,l,hp,hl,ha,hb⟩
  · rintro ⟨p,l,hp,hl,ha,hb⟩
    exact ⟨p,⟨hp,ha⟩,hp,l,⟨exclude0 p l hp hl,hb⟩,hl⟩
def Full (C : Circuit) := ∀ s t, C.eval (labels.map (board s t))=true ↔ desired s t
theorem fullCube (C : Circuit) (hc : Full C) (x : V → Bool) : C.eval (List.ofFn x)=true ↔ E x := by
  rw [←recover x]
  exact (hc _ _).trans (recoverEdge x)
end PEqualNP.Outside.L_meta_18847.Affine
