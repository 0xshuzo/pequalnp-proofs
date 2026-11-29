import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_69753.Shore

def encode (a b c : Bool) : Fin 8 :=
  ⟨(if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0), by
    cases a <;> cases b <;> cases c <;> decide⟩
def pick (a b c d e : Fin 8) (i : Fin 5) : Fin 8 :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e
def selected (a b c : Bool) (k : Fin 3) := if k = 0 then a else if k = 1 then b else c
theorem read : ∀ (a b c : Bool) (k : Fin 3), (encode a b c).val.testBit k.val = selected a b c k :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem five : ∀ a b c d e : Fin 8, ∃ i j : Fin 5, i ≠ j ∧ ∀ k : Fin 3,
    (pick a b c d e i).val.testBit k.val = true → (pick a b c d e j).val.testBit k.val = true :=
  by decide +kernel

theorem clash (f : Fin 5 → Fin 3 → Bool) :
    ∃ i j : Fin 5, i ≠ j ∧ ∀ k : Fin 3, f i k = true → f j k = true := by
  let v := fun i => encode (f i 0) (f i 1) (f i 2)
  obtain ⟨i,j,ne,le⟩ := five (v 0) (v 1) (v 2) (v 3) (v 4)
  have get (t : Fin 5) : pick (v 0) (v 1) (v 2) (v 3) (v 4) t = v t := by
    fin_cases t <;> rfl
  have bits (t : Fin 5) (k : Fin 3) : (v t).val.testBit k.val = f t k := by
    rw [show (v t).val.testBit k.val = selected (f t 0) (f t 1) (f t 2) k from read _ _ _ _]
    fin_cases k <;> rfl
  refine ⟨i,j,ne,?_⟩
  simpa only [get,bits] using le

theorem four {α : Type} [DecidableEq α] [Inhabited α] (s : Finset α) (P : Fin 5 → α → Prop)
    (h : ∀ i j : Fin 5, i ≠ j → ∃ w ∈ s, P i w ∧ ¬ P j w) : 4 ≤ s.card := by
  classical
  by_contra! hsmall
  let l := s.toList
  have len : l.length < 4 := by simpa [l] using hsmall
  let f := fun (i : Fin 5) (k : Fin 3) => decide (P i (l.getD k.val default))
  obtain ⟨i,j,ne,le⟩ := clash f
  obtain ⟨w,hw,pi,pj⟩ := h i j ne
  have hmem : w ∈ l := by simpa [l] using hw
  obtain ⟨v,hv,heq⟩ := List.getElem_of_mem hmem
  let k : Fin 3 := ⟨v, by omega⟩
  have get : l.getD k.val default = w := by simpa [k,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hv] using heq
  have fi : f i k = true := by simpa [f,get] using pi
  have fj := le k fi
  exact pj (by simpa [f,get] using fj)

end PEqualNP.Outside.L_meta_69753.Shore
