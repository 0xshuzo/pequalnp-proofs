import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18296_aux.Lift
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def idx (i : ℕ) := if i < 26 then i else i + 2
def gate (g : Gate) : Gate := ⟨g.op,g.inputs.map idx⟩
def circ (C : Circuit) : Circuit := ⟨C.gates.map gate,idx C.output⟩
def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem get (x s : List Bool) (hx : x.length = 26) (i : ℕ) :
    ((x ++ [true,false]) ++ s).getD (idx i) false = (x ++ s).getD i false := by
  by_cases hi : i < 26
  · simp only [idx,if_pos hi,List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [hx]; omega : i < (x ++ [true,false]).length),
      List.getElem?_append_left (by omega : i < x.length),
      List.getElem?_append_left (by omega : i < x.length)]
  · simp only [idx,if_neg hi,List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp [hx]; omega : (x ++ [true,false]).length ≤ i+2),
      List.getElem?_append_right (by omega : x.length ≤ i)]
    simp [hx]

theorem run (gs : List Gate) (x : List Bool) (hx : x.length = 26) (s : List Bool) :
    ∃ t : List Bool, gs.foldl step (x ++ s) = x ++ t ∧
      (gs.map gate).foldl step ((x ++ [true,false]) ++ s) = (x ++ [true,false]) ++ t := by
  induction gs generalizing s with
  | nil => exact ⟨s,rfl,rfl⟩
  | cons g gs ih =>
    let v := g.op.eval (g.inputs.map fun i => (x ++ s).getD i false)
    have ev : (gate g).op.eval ((gate g).inputs.map fun i =>
        ((x ++ [true,false]) ++ s).getD i false) = v := by
      unfold v gate
      simp only [List.map_map,Function.comp_def,get x s hx]
    change ∃ t, gs.foldl step (step (x ++ s) g) = x ++ t ∧
      (gs.map gate).foldl step (step ((x ++ [true,false]) ++ s) (gate g)) = _ ++ t
    unfold step at *
    rw [ev]
    simpa only [List.append_assoc,v] using ih (s ++ [v])

theorem wires (C : Circuit) (x : List Bool) (hx : x.length=26) (i : ℕ) :
    ((circ C).wires (x++[true,false])).getD (idx i) false = (C.wires x).getD i false := by
  obtain ⟨t,e,f⟩ := run C.gates x hx []
  simp only [List.append_nil] at e f
  change ((C.gates.map gate).foldl step (x ++ [true,false])).getD _ _ = (C.gates.foldl step x).getD _ _
  rw [e,f]
  exact get x t hx i

theorem mono (C : Circuit) (form : TopForm.IsAO2 26 C) : Monotone2 (circ C) := by
  intro h hh
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hh
  exact ⟨form.1 g hg,by simpa [gate,form.2.2 g hg]⟩
end PEqualNP.Outside.L_meta_18296_aux.Lift
