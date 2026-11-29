import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9792.FoldInputs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {n m : Nat}
def wire (f : Fin n → Fin m) (i : Nat) : Nat :=
  if h : i < n then (f ⟨i,h⟩).val else m+(i-n)
def gate (f : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op,g.inputs.map (wire f)⟩
def project (f : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (gate f),wire f C.output⟩
theorem size (f : Fin n → Fin m) (C : Circuit) : (project f C).size=C.size := by
  simp [project,Circuit.size]
theorem mono (f : Fin n → Fin m) {C : Circuit} (h : Monotone2 C) : Monotone2 (project f C) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  simpa [gate] using h a ha
theorem lookup (f : Fin n → Fin m) (x : Fin m→Bool) (history : List Bool) (i : Nat) :
    (List.ofFn x ++ history).getD (wire f i) false =
    (List.ofFn (fun j => x (f j)) ++ history).getD i false := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i<n
  · rw [wire,dif_pos h,List.getElem?_append_left (by simp),
        List.getElem?_append_left (by simpa using h)]
    simp [List.getElem?_ofFn,h]
  · rw [wire,dif_neg h,List.getElem?_append_right (by simp),
        List.getElem?_append_right (by simpa using Nat.le_of_not_gt h)]
    simp

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]
theorem fold (f : Fin n → Fin m) (x : Fin m→Bool) (gs : List Gate) (old : List Bool) :
    ∃ t : List Bool,
      (gs.map (gate f)).foldl step (List.ofFn x ++ old)=List.ofFn x ++ t ∧
      gs.foldl step (List.ofFn (fun j=>x (f j)) ++ old)=List.ofFn (fun j=>x (f j)) ++ t := by
  induction gs generalizing old with
  | nil => exact ⟨old,rfl,rfl⟩
  | cons g gs ih =>
    let b := g.op.eval (g.inputs.map fun i=>(List.ofFn (fun j=>x (f j)) ++ old).getD i false)
    obtain ⟨t,hl,hr⟩ := ih (old++[b])
    have rem : step (List.ofFn x ++ old) (gate f g)=List.ofFn x ++ (old++[b]) := by
      simp [step,gate,b,List.map_map,Function.comp_def,lookup,List.append_assoc]
    have orig : step (List.ofFn (fun j=>x (f j)) ++ old) g=List.ofFn (fun j=>x (f j)) ++ (old++[b]) := by
      simp [step,b,List.append_assoc]
    refine ⟨t,?_,?_⟩
    · simpa only [List.map_cons,List.foldl_cons,rem] using hl
    · simpa only [List.foldl_cons,orig] using hr

theorem exactEval (f : Fin n → Fin m) (C : Circuit) (x : Fin m→Bool) :
    (project f C).eval (List.ofFn x) = C.eval (List.ofFn (fun j=>x (f j))) := by
  obtain ⟨t,h1,h2⟩ := fold f x C.gates []
  simp only [List.append_nil] at h1 h2
  change ((C.gates.map (gate f)).foldl step (List.ofFn x)).getD (wire f C.output) false =
    (C.gates.foldl step (List.ofFn (fun j=>x (f j)))).getD C.output false
  rw [h1,h2,lookup]
end PEqualNP.Outside.L_meta_9792.FoldInputs
