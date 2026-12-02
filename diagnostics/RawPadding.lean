import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9743_aux.Padding
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def bump (i : ℕ) := if i<42 then i else i+2
def liftGate (g : Gate) : Gate := ⟨g.op,g.inputs.map bump⟩
def liftCircuit (C : Circuit) : Circuit := ⟨C.gates.map liftGate,bump C.output⟩
theorem size (C : Circuit) : (liftCircuit C).size=C.size := by simp [liftCircuit,Circuit.size]
theorem mono (C : Circuit) (hm : Monotone2 C) : Monotone2 (liftCircuit C) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact ⟨(hm a ha).1,by simpa [liftGate] using (hm a ha).2⟩
theorem get (x ys : List Bool) (hx : x.length=42) (i : ℕ) :
    ((x++[true,false])++ys).getD (bump i) false = (x++ys).getD i false := by
  by_cases hi : i<42
  · have H : i < x.length := by omega
    rw [bump, if_pos hi, List.append_assoc, List.getD_append _ _ _ _ H, List.getD_append _ _ _ _ H]
  · have H : x.length ≤ i := by omega
    have H' : (x++[true,false]).length ≤ i+2 := by simp [hx]; omega
    rw [bump,if_neg hi,List.getD_append_right _ _ _ _ H',List.getD_append_right _ _ _ _ H]
    simp [hx]
    all_goals congr 1 <;> omega
def step (w : List Bool) (g : Gate) := w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
theorem run (gs : List Gate) (x ys : List Bool) (hx : x.length=42) :
    ∃ tail : List Bool, gs.foldl step (x++ys)=x++tail ∧
      (gs.map liftGate).foldl step ((x++[true,false])++ys)=(x++[true,false])++tail := by
  induction gs generalizing ys with
  | nil => exact ⟨ys,rfl,rfl⟩
  | cons g gs ih =>
    let z := g.op.eval (g.inputs.map fun i=>(x++ys).getD i false)
    have h : (liftGate g).op.eval ((liftGate g).inputs.map fun i=>((x++[true,false])++ys).getD i false)=z := by
      unfold liftGate z
      simp only [List.map_map,Function.comp_def]
      congr 1
      exact List.map_congr_left (fun i _=>get x ys hx i)
    simpa only [List.map_cons,List.foldl_cons,step,h,List.append_assoc,z] using ih (ys++[z])
theorem eval (C : Circuit) (x : Fin 42→Bool) :
    (liftCircuit C).eval (List.ofFn x++[true,false])=C.eval (List.ofFn x) := by
  obtain ⟨tail,plain,padded⟩ := run C.gates (List.ofFn x) [] (by simp)
  simp only [List.append_nil] at plain padded
  change ((C.gates.map liftGate).foldl step _).getD (bump C.output) false =
    (C.gates.foldl step _).getD C.output false
  rw [padded,plain]
  exact get _ _ (by simp) _
end PEqualNP.Outside.L_meta_9743_aux.Padding
