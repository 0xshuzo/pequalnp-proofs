import PEqualNP.Defs
namespace PEqualNP.Outside.Restrict171443
open CircuitLowerBounds

def wire (n p r : Nat) := if r<n then r else if r<n+p then n else n+1+(r-(n+p))
def gate (n p : Nat) (g : Gate) : Gate := ⟨g.op,g.inputs.map (wire n p)⟩
def reduce (n p : Nat) (C : Circuit) : Circuit :=
  ⟨⟨.or,[]⟩ :: C.gates.map (gate n p),wire n p C.output⟩

private theorem lookup (x tail : List Bool) (p r : Nat) :
    ((x++[false])++tail).getD (wire x.length p r) false =
      ((x++List.replicate p false)++tail).getD r false := by
  by_cases h : r<x.length
  · rw [wire,if_pos h]
    rw [List.getD_append _ _ _ _ (by simp; omega),List.getD_append _ _ _ _ h]
    rw [List.getD_append _ _ _ _ (by simp; omega),List.getD_append _ _ _ _ h]
  by_cases j : r<x.length+p
  · rw [wire,if_neg h,if_pos j]
    rw [List.getD_append _ _ _ _ (by simp),List.getD_append_right _ _ _ _ (by omega)]
    rw [List.getD_append _ _ _ _ (by simp; omega),List.getD_append_right _ _ _ _ (by omega)]
    simp [List.getD_eq_getElem?_getD]
  · rw [wire,if_neg h,if_neg j]
    rw [List.getD_append_right _ _ _ _ (by simp),List.getD_append_right _ _ _ _ (by simp; omega)]
    simp

private def step (w : List Bool) (g : Gate) := w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
private theorem same (x : List Bool) (p : Nat) (gs : List Gate) (t : List Bool) :
    ∃ u, (gs.map (gate x.length p)).foldl step ((x++[false])++t)=(x++[false])++u ∧
      gs.foldl step ((x++List.replicate p false)++t)=(x++List.replicate p false)++u := by
  induction gs generalizing t with
  | nil => exact ⟨t,rfl,rfl⟩
  | cons g gs ih =>
    let v := g.op.eval (g.inputs.map fun r=>((x++List.replicate p false)++t).getD r false)
    have eq : (((gate x.length p g).inputs).map fun r => ((x++[false])++t).getD r false) =
        g.inputs.map fun r => ((x++List.replicate p false)++t).getD r false := by
      simp only [gate,List.map_map,Function.comp_def,lookup]
    have small : step ((x++[false])++t) (gate x.length p g)=(x++[false])++(t++[v]) := by
      unfold step; rw [eq]; exact List.append_assoc _ _ _
    have large : step ((x++List.replicate p false)++t) g=(x++List.replicate p false)++(t++[v]) :=
      List.append_assoc _ _ _
    simpa only [List.map_cons,List.foldl_cons,small,large] using ih (t++[v])

theorem eval (C : Circuit) (x : List Bool) (p : Nat) :
    (reduce x.length p C).eval x=C.eval (x++List.replicate p false) := by
  obtain ⟨u,a,b⟩ := same x p C.gates []
  simp only [List.append_nil] at a b
  change (((C.gates.map (gate x.length p)).foldl step (x++[false])).getD _ false)=
    (C.gates.foldl step (x++List.replicate p false)).getD _ false
  rw [a,b]
  exact lookup x u p C.output

theorem size (C : Circuit) (n p : Nat) : (reduce n p C).size=C.size+1 := by simp [reduce,Circuit.size]
theorem mono (n p : Nat) {C : Circuit} (h : MetaComplexity.Monotone2 C) :
    MetaComplexity.Monotone2 (reduce n p C) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl|hg
  · simp
  · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hg
    simpa only [gate,List.length_map] using h o ho
end PEqualNP.Outside.Restrict171443
