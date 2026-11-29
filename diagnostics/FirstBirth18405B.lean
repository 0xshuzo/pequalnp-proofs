import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18405.Birth
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Bank := Nat → Bool
def gateValue (g : Gate) (x : Bank) : Bool := g.op.eval (g.inputs.map x)

def step (n : Nat) (g : Gate) (x : Bank) : Bank :=
  fun j => if j = n then gateValue g x else x j

def execute : (n : Nat) → List Gate → Bank → Bank
  | _, [], x => x
  | n, g :: gs, x => execute (n+1) gs (step n g x)


def pullList (l : List Bool) : Bank := fun i => l.getD i false

def listGate (l : List Bool) (g : Gate) : List Bool :=
  l ++ [gateValue g (pullList l)]

theorem pullStep (l : List Bool) (g : Gate) :
    pullList (listGate l g) = step l.length g (pullList l) := by
  funext i
  by_cases eq : i = l.length
  · subst i
    simp [pullList, listGate, step, List.getD_eq_getElem?_getD]
  · by_cases lt : i < l.length
    · simpa only [pullList, listGate, step, if_neg eq] using
        List.getD_append l [gateValue g (pullList l)] false i lt
    · have hlo : l.length ≤ i := by omega
      have hhi : (listGate l g).length ≤ i := by simp [listGate]; omega
      simp only [pullList, step, if_neg eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hlo, List.getElem?_eq_none hhi, Option.getD_none]

theorem pullExecute (gs : List Gate) (l : List Bool) :
    pullList (gs.foldl listGate l) = execute l.length gs (pullList l) := by
  induction gs generalizing l with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih, execute, pullStep]
    simp [listGate]

def NewPair (x p l : Bank) (i : Nat) : Prop := x i=true ∧ p i=false ∧ l i=false
def NewGate (g : Gate) (x p l : Bank) : Prop :=
  gateValue g x=true ∧ gateValue g p=false ∧ gateValue g l=false ∧
  ∀ i∈g.inputs,¬NewPair x p l i

def Opposed (p l : Bank) (a b : Nat) : Prop :=
  (p a=true ∧ l a=false ∧ p b=false ∧ l b=true) ∨
  (p b=true ∧ l b=false ∧ p a=false ∧ l a=true)

theorem atBirth (g : Gate) (x p l : Bank) (kind : g.op=.or ∨ g.op=.and)
    (sz : g.inputs.length≤2) (h : NewGate g x p l) :
    g.op=.and ∧ ∃ i j, g.inputs=[i,j] ∧ Opposed p l i j := by
  rcases g with ⟨op,is⟩
  rcases kind with rfl|rfl <;> cases is with
  | nil => simp [NewGate,gateValue,GateOp.eval] at h
  | cons i tail =>
    cases tail with
    | nil => simp [NewGate,NewPair,gateValue,GateOp.eval] at h;grind
    | cons j rest =>
      cases rest with
      | cons k ks => simp at sz
      | nil =>
        simp only [NewGate,NewPair,gateValue,GateOp.eval,List.map_cons,List.map_nil,
          List.any_cons,List.any_nil,List.all_cons,List.all_nil,id_eq,Bool.or_false,
          Bool.and_true,List.mem_cons,List.not_mem_nil,or_false] at h
        cases xp:x i <;> cases xq:x j <;> cases pp:p i <;> cases pq:p j <;>
          cases lp:l i <;> cases lq:l j <;> simp_all [Opposed]

theorem firstBirth (n : Nat) (gs : List Gate) (x p l : Bank) (o : Nat)
    (start : ∀ i, ¬NewPair x p l i) (finish : NewPair (execute n gs x) (execute n gs p) (execute n gs l) o) :
    ∃ pre g post, gs=pre++g::post ∧ NewGate g (execute n pre x) (execute n pre p) (execute n pre l) := by
  induction gs generalizing n x p l with
  | nil => exact False.elim (start o finish)
  | cons g gs ih =>
    by_cases bh : gateValue g x=true ∧gateValue g p=false ∧ gateValue g l=false
    · exact ⟨[],g,gs,rfl,bh.1,bh.2.1,bh.2.2,fun i _=>start i⟩
    · have h (i : Nat) : ¬NewPair (step n g x) (step n g p) (step n g l) i := by
        by_cases e : i=n
        · simpa [NewPair,step,e] using bh
        · simpa [NewPair,step,e] using start i
      obtain ⟨pre,t,post,rfl,ht⟩ := ih (n+1) _ _ _ h finish
      exact ⟨g::pre,t,post,rfl,ht⟩
end PEqualNP.Outside.L_meta_18405.Birth
