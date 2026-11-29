import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18405.Trace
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

def ZeroOn (A : Finset Nat) (x : Bank) := ∀ i∈A,x i=false
noncomputable def price (g : Gate) (x : Bank) : Nat := by
  classical
  exact if g.op=.or ∧ gateValue g x=false then 1 else 0
noncomputable def scores : Nat → List Gate → Bank → Nat
  | _,[],_ => 0
  | n,g::gs,x => price g x + scores (n+1) gs (step n g x)

theorem smallGate (g : Gate) (x : Bank) (off : gateValue g x=false)
    (kind : g.op=.and ∨ g.op=.or) (sz : g.inputs.length≤2) :
    ∃ A : Finset Nat, A.card≤1+price g x ∧ ZeroOn A x ∧
      ∀ y : Bank, ZeroOn A y → gateValue g y=false := by
  classical
  rcases kind with op|op
  · have miss : ∃ i∈g.inputs,x i=false := by
      by_contra! h
      have t : gateValue g x=true := by
        simp only [gateValue,op,GateOp.eval,List.all_eq_true,List.mem_map]
        rintro z ⟨i,hi,rfl⟩
        simpa using h i hi
      simp [off] at t
    obtain ⟨i,hi,hf⟩ := miss
    refine ⟨{i},by simp [price,op],by simpa [ZeroOn] using hf,?_⟩
    intro y hz
    have no := hz i (Finset.mem_singleton_self _)
    cases e : gateValue g y with
    | false => rfl
    | true =>
      have t : (g.inputs.map y).all id=true := by simpa [gateValue,op,GateOp.eval] using e
      have bad := List.all_eq_true.mp t (y i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
      simp [no] at bad
  · have rule (y : Bank) : gateValue g y=false ↔ ∀ i∈g.inputs,y i=false := by
      simp [gateValue,op,GateOp.eval,List.any_map,Function.comp_def]
    refine ⟨g.inputs.toFinset,?_,?_,?_⟩
    · have hc := List.toFinset_card_le g.inputs
      simp [price,op,off];omega
    · intro i hi; exact (rule x).mp off i (List.mem_toFinset.mp hi)
    · intro y hz; exact (rule y).mpr (fun i hi=>hz i (List.mem_toFinset.mpr hi))

theorem oneBack (n : Nat) (g : Gate) (x : Bank) (A : Finset Nat)
    (good : ZeroOn A (step n g x)) (kind : g.op=.and ∨ g.op=.or) (sz : g.inputs.length≤2) :
    ∃ B : Finset Nat, B.card≤A.card+price g x ∧ ZeroOn B x ∧
      ∀ y : Bank, ZeroOn B y → ZeroOn A (step n g y) := by
  classical
  by_cases used : n∈A
  · have off := good n used
    simp only [step,if_pos rfl] at off
    obtain ⟨K,ck,hk,keep⟩ := smallGate g x off kind sz
    refine ⟨A.erase n ∪ K,?_,?_,?_⟩
    · have c := Finset.card_union_le (A.erase n) K
      have a := Finset.card_erase_add_one used
      omega
    · intro i hi
      rcases Finset.mem_union.mp hi with ha|hb
      · obtain ⟨ne,ha⟩ := Finset.mem_erase.mp ha
        simpa [step,ne] using good i ha
      · exact hk i hb
    · intro y hz i hi
      by_cases same : i=n
      · subst i
        exact (show step n g y n=gateValue g y from if_pos rfl).trans
          (keep y (fun j hj=>hz j (Finset.mem_union_right _ hj)))
      · simpa [step,same] using hz i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨same,hi⟩))
  · refine ⟨A,by omega,?_,?_⟩
    · intro i hi;have ne : i≠n := fun e=>used (e ▸ hi)
      simpa [step,ne] using good i hi
    · intro y hy i hi;have ne : i≠n := fun e=>used (e ▸ hi)
      simpa [step,ne] using hy i hi

theorem zeroTrace (n : Nat) (gs : List Gate) (x : Bank) (o : Nat)
    (ok : ∀ g∈gs,(g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2)
    (off : execute n gs x o=false) :
    ∃ A : Finset Nat, A.card≤scores n gs x+1 ∧ ZeroOn A x ∧
      ∀ y : Bank, ZeroOn A y → execute n gs y o=false := by
  induction gs generalizing n x with
  | nil => exact ⟨{o},by simp [scores],by simpa [execute,ZeroOn] using off,fun y h=>h o (by simp)⟩
  | cons g gs ih =>
    obtain ⟨A,sz,good,rec⟩ := ih (n+1) (step n g x) (fun t ht=>ok t (List.mem_cons_of_mem _ ht)) off
    obtain ⟨B,cb,hb,pres⟩ := oneBack n g x A good (ok g List.mem_cons_self).1 (ok g List.mem_cons_self).2
    exact ⟨B,by simp only [scores];omega,hb,fun y h=>rec _ (pres y h)⟩

theorem essentialZeroPrice (n : Nat) (gs : List Gate) (x : Bank) (o : Nat) (s : Finset Nat)
    (ok : ∀ g∈gs,(g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2)
    (off : execute n gs x o=false)
    (sense : ∀ i∈s,execute n gs (Function.update x i true) o=true) :
    s.card≤scores n gs x+1 := by
  obtain ⟨A,sz,zero,keep⟩ := zeroTrace n gs x o ok off
  have sub : s⊆A := by
    intro i hi
    by_contra mis
    have eq := keep (Function.update x i true) (fun j hj=>by
      have ne : j≠i := fun same=>mis (same ▸ hj)
      simpa [Function.update_of_ne ne] using zero j hj)
    rw [sense i hi] at eq
    contradiction
  exact (Finset.card_le_card sub).trans sz
end PEqualNP.Outside.L_meta_18405.Trace
