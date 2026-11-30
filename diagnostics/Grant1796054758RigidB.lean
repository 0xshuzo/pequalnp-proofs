import PEqualNP.Defs
namespace PEqualNP.Outside.Grant1796054758Rigid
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


def Ordered (x y : Bank) : Prop := ∀ i, x i = true → y i = true
def Positive (gs : List Gate) : Prop := ∀ g ∈ gs, g.op = .and ∨ g.op = .or

theorem foldMono {gs : List Gate} (h : Positive gs) (n : Nat) {x y : Bank} (xy : Ordered x y) :
    Ordered (execute n gs x) (execute n gs y) := by
  induction gs generalizing n x y with
  | nil => exact xy
  | cons g rest ih =>
    apply ih (fun t mem => h t (List.mem_cons_of_mem _ mem))
    intro j v
    by_cases eq : j=n
    · subst j
      simp [step] at v ⊢
      rcases h g List.mem_cons_self with op | op
      · simp only [gateValue,op,GateOp.eval,List.all_map,List.all_eq_true,Function.comp_apply,id_eq] at v ⊢
        exact fun a m => xy a (v a m)
      · simp only [gateValue,op,GateOp.eval,List.any_map,List.any_eq_true,Function.comp_apply,id_eq] at v ⊢
        obtain ⟨a,mem,ha⟩ := v
        exact ⟨a,mem,xy a ha⟩
    · simpa only [step,if_neg eq] using xy j (by simpa only [step,if_neg eq] using v)

def down (x : Fin 6 → Bool) : Bool := (1521995944239790079 : Nat).testBit (tableIndex x)
def raw (x : Fin 6 → Bool) : Bank := pullList (List.ofFn x)
theorem rawOrdered {x y : Fin 6 → Bool} (h : ∀ j,x j=true → y j=true) : Ordered (raw x) (raw y) := by
  intro i v
  by_cases hi : i<6
  · interval_cases i <;> first | exact h 0 v | exact h 1 v | exact h 2 v | exact h 3 v | exact h 4 v | exact h 5 v
  · have bound : (List.ofFn x).length ≤ i := by simpa using Nat.le_of_not_gt hi
    change (List.ofFn x).getD i false = true at v
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none bound] at v
    contradiction

theorem execute_append (pre post : List Gate) (n : Nat) (x : Bank) :
    execute n (pre++post) x = execute (n+pre.length) post (execute n pre x) := by
  induction pre generalizing n x with
  | nil => simp [execute]
  | cons g pre ih => simpa [execute,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ih (n+1) (step n g x))

def pivot (pre : List Gate) (g : Gate) (x : Fin 6 → Bool) :=
  gateValue g (execute 6 pre (raw x))

theorem rigid (C : Circuit) (pre post : List Gate) (g : Gate) (eq : C.gates=pre++g::post)
    (hp : Positive pre) (hs : Positive post) (o : Nat)
    (obs : ∀ x : Fin 6 → Bool,(C.wires (List.ofFn x)).getD o false = down x) :
    ∀ x, pivot pre g x = down x := by
  have view (x : Fin 6 → Bool) :
      execute (6+pre.length+1) post (step (6+pre.length) g (execute 6 pre (raw x))) o = down x := by
    have t := congrFun (pullExecute C.gates (List.ofFn x)) o
    change (C.wires (List.ofFn x)).getD o false =
      execute (List.ofFn x).length C.gates (raw x) o at t
    simpa only [List.length_ofFn,eq, execute_append,execute] using t.symm.trans (obs x)
  have drop (x y : Fin 6 → Bool) (xy : ∀ j,x j=true → y j=true)
      (a : down x=true) (b : down y=false) : pivot pre g x=true ∧ pivot pre g y=false := by
    have prev := foldMono hp 6 (rawOrdered xy)
    have fail : ¬(pivot pre g x=true → pivot pre g y=true) := by
      intro yes
      have sc : Ordered (step (6+pre.length) g (execute 6 pre (raw x)))
          (step (6+pre.length) g (execute 6 pre (raw y))) := by
        intro j hj
        by_cases same : j=6+pre.length
        · simpa [step,same,pivot] using yes (by simpa [step,same,pivot] using hj)
        · simpa [step,same] using prev j (by simpa [step,same] using hj)
      have v := foldMono hs (6+pre.length+1) sc o ((view x).trans a)
      rw [view y,b] at v
      contradiction
    cases hx : pivot pre g x <;> cases hy : pivot pre g y <;> simp_all
  have bottom : down (fun _ => false)=true := by decide +kernel
  have top : down (fun _ => true)=false := by decide +kernel
  intro x
  cases hx : down x with
  | true => exact (drop x (fun _ => true) (by simp) hx top).1
  | false => exact (drop (fun _ => false) x (by simp) bottom hx).2
end PEqualNP.Outside.Grant1796054758Rigid
