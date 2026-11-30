import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18974
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev V := Fin 13
abbrev A := Finset V
def seeds : List Nat := [67117057,67239937,67100672,25018369,7962627,24444933,7405575,6815755,23330829,5799955,22282261,21757977,19988517,19415081,6619269,2179233]
def units : List V := [1,3,9]
def I (p l:V) : Prop := ∃ d∈([0,1,3,9]:List V), p=l+d
instance (p l:V) : Decidable (I p l) := by unfold I;infer_instance
def inputs (P L:A) : Fin 26 → Bool := Fin.append (fun i=>decide (i∈P)) (fun j=>decide (j∈L))
def sample (r:Nat) (a b:V) (q:Bool):Fin 26→Bool :=
  let P := fun i : V => r.testBit (a*i+b).val
  let L := fun i : V => r.testBit ((a*i+b).val+13)
  if q=true then Fin.append (fun i => L (-i)) (fun i => P (-i)) else Fin.append P L
def tested (C:Circuit) := ∀ r∈seeds, ∀ a∈units, ∀ (b:V) (q:Bool), circuitFun 26 C (sample r a b q)=r.testBit 26
def actual (v:Fin 26→Bool) := decide (∃ p l:V,I p l ∧ v (Fin.castAdd 13 p)=true ∧ v (Fin.natAdd 13 l)=true)
def complete (C:Circuit) := ∀ v, circuitFun 26 C v = actual v
def avoid (P:A) := Finset.univ.filter (fun l => ∀ p∈P, ¬ I p l)
def avoidR (L:A) := Finset.univ.filter (fun p => ∀ l∈L, ¬ I p l)
def boundary (C:Circuit) :=
 (∀ p l:V, I p l → circuitFun 26 C (inputs {p} {l})=true) ∧
 (∀ P:A, P.card≤3 → circuitFun 26 C (inputs P (avoid P))=false) ∧
 (∀ L:A, L.card≤3 → circuitFun 26 C (inputs (avoidR L) L)=false)
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    change wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) = _
    rw [ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

def run : List Gate → ℕ → (ℕ → Bool) → ℕ → Bool
  | [], _, x => x
  | g :: gs, t, x => run gs (t + 1) (Function.update x t (g.op.eval (g.inputs.map x)))

theorem run_eq (gs : List Gate) : ∀ w : List Bool, ∀ i,
    (wiresFrom gs w).getD i false = run gs w.length (fun j => w.getD j false) i := by
  induction gs with
  | nil => intro w i; rfl
  | cons g gs ih =>
    intro w i
    change (wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).getD i false = _
    rw [ih, List.length_append, List.length_singleton, run]
    congr 2; funext j
    rw [getD_snoc, Function.update_apply]

theorem oneEach_len {n m : ℕ} (u : Fin n) (v : Fin m) : (oneEach u v).length = n + m := by
  simp [oneEach]

theorem oneEach_getD {n m : ℕ} (u : Fin n) (v : Fin m) (i : ℕ) :
    (oneEach u v).getD i false = decide (i = u.val ∨ i = n + v.val) := by
  have hu := u.isLt; have hv := v.isLt
  unfold oneEach
  by_cases h1 : i < n
  · rw [List.getD_append _ _ _ _ (by simp [h1])]
    simp [List.getD_eq_getElem?_getD, h1, Fin.ext_iff]
    omega
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_ofFn]
    by_cases h2 : i < n + m
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show i - n < m by omega,
        ↓reduceDIte, Option.getD_some, Fin.ext_iff, decide_eq_decide]
      omega
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      simp only [false_eq_decide_iff]; omega


def Depends (F:(Nat→Bool)→Bool) (K:Finset Nat) := ∀x y, (∀i∈K,x i=y i)→F x=F y
theorem own (n o:Nat) (gs:List Gate) (hh:∀g∈gs,g.inputs.length≤2):
    ∃ K:Finset Nat, K.card≤1+gs.length ∧ Depends (fun x=>run gs n x o) K := by
  induction gs generalizing n with
  | nil => exact ⟨{o},by simp,fun x y h=>h o (by simp)⟩
  | cons g gs ih =>
    obtain ⟨K,hK,dep⟩ := ih (n+1) (fun u hu=>hh u (by simp [hu]))
    by_cases hn:n∈K
    · refine ⟨K.erase n∪g.inputs.toFinset,?_,?_⟩
      · have h1:=Finset.card_union_le (K.erase n) g.inputs.toFinset
        have h2:=Finset.card_erase_of_mem hn
        have h3:=List.toFinset_card_le g.inputs
        have h4:=hh g (by simp)
        have h5:=Finset.card_pos.mpr ⟨n,hn⟩
        simp only [List.length_cons];omega
      · intro x y eqn
        apply dep
        intro i hi
        by_cases t:i=n
        · subst i
          simp only [Function.update_self]
          have eqm : g.inputs.map x = g.inputs.map y := by
            apply List.ext_getElem
            · simp
            · intro j hj hj'
              simp only [List.getElem_map]
              exact eqn _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _)))
          rw [eqm]
        · simpa only [Function.update_of_ne t] using eqn i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨t,hi⟩))
    · refine ⟨K,by simp only [List.length_cons];omega,?_⟩
      intro x y e
      apply dep
      intro i hi
      have ne:i≠n:=fun t=>hn (t ▸ hi)
      simpa only [Function.update_of_ne ne] using e i hi

theorem disjointPrice (n o:Nat) (gs:List Gate) (hh:∀g∈gs,g.inputs.length≤2)
    (v:Fin 6→Bool→Nat→Bool)
    (each:∀i,run gs n (v i false) o≠run gs n (v i true) o)
    (one:∀ w i j,v i false w≠v i true w→v j false w≠v j true w→i=j) :
    5≤gs.length := by
  classical
  obtain ⟨K,hK,dep⟩:=own n o gs hh
  have witness (i:Fin 6):∃w∈K,v i false w≠v i true w := by
    by_contra! h
    exact each i (dep _ _ (fun w hw=>h w hw))
  let f (i:Fin 6) : K := ⟨(witness i).choose,(witness i).choose_spec.1⟩
  have dif (i:Fin 6) : v i false (f i).val ≠ v i true (f i).val := (witness i).choose_spec.2
  have fi:Function.Injective f := by
    intro i j eqn
    have h:=dif i
    rw [eqn] at h
    exact one _ i j h (dif j)
  have sz:=Fintype.card_le_of_injective f fi
  simp only [Fintype.card_fin,Fintype.card_coe] at sz
  omega

def front:List Gate := [⟨.or,[1,2]⟩, ⟨.or,[26,4]⟩, ⟨.or,[27,10]⟩, ⟨.and,[28,14]⟩, ⟨.or,[2,3]⟩, ⟨.or,[30,5]⟩, ⟨.or,[31,11]⟩, ⟨.and,[32,15]⟩, ⟨.or,[3,4]⟩, ⟨.or,[34,6]⟩, ⟨.or,[35,12]⟩, ⟨.and,[36,16]⟩, ⟨.or,[4,5]⟩, ⟨.or,[38,7]⟩, ⟨.or,[39,0]⟩, ⟨.and,[40,17]⟩, ⟨.or,[5,6]⟩, ⟨.or,[42,8]⟩, ⟨.or,[43,1]⟩, ⟨.and,[44,18]⟩, ⟨.or,[6,7]⟩, ⟨.or,[46,9]⟩, ⟨.or,[47,2]⟩, ⟨.and,[48,19]⟩, ⟨.or,[7,8]⟩, ⟨.or,[50,10]⟩, ⟨.or,[51,3]⟩, ⟨.and,[52,20]⟩, ⟨.or,[8,9]⟩, ⟨.or,[54,11]⟩, ⟨.or,[55,4]⟩, ⟨.and,[56,21]⟩, ⟨.or,[9,10]⟩, ⟨.or,[58,12]⟩, ⟨.or,[59,5]⟩, ⟨.and,[60,22]⟩, ⟨.or,[10,11]⟩, ⟨.or,[62,0]⟩, ⟨.or,[63,6]⟩, ⟨.and,[64,23]⟩, ⟨.or,[11,12]⟩, ⟨.or,[66,1]⟩, ⟨.or,[67,7]⟩, ⟨.and,[68,24]⟩, ⟨.or,[12,0]⟩, ⟨.or,[70,2]⟩, ⟨.or,[71,8]⟩, ⟨.and,[72,25]⟩, ⟨.or,[29,33]⟩, ⟨.or,[74,37]⟩, ⟨.or,[75,41]⟩, ⟨.or,[76,45]⟩, ⟨.or,[77,49]⟩, ⟨.or,[78,53]⟩, ⟨.or,[79,57]⟩, ⟨.or,[80,61]⟩, ⟨.or,[81,65]⟩, ⟨.or,[82,69]⟩, ⟨.or,[83,73]⟩]

def choice (i:Fin 6) (b:Bool):Nat := if b then [8197,8198,8204,8708,8197,16388].getD i.val 0 else [8196,8196,8196,8196,5,4].getD i.val 0
def probe (i:Fin 6) (b:Bool):Fin 26→Bool := fun j=>(choice i b).testBit j.val
def row (i:Fin 6) (b:Bool) := List.ofFn (probe i b)
def seen (i:Fin 6) (b:Bool):= wiresFrom front (row i b)
def port (i:Fin 6) (b:Bool) (j:Nat):Bool := (seen i b).getD j false
theorem verifyTarget : ∀ (i:Fin 6) (b:Bool), actual (probe i b)=b := by decide +kernel
def coded (i:Fin 6) (b:Bool) : Nat := if b then [0x1c180010101dc002005,0x19800011001dc002006,0x1800011001ddc00200c,0x1801dc18001dc002204,0x1c180010101dc002005,0x1ffd8000010001fc004004].getD i.val 0 else [0x18000010001dc002004,0x18000010001dc002004,0x18000010001dc002004,0x18000010001dc002004,0x1c180010101dc000005,0x18000010001dc000004].getD i.val 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem traceRows : ∀ (i:Fin 6) (b:Bool),seen i b=List.ofFn (fun j:Fin 85=>(coded i b).testBit j.val) := by decide +kernel
theorem simpleRows : ∀(w:Fin 85) (i j:Fin 6),(coded i false).testBit w.val≠(coded i true).testBit w.val →
 (coded j false).testBit w.val≠(coded j true).testBit w.val → i=j := by decide +kernel
theorem singlePort : ∀ w i j,port i false w≠port i true w→port j false w≠port j true w→i=j := by
  intro w i j hi hj
  simp only [port,traceRows,List.getD_eq_getElem?_getD,List.getElem?_ofFn] at hi hj
  by_cases h:w<85
  · simp only [h,dif_pos,Option.getD_some] at hi hj
    exact simpleRows ⟨w,h⟩ i j hi hj
  · simp [h] at hi
theorem fixedFront {gs:List Gate} {o:Nat} (hm:Monotone2 (⟨front++gs,o⟩:Circuit))
  (hc:complete (⟨front++gs,o⟩:Circuit)):64≤(front++gs).length := by
  have hg : ∀g∈gs,g.inputs.length≤2 := fun g h => (hm g (List.mem_append_right _ h)).2
  have ev (i:Fin 6) (b:Bool):run gs 85 (port i b) o=b := by
    have eqn:= (hc (probe i b)).trans (verifyTarget i b)
    change (wiresFrom (front++gs) (row i b)).getD o false=b at eqn
    rw [wiresFrom_append,run_eq] at eqn
    change run gs (seen i b).length (port i b) o=b at eqn
    simpa only [traceRows,List.length_ofFn] using eqn
  have gt:=disjointPrice 85 o gs hg port (fun i=>by rw [ev,ev];decide) singlePort
  change 64≤(front++gs).length
  rw [List.length_append,show front.length=59 by decide]
  omega
end PEqualNP.Outside.L_meta_18974
