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
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry67117057 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 67117057 a b q)=(67117057:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry67239937 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 67239937 a b q)=(67239937:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry67100672 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 67100672 a b q)=(67100672:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry25018369 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 25018369 a b q)=(25018369:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry7962627 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 7962627 a b q)=(7962627:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry24444933 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 24444933 a b q)=(24444933:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry7405575 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 7405575 a b q)=(7405575:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry6815755 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 6815755 a b q)=(6815755:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry23330829 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 23330829 a b q)=(23330829:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry5799955 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 5799955 a b q)=(5799955:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry22282261 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 22282261 a b q)=(22282261:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry21757977 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 21757977 a b q)=(21757977:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry19988517 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 19988517 a b q)=(19988517:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry19415081 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 19415081 a b q)=(19415081:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry6619269 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 6619269 a b q)=(6619269:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem geometry2179233 : ∀ a∈units, ∀ (b:V) (q:Bool), actual (sample 2179233 a b q)=(2179233:Nat).testBit 26 := by
  simp only [units,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; decide +kernel
theorem fullToTested (C:Circuit) (h:complete C): tested C := by
  intro r hr a ha b q
  rw [h]
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact geometry67117057 a ha b q
  · exact geometry67239937 a ha b q
  · exact geometry67100672 a ha b q
  · exact geometry25018369 a ha b q
  · exact geometry7962627 a ha b q
  · exact geometry24444933 a ha b q
  · exact geometry7405575 a ha b q
  · exact geometry6815755 a ha b q
  · exact geometry23330829 a ha b q
  · exact geometry5799955 a ha b q
  · exact geometry22282261 a ha b q
  · exact geometry21757977 a ha b q
  · exact geometry19988517 a ha b q
  · exact geometry19415081 a ha b q
  · exact geometry6619269 a ha b q
  · exact geometry2179233 a ha b q
end PEqualNP.Outside.L_meta_18974
