import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18541.Upper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Term := List (Fin 26)
abbrev Form := List Term
abbrev Instr := Bool × Nat × Nat
def prod (a b : Form) : Form := a.flatMap (fun u => b.map (u++·))
def value (x : Fin 26 → Bool) (a : Form) := a.any (fun u => u.all x)
theorem prod_value (x : Fin 26 → Bool) (a b : Form) :
    value x (prod a b) = (value x a && value x b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [value,prod,List.any_eq_true,List.mem_flatMap,List.mem_map,List.all_append,Bool.and_eq_true]
  constructor
  · rintro ⟨t,⟨u,hu,v,hv,rfl⟩,h⟩
    have both : u.all x = true ∧ v.all x = true := by simpa only [List.all_append,Bool.and_eq_true] using h
    obtain ⟨h1,h2⟩ := both
    exact ⟨⟨u,hu,h1⟩,v,hv,h2⟩
  · rintro ⟨⟨u,hu,h1⟩,v,hv,h2⟩
    exact ⟨u++v,⟨u,hu,v,hv,rfl⟩,by simp [h1,h2]⟩

def gate (i : Instr) : Gate := ⟨if i.1 then .or else .and,[i.2.1,i.2.2]⟩
def produce (A : List Form) (i : Instr) : List Form :=
  let a := A.getD i.2.1 []
  let b := A.getD i.2.2 []
  A ++ [if i.1 then a++b else prod a b]
def sem (x : Fin 26 → Bool) (A : List Form) := A.map (value x)
theorem get_sem (x : Fin 26 → Bool) (A : List Form) (k : Nat) :
    (sem x A).getD k false = value x (A.getD k []) := by
  simp only [sem,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases A[k]? <;> rfl
theorem eval_fold (x : Fin 26 → Bool) (s : List Instr) (A : List Form) :
    (s.map gate).foldl (fun w (g : Gate) => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)])
       (sem x A) = sem x (s.foldl produce A) := by
  induction s generalizing A with
  | nil => rfl
  | cons i s ih =>
    rcases i with ⟨b,a,c⟩
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,←ih (produce A (b,a,c))]
    congr 1
    cases b <;> simp [produce,gate,sem,List.map_append,GateOp.eval,value,prod_value,List.any_append,get_sem]
    · change ((A[a]?.map (value x)).getD false && (A[c]?.map (value x)).getD false) =
          value x (prod (A[a]?.getD []) (A[c]?.getD []))
      rw [prod_value]
      cases A[a]? <;> cases A[c]? <;> rfl
    · change ((A[a]?.map (value x)).getD false || (A[c]?.map (value x)).getD false) =
          (value x (A[a]?.getD []) || value x (A[c]?.getD []))
      cases A[a]? <;> cases A[c]? <;> rfl
def layout : List Instr := [(true, 14, 15), (true, 26, 19), (true, 27, 25), (false, 2, 28), (true, 14, 16), (true, 30, 17), (true, 31, 21), (false, 4, 32), (true, 15, 17), (true, 34, 18), (true, 35, 22), (false, 5, 36), (true, 16, 18), (true, 38, 19), (true, 39, 23), (false, 6, 40), (true, 17, 19), (true, 42, 20), (true, 43, 24), (false, 7, 44), (true, 18, 20), (true, 46, 21), (true, 47, 25), (false, 8, 48), (true, 14, 20), (true, 50, 22), (true, 51, 23), (false, 10, 52), (true, 15, 21), (true, 54, 23), (true, 55, 24), (false, 11, 56), (true, 16, 22), (true, 58, 24), (true, 59, 25), (false, 12, 60), (true, 29, 33), (true, 62, 37), (true, 63, 41), (true, 64, 45), (true, 65, 49), (true, 66, 53), (true, 67, 57), (true, 68, 61), (true, 17, 23), (true, 70, 25), (true, 14, 18), (true, 72, 24), (true, 15, 16), (true, 74, 20), (true, 19, 21), (true, 76, 22)]
def C : Circuit := ⟨layout.map gate,69⟩
def aux (q : Fin 13) : ℕ := ([71, 73, 0, 75, 0, 0, 0, 0, 0, 77, 0, 0, 0] : List ℕ).getD q.val 0
def raw : List Form := (List.finRange 26).map (fun i => [[i]])
def form (k : Nat) := (layout.foldl produce raw).getD k []
theorem read_form (x : Fin 26 → Bool) (k : Nat) :
    (C.wires (List.ofFn x)).getD k false = value x (form k) := by
  have h : sem x raw = List.ofFn x := by simp [sem,raw,value,List.finRange,List.map_ofFn]
  unfold Circuit.wires C
  rw [←h,eval_fold]
  exact get_sem x _ k


open PEqualNP.HeptadCover PEqualNP.BlindGate PEqualNP.TopForm
abbrev I := Fin 13
def valid (p l : I) := p ∉ singerLines3 0 ∧ l ≠ 0 ∧ p ∈ singerLines3 l
instance (p l : I) : Decidable (valid p l) := by unfold valid; infer_instance
def term (p l : I) : Term := [Fin.castAdd 13 p,Fin.natAdd 13 l]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem flags (t : Term) : t ∈ form 69 ↔ ∃ p l : I, valid p l ∧ t = term p l := by
  have h : (form 69).all (fun t => decide (∃ p l : I, valid p l ∧ t = term p l)) = true := by decide +kernel
  have back : ∀ p l : I, valid p l → term p l ∈ form 69 := by decide +kernel
  constructor
  · intro ht
    exact of_decide_eq_true (List.all_eq_true.mp h t ht)
  · rintro ⟨p,l,h,rfl⟩
    exact back p l h
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem lines (q : I) (hq : q ∈ singerLines3 0) (t : Term) :
    t ∈ form (aux q) ↔ ∃ l : I, l ≠ 0 ∧ q ∈ singerLines3 l ∧ t=[Fin.natAdd 13 l] := by
  have h : ∀ q : I, q ∈ singerLines3 0 → (form (aux q)).all (fun v => decide
      (∃ l : I, l ≠ 0 ∧ q ∈ singerLines3 l ∧ v=[Fin.natAdd 13 l])) = true := by decide +kernel
  have back : ∀ q l : I, q ∈ singerLines3 0 → l ≠ 0 → q ∈ singerLines3 l →
      [Fin.natAdd 13 l] ∈ form (aux q) := by decide +kernel
  constructor
  · intro ht
    exact of_decide_eq_true (List.all_eq_true.mp (h q hq) t ht)
  · rintro ⟨l,h0,hl,rfl⟩
    exact back q l hq h0 hl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem upper52 : ∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : Fin (13 : ℕ) → ℕ), x1.size ≤ (52 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 ∧ (∀ x3 ∈ x1.gates, x3.inputs.Nodup) ∧ x1.output < (26 : ℕ) + x1.size ∧ (∀ x3 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), x2 x3 < (26 : ℕ) + x1.size ∧ x2 x3 ≠ ↑x3) ∧ ∀ (x3 : Fin (26 : ℕ) → Bool), (x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (13 : ℕ)) (x5 : Fin (13 : ℕ)), x4 ∉ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x5 ∧ x3 (Fin.castAdd (13 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (13 : ℕ) x5) = Bool.true) ∧ ∀ x4 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), PEqualNP.BlindGate.wireValue x1 (26 : ℕ) x3 (x2 x4) = Bool.true ↔ ∃ (x6 : Fin (13 : ℕ)), x6 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x6 ∧ x3 (Fin.natAdd (13 : ℕ) x6) = Bool.true := by

  refine ⟨C,aux,by decide,by decide +kernel,by decide +kernel,by decide,by decide +kernel,?_⟩
  intro x
  constructor
  · change (C.wires (List.ofFn x)).getD 69 false = true ↔ _
    rw [read_form]
    change (form 69).any (fun t => t.all x) = true ↔ _
    rw [List.any_eq_true]
    constructor
    · rintro ⟨t,ht,hx⟩
      obtain ⟨p,l,⟨ha,hb,hc⟩,rfl⟩ := (flags t).mp ht
      simp only [term,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at hx
      exact ⟨p,l,ha,hb,hc,hx.1,hx.2⟩
    · rintro ⟨p,l,ha,hb,hc,hx,hy⟩
      exact ⟨term p l,(flags _).mpr ⟨p,l,⟨ha,hb,hc⟩,rfl⟩,by simp only [term,List.all_cons,List.all_nil,Bool.and_true,hx,hy,Bool.true_and]⟩
  · intro q hq
    change (C.wires (List.ofFn x)).getD (aux q) false = true ↔ _
    rw [read_form]
    change (form (aux q)).any (fun t => t.all x) = true ↔ _
    rw [List.any_eq_true]
    constructor
    · rintro ⟨t,ht,hx⟩
      obtain ⟨l,h0,hl,rfl⟩ := (lines q hq t).mp ht
      exact ⟨l,h0,hl,by simpa using hx⟩
    · rintro ⟨l,h0,hl,hx⟩
      exact ⟨[Fin.natAdd 13 l],(lines q hq _).mpr ⟨l,h0,hl,rfl⟩,by simp only [List.all_cons,List.all_nil,Bool.and_true,hx]⟩
end PEqualNP.Outside.L_meta_18541.Upper
