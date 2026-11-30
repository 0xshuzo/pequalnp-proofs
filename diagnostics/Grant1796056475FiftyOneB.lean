import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18974.AffineLift

open PEqualNP.CircuitLowerBounds

def fw {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) : List α :=
  gs.foldl (fun w g => w ++ [f w g]) init

lemma fw_nil {α : Type} (f : List α → Gate → α) (init : List α) : fw f [] init = init := rfl

lemma fw_cons {α : Type} (f : List α → Gate → α) (g : Gate) (gs : List Gate) (init : List α) :
    fw f (g :: gs) init = fw f gs (init ++ [f init g]) := rfl

lemma fw_append {α : Type} (f : List α → Gate → α) (gs hs : List Gate) (init : List α) :
    fw f (gs ++ hs) init = fw f hs (fw f gs init) := by
  simp [fw, List.foldl_append]

lemma fw_snoc {α : Type} (f : List α → Gate → α) (gs : List Gate) (g : Gate) (init : List α) :
    fw f (gs ++ [g]) init = fw f gs init ++ [f (fw f gs init) g] := by
  rw [fw_append]; rfl

lemma fw_length {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) :
    (fw f gs init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [fw_nil]
  | cons g gs ih => rw [fw_cons, ih]; simp; omega

lemma fw_prefix {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) :
    ∃ r, fw f gs init = init ++ r := by
  induction gs generalizing init with
  | nil => exact ⟨[], by simp [fw_nil]⟩
  | cons g gs ih =>
    obtain ⟨r, hr⟩ := ih (init ++ [f init g])
    exact ⟨[f init g] ++ r, by rw [fw_cons, hr]; simp⟩

lemma getD_append_left' {α : Type} (l r : List α) (i : ℕ) (d : α) (h : i < l.length) :
    (l ++ r).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_take' {α : Type} (l : List α) (m i : ℕ) (d : α) :
    (l.take m).getD i d = if i < m then l.getD i d else d := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

lemma fw_take {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) (j : ℕ)
    (hj : j ≤ gs.length) :
    (fw f gs init).take (init.length + j) = fw f (gs.take j) init := by
  have h := List.take_append_drop j gs
  conv_lhs => rw [← h, fw_append]
  obtain ⟨r, hr⟩ := fw_prefix f (gs.drop j) (fw f (gs.take j) init)
  rw [hr]
  have hl : (fw f (gs.take j) init).length = init.length + j := by
    rw [fw_length]; simp; omega
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

lemma fw_getD_gate {α : Type} (f : List α → Gate → α) (gs : List Gate) (init : List α) (j : ℕ)
    (hj : j < gs.length) (d : α) :
    (fw f gs init).getD (init.length + j) d =
      f ((fw f gs init).take (init.length + j)) gs[j] := by
  rw [fw_take f gs init j hj.le]
  have h : gs = gs.take j ++ [gs[j]] ++ gs.drop (j + 1) := by
    simp
  conv_lhs => rw [h, fw_append, fw_snoc]
  obtain ⟨r, hr⟩ := fw_prefix f (gs.drop (j + 1)) (fw f (gs.take j) init ++ [f (fw f (gs.take j) init) gs[j]])
  rw [hr]
  have hl : (fw f (gs.take j) init).length = init.length + j := by
    rw [fw_length]; simp; omega
  rw [getD_append_left' _ _ _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, hl]

open PEqualNP.MetaComplexity.NestedCover PEqualNP.ReadTwo

private def evalOne (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => w.getD i false)

private theorem gate_eq {n : Nat} {C : Circuit} (ao : PEqualNP.TopForm.IsAO2 n C)
    (x : Fin n → Bool) (j : Nat) (hj : j < C.gates.length) :
    wval C x (n+j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (wval C x)) := by
  have h := fw_getD_gate evalOne C.gates (List.ofFn x) j hj false
  simp only [List.length_ofFn] at h
  have hg : gateAt C j = C.gates[j] := by simp [gateAt, List.getD_eq_getElem?_getD, hj]
  change (fw evalOne C.gates (List.ofFn x)).getD (n+j) false = _
  rw [h]
  unfold evalOne
  rw [← hg]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [getD_take', if_pos (ao.2.1 j hj i hi)]
  rfl

private theorem input {n : ℕ} (C : Circuit) (x : Fin n → Bool) (a : Fin n) : wval C x a.val = x a := by
  obtain ⟨r,hr⟩ := fw_prefix evalOne C.gates (List.ofFn x)
  change (fw evalOne C.gates (List.ofFn x)).getD a.val false = _
  rw [hr,getD_append_left' _ _ _ _ (by simpa using a.isLt)]
  simp [List.getD_eq_getElem?_getD,a.isLt]

open PEqualNP.TopForm PEqualNP.BlindGate PEqualNP.HeptadCover

private lemma read_old (D : Circuit) (G : List Gate) (o : ℕ) (x : Fin 26 → Bool) (i : ℕ)
    (hi : i < 26 + D.size) :
    wireValue ⟨D.gates ++ G,o⟩ 26 x i = wireValue D 26 x i := by
  change (fw evalOne (D.gates ++ G) (List.ofFn x)).getD i false = _
  rw [fw_append]
  obtain ⟨t,e⟩ := fw_prefix evalOne G (fw evalOne D.gates (List.ofFn x))
  rw [e,getD_append_left' _ _ _ _ (by simpa [fw_length,Circuit.size] using hi)]
  rfl

private lemma extend (D : Circuit) (G : List Gate) (o : ℕ) (base : IsAO2 26 D)
    (ops : ∀ g ∈ G, g.op = .and ∨ g.op = .or)
    (size : ∀ g ∈ G, g.inputs.length = 2)
    (back : ∀ (j : ℕ) (hj : j < G.length), ∀ i ∈ G[j].inputs, i < 26+D.size+j) :
    IsAO2 26 ⟨D.gates ++ G,o⟩ := by
  refine ⟨?_,?_,?_⟩
  · intro g hg
    exact (List.mem_append.mp hg).elim (base.1 g) (ops g)
  · intro j hj i hi
    have jgood : j < (D.gates ++ G).length := hj
    rw [show gateAt ⟨D.gates ++ G,o⟩ j = (D.gates ++ G)[j] from by
      change (D.gates ++ G).getD j _ = _
      rw [List.getD_eq_getElem?_getD,getElem?_pos (D.gates ++ G) j jgood,Option.getD_some]] at hi
    by_cases before : j < D.gates.length
    · rw [List.getElem_append_left before] at hi
      apply base.2.1 j before i
      simpa [gateAt,List.getD_eq_getElem?_getD,before] using hi
    · rw [List.getElem_append_right (by omega : D.gates.length ≤ j)] at hi
      have h := back (j-D.gates.length) (by simp at hj; omega) i hi
      simp only [Circuit.size] at h
      omega
  · intro g hg
    exact (List.mem_append.mp hg).elim (base.2.2 g) (size g)

private lemma read_gate (D : Circuit) (G : List Gate) (o j a b : ℕ) (op : GateOp)
    (legal : IsAO2 26 ⟨D.gates ++ G,o⟩) (hj : j < G.length) (e : G[j] = ⟨op,[a,b]⟩)
    (x : Fin 26 → Bool) :
    wireValue ⟨D.gates ++ G,o⟩ 26 x (26+D.size+j) =
      op.eval [wireValue ⟨D.gates ++ G,o⟩ 26 x a,wireValue ⟨D.gates ++ G,o⟩ 26 x b] := by
  let C : Circuit := ⟨D.gates ++ G,o⟩
  have hi : D.size+j < C.gates.length := by simp [C,Circuit.size]; omega
  have hg : gateAt C (D.size+j) = ⟨op,[a,b]⟩ := by
    rw [show gateAt C (D.size+j) = C.gates[D.size+j] from by
      simp [gateAt,List.getD_eq_getElem?_getD,hi]]
    change (D.gates ++ G)[D.size+j] = _
    rw [List.getElem_append_right (show D.gates.length ≤ D.size+j from Nat.le_add_right ..)]
    simpa only [Circuit.size,Nat.add_sub_cancel_left] using e
  have h := gate_eq legal x (D.size+j) hi
  rw [hg] at h
  simpa only [PEqualNP.BlindGate.wireValue,wval,Nat.add_assoc,List.map_cons,List.map_nil] using h


abbrev I := Fin 13
abbrev V := Fin 26
def Main (x : V → Bool) := ∃ p l : I, p ∉ singerLines3 0 ∧ l ≠ 0 ∧ p ∈ singerLines3 l ∧
    x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true
def Port (p : I) (x : V → Bool) := ∃ l : I, l ≠ 0 ∧ p ∈ singerLines3 l ∧ x (Fin.natAdd 13 l)=true
def Full (x : V → Bool) := ∃ p l : I, l ≠ 0 ∧ p ∈ singerLines3 l ∧
    x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true
instance (p : I) (x : V → Bool) : Decidable (Port p x) := by unfold Port;infer_instance
instance (x : V → Bool) : Decidable (Full x) := by unfold Full;infer_instance
instance (x : V → Bool) : Decidable (Main x) := by unfold Main;infer_instance
def Outputs (D : Circuit) (d : I → ℕ) := ∀ x : V → Bool,
    (D.eval (List.ofFn x)=true ↔ Main x) ∧ ∀ p ∈ singerLines3 0, (wireValue D 26 x (d p)=true ↔ Port p x)
def Bounds (D : Circuit) (d : I → ℕ) := D.output<26+D.size ∧
    ∀ p ∈ singerLines3 0, d p<26+D.size ∧ d p ≠ p.val

def whole (x: V → Bool) := ∃ p l:I, p∈singerLines3 l ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true
def term (D:Circuit) (d:I→ℕ) (p:I) (x:V→Bool) :=
  x (Fin.castAdd 13 p) && (wireValue D 26 x (d p) || x (Fin.natAdd 13 (0:I)))
theorem apart {D : Circuit} {d : I→ℕ} (o : Outputs D d) (x : V→Bool) :
    whole x ↔ D.eval (List.ofFn x)=true ∨ ∃ p∈singerLines3 0,term D d p x=true := by
  obtain ⟨main,ports⟩ := o x
  rw [main]
  constructor
  · rintro ⟨p,l,hi,hp,hl⟩
    by_cases b:p∈singerLines3 0
    · refine Or.inr ⟨p,b,Bool.and_eq_true_iff.mpr ⟨hp,?_⟩⟩
      by_cases z:l=0
      · subst l
        simp only [hl,Bool.or_true]
      · have ht := (ports p b).mpr ⟨l,z,hi,hl⟩
        simp [ht]
    · have hl0:l≠0:=fun h=>b (h ▸ hi)
      exact Or.inl ⟨p,l,b,hl0,hi,hp,hl⟩
  · rintro (⟨p,l,_,_,hi,hp,hl⟩|⟨p,b,h⟩)
    · exact ⟨p,l,hi,hp,hl⟩
    · obtain ⟨hp,hh⟩:=Bool.and_eq_true_iff.mp h
      rcases (show wireValue D 26 x (d p)=true ∨ x (Fin.natAdd 13 (0:I))=true by simpa using hh) with e|e
      · obtain ⟨l,_,hi,hl⟩:=(ports p b).mp e
        exact ⟨p,l,hi,hp,hl⟩
      · exact ⟨p,0,b,hp,e⟩
def extG (D:Circuit) (d:I→ℕ) : List Gate :=
  let k:=26+D.size
  [⟨.or,[d 0,13]⟩, ⟨.or,[d 1,13]⟩, ⟨.or,[d 3,13]⟩, ⟨.or,[d 9,13]⟩, ⟨.and,[0,k+0]⟩, ⟨.and,[1,k+1]⟩, ⟨.and,[3,k+2]⟩, ⟨.and,[9,k+3]⟩, ⟨.or,[k+4,k+5]⟩, ⟨.or,[k+6,k+7]⟩, ⟨.or,[k+8,k+9]⟩, ⟨.or,[D.output,k+10]⟩]

theorem closeFull (D:Circuit) (d:I→ℕ) (ao:IsAO2 26 D) (bounds:Bounds D d) (out:Outputs D d) :
    ∃ C:Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size=D.size+12 ∧
    ∀ x:V→Bool, C.eval (List.ofFn x)=true ↔ whole x := by
  let G:=extG D d
  let k:=26+D.size
  let C:Circuit:=⟨D.gates++G,k+11⟩
  obtain ⟨db,ib⟩:=bounds
  have hl:G.length=12:=rfl
  have d0 := (ib 0 (by decide)).1
  have d1 := (ib 1 (by decide)).1
  have d3 := (ib 3 (by decide)).1
  have d9 := (ib 9 (by decide)).1
  have leg : IsAO2 26 C := by
    apply extend D G _ ao
    · intro g hg
      simp only [G,extG,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · intro g hg
      simp only [G,extG,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · intro j hj
      have hh:j<12:=by simpa only [hl] using hj
      interval_cases j <;> simp [G,extG,List.mem_cons] <;> omega
  refine ⟨C,?_,by simp [C,G,extG,Circuit.size],?_⟩
  · intro g hg
    exact ⟨by simpa using leg.1 g hg,(leg.2.2 g hg).le⟩
  intro x
  have old (i:ℕ) (h:i<k) : wireValue C 26 x i=wireValue D 26 x i:=read_old D G _ x i h
  have h13 : wireValue C 26 x 13=x (Fin.natAdd 13 (0:I)):=input C x (Fin.natAdd 13 (0:I))
  have g0 : wireValue C 26 x (k+0) = GateOp.or.eval [wireValue C 26 x (d 0),wireValue C 26 x (13)] := read_gate D G _ 0 (d 0) (13) .or leg (by rw [hl];decide) rfl x
  have g1 : wireValue C 26 x (k+1) = GateOp.or.eval [wireValue C 26 x (d 1),wireValue C 26 x (13)] := read_gate D G _ 1 (d 1) (13) .or leg (by rw [hl];decide) rfl x
  have g2 : wireValue C 26 x (k+2) = GateOp.or.eval [wireValue C 26 x (d 3),wireValue C 26 x (13)] := read_gate D G _ 2 (d 3) (13) .or leg (by rw [hl];decide) rfl x
  have g3 : wireValue C 26 x (k+3) = GateOp.or.eval [wireValue C 26 x (d 9),wireValue C 26 x (13)] := read_gate D G _ 3 (d 9) (13) .or leg (by rw [hl];decide) rfl x
  have g4 : wireValue C 26 x (k+4) = GateOp.and.eval [wireValue C 26 x (0),wireValue C 26 x (k+0)] := read_gate D G _ 4 (0) (k+0) .and leg (by rw [hl];decide) rfl x
  have g5 : wireValue C 26 x (k+5) = GateOp.and.eval [wireValue C 26 x (1),wireValue C 26 x (k+1)] := read_gate D G _ 5 (1) (k+1) .and leg (by rw [hl];decide) rfl x
  have g6 : wireValue C 26 x (k+6) = GateOp.and.eval [wireValue C 26 x (3),wireValue C 26 x (k+2)] := read_gate D G _ 6 (3) (k+2) .and leg (by rw [hl];decide) rfl x
  have g7 : wireValue C 26 x (k+7) = GateOp.and.eval [wireValue C 26 x (9),wireValue C 26 x (k+3)] := read_gate D G _ 7 (9) (k+3) .and leg (by rw [hl];decide) rfl x
  have g8 : wireValue C 26 x (k+8) = GateOp.or.eval [wireValue C 26 x (k+4),wireValue C 26 x (k+5)] := read_gate D G _ 8 (k+4) (k+5) .or leg (by rw [hl];decide) rfl x
  have g9 : wireValue C 26 x (k+9) = GateOp.or.eval [wireValue C 26 x (k+6),wireValue C 26 x (k+7)] := read_gate D G _ 9 (k+6) (k+7) .or leg (by rw [hl];decide) rfl x
  have g10 : wireValue C 26 x (k+10) = GateOp.or.eval [wireValue C 26 x (k+8),wireValue C 26 x (k+9)] := read_gate D G _ 10 (k+8) (k+9) .or leg (by rw [hl];decide) rfl x
  have g11 : wireValue C 26 x (k+11) = GateOp.or.eval [wireValue C 26 x (D.output),wireValue C 26 x (k+10)] := read_gate D G _ 11 (D.output) (k+10) .or leg (by rw [hl];decide) rfl x
  have pp0 : wireValue C 26 x 0=x (Fin.castAdd 13 (0:I)):=input C x (Fin.castAdd 13 (0:I))
  have e0 : wireValue C 26 x (k+4)=term D d 0 x:=by
    rw [g4,g0,old _ d0,pp0,h13]
    simp [term,GateOp.eval]
  have pp1 : wireValue C 26 x 1=x (Fin.castAdd 13 (1:I)):=input C x (Fin.castAdd 13 (1:I))
  have e1 : wireValue C 26 x (k+5)=term D d 1 x:=by
    rw [g5,g1,old _ d1,pp1,h13]
    simp [term,GateOp.eval]
  have pp2 : wireValue C 26 x 3=x (Fin.castAdd 13 (3:I)):=input C x (Fin.castAdd 13 (3:I))
  have e2 : wireValue C 26 x (k+6)=term D d 3 x:=by
    rw [g6,g2,old _ d3,pp2,h13]
    simp [term,GateOp.eval]
  have pp3 : wireValue C 26 x 9=x (Fin.castAdd 13 (9:I)):=input C x (Fin.castAdd 13 (9:I))
  have e3 : wireValue C 26 x (k+7)=term D d 9 x:=by
    rw [g7,g3,old _ d9,pp3,h13]
    simp [term,GateOp.eval]
  have oo : wireValue C 26 x D.output=D.eval (List.ofFn x) := old _ db
  change wireValue C 26 x (k+11)=true ↔ _
  rw [apart out x,g11,g10,g9,g8,e3,e2,e1,e0,oo]
  have hp:singerLines3 (0:I)={0,1,3,9}:=by decide
  simp only [GateOp.eval,List.any_cons,List.any_nil,id,Bool.or_false,Bool.or_eq_true,hp,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (h|((h|h)|(h|h)))
    · exact Or.inl h
    · exact Or.inr ⟨0,by simp,h⟩
    · exact Or.inr ⟨1,by simp,h⟩
    · exact Or.inr ⟨3,by simp,h⟩
    · exact Or.inr ⟨9,by simp,h⟩
  · rintro (h|⟨p,(rfl|rfl|rfl|rfl),h⟩) <;> tauto

end PEqualNP.Outside.L_meta_18974.AffineLift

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

open PEqualNP.HeptadCover
private theorem onLine : ∀ p l : Fin 13,p∈singerLines3 l ↔ I p l := by decide +kernel

theorem fromFiftyOne (D:Circuit) (d:Fin 13→ℕ) (ao:PEqualNP.TopForm.IsAO2 26 D)
    (bounds:AffineLift.Bounds D d) (out:AffineLift.Outputs D d) (price:D.size≤51) :
    ∃ C:Circuit, Monotone2 C ∧ C.size≤63 ∧ tested C := by
  obtain ⟨C,hmono,hlen,truth⟩:=AffineLift.closeFull D d ao bounds out
  refine ⟨C,hmono,by omega,fullToTested C ?_⟩
  intro x
  apply Bool.eq_iff_iff.mpr
  change (C.eval (List.ofFn x)=true ↔ decide _=true)
  rw [truth,decide_eq_true_eq]
  simp only [AffineLift.whole,onLine]
end PEqualNP.Outside.L_meta_18974
