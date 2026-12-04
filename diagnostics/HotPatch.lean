import PEqualNP.Defs

namespace PEqualNP.Outside.Cold137018.Switch
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
private def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i Bool.false)]

private lemma foldl_step_len (gs : List Gate) (init : List Bool) :
    (gs.foldl stepWire init).length = init.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
    simp [ih]
    omega

private lemma foldl_step_getD_lt (gs : List Gate) (init : List Bool) (w : ℕ) (hw : w < init.length) :
    (gs.foldl stepWire init).getD w Bool.false = init.getD w Bool.false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
    have hlen : w < (gs.foldl stepWire init).length := by rw [foldl_step_len]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
    exact ih

private lemma wires_eq_foldl (C : Circuit) (inp : List Bool) :
    C.wires inp = C.gates.foldl stepWire inp := rfl

private lemma wires_len (C : Circuit) (inp : List Bool) :
    (C.wires inp).length = inp.length + C.gates.length :=
  foldl_step_len C.gates inp

private lemma wires_getD_input (C : Circuit) (inp : List Bool) (w : ℕ) (hw : w < inp.length) :
    (C.wires inp).getD w Bool.false = inp.getD w Bool.false :=
  foldl_step_getD_lt C.gates inp w hw

private lemma wires_getD_gate (C : Circuit) (inp : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires inp).getD (inp.length + j) Bool.false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i =>
        ((C.gates.take j).foldl stepWire inp).getD i Bool.false) := by
  have hsplit : C.gates = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by
    calc C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
      _ = C.gates.take j ++ (C.gates[j] :: C.gates.drop (j + 1)) := by rw [List.drop_eq_getElem_cons hj]
      _ = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by simp
  rw [wires_eq_foldl]
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  set pref := (C.gates.take j).foldl stepWire inp
  have hplen : pref.length = inp.length + j := by
    simp only [pref, foldl_step_len, List.length_take]
    omega
  have hlt : inp.length + j < (stepWire pref C.gates[j]).length := by
    simp only [stepWire, List.length_append, List.length_singleton, hplen]; omega
  rw [foldl_step_getD_lt _ _ _ hlt]
  simp only [stepWire, List.getD_eq_getElem?_getD]
  rw [← hplen, List.getElem?_append_right (le_refl _)]
  simp

private lemma wires_getD_take_eq (C : Circuit) (inp : List Bool) (j i : ℕ)
    (hj : j ≤ C.gates.length) (hi : i < inp.length + j) :
    ((C.gates.take j).foldl stepWire inp).getD i Bool.false =
      (C.wires inp).getD i Bool.false := by
  have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
  rw [wires_eq_foldl]
  conv_rhs => rw [hsplit]
  rw [List.foldl_append]
  have hplen : ((C.gates.take j).foldl stepWire inp).length = inp.length + j := by
    rw [foldl_step_len, List.length_take]; omega
  exact (foldl_step_getD_lt (C.gates.drop j) ((C.gates.take j).foldl stepWire inp) i (by omega)).symm

private lemma wires_getD_gate_full (C : Circuit) (inp : List Bool) (j : ℕ) (hj : j < C.gates.length)
    (hrb : ∀ i ∈ (C.gates[j]).inputs, i < inp.length + j) :
    (C.wires inp).getD (inp.length + j) Bool.false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i => (C.wires inp).getD i Bool.false) := by
  rw [wires_getD_gate C inp j hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact wires_getD_take_eq C inp j i (le_of_lt hj) (hrb i hi)

private lemma wires_getD_ge (C : Circuit) (inp : List Bool) (w : ℕ)
    (hw : inp.length + C.gates.length ≤ w) :
    (C.wires inp).getD w Bool.false = Bool.false := by
  rw [List.getD_eq_getElem?_getD]
  have hlen : (C.wires inp).length ≤ w := by rw [wires_len]; exact hw
  rw [List.getElem?_eq_none hlen]
  rfl

abbrev V := Fin 10
abbrev X := V → Bool
def inp (x : X) := List.ofFn x ++ [true,false]
def wire (C : Circuit) (i : ℕ) (x : X) := (C.wires (inp x)).getD i false
def ors (C : Circuit) : Finset ℕ := ((Finset.range C.size).filter fun j =>
  (gateAt C j).op.eval [false,true]).image (12 + ·)
def ands (C : Circuit) : Finset ℕ := ((Finset.range C.size).filter fun j =>
  ¬(gateAt C j).op.eval [false,true]=true).image (12 + ·)
def Shape (W : ℕ → X → Bool) (O A : Finset ℕ) := ∀ w,
  (∃ b : Bool, ∀ x, W w x = b) ∨ (∃ i : V, ∀ x, W w x = x i) ∨
  ∃ a < w, ∃ b < w, (w ∈ A ∧ ∀ x, W w x = (W a x && W b x)) ∨
    w ∈ O ∧ ∀ x, W w x = (W a x || W b x)

private theorem inplen (x : X) : (inp x).length = 12 := by simp [inp]
private theorem base (C : Circuit) (w : ℕ) (hw : w < 12) (x : X) :
    wire C w x = (inp x).getD w false := wires_getD_input _ _ _ (by rw [inplen]; exact hw)
private theorem at26 (C : Circuit) (x : X) : wire C 10 x = true := by
  rw [base C 10 (by decide)]
  simp [inp, List.getD_eq_getElem?_getD]
private theorem at27 (C : Circuit) (x : X) : wire C 11 x = false := by
  rw [base C 11 (by decide)]
  simp [inp, List.getD_eq_getElem?_getD]
theorem shape (C : Circuit) (hm : Monotone2 C) : Shape (wire C) (ors C) (ands C) := by
  intro w
  by_cases hw : w < 10
  · refine Or.inr (Or.inl ⟨⟨w,hw⟩, fun x => ?_⟩)
    rw [base C w (by omega)]
    unfold inp
    rw [List.getD_append _ _ _ _ (by simpa using hw),
      List.getD_eq_getElem _ _ (by simpa using hw)]
    simp only [List.getElem_ofFn]
  by_cases hbase : w < 12
  · rcases (show w = 10 ∨ w = 11 by omega) with rfl | rfl
    · exact Or.inl ⟨_, at26 C⟩
    · exact Or.inl ⟨_, at27 C⟩
  by_cases htop : w < 12 + C.gates.length
  · right; right
    let j := w - 12
    have hj : j < C.gates.length := by dsimp [j]; omega
    have eqw : w = 12 + j := by dsimp [j]; omega
    let g := C.gates[j]
    obtain ⟨hg,hlen⟩ := hm g (List.getElem_mem hj)
    change g.op = GateOp.and ∨ g.op = GateOp.or at hg
    let idx := fun k : ℕ => if k < w then k else 11
    have idxlt (k : ℕ) : idx k < w := by dsimp [idx]; split <;> omega
    have get (x : X) (k : ℕ) :
        ((C.gates.take j).foldl stepWire (inp x)).getD k false = wire C (idx k) x := by
      by_cases h : k < w
      · simp only [idx, ite_eq_left h, wire]
        exact wires_getD_take_eq C (inp x) j k (by omega) (by rw [inplen]; omega)
      · simp only [idx, ite_eq_right h, at27]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
        · rfl
        · rw [foldl_step_len, inplen, List.length_take, Nat.min_eq_left (by omega)]
          omega
    have eval (x : X) : wire C w x = g.op.eval (g.inputs.map fun k => wire C (idx k) x) := by
      have hh := wires_getD_gate C (inp x) j hj
      rw [inplen, ← eqw] at hh
      rw [wire, hh]
      congr 1
      exact List.map_congr_left fun k _ => get x k
    have memO (op : g.op = GateOp.or) : w ∈ ors C := by
      apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩,eqw.symm⟩
      have hgat : gateAt C j = g := by simp [gateAt,g,List.getD_eq_getElem?_getD,hj]
      simp [hgat,op,GateOp.eval]
    have memA (op : g.op = GateOp.and) : w ∈ ands C := by
      apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩,eqw.symm⟩
      have hgat : gateAt C j = g := by simp [gateAt,g,List.getD_eq_getElem?_getD,hj]
      simp [hgat,op,GateOp.eval]
    match hin : g.inputs with
    | [] =>
      rcases hg with op | op
      · exact ⟨10,by omega,10,by omega, Or.inl ⟨memA op,fun x => by simp [eval x, hin, op, GateOp.eval, at26]⟩⟩
      · exact ⟨11,by omega,11,by omega, Or.inr ⟨memO op,fun x => by simp [eval x, hin, op, GateOp.eval, at27]⟩⟩
    | [a] =>
      refine ⟨idx a, idxlt _, idx a, idxlt _, ?_⟩
      rcases hg with op | op
      · exact Or.inl ⟨memA op,fun x => by simp [eval x, hin,op,GateOp.eval]⟩
      · exact Or.inr ⟨memO op, fun x => by simp [eval x,hin,op,GateOp.eval]⟩
    | [a,b] =>
      refine ⟨idx a, idxlt _, idx b, idxlt _, ?_⟩
      rcases hg with op | op
      · exact Or.inl ⟨memA op,fun x => by simp [eval x,hin,op,GateOp.eval]⟩
      · exact Or.inr ⟨memO op,fun x => by simp [eval x,hin,op,GateOp.eval]⟩
    | _ :: _ :: _ :: _ => simp [hin] at hlen
  · exact Or.inl ⟨false, fun x => wires_getD_ge C (inp x) w (by rw [inplen]; omega)⟩



end PEqualNP.Outside.Cold137018.Switch
namespace PEqualNP.Outside.Cold137018.Balanced
abbrev W := Fin 10
abbrev E := Fin 14
abbrev X := W → Bool
def lv (e : E) : W := (![0,0,1,1,2,2,3,3,4,5,6,7,7,8] : Fin 14 → Fin 10) e
def rv (e : E) : W := (![4,5,4,7,5,8,6,9,6,8,9,8,9,9] : Fin 14 → Fin 10) e
def ep (e : E) : X := fun v => decide (v = lv e ∨ v = rv e)
abbrev Bad := Fin 30
def dm (m : Bad) : X := fun v => ([5,9,65,129,257,513,6,10,34,66,258,514,12,20,68,132,516,24,40,136,264,48,144,272,528,96,160,544,192,320] : List Nat)[m.val]!.testBit v.val
end PEqualNP.Outside.Cold137018.Balanced
namespace PEqualNP.Outside.Cold137018.ColdIncrement
abbrev Pin := Fin 11
abbrev Flag := Fin 14
def positive : Array Nat := #[1041,1057,1042,1154,1060,1284,1096,1544,1104,1312,1600,1408,1664,1792]
def negative : Array Nat := #[1029,1033,1089,1153,1281,1537,1030,1034,1058,1090,1282,1538,1036,1044,1092,1156,1540,1048,1064,1160,1288,1072,1168,1296,1552,1120,1184,1568,1216,1344]
def compat : Array Nat := #[50,145,288,576,67,261,536,770,676,456,0]
def on {n : Nat} (a : Array Nat) (k : Fin n) (i : Pin) : Prop := a[k.val]!.testBit i.val=true
instance {n : Nat} (a : Array Nat) (k : Fin n) (i : Pin) : Decidable (on a k i) := by unfold on; infer_instance
def rel (i j : Pin) : Prop := compat[i.val]!.testBit j.val=true
instance (i j : Pin) : Decidable (rel i j) := by unfold rel; infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem table : ∀ i j : Pin, rel i j ↔ ∀ m : Balanced.Bad, ¬(on negative m i ∧ on negative m j) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem common : ∀ a b : Pin, a ≠ b → ((Finset.univ : Finset Pin).filter fun c => rel a c ∧ rel b c).card ≤ 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem degree : ∀ a b : Pin, rel a b →
  ((Finset.univ : Finset Flag).filter fun e => on positive e a).card ≤ 4 ∧
  ((Finset.univ : Finset Flag).filter fun e => on positive e b).card ≤ 4 := by decide +kernel

theorem increment (F : Finset Flag) (A B : Finset Pin)
    (fresh : ∀ e∈F, ∃ a∈A, ∃ b∈B, on positive e a ∧ on positive e b)
    (cold : ∀ m : Balanced.Bad, ∀ a∈A, ∀ b∈B, ¬(on negative m a ∧ on negative m b)) : F.card ≤ 4 := by
  classical
  by_cases empty : F = ∅
  · simp [empty]
  obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨a,ha,b,hb,_,_⟩ := fresh e he
  have complete : ∀ i∈A, ∀ j∈B, rel i j := fun i hi j hj => (table i j).mpr (fun m => cold m i hi j hj)
  obtain ⟨da,db⟩ := degree a b (complete a ha b hb)
  by_cases alt : ∃ c∈A, c ≠ a
  · obtain ⟨c,hc,ca⟩ := alt
    have allB : B ⊆ (Finset.univ.filter fun k : Pin => rel c k ∧ rel a k) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,complete c hc k hk,complete a ha k hk⟩
    have capB : B.card ≤ 1 := (Finset.card_le_card allB).trans (common c a ca)
    apply le_trans (Finset.card_le_card (t := (Finset.univ : Finset Flag).filter (fun k => on positive k b)) ?_) db
    intro j hj
    obtain ⟨i,hi,k,hk,_,v⟩ := fresh j hj
    have eq : k = b := (Finset.card_le_one.mp capB) _ hk _ hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ v⟩
  · apply le_trans (Finset.card_le_card (t := (Finset.univ : Finset Flag).filter (fun k => on positive k a)) ?_) da
    intro j hj
    obtain ⟨i,hi,k,hk,v,_⟩ := fresh j hj
    have eq : i = a := by by_contra h; exact alt ⟨i,hi,h⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ v⟩
end PEqualNP.Outside.Cold137018.ColdIncrement
namespace PEqualNP.Outside.Cold137018.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def pad (q : Fin 10) : Pin := ⟨q.val, by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem posPin : ∀ e : Flag, ∀ q : Fin 10, on positive e (pad q) ↔ Balanced.ep e q = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem negPin : ∀ e : Balanced.Bad, ∀ q : Fin 10, on negative e (pad q) ↔ Balanced.dm e q = true := by decide +kernel
theorem posConst : ∀ e : Flag, on positive e 10 := by decide +kernel
set_option maxHeartbeats 0 in
theorem seen : ∀ q : Fin 10, ∃ m : Balanced.Bad, Balanced.dm m q = true := by decide +kernel

end PEqualNP.Outside.Cold137018.ColdIncrement
namespace PEqualNP.Outside.Cold137018.ColdIncrement
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem compatiblePins : ∀ i j : Pin, rel i j → rel j i ∧ i.val < 10 ∧ j.val < 10 ∧ i ≠ j := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem endpoints : ∀ e : Flag, ∀ i j : Pin, rel i j → on positive e i → on positive e j →
    (i = pad (Balanced.lv e) ∧ j = pad (Balanced.rv e)) ∨
    (j = pad (Balanced.lv e) ∧ i = pad (Balanced.rv e)) := by decide +kernel

theorem sides (F : Finset Flag) (nonempty : F.Nonempty) (S T : Finset Pin)
    (fresh : ∀ e∈F, ∃ a∈S, ∃ b∈T, on positive e a ∧ on positive e b)
    (cold : ∀ m : Balanced.Bad, ∀ a∈S, ∀ b∈T, ¬(on negative m a ∧ on negative m b)) :
    ∃ c : Pin, ∃ P : Finset Pin, c.val < 10 ∧
      ((S = {c} ∧ T = P) ∨ (T = {c} ∧ S = P)) ∧
      (∀ j∈P, rel c j) ∧
      (∀ e∈F, ∃ j∈P, (c = pad (Balanced.lv e) ∧ j = pad (Balanced.rv e)) ∨
                      (j = pad (Balanced.lv e) ∧ c = pad (Balanced.rv e))) := by
  classical
  obtain ⟨e,he⟩ := nonempty
  obtain ⟨a,ha,b,hb,_,_⟩ := fresh e he
  have complete : ∀ i∈S, ∀ j∈T, rel i j := fun i hi j hj => (table i j).mpr (fun m => cold m i hi j hj)
  have ab := compatiblePins a b (complete a ha b hb)
  by_cases alt : ∃ q∈S, q ≠ a
  · obtain ⟨q,hq,qa⟩ := alt
    have allT : T ⊆ (Finset.univ.filter fun k : Pin => rel q k ∧ rel a k) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,complete q hq k hk,complete a ha k hk⟩
    have capT : T.card ≤ 1 := (Finset.card_le_card allT).trans (common q a qa)
    have uniq : ∀ j∈T, j=b := fun j hj => (Finset.card_le_one.mp capT) j hj b hb
    have single : T = {b} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨uniq j,fun h => h.symm ▸ hb⟩
    refine ⟨b,S,ab.2.2.1,Or.inr ⟨single,rfl⟩,?_,?_⟩
    · exact fun j hj => (compatiblePins j b (complete j hj b hb)).1
    · intro f hf
      obtain ⟨j,hj,t,ht,onJ,onT⟩ := fresh f hf
      have tb := uniq t ht
      subst t
      exact ⟨j,hj,endpoints f b j (compatiblePins j b (complete j hj b hb)).1 onT onJ⟩
  · have uniq : ∀ j∈S, j=a := by
      intro j hj
      by_contra h
      exact alt ⟨j,hj,h⟩
    have single : S = {a} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨uniq j, fun h => h.symm ▸ ha⟩
    refine ⟨a,T,ab.2.1,Or.inl ⟨single,rfl⟩,complete a ha,?_⟩
    intro f hf
    obtain ⟨s,hs,j,hj,onS,onJ⟩ := fresh f hf
    have sa := uniq s hs
    subst s
    exact ⟨j,hj,endpoints f a j (complete a ha j hj) onS onJ⟩
end PEqualNP.Outside.Cold137018.ColdIncrement
namespace PEqualNP.Outside.Cold137018.Switch
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
inductive Lane (w : ℕ) where
  | fixed (b : Bool)
  | input (q : Fin 10)
  | meet (a b : ℕ) (ha : a<w) (hb : b<w)
  | join (a b : ℕ) (ha : a<w) (hb : b<w)

def earlier (w i : ℕ) := if i < w then i else 11
private theorem earlier_lt (w i : ℕ) (hw : 12 ≤ w) : earlier w i < w := by
  unfold earlier
  split <;> omega
def gateLane (w : ℕ) (hw : 12 ≤ w) (g : Gate) : Lane w :=
  let build (a b : ℕ) := if g.op.eval [false,true] then
    Lane.join (earlier w a) (earlier w b) (earlier_lt _ _ hw) (earlier_lt _ _ hw)
  else Lane.meet (earlier w a) (earlier w b) (earlier_lt _ _ hw) (earlier_lt _ _ hw)
  match g.inputs with
  | [] => if g.op.eval [false,true] then build 11 11 else build 10 10
  | [a] => build a a
  | a :: b :: _ => build a b

def lane (C : Circuit) (w : ℕ) : Lane w :=
  if raw : w < 10 then .input ⟨w,raw⟩
  else if head : w < 12 then .fixed (decide (w=10))
  else if valid : w-12 < C.gates.length then gateLane w (by omega) C.gates[w-12]
  else .fixed false

def Legal (C : Circuit) (w : ℕ) : Lane w → Prop
  | .fixed b => ∀ x, wire C w x = b
  | .input q => ∀ x, wire C w x = x q
  | .meet a b _ _ => w ∈ ands C ∧ ∀ x, wire C w x = (wire C a x && wire C b x)
  | .join a b _ _ => w ∈ ors C ∧ ∀ x, wire C w x = (wire C a x || wire C b x)
theorem lane_legal (C : Circuit) (hm : Monotone2 C) (w : ℕ) : Legal C w (lane C w) := by
  by_cases hw : w < 10
  · simp only [lane,dif_pos hw,Legal]
    intro x
    rw [base C w (by omega)]
    unfold inp
    rw [List.getD_append _ _ _ _ (by simpa using hw),
      List.getD_eq_getElem _ _ (by simpa using hw)]
    simp only [List.getElem_ofFn]
  by_cases hbase : w < 12
  · rcases (show w = 10 ∨ w = 11 by omega) with rfl|rfl
    · simpa [lane,Legal] using at26 C
    · simpa [lane,Legal] using at27 C
  have h28 : 12 ≤ w := by omega
  by_cases htop : w < 12+C.gates.length
  · let j := w-12
    have hj : j < C.gates.length := by dsimp [j]; omega
    have eqw : w = 12+j := by dsimp [j]; omega
    let g := C.gates[j]
    have valid : w-12 < C.gates.length := hj
    have ident : lane C w = gateLane w h28 g := by simp [lane,hw,hbase,valid,g,j]
    rw [ident]
    obtain ⟨hg,hlen⟩ := hm g (List.getElem_mem hj)
    change g.op = GateOp.and ∨ g.op = GateOp.or at hg
    have get (x : X) (k : ℕ) :
        ((C.gates.take j).foldl stepWire (inp x)).getD k false = wire C (earlier w k) x := by
      by_cases h : k < w
      · simp only [earlier, ite_eq_left h, wire]
        exact wires_getD_take_eq C (inp x) j k (by omega) (by rw [inplen]; omega)
      · simp only [earlier, ite_eq_right h, at27]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
        · rfl
        · rw [foldl_step_len, inplen, List.length_take, Nat.min_eq_left (by omega)]
          omega
    have eval (x : X) : wire C w x = g.op.eval (g.inputs.map fun k => wire C (earlier w k) x) := by
      have hh := wires_getD_gate C (inp x) j hj
      rw [inplen, ← eqw] at hh
      rw [wire, hh]
      congr 1
      exact List.map_congr_left fun k _ => get x k
    have memO (op : g.op = GateOp.or) : w ∈ ors C := by
      apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩,eqw.symm⟩
      have hgat : gateAt C j = g := by simp [gateAt,g,List.getD_eq_getElem?_getD,hj]
      simp [hgat,op,GateOp.eval]
    have memA (op : g.op = GateOp.and) : w ∈ ands C := by
      apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩,eqw.symm⟩
      have hgat : gateAt C j = g := by simp [gateAt,g,List.getD_eq_getElem?_getD,hj]
      simp [hgat,op,GateOp.eval]
    match hin : g.inputs with
    | [] =>
      rcases hg with op|op
      · have d : earlier w 10 = 10 := by simp [earlier,show 10<w by omega]
        simpa [gateLane,hin,op,GateOp.eval,Legal,d] using
            (show w∈ands C ∧ ∀ x, wire C w x = (wire C 10 x && wire C 10 x) from
              ⟨memA op,fun x => by simp [eval x,hin,op,GateOp.eval,at26]⟩)
      · have d : earlier w 11 = 11 := by simp [earlier,show 11<w by omega]
        simpa [gateLane,hin,op,GateOp.eval,Legal,d] using
          (show w∈ors C ∧ ∀ x, wire C w x = (wire C 11 x || wire C 11 x) from
            ⟨memO op,fun x => by simp [eval x,hin,op,GateOp.eval,at27]⟩)
    | [a] =>
      rcases hg with op|op
      · simpa [gateLane,hin,op,GateOp.eval,Legal] using
          (show w∈ands C ∧ ∀ x, wire C w x = (wire C (earlier w a) x && wire C (earlier w a) x) from
            ⟨memA op,fun x => by simp [eval x,hin,op,GateOp.eval]⟩)
      · simpa [gateLane,hin,op,GateOp.eval,Legal] using
          (show w∈ors C ∧ ∀ x, wire C w x = (wire C (earlier w a) x || wire C (earlier w a) x) from
            ⟨memO op,fun x => by simp [eval x,hin,op,GateOp.eval]⟩)
    | [a,b] =>
      rcases hg with op|op
      · simpa [gateLane,hin,op,GateOp.eval,Legal] using
          (show w∈ands C ∧ ∀ x, wire C w x = (wire C (earlier w a) x && wire C (earlier w b) x) from
            ⟨memA op,fun x => by simp [eval x,hin,op,GateOp.eval]⟩)
      · simpa [gateLane,hin,op,GateOp.eval,Legal] using
          (show w∈ors C ∧ ∀ x, wire C w x = (wire C (earlier w a) x || wire C (earlier w b) x) from
            ⟨memO op,fun x => by simp [eval x,hin,op,GateOp.eval]⟩)
    | _ :: _ :: _ :: _ => simp [hin] at hlen
  · have hj : ¬ w - 12 < C.gates.length := by omega
    simp only [lane,dif_neg hw,dif_neg hbase,dif_neg hj,Legal]
    exact fun x => wires_getD_ge C (inp x) w (by rw [inplen]; omega)
end PEqualNP.Outside.Cold137018.Switch
namespace PEqualNP.Outside.Cold137018.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def raw (C : Circuit) (w : ℕ) : Finset Pin :=
  match Switch.lane C w with
  | .fixed b => if b then {10} else ∅
  | .input q => {pad q}
  | .meet .. => ∅
  | .join a b _ _ => raw C a ∪ raw C b
termination_by w

theorem raw_sufficient (C : Circuit) (hm : Monotone2 C) :
    ∀ w, ∀ m : Balanced.Bad, ∀ j ∈ raw C w, on negative m j → Switch.wire C w (Balanced.dm m) = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    have eqn := Switch.lane_legal C hm w
    rw [raw]
    cases h : Switch.lane C w with
    | fixed v =>
      rw [h] at eqn
      cases v with
      | false => simp
      | true => exact fun m _ _ _ => eqn (Balanced.dm m)
    | input q =>
      rw [h] at eqn
      intro m j hj hit
      obtain rfl := Finset.mem_singleton.mp hj
      exact (eqn _).trans ((negPin m q).mp hit)
    | meet a b ha hb => simp
    | join a b ha hb =>
      rw [h] at eqn
      intro m j hj hit
      rw [eqn.2,Bool.or_eq_true]
      rcases Finset.mem_union.mp hj with left|right
      · exact Or.inl (ih a ha m j left hit)
      · exact Or.inr (ih b hb m j right hit)

theorem raw_necessary (C : Circuit) (hm : Monotone2 C) (k : ℕ) (e : Flag)
    (quiet : ∀ j∈Switch.ands C, j<k → Switch.wire C j (Balanced.ep e) = false) :
    ∀ w, w<k → Switch.wire C w (Balanced.ep e) = true → ∃ j∈raw C w, on positive e j := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro wk hit
    have eqn := Switch.lane_legal C hm w
    rw [raw]
    cases h : Switch.lane C w with
    | fixed v =>
      rw [h] at eqn
      have hv : v = true := (eqn _).symm.trans hit
      subst v
      exact ⟨10,by simp,posConst e⟩
    | input q =>
      rw [h] at eqn
      exact ⟨pad q,Finset.mem_singleton_self _,(posPin e q).mpr ((eqn _).symm.trans hit)⟩
    | meet a b ha hb =>
      rw [h] at eqn
      rw [quiet w eqn.1 wk] at hit
      contradiction
    | join a b ha hb =>
      rw [h] at eqn
      rw [eqn.2,Bool.or_eq_true] at hit
      rcases hit with left|right
      · obtain ⟨j,hj,t⟩ := ih a ha (lt_trans ha wk) left
        exact ⟨j,Finset.mem_union.mpr (Or.inl hj),t⟩
      · obtain ⟨j,hj,t⟩ := ih b hb (lt_trans hb wk) right
        exact ⟨j,Finset.mem_union.mpr (Or.inr hj),t⟩

theorem productive (C : Circuit) (hm : Monotone2 C) (k : ℕ) (hk : k ∈ Switch.ands C)
    (F : Finset Flag) (nonempty : F.Nonempty)
    (quiet : ∀ j ∈ Switch.ands C, j < k → ∀ e ∈ F, Switch.wire C j (Balanced.ep e) = false)
    (active : ∀ e ∈ F, Switch.wire C k (Balanced.ep e) = true)
    (cold : ∀ m : Balanced.Bad, Switch.wire C k (Balanced.dm m) = false) :
    ∃ a b : ℕ, ∃ ha : a<k, ∃ hb : b<k, Switch.lane C k = .meet a b ha hb ∧
    ∃ c : Pin, ∃ P : Finset Pin, c.val < 10 ∧
      ((raw C a = {c} ∧ raw C b = P) ∨ (raw C b = {c} ∧ raw C a = P)) ∧
      (∀ j∈P, rel c j) ∧
      (∀ e∈F, ∃ j∈P, (c = pad (Balanced.lv e) ∧ j = pad (Balanced.rv e)) ∨
                      (j = pad (Balanced.lv e) ∧ c = pad (Balanced.rv e))) := by
  obtain ⟨e,he⟩ := nonempty
  have eqn := Switch.lane_legal C hm k
  cases h : Switch.lane C k with
  | fixed v =>
    rw [h] at eqn
    have eqv := (eqn (Balanced.ep e)).symm.trans (active e he)
    have diff := (eqn (Balanced.dm 0)).symm.trans (cold 0)
    rw [eqv] at diff
    contradiction
  | input q =>
    rw [h] at eqn
    obtain ⟨m,hit⟩ := seen q
    have off := cold m
    rw [eqn,hit] at off
    contradiction
  | join a b ha hb =>
    rw [h] at eqn
    obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp (show k ∈ _ from hk)
    obtain ⟨l,hl,el⟩ := Finset.mem_image.mp (show k ∈ _ from eqn.1)
    have jl : j = l := Nat.add_left_cancel (ej.trans el.symm)
    subst l
    exact False.elim ((Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2)
  | meet a b ha hb =>
    rw [h] at eqn
    refine ⟨a,b,ha,hb,rfl,?_⟩
    apply sides F ⟨e,he⟩ (raw C a) (raw C b)
    · intro f hf
      have act := active f hf
      rw [eqn.2,Bool.and_eq_true] at act
      have silent := fun j hj lt => quiet j hj lt f hf
      obtain ⟨i,hi,vi⟩ := raw_necessary C hm k f silent a ha act.1
      obtain ⟨j,hj,vj⟩ := raw_necessary C hm k f silent b hb act.2
      exact ⟨i,hi,j,hj,vi,vj⟩
    · intro m i hi j hj both
      have act : Switch.wire C k (Balanced.dm m) = true := by
        rw [eqn.2,Bool.and_eq_true]
        exact ⟨raw_sufficient C hm a m i hi both.1,raw_sufficient C hm b m j hj both.2⟩
      rw [cold m] at act
      contradiction
end PEqualNP.Outside.Cold137018.ColdIncrement
namespace PEqualNP.Outside.Cold137018.Anchor
variable {α : Type} [DecidableEq α]
def Admission (F : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
  (F w).card ≤ 1 ∨ (∃ i<w, F w ⊆ F i) ∨
  (w∈O ∧ ∃ a<w, ∃ b<w, F w ⊆ F a ∪ F b)
theorem thinout (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α) (N : ℕ) :
    ∃ R : Finset α, R.card ≤ (O.filter (·<N)).card ∧ z∉R ∧ ∀ i<N, (F i \ R).card ≤ 1 := by
  classical
  induction N with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨R,hR,hz,prior⟩ := ih
    have sub : O.filter (·<n) ⊆ O.filter (·<n+1) :=
      fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,by have := (Finset.mem_filter.mp hi).2;omega⟩
    have keep (small : (F n \ R).card ≤ 1) :
        ∃ R' : Finset α, R'.card ≤ (O.filter (·<n+1)).card ∧ z∉R' ∧ ∀ i<n+1, (F i \ R').card ≤ 1 :=
      ⟨R,hR.trans (Finset.card_le_card sub),hz,fun i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact prior _ hi
        · exact small⟩
    by_cases tiny : (F n \ R).card ≤ 1
    · exact keep tiny
    obtain h0|⟨a,ha,hs⟩|⟨ho,a,ha,b,hb,hu⟩ := h n
    · exact keep ((Finset.card_le_card Finset.sdiff_subset).trans h0)
    · apply keep
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _))).trans (prior a ha)
    · have all : F n \ R ⊆ (F a \ R) ∪ (F b \ R) := by
        intro i hi
        obtain ⟨good,old⟩ := Finset.mem_sdiff.mp hi
        rcases Finset.mem_union.mp (hu good) with hx|hx
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
      have two : (F n \ R).card ≤ 2 :=
        (Finset.card_le_card all).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (prior a ha) (prior b hb)))
      have ex : ∃ x ∈ F n \ R, x ≠ z := by
        obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge tiny)
        by_cases h : x=z
        · exact ⟨y,hy,fun e => hxy (h.trans e.symm)⟩
        · exact ⟨x,hx,h⟩
      obtain ⟨x,hx,hne⟩ := ex
      have ns : O.filter (·<n+1) = insert n (O.filter (·<n)) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨hi,lt⟩
          by_cases eq : i=n
          · exact Or.inl eq
          · exact Or.inr ⟨hi,by omega⟩
        · rintro (rfl|⟨hi,lt⟩)
          · exact ⟨ho,by omega⟩
          · exact ⟨hi,by omega⟩
      have card : (O.filter (·<n+1)).card = (O.filter (·<n)).card+1 := by rw [ns];simp
      refine ⟨insert x R, (Finset.card_insert_le ..).trans (by omega), by simpa [hz] using Ne.symm hne, ?_⟩
      intro i hi
      have eq : F i \ insert x R = (F i \ R).erase x := by ext u; simp;tauto
      rw [eq]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact (Finset.card_le_card (Finset.erase_subset ..)).trans (prior _ hi)
      · rw [Finset.card_erase_of_mem hx];omega

theorem many (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α)
    (roots : Finset ℕ) (N : ℕ) (before : ∀ i∈roots, i<N) :
    (roots.biUnion F).card ≤ O.card + roots.card := by
  classical
  obtain ⟨R,size,_,tiny⟩:=thinout F O h z N
  have contain : roots.biUnion F ⊆ R ∪ roots.biUnion (fun i=>F i \ R) := by
    intro x hx
    by_cases inR : x∈R
    · exact Finset.mem_union_left _ inR
    · obtain ⟨i,hi,hx⟩:=Finset.mem_biUnion.mp hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_sdiff.mpr ⟨hx,inR⟩⟩)
  have past := size.trans (Finset.card_filter_le ..)
  have sum : (∑i∈roots,(F i \ R).card) ≤ ∑_i∈roots,1 :=
    Finset.sum_le_sum (fun i hi=>tiny i (before i hi))
  have small := (Finset.card_biUnion_le).trans sum
  simp at small
  exact (Finset.card_le_card contain).trans ((Finset.card_union_le ..).trans (Nat.add_le_add past small))

def primitiveGraph (P : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
    (P w).card ≤ 1 ∨ (∃ i < w, P w = P i) ∨
    (w ∈ O ∧ ∃ a < w, ∃ b < w, P w = P a ∪ P b)

def localSupport (P : ℕ → Finset α) (T : Finset α) (w : ℕ) := if P w ⊆ T then P w else ∅
def multi (P : ℕ → Finset α) (O : Finset ℕ) (T : Finset α) :=
  O.filter fun w=>P w ⊆ T ∧ 2≤(P w).card

theorem localRoots (P : ℕ → Finset α) (O : Finset ℕ) (graph : primitiveGraph P O)
    (T : Finset α) (roots : Finset ℕ) (N : ℕ) (z : α) (before : ∀ i∈roots, i<N)
    (inside : ∀ i∈roots, P i ⊆ T) :
    (roots.biUnion P).card ≤ (multi P O T).card + roots.card := by
  classical
  have ok : Admission (localSupport P T) (multi P O T) := by
    intro w
    by_cases here : P w ⊆ T
    · by_cases small : (P w).card≤1
      · exact Or.inl (by simpa [localSupport,here] using small)
      · rcases graph w with base|⟨a,ha,eq⟩|⟨pay,a,ha,b,hb,eq⟩
        · exact False.elim (small base)
        · exact Or.inr (Or.inl ⟨a,ha,by simp [localSupport,eq]⟩)
        · have ap : P a ⊆ T := fun _ h=>here (eq ▸ Finset.mem_union_left _ h)
          have bp : P b ⊆ T := fun _ h=>here (eq ▸ Finset.mem_union_right _ h)
          exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨pay,here,by omega⟩,a,ha,b,hb,
            by simp only [localSupport,if_pos here,if_pos ap,if_pos bp]; rw [eq]⟩)
    · exact Or.inl (by simp [localSupport,here])
  have same : roots.biUnion P = roots.biUnion (localSupport P T) := by
    ext x
    simp only [Finset.mem_biUnion]
    exact exists_congr fun i=> and_congr_right (fun hi=>by simp [localSupport,inside i hi])
  rw [same]
  exact many _ _ ok z roots N before

theorem separate (P : ℕ → Finset α) (O : Finset ℕ) (T U : Finset α)
    (codegree : (T ∩ U).card ≤ 1) : Disjoint (multi P O T) (multi P O U) := by
  rw [Finset.disjoint_left]
  intro w ht hu
  obtain ⟨_,t,k⟩:=Finset.mem_filter.mp ht
  obtain ⟨_,u,_⟩:=Finset.mem_filter.mp hu
  have sub : P w ⊆ T∩U := fun _ h=>Finset.mem_inter.mpr ⟨t h,u h⟩
  have bound:=(Finset.card_le_card sub).trans codegree
  omega
end PEqualNP.Outside.Cold137018.Anchor
namespace PEqualNP.Outside.Cold137018.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch
def simple (s : Finset Pin) : Prop := s.card≤1 ∧ 10∉s
instance (s : Finset Pin) : Decidable (simple s) := by unfold simple; infer_instance

theorem simpleSide (A B : Finset Pin) (comp : ∀ i∈A, ∀ j∈B, rel i j) :
    simple A ∨ simple B := by
  classical
  by_cases ea : A=∅
  · exact Or.inl (by simp [simple,ea])
  by_cases eb : B=∅
  · exact Or.inr (by simp [simple,eb])
  obtain ⟨a,ha⟩:=Finset.nonempty_iff_ne_empty.mpr ea
  obtain ⟨b,hb⟩:=Finset.nonempty_iff_ne_empty.mpr eb
  have na : (10:Pin)∉A := by
    intro ht
    have := (compatiblePins _ _ (comp _ ht _ hb)).2.1
    change 10 < 10 at this
    omega
  have nb : (10:Pin)∉B := by
    intro ht
    have := (compatiblePins _ _ (comp _ ha _ ht)).2.2.1
    change 10 < 10 at this
    omega
  by_cases sm : A.card≤1
  · exact Or.inl ⟨sm,na⟩
  obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp (Nat.lt_of_not_ge sm)
  have both : B ⊆ (Finset.univ.filter fun q : Pin=>rel x q ∧ rel y q) :=
    fun q hq=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,comp _ hx _ hq,comp _ hy _ hq⟩
  exact Or.inr ⟨(Finset.card_le_card both).trans (common _ _ ne),nb⟩

def matched (C : Circuit) (w : ℕ) : Finset Balanced.E :=
  Finset.univ.filter fun e=>wire C w (Balanced.ep e)=true
def chosen (C : Circuit) (w : ℕ) := if simple (raw C w) then matched C w else ∅
def star (c : Fin 10) : Finset Balanced.E := Finset.univ.filter fun e=>Balanced.ep e c=true
def CoverStep {α β : Type} [DecidableEq α] (base : β → Finset α) (F : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
  (∃ c,F w ⊆ base c) ∨ (∃ a<w,F w⊆F a) ∨ (w∈O ∧ ∃ a<w, ∃ b<w,F w⊆F a∪F b)
def Within {α β : Type} [DecidableEq β] (base : β → Finset α) (R : Finset β) (c : β) (S : Finset α) :=
  ∀ e∈S, e∈base c ∨ ∃ d∈R,e∈base d
theorem extractCover {α β : Type} [DecidableEq α] [DecidableEq β]
    (base : β → Finset α) (F : ℕ → Finset α) (O : Finset ℕ) (step : CoverStep base F O)
    (N : ℕ) : ∃ R : Finset β, R.card≤(O.filter (·<N)).card ∧ ∀ i<N, ∃ c, Within base R c (F i) := by
  classical
  induction N with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨R,hr,prev⟩:=ih
    have le : (O.filter (·<n)).card≤(O.filter (·<n+1)).card := Finset.card_le_card (by
      intro i hi
      obtain ⟨mem,lt⟩:=Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨mem,by omega⟩)
    have keep (new : ∃c,Within base R c (F n)) :
        ∃ R' : Finset β, R'.card≤(O.filter (·<n+1)).card ∧ ∀ i<n+1,∃c,Within base R' c (F i) := by
      refine ⟨R,hr.trans le,?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact prev _ hi
      · exact new
    rcases step n with ⟨c,hc⟩|⟨a,ha,hs⟩|⟨on,a,ha,b,hb,hs⟩
    · exact keep ⟨c,fun e he=>Or.inl (hc he)⟩
    · obtain ⟨c,hc⟩:=prev _ ha
      exact keep ⟨c,fun e he=>hc e (hs he)⟩
    · obtain ⟨ca,hca⟩:=prev _ ha
      obtain ⟨cb,hcb⟩:=prev _ hb
      have eq : O.filter (·<n+1)=insert n (O.filter (·<n)) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨mem,lt⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|rfl
          · exact Or.inr ⟨mem,l⟩
          · exact Or.inl rfl
        · rintro (rfl|⟨mem,lt⟩)
          · exact ⟨on,by omega⟩
          · exact ⟨mem,by omega⟩
      have sz : (O.filter (·<n+1)).card=(O.filter (·<n)).card+1 := by rw [eq];simp
      have up {d e} : (∃j∈R,e∈base j) → (∃j∈insert d R,e∈base j) := by
        rintro ⟨j,hj,h⟩
        exact ⟨j,Finset.mem_insert_of_mem hj,h⟩
      refine ⟨insert ca R,(Finset.card_insert_le ..).trans (by omega),?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lo|rfl
      · obtain ⟨c,hc⟩:=prev _ lo
        exact ⟨c,fun e he=>(hc e he).imp id up⟩
      · refine ⟨cb,?_⟩
        intro e he
        rcases Finset.mem_union.mp (hs he) with h|h
        · rcases hca e h with h|h
          · exact Or.inr ⟨ca,Finset.mem_insert_self _ _,h⟩
          · exact Or.inr (up h)
        · exact (hcb e h).imp id up

theorem parentSimple {s t : Finset Pin} (sub : s⊆t) (good : simple t) : simple s :=
  ⟨(Finset.card_le_card sub).trans good.1,fun h=>good.2 (sub h)⟩

theorem matchAdmission (C : Circuit) (hm : Monotone2 C)
    (cold : ∀w∈ands C,∀m : Balanced.Bad, wire C w (Balanced.dm m)=false) :
    CoverStep star (chosen C) ((ors C).filter fun w=>simple (raw C w)) := by
  classical
  intro w
  by_cases ok : simple (raw C w)
  · have eqn:=lane_legal C hm w
    cases h : lane C w with
    | fixed v =>
      rw [h] at eqn
      cases v with
      | false =>
        change ∀ x, wire C w x = false at eqn
        left
        have empty : matched C w=∅ := by ext j; simp [matched,eqn]
        exact ⟨0,by simp [chosen,ok,empty]⟩
      | true =>
        have r : raw C w={10} := by rw [raw,h]; rfl
        exact False.elim (ok.2 (r ▸ Finset.mem_singleton_self _))
    | input q =>
      rw [h] at eqn
      change ∀ x, wire C w x = x q at eqn
      left
      exact ⟨q,by simp [chosen,ok,matched,star,eqn]⟩
    | meet a b ha hb =>
      rw [h] at eqn
      have comp : ∀i∈raw C a, ∀j∈raw C b, rel i j := by
        intro i hi j hj
        apply (table i j).mpr
        intro m both
        have active : wire C w (Balanced.dm m)=true := by
          rw [eqn.2,Bool.and_eq_true]
          exact ⟨raw_sufficient C hm _ _ _ hi both.1,raw_sufficient C hm _ _ _ hj both.2⟩
        rw [cold w eqn.1 m] at active
        contradiction
      have sub (j : Balanced.E) (hj : j∈matched C w) :
          j∈matched C a ∧ j∈matched C b := by
        have t:=(Finset.mem_filter.mp hj).2
        rw [eqn.2,Bool.and_eq_true] at t
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,t.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t.2⟩⟩
      rcases simpleSide _ _ comp with ga|gb
      · exact Or.inr (Or.inl ⟨a,ha,by simpa [chosen,ok,ga] using (show matched C w⊆matched C a from fun j hj=>(sub j hj).1)⟩)
      · exact Or.inr (Or.inl ⟨b,hb,by simpa [chosen,ok,gb] using (show matched C w⊆matched C b from fun j hj=>(sub j hj).2)⟩)
    | join a b ha hb =>
      rw [h] at eqn
      have r : raw C w=raw C a ∪ raw C b := by rw [raw,h]
      have ga : simple (raw C a) := parentSimple (fun _ z=>r ▸ Finset.mem_union_left _ z) ok
      have gb : simple (raw C b) := parentSimple (fun _ z=>r ▸ Finset.mem_union_right _ z) ok
      refine Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨eqn.1,ok⟩,a,ha,b,hb,?_⟩)
      simp only [chosen,if_pos ok,if_pos ga,if_pos gb]
      intro j hj
      have t:=(Finset.mem_filter.mp hj).2
      rw [eqn.2,Bool.or_eq_true] at t
      rcases t with x|y
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y⟩)
  · exact Or.inl ⟨0,by simp [chosen,ok]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem coverFloor : ∀ s : Finset (Fin 10), (∀ e : Balanced.E, ∃ c∈s,e∈star c) → 6≤s.card := by
  decide +kernel
theorem twelveSimple (C : Circuit) (hm : Monotone2 C)
    (cold : ∀w∈ands C,∀m : Balanced.Bad, wire C w (Balanced.dm m)=false)
    (v : ℕ) (g : simple (raw C v)) (hit : ∀e,wire C v (Balanced.ep e)=true) :
    5≤((ors C).filter fun w=>simple (raw C w)).card := by
  classical
  have top : chosen C v=Finset.univ := by ext j; simp [chosen,g,matched,hit]
  obtain ⟨R,hr,hc⟩:=extractCover star (chosen C) _ (matchAdmission C hm cold) (v+1)
  obtain ⟨c,hw⟩:=hc v (by omega)
  have f:=coverFloor (insert c R) (by
    intro e
    have h : e∈chosen C v := top ▸ Finset.mem_univ e
    rcases hw e h with he|⟨d,hd,he⟩
    · exact ⟨c,Finset.mem_insert_self _ _,he⟩
    · exact ⟨d,Finset.mem_insert_of_mem hd,he⟩)
  have := Finset.card_insert_le c R
  have h:=hr.trans (Finset.card_filter_le ..)
  omega
end PEqualNP.Outside.Cold137018.ColdIncrement
namespace PEqualNP.Outside.Cold137018.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch
def neighbor (c : Pin) := Finset.univ.filter fun p=>rel c p
def key (c : Pin) (e : Flag) := if c = pad (Balanced.lv e) then pad (Balanced.lv e) else pad (Balanced.rv e)
def val (c : Pin) (e : Flag) := if c = pad (Balanced.lv e) then pad (Balanced.rv e) else pad (Balanced.lv e)

theorem injectFlag : ∀ c : Pin, ∀ e f : Flag, key c e = key c f → val c e = val c f → e=f := by decide +kernel
theorem bindKey (c p : Pin) (e : Flag)
    (h : (c=pad (Balanced.lv e) ∧ p=pad (Balanced.rv e)) ∨
         (p=pad (Balanced.lv e) ∧ c=pad (Balanced.rv e))) :
    key c e=c ∧ val c e=p := by
  exact (by decide +kernel : ∀ c p : Pin, ∀ e : Flag,
    ((c=pad (Balanced.lv e) ∧ p=pad (Balanced.rv e)) ∨
      (p=pad (Balanced.lv e) ∧ c=pad (Balanced.rv e))) → key c e=c ∧ val c e=p) c p e h

theorem rawGraph (C : Circuit) (hm : Monotone2 C) : Anchor.primitiveGraph (raw C) (ors C) := by
  intro w
  have eqn:=lane_legal C hm w
  cases h : lane C w with
  | fixed v => left;rw [raw,h];cases v <;> simp
  | input q => left; rw [raw,h]; simp
  | meet a b ha hb => left;rw [raw,h];simp
  | join a b ha hb =>
    rw [h] at eqn
    exact Or.inr (Or.inr ⟨eqn.1,a,ha,b,hb,by rw [raw,h]⟩)

theorem fibers {α β : Type} [DecidableEq α] [DecidableEq β] [Fintype β] (s : Finset α) (f : α→β) :
    (∑b:β,(s.filter (fun a=>f a=b)).card)=s.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private theorem portImage {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (r : Finset ℕ) (label : α→β) (P : ℕ→Finset β) (port : α→ℕ)
    (used : ∀e∈s, port e∈r) (readVal : ∀e∈s, label e∈P (port e)) :
    s.image label ⊆ r.biUnion P := by
  intro x hx
  obtain ⟨e,he,eqx⟩ : ∃ e∈s, label e=x := Finset.mem_image.mp hx
  rw [←eqx]
  exact Finset.mem_biUnion.mpr ⟨port e,used e he,readVal e he⟩
set_option maxHeartbeats 8000000 in
theorem chargedRaw {Flag Pin : Type} [DecidableEq Flag] [DecidableEq Pin] [Fintype Flag] [Fintype Pin]
    (defaultPin : Pin) (neighbor : Pin → Finset Pin)
    (inter : ∀ c d, c≠d → (neighbor c ∩ neighbor d).card≤1)
    (key val : Pin → Flag → Pin)
    (injectFlag : ∀ c e f, key c e=key c f → val c e=val c f → e=f) (P : ℕ→Finset Pin) (O A : Finset ℕ) (graph : Anchor.primitiveGraph P O) (owner : Flag→ℕ)
    (center : ℕ→Pin) (arm : ℕ→ℕ)
    (paid : ∀e, owner e∈A)
    (inside : ∀e, P (arm (owner e)) ⊆ neighbor (center (owner e)))
    (touch : ∀e, key (center (owner e)) e=center (owner e) ∧
                  val (center (owner e)) e ∈ P (arm (owner e))) :
    Fintype.card Flag ≤ A.card + (O.filter fun w=>2≤(P w).card).card := by
  classical
  let jobs := (Finset.univ : Finset Flag).image owner
  let assigned := fun (c:Pin)=>(Finset.univ : Finset Flag).filter fun e=>center (owner e)=c
  let gs := fun (c:Pin)=>jobs.filter (fun g=>center g=c)
  let charge := fun (c:Pin)=>Anchor.multi P O (neighbor c)
  have byCenter (c : Pin) : (assigned c).card ≤ (charge c).card + (gs c).card := by
    let r := (gs c).image arm
    let b := c
    have inj : Set.InjOn (val b) (assigned c : Set Flag) := by
      intro e he f hf eq
      have ce:=(Finset.mem_filter.mp he).2
      have cf:=(Finset.mem_filter.mp hf).2
      have k1:=(touch e).1
      have k2:=(touch f).1
      rw [ce] at k1
      rw [cf] at k2
      exact injectFlag b e f (k1.trans k2.symm) eq
    have reach : (assigned c).image (val b) ⊆ r.biUnion P := by
      refine portImage (assigned c) r (val b) P (fun e=>arm (owner e)) ?_ ?_
      · intro e he
        have ce : center (owner e)=c := (Finset.mem_filter.mp he).2
        have j : owner e∈jobs := Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
        exact Finset.mem_image.mpr ⟨owner e,Finset.mem_filter.mpr ⟨j,ce⟩,rfl⟩
      · intro e he
        have ce : center (owner e)=c := (Finset.mem_filter.mp he).2
        have valHit:=(touch e).2
        rw [ce] at valHit
        exact valHit
    have enclosed : ∀w∈r,P w ⊆ neighbor c := by
      intro w hw
      obtain ⟨g,hg,eqw⟩:=Finset.mem_image.mp hw
      rw [←eqw]
      obtain ⟨j,ce⟩:=Finset.mem_filter.mp hg
      obtain ⟨e,_,eqg⟩:=Finset.mem_image.mp j
      rw [←eqg] at ce ⊢
      simpa only [ce] using inside e
    have bound:=Anchor.localRoots P O graph (neighbor c)
      r (r.sup id + 1) defaultPin (fun i hi=>Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi : id i ≤ r.sup id)) enclosed
    calc
      (assigned c).card = ((assigned c).image (val b)).card := (Finset.card_image_of_injOn inj).symm
      _ ≤ (r.biUnion P).card := Finset.card_le_card reach
      _ ≤ (charge c).card+r.card := bound
      _ ≤ (charge c).card+(gs c).card := Nat.add_le_add_left Finset.card_image_le _
  have split : (Finset.univ.biUnion charge).card=∑ c:Pin,(charge c).card := by
    rw [Finset.card_biUnion (by
      intro c _ d _ ne
      apply Anchor.separate
      exact inter c d ne)]
  have sub : Finset.univ.biUnion charge ⊆ O.filter fun w=>2≤(P w).card := by
    intro w hw
    obtain ⟨c,_,wh⟩:=Finset.mem_biUnion.mp hw
    obtain ⟨pay,_,two⟩:=Finset.mem_filter.mp wh
    exact Finset.mem_filter.mpr ⟨pay,two⟩
  have jsub : jobs ⊆ A := by
    intro g hg
    obtain ⟨e,_,eqg⟩:=Finset.mem_image.mp hg
    exact eqg ▸ paid e
  have total:= Finset.sum_le_sum (s:=Finset.univ) (fun c _=>byCenter c)
  have flags : (∑ c:Pin,(assigned c).card)=Fintype.card Flag := by
    exact (fibers Finset.univ (fun e:Flag=>center (owner e))).trans (by simp)
  have gsSize : (∑ c:Pin,(gs c).card)=jobs.card := fibers jobs center
  rw [Finset.sum_add_distrib,flags,gsSize,←split] at total
  have jc:=Finset.card_le_card jsub
  have oc:=Finset.card_le_card sub
  omega
end PEqualNP.Outside.Cold137018.ColdIncrement

namespace PEqualNP.Outside.Cold137018.Switch
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
theorem classified (C : Circuit) : (ors C).card + (ands C).card = C.size := by
  classical
  let q (j : ℕ) := (gateAt C j).op.eval [false,true] = true
  have inj : Function.Injective ((12+·) : ℕ → ℕ) := fun _ _ h => Nat.add_left_cancel h
  unfold ors ands
  rw [Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ inj]
  exact (Finset.card_filter_add_card_filter_not (s:=Finset.range C.size) q).trans (by simp)
end PEqualNP.Outside.Cold137018.Switch
namespace PEqualNP.Outside.Cold137018.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch
theorem learnedScalar (C : Circuit) (hm : Monotone2 C) (v : ℕ)
    (E : ∀e:Flag, ∃ w, w∈ands C ∧ wire C w (Balanced.ep e)=true)
    (rootSimple : simple (raw C v))
    (all : ∀e:Flag,wire C v (Balanced.ep e)=true)
    (cold : ∀w∈ands C,∀m : Balanced.Bad, wire C w (Balanced.dm m)=false) : 19≤C.size := by
  classical
  let owner (e : Flag) := Nat.find (E e)
  have learn (e : Flag) : owner e∈ands C ∧ wire C (owner e) (Balanced.ep e)=true := Nat.find_spec (E e)
  let fresh := fun (k : ℕ)=>(Finset.univ : Finset Flag).filter (fun e=>owner e=k)
  have select (k : ℕ) : ∃ c : Pin, ∃ t : ℕ, ∀ e : Flag, owner e=k →
      raw C t ⊆ neighbor c ∧ key c e=c ∧ val c e∈raw C t := by
    by_cases nonempty : (fresh k).Nonempty
    · obtain ⟨e,he⟩:=nonempty
      have ke:=(Finset.mem_filter.mp he).2
      have hk : k∈ands C := ke ▸ (learn e).1
      have quiet : ∀j∈ands C, j<k → ∀f∈fresh k, wire C j (Balanced.ep f)=false := by
        intro j hj jk f hf
        have eq:=(Finset.mem_filter.mp hf).2
        apply Bool.eq_false_iff.mpr
        intro jet
        have earlier : owner f≤j := Nat.find_min' (E f) ⟨hj,jet⟩
        omega
      have hit : ∀f∈fresh k, wire C k (Balanced.ep f)=true := by
        intro f hf
        exact (Finset.mem_filter.mp hf).2 ▸ (learn f).2
      obtain ⟨a,b,ha,hb,_,c,P,_,side,related,ends⟩:=productive C hm k hk (fresh k) ⟨e,he⟩ quiet hit (cold _ hk)
      have good (t : ℕ) (ht : raw C t=P) : ∀ f : Flag, owner f=k →
          raw C t ⊆ neighbor c ∧ key c f=c ∧ val c f∈raw C t := by
        intro f hf
        have fs : f∈fresh k:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
        obtain ⟨j,hj,ep⟩:=ends f fs
        obtain ⟨ce,other⟩:=bindKey c j f ep
        rw [ht,other]
        exact ⟨fun n hn=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,related _ hn⟩,ce,hj⟩
      rcases side with ⟨_,bp⟩|⟨_,ap⟩
      · exact ⟨c,b,good b bp⟩
      · exact ⟨c,a,good a ap⟩
    · exact ⟨0,0,fun e he=>False.elim (nonempty ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩)⟩
  choose centers arms cert using select
  have inter (c d : Pin) (ne : c≠d) : (neighbor c ∩ neighbor d).card≤1 := by
    have same : neighbor c ∩ neighbor d = Finset.univ.filter (fun q : Pin=>rel c q ∧ rel d q) := by
      ext q
      simp [neighbor]
    rw [same]
    exact common c d ne
  have large:=chargedRaw (0:Pin) neighbor inter key val injectFlag (raw C) (ors C) (ands C) (rawGraph C hm) owner centers arms (fun e=>(learn e).1)
    (fun e=>(cert (owner e) e rfl).1) (fun e=>(cert (owner e) e rfl).2)
  have small:=twelveSimple C hm cold v rootSimple all
  let M := (ors C).filter fun w=>2≤(raw C w).card
  let T := (ors C).filter fun w=>simple (raw C w)
  have dis : Disjoint M T := by
    rw [Finset.disjoint_left]
    intro w wm wt
    have big:=(Finset.mem_filter.mp wm).2
    have tiny:=(Finset.mem_filter.mp wt).2.1
    omega
  have incl : M∪T ⊆ ors C :=
    Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  have cost := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint dis] at cost
  change 14≤ (ands C).card+M.card at large
  change 5≤T.card at small
  have size:=classified C
  omega
set_option maxHeartbeats 0 in
theorem seenOnRows : ∀q : Pin, ∃m : Balanced.Bad, on negative m q := by decide +kernel

theorem allColdScalar (C : Circuit) (hm : Monotone2 C) (v : ℕ)
    (all : ∀e:Flag,wire C v (Balanced.ep e)=true)
    (zero : ∀m : Balanced.Bad,wire C v (Balanced.dm m)=false)
    (cold : ∀w∈ands C,∀m : Balanced.Bad, wire C w (Balanced.dm m)=false) : 19≤C.size := by
  classical
  have empty : raw C v=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨m,onq⟩:=seenOnRows q
    have active:=raw_sufficient C hm v m q hq onq
    rw [zero m] at active
    contradiction
  apply learnedScalar C hm v _ (by simp [simple,empty]) all cold
  intro e
  by_contra absent
  have quiet : ∀j∈ands C, j<v+1 → wire C j (Balanced.ep e)=false := by
    intro j hj _
    exact Bool.eq_false_iff.mpr (fun x=>absent ⟨j,hj,x⟩)
  obtain ⟨q,hq,_⟩:=raw_necessary C hm (v+1) e quiet v (by omega) (all e)
  rw [empty] at hq
  exact Finset.notMem_empty _ hq
end PEqualNP.Outside.Cold137018.ColdIncrement
namespace PEqualNP.Outside.Cold137018
namespace PendantHelpers.PermInputs

theorem zzb {α : Type} (L : List α) (s d : α) : (L++[s]).getD L.length d=s := by simp


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wmap (n m:ℕ) (π:Fin n → Fin m) (w:ℕ):ℕ:=
  if h:w < n then (π ⟨w,h⟩ :ℕ) else w - n + m

def relGate (n m:ℕ) (π:Fin n → Fin m) (g:Gate):Gate:=
  ⟨g.op,g.inputs.map (wmap n m π)⟩

def relabel (n m:ℕ) (π:Fin n → Fin m) (C:Circuit):Circuit:=
  ⟨C.gates.map (relGate n m π),wmap n m π C.output⟩

def step (w:List Bool) (g:Gate):List Bool:=
  w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)]

def Rel (n m:ℕ) (π:Fin n → Fin m) (W W':List Bool):Prop:=
  n ≤ W.length ∧ W'.length + n=W.length + m ∧
    ∀ w:ℕ,W'.getD (wmap n m π w) false=W.getD w false

theorem rel_step (n m:ℕ) (π:Fin n → Fin m) (W W':List Bool) (g:Gate)
    (h:Rel n m π W W'):Rel n m π (step W g) (step W' (relGate n m π g)):=by
  obtain ⟨h1,h2,h3⟩ :=h
  have hv:(relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i=> W'.getD i false)
      =g.op.eval (g.inputs.map fun i=> W.getD i false):=by
    simp only [relGate,List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega,by simp [step]; omega, ?_⟩
  intro w
  simp only [step,hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt:wmap n m π w < W'.length:=by
      unfold wmap
      split
      · have:=(π ⟨w,by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he:wmap n m π w=W'.length:=by
      unfold wmap
      split
      · omega
      · omega
    rw [he,hw,zzb,zzb]
  · have hge:W'.length + 1 ≤ wmap n m π w:=by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m:ℕ) (π:Fin n → Fin m) (gs:List Gate):
    ∀ W W':List Bool,Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W'):=by
  induction gs with
  | nil=> intro W W' h; exact h
  | cons g gs ih=>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m:ℕ) (π:Fin n → Fin m) (x:Fin m → Bool):
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
  refine ⟨by simp,by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp),List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m:ℕ} (π:Fin n → Fin m) (h:(Fin n → Bool) → Bool) (s:ℕ)
    (hc:HasCircuitSize n h s):HasCircuitSize m (fun x=> h (x ∘ π)) s:=by
  obtain ⟨C,ok,hsz,hev⟩ :=hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0,hg0,rfl⟩ :=List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1,by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel,Circuit.size] using hsz
  · intro x
    show _=h (x ∘ π)
    rw [← hev (x ∘ π)]
    have:=(rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end PendantHelpers.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PendantHelpers.PermInputs
def graph (x : Fin 10 → Bool) : Bool := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 4) || (x 1 && x 7) || (x 2 && x 5) || (x 2 && x 8) || (x 3 && x 6) || (x 3 && x 9) || (x 4 && x 6) || (x 5 && x 8) || (x 6 && x 9) || (x 7 && x 8) || (x 7 && x 9) || (x 8 && x 9)

def pi (i : Fin 10) : Fin 12 := ⟨i.val,by omega⟩
def to12 (C : Circuit) := relabel 10 12 pi C
def yp (x : Fin 10 → Bool) : Fin 12 → Bool := ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,true,false]
theorem ys : ∀ x : Fin 10 → Bool, List.ofFn (yp x)=Switch.inp x := by decide +kernel
theorem ypi : ∀ x : Fin 10 → Bool, yp x ∘ pi=x := by decide +kernel
theorem transferWire (C : Circuit) (w : Nat) (x : Fin 10 → Bool) :
    Switch.wire (to12 C) (wmap 10 12 pi w) x = (C.wires (List.ofFn x)).getD w false := by
  have H := (rel_fold 10 12 pi C.gates _ _ (rel_init 10 12 pi (yp x))).2.2 w
  rw [ys,ypi] at H
  exact H
theorem transferAO {C : Circuit} (h : Monotone2 C) : Monotone2 (to12 C) := by
  intro g hg
  obtain ⟨g0,hg0,rfl⟩ := List.mem_map.1 hg
  exact ⟨(h g0 hg0).1,by simpa [relGate] using (h g0 hg0).2⟩
theorem transferOp (C : Circuit) (j : Nat) (hj : j<C.size) :
    (gateAt (to12 C) j).op=(gateAt C j).op := by
  have hd : j<C.gates.length := hj
  simp [to12,relabel,gateAt,List.getD_eq_getElem?_getD,hd,relGate]
theorem sampledPos : ∀ e : Balanced.E, graph (Balanced.ep e)=true := by decide +kernel
theorem sampledNeg : ∀ e : Balanced.Bad, graph (Balanced.dm e)=false := by decide +kernel
theorem physicalCold (C : Circuit) (hm : Monotone2 C) (ev : ∀ x,C.eval (List.ofFn x)=graph x)
    (cold : ∀ j, j<C.size → (gateAt C j).op=GateOp.and →
       ∀ m : Balanced.Bad, (C.wires (List.ofFn (Balanced.dm m))).getD (10+j) false=false) :
    19≤C.size := by
  have hb : ∀ x : Fin 10 → Bool, Switch.wire (to12 C) (wmap 10 12 pi C.output) x=graph x :=
    fun x => (transferWire C C.output x).trans (ev x)
  apply (show 19≤(to12 C).size → 19≤C.size from by simp [to12,relabel,Circuit.size])
  apply ColdIncrement.allColdScalar (to12 C) (transferAO hm) (wmap 10 12 pi C.output)
    (fun e=>(hb _).trans (sampledPos e)) (fun e=>(hb _).trans (sampledNeg e))
  intro w hw m
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp (show w∈_ from hw)
  have ja:=Finset.mem_filter.mp hj
  have rng : j<C.size := by simpa [to12,relabel,Circuit.size] using (Finset.mem_range.mp ja.1)
  have g : (gateAt C j)∈C.gates := by
    have hh : j<C.gates.length := rng
    simp [gateAt,List.getD_eq_getElem?_getD,hh]
  have wanted : (gateAt C j).op=GateOp.and := by
    rcases (hm _ g).1 with ha | ho
    · exact ha
    · exact False.elim (ja.2 (by rw [transferOp C j rng,ho]; rfl))
  have eq : wmap 10 12 pi (10+j)=12+j := by simp [wmap]; omega
  rw [←eq,transferWire]
  exact cold j rng wanted m

theorem physicalSampled (C : Circuit) (hm : Monotone2 C) (onp : ∀e,C.eval (List.ofFn (Balanced.ep e))=true)
    (onn : ∀m,C.eval (List.ofFn (Balanced.dm m))=false)
    (cold : ∀ j, j<C.size → (gateAt C j).op=GateOp.and →
       ∀ m : Balanced.Bad, (C.wires (List.ofFn (Balanced.dm m))).getD (10+j) false=false) :
    19≤C.size := by
  apply (show 19≤(to12 C).size → 19≤C.size from by simp [to12,relabel,Circuit.size])
  apply ColdIncrement.allColdScalar (to12 C) (transferAO hm) (wmap 10 12 pi C.output)
    (fun e=>(transferWire C C.output (Balanced.ep e)).trans (onp e))
    (fun m=>(transferWire C C.output (Balanced.dm m)).trans (onn m))
  intro w hw m
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp (show w∈_ from hw)
  have ja:=Finset.mem_filter.mp hj
  have rng : j<C.size := by simpa [to12,relabel,Circuit.size] using (Finset.mem_range.mp ja.1)
  have g : (gateAt C j)∈C.gates := by
    have hh : j<C.gates.length := rng
    simp [gateAt,List.getD_eq_getElem?_getD,hh]
  have wanted : (gateAt C j).op=GateOp.and := by
    rcases (hm _ g).1 with ha | ho
    · exact ha
    · exact False.elim (ja.2 (by rw [transferOp C j rng,ho]; rfl))
  have eq : wmap 10 12 pi (10+j)=12+j := by simp [wmap]; omega
  rw [←eq,transferWire]
  exact cold j rng wanted m

theorem weight_two : ∀ m : Balanced.Bad, ((Finset.univ : Finset (Fin 10)).filter fun i=>Balanced.dm m i=true).card=2 := by decide +kernel
end PEqualNP.Outside.Cold137018
namespace PEqualNP.Outside.Cold137018
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
namespace Rewrite
abbrev X := Fin 10 → Bool
abbrev E := Balanced.E
def W (C : Circuit) (x : X) (w : Nat) := (C.wires (List.ofFn x)).getD w false
theorem input (C : Circuit) (x : X) (i : Fin 10) : W C x i = x i := by
  unfold W
  rw [Switch.wires_getD_input _ _ _ (by simpa using i.isLt)]
  fin_cases i <;> rfl
def atInput (C : Circuit) (x : X) (j w : Nat) := if w<10+j then W C x w else false
theorem earlier (C : Circuit) (x : X) (j : Nat) (hj : j<C.gates.length) :
    W C x (10+j) = C.gates[j].op.eval (C.gates[j].inputs.map (atInput C x j)) := by
  have eq:=Switch.wires_getD_gate C (List.ofFn x) j hj
  simp only [List.length_ofFn] at eq
  unfold W; rw [eq]
  congr 1
  apply List.map_congr_left
  intro i _
  unfold atInput
  split
  next h => exact Switch.wires_getD_take_eq C (List.ofFn x) j i hj.le (by simpa using h)
  next h =>
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none]
    · rfl
    · rw [Switch.foldl_step_len,List.length_ofFn,List.length_take,Nat.min_eq_left hj.le]
      omega

theorem rawRead (C : Circuit) (x : X) (j : Nat) (i : Fin 10) : atInput C x j i = x i := by
  rw [atInput,if_pos (by have:=i.isLt; omega),input]

def newgate (g : Gate) : Option (Option E) → Gate
  | none => g
  | some none => ⟨.or,[]⟩
  | some (some e) => ⟨.and,[Balanced.lv e,Balanced.rv e]⟩
def install (C : Circuit) (p : Nat → Option (Option E)) : Circuit :=
  ⟨List.ofFn (fun j : Fin C.gates.length=>newgate C.gates[j.val] (p j)),C.output⟩
theorem sizeEq (C : Circuit) (p : Nat → Option (Option E)) : (install C p).gates.length=C.gates.length := by simp [install]
theorem gateEq (C : Circuit) (p : Nat → Option (Option E)) (j : Nat) (h : j<C.gates.length) :
    (install C p).gates[j]'(by simpa [sizeEq] using h)=newgate C.gates[j] (p j) := by simp [install]
theorem legal (C : Circuit) (hm : Monotone2 C) (p : Nat → Option (Option E)) : Monotone2 (install C p) := by
  intro g hg
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hg
  cases h : p j with
  | none => simpa [newgate,h] using hm (C.gates[j.val]) (List.getElem_mem j.isLt)
  | some v => cases v <;> simp [newgate,h]
theorem mono (g : Gate) (hg : g.op=GateOp.and ∨ g.op=GateOp.or)
    (u v : Nat → Bool) (h : ∀ i,u i=true → v i=true)
    (x : g.op.eval (g.inputs.map u)=true) : g.op.eval (g.inputs.map v)=true := by
  rcases hg with op|op
  · simp [op,GateOp.eval,List.all_eq_true] at x ⊢
    exact fun i hi=>h i (x i hi)
  · simp [op,GateOp.eval,List.any_eq_true] at x ⊢
    obtain ⟨i,hi,hu⟩:=x
    exact ⟨i,hi,h i hu⟩

def contribution (e : Option E) (x : X) := match e with
  | none => false
  | some f => x (Balanced.lv f) && x (Balanced.rv f)
theorem agree (C : Circuit) (p : Nat → Option (Option E)) (x : X) (R : Bool → Bool → Prop)
    (refl : ∀z,R z z) (prop : ∀ (j : Nat) (hj : j<C.gates.length) (u v : Nat→Bool), (∀i,R (u i) (v i)) →
      R (C.gates[j].op.eval (C.gates[j].inputs.map u)) (C.gates[j].op.eval (C.gates[j].inputs.map v)))
    (patched : ∀j, j<C.gates.length → ∀ z, p j=some z → R (contribution z x) (W C x (10+j))) :
    ∀w,R (W (install C p) x w) (W C x w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw : w<10
    · have h1:=input (install C p) x ⟨w,hw⟩
      have h2:=input C x ⟨w,hw⟩
      change W (install C p) x w = _ at h1
      change W C x w = _ at h2
      rw [h1,h2]; exact refl _
    by_cases top : w<10+C.gates.length
    · let j:=w-10
      have hj : j<C.gates.length:=by dsimp [j]; omega
      have we : w=10+j:=by dsimp [j]; omega
      rw [we,earlier (install C p) x j (by simpa [sizeEq] using hj),gateEq C p j hj]
      cases h : p j with
      | none =>
        rw [newgate,earlier C x j hj]
        apply prop
        intro i
        by_cases small : i<10+j
        · simpa [atInput,small] using ih i (by omega)
        · simp [atInput,small,refl]
      | some z =>
        have paid:=patched j hj z h
        cases z with
        | none => simpa [newgate,GateOp.eval,contribution] using paid
        | some e => simpa [newgate,GateOp.eval,rawRead,contribution] using paid
    · have h1:=Switch.wires_getD_ge C (List.ofFn x) w (by simp; omega)
      have h2:=Switch.wires_getD_ge (install C p) (List.ofFn x) w (by simp [sizeEq]; omega)
      unfold W; rw [h2,h1]; exact refl false
theorem noNegative : ∀ z : Option E,∀ m, contribution z (Balanced.dm m)=false := by decide +kernel
theorem edgeValue : ∀ e f : E,contribution (some e) (Balanced.ep f)=decide (f=e) := by decide +kernel
theorem physicalPatch (C : Circuit) (hm : Monotone2 C) (ev : ∀ x,C.eval (List.ofFn x)=graph x)
    (p : Nat → Option (Option E))
    (keep : ∀ j, j<C.size → p j=none → (gateAt C j).op=.and →
       ∀m, W C (Balanced.dm m) (10+j)=false)
    (hit : ∀ j,j<C.size → ∀z,p j=some z → ∀e,
      contribution z (Balanced.ep e)=W C (Balanced.ep e) (10+j)) : 19≤C.size := by
  let D:=install C p
  have pos (e : E) (w : Nat) : W D (Balanced.ep e) w=W C (Balanced.ep e) w :=
    agree C p _ Eq (fun _=>rfl) (by intro j hj u v huv; rw [funext huv])
      (fun j hj z hz=>hit j hj z hz e) w
  have neg (m : Balanced.Bad) (w : Nat) :
      W D (Balanced.dm m) w=true → W C (Balanced.dm m) w=true :=
    agree C p _ (fun u v=>u=true → v=true) (fun _ h=>h)
      (by intro j hj u v sub; exact mono _ (hm _ (List.getElem_mem hj)).1 u v sub)
      (by intro j hj z hz act; rw [noNegative] at act; contradiction) w
  have ppos (e : E) : D.eval (List.ofFn (Balanced.ep e))=true :=
    (pos e C.output).trans ((ev _).trans (sampledPos e))
  have pneg (m : Balanced.Bad) : D.eval (List.ofFn (Balanced.dm m))=false := by
    apply Bool.eq_false_iff.mpr
    intro v
    have old := neg m C.output v
    exact Bool.noConfusion (old.symm.trans ((ev _).trans (sampledNeg m)))
  have out := physicalSampled D (legal C hm p) ppos pneg (by
    intro j hj op m
    have js : j<C.gates.length:=by simpa [D,Circuit.size,sizeEq] using hj
    have g1 : gateAt D j =newgate C.gates[j] (p j) := by
      have bound : j<D.gates.length:=hj
      simpa only [gateAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some] using gateEq C p j js
    cases h:p j with
    | none =>
      apply Bool.eq_false_iff.mpr; intro v
      have og : (gateAt C j).op=.and := by
        rw [g1,h] at op
        simpa [newgate,gateAt,List.getD_eq_getElem?_getD,js] using op
      exact Bool.noConfusion ((neg m (10+j) v).symm.trans (keep j js h og m))
    | some z =>
      change W D (Balanced.dm m) (10+j)=false
      rw [earlier D _ j hj]
      have gd:=gateEq C p j js
      change D.gates[j]'hj = _ at gd
      rw [gd,h]
      cases z with
      | none=>rfl
      | some e=>simpa [newgate,GateOp.eval,rawRead,contribution] using noNegative (some e) m)
  simpa [D,Circuit.size,sizeEq] using out
end Rewrite
end PEqualNP.Outside.Cold137018


namespace PEqualNP.Outside.Cold137018.Rewrite
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def hot (C : Circuit) (j : Nat) : Prop :=
  (gateAt C j).op=.and ∧ ∃m : Balanced.Bad, W C (Balanced.dm m) (10+j)=true

theorem hotSupports (C : Circuit) (hm : Monotone2 C) (ev : ∀ x,C.eval (List.ofFn x)=graph x)
    (limit : C.size≤18) :
    ∃ j<C.size,hot C j ∧ ∃ e f : E, e≠f ∧
      W C (Balanced.ep e) (10+j)=true ∧ W C (Balanced.ep f) (10+j)=true := by
  classical
  by_contra absent
  have chooseAt (j : Nat) : ∃ v : Option (Option E),
      (j<C.size → v=none → (gateAt C j).op=.and →
        ∀m,W C (Balanced.dm m) (10+j)=false) ∧
      (j<C.size → ∀z,v=some z → ∀e,
        contribution z (Balanced.ep e)=W C (Balanced.ep e) (10+j)) := by
    by_cases relevant : j<C.size ∧ hot C j
    · by_cases activity : ∃e : E,W C (Balanced.ep e) (10+j)=true
      · obtain ⟨e,he⟩:=activity
        refine ⟨some (some e),by simp,?_⟩
        intro _ z hz f
        have eq : some e=z:=Option.some.inj hz
        subst z
        rw [edgeValue]
        by_cases fe : f=e
        · simpa [fe] using he.symm
        · have quiet : W C (Balanced.ep f) (10+j)=false := Bool.eq_false_iff.mpr (fun alive =>
            absent ⟨j,relevant.1,relevant.2,e,f,Ne.symm fe,he,alive⟩)
          simp [fe,quiet]
      · refine ⟨some none,by simp,?_⟩
        intro _ z hz e
        have eq : (none : Option E)=z:=Option.some.inj hz
        subst z
        exact (Bool.eq_false_iff.mpr (fun h=>activity ⟨e,h⟩)).symm
    · refine ⟨none,?_,by simp⟩
      intro hj _ op m
      exact Bool.eq_false_iff.mpr (fun h=>relevant ⟨hj,op,m,h⟩)
  choose p hp using chooseAt
  have lb:=physicalPatch C hm ev p (fun j=>(hp j).1) (fun j=>(hp j).2)
  omega
end PEqualNP.Outside.Cold137018.Rewrite
