import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18296_aux.Switch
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

abbrev V := Fin 26
abbrev X := V → Bool
def inp (x : X) := List.ofFn x ++ [true,false]
def wire (C : Circuit) (i : ℕ) (x : X) := (C.wires (inp x)).getD i false
def ors (C : Circuit) : Finset ℕ := ((Finset.range C.size).filter fun j =>
  (gateAt C j).op.eval [false,true]).image (28 + ·)
def ands (C : Circuit) : Finset ℕ := ((Finset.range C.size).filter fun j =>
  ¬(gateAt C j).op.eval [false,true]=true).image (28 + ·)
def Shape (W : ℕ → X → Bool) (O A : Finset ℕ) := ∀ w,
  (∃ b : Bool, ∀ x, W w x = b) ∨ (∃ i : V, ∀ x, W w x = x i) ∨
  ∃ a < w, ∃ b < w, (w ∈ A ∧ ∀ x, W w x = (W a x && W b x)) ∨
    w ∈ O ∧ ∀ x, W w x = (W a x || W b x)

private theorem inplen (x : X) : (inp x).length = 28 := by simp [inp]
private theorem base (C : Circuit) (w : ℕ) (hw : w < 28) (x : X) :
    wire C w x = (inp x).getD w false := wires_getD_input _ _ _ (by rw [inplen]; exact hw)
private theorem at26 (C : Circuit) (x : X) : wire C 26 x = true := by
  rw [base C 26 (by decide)]
  simp [inp, List.getD_eq_getElem?_getD]
private theorem at27 (C : Circuit) (x : X) : wire C 27 x = false := by
  rw [base C 27 (by decide)]
  simp [inp, List.getD_eq_getElem?_getD]
theorem shape (C : Circuit) (hm : Monotone2 C) : Shape (wire C) (ors C) (ands C) := by
  intro w
  by_cases hw : w < 26
  · refine Or.inr (Or.inl ⟨⟨w,hw⟩, fun x => ?_⟩)
    rw [base C w (by omega)]
    unfold inp
    rw [List.getD_append _ _ _ _ (by simpa using hw),
      List.getD_eq_getElem _ _ (by simpa using hw)]
    simp only [List.getElem_ofFn]
  by_cases hbase : w < 28
  · rcases (show w = 26 ∨ w = 27 by omega) with rfl | rfl
    · exact Or.inl ⟨_, at26 C⟩
    · exact Or.inl ⟨_, at27 C⟩
  by_cases htop : w < 28 + C.gates.length
  · right; right
    let j := w - 28
    have hj : j < C.gates.length := by dsimp [j]; omega
    have eqw : w = 28 + j := by dsimp [j]; omega
    let g := C.gates[j]
    obtain ⟨hg,hlen⟩ := hm g (List.getElem_mem hj)
    change g.op = GateOp.and ∨ g.op = GateOp.or at hg
    let idx := fun k : ℕ => if k < w then k else 27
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
      · exact ⟨26,by omega,26,by omega, Or.inl ⟨memA op,fun x => by simp [eval x, hin, op, GateOp.eval, at26]⟩⟩
      · exact ⟨27,by omega,27,by omega, Or.inr ⟨memO op,fun x => by simp [eval x, hin, op, GateOp.eval, at27]⟩⟩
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



end PEqualNP.Outside.L_meta_18296_aux.Switch
namespace PEqualNP.Outside.L_meta_18296_aux.Balanced
abbrev W := Fin 26
abbrev E := Fin 52
abbrev X := W → Bool
abbrev pidx (e : E) : Fin 13 := Fin.ofNat 13 (e.val % 13 + ([0,1,3,9] : List ℕ).getD (e.val / 13) 0)
abbrev lidx (e : E) : Fin 13 := Fin.ofNat 13 e.val
abbrev lv (e : E) : W := Fin.castAdd 13 (pidx e)
abbrev rv (e : E) : W := Fin.natAdd 13 (lidx e)
def ep (e : E) : X := fun v => decide (v = lv e ∨ v = rv e)
def dm (m : E) : X := fun v => ([42074634,17056265,1147395,6815755,17048596,34112530,2294790,13631510,34097192,1124388,4589580,27263020,1093712,2248776,9179160,54526040,2179233,4489361,18350129,41951408,4358466,8978722,36700258,16802144,8716932,17957444,6299844,33604288,17433864,35914888,12599688,107904,34867728,4729104,25199376,215808,2634784,9458208,50398752,431616,5261377,18908225,33696832,855041,10522754,37816450,292992,1710082,21037317,8532228,577793,3411973] : List ℕ).getD m.val 0 |>.testBit v.val
end PEqualNP.Outside.L_meta_18296_aux.Balanced
namespace PEqualNP.Outside.L_meta_18296_aux.ColdIncrement
abbrev Pin := Fin 27
abbrev Flag := Fin 52
def positive : Array Nat := #[67117057, 67125250, 67141636, 67174408, 67239952, 67371040, 67633216, 68157568, 69206272, 71303680, 75498496, 83888128, 100667392, 67117058, 67125252, 67141640, 67174416, 67239968, 67371072, 67633280, 68157696, 69206528, 71304192, 75499520, 83890176, 100663297, 67117064, 67125264, 67141664, 67174464, 67240064, 67371264, 67633664, 68158464, 69208064, 71307264, 75497473, 83886082, 100663300, 67117568, 67126272, 67143680, 67178496, 67239937, 67371010, 67633156, 68157448, 69206032, 71303200, 75497536, 83886208, 100663552]
def negative : Array Nat := #[109183498, 84165129, 68256259, 73924619, 84157460, 101221394, 69403654, 80740374, 101206056, 68233252, 71698444, 94371884, 68202576, 69357640, 76288024, 121634904, 69288097, 71598225, 85458993, 109060272, 71467330, 76087586, 103809122, 83911008, 75825796, 85066308, 73408708, 100713152, 84542728, 103023752, 79708552, 67216768, 101976592, 71837968, 92308240, 67324672, 69743648, 76567072, 117507616, 67540480, 72370241, 86017089, 100805696, 67963905, 77631618, 104925314, 67401856, 68818946, 88146181, 75641092, 67686657, 70520837]
def compat : Array Nat := #[42082304, 17063936, 34127872, 1155072, 2310144, 4620288, 9240576, 18481152, 36962304, 6823936, 13647872, 27295744, 54591488, 523, 1046, 2092, 4184, 177, 354, 708, 1416, 2832, 5664, 3137, 6274, 4357, 0]
def on (a : Array Nat) (k : Flag) (i : Pin) : Prop := a[k.val]!.testBit i.val=true
instance (a : Array Nat) (k : Flag) (i : Pin) : Decidable (on a k i) := by unfold on; infer_instance
def rel (i j : Pin) : Prop := compat[i.val]!.testBit j.val=true
instance (i j : Pin) : Decidable (rel i j) := by unfold rel; infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem table : ∀ i j : Pin, rel i j ↔ ∀ m : Flag, ¬(on negative m i ∧ on negative m j) := by decide +kernel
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
    (cold : ∀ m : Flag, ∀ a∈A, ∀ b∈B, ¬(on negative m a ∧ on negative m b)) : F.card ≤ 4 := by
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
end PEqualNP.Outside.L_meta_18296_aux.ColdIncrement
namespace PEqualNP.Outside.L_meta_18296_aux.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def pad (q : Fin 26) : Pin := ⟨q.val, by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem posPin : ∀ e : Flag, ∀ q : Fin 26, on positive e (pad q) ↔ Balanced.ep e q = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem negPin : ∀ e : Flag, ∀ q : Fin 26, on negative e (pad q) ↔ Balanced.dm e q = true := by decide +kernel
theorem posConst : ∀ e : Flag, on positive e 26 := by decide +kernel
set_option maxHeartbeats 0 in
theorem seen : ∀ q : Fin 26, ∃ m : Flag, Balanced.dm m q = true := by decide +kernel

theorem primitive {W O A} (sh : Switch.Shape W O A) (F : Finset Flag) (k : ℕ)
    (quiet : ∀ j ∈ A, j < k → ∀ e ∈ F, W j (Balanced.ep e) = false) :
    ∀ i, i < k → ∃ S : Finset Pin,
      (∀ e ∈ F, W i (Balanced.ep e) = true → ∃ j ∈ S, on positive e j) ∧
      (∀ m : Flag, ∀ j ∈ S, on negative m j → W i (Balanced.dm m) = true) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro ik
    rcases sh i with ⟨c,eqn⟩|⟨q,eqn⟩|⟨a,ha,b,hb,⟨ai,eqn⟩|⟨_,eqn⟩⟩
    · cases c with
      | false =>
        refine ⟨∅, ?_, ?_⟩
        · intro e he active
          rw [eqn] at active
          contradiction
        · simp
      | true =>
        refine ⟨{26}, ?_, ?_⟩
        · intro e _ _
          exact ⟨26, Finset.mem_singleton_self _, posConst e⟩
        · intro m _ _ _
          exact eqn _
    · refine ⟨{pad q}, ?_, ?_⟩
      · intro e _ active
        exact ⟨pad q, Finset.mem_singleton_self _, (posPin e q).mpr ((eqn _).symm.trans active)⟩
      · intro m j hj onj
        obtain rfl := Finset.mem_singleton.mp hj
        exact (eqn _).trans ((negPin m q).mp onj)
    · refine ⟨∅, ?_, ?_⟩
      · intro e he active
        rw [quiet i ai ik e he] at active
        contradiction
      · simp
    · obtain ⟨S,ps,ns⟩ := ih a ha (lt_trans ha ik)
      obtain ⟨T,pt,nt⟩ := ih b hb (lt_trans hb ik)
      refine ⟨S ∪ T, ?_, ?_⟩
      · intro e he active
        rw [eqn,Bool.or_eq_true] at active
        rcases active with hs|ht
        · obtain ⟨j,hj,on⟩ := ps e he hs
          exact ⟨j,Finset.mem_union.mpr (Or.inl hj),on⟩
        · obtain ⟨j,hj,on⟩ := pt e he ht
          exact ⟨j,Finset.mem_union.mpr (Or.inr hj),on⟩
      · intro m j hj hit
        rw [eqn,Bool.or_eq_true]
        rcases Finset.mem_union.mp hj with hs|ht
        · exact Or.inl (ns m j hs hit)
        · exact Or.inr (nt m j ht hit)

theorem atAnd {W O A} (sh : Switch.Shape W O A) (F : Finset Flag) (k a b : ℕ)
    (ha : a < k) (hb : b < k)
    (eqn : ∀ x, W k x = (W a x && W b x))
    (quiet : ∀ j ∈ A, j < k → ∀ e ∈ F, W j (Balanced.ep e) = false)
    (active : ∀ e ∈ F, W k (Balanced.ep e) = true)
    (cold : ∀ m : Flag, W k (Balanced.dm m) = false) : F.card ≤ 4 := by
  obtain ⟨S,ps,ns⟩ := primitive sh F k quiet a ha
  obtain ⟨T,pt,nt⟩ := primitive sh F k quiet b hb
  apply increment F S T
  · intro e he
    have act := active e he
    rw [eqn,Bool.and_eq_true] at act
    obtain ⟨i,hi,vi⟩ := ps e he act.1
    obtain ⟨j,hj,vj⟩ := pt e he act.2
    exact ⟨i,hi,j,hj,vi,vj⟩
  · intro m i hi j hj both
    have act : W k (Balanced.dm m) = true := by
      rw [eqn,Bool.and_eq_true]
      exact ⟨ns m i hi both.1,nt m j hj both.2⟩
    rw [cold m] at act
    contradiction

theorem physical (C : Circuit) (hm : Monotone2 C) (k : ℕ) (hk : k ∈ Switch.ands C)
    (F : Finset Flag)
    (quiet : ∀ j ∈ Switch.ands C, j < k → ∀ e ∈ F, Switch.wire C j (Balanced.ep e) = false)
    (active : ∀ e ∈ F, Switch.wire C k (Balanced.ep e) = true)
    (cold : ∀ m : Flag, Switch.wire C k (Balanced.dm m) = false) : F.card ≤ 4 := by
  classical
  by_cases empty : F = ∅
  · simp [empty]
  obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have sh := Switch.shape C hm
  rcases sh k with ⟨c,eqn⟩|⟨q,eqn⟩|⟨a,ha,b,hb,⟨_,eqn⟩|⟨ho,_⟩⟩
  · have act := active e he
    have off := cold 0
    rw [eqn] at act off
    simp_all
  · obtain ⟨m,hit⟩ := seen q
    have off := cold m
    rw [eqn,hit] at off
    contradiction
  · exact atAnd (Switch.shape C hm) F k a b ha hb eqn quiet active cold
  · obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp (show k ∈ _ from hk)
    obtain ⟨l,hl,el⟩ := Finset.mem_image.mp (show k ∈ _ from ho)
    have jl : j = l := Nat.add_left_cancel (ej.trans el.symm)
    subst l
    exact False.elim ((Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2)
end PEqualNP.Outside.L_meta_18296_aux.ColdIncrement
namespace PEqualNP.Outside.L_meta_18296_aux.ColdIncrement
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem compatiblePins : ∀ i j : Pin, rel i j → rel j i ∧ i.val < 26 ∧ j.val < 26 ∧ i ≠ j := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem endpoints : ∀ e : Flag, ∀ i j : Pin, rel i j → on positive e i → on positive e j →
    (i = pad (Balanced.lv e) ∧ j = pad (Balanced.rv e)) ∨
    (j = pad (Balanced.lv e) ∧ i = pad (Balanced.rv e)) := by decide +kernel

theorem sides (F : Finset Flag) (nonempty : F.Nonempty) (S T : Finset Pin)
    (fresh : ∀ e∈F, ∃ a∈S, ∃ b∈T, on positive e a ∧ on positive e b)
    (cold : ∀ m : Flag, ∀ a∈S, ∀ b∈T, ¬(on negative m a ∧ on negative m b)) :
    ∃ c : Pin, ∃ P : Finset Pin, c.val < 26 ∧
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
end PEqualNP.Outside.L_meta_18296_aux.ColdIncrement
namespace PEqualNP.Outside.L_meta_18296_aux.Switch
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
inductive Lane (w : ℕ) where
  | fixed (b : Bool)
  | input (q : Fin 26)
  | meet (a b : ℕ) (ha : a<w) (hb : b<w)
  | join (a b : ℕ) (ha : a<w) (hb : b<w)

def earlier (w i : ℕ) := if i < w then i else 27
private theorem earlier_lt (w i : ℕ) (hw : 28 ≤ w) : earlier w i < w := by
  unfold earlier
  split <;> omega
def gateLane (w : ℕ) (hw : 28 ≤ w) (g : Gate) : Lane w :=
  let build (a b : ℕ) := if g.op.eval [false,true] then
    Lane.join (earlier w a) (earlier w b) (earlier_lt _ _ hw) (earlier_lt _ _ hw)
  else Lane.meet (earlier w a) (earlier w b) (earlier_lt _ _ hw) (earlier_lt _ _ hw)
  match g.inputs with
  | [] => if g.op.eval [false,true] then build 27 27 else build 26 26
  | [a] => build a a
  | a :: b :: _ => build a b

def lane (C : Circuit) (w : ℕ) : Lane w :=
  if raw : w < 26 then .input ⟨w,raw⟩
  else if head : w < 28 then .fixed (decide (w=26))
  else if valid : w-28 < C.gates.length then gateLane w (by omega) C.gates[w-28]
  else .fixed false

def Legal (C : Circuit) (w : ℕ) : Lane w → Prop
  | .fixed b => ∀ x, wire C w x = b
  | .input q => ∀ x, wire C w x = x q
  | .meet a b _ _ => w ∈ ands C ∧ ∀ x, wire C w x = (wire C a x && wire C b x)
  | .join a b _ _ => w ∈ ors C ∧ ∀ x, wire C w x = (wire C a x || wire C b x)
theorem lane_legal (C : Circuit) (hm : Monotone2 C) (w : ℕ) : Legal C w (lane C w) := by
  by_cases hw : w < 26
  · simp only [lane,dif_pos hw,Legal]
    intro x
    rw [base C w (by omega)]
    unfold inp
    rw [List.getD_append _ _ _ _ (by simpa using hw),
      List.getD_eq_getElem _ _ (by simpa using hw)]
    simp only [List.getElem_ofFn]
  by_cases hbase : w < 28
  · rcases (show w = 26 ∨ w = 27 by omega) with rfl|rfl
    · simpa [lane,Legal] using at26 C
    · simpa [lane,Legal] using at27 C
  have h28 : 28 ≤ w := by omega
  by_cases htop : w < 28+C.gates.length
  · let j := w-28
    have hj : j < C.gates.length := by dsimp [j]; omega
    have eqw : w = 28+j := by dsimp [j]; omega
    let g := C.gates[j]
    have valid : w-28 < C.gates.length := hj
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
      · have d : earlier w 26 = 26 := by simp [earlier,show 26<w by omega]
        simpa [gateLane,hin,op,GateOp.eval,Legal,d] using
            (show w∈ands C ∧ ∀ x, wire C w x = (wire C 26 x && wire C 26 x) from
              ⟨memA op,fun x => by simp [eval x,hin,op,GateOp.eval,at26]⟩)
      · have d : earlier w 27 = 27 := by simp [earlier,show 27<w by omega]
        simpa [gateLane,hin,op,GateOp.eval,Legal,d] using
          (show w∈ors C ∧ ∀ x, wire C w x = (wire C 27 x || wire C 27 x) from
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
  · have hj : ¬ w - 28 < C.gates.length := by omega
    simp only [lane,dif_neg hw,dif_neg hbase,dif_neg hj,Legal]
    exact fun x => wires_getD_ge C (inp x) w (by rw [inplen]; omega)
end PEqualNP.Outside.L_meta_18296_aux.Switch
namespace PEqualNP.Outside.L_meta_18296_aux.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def raw (C : Circuit) (w : ℕ) : Finset Pin :=
  match Switch.lane C w with
  | .fixed b => if b then {26} else ∅
  | .input q => {pad q}
  | .meet .. => ∅
  | .join a b _ _ => raw C a ∪ raw C b
termination_by w

theorem raw_sufficient (C : Circuit) (hm : Monotone2 C) :
    ∀ w, ∀ m : Flag, ∀ j ∈ raw C w, on negative m j → Switch.wire C w (Balanced.dm m) = true := by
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
      exact ⟨26,by simp,posConst e⟩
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


def bad (i j : Pin) : Switch.X := fun q => decide (pad q=i ∨ pad q=j)
def clean (C : Circuit) (w : ℕ) : Prop :=
  ∀ i j : Pin, ¬rel i j → Switch.wire C w (bad i j)=false
theorem noLoop : ∀ q : Pin, ¬rel q q := by decide +kernel
theorem atomOn (i j t : Pin) (hit : t=i ∨ t=j) :
    t=26 ∨ ∃ q : Fin 26, t=pad q ∧ bad i j q=true := by
  by_cases h : t.val < 26
  · let q : Fin 26 := ⟨t.val,h⟩
    have e : t=pad q := Fin.ext rfl
    exact Or.inr ⟨q,e,by simpa [bad,← e] using hit⟩
  · left; apply Fin.ext; change t.val=26; omega

theorem rawAt (C : Circuit) (hm : Monotone2 C) (x : Switch.X) :
    ∀ w, ∀ t∈raw C w, (t=26 ∨ ∃ q : Fin 26, t=pad q ∧ x q=true) →
      Switch.wire C w x=true := by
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
      | true => exact fun _ _ _ => eqn x
    | input q =>
      rw [h] at eqn
      intro t ht atom
      obtain rfl := Finset.mem_singleton.mp ht
      rcases atom with he|⟨r,he,hr⟩
      · have e := congrArg Fin.val he
        change q.val=26 at e
        omega
      · have qe : q=r := Fin.ext (congrArg Fin.val he)
        exact (eqn x).trans (qe ▸ hr)
    | meet a b ha hb => simp
    | join a b ha hb =>
      rw [h] at eqn
      intro j hj hit
      rw [eqn.2,Bool.or_eq_true]
      rcases Finset.mem_union.mp hj with left|right
      · exact Or.inl (ih a ha j left hit)
      · exact Or.inr (ih b hb j right hit)

theorem armsCompatible (C : Circuit) (hm : Monotone2 C) (w a b : ℕ)
    (gate : ∀ x, Switch.wire C w x=(Switch.wire C a x && Switch.wire C b x))
    (hc : clean C w) : ∀i∈raw C a, ∀j∈raw C b, rel i j := by
  intro i hi j hj
  by_contra dirty
  have vi:=rawAt C hm (bad i j) a i hi (atomOn i j i (Or.inl rfl))
  have vj:=rawAt C hm (bad i j) b j hj (atomOn i j j (Or.inr rfl))
  have no:=hc i j dirty
  rw [gate,vi,vj] at no
  contradiction
theorem productive (C : Circuit) (hm : Monotone2 C) (k : ℕ) (hk : k ∈ Switch.ands C)
    (F : Finset Flag) (nonempty : F.Nonempty)
    (quiet : ∀ j ∈ Switch.ands C, j < k → ∀ e ∈ F, Switch.wire C j (Balanced.ep e) = false)
    (active : ∀ e ∈ F, Switch.wire C k (Balanced.ep e) = true)
    (cold : clean C k) :
    ∃ a b : ℕ, ∃ ha : a<k, ∃ hb : b<k, Switch.lane C k = .meet a b ha hb ∧
    ∃ c : Pin, ∃ P : Finset Pin, c.val < 26 ∧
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
    have diff := (eqn (bad 0 0)).symm.trans (cold 0 0 (by decide))
    rw [eqv] at diff
    contradiction
  | input q =>
    rw [h] at eqn
    have off := cold (pad q) (pad q) (noLoop _)
    rw [eqn] at off
    simp [bad] at off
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
      exact (table i j).mp (armsCompatible C hm k a b eqn.2 cold i hi j hj) m both

end PEqualNP.Outside.L_meta_18296_aux.ColdIncrement
namespace PEqualNP.Outside.L_meta_18296_aux.Anchor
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
end PEqualNP.Outside.L_meta_18296_aux.Anchor
namespace PEqualNP.Outside.L_meta_18296_aux.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch
def simple (s : Finset Pin) : Prop := s.card≤1 ∧ 26∉s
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
  have na : (26:Pin)∉A := by
    intro ht
    have := (compatiblePins _ _ (comp _ ht _ hb)).2.1
    change 26 < 26 at this
    omega
  have nb : (26:Pin)∉B := by
    intro ht
    have := (compatiblePins _ _ (comp _ ha _ ht)).2.2.1
    change 26 < 26 at this
    omega
  by_cases sm : A.card≤1
  · exact Or.inl ⟨sm,na⟩
  obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp (Nat.lt_of_not_ge sm)
  have both : B ⊆ (Finset.univ.filter fun q : Pin=>rel x q ∧ rel y q) :=
    fun q hq=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,comp _ hx _ hq,comp _ hy _ hq⟩
  exact Or.inr ⟨(Finset.card_le_card both).trans (common _ _ ne),nb⟩

def diag (j : Fin 13) : Balanced.E := ⟨j.val,by omega⟩
def matched (C : Circuit) (w : ℕ) : Finset (Fin 13) :=
  Finset.univ.filter fun j=>wire C w (Balanced.ep (diag j))=true
def chosen (C : Circuit) (w : ℕ) := if simple (raw C w) then matched C w else ∅
set_option maxHeartbeats 0 in
theorem distinct_diagonal : ∀ q : Fin 26,
    ((Finset.univ : Finset (Fin 13)).filter fun j=>Balanced.ep (diag j) q=true).card≤1 := by decide +kernel

theorem parentSimple {s t : Finset Pin} (sub : s⊆t) (good : simple t) : simple s :=
  ⟨(Finset.card_le_card sub).trans good.1,fun h=>good.2 (sub h)⟩

theorem matchAdmission (C : Circuit) (hm : Monotone2 C)
    (cold : ∀w∈ands C, clean C w) :
    Anchor.Admission (chosen C) ((ors C).filter fun w=>simple (raw C w)) := by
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
        simp [chosen,ok,empty]
      | true =>
        have r : raw C w={26} := by rw [raw,h]; rfl
        exact False.elim (ok.2 (r ▸ Finset.mem_singleton_self _))
    | input q =>
      rw [h] at eqn
      change ∀ x, wire C w x = x q at eqn
      left
      simpa [chosen,ok,matched,eqn] using distinct_diagonal q
    | meet a b ha hb =>
      rw [h] at eqn
      have comp := armsCompatible C hm w a b eqn.2 (cold w eqn.1)
      have sub (j : Fin 13) (hj : j∈matched C w) :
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
  · exact Or.inl (by simp [chosen,ok])

theorem twelveSimple (C : Circuit) (hm : Monotone2 C)
    (cold : ∀w∈ands C, clean C w)
    (v : ℕ) (g : simple (raw C v)) (hit : ∀j,wire C v (Balanced.ep (diag j))=true) :
    12≤((ors C).filter fun w=>simple (raw C w)).card := by
  classical
  have top : chosen C v=Finset.univ := by ext j; simp [chosen,g,matched,hit]
  have h:=Anchor.many (chosen C) _ (matchAdmission C hm cold) (0:Fin 13) {v} (v+1)
    (by intro i hi; obtain rfl:=Finset.mem_singleton.mp hi; omega)
  simp [top] at h
  omega
end PEqualNP.Outside.L_meta_18296_aux.ColdIncrement
namespace PEqualNP.Outside.L_meta_18296_aux.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch
def neighbor (c : Pin) := Finset.univ.filter fun p=>rel c p
def key (point : Bool) (e : Flag) := if point then pad (Balanced.lv e) else pad (Balanced.rv e)
def val (point : Bool) (e : Flag) := if point then pad (Balanced.rv e) else pad (Balanced.lv e)
set_option maxHeartbeats 0 in
theorem injectFlag : ∀ b : Bool, ∀ e f : Flag, key b e = key b f → val b e = val b f → e=f := by decide +kernel
theorem shores : ∀ e : Flag, (pad (Balanced.lv e)).val < 13 ∧ ¬ (pad (Balanced.rv e)).val < 13 := by decide +kernel
theorem bindKey (c p : Pin) (e : Flag)
    (h : (c=pad (Balanced.lv e) ∧ p=pad (Balanced.rv e)) ∨
         (p=pad (Balanced.lv e) ∧ c=pad (Balanced.rv e))) :
    key (decide (c.val<13)) e=c ∧ val (decide (c.val<13)) e=p := by
  rcases h with ⟨q,t⟩|⟨t,q⟩
  · rw [q,t,show decide ((pad (Balanced.lv e)).val < 13) = true from decide_eq_true (shores e).1]
    exact ⟨rfl,rfl⟩
  · rw [q,t,show decide ((pad (Balanced.rv e)).val < 13) = false from decide_eq_false (shores e).2]
    exact ⟨rfl,rfl⟩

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
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem chargedRaw {Pin Flag : Type} [Fintype Pin] [Fintype Flag] [DecidableEq Pin] [DecidableEq Flag]
    (seed : Pin) (pick : Pin→Bool) (neighbor : Pin→Finset Pin)
    (codegree : ∀c d, c≠d → (neighbor c ∩ neighbor d).card≤1)
    (key val : Bool→Flag→Pin)
    (injectFlag : ∀ b e f, key b e=key b f → val b e=val b f → e=f)
    (P : ℕ→Finset Pin) (O A : Finset ℕ) (graph : Anchor.primitiveGraph P O) (owner : Flag→ℕ)
    (center : ℕ→Pin) (arm : ℕ→ℕ)
    (paid : ∀e, owner e∈A)
    (inside : ∀e, P (arm (owner e)) ⊆ neighbor (center (owner e)))
    (touch : ∀e, key (pick (center (owner e))) e=center (owner e) ∧
                  val (pick (center (owner e))) e ∈ P (arm (owner e))) :
    (Finset.univ : Finset Flag).card ≤ A.card + (O.filter fun w=>2≤(P w).card).card := by
  classical
  let jobs := (Finset.univ : Finset Flag).image owner
  let assigned := fun (c:Pin)=>(Finset.univ : Finset Flag).filter fun e=>center (owner e)=c
  let gs := fun (c:Pin)=>jobs.filter (fun g=>center g=c)
  let charge := fun (c:Pin)=>Anchor.multi P O (neighbor c)
  have byCenter (c : Pin) : (assigned c).card ≤ (charge c).card + (gs c).card := by
    let r := (gs c).image arm
    let b := pick c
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
      r (r.sup id + 1) seed (fun i hi=>Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)) enclosed
    calc
      (assigned c).card = ((assigned c).image (val b)).card := (Finset.card_image_of_injOn inj).symm
      _ ≤ (r.biUnion P).card := Finset.card_le_card reach
      _ ≤ (charge c).card+r.card := bound
      _ ≤ (charge c).card+(gs c).card := Nat.add_le_add_left Finset.card_image_le _
  have split : (Finset.univ.biUnion charge).card=∑ c:Pin,(charge c).card := by
    rw [Finset.card_biUnion (by
      intro c _ d _ ne
      apply Anchor.separate
      exact codegree c d ne)]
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
  have flags : (∑ c:Pin,(assigned c).card)=(Finset.univ : Finset Flag).card := by
    exact fibers Finset.univ (fun e:Flag=>center (owner e))
  have gsSize : (∑ c:Pin,(gs c).card)=jobs.card := fibers jobs center
  rw [Finset.sum_add_distrib,flags,gsSize,←split] at total
  have jc:=Finset.card_le_card jsub
  have oc:=Finset.card_le_card sub
  omega
end PEqualNP.Outside.L_meta_18296_aux.ColdIncrement

namespace PEqualNP.Outside.L_meta_18296_aux.Switch
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
theorem classified (C : Circuit) : (ors C).card + (ands C).card = C.size := by
  classical
  let q (j : ℕ) := (gateAt C j).op.eval [false,true] = true
  have inj : Function.Injective ((28+·) : ℕ → ℕ) := fun _ _ h => Nat.add_left_cancel h
  unfold ors ands
  rw [Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ inj]
  exact (Finset.card_filter_add_card_filter_not (s:=Finset.range C.size) q).trans (by simp)
end PEqualNP.Outside.L_meta_18296_aux.Switch
namespace PEqualNP.Outside.L_meta_18296_aux.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch
theorem learnedScalar (C : Circuit) (hm : Monotone2 C) (v : ℕ)
    (E : ∀e:Flag, ∃ w, w∈ands C ∧ wire C w (Balanced.ep e)=true)
    (rootSimple : simple (raw C v))
    (all : ∀e:Flag,wire C v (Balanced.ep e)=true)
    (cold : ∀w∈ands C, clean C w) : 64≤C.size := by
  classical
  let owner (e : Flag) := Nat.find (E e)
  have learn (e : Flag) : owner e∈ands C ∧ wire C (owner e) (Balanced.ep e)=true := Nat.find_spec (E e)
  let fresh := fun (k : ℕ)=>(Finset.univ : Finset Flag).filter (fun e=>owner e=k)
  have select (k : ℕ) : ∃ c : Pin, ∃ t : ℕ, ∀ e : Flag, owner e=k →
      raw C t ⊆ neighbor c ∧ key (decide (c.val<13)) e=c ∧ val (decide (c.val<13)) e∈raw C t := by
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
          raw C t ⊆ neighbor c ∧ key (decide (c.val<13)) f=c ∧ val (decide (c.val<13)) f∈raw C t := by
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
  have deg (c d : Pin) (ne : c≠d) : (neighbor c ∩ neighbor d).card≤1 := by
    have e : neighbor c ∩ neighbor d = Finset.univ.filter (fun q : Pin => rel c q ∧ rel d q) := by
      ext q
      simp [neighbor]
    rw [e]
    exact common c d ne
  have large:=chargedRaw (0:Pin) (fun c : Pin=>decide (c.val<13)) neighbor deg key val injectFlag (raw C) (ors C) (ands C) (rawGraph C hm) owner centers arms (fun e=>(learn e).1)
    (fun e=>(cert (owner e) e rfl).1) (fun e=>(cert (owner e) e rfl).2)
  have small:=twelveSimple C hm cold v rootSimple (fun j=>all (diag j))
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
  have many : 52≤(ands C).card+M.card := by simpa [Flag,M] using large
  change 12≤T.card at small
  have size:=classified C
  omega
set_option maxHeartbeats 0 in
theorem seenOnRows : ∀q : Pin, ∃m : Flag, on negative m q := by decide +kernel

theorem allColdScalar (C : Circuit) (hm : Monotone2 C) (v : ℕ)
    (all : ∀e:Flag,wire C v (Balanced.ep e)=true)
    (zero : ∀m:Flag,wire C v (Balanced.dm m)=false)
    (cold : ∀w∈ands C, clean C w) : 64≤C.size := by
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
end PEqualNP.Outside.L_meta_18296_aux.ColdIncrement
