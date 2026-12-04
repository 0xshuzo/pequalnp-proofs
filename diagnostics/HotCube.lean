import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743_aux.Switch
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

abbrev V := Fin 42
abbrev X := V → Bool
def inp (x : X) := List.ofFn x ++ [true,false]
def wire (C : Circuit) (i : ℕ) (x : X) := (C.wires (inp x)).getD i false
def ors (C : Circuit) : Finset ℕ := ((Finset.range C.size).filter fun j =>
  (gateAt C j).op.eval [false,true]).image (44 + ·)
def ands (C : Circuit) : Finset ℕ := ((Finset.range C.size).filter fun j =>
  ¬(gateAt C j).op.eval [false,true]=true).image (44 + ·)
def Shape (W : ℕ → X → Bool) (O A : Finset ℕ) := ∀ w,
  (∃ b : Bool, ∀ x, W w x = b) ∨ (∃ i : V, ∀ x, W w x = x i) ∨
  ∃ a < w, ∃ b < w, (w ∈ A ∧ ∀ x, W w x = (W a x && W b x)) ∨
    w ∈ O ∧ ∀ x, W w x = (W a x || W b x)

private theorem inplen (x : X) : (inp x).length = 44 := by simp [inp]
private theorem base (C : Circuit) (w : ℕ) (hw : w < 44) (x : X) :
    wire C w x = (inp x).getD w false := wires_getD_input _ _ _ (by rw [inplen]; exact hw)
private theorem at42 (C : Circuit) (x : X) : wire C 42 x = true := by
  rw [base C 42 (by decide)]
  simp [inp, List.getD_eq_getElem?_getD]
private theorem at43 (C : Circuit) (x : X) : wire C 43 x = false := by
  rw [base C 43 (by decide)]
  simp [inp, List.getD_eq_getElem?_getD]
end PEqualNP.Outside.L_meta_9743_aux.Switch
namespace PEqualNP.Outside.L_meta_9743_aux.Balanced
abbrev W := Fin 42
abbrev E := Fin 104
abbrev X := W → Bool
def cells : Array (Fin 42 × Fin 42) := #[(0,26), (1,27), (2,28), (3,29), (4,30), (5,31), (6,32), (7,33), (8,34), (9,35), (10,36), (11,37), (12,38), (13,39), (14,40), (15,41), (16,21), (17,22), (18,23), (19,24), (20,25), (0,28), (1,29), (2,30), (3,31), (4,32), (5,33), (6,34), (7,35), (8,36), (9,37), (10,38), (11,39), (12,40), (13,41), (14,21), (15,22), (16,23), (17,24), (18,25), (19,26), (20,27), (0,38), (1,39), (2,40), (3,41), (4,21), (5,22), (6,23), (7,24), (8,25), (9,26), (10,27), (11,28), (12,29), (13,30), (14,31), (15,32), (16,33), (17,34), (18,35), (19,36), (20,37), (0,41), (1,21), (2,22), (3,23), (4,24), (5,25), (6,26), (7,27), (8,28), (9,29), (10,30), (11,31), (12,32), (13,33), (14,34), (15,35), (16,36), (17,37), (18,38), (19,39), (20,40), (1,22), (2,23), (3,24), (4,25), (5,26), (6,27), (7,28), (8,29), (9,30), (10,31), (11,32), (12,33), (13,34), (14,35), (15,36), (16,37), (17,38), (18,39), (19,40), (20,41)]
def lv (e : E) : W := cells[e.val]!.1
def rv (e : E) : W := cells[e.val]!.2
def ep (e : E) : X := fun v => decide (v = lv e ∨ v = rv e)
end PEqualNP.Outside.L_meta_9743_aux.Balanced
namespace PEqualNP.Outside.L_meta_9743_aux.ColdIncrement
abbrev Pin := Fin 43
abbrev Flag := Fin 104
def positive : Array Nat := #[4398113619969, 4398180728834, 4398314946564, 4398583382024, 4399120252944, 4400193994784, 4402341478464, 4406636445824, 4415226380544, 4432406249984, 4466765988864, 4535485466624, 4672924422144, 4947802333184, 5497558155264, 6597069799424, 4398048673792, 4398050836480, 4398055161856, 4398063812608, 4398081114112, 4398314946561, 4398583382018, 4399120252932, 4400193994760, 4402341478416, 4406636445728, 4415226380352, 4432406249600, 4466765988096, 4535485465088, 4672924419072, 4947802327040, 5497558142976, 6597069774848, 4398048624640, 4398050738176, 4398054965248, 4398063419392, 4398080327680, 4398114144256, 4398181777408, 4672924418049, 4947802324994, 5497558138884, 6597069766664, 4398048608272, 4398050705440, 4398054899776, 4398063288448, 4398080065792, 4398113620480, 4398180729856, 4398314948608, 4398583386112, 4399120261120, 4400194011136, 4402341511168, 4406636511232, 4415226511360, 4432406511616, 4466766512128, 4535486513152, 6597069766657, 4398048608258, 4398050705412, 4398054899720, 4398063288336, 4398080065568, 4398113620032, 4398180728960, 4398314946816, 4398583382528, 4399120253952, 4400193996800, 4402341482496, 4406636453888, 4415226396672, 4432406282240, 4466766053376, 4535485595648, 4672924680192, 4947802849280, 5497559187456, 4398050705410, 4398054899716, 4398063288328, 4398080065552, 4398113620000, 4398180728896, 4398314946688, 4398583382272, 4399120253440, 4400193995776, 4402341480448, 4406636449792, 4415226388480, 4432406265856, 4466766020608, 4535485530112, 4672924549120, 4947802587136, 5497558663168, 6597070815232]
def compat : Array Nat := #[2474236706816, 550433193984, 1100866387968, 2201732775936, 5421137920, 10842275840, 21684551680, 43369103360, 86738206720, 173476413440, 346952826880, 693905653760, 1387811307520, 2775622615040, 1153200816128, 2306401632256, 214758850560, 429517701120, 859035402240, 1718070804480, 3436141608960, 81938, 163878, 327756, 655512, 1311024, 524897, 1049794, 2437, 4874, 9748, 19496, 38992, 77984, 155968, 311936, 623872, 1247744, 398337, 796674, 1593348, 1089545, 0]
def on (a : Array Nat) (k : Flag) (i : Pin) : Prop := a[k.val]!.testBit i.val=true
instance (a : Array Nat) (k : Flag) (i : Pin) : Decidable (on a k i) := by unfold on; infer_instance
def rel (i j : Pin) : Prop := compat[i.val]!.testBit j.val=true
instance (i j : Pin) : Decidable (rel i j) := by unfold rel; infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem common : ∀ a b : Pin, a ≠ b → ((Finset.univ : Finset Pin).filter fun c => rel a c ∧ rel b c).card ≤ 1 := by decide +kernel
-- namespace PEqualNP.Outside.L_meta_9743_aux.ColdIncrement
def pad (q : Fin 42) : Pin := ⟨q.val, by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem posPin : ∀ e : Flag, ∀ q : Fin 42, on positive e (pad q) ↔ Balanced.ep e q = true := by decide +kernel
theorem posConst : ∀ e : Flag, on positive e 42 := by decide +kernel
-- namespace PEqualNP.Outside.L_meta_9743_aux.ColdIncrement
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem compatiblePins : ∀ i j : Pin, rel i j → rel j i ∧ i.val < 42 ∧ j.val < 42 ∧ i ≠ j := by decide +kernel
set_option maxHeartbeats 0 in
theorem pinOn : ∀ e : Flag, ∀ i : Pin, on positive e i ↔
      i=pad (Balanced.lv e) ∨ i=pad (Balanced.rv e) ∨ i=42 := by decide +kernel
theorem endpoints : ∀ e : Flag, ∀ i j : Pin, rel i j → on positive e i → on positive e j →
    (i = pad (Balanced.lv e) ∧ j = pad (Balanced.rv e)) ∨
    (j = pad (Balanced.lv e) ∧ i = pad (Balanced.rv e)) := by
  intro e i j h hi hj
  obtain ⟨_,bi,bj,ne⟩ := compatiblePins i j h
  have ni : i ≠ 42 := by intro z; subst i; exact (by decide : ¬(42:Pin).val < 42) bi
  have nj : j ≠ 42 := by intro z; subst j; exact (by decide : ¬(42:Pin).val < 42) bj
  rcases (pinOn e i).mp hi with il | ir | ic <;>
    rcases (pinOn e j).mp hj with jl | jr | jc <;> aesop
theorem sides (F : Finset Flag) (nonempty : F.Nonempty) (S T : Finset Pin)
    (fresh : ∀ e∈F, ∃ a∈S, ∃ b∈T, on positive e a ∧ on positive e b)
    (complete : ∀ i∈S, ∀ j∈T, rel i j) :
    ∃ c : Pin, ∃ P : Finset Pin, c.val < 42 ∧
      ((S = {c} ∧ T = P) ∨ (T = {c} ∧ S = P)) ∧
      (∀ j∈P, rel c j) ∧
      (∀ e∈F, ∃ j∈P, (c = pad (Balanced.lv e) ∧ j = pad (Balanced.rv e)) ∨
                      (j = pad (Balanced.lv e) ∧ c = pad (Balanced.rv e))) := by
  classical
  obtain ⟨e,he⟩ := nonempty
  obtain ⟨a,ha,b,hb,_,_⟩ := fresh e he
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
end PEqualNP.Outside.L_meta_9743_aux.ColdIncrement
namespace PEqualNP.Outside.L_meta_9743_aux.Switch
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
inductive Lane (w : ℕ) where
  | fixed (b : Bool)
  | input (q : Fin 42)
  | meet (a b : ℕ) (ha : a<w) (hb : b<w)
  | join (a b : ℕ) (ha : a<w) (hb : b<w)

def earlier (w i : ℕ) := if i < w then i else 43
private theorem earlier_lt (w i : ℕ) (hw : 44 ≤ w) : earlier w i < w := by
  unfold earlier
  split <;> omega
def gateLane (w : ℕ) (hw : 44 ≤ w) (g : Gate) : Lane w :=
  let build (a b : ℕ) := if g.op.eval [false,true] then
    Lane.join (earlier w a) (earlier w b) (earlier_lt _ _ hw) (earlier_lt _ _ hw)
  else Lane.meet (earlier w a) (earlier w b) (earlier_lt _ _ hw) (earlier_lt _ _ hw)
  match g.inputs with
  | [] => if g.op.eval [false,true] then build 43 43 else build 42 42
  | [a] => build a a
  | a :: b :: _ => build a b

def lane (C : Circuit) (w : ℕ) : Lane w :=
  if raw : w < 42 then .input ⟨w,raw⟩
  else if head : w < 44 then .fixed (decide (w=42))
  else if valid : w-44 < C.gates.length then gateLane w (by omega) C.gates[w-44]
  else .fixed false

def Legal (C : Circuit) (w : ℕ) : Lane w → Prop
  | .fixed b => ∀ x, wire C w x = b
  | .input q => ∀ x, wire C w x = x q
  | .meet a b _ _ => w ∈ ands C ∧ ∀ x, wire C w x = (wire C a x && wire C b x)
  | .join a b _ _ => w ∈ ors C ∧ ∀ x, wire C w x = (wire C a x || wire C b x)
theorem lane_legal (C : Circuit) (hm : Monotone2 C) (w : ℕ) : Legal C w (lane C w) := by
  by_cases hw : w < 42
  · simp only [lane,dif_pos hw,Legal]
    intro x
    rw [base C w (by omega)]
    unfold inp
    rw [List.getD_append _ _ _ _ (by simpa using hw),
      List.getD_eq_getElem _ _ (by simpa using hw)]
    simp only [List.getElem_ofFn]
  by_cases hbase : w < 44
  · rcases (show w = 42 ∨ w = 43 by omega) with rfl|rfl
    · simpa [lane,Legal] using at42 C
    · simpa [lane,Legal] using at43 C
  have h28 : 44 ≤ w := by omega
  by_cases htop : w < 44+C.gates.length
  · let j := w-44
    have hj : j < C.gates.length := by dsimp [j]; omega
    have eqw : w = 44+j := by dsimp [j]; omega
    let g := C.gates[j]
    have valid : w-44 < C.gates.length := hj
    have ident : lane C w = gateLane w h28 g := by simp [lane,hw,hbase,valid,g,j]
    rw [ident]
    obtain ⟨hg,hlen⟩ := hm g (List.getElem_mem hj)
    change g.op = GateOp.and ∨ g.op = GateOp.or at hg
    have get (x : X) (k : ℕ) :
        ((C.gates.take j).foldl stepWire (inp x)).getD k false = wire C (earlier w k) x := by
      by_cases h : k < w
      · simp only [earlier, ite_eq_left h, wire]
        exact wires_getD_take_eq C (inp x) j k (by omega) (by rw [inplen]; omega)
      · simp only [earlier, ite_eq_right h, at43]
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
      · have d : earlier w 42 = 42 := by simp [earlier,show 42<w by omega]
        simpa [gateLane,hin,op,GateOp.eval,Legal,d] using
            (show w∈ands C ∧ ∀ x, wire C w x = (wire C 42 x && wire C 42 x) from
              ⟨memA op,fun x => by simp [eval x,hin,op,GateOp.eval,at42]⟩)
      · have d : earlier w 43 = 43 := by simp [earlier,show 43<w by omega]
        simpa [gateLane,hin,op,GateOp.eval,Legal,d] using
          (show w∈ors C ∧ ∀ x, wire C w x = (wire C 43 x || wire C 43 x) from
            ⟨memO op,fun x => by simp [eval x,hin,op,GateOp.eval,at43]⟩)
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
  · have hj : ¬ w - 44 < C.gates.length := by omega
    simp only [lane,dif_neg hw,dif_neg hbase,dif_neg hj,Legal]
    exact fun x => wires_getD_ge C (inp x) w (by rw [inplen]; omega)
end PEqualNP.Outside.L_meta_9743_aux.Switch
namespace PEqualNP.Outside.L_meta_9743_aux.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def raw (C : Circuit) (w : ℕ) : Finset Pin :=
  match Switch.lane C w with
  | .fixed b => if b then {42} else ∅
  | .input q => {pad q}
  | .meet .. => ∅
  | .join a b _ _ => raw C a ∪ raw C b
termination_by w

def MeetAt (C : Circuit) (w : ℕ) := ∃ a b, ∃ ha : a<w, ∃ hb : b<w,
  Switch.lane C w = .meet a b ha hb
def PrimitiveClean (C : Circuit) := ∀ w a b (ha : a<w) (hb : b<w),
  Switch.lane C w = .meet a b ha hb → ∀ i∈raw C a, ∀ j∈raw C b, rel i j
def OneFlag (C : Circuit) (w : ℕ) := ∀ e f : Flag,
  Switch.wire C w (Balanced.ep e)=true → Switch.wire C w (Balanced.ep f)=true → e=f
def Relaxed (C : Circuit) := ∀ w a b (ha : a<w) (hb : b<w),
  Switch.lane C w = .meet a b ha hb →
    (∀ i∈raw C a, ∀ j∈raw C b, rel i j) ∨ OneFlag C w
theorem raw_necessary (C : Circuit) (hm : Monotone2 C) (k : ℕ) (e : Flag)
    (quiet : ∀ j, MeetAt C j → j<k → Switch.wire C j (Balanced.ep e) = false) :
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
      exact ⟨42,by simp,posConst e⟩
    | input q =>
      rw [h] at eqn
      exact ⟨pad q,Finset.mem_singleton_self _,(posPin e q).mpr ((eqn _).symm.trans hit)⟩
    | meet a b ha hb =>
      rw [h] at eqn
      rw [quiet w ⟨a,b,ha,hb,h⟩ wk] at hit
      contradiction
    | join a b ha hb =>
      rw [h] at eqn
      rw [eqn.2,Bool.or_eq_true] at hit
      rcases hit with left|right
      · obtain ⟨j,hj,t⟩ := ih a ha (lt_trans ha wk) left
        exact ⟨j,Finset.mem_union.mpr (Or.inl hj),t⟩
      · obtain ⟨j,hj,t⟩ := ih b hb (lt_trans hb wk) right
        exact ⟨j,Finset.mem_union.mpr (Or.inr hj),t⟩

theorem productive (C : Circuit) (hm : Monotone2 C) (k : ℕ) (hk : MeetAt C k)
    (F : Finset Flag) (nonempty : F.Nonempty)
    (quiet : ∀ j, MeetAt C j → j < k → ∀ e ∈ F, Switch.wire C j (Balanced.ep e) = false)
    (active : ∀ e ∈ F, Switch.wire C k (Balanced.ep e) = true)
    (cold : ∀ a b (ha : a<k) (hb : b<k), Switch.lane C k = .meet a b ha hb →
                ∀ i∈raw C a, ∀ j∈raw C b, rel i j) :
    ∃ a b : ℕ, ∃ ha : a<k, ∃ hb : b<k, Switch.lane C k = .meet a b ha hb ∧
    ∃ c : Pin, ∃ P : Finset Pin, c.val < 42 ∧
      ((raw C a = {c} ∧ raw C b = P) ∨ (raw C b = {c} ∧ raw C a = P)) ∧
      (∀ j∈P, rel c j) ∧
      (∀ e∈F, ∃ j∈P, (c = pad (Balanced.lv e) ∧ j = pad (Balanced.rv e)) ∨
                      (j = pad (Balanced.lv e) ∧ c = pad (Balanced.rv e))) := by
  obtain ⟨e,he⟩ := nonempty
  obtain ⟨a,b,ha,hb,h⟩ := hk
  have eqn := Switch.lane_legal C hm k
  rw [h] at eqn
  refine ⟨a,b,ha,hb,h,?_⟩
  apply sides F ⟨e,he⟩ (raw C a) (raw C b)
  · intro f hf
    have act := active f hf
    rw [eqn.2,Bool.and_eq_true] at act
    have silent := fun j hj lt => quiet j hj lt f hf
    obtain ⟨i,hi,vi⟩ := raw_necessary C hm k f silent a ha act.1
    obtain ⟨j,hj,vj⟩ := raw_necessary C hm k f silent b hb act.2
    exact ⟨i,hi,j,hj,vi,vj⟩
  · exact cold a b ha hb h
end PEqualNP.Outside.L_meta_9743_aux.ColdIncrement
namespace PEqualNP.Outside.L_meta_9743_aux.Anchor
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
end PEqualNP.Outside.L_meta_9743_aux.Anchor
namespace PEqualNP.Outside.L_meta_9743_aux.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch
def simple (s : Finset Pin) : Prop := s.card≤1 ∧ 42∉s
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
  have na : (42:Pin)∉A := by
    intro ht
    have := (compatiblePins _ _ (comp _ ht _ hb)).2.1
    change 42 < 42 at this
    omega
  have nb : (42:Pin)∉B := by
    intro ht
    have := (compatiblePins _ _ (comp _ ha _ ht)).2.2.1
    change 42 < 42 at this
    omega
  by_cases sm : A.card≤1
  · exact Or.inl ⟨sm,na⟩
  obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp (Nat.lt_of_not_ge sm)
  have both : B ⊆ (Finset.univ.filter fun q : Pin=>rel x q ∧ rel y q) :=
    fun q hq=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,comp _ hx _ hq,comp _ hy _ hq⟩
  exact Or.inr ⟨(Finset.card_le_card both).trans (common _ _ ne),nb⟩

def diag (j : Fin 21) : Balanced.E := ⟨j.val,by omega⟩
def matched (C : Circuit) (w : ℕ) : Finset (Fin 21) :=
  Finset.univ.filter fun j=>wire C w (Balanced.ep (diag j))=true
def chosen (C : Circuit) (w : ℕ) := if simple (raw C w) then matched C w else ∅
set_option maxHeartbeats 0 in
theorem distinct_diagonal : ∀ q : Fin 42,
    ((Finset.univ : Finset (Fin 21)).filter fun j=>Balanced.ep (diag j) q=true).card≤1 := by decide +kernel

theorem parentSimple {s t : Finset Pin} (sub : s⊆t) (good : simple t) : simple s :=
  ⟨(Finset.card_le_card sub).trans good.1,fun h=>good.2 (sub h)⟩

theorem diagInjective : Function.Injective diag := by
  intro i j h
  exact Fin.ext (congrArg (fun z : Flag=>z.val) h)
theorem rawInput (C : Circuit) (q : Fin 42) : raw C q.val = {pad q} := by
  rw [raw]
  simp [Switch.lane,q.isLt]
set_option maxHeartbeats 0 in
theorem actualFlags : ∀ e : Flag,
  rel (pad (Balanced.lv e)) (pad (Balanced.rv e)) := by decide +kernel
theorem matchAdmission (C : Circuit) (hm : Monotone2 C)
    (cold : Relaxed C) :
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
        have r : raw C w={42} := by rw [raw,h]; rfl
        exact False.elim (ok.2 (r ▸ Finset.mem_singleton_self _))
    | input q =>
      rw [h] at eqn
      change ∀ x, wire C w x = x q at eqn
      left
      simpa [chosen,ok,matched,eqn] using distinct_diagonal q
    | meet a b ha hb =>
      rw [h] at eqn
      by_cases bad : ¬ ∀ i∈raw C a, ∀ j∈raw C b, rel i j
      · have one := (cold w a b ha hb h).resolve_left bad
        left
        rw [chosen,if_pos ok,Finset.card_le_one]
        intro i hi j hj
        exact diagInjective (one _ _ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
      have comp := Classical.not_not.mp bad
      have sub (j : Fin 21) (hj : j∈matched C w) :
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
    (cold : Relaxed C)
    (v : ℕ) (g : simple (raw C v)) (hit : ∀j,wire C v (Balanced.ep (diag j))=true) :
    20≤((ors C).filter fun w=>simple (raw C w)).card := by
  classical
  have top : chosen C v=Finset.univ := by ext j; simp [chosen,g,matched,hit]
  have h:=Anchor.many (chosen C) _ (matchAdmission C hm cold) (0:Fin 21) {v} (v+1)
    (by intro i hi; obtain rfl:=Finset.mem_singleton.mp hi; omega)
  simp [top] at h
  omega
end PEqualNP.Outside.L_meta_9743_aux.ColdIncrement
namespace PEqualNP.Outside.L_meta_9743_aux.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch
def neighbor (c : Pin) := Finset.univ.filter fun p=>rel c p
def key (point : Bool) (e : Flag) := if point then pad (Balanced.lv e) else pad (Balanced.rv e)
def val (point : Bool) (e : Flag) := if point then pad (Balanced.rv e) else pad (Balanced.lv e)
set_option maxHeartbeats 0 in
theorem injectFlag : ∀ b : Bool, ∀ e f : Flag, key b e = key b f → val b e = val b f → e=f := by decide +kernel
theorem shores : ∀ e : Flag, (pad (Balanced.lv e)).val < 21 ∧ ¬ (pad (Balanced.rv e)).val < 21 := by decide +kernel
theorem bindKey (c p : Pin) (e : Flag)
    (h : (c=pad (Balanced.lv e) ∧ p=pad (Balanced.rv e)) ∨
         (p=pad (Balanced.lv e) ∧ c=pad (Balanced.rv e))) :
    key (decide (c.val<21)) e=c ∧ val (decide (c.val<21)) e=p := by
  rcases h with ⟨q,t⟩|⟨t,q⟩
  · rw [q,t,show decide ((pad (Balanced.lv e)).val < 21) = true from decide_eq_true (shores e).1]
    exact ⟨rfl,rfl⟩
  · rw [q,t,show decide ((pad (Balanced.rv e)).val < 21) = false from decide_eq_false (shores e).2]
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
end PEqualNP.Outside.L_meta_9743_aux.ColdIncrement

namespace PEqualNP.Outside.L_meta_9743_aux.Switch
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
theorem classified (C : Circuit) : (ors C).card + (ands C).card = C.size := by
  classical
  let q (j : ℕ) := (gateAt C j).op.eval [false,true] = true
  have inj : Function.Injective ((44+·) : ℕ → ℕ) := fun _ _ h => Nat.add_left_cancel h
  unfold ors ands
  rw [Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ inj]
  exact (Finset.card_filter_add_card_filter_not (s:=Finset.range C.size) q).trans (by simp)
end PEqualNP.Outside.L_meta_9743_aux.Switch
namespace PEqualNP.Outside.L_meta_9743_aux.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch
theorem relaxedLower (C : Circuit) (hm : Monotone2 C) (v : ℕ)
    (rootEmpty : raw C v = ∅)
    (all : ∀e:Flag,wire C v (Balanced.ep e)=true)
    (cold : Relaxed C) : 124≤C.size := by
  classical
  have rootSimple : simple (raw C v) := by simp [simple,rootEmpty]
  have E (e : Flag) : ∃ w, MeetAt C w ∧ wire C w (Balanced.ep e)=true := by
    by_contra no
    have quiet : ∀ j, MeetAt C j → j < v+1 → wire C j (Balanced.ep e)=false := by
      intro j meet _
      apply Bool.eq_false_iff.mpr
      exact fun yes => no ⟨j,meet,yes⟩
    obtain ⟨i,hi,_⟩ := raw_necessary C hm (v+1) e quiet v (by omega) (all e)
    simp [rootEmpty] at hi
  let owner (e : Flag) := Nat.find (E e)
  have learn (e : Flag) : MeetAt C (owner e) ∧ wire C (owner e) (Balanced.ep e)=true := Nat.find_spec (E e)
  let fresh := fun (k : ℕ)=>(Finset.univ : Finset Flag).filter (fun e=>owner e=k)
  have select (k : ℕ) : ∃ c : Pin, ∃ t : ℕ, ∀ e : Flag, owner e=k →
      raw C t ⊆ neighbor c ∧ key (decide (c.val<21)) e=c ∧ val (decide (c.val<21)) e∈raw C t := by
    by_cases nonempty : (fresh k).Nonempty
    · obtain ⟨e,he⟩:=nonempty
      have ke:=(Finset.mem_filter.mp he).2
      have hk : MeetAt C k := ke ▸ (learn e).1
      have quiet : ∀j, MeetAt C j → j<k → ∀f∈fresh k, wire C j (Balanced.ep f)=false := by
        intro j hj jk f hf
        have eq:=(Finset.mem_filter.mp hf).2
        apply Bool.eq_false_iff.mpr
        intro jet
        have earlier : owner f≤j := Nat.find_min' (E f) ⟨hj,jet⟩
        omega
      have hit : ∀f∈fresh k, wire C k (Balanced.ep f)=true := by
        intro f hf
        exact (Finset.mem_filter.mp hf).2 ▸ (learn f).2
      by_cases single : OneFlag C k
      · let c := pad (Balanced.lv e)
        let q := Balanced.rv e
        refine ⟨c,q.val,?_⟩
        intro f hf
        have fs : f∈fresh k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
        have fe := single f e (hit f fs) (hit e he)
        subst f
        rw [rawInput]
        have lb := (shores e).1
        simp only [c,q,key,val,decide_eq_true lb,if_true]
        refine ⟨?_,by simp,by simp⟩
        intro t ht
        obtain rfl := Finset.mem_singleton.mp ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualFlags e⟩
      have clean : ∀ a b (ha : a<k) (hb : b<k), Switch.lane C k = .meet a b ha hb →
          ∀ i∈raw C a, ∀ j∈raw C b, rel i j :=
        fun a b ha hb h => (cold k a b ha hb h).resolve_right single
      obtain ⟨a,b,ha,hb,_,c,P,_,side,related,ends⟩:=productive C hm k hk (fresh k) ⟨e,he⟩ quiet hit clean
      have good (t : ℕ) (ht : raw C t=P) : ∀ f : Flag, owner f=k →
          raw C t ⊆ neighbor c ∧ key (decide (c.val<21)) f=c ∧ val (decide (c.val<21)) f∈raw C t := by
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
  have paid (e : Flag) : owner e∈ands C := by
    obtain ⟨a,b,ha,hb,h⟩ := (learn e).1
    have legal := lane_legal C hm (owner e)
    rw [h] at legal
    exact legal.1
  have deg (c d : Pin) (ne : c≠d) : (neighbor c ∩ neighbor d).card≤1 := by
    have e : neighbor c ∩ neighbor d = Finset.univ.filter (fun q : Pin => rel c q ∧ rel d q) := by
      ext q
      simp [neighbor]
    rw [e]
    exact common c d ne
  have large:=chargedRaw (0:Pin) (fun c : Pin=>decide (c.val<21)) neighbor deg key val injectFlag (raw C) (ors C) (ands C) (rawGraph C hm) owner centers arms paid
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
  have many : 104≤ (ands C).card+M.card := by simpa [Flag,M] using large
  change 20≤T.card at small
  have size:=classified C
  omega
end PEqualNP.Outside.L_meta_9743_aux.ColdIncrement
namespace PEqualNP.Outside.L_meta_9743_aux.Padding
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def bump (i : ℕ) := if i<42 then i else i+2
def liftGate (g : Gate) : Gate := ⟨g.op,g.inputs.map bump⟩
def liftCircuit (C : Circuit) : Circuit := ⟨C.gates.map liftGate,bump C.output⟩
theorem size (C : Circuit) : (liftCircuit C).size=C.size := by simp [liftCircuit,Circuit.size]
theorem mono (C : Circuit) (hm : Monotone2 C) : Monotone2 (liftCircuit C) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact ⟨(hm a ha).1,by simpa [liftGate] using (hm a ha).2⟩
theorem get (x ys : List Bool) (hx : x.length=42) (i : ℕ) :
    ((x++[true,false])++ys).getD (bump i) false = (x++ys).getD i false := by
  by_cases hi : i<42
  · have H : i < x.length := by omega
    rw [bump, if_pos hi, List.append_assoc, List.getD_append _ _ _ _ H, List.getD_append _ _ _ _ H]
  · have H : x.length ≤ i := by omega
    have H' : (x++[true,false]).length ≤ i+2 := by simp [hx]; omega
    rw [bump,if_neg hi,List.getD_append_right _ _ _ _ H',List.getD_append_right _ _ _ _ H]
    simp [hx]
    all_goals congr 1 <;> omega
def step (w : List Bool) (g : Gate) := w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
theorem run (gs : List Gate) (x ys : List Bool) (hx : x.length=42) :
    ∃ tail : List Bool, gs.foldl step (x++ys)=x++tail ∧
      (gs.map liftGate).foldl step ((x++[true,false])++ys)=(x++[true,false])++tail := by
  induction gs generalizing ys with
  | nil => exact ⟨ys,rfl,rfl⟩
  | cons g gs ih =>
    let z := g.op.eval (g.inputs.map fun i=>(x++ys).getD i false)
    have h : (liftGate g).op.eval ((liftGate g).inputs.map fun i=>((x++[true,false])++ys).getD i false)=z := by
      unfold liftGate z
      simp only [List.map_map,Function.comp_def]
      congr 1
      exact List.map_congr_left (fun i _=>get x ys hx i)
    simp only [List.map_cons,List.foldl_cons,step]
    rw [h]
    simpa only [List.append_assoc,z] using ih (ys++[z])
theorem eval (C : Circuit) (x : Fin 42→Bool) :
    (liftCircuit C).eval (List.ofFn x++[true,false])=C.eval (List.ofFn x) := by
  obtain ⟨tail,plain,padded⟩ := run C.gates (List.ofFn x) [] (by simp)
  simp only [List.append_nil] at plain padded
  change ((C.gates.map liftGate).foldl step _).getD (bump C.output) false =
    (C.gates.foldl step _).getD C.output false
  rw [padded,plain]
  exact get _ _ (by simp) _
end PEqualNP.Outside.L_meta_9743_aux.Padding
namespace PEqualNP.Outside.L_meta_9743_aux.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch
def pinValue (x : Fin 42→Bool) (i : Pin) : Bool := if h : i.val<42 then x ⟨i.val,h⟩ else true

theorem sufficient (C : Circuit) (hm : Monotone2 C) (x : Fin 42→Bool) :
    ∀ w, ∀ i∈raw C w, pinValue x i=true → wire C w x=true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    have legal:=lane_legal C hm w
    rw [raw]
    cases h : lane C w with
    | fixed v =>
      rw [h] at legal
      cases v with
      | false => simp
      | true => exact fun _ _ _=>legal x
    | input q =>
      rw [h] at legal
      intro i hi hv
      obtain rfl:=Finset.mem_singleton.mp hi
      exact (legal x).trans (by simpa [pinValue,pad,q.isLt] using hv)
    | meet a b ha hb => simp
    | join a b ha hb =>
      rw [h] at legal
      intro i hi hv
      rw [legal.2,Bool.or_eq_true]
      rcases Finset.mem_union.mp hi with m|m
      · exact Or.inl (ih a ha i m hv)
      · exact Or.inr (ih b hb i m hv)

def One (j : Fin 42) : Fin 42→Bool := fun i=>decide (i=j)

theorem noRootAtom (C : Circuit) (hm : Monotone2 C) (v : ℕ)
    (miss : ∀j,wire C v (One j)=false) : raw C v=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  let j : Fin 42 := Fin.ofNat 42 i.val
  have on : pinValue (One j) i=true := by
    by_cases h : i.val<42
    · simp [pinValue,h,One,j,Fin.ofNat,Fin.ext_iff,Nat.mod_eq_of_lt h]
    · simp [pinValue,h]
  have yes:=sufficient C hm (One j) v i hi on
  rw [miss] at yes
  contradiction

def edgeList : List (ℕ × ℕ) := [(0,26),(0,28),(0,38),(0,41),(1,21),(1,22),(1,27),(1,29),(1,39),(2,22),(2,23),(2,28),(2,30),(2,40),(3,23),(3,24),(3,29),(3,31),(3,41),(4,21),(4,24),(4,25),(4,30),(4,32),(5,22),(5,25),(5,26),(5,31),(5,33),(6,23),(6,26),(6,27),(6,32),(6,34),(7,24),(7,27),(7,28),(7,33),(7,35),(8,25),(8,28),(8,29),(8,34),(8,36),(9,26),(9,29),(9,30),(9,35),(9,37),(10,27),(10,30),(10,31),(10,36),(10,38),(11,28),(11,31),(11,32),(11,37),(11,39),(12,29),(12,32),(12,33),(12,38),(12,40),(13,30),(13,33),(13,34),(13,39),(13,41),(14,21),(14,31),(14,34),(14,35),(14,40),(15,22),(15,32),(15,35),(15,36),(15,41),(16,21),(16,23),(16,33),(16,36),(16,37),(17,22),(17,24),(17,34),(17,37),(17,38),(18,23),(18,25),(18,35),(18,38),(18,39),(19,24),(19,26),(19,36),(19,39),(19,40),(20,25),(20,27),(20,37),(20,40),(20,41)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem listed : ∀e : Flag, ((Balanced.lv e).val,(Balanced.rv e).val) ∈ edgeList := by decide +kernel
set_option maxHeartbeats 0 in
theorem noLoop : ∀i : Fin 42,(i.val,i.val)∉edgeList := by decide +kernel

theorem physicalLower (C : Circuit) (hm : Monotone2 C)
    (hc : ∀ x : Fin 42→Bool, C.eval (List.ofFn x)=true ↔
       ∃ u v : Fin 42, (u.val,v.val)∈edgeList ∧ x u=true ∧ x v=true)
    (clean : Relaxed (Padding.liftCircuit C)) : 124≤C.size := by
  let D := Padding.liftCircuit C
  have monoD : Monotone2 D := Padding.mono C hm
  have evalD (x : Fin 42→Bool) : wire D D.output x=C.eval (List.ofFn x) := Padding.eval C x
  have empty : raw D D.output=∅ := by
    apply noRootAtom D monoD D.output
    intro j
    rw [evalD]
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨a,b,he,ha,hb⟩ := (hc _).mp h
    have aj : a=j := by simpa [One] using ha
    have bj : b=j := by simpa [One] using hb
    rw [aj,bj] at he
    exact noLoop j he
  have hits (e : Flag) : wire D D.output (Balanced.ep e)=true := by
    rw [evalD]
    apply (hc _).mpr
    exact ⟨_,_,listed e,by simp [Balanced.ep],by simp [Balanced.ep]⟩
  have cost := relaxedLower D monoD D.output empty hits clean
  simpa [D,Padding.size] using cost

theorem obstruction (C : Circuit) (hm : Monotone2 C) (cap : C.size≤123)
    (hc : ∀ x : Fin 42→Bool, C.eval (List.ofFn x)=true ↔
       ∃ u v : Fin 42, (u.val,v.val)∈edgeList ∧ x u=true ∧ x v=true) :
    let D:=Padding.liftCircuit C
    ∃ w a b, ∃ ha : a<w, ∃ hb : b<w,
      lane D w = .meet a b ha hb ∧
      (∃ i∈raw D a, ∃ j∈raw D b, ¬rel i j) ∧
      ∃ e f : Flag, e≠f ∧ wire D w (Balanced.ep e)=true ∧ wire D w (Balanced.ep f)=true := by
  classical
  dsimp only
  by_contra no
  have good : Relaxed (Padding.liftCircuit C) := by
    intro w a b ha hb gate
    by_cases bad : ∃ i∈raw (Padding.liftCircuit C) a, ∃ j∈raw (Padding.liftCircuit C) b, ¬rel i j
    · right
      intro e f he hf
      by_contra ne
      exact no ⟨w,a,b,ha,hb,gate,bad,e,f,ne,he,hf⟩
    · left
      intro i hi j hj
      by_contra nr
      exact bad ⟨i,hi,j,hj,nr⟩
  have := physicalLower C hm hc good
  omega
end PEqualNP.Outside.L_meta_9743_aux.ColdIncrement
namespace PEqualNP.Outside.L_meta_9743_aux.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch
def held (i j : Pin) (x : Fin 42) : Prop := pad x=i ∨ pad x=j
instance (i j : Pin) (x : Fin 42) : Decidable (held i j x) := by unfold held; infer_instance

def free (i j : Pin) (b : Bool) : Finset (Fin 42) :=
  Finset.univ.filter fun x => ¬held i j x ∧ ¬rel (pad x) i ∧ ¬rel (pad x) j ∧ decide (x.val<21)=b

def setting (i j : Pin) (S : Finset (Fin 42)) (x : Fin 42) := decide (held i j x ∨ x∈S)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem cubeSizes : ∀ i j : Pin, ¬rel i j →
  16≤(free i j true).card ∨ 16≤(free i j false).card ∨
    (15≤(free i j true).card ∧ 15≤(free i j false).card) := by decide +kernel

set_option maxHeartbeats 0 in
theorem symmPin : ∀ i j : Pin, rel i j → rel j i := by decide +kernel
set_option maxHeartbeats 0 in
theorem noPinLoop : ∀ i : Pin, ¬rel i i := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem edgeModel : ∀ u v : Fin 42, (u.val,v.val)∈edgeList →
  rel (pad u) (pad v) ∧ decide (u.val<21)≠decide (v.val<21) := by decide +kernel

theorem cubeDisjoint (i j : Pin) : Disjoint (free i j true) (free i j false) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have a:=(Finset.mem_filter.mp hx).2.2.2.2
  have b:=(Finset.mem_filter.mp hy).2.2.2.2
  simp_all

theorem cubeIndependent (i j : Pin) (compat : ¬rel i j) (b : Bool)
    (S : Finset (Fin 42)) (inside : S⊆free i j b) (u v : Fin 42) (edge : (u.val,v.val)∈edgeList)
    (onU : setting i j S u=true) (onV : setting i j S v=true) : False := by
  have ⟨adj,different⟩:=edgeModel u v edge
  have rev:=symmPin _ _ adj
  have back : ¬rel j i := fun h=>compat (symmPin _ _ h)
  change decide (held i j u ∨ u∈S)=true at onU
  change decide (held i j v ∨ v∈S)=true at onV
  rcases of_decide_eq_true onU with hu|su <;> rcases of_decide_eq_true onV with hv|sv
  · rcases hu with x|x <;> rcases hv with y|y <;> rw [x,y] at adj
    · exact noPinLoop _ adj
    · exact compat adj
    · exact back adj
    · exact noPinLoop _ adj
  · obtain ⟨_,vi,vj,_⟩:=(Finset.mem_filter.mp (inside sv)).2
    rcases hu with x|x
    · exact vi (x ▸ rev)
    · exact vj (x ▸ rev)
  · obtain ⟨_,ui,uj,_⟩:=(Finset.mem_filter.mp (inside su)).2
    rcases hv with y|y
    · exact ui (y ▸ adj)
    · exact uj (y ▸ adj)
  · have x:=(Finset.mem_filter.mp (inside su)).2.2.2.2
    have y:=(Finset.mem_filter.mp (inside sv)).2.2.2.2
    exact different (x.trans y.symm)

theorem forcedPins (i j : Pin) (S : Finset (Fin 42)) :
    pinValue (setting i j S) i=true ∧ pinValue (setting i j S) j=true := by
  constructor
  · by_cases hi : i.val<42
    · have eq : pad ⟨i.val,hi⟩=i := Fin.ext rfl
      simp [pinValue,hi,setting,held,eq]
    · simp [pinValue,hi]
  · by_cases hj : j.val<42
    · have eq : pad ⟨j.val,hj⟩=j := Fin.ext rfl
      simp [pinValue,hj,setting,held,eq]
    · simp [pinValue,hj]

theorem internalCubes (C : Circuit) (hm : Monotone2 C) (cap : C.size≤123)
    (hc : ∀ x : Fin 42→Bool, C.eval (List.ofFn x)=true ↔
       ∃ u v : Fin 42, (u.val,v.val)∈edgeList ∧ x u=true ∧ x v=true) :
    let D:=Padding.liftCircuit C
    ∃ w a b, ∃ ha : a<w, ∃ hb : b<w, lane D w = .meet a b ha hb ∧
      (∃ e f : Flag, e≠f ∧ wire D w (Balanced.ep e)=true ∧ wire D w (Balanced.ep f)=true) ∧
      ∃ i j : Pin, ¬rel i j ∧ Disjoint (free i j true) (free i j false) ∧
        (16≤(free i j true).card ∨ 16≤(free i j false).card ∨
          (15≤(free i j true).card ∧ 15≤(free i j false).card)) ∧
        ∀ s : Bool, ∀ S ⊆ free i j s,
          wire D w (setting i j S)=true ∧ C.eval (List.ofFn (setting i j S))=false := by
  dsimp only
  obtain ⟨w,a,b,ha,hb,meet,⟨i,hi,j,hj,cross⟩,two⟩:=obstruction C hm cap hc
  refine ⟨w,a,b,ha,hb,meet,two,i,j,cross,cubeDisjoint i j,cubeSizes i j cross,?_⟩
  intro s S sub
  have mono:=Padding.mono C hm
  have law:=lane_legal (Padding.liftCircuit C) mono w
  rw [meet] at law
  obtain ⟨onI,onJ⟩:=forcedPins i j S
  constructor
  · rw [law.2,Bool.and_eq_true]
    exact ⟨sufficient _ mono _ a i hi onI,sufficient _ mono _ b j hj onJ⟩
  · apply Bool.eq_false_iff.mpr
    intro on
    obtain ⟨u,v,edge,h1,h2⟩:=(hc _).mp on
    exact cubeIndependent i j cross s S sub u v edge h1 h2
end PEqualNP.Outside.L_meta_9743_aux.ColdIncrement
