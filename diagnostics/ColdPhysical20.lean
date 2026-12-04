import PEqualNP.Defs

namespace PEqualNP.Outside.Cover137050
open Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def Covered (touch : E → V → Prop) (s : Finset E) (r : Finset V) : Prop :=
  ∀ e ∈ s, ∃ v ∈ r, touch e v

theorem larger {touch : E → V → Prop} {s t : Finset E} {r q : Finset V}
    (small : s ⊆ t) (large : r ⊆ q) (h : Covered touch t r) : Covered touch s q := by
  intro e he
  obtain ⟨v,hv,ht⟩ := h e (small he)
  exact ⟨v,large hv,ht⟩

def Admissible (touch : E → V → Prop) (F : ℕ → Finset E) (O : Finset ℕ) : Prop :=
  ∀ w, (∃ v, Covered touch (F w) {v}) ∨
    (∃ a < w, F w ⊆ F a) ∨
    (w ∈ O ∧ ∃ a < w, ∃ b < w, F w ⊆ F a ∪ F b)

theorem coverBound (touch : E → V → Prop) (F : ℕ → Finset E) (O : Finset ℕ)
    (ok : Admissible touch F O) (root : ℕ) :
    ∃ s : Finset V, s.card ≤ O.card+1 ∧ Covered touch (F root) s := by
  classical
  have step (n : ℕ) : ∃ R : Finset V, R.card ≤ (O.filter (· < n)).card ∧
      ∀ i < n, ∃ v, Covered touch (F i) (insert v R) := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨R,hR,prior⟩ := ih
      have weaken : (O.filter (· < n)).card ≤ (O.filter (· < n + 1)).card :=
        Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hi).1, Nat.lt_succ_of_lt (Finset.mem_filter.mp hi).2⟩)
      have keep (h : ∃ v, Covered touch (F n) (insert v R)) :
          ∃ R' : Finset V, R'.card ≤ (O.filter (· < n+1)).card ∧
          ∀ i < n+1, ∃ v, Covered touch (F i) (insert v R') := by
        refine ⟨R,hR.trans weaken,?_⟩
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
        · exact prior _ lt
        · exact h
      rcases ok n with ⟨v,h⟩|⟨a,ha,sub⟩|⟨hn,a,ha,b,hb,sub⟩
      · exact keep ⟨v,larger (Finset.Subset.refl _) (by simp) h⟩
      · obtain ⟨v,h⟩ := prior a ha
        exact keep ⟨v,larger sub (Finset.Subset.refl _) h⟩
      · obtain ⟨v,hv⟩ := prior a ha
        obtain ⟨w,hw⟩ := prior b hb
        have eq : O.filter (· < n+1) = insert n (O.filter (· < n)) := by
          ext k
          simp only [Finset.mem_filter,Finset.mem_insert]
          constructor
          · rintro ⟨mem,lt⟩
            by_cases kn : k=n
            · exact Or.inl kn
            · exact Or.inr ⟨mem,by omega⟩
          · rintro (rfl|⟨mem,lt⟩)
            · exact ⟨hn,by omega⟩
            · exact ⟨mem,by omega⟩
        have inc : (O.filter (· < n+1)).card = (O.filter (· < n)).card+1 := by rw [eq]; simp
        refine ⟨insert v R,(Finset.card_insert_le ..).trans (by omega),?_⟩
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
        · obtain ⟨p,hp⟩ := prior i lt
          exact ⟨p,larger (Finset.Subset.refl _) (by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl|h
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)) hp⟩
        · refine ⟨w,?_⟩
          intro e he
          rcases Finset.mem_union.mp (sub he) with eh|eh
          · obtain ⟨p,hp,ht⟩ := hv e eh
            exact ⟨p,Finset.mem_insert_of_mem hp,ht⟩
          · obtain ⟨p,hp,ht⟩ := hw e eh
            refine ⟨p,?_,ht⟩
            rcases Finset.mem_insert.mp hp with rfl|mem
            · simp
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem)
  obtain ⟨s,hs,h⟩ := step (root+1)
  obtain ⟨v,hv⟩ := h root (by omega)
  have hsize := hs.trans (Finset.card_filter_le ..)
  exact ⟨insert v s,(Finset.card_insert_le ..).trans (by omega),hv⟩

abbrev Pin := Fin 10
abbrev Flag := Fin 15
def edges : Flag → Pin × Pin :=
  ![(0,4),(0,8),(1,3),(1,9),(2,5),(2,9),(3,6),(3,8),(4,7),(4,9),(5,8),(5,9),(6,7),(6,8),(7,9)]
def touch (e : Flag) (v : Pin) := (edges e).1=v ∨ (edges e).2=v
instance (e : Flag) (v : Pin) : Decidable (touch e v) := by unfold touch;infer_instance
def covers6 (s : Finset Pin) := decide (∀ e : Flag, (edges e).1∈s ∨ (edges e).2∈s)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem six : ∀ s ∈ ((Finset.univ : Finset Pin).powerset), covers6 s=true → 6 ≤ s.card := by
  decide +kernel

theorem five (F : ℕ → Finset Flag) (O : Finset ℕ) (root : ℕ)
    (all : F root = Finset.univ) (ok : Admissible touch F O) : 5 ≤ O.card := by
  obtain ⟨s,hs,h⟩ := coverBound touch F O ok root
  have hit : covers6 s=true := by
    apply decide_eq_true
    intro e
    obtain ⟨v,hv,side⟩ := h e (by rw [all];exact Finset.mem_univ _)
    rcases side with eq|eq
    · exact Or.inl (eq.symm ▸ hv)
    · exact Or.inr (eq.symm ▸ hv)
  have bound := six s (by simp) hit
  omega

end PEqualNP.Outside.Cover137050


namespace PEqualNP.Outside.Cold137050.Switch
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
private theorem at10 (C : Circuit) (x : X) : wire C 10 x = true := by
  rw [base C 10 (by decide)]
  simp [inp, List.getD_eq_getElem?_getD]
private theorem at11 (C : Circuit) (x : X) : wire C 11 x = false := by
  rw [base C 11 (by decide)]
  simp [inp, List.getD_eq_getElem?_getD]
end PEqualNP.Outside.Cold137050.Switch
namespace PEqualNP.Outside.Cold137050.Balanced
abbrev W := Fin 10
abbrev E := Fin 15
abbrev X := W → Bool
def cells : Array (Fin 10 × Fin 10) := #[(0,4),(0,8),(1,3),(1,9),(2,5),(2,9),(3,6),(3,8),(4,7),(4,9),(5,8),(5,9),(6,7),(6,8),(7,9)]
def lv (e : E) : W := cells[e.val]!.1
def rv (e : E) : W := cells[e.val]!.2
def ep (e : E) : X := fun v => decide (v = lv e ∨ v = rv e)
end PEqualNP.Outside.Cold137050.Balanced
namespace PEqualNP.Outside.Cold137050.ColdIncrement
abbrev Pin := Fin 11
abbrev Flag := Fin 15
def positive : Array Nat := #[1041,1281,1034,1538,1060,1540,1096,1288,1168,1552,1312,1568,1216,1344,1664]
def compat : Array Nat := #[272,520,544,322,641,772,392,592,105,182,0]
def on (a : Array Nat) (k : Flag) (i : Pin) : Prop := a[k.val]!.testBit i.val=true
instance (a : Array Nat) (k : Flag) (i : Pin) : Decidable (on a k i) := by unfold on; infer_instance
def rel (i j : Pin) : Prop := compat[i.val]!.testBit j.val=true
instance (i j : Pin) : Decidable (rel i j) := by unfold rel; infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem common : ∀ a b : Pin, a ≠ b → ((Finset.univ : Finset Pin).filter fun c => rel a c ∧ rel b c).card ≤ 1 := by decide +kernel
-- namespace PEqualNP.Outside.Cold137050.ColdIncrement
def pad (q : Fin 10) : Pin := ⟨q.val, by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem posPin : ∀ e : Flag, ∀ q : Fin 10, on positive e (pad q) ↔ Balanced.ep e q = true := by decide +kernel
theorem posConst : ∀ e : Flag, on positive e 10 := by decide +kernel
-- namespace PEqualNP.Outside.Cold137050.ColdIncrement
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem compatiblePins : ∀ i j : Pin, rel i j → rel j i ∧ i.val < 10 ∧ j.val < 10 ∧ i ≠ j := by decide +kernel
set_option maxHeartbeats 0 in
theorem pinOn : ∀ e : Flag, ∀ i : Pin, on positive e i ↔
      i=pad (Balanced.lv e) ∨ i=pad (Balanced.rv e) ∨ i=10 := by decide +kernel
theorem endpoints : ∀ e : Flag, ∀ i j : Pin, rel i j → on positive e i → on positive e j →
    (i = pad (Balanced.lv e) ∧ j = pad (Balanced.rv e)) ∨
    (j = pad (Balanced.lv e) ∧ i = pad (Balanced.rv e)) := by
  intro e i j h hi hj
  obtain ⟨_,bi,bj,ne⟩ := compatiblePins i j h
  have ni : i ≠ 10 := by intro z; subst i; exact (by decide : ¬(10:Pin).val < 10) bi
  have nj : j ≠ 10 := by intro z; subst j; exact (by decide : ¬(10:Pin).val < 10) bj
  rcases (pinOn e i).mp hi with il | ir | ic <;>
    rcases (pinOn e j).mp hj with jl | jr | jc <;> aesop
theorem sides (F : Finset Flag) (nonempty : F.Nonempty) (S T : Finset Pin)
    (fresh : ∀ e∈F, ∃ a∈S, ∃ b∈T, on positive e a ∧ on positive e b)
    (complete : ∀ i∈S, ∀ j∈T, rel i j) :
    ∃ c : Pin, ∃ P : Finset Pin, c.val < 10 ∧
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
end PEqualNP.Outside.Cold137050.ColdIncrement
namespace PEqualNP.Outside.Cold137050.Switch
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
    · simpa [lane,Legal] using at10 C
    · simpa [lane,Legal] using at11 C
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
      · simp only [earlier, ite_eq_right h, at11]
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
              ⟨memA op,fun x => by simp [eval x,hin,op,GateOp.eval,at10]⟩)
      · have d : earlier w 11 = 11 := by simp [earlier,show 11<w by omega]
        simpa [gateLane,hin,op,GateOp.eval,Legal,d] using
          (show w∈ors C ∧ ∀ x, wire C w x = (wire C 11 x || wire C 11 x) from
            ⟨memO op,fun x => by simp [eval x,hin,op,GateOp.eval,at11]⟩)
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
end PEqualNP.Outside.Cold137050.Switch
namespace PEqualNP.Outside.Cold137050.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def raw (C : Circuit) (w : ℕ) : Finset Pin :=
  match Switch.lane C w with
  | .fixed b => if b then {10} else ∅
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
      exact ⟨10,by simp,posConst e⟩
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
    ∃ c : Pin, ∃ P : Finset Pin, c.val < 10 ∧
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
end PEqualNP.Outside.Cold137050.ColdIncrement
namespace PEqualNP.Outside.Cold137050.Anchor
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
end PEqualNP.Outside.Cold137050.Anchor
namespace PEqualNP.Outside.Cold137050.ColdIncrement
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

def matched (C : Circuit) (w : ℕ) : Finset Flag :=
  Finset.univ.filter fun e=>wire C w (Balanced.ep e)=true
def chosen (C : Circuit) (w : ℕ) := if simple (raw C w) then matched C w else ∅
open PEqualNP.Outside.Cover137050 (Covered Admissible)
theorem touchEq : ∀ e : Flag, ∀ q : Fin 10, Balanced.ep e q=true ↔ PEqualNP.Outside.Cover137050.touch e q := by decide +kernel
theorem leftTouches : ∀ e : Flag, PEqualNP.Outside.Cover137050.touch e (Balanced.lv e) := by decide +kernel
theorem parentSimple {s t : Finset Pin} (sub : s⊆t) (good : simple t) : simple s :=
  ⟨(Finset.card_le_card sub).trans good.1,fun h=>good.2 (sub h)⟩

theorem rawInput (C : Circuit) (q : Fin 10) : raw C q.val = {pad q} := by
  rw [raw]
  simp [Switch.lane,q.isLt]
set_option maxHeartbeats 0 in
theorem actualFlags : ∀ e : Flag,
  rel (pad (Balanced.lv e)) (pad (Balanced.rv e)) := by decide +kernel
theorem matchAdmission (C : Circuit) (hm : Monotone2 C)
    (cold : Relaxed C) :
    Admissible PEqualNP.Outside.Cover137050.touch (chosen C) ((ors C).filter fun w=>simple (raw C w)) := by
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
        exact ⟨0,by simp [chosen,ok,empty,Covered]⟩
      | true =>
        have r : raw C w={10} := by rw [raw,h]; rfl
        exact False.elim (ok.2 (r ▸ Finset.mem_singleton_self _))
    | input q =>
      rw [h] at eqn
      change ∀ x, wire C w x = x q at eqn
      left
      refine ⟨q,?_⟩
      intro e he
      have hval : wire C w (Balanced.ep e)=true := (Finset.mem_filter.mp (by simpa [chosen,ok,matched] using he : e ∈ matched C w)).2
      exact ⟨q,by simp,(touchEq e q).mp (by simpa [eqn] using hval)⟩
    | meet a b ha hb =>
      rw [h] at eqn
      by_cases bad : ¬ ∀ i∈raw C a, ∀ j∈raw C b, rel i j
      · have one := (cold w a b ha hb h).resolve_left bad
        left
        by_cases yes : ∃ e : Flag, wire C w (Balanced.ep e)=true
        · obtain ⟨e,he⟩:=yes
          refine ⟨Balanced.lv e,?_⟩
          intro f hf
          have mem : f∈matched C w := by simpa [chosen,ok] using hf
          have eq := one f e (Finset.mem_filter.mp mem).2 he
          subst f
          exact ⟨_,by simp,leftTouches e⟩
        · refine ⟨0,?_⟩
          intro e he
          have mem : e∈matched C w := by simpa [chosen,ok] using he
          exact False.elim (yes ⟨e,(Finset.mem_filter.mp mem).2⟩)
      have comp := Classical.not_not.mp bad
      have sub (j : Flag) (hj : j∈matched C w) :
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
  · exact Or.inl ⟨0,by simp [chosen,ok,Covered]⟩

theorem fiveSimple (C : Circuit) (hm : Monotone2 C) (cold : Relaxed C)
    (v : ℕ) (g : simple (raw C v)) (hit : ∀j,wire C v (Balanced.ep j)=true) :
    5 ≤ ((ors C).filter fun w=>simple (raw C w)).card :=
  PEqualNP.Outside.Cover137050.five (chosen C) _ v
    (by ext j; simp [chosen,g,matched,hit]) (matchAdmission C hm cold)
end PEqualNP.Outside.Cold137050.ColdIncrement
namespace PEqualNP.Outside.Cold137050.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch
def neighbor (c : Pin) := Finset.univ.filter fun p=>rel c p
def key (c : Pin) (e : Flag) := if c = pad (Balanced.lv e) then pad (Balanced.lv e) else pad (Balanced.rv e)
def val (c : Pin) (e : Flag) := if c = pad (Balanced.lv e) then pad (Balanced.rv e) else pad (Balanced.lv e)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem injectFlag : ∀ c : Pin, ∀ e f : Flag, key c e = key c f → val c e = val c f → e=f := by decide +kernel
set_option maxHeartbeats 0 in
theorem bindKey : ∀ c j : Pin, ∀ e : Flag,
    ((c=pad (Balanced.lv e) ∧ j=pad (Balanced.rv e)) ∨
    (j=pad (Balanced.lv e) ∧ c=pad (Balanced.rv e))) →
    key c e=c ∧ val c e=j := by decide +kernel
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
    (seed : Pin) (pick : Pin→Pin) (neighbor : Pin→Finset Pin)
    (codegree : ∀c d, c≠d → (neighbor c ∩ neighbor d).card≤1)
    (key val : Pin→Flag→Pin)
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
end PEqualNP.Outside.Cold137050.ColdIncrement

namespace PEqualNP.Outside.Cold137050.Switch
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
theorem classified (C : Circuit) : (ors C).card + (ands C).card = C.size := by
  classical
  let q (j : ℕ) := (gateAt C j).op.eval [false,true] = true
  have inj : Function.Injective ((12+·) : ℕ → ℕ) := fun _ _ h => Nat.add_left_cancel h
  unfold ors ands
  rw [Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ inj]
  exact (Finset.card_filter_add_card_filter_not (s:=Finset.range C.size) q).trans (by simp)
end PEqualNP.Outside.Cold137050.Switch
namespace PEqualNP.Outside.Cold137050.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch
theorem relaxedLower (C : Circuit) (hm : Monotone2 C) (v : ℕ)
    (rootEmpty : raw C v = ∅)
    (all : ∀e:Flag,wire C v (Balanced.ep e)=true)
    (cold : Relaxed C) : 20≤C.size := by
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
      raw C t ⊆ neighbor c ∧ key c e=c ∧ val c e∈raw C t := by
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
        simp only [c,q,key,val,if_true]
        refine ⟨?_,by simp,by simp⟩
        intro t ht
        obtain rfl := Finset.mem_singleton.mp ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualFlags e⟩
      have clean : ∀ a b (ha : a<k) (hb : b<k), Switch.lane C k = .meet a b ha hb →
          ∀ i∈raw C a, ∀ j∈raw C b, rel i j :=
        fun a b ha hb h => (cold k a b ha hb h).resolve_right single
      obtain ⟨a,b,ha,hb,_,c,P,_,side,related,ends⟩:=productive C hm k hk (fresh k) ⟨e,he⟩ quiet hit clean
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
  have large:=chargedRaw (0:Pin) id neighbor deg key val injectFlag (raw C) (ors C) (ands C) (rawGraph C hm) owner centers arms paid
    (fun e=>(cert (owner e) e rfl).1) (fun e=>(cert (owner e) e rfl).2)
  have small:=fiveSimple C hm cold v rootSimple all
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
  have many : 15≤ (ands C).card+M.card := by simpa [Flag,M] using large
  change 5≤T.card at small
  have size:=classified C
  omega
end PEqualNP.Outside.Cold137050.ColdIncrement
namespace PEqualNP.Outside.Cold137050.Padding
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def bump (i : ℕ) := if i<10 then i else i+2
def liftGate (g : Gate) : Gate := ⟨g.op,g.inputs.map bump⟩
def liftCircuit (C : Circuit) : Circuit := ⟨C.gates.map liftGate,bump C.output⟩
theorem size (C : Circuit) : (liftCircuit C).size=C.size := by simp [liftCircuit,Circuit.size]
theorem mono (C : Circuit) (hm : Monotone2 C) : Monotone2 (liftCircuit C) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact ⟨(hm a ha).1,by simpa [liftGate] using (hm a ha).2⟩
theorem get (x ys : List Bool) (hx : x.length=10) (i : ℕ) :
    ((x++[true,false])++ys).getD (bump i) false = (x++ys).getD i false := by
  by_cases hi : i<10
  · have H : i < x.length := by omega
    rw [bump, if_pos hi, List.append_assoc, List.getD_append _ _ _ _ H, List.getD_append _ _ _ _ H]
  · have H : x.length ≤ i := by omega
    have H' : (x++[true,false]).length ≤ i+2 := by simp [hx]; omega
    rw [bump,if_neg hi,List.getD_append_right _ _ _ _ H',List.getD_append_right _ _ _ _ H]
    simp [hx]
    all_goals congr 1 <;> omega
def step (w : List Bool) (g : Gate) := w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
theorem run (gs : List Gate) (x ys : List Bool) (hx : x.length=10) :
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
theorem eval (C : Circuit) (x : Fin 10→Bool) :
    (liftCircuit C).eval (List.ofFn x++[true,false])=C.eval (List.ofFn x) := by
  obtain ⟨tail,plain,padded⟩ := run C.gates (List.ofFn x) [] (by simp)
  simp only [List.append_nil] at plain padded
  change ((C.gates.map liftGate).foldl step _).getD (bump C.output) false =
    (C.gates.foldl step _).getD C.output false
  rw [padded,plain]
  exact get _ _ (by simp) _
end PEqualNP.Outside.Cold137050.Padding
namespace PEqualNP.Outside.Cold137050.ColdIncrement
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch
def pinValue (x : Fin 10→Bool) (i : Pin) : Bool := if h : i.val<10 then x ⟨i.val,h⟩ else true

theorem sufficient (C : Circuit) (hm : Monotone2 C) (x : Fin 10→Bool) :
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

def One (j : Fin 10) : Fin 10→Bool := fun i=>decide (i=j)

theorem noRootAtom (C : Circuit) (hm : Monotone2 C) (v : ℕ)
    (miss : ∀j,wire C v (One j)=false) : raw C v=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  let j : Fin 10 := Fin.ofNat 10 i.val
  have on : pinValue (One j) i=true := by
    by_cases h : i.val<10
    · simp [pinValue,h,One,j,Fin.ofNat,Fin.ext_iff,Nat.mod_eq_of_lt h]
    · simp [pinValue,h]
  have yes:=sufficient C hm (One j) v i hi on
  rw [miss] at yes
  contradiction

def edgeList : List (ℕ × ℕ) := [(0,4),(0,8),(1,3),(1,9),(2,5),(2,9),(3,6),(3,8),(4,7),(4,9),(5,8),(5,9),(6,7),(6,8),(7,9)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem listed : ∀e : Flag, ((Balanced.lv e).val,(Balanced.rv e).val) ∈ edgeList := by decide +kernel
set_option maxHeartbeats 0 in
theorem noLoop : ∀i : Fin 10,(i.val,i.val)∉edgeList := by decide +kernel

theorem physicalLower (C : Circuit) (hm : Monotone2 C)
    (hc : ∀ x : Fin 10→Bool, C.eval (List.ofFn x)=true ↔
       ∃ u v : Fin 10, (u.val,v.val)∈edgeList ∧ x u=true ∧ x v=true)
    (clean : Relaxed (Padding.liftCircuit C)) : 20≤C.size := by
  let D := Padding.liftCircuit C
  have monoD : Monotone2 D := Padding.mono C hm
  have evalD (x : Fin 10→Bool) : wire D D.output x=C.eval (List.ofFn x) := Padding.eval C x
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

end PEqualNP.Outside.Cold137050.ColdIncrement
