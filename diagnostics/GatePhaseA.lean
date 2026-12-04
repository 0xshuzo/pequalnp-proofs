import PEqualNP.Defs

namespace PEqualNP.Outside.Cold136934.Switch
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



end PEqualNP.Outside.Cold136934.Switch
namespace PEqualNP.Outside.Cold136934
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
namespace Rewrite
abbrev X := Fin 10 → Bool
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

abbrev Row := Fin 1024
def sig (r : Row) (i : Fin 10) := r.val.testBit i.val
def S (C : Circuit) (w : Nat) (r : Row) := W C (sig r) w
def RawOK (C : Circuit) (k : Nat) (m : Nat) := ∀ j,∀ hj : j<C.gates.length, j<k →
    ∀ i : Fin 10, i.val∈C.gates[j].inputs → m.testBit i.val=true
def isNot (C : Circuit) (j : Nat) := ∃ hj : j<C.gates.length, C.gates[j].op=GateOp.not

theorem boolLe (a : Nat) (r s : Row) (i : Fin 10) (sub : r.val &&& a &&& s.val = r.val &&& a)
    (visible : a.testBit i.val=true) (onr : sig r i=true) : sig s i=true := by
  have v:=congrArg (fun z : Nat=>z.testBit i.val) sub
  simp only [Nat.testBit_and] at v
  change r.val.testBit i.val=true at onr
  simpa [sig,visible,onr] using v

theorem wireRel (C : Circuit) (k : Nat) (r s : Row) (R : Bool→Bool→Prop) (refl : ∀ b,R b b)
    (raw : ∀ j,∀ hj : j<C.gates.length,j<k → ∀ i : Fin 10,i.val∈C.gates[j].inputs → R (sig r i) (sig s i))
    (gate : ∀ j,∀ hj : j<C.gates.length, j<k →
        (∀ i∈C.gates[j].inputs, R (atInput C (sig r) j i) (atInput C (sig s) j i)) →
        R (S C (10+j) r) (S C (10+j) s)) :
    ∀ j,j<k → j<C.gates.length → R (S C (10+j) r) (S C (10+j) s) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro jk hj
    apply gate j hj jk
    intro w mem
    by_cases small : w<10
    · let i : Fin 10:=⟨w,small⟩
      change R (atInput C (sig r) j i.val) (atInput C (sig s) j i.val)
      simpa only [rawRead] using raw j hj jk i mem
    by_cases valid : w<10+j
    · let a:=w-10
      have wa : w=10+a:=by dsimp [a]; omega
      have ha : a<j:=by dsimp [a]; omega
      have v:=ih a ha (by omega) (by omega)
      simp only [atInput,if_pos valid,wa]
      exact v
    · simp [atInput,valid,refl]

theorem equalsOn (C : Circuit) (k m : Nat) (r s : Row) (vis : RawOK C k m)
    (fixed : r.val &&& m=s.val &&& m) :
    ∀ j,j<k → j<C.gates.length → S C (10+j) r=S C (10+j) s := by
  apply wireRel C k r s Eq (fun _=>rfl)
  · intro j hj jk i mem
    have e:=congrArg (fun n : Nat=>n.testBit i.val) fixed
    simpa [sig,Nat.testBit_and,vis j hj jk i mem] using e
  · intro j hj jk h
    change W _ _ _ = W _ _ _
    rw [earlier _ _ _ hj,earlier _ _ _ hj]
    congr 1
    exact List.map_congr_left h

theorem orderedOn (C : Circuit) (ops : FanInTwo C) (k m : Nat) (r s : Row) (vis : RawOK C k m)
    (sub : r.val &&& m &&& s.val=r.val &&& m)
    (ns : ∀ j, j<k → isNot C j → S C (10+j) r=true → S C (10+j) s=true) :
    ∀ j,j<k → j<C.gates.length → S C (10+j) r=true → S C (10+j) s=true := by
  apply wireRel C k r s (fun a b=>a=true → b=true) (fun _ h=>h)
  · intro j hj jk i mem onr
    exact boolLe m r s i sub (vis j hj jk i mem) onr
  · intro j hj jk h
    obtain (ha | ho | hn) := (ops _ (List.getElem_mem hj)).1
    · unfold S
      rw [earlier _ _ _ hj,earlier _ _ _ hj,ha]
      simp only [GateOp.eval,List.all_map,List.all_eq_true,Function.comp_apply,id_eq]
      intro old i hi
      exact h i hi (old i hi)
    · unfold S
      rw [earlier _ _ _ hj,earlier _ _ _ hj,ho]
      simp only [GateOp.eval,List.any_map,List.any_eq_true,Function.comp_apply,id_eq]
      rintro ⟨i,hi,v⟩
      exact ⟨i,hi,h i hi v⟩
    · exact ns j jk ⟨hj,hn⟩
end Rewrite
end PEqualNP.Outside.Cold136934
