import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_7870.Switch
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



def firstAnd (W : ℕ → X → Bool) (w a : ℕ) : Prop :=
  a < w ∧ ∃ b < w, ∀ x, W w x = (W a x && W b x)
noncomputable def first (W : ℕ → X → Bool) (w : ℕ) : ℕ := by
  classical
  exact if e : ∃ a, firstAnd W w a then e.choose else 0
theorem first_ok {W : ℕ → X → Bool} {w : ℕ} (e : ∃ a, firstAnd W w a) :
    firstAnd W w (first W w)  := by
  classical
  simpa [first,e] using e.choose_spec

noncomputable def signature (W : ℕ → X → Bool) (A : Finset ℕ) (x : X) : Finset ℕ :=
  A.filter fun w => W (first W w) x = true
noncomputable section
theorem join_exact {W : ℕ → X → Bool} {O A : Finset ℕ} (sh : Shape W O A) (x y : X)
    (same : signature W A x = signature W A y) (w : ℕ) :
    W w (fun i => x i || y i) = (W w x || W w y) := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rcases sh w with ⟨c,h⟩|⟨i,h⟩|⟨a,ha,b,hb,⟨hw,h⟩|⟨_,h⟩⟩
    · simp [h]
    · simp only [h]
    · have ex : ∃ a, firstAnd W w a := ⟨a,ha,b,hb,h⟩
      obtain ⟨lt,bb,ltb,eq⟩ := first_ok ex
      have mem : w∈signature W A x ↔ w∈signature W A y := by rw [same]
      simp only [signature,Finset.mem_filter,hw,true_and] at mem
      have head : W (first W w) x = W (first W w) y := by
        cases hx : W (first W w) x <;> cases hy : W (first W w) y <;> simp_all
      simp only [eq,ih _ lt,ih _ ltb,head]
      cases W (first W w) y <;> simp
    · simp only [h,ih a ha,ih b hb]
      grind

theorem monoW {W : ℕ → X → Bool} {O A : Finset ℕ} (sh : Shape W O A) {x y : X}
    (xy : ∀ i, x i = true → y i = true) (w : ℕ) : W w x = true → W w y = true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rcases sh w with ⟨c,h⟩|⟨i,h⟩|⟨a,ha,b,hb,⟨_,h⟩|⟨_,h⟩⟩
    · simp only [h];exact id
    · simpa only [h] using xy i
    · simp only [h,Bool.and_eq_true];exact fun p => ⟨ih a ha p.1,ih b hb p.2⟩
    · simp only [h,Bool.or_eq_true];exact Or.imp (ih a ha) (ih b hb)

end
end PEqualNP.Outside.L_meta_7870.Switch
namespace PEqualNP.Outside.L_meta_7870.Rows
abbrev V := Fin 13
abbrev W := Fin 26
abbrev pt (p : V) : W := Fin.castAdd 13 p
abbrev ln (l : V) : W := Fin.natAdd 13 l
def offs : Finset V := {0,1,3,9}
def Inc (p l : V) : Prop := ∃ a ∈ offs, p = l+a
instance (p l : V) : Decidable (Inc p l) := by unfold Inc; infer_instance
def Avoid (S : Finset V) (l : V) := ∀ p ∈ S, ¬ Inc p l
instance (S : Finset V) (l : V) : Decidable (Avoid S l) := by unfold Avoid; infer_instance
def Closed (S : Finset V) := ∀ p ∉ S, ∃ l, Avoid S l ∧ Inc p l
def frame (S : Finset V) (i : W) : Bool :=
  decide ((∃ p ∈ S, i=pt p) ∨ ∃ l, i=ln l ∧ Avoid S l)
def pos (p l : V) (i : W) : Bool := decide (i=pt p ∨ i=ln l)
theorem parts : ∀ i : W, (∃ p, i=pt p) ∨ ∃ l, i=ln l := by decide
theorem disj : ∀ p l : V, pt p ≠ ln l := by decide
theorem pp : ∀ p q : V, pt p=pt q → p=q := by decide
theorem ll : ∀ p q : V, ln p=ln q → p=q := by decide

theorem frame_pt (S : Finset V) (p : V) : frame S (pt p)=true ↔ p∈S := by
  simp only [frame,decide_eq_true_eq]
  constructor
  · rintro (⟨q,hq,e⟩|⟨l,e,_⟩)
    · exact (pp _ _ e) ▸ hq
    · exact (disj _ _ e).elim
  · exact fun h => Or.inl ⟨p,h,rfl⟩
theorem frame_ln (S : Finset V) (l : V) : frame S (ln l)=true ↔ Avoid S l := by
  simp only [frame,decide_eq_true_eq]
  constructor
  · rintro (⟨p,_,e⟩|⟨k,e,h⟩)
    · exact (disj _ _ e.symm).elim
    · exact (ll _ _ e) ▸ h
  · exact fun h => Or.inr ⟨l,rfl,h⟩

def Kind (u : Finset V) := Closed u ∧ ((∃ l, ∀ x∈u, Inc x l) ∨ ∃ p, ∀ l, Avoid u l → Inc p l)
instance (u : Finset V) : Decidable (Kind u) := by unfold Kind Closed; infer_instance
def points (q : ℕ) : Finset V := Finset.univ.filter fun p => q.testBit p.val
def pack (A : Finset V) : ℕ := ∑ p∈A, 2^p.val
end PEqualNP.Outside.L_meta_7870.Rows
namespace PEqualNP.Outside.L_meta_7870
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Switch Rows
def covers (C : Circuit) (z : ℕ×ℕ) := ∀ p l, Inc p l →
    (wire C z.1 (pos p l) || wire C z.2 (pos p l))=true
def separates (C : Circuit) (S : Finset (ℕ×ℕ)) := ∀ u, Kind u →
    ∃ z∈S, ¬ (wire C z.1 (frame u) || wire C z.2 (frame u))=true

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
    (v:Fin 5→Bool→Nat→Bool)
    (each:∀i,run gs n (v i false) o≠run gs n (v i true) o)
    (one:∀ w i j,v i false w≠v i true w→v j false w≠v j true w→i=j) :
    4≤gs.length := by
  classical
  obtain ⟨K,hK,dep⟩:=own n o gs hh
  have witness (i:Fin 5):∃w∈K,v i false w≠v i true w := by
    by_contra! h
    exact each i (dep _ _ (fun w hw=>h w hw))
  let f (i:Fin 5) : K := ⟨(witness i).choose,(witness i).choose_spec.1⟩
  have dif (i:Fin 5) : v i false (f i).val ≠ v i true (f i).val := (witness i).choose_spec.2
  have fi:Function.Injective f := by
    intro i j eqn
    have h:=dif i
    rw [eqn] at h
    exact one _ i j h (dif j)
  have sz:=Fintype.card_le_of_injective f fi
  simp only [Fintype.card_fin,Fintype.card_coe] at sz
  omega

def front : List Gate := [⟨.or,[1,2]⟩, ⟨.or,[28,4]⟩, ⟨.or,[29,10]⟩, ⟨.and,[14,30]⟩, ⟨.or,[2,3]⟩, ⟨.or,[32,5]⟩, ⟨.or,[33,11]⟩, ⟨.and,[15,34]⟩, ⟨.or,[3,4]⟩, ⟨.or,[36,6]⟩, ⟨.or,[37,12]⟩, ⟨.and,[16,38]⟩, ⟨.or,[4,5]⟩, ⟨.or,[40,7]⟩, ⟨.or,[41,0]⟩, ⟨.and,[17,42]⟩, ⟨.or,[5,6]⟩, ⟨.or,[44,8]⟩, ⟨.or,[45,1]⟩, ⟨.and,[18,46]⟩, ⟨.or,[6,7]⟩, ⟨.or,[48,9]⟩, ⟨.or,[49,2]⟩, ⟨.and,[19,50]⟩, ⟨.or,[7,8]⟩, ⟨.or,[52,10]⟩, ⟨.or,[53,3]⟩, ⟨.and,[20,54]⟩, ⟨.or,[8,9]⟩, ⟨.or,[56,11]⟩, ⟨.or,[57,4]⟩, ⟨.and,[21,58]⟩, ⟨.or,[9,10]⟩, ⟨.or,[60,12]⟩, ⟨.or,[61,5]⟩, ⟨.and,[22,62]⟩, ⟨.or,[10,11]⟩, ⟨.or,[64,0]⟩, ⟨.or,[65,6]⟩, ⟨.and,[23,66]⟩, ⟨.or,[11,12]⟩, ⟨.or,[68,1]⟩, ⟨.or,[69,7]⟩, ⟨.and,[24,70]⟩, ⟨.or,[12,0]⟩, ⟨.or,[72,2]⟩, ⟨.or,[73,8]⟩, ⟨.and,[25,74]⟩, ⟨.or,[31,35]⟩, ⟨.or,[76,39]⟩, ⟨.or,[77,43]⟩, ⟨.or,[78,47]⟩, ⟨.or,[79,51]⟩, ⟨.or,[80,55]⟩, ⟨.or,[81,59]⟩, ⟨.or,[82,63]⟩, ⟨.or,[83,67]⟩, ⟨.or,[84,71]⟩, ⟨.or,[85,75]⟩]
def liftR (i:Fin 5) (b:Bool) : Nat := if b then [8197, 8198, 8204, 8708, 24580].getD i.val 0 else 8196
def coded (i:Fin 5) (b:Bool) : Nat := if b then [(30165435396 * 2^40 + 32010936325), (27380417600 * 2^40 + 32010936326), (25769821184 * 2^40 + 513047273484), (25777604096 * 2^40 + 32010936836), (140694538683392 * 2^40 + 34158436356)].getD i.val 0 else (25769804800 * 2^40 + 32010936324)

def probe (i:Fin 5) (b:Bool) (j:Fin 26):Bool:=(liftR i b).testBit j.val
def seen (i:Fin 5) (b:Bool):=wiresFrom front (Switch.inp (probe i b))
def port (i:Fin 5) (b:Bool) (j:Nat):Bool := (seen i b).getD j false
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem traceRows : ∀i b,seen i b=List.ofFn (fun j:Fin 87=>(coded i b).testBit j.val) := by decide +kernel
theorem simpleRows : ∀(w:Fin 87) (i j:Fin 5),(coded i false).testBit w.val≠(coded i true).testBit w.val →
 (coded j false).testBit w.val≠(coded j true).testBit w.val → i=j := by decide +kernel
theorem singlePort : ∀ w i j,port i false w≠port i true w→port j false w≠port j true w→i=j := by
  intro w i j hi hj
  simp only [port,traceRows,List.getD_eq_getElem?_getD,List.getElem?_ofFn] at hi hj
  by_cases h:w<87
  · simp only [h,dif_pos,Option.getD_some] at hi hj
    exact simpleRows ⟨w,h⟩ i j hi hj
  · simp [h] at hi
def pv (i:Fin 5):Rows.V := [0,1,3,9,2].getD i.val 0
def lv (i:Fin 5):Rows.V := if i=4 then 1 else 0
theorem incidence : ∀i,Inc (pv i) (lv i) := by decide +kernel
theorem dominates : ∀i j,pos (pv i) (lv i) j=true → probe i true j=true := by decide +kernel
theorem contained : ∀i j,probe i false j=true → frame {2} j=true := by decide +kernel
theorem legal : Rows.Kind ({2}:Finset Rows.V) := by
  unfold Rows.Kind Rows.Closed
  decide +kernel

theorem front66 (gs:List Gate) (out:Nat) (S:Finset (Nat×Nat))
   (hm:Monotone2 (⟨front++gs,out⟩:Circuit))
   (good:∀q∈S,covers (⟨front++gs,out⟩:Circuit) q)
   (sep:separates (⟨front++gs,out⟩:Circuit) S) (two:2≤S.card) :
    66≤(front++gs).length+2*S.card := by
  let C:Circuit := ⟨front++gs,out⟩
  obtain ⟨q,hq,off⟩:=sep {2} legal
  let top:Gate:=⟨.or,[q.1,q.2]⟩
  have ar : ∀g∈gs++[top],g.inputs.length≤2 := by
    intro g hg
    rcases List.mem_append.mp hg with h|h
    · exact (hm g (List.mem_append_right _ h)).2
    · obtain rfl:=List.mem_singleton.mp h
      decide
  have evalPair (i:Fin 5) (b:Bool) :
     run (gs++[top]) 87 (port i b) (87+gs.length) =
        (wire C q.1 (probe i b) || wire C q.2 (probe i b)) := by
    have len:(seen i b).length=87:=by rw [traceRows,List.length_ofFn]
    have eqn:=run_eq (gs++[top]) (seen i b) (87+gs.length)
    rw [len] at eqn
    change run (gs++[top]) 87 (fun j=>(seen i b).getD j false) (87+gs.length) = _
    rw [←eqn, wiresFrom_snoc]
    have length : (wiresFrom gs (seen i b)).length=87+gs.length:=by rw [length_wiresFrom,len]
    rw [getD_snoc, length,if_pos rfl]
    change (GateOp.or.eval ([q.1,q.2].map (fun j=>(wiresFrom gs (seen i b)).getD j false))) =
      ((wiresFrom (front++gs) (Switch.inp (probe i b))).getD q.1 false ||
       (wiresFrom (front++gs) (Switch.inp (probe i b))).getD q.2 false)
    rw [wiresFrom_append]
    simp [seen,GateOp.eval]
  have separated (i:Fin 5) :
     run (gs++[top]) 87 (port i false) (87+gs.length) ≠ run (gs++[top]) 87 (port i true) (87+gs.length) := by
    rw [evalPair,evalPair]
    have on:=good q hq _ _ (incidence i)
    have baseOff:¬(wire C q.1 (probe i false) || wire C q.2 (probe i false))=true := by
      intro bad
      apply off
      exact (show ∀a b:Bool,(a=true ∨ b=true) → (a||b)=true from fun a b=>by cases a <;> cases b <;> simp) _ _ (((show ∀a b:Bool,(a||b)=true → a=true ∨ b=true from fun a b=>by cases a <;> cases b <;> simp) _ _ bad).imp (monoW (shape C hm) (contained i) _) (monoW (shape C hm) (contained i) _))
    have posOn : (wire C q.1 (probe i true) || wire C q.2 (probe i true))=true :=
      (show ∀a b:Bool,(a=true ∨ b=true) → (a||b)=true from fun a b=>by cases a <;> cases b <;> simp) _ _ (((show ∀a b:Bool,(a||b)=true → a=true ∨ b=true from fun a b=>by cases a <;> cases b <;> simp) _ _ on).imp (monoW (shape C hm) (dominates i) _) (monoW (shape C hm) (dominates i) _))
    rw [posOn]
    exact baseOff
  have need:=disjointPrice 87 (87+gs.length) (gs++[top]) ar port separated singlePort
  simp only [List.length_append,List.length_singleton] at need ⊢
  have size:front.length=59:=by decide
  omega
end PEqualNP.Outside.L_meta_7870
