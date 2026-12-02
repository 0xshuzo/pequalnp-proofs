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

theorem row_capacity {W : ℕ → X → Bool} {O A : Finset ℕ} (sh : Shape W O A)
    {R : Type} [Fintype R] (neg : R → X) (S : Finset (ℕ×ℕ))
    (rejects : ∀ r, ∃ z ∈ S, W z.1 (neg r)=false ∧ W z.2 (neg r)=false)
    (collision : ∀ r s : R, r≠s → ∀ z∈S, ∃ x : X, (∀ i, x i=true → (neg r i || neg s i)=true) ∧
       (W z.1 x=true ∨ W z.2 x=true)) :
    Fintype.card R ≤ S.card * 2^A.card := by
  classical
  choose f hf fo using rejects
  let code (r : R) : ↥S × ↥(A.powerset) :=
    (⟨f r,hf r⟩,⟨signature W A (neg r),Finset.mem_powerset.mpr (Finset.filter_subset ..)⟩)
  have hin : Function.Injective code := by
    intro r s e
    by_contra hne
    have e1 : f r = f s := congrArg (fun t : ↥S × ↥(A.powerset) => t.1.val) e
    have ex : signature W A (neg r) = signature W A (neg s) :=
      congrArg (fun t : ↥S × ↥(A.powerset) => t.2.val) e
    obtain ⟨x,hx,h⟩ := collision r s hne (f r) (hf r)
    have hr := fo r
    have hs := fo s
    rw [← e1] at hs
    rcases h with h|h
    · have hit := monoW sh hx _ h
      rw [join_exact sh _ _ ex,hr.1,hs.1] at hit
      contradiction
    · have hit := monoW sh hx _ h
      rw [join_exact sh _ _ ex,hr.2,hs.2] at hit
      contradiction
  simpa using Fintype.card_le_of_injective code hin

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
def pool : Finset ℕ := ([0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 16, 17, 18, 20, 22, 24, 32, 33, 34, 36, 40, 44, 48, 49, 64, 65, 66, 68, 72, 80, 88, 96, 98, 128, 129, 130, 132, 136, 144, 145, 160, 161, 176, 192, 196, 207, 256, 257, 258, 260, 261, 264, 272, 288, 290, 320, 322, 349, 352, 384, 392, 414, 467, 512, 513, 514, 515, 516, 520, 521, 522, 528, 544, 576, 580, 629, 640, 644, 698, 704, 768, 784, 828, 873, 934, 1024, 1025, 1026, 1028, 1030, 1032, 1040, 1042, 1044, 1056, 1088, 1089, 1133, 1152, 1160, 1191, 1258, 1280, 1288, 1337, 1396, 1408, 1536, 1565, 1568, 1656, 1746, 1829, 1868, 1873, 1917, 1923, 2048, 2049, 2050, 2052, 2056, 2060, 2064, 2080, 2084, 2088, 2112, 2113, 2135, 2176, 2178, 2205, 2266, 2304, 2320, 2331, 2382, 2439, 2505, 2516, 2527, 2560, 2576, 2599, 2674, 2792, 2816, 2977, 3072, 3073, 3130, 3136, 3312, 3363, 3492, 3658, 3717, 3736, 3746, 3834, 3846, 4007, 4096, 4097, 4098, 4100, 4101, 4104, 4112, 4120, 4128, 4160, 4168, 4176, 4199, 4224, 4226, 4270, 4329, 4352, 4353, 4356, 4410, 4532, 4608, 4640, 4662, 4691, 4764, 4878, 5010, 5032, 5054, 5057, 5120, 5152, 5163, 5198, 5261, 5315, 5348, 5359, 5395, 5584, 5632, 5777, 5954, 6099, 6144, 6146, 6195, 6260, 6272, 6441, 6624, 6677, 6726, 6753, 6775, 6793, 6984, 7145, 7193, 7316, 7434, 7472, 7483, 7492, 7668, 7692, 7837, 8014, 8191] : List ℕ).toFinset

set_option maxRecDepth 16000 in
theorem card_pool : pool.card=236 := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem encode_pool : ∀ q ∈ pool, pack (points q)=q := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal0 : ∀ q ∈ ([0, 1, 2, 3, 4, 5, 6, 8] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal1 : ∀ q ∈ ([9, 10, 11, 12, 16, 17, 18, 20] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal2 : ∀ q ∈ ([22, 24, 32, 33, 34, 36, 40, 44] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal3 : ∀ q ∈ ([48, 49, 64, 65, 66, 68, 72, 80] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal4 : ∀ q ∈ ([88, 96, 98, 128, 129, 130, 132, 136] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal5 : ∀ q ∈ ([144, 145, 160, 161, 176, 192, 196, 207] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal6 : ∀ q ∈ ([256, 257, 258, 260, 261, 264, 272, 288] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal7 : ∀ q ∈ ([290, 320, 322, 349, 352, 384, 392, 414] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal8 : ∀ q ∈ ([467, 512, 513, 514, 515, 516, 520, 521] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal9 : ∀ q ∈ ([522, 528, 544, 576, 580, 629, 640, 644] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal10 : ∀ q ∈ ([698, 704, 768, 784, 828, 873, 934, 1024] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal11 : ∀ q ∈ ([1025, 1026, 1028, 1030, 1032, 1040, 1042, 1044] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal12 : ∀ q ∈ ([1056, 1088, 1089, 1133, 1152, 1160, 1191, 1258] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal13 : ∀ q ∈ ([1280, 1288, 1337, 1396, 1408, 1536, 1565, 1568] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal14 : ∀ q ∈ ([1656, 1746, 1829, 1868, 1873, 1917, 1923, 2048] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal15 : ∀ q ∈ ([2049, 2050, 2052, 2056, 2060, 2064, 2080, 2084] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal16 : ∀ q ∈ ([2088, 2112, 2113, 2135, 2176, 2178, 2205, 2266] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal17 : ∀ q ∈ ([2304, 2320, 2331, 2382, 2439, 2505, 2516, 2527] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal18 : ∀ q ∈ ([2560, 2576, 2599, 2674, 2792, 2816, 2977, 3072] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal19 : ∀ q ∈ ([3073, 3130, 3136, 3312, 3363, 3492, 3658, 3717] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal20 : ∀ q ∈ ([3736, 3746, 3834, 3846, 4007, 4096, 4097, 4098] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal21 : ∀ q ∈ ([4100, 4101, 4104, 4112, 4120, 4128, 4160, 4168] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal22 : ∀ q ∈ ([4176, 4199, 4224, 4226, 4270, 4329, 4352, 4353] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal23 : ∀ q ∈ ([4356, 4410, 4532, 4608, 4640, 4662, 4691, 4764] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal24 : ∀ q ∈ ([4878, 5010, 5032, 5054, 5057, 5120, 5152, 5163] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal25 : ∀ q ∈ ([5198, 5261, 5315, 5348, 5359, 5395, 5584, 5632] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal26 : ∀ q ∈ ([5777, 5954, 6099, 6144, 6146, 6195, 6260, 6272] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal27 : ∀ q ∈ ([6441, 6624, 6677, 6726, 6753, 6775, 6793, 6984] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal28 : ∀ q ∈ ([7145, 7193, 7316, 7434, 7472, 7483, 7492, 7668] : List ℕ).toFinset, Kind (points q) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem legal29 : ∀ q ∈ ([7692, 7837, 8014, 8191] : List ℕ).toFinset, Kind (points q) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem legal_pool : ∀ q ∈ pool, Kind (points q) := by
  intro q h
  have tab : pool = ([0, 1, 2, 3, 4, 5, 6, 8] : List ℕ).toFinset ∪ ([9, 10, 11, 12, 16, 17, 18, 20] : List ℕ).toFinset ∪ ([22, 24, 32, 33, 34, 36, 40, 44] : List ℕ).toFinset ∪ ([48, 49, 64, 65, 66, 68, 72, 80] : List ℕ).toFinset ∪ ([88, 96, 98, 128, 129, 130, 132, 136] : List ℕ).toFinset ∪ ([144, 145, 160, 161, 176, 192, 196, 207] : List ℕ).toFinset ∪ ([256, 257, 258, 260, 261, 264, 272, 288] : List ℕ).toFinset ∪ ([290, 320, 322, 349, 352, 384, 392, 414] : List ℕ).toFinset ∪ ([467, 512, 513, 514, 515, 516, 520, 521] : List ℕ).toFinset ∪ ([522, 528, 544, 576, 580, 629, 640, 644] : List ℕ).toFinset ∪ ([698, 704, 768, 784, 828, 873, 934, 1024] : List ℕ).toFinset ∪ ([1025, 1026, 1028, 1030, 1032, 1040, 1042, 1044] : List ℕ).toFinset ∪ ([1056, 1088, 1089, 1133, 1152, 1160, 1191, 1258] : List ℕ).toFinset ∪ ([1280, 1288, 1337, 1396, 1408, 1536, 1565, 1568] : List ℕ).toFinset ∪ ([1656, 1746, 1829, 1868, 1873, 1917, 1923, 2048] : List ℕ).toFinset ∪ ([2049, 2050, 2052, 2056, 2060, 2064, 2080, 2084] : List ℕ).toFinset ∪ ([2088, 2112, 2113, 2135, 2176, 2178, 2205, 2266] : List ℕ).toFinset ∪ ([2304, 2320, 2331, 2382, 2439, 2505, 2516, 2527] : List ℕ).toFinset ∪ ([2560, 2576, 2599, 2674, 2792, 2816, 2977, 3072] : List ℕ).toFinset ∪ ([3073, 3130, 3136, 3312, 3363, 3492, 3658, 3717] : List ℕ).toFinset ∪ ([3736, 3746, 3834, 3846, 4007, 4096, 4097, 4098] : List ℕ).toFinset ∪ ([4100, 4101, 4104, 4112, 4120, 4128, 4160, 4168] : List ℕ).toFinset ∪ ([4176, 4199, 4224, 4226, 4270, 4329, 4352, 4353] : List ℕ).toFinset ∪ ([4356, 4410, 4532, 4608, 4640, 4662, 4691, 4764] : List ℕ).toFinset ∪ ([4878, 5010, 5032, 5054, 5057, 5120, 5152, 5163] : List ℕ).toFinset ∪ ([5198, 5261, 5315, 5348, 5359, 5395, 5584, 5632] : List ℕ).toFinset ∪ ([5777, 5954, 6099, 6144, 6146, 6195, 6260, 6272] : List ℕ).toFinset ∪ ([6441, 6624, 6677, 6726, 6753, 6775, 6793, 6984] : List ℕ).toFinset ∪ ([7145, 7193, 7316, 7434, 7472, 7483, 7492, 7668] : List ℕ).toFinset ∪ ([7692, 7837, 8014, 8191] : List ℕ).toFinset := by decide +kernel
  rw [tab] at h
  simp only [Finset.mem_union] at h
  rcases h with h|hfinal
  case inr => exact legal29 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal28 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal27 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal26 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal25 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal24 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal23 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal22 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal21 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal20 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal19 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal18 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal17 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal16 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal15 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal14 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal13 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal12 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal11 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal10 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal9 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal8 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal7 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal6 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal5 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal4 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal3 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal2 _ hfinal
  rcases h with h|hfinal
  case inr => exact legal1 _ hfinal
  exact legal0 _ h

theorem cross (A B : Finset V) (h : A ≠ B) (ca : Closed A) (cb : Closed B) :
    ∃ p l, Inc p l ∧ ∀ i : W, pos p l i=true → (frame A i || frame B i)=true := by
  have step (S T : Finset V) (hs : ¬ S ⊆ T) (ct : Closed T) :
      ∃ p l, Inc p l ∧ ∀ i : W, pos p l i=true → (frame S i || frame T i)=true := by
    obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp hs
    obtain ⟨l,hl,inc⟩ := ct p hp'
    refine ⟨p,l,inc,?_⟩
    intro i hi
    rcases (of_decide_eq_true hi : i=pt p ∨ i=ln l) with rfl|rfl
    · simp [(frame_pt S p).mpr hp]
    · simp only [(frame_ln T l).mpr hl,Bool.or_true]
  by_cases sub : A ⊆ B
  · obtain ⟨p,l,inc,hh⟩ := step B A (fun ba => h (Finset.Subset.antisymm sub ba)) ca
    exact ⟨p,l,inc,fun i hi => by simpa [Bool.or_comm] using hh i hi⟩
  · exact step A B sub cb

end PEqualNP.Outside.L_meta_7870.Rows

namespace PEqualNP.Outside.L_meta_7870
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Switch Rows
def covers (C : Circuit) (z : ℕ×ℕ) := ∀ p l, Inc p l →
    (wire C z.1 (pos p l) || wire C z.2 (pos p l))=true
def separates (C : Circuit) (S : Finset (ℕ×ℕ)) := ∀ u, Kind u →
    ∃ z∈S, ¬ (wire C z.1 (frame u) || wire C z.2 (frame u))=true
end PEqualNP.Outside.L_meta_7870
namespace PEqualNP.Outside.L_meta_7870.Switch
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
noncomputable section

def armMask (W : ℕ → X → Bool) (D : Finset ℕ) (which : ℕ → ℕ) (x : X) :=
  D.filter fun w => W (which w) x=true

theorem mask_equal {W : ℕ → X → Bool} {D : Finset ℕ} {which : ℕ → ℕ} {x y : X}
    (h : armMask W D which x = armMask W D which y) {w : ℕ} (hw : w∈D) :
    W (which w) x=W (which w) y := by
  have hh : w∈armMask W D which x ↔ w∈armMask W D which y := by rw [h]
  simp only [armMask,Finset.mem_filter,hw,true_and] at hh
  cases hx : W (which w) x <;> cases hy : W (which w) y <;> simp_all

theorem decidedJoin {W O A} (sh : Shape W O A) (D : Finset ℕ) (which : ℕ → ℕ)
    (allowed : ∀ w∈D,firstAnd W w (which w)) (x y : X)
    (prefixEq : armMask W D which x=armMask W D which y)
    (suffixEq : armMask W (A \ D) (first W) x=armMask W (A \ D) (first W) y) :
    ∀ w,W w (fun i => x i || y i)=(W w x || W w y) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rcases sh w with ⟨b,h⟩|⟨u,h⟩|⟨a,ha,b,hb,⟨hw,h⟩|⟨_,h⟩⟩
    · simp [h]
    · simp only [h]
    · have harm : ∃ t, firstAnd W w t ∧ W t x=W t y := by
        by_cases chosen : w∈D
        · exact ⟨which w,allowed w chosen,mask_equal prefixEq chosen⟩
        · exact ⟨first W w,first_ok ⟨a,ha,b,hb,h⟩,
            mask_equal suffixEq (Finset.mem_sdiff.mpr ⟨hw,chosen⟩)⟩
      obtain ⟨t,⟨ht,u,hu,e⟩,eq⟩ := harm
      simp only [e,ih t ht,ih u hu,eq]
      cases W t y <;> simp
    · simp only [h,ih a ha,ih b hb]
      grind

theorem bin_card {W O A} (sh : Shape W O A) (D : Finset ℕ) (sub : D⊆A)
    (which : ℕ → ℕ) (allowed : ∀ w∈D,firstAnd W w (which w))
    {R : Type} [Fintype R] (neg : R → X) (S : Finset (ℕ×ℕ))
    (prefixEq : ∀ r s,armMask W D which (neg r)=armMask W D which (neg s))
    (rejects : ∀ r, ∃ z∈S,W z.1 (neg r)=false ∧ W z.2 (neg r)=false)
    (collision : ∀ r s : R,r≠s → ∀ z∈S,∃ x : X,(∀ i,x i=true → (neg r i || neg s i)=true) ∧
        (W z.1 x=true ∨ W z.2 x=true)) :
    Fintype.card R ≤ S.card*2^(A.card-D.card) := by
  classical
  choose f hf fo using rejects
  let T := A \ D
  let code (r : R) : ↥S × ↥T.powerset :=
    (⟨f r,hf r⟩,⟨armMask W T (first W) (neg r),Finset.mem_powerset.mpr (Finset.filter_subset ..)⟩)
  have inject : Function.Injective code := by
    intro r s e
    by_contra diff
    have common : f r=f s := congrArg (fun t : ↥S × ↥T.powerset => t.1.val) e
    have tail : armMask W T (first W) (neg r)=armMask W T (first W) (neg s) :=
      congrArg (fun t : ↥S × ↥T.powerset => t.2.val) e
    obtain ⟨x,less,hit⟩ := collision r s diff (f r) (hf r)
    have hs := fo s
    rw [←common] at hs
    have joined := decidedJoin sh D which allowed _ _ (prefixEq r s) tail
    rcases hit with h|h
    · have b := monoW sh less _ h
      rw [joined,(fo r).1,hs.1] at b
      contradiction
    · have b := monoW sh less _ h
      rw [joined,(fo r).2,hs.2] at b
      contradiction
  simpa [T,Finset.card_sdiff_of_subset sub] using Fintype.card_le_of_injective code inject

def arms (C : Circuit) (w : ℕ) : ℕ×ℕ :=
  let clip := fun a => if a<w then a else 27
  match (gateAt C (w-28)).inputs with
  | [] => (26,26)
  | [a] => (clip a,clip a)
  | a::b::_ => (clip a,clip b)

theorem physicalArms (C : Circuit) (hm : Monotone2 C) (w : ℕ) (hw : w∈ands C) :
    (arms C w).1 < w ∧ (arms C w).2 < w ∧
    ∀ x,wire C w x = (wire C (arms C w).1 x && wire C (arms C w).2 x) := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨range,hand⟩ := Finset.mem_filter.mp hj
  have jlt : j<C.gates.length := Finset.mem_range.mp range
  let g := C.gates[j]
  have atG : gateAt C j=g := by simp [gateAt,g,List.getD_eq_getElem?_getD,jlt]
  obtain ⟨op,len⟩ := hm g (List.getElem_mem jlt)
  change g.op = .and ∨ g.op = .or at op
  have hop : g.op=.and := by
    rcases op with h|h
    · exact h
    · simp [atG,h,GateOp.eval] at hand
  let clip (i : ℕ) := if i<28+j then i else 27
  have clipLt (i : ℕ) : clip i<28+j := by dsimp [clip];split <;> omega
  have bit (x : X) (i : ℕ) :
      ((C.gates.take j).foldl stepWire (inp x)).getD i false = wire C (clip i) x := by
    by_cases h : i<28+j
    · simp only [clip,if_pos h,wire]
      exact wires_getD_take_eq C (inp x) j i jlt.le (by rw [inplen];omega)
    · simp only [clip,if_neg h,at27]
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none]
      · rfl
      · rw [foldl_step_len,inplen,List.length_take,Nat.min_eq_left jlt.le];omega
  have eval (x : X) : wire C (28+j) x = g.op.eval (g.inputs.map fun i => wire C (clip i) x) := by
    have h := wires_getD_gate C (inp x) j jlt
    rw [inplen] at h
    rw [wire,h]
    congr 1
    exact List.map_congr_left fun i _ => bit x i
  have jval : 28+j-28=j := by omega
  match hh : g.inputs with
  | [] => simp [arms,jval,atG,hh,eval,hop,GateOp.eval,at26] <;> omega
  | [a] =>
    refine ⟨by simpa [arms,jval,atG,hh,clip] using clipLt a,by simpa [arms,jval,atG,hh,clip] using clipLt a,?_⟩
    intro x; simp [arms,jval,atG,hh,eval,hop,GateOp.eval,clip]
  | [a,b] =>
    refine ⟨by simpa [arms,jval,atG,hh,clip] using clipLt a,by simpa [arms,jval,atG,hh,clip] using clipLt b,?_⟩
    intro x; simp [arms,jval,atG,hh,eval,hop,GateOp.eval,clip]
  | _::_::_::_ => simp [hh] at len

def choice (C : Circuit) (right : ℕ → Bool) (w : ℕ) : ℕ :=
  if right w then (arms C w).2 else (arms C w).1

theorem choiceAnd (C : Circuit) (hm : Monotone2 C) (right : ℕ → Bool) (w : ℕ) (hw : w∈ands C) :
    firstAnd (wire C) w (choice C right w) := by
  obtain ⟨a,b,h⟩ := physicalArms C hm w hw
  cases v : right w
  · exact ⟨by simpa [choice,v] using a,(arms C w).2,b,by simpa [choice,v] using h⟩
  · exact ⟨by simpa [choice,v] using b,(arms C w).1,a,fun x => by simpa [choice,v,Bool.and_comm] using h x⟩
end
end PEqualNP.Outside.L_meta_7870.Switch

namespace PEqualNP.Outside.L_meta_7870
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Switch Rows

noncomputable def prefixBin (C : Circuit) (D : Finset ℕ) (right : ℕ → Bool) (key : Finset ℕ) :=
  pool.filter fun r => armMask (wire C) D (choice C right) (frame (points r))=key

theorem prefixCapacity (C : Circuit) (hm : Monotone2 C) (S : Finset (ℕ×ℕ))
    (h : ∀ z∈S,covers C z) (sep : separates C S) (D : Finset ℕ) (sub : D⊆ands C)
    (right : ℕ → Bool) (key : Finset ℕ) :
    (prefixBin C D right key).card ≤ S.card * 2^((ands C).card-D.card) := by
  classical
  let P := prefixBin C D right key
  let mask (r : ↥P) := points r.val
  have mem (r : ↥P) : r.val∈pool := (Finset.mem_filter.mp r.property).1
  have good (r : ↥P) : Kind (mask r) := legal_pool r.val (mem r)
  have inj : Function.Injective mask := by
    intro r s hh
    apply Subtype.ext
    exact (encode_pool r.val (mem r)).symm.trans ((congrArg pack hh).trans (encode_pool s.val (mem s)))
  have res := bin_card (shape C hm) D sub (choice C right) (fun w hw=>choiceAnd C hm right w (sub hw))
    (fun r : ↥P => frame (mask r)) S
    (by intro r s; exact (Finset.mem_filter.mp r.property).2.trans (Finset.mem_filter.mp s.property).2.symm)
    (by intro r; obtain ⟨z,hz,hr⟩ := sep _ (good r);exact ⟨z,hz,Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hr)⟩)
    (by
      intro r s diff z hz
      obtain ⟨p,l,edge,less⟩ := cross (mask r) (mask s) (fun e => diff (inj e)) (good r).1 (good s).1
      exact ⟨pos p l,less,by simpa only [Bool.or_eq_true] using h z hz p l edge⟩)
  simpa [P] using res
end PEqualNP.Outside.L_meta_7870

namespace PEqualNP.Outside.L_meta_7870
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Switch

def firstAndGates (C : Circuit) (j : ℕ) : Finset ℕ :=
  (((ands C).sort (· ≤ ·)).take j).toFinset

theorem firstAndGates_subset (C : Circuit) (j : ℕ) : firstAndGates C j ⊆ ands C := by
  intro w h
  have ht := List.mem_toFinset.mp h
  have hl := List.mem_of_mem_take ht
  simpa using hl

theorem firstAndGates_card (C : Circuit) {j : ℕ} (hj : j≤(ands C).card) :
    (firstAndGates C j).card=j := by
  let L := (ands C).sort (· ≤ ·)
  have hn : L.Nodup := (ands C).sort_nodup _
  have sub : (L.take j).Nodup := by
    first | exact hn.take _ | exact (List.take_sublist j L).nodup hn
  change (L.take j).toFinset.card=j
  rw [List.toFinset_card_of_nodup sub,List.length_take]
  simpa [L] using (Nat.min_eq_left hj)

theorem firstJCapacity (C : Circuit) (hm : Monotone2 C) (S : Finset (ℕ×ℕ))
    (h : ∀ z∈S,covers C z) (sep : separates C S) (j : ℕ) (hj : j≤(ands C).card)
    (right : ℕ → Bool) (key : Finset ℕ) :
    (prefixBin C (firstAndGates C j) right key).card ≤ S.card*2^((ands C).card-j) := by
  simpa only [firstAndGates_card C hj] using
    prefixCapacity C hm S h sep _ (firstAndGates_subset C j) right key

theorem four_gates_price (C : Circuit) (hm : Monotone2 C) (S : Finset (ℕ×ℕ))
    (h : ∀ z∈S,covers C z) (sep : separates C S) (enough : 4≤(ands C).card)
    (large : ∃ right key,17≤(prefixBin C (firstAndGates C 4) right key).card) :
    17≤S.card*2^((ands C).card-4) := by
  obtain ⟨r,k,hk⟩ := large
  exact hk.trans (firstJCapacity C hm S h sep 4 enough r k)

theorem fourNumeric (a k : ℕ) (bound : 17≤k*2^(a-4)) :
    (k≤2 → 8≤a) ∧ (k≤4 → 7≤a) ∧ (k≤8 → 6≤a) := by
  constructor
  · intro hk
    by_contra! h
    have p : (2:ℕ)^(a-4) ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
    have z := Nat.mul_le_mul hk p
    norm_num at z
    omega
  constructor
  · intro hk
    by_contra! h
    have p : (2:ℕ)^(a-4) ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    have z := Nat.mul_le_mul hk p
    norm_num at z
    omega
  · intro hk
    by_contra! h
    have p : (2:ℕ)^(a-4) ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    have z := Nat.mul_le_mul hk p
    norm_num at z
    omega
end PEqualNP.Outside.L_meta_7870
