import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25131
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig := if d = 0 then a &&& b else a ||| b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
theorem bin_comm (d : Nat) (a b : Sig) : bin d a b = bin d b a := by
  unfold bin; split <;> [exact BitVec.and_comm a b; exact BitVec.or_comm a b]
def LiveA (target : Sig) : Nat → Nat → Finset Sig → Prop
  | 0, t, S => t = 0 ∧ S = {target} ∧ proper target
  | k + 1, t, S =>
    (∃ (u : Nat) (U : Finset Sig) (a : Sig), t = u + 1 ∧ S = insert a U ∧ proper a ∧
      neg a ∉ insert a U ∧ LiveA target k u (insert (neg a) U)) ∨
    (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧
      LiveA target k t (insert (bin d a b) U))
theorem LiveA.stop {target : Sig} (hp : proper target) : LiveA target 0 0 {target} := ⟨rfl, rfl, hp⟩
theorem LiveA.unary {target : Sig} {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
    (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)) :
    LiveA target (k + 1) (t + 1) (insert a U) :=
  Or.inl ⟨t, U, a, rfl, rfl, ha, hfresh, tail⟩
theorem LiveA.binary {target : Sig} {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)) :
    LiveA target (k + 1) t (insert a (insert b U)) :=
  Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem LiveA.ind {target : Sig} {motive : ∀ (k t : Nat) (S : Finset Sig), LiveA target k t S → Prop}
    (stop : ∀ (hp : proper target), motive 0 0 {target} (LiveA.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)),
      motive k t (insert (neg a) U) tail → motive (k + 1) (t + 1) (insert a U) (LiveA.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)),
      motive k t (insert (bin d a b) U) tail →
      motive (k + 1) t (insert a (insert b U)) (LiveA.binary hd ha hb hab hfresh tail))
    {k t : Nat} {S : Finset Sig} (h : LiveA target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u, U, a, rfl, rfl, ha, hf, tail⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary hd ha hb hab hf tail (ih tail)
private lemma liveA_proper {target k t S} (h : LiveA target k t S) : ∀ a ∈ S, proper a := by
  induction h using LiveA.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | unary ha hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma liveA_size {target k t S} (h : LiveA target k t S) : t ≤ k ∧ S.card + t ≤ k + 1 := by
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.add_zero, Nat.zero_add, Nat.le_refl, and_self]
  | @unary k t U a ha hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    exact ⟨by omega, by omega⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega, by omega⟩
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) = (if d = 0 then bit i a && bit i b else bit i a || bit i b) := by
  unfold bin; split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (bin 0) one
  | .or => xs.foldr (bin 1) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def witnessA (w : List Sig) (z : Sig) : Prop :=
  (∃ a, a ∈ w ∧ proper a ∧ z = neg a) ∨
  (∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧ bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
private lemma bin_repA {w a b} (d : Nat) (hd : d < 2) (ha : represented w a) (hb : represented w b) :
    represented w (bin d a b) ∨ witnessA w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, _, _, _, _⟩ := bin_laws a
  obtain ⟨_, _, _, _, _, _, b7, b8, b9, b10⟩ := bin_laws b
  have hd01 : d = 0 ∨ d = 1 := by omega
  by_cases he : a = b
  · subst b; left; rcases hd01 with rfl | rfl
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left; rcases hd01 with rfl | rfl
    · exact b7.symm ▸ rz
    · exact b8.symm ▸ hb
  · left; rcases hd01 with rfl | rfl
    · exact b9.symm ▸ hb
    · exact b10.symm ▸ ro
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left; rcases hd01 with rfl | rfl
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
  · left; rcases hd01 with rfl | rfl
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
  exact Or.inr (Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩)
private lemma neg_repA {w a} (ha : represented w a) : represented w (neg a) ∨ witnessA w (neg a) := by
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · exact Or.inl (by rw [neg_laws.1]; exact Or.inr (fun h => h.2 rfl))
  · exact Or.inl (by rw [neg_laws.2]; exact Or.inr (fun h => h.1 rfl))
  · exact Or.inr (Or.inl ⟨a, ham, hap, rfl⟩)
private lemma get_repA (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun hp => hp.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)
private lemma gate_repA (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    represented w (gv w g) ∨ witnessA w (gv w g) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Nat) (hd : d < 2) :
      represented w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) ∨
      witnessA w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) := by
    have unit (v : Sig) : bin d v (if d = 0 then one else zero) = v := by
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact (bin_laws v).1
      · exact (bin_laws v).2.1
    cases l with
    | nil =>
      left; have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact Or.inr (fun hp => hp.2 rfl)
      · exact Or.inr (fun hp => hp.1 rfl)
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_repA w i)
      | cons j l =>
        cases l with
        | cons _ _ => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact bin_repA d hd (get_repA w i) (get_repA w j)
  rcases ho with rfl | rfl | rfl
  · exact prim 0 (by decide)
  · exact prim 1 (by decide)
  · cases l with
    | nil => exact Or.inl (by simp only [gv, List.map_nil, List.headD_nil, neg_laws.1]; exact Or.inr (fun hp => hp.2 rfl))
    | cons i _ => exact neg_repA (get_repA w i)
private lemma pull_gateA {target} {w : List Sig} {z : Sig} {k t S} (h : LiveA target k t S)
    (hz : represented w z ∨ witnessA w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ LiveA target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
      rcases (List.mem_append.mp (sub a ha)).imp id List.mem_singleton.mp with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveA_proper h z hm
      rcases hz with hr | (⟨a, ha, pa, rfl⟩ | ⟨d, a, b, hd, ha, hb, pa, pb, hab, rfl⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · let U := S.erase (neg a)
        have ht : LiveA target k t (insert (neg a) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : neg a ∉ insert a U := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.unary pa hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; exact hu v hv⟩
      · let U := S.erase (bin d a b)
        have ht : LiveA target k t (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extractA {target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper target) (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ LiveA target k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, 0, {target}, Nat.zero_le _, LiveA.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, t, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_repA w g (legal g (List.mem_cons_self ..))
    obtain ⟨l, u, T, hl, hu, hT⟩ := pull_gateA ht rep hs
    exact ⟨l, u, T, by simp only [List.length_cons]; omega, hu, hT⟩
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some _ => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (bin 0 _ _) = (_ && _)
      rw [bit_bin]; simp only [ite_true]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (bin 1 _ _) = (_ || _)
      rw [bit_bin]; simp only [Nat.reduceEqDiff, ite_false]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil => change bit i (neg zero) = !false; rw [bit_neg, bit_zero]
    | cons _ _ => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then fun r => a r && b r else fun r => a r || b r
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def AvailableA {R} (pool : List (Wire R)) (v : Wire R) : Prop := v ∈ pool ∨ Constant v
def supplyA {R} (pool xs : List (Wire R)) := ∀ a ∈ xs, AvailableA pool a
def ReachA {R} (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c =>
    (∃ (bank : List (Wire R)) (a : Wire R), ReachA roots p bank ∧ AvailableA bank a ∧ c = inv a :: bank) ∨
    (∃ (d : Nat) (bank : List (Wire R)) (a b : Wire R), d < 2 ∧ ReachA roots p bank ∧
      AvailableA bank a ∧ AvailableA bank b ∧ c = combine d a b :: bank)
theorem ReachA.start {R} {roots : List (Wire R)} : ReachA roots 0 roots := rfl
theorem ReachA.one {R} {roots : List (Wire R)} {p bank a} (h : ReachA roots p bank)
    (ha : AvailableA bank a) : ReachA roots (p + 1) (inv a :: bank) :=
  Or.inl ⟨bank, a, h, ha, rfl⟩
theorem ReachA.two {R} {roots : List (Wire R)} {p bank a b} (d : Nat) (hd : d < 2) (h : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) : ReachA roots (p + 1) (combine d a b :: bank) :=
  Or.inr ⟨d, bank, a, b, hd, h, ha, hb, rfl⟩
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def RunA {R} (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs =>
    (∃ (ka : Bool) (a : Wire R) (rest : List (Wire R)), (a :: rest).Perm zs ∧
      RunA goal s (inv a :: kept ka a rest)) ∨
    (∃ (d : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), d < 2 ∧ (a :: b :: rest).Perm zs ∧
      RunA goal s (combine d a b :: kept ka a (kept kb b rest)))
theorem RunA.stop {R} {goal : Wire R} : RunA goal 0 [goal] := List.Perm.refl _
theorem RunA.perm {R} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : RunA goal s xs) : RunA goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    rcases h with ⟨ka, a, rest, q, h⟩ | ⟨d, ka, kb, a, b, rest, hd, q, h⟩
    · exact Or.inl ⟨ka, a, rest, q.trans p, h⟩
    · exact Or.inr ⟨d, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem RunA.one {R} {goal : Wire R} {s : Nat} {a : Wire R} {rest : List (Wire R)} (ka : Bool)
    (h : RunA goal s (inv a :: kept ka a rest)) : RunA goal (s + 1) (a :: rest) :=
  Or.inl ⟨ka, a, rest, List.Perm.refl _, h⟩
theorem RunA.two {R} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (d : Nat) (hd : d < 2) (ka kb : Bool)
    (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))) : RunA goal (s + 1) (a :: b :: rest) :=
  Or.inr ⟨d, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem RunA.ind {R} {goal : Wire R} {motive : ∀ s ws, RunA goal s ws → Prop}
    (stop : motive 0 [goal] RunA.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : RunA goal s xs), motive s xs h → motive s zs (RunA.perm p h))
    (one : ∀ {s a rest} (ka : Bool) (h : RunA goal s (inv a :: kept ka a rest)),
      motive s _ h → motive (s + 1) (a :: rest) (RunA.one ka h))
    (two : ∀ {s a b rest} (d : Nat) (hd : d < 2) (ka kb : Bool) (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (RunA.two d hd ka kb h))
    {s ws} (h : RunA goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h RunA.stop stop
  | succ s ih =>
    rcases h with ⟨ka, a, rest, p, h⟩ | ⟨d, ka, kb, a, b, rest, hd, p, h⟩
    · exact perm p (RunA.one ka h) (one ka h (ih h))
    · exact perm p (RunA.two d hd ka kb h) (two d hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem both_constant {R} {a b : Wire R} (d) (h : Constant a) (g : Constant b) : Constant (combine d a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; unfold combine; split <;> exact ⟨_, rfl⟩
theorem from_constant {R} (d) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : AvailableA bank a) (hb : AvailableA bank b) : AvailableA bank (combine d a b) := by
  unfold combine
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.false_and]⟩
    · simpa only [Bool.true_and] using hb
    · simpa only [Bool.false_or] using hb
    · exact Or.inr ⟨true, by funext x; simp only [Bool.true_or]⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.and_false]⟩
    · simpa only [Bool.and_true] using ha
    · simpa only [Bool.or_false] using ha
    · exact Or.inr ⟨true, by funext x; simp only [Bool.or_true]⟩
theorem availableA_cons {R} {bank v} (w : Wire R) (h : AvailableA bank v) : AvailableA (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) id
theorem extend_oneA {R} (roots : List (Wire R)) {p bank a} (hp : ReachA roots p bank)
    (ha : AvailableA bank a) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (inv a) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a ≤ p + 1 + cost (inv a) := by
  classical
  by_cases c : Constant a
  · refine ⟨p, bank, hp, Or.inr (inv_constant c), fun _ h => h, ?_⟩
    simp only [cost, c, inv_constant c, ite_true]; omega
  · refine ⟨p + 1, _, ReachA.one hp ha, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, c, ite_false]; omega
theorem extend_twoA {R} (roots : List (Wire R)) {p bank a b} (d : Nat) (hd : d < 2) (hp : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (combine d a b) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine d a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant d c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant d ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ReachA.two d hd hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contractionA {R} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : RunA goal s ws) (roots : List (Wire R)) {p bank}
    (hp : ReachA roots p bank) (hs : supplyA bank ws) :
    ∃ q next, ReachA roots q next ∧ AvailableA next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using RunA.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supplyA bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @one s a rest ka _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_oneA roots hp (hs a (List.mem_cons_self ..))
    have ht : supplyA T (inv a :: kept ka a rest) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ hh
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a rest ka
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons]
    omega
  | @two s a b rest d hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_twoA roots d hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supplyA T (combine d a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = combine d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, combine]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase1 (a : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (U.erase a) else U.erase a) = U := by
  ext j; by_cases aa : a ∈ U
  · simp only [decide_eq_true aa, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2), fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨ha, hj⟩⟩
  · simp only [decide_eq_false aa, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun h => h.2, fun hj => ⟨fun ha => aa (ha ▸ hj), hj⟩⟩
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_runA {T : Sig} {k t S} (h : LiveA T k t S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : RunA (observe T) k (v.map observe) := by
  classical
  induction h using LiveA.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact RunA.perm (eq.map _) RunA.stop
  | @unary k t U a ha fresh _ ih =>
    let rest := (U.erase a).toList
    let ka := decide (a ∈ U)
    let tail := kept ka a rest
    have er : rest.toFinset = U.erase a := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have nd := kept_nd ka a rest hr ar
    have ht : tail.toFinset = U := by
      change (kept ka a rest).toFinset = U
      rw [kept_fin, er]; exact kept_insert_erase1 a U
    have hf : neg a ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz))
    have progress := ih (neg a :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((neg a :: kept ka a rest).map observe) at progress
    rw [List.map_cons, map_kept, obs_neg] at progress
    have perm : (a :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨ar, hr⟩) hv
      rw [List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => Or.inr h.2), fun h => h.elim Or.inl (fun hj => if ha' : j = a then Or.inl ha' else Or.inr ⟨ha', hj⟩)⟩
    exact RunA.perm (perm.map _) (RunA.one ka progress)
  | @binary k t U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]; exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact RunA.perm (perm.map _) (RunA.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  apply bit_ext; intro r; rw [bit_table, bit_neg, bit_table]; rfl
theorem table_comb (d : Nat) (f g : Wire Row) : table (combine d f g) = bin d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_bin, bit_table, bit_table]; unfold combine; split_ifs <;> rfl
theorem availableA_rep {bank : List (Wire Row)} {a} (h : AvailableA bank a) : represented (bank.map table) (table a) := by
  rcases h with hm | ⟨b, rfl⟩
  · exact Or.inl (List.mem_map_of_mem hm)
  · right; intro hp
    cases b
    · exact hp.1 (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact hp.2 (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
theorem reachA_live_sub {roots : List (Wire Row)} {p bank}
    (h : ReachA roots p bank) {T k t S} (run : LiveA T k t S) (sub : ∀ a ∈ S, a ∈ bank.map table) :
    ∃ l u V, l ≤ p + k ∧ LiveA T l u V ∧ ∀ a ∈ V, a ∈ roots.map table := by
  induction p generalizing bank k t S with
  | zero => obtain rfl := h; exact ⟨k, t, S, by omega, run, sub⟩
  | succ p ih =>
    rcases h with ⟨bank', a, hr, ha, rfl⟩ | ⟨d, bank', a, b, hd, hr, ha, hb, rfl⟩
    · rw [List.map_cons, table_inv] at sub
      have rep := neg_repA (availableA_rep ha)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
    · rw [List.map_cons, table_comb] at sub
      have rep := bin_repA d hd (availableA_rep ha) (availableA_rep hb)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
theorem reachA_live {roots : List Sig} {p bank T} (hp : proper T)
    (h : ReachA (roots.map observe) p bank) (hit : AvailableA bank (observe T)) :
    ∃ k t S, k ≤ p ∧ LiveA T k t S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := availableA_rep hit
  rw [table_observe] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, u, V, hl, hr, hs⟩ := reachA_live_sub h (LiveA.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, u, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e] at hs; exact hs
theorem liveA_row_diff {T k t S} (h : LiveA T k t S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @unary k t U a ha hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · refine ⟨a, Finset.mem_insert_self .., fun aeq => hd (by rw [bit_neg, bit_neg, aeq])⟩
    · exact ⟨v, Finset.mem_insert_of_mem hu, hd⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd'⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), fun beq => hd' (by rw [bit_bin, bit_bin, aeq, beq])⟩
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd'⟩
theorem raw_requiredA {T k t S} (h : LiveA T k t S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := liveA_row_diff h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_diffA {T k t S} (h : LiveA T k t S) (ht0 : t = 0) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | unary _ _ _ _ => omega
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih ht0
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def LowerA (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (observe T) → L ≤ p
def ImpossibleA (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k t, k ≤ cap → ¬LiveA T k t S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossibleA {roots T L} (hp : proper T) (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : ImpossibleA T L roots.toFinset) : LowerA roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, t, S, hk, run, hs⟩ := reachA_live hp h ha
  have he : roots.toFinset = S := by
    ext a; rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_requiredA run roots a hs r s hd iso
  by_contra! small
  exact noRun k t (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  cases b
  · exact hv.1 (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
  · exact hv.2 (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0; rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nbA (o a b : Nat) : Nat := bif Nat.beq o 0 then Nat.land a b else Nat.lor a b
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := fun hz => by
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nbA (o a b : Nat) : W (nbA o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  · unfold nbA; rw [nbeq h0]; simp only [Bool.cond_false, h0, ite_false]; exact tb_lor a b _
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_not (a : Nat) : W (Nat.xor full a) = neg (W a) := by
  apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W, tb_xor]
  have hf : full.testBit r.val = true := by revert r; decide +kernel
  rw [hf]; cases a.testBit r.val <;> rfl
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowNA (R : List Nat) (T L : Nat) : Prop := LowerA (rootsW R) (W T) L
def baseOKA (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BasePA (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ (rootsW R).Nodup ∧ (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOKA_ok {T R E} (h : baseOKA T R E = true) : BasePA T R := by
  simp only [baseOKA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hT, hE⟩, hne⟩, nd⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv; rw [bit_W, bit_W]
      have := h4 j hj; simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, nd, ess, ?_⟩
  cases R with
  | nil => exact False.elim (Bool.noConfusion hne)
  | cons i R =>
    obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
    exact ⟨fun hh => by rw [hh, bit_zero, bit_zero] at hd; exact hd rfl,
           fun hh => by rw [hh, bit_one, bit_one] at hd; exact hd rfl⟩
theorem lowOfA {T R E K} (hB : baseOKA T R E = true) (h : ImpossibleA (W T) K (rootsW R).toFinset) :
    LowNA R T (K + 1) := by
  have b := baseOKA_ok hB; exact lower_impossibleA b.2.2.2 b.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childOne (ws : List Sig) (a : Sig) (ka : Bool) : List Sig :=
  neg a :: kept ka a (ws.erase a)
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_stepA {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (oneStep : ws.length ≤ cap → ∀ a ∈ ws, ∀ ka, neg a ∉ ws → proper (neg a) →
      (childOne ws a ka).length ≤ cap → ImpossibleA T (cap - 1) (childOne ws a ka).toFinset)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, d < 2 → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      ImpossibleA T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    ImpossibleA T cap ws.toFinset := by
  classical
  intro k t hk h
  generalize he : ws.toFinset = S at h
  induction h using LiveA.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @unary k t U a ha hf tail _ =>
    have hsz := liveA_size (LiveA.unary ha hf tail)
    have hlen_ws : ws.length ≤ cap := by rw [← List.toFinset_card_of_nodup hn, he]; omega
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have fresh : neg a ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let rest := ws.erase a
    have er : rest.toFinset = ws.toFinset.erase a := erase_fin hn a
    have her : (insert a U).erase a = U.erase a := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨haj, hj⟩ => ⟨haj, hj.elim (fun h => absurd h haj) id⟩, fun ⟨haj, hj⟩ => ⟨haj, Or.inr hj⟩⟩
    have ke : (kept ka a rest).toFinset = U := by rw [kept_fin, er, he, her]; exact kept_insert_erase1 a U
    have rn : rest.Nodup := hn.erase _
    have ar : a ∉ rest := hn.not_mem_erase
    have nd : (childOne ws a ka).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)), kept_nd ka a _ rn ar⟩
    have eq : (childOne ws a ka).toFinset = insert (neg a) U := by change (neg a :: kept ka a rest).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childOne ws a ka).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact oneStep hlen_ws a am ka fresh hz len k t (by omega) (eq.symm ▸ tail)
  | @binary k t U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by rw [kept_fin, kept_fin, er, he, her]; exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => hn.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h))), kept_nd ka a _ nk ax⟩
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k t (by omega) (eq.symm ▸ tail)
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidOneW (rest : List Nat) (a z : Nat) (ka : Bool) : List Sig := W z :: kept ka (W a) (rest.map W)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidOneRaw (rest : List Nat) (a z : Nat) (ka : Bool) : List Nat := z :: (bif ka then a :: rest else rest)
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidOneRaw_fin (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneRaw rest a z ka).map W).toFinset = (kidOneW rest a z ka).toFinset := by
  ext v; cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidOneRaw_len (rest : List Nat) (a z : Nat) (ka : Bool) :
    (kidOneRaw rest a z ka).length = (kidOneW rest a z ka).length := by
  cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidOneRaw_nd {rest : List Nat} {a z : Nat} {ka : Bool} (nk : (kidOneW rest a z ka).Nodup) :
    ((kidOneRaw rest a z ka).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidOneRaw rest a z ka).map W).toFinset.card = (kidOneW rest a z ka).length := by rw [kidOneRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidOneRaw_len]
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1; exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1.trans (i2 y (List.mem_cons_self ..)); exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelNA (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ImpossibleA (W T) k (s.map W).toFinset
theorem LevelNA_nil (T k) : LevelNA T k [] := fun _ h => by cases h
theorem LevelNA_append {T k D1 D2} (h1 : LevelNA T k D1) (h2 : LevelNA T k D2) : LevelNA T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h; exact h1 st h; exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearchA {R T E K W'} (hB : baseOKA T R E = true) (hI : LevelNA T K W')
    (h : W'.contains (R.map xN) = true) : LowNA R T (K + 1) := by
  apply lowOfA hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_inv {R S : Type} (rows : S → R) (a : Wire R) : restrictRows rows (inv a) = inv (restrictRows rows a) := rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (combine d a b) = combine d (restrictRows rows a) (restrictRows rows b) := by unfold combine; split_ifs <;> rfl
theorem restrict_runA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws) :
    RunA (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using RunA.ind with
  | stop => exact RunA.stop
  | perm p _ ih => exact RunA.perm (p.map _) ih
  | one ka _ ih => simp only [List.map_cons, restrict_kept, restrict_inv] at ih ⊢; exact RunA.one ka ih
  | two d hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact RunA.two d hd ka kb ih
theorem projected_boundA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : ReachA roots p bank) (hs : supplyA bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, ReachA roots q bs → AvailableA bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contractionA nc (restrict_runA rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceDA := Nat × Nat × List Nat
def SlicePropA (R : List Nat) (T : Nat) (s : SliceDA) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, AvailableA (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) : rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs; exact Nat.pow_lt_pow_right (by omega) hv6; decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) : (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) : (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx; have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChkA (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && (tbF T q == tbF G r))
theorem mkSliceA {R T E R' E' G d L vs w} (_hB : baseOKA T R E = true) (hB' : baseOKA G R' E' = true)
    (hL : LowNA R' G L) (h : sliceChkA R T R' G d vs w = true) : SlicePropA R T (d, L, vs) := by
  have b' := baseOKA_ok hB'
  simp only [sliceChkA, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hw64, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, AvailableA ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r; change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r; change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]; exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr ⟨w.testBit i, e⟩
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]; exact (hr r.val r.isLt).2
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · rw [obs]; exact observe_proper b'.2.2.2
  · rw [obs]; exact hL
def cn (d v : Nat) : Nat := let m := Nat.land v d; bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def nbPoolA (d o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else Nat.xor d a
def mkPoolA (d : Nat) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPoolA d (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PSA (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, AvailableA bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply, tb_land, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply, tb_xor, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
def avDA (P : List Nat) (m : Nat) : Bool := P.any (fun x => Nat.beq x m)
theorem avDA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avDA P (Nat.land v d)) = true) :
    AvailableA bank (RF f v) := by
  simp only [avDA, Bool.or_eq_true, List.any_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr ⟨false, rfl⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr ⟨true, rfl⟩
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
theorem pay_nbPoolA {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots bank p P} (o a b : Nat)
    (hr : ReachA roots p bank) (hP : PSA f bank P) (ha : AvailableA bank (RF f a)) (hb : AvailableA bank (RF f b)) :
    ∃ next, ReachA roots (p + 1) next ∧ PSA f next P ∧ AvailableA next (RF f (nbPoolA d o a b)) ∧ ∀ v, AvailableA bank v → AvailableA next v := by
  by_cases h0 : o = 0
  · subst h0; unfold nbPoolA; simp only [Nat.beq_refl, Bool.cond_true]
    have hn : RF f (Nat.land a b) = combine 0 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_land, combine, ite_true]
    refine ⟨_, ReachA.two 0 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
    rw [hn]; exact Or.inl (List.mem_cons_self ..)
  · by_cases h1 : o = 1
    · subst h1; unfold nbPoolA; rw [show Nat.beq 1 0 = false from rfl, Nat.beq_refl]; simp only [Bool.cond_false, Bool.cond_true]
      have hn : RF f (Nat.lor a b) = combine 1 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_lor, combine, show (1 : Nat) ≠ 0 by decide, ite_false]
      refine ⟨_, ReachA.two 1 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [hn]; exact Or.inl (List.mem_cons_self ..)
    · unfold nbPoolA; rw [nbeq h0, nbeq h1]; simp only [Bool.cond_false]
      refine ⟨_, ReachA.one hr ha, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [rf_xor dom]; exact Or.inl (List.mem_cons_self ..)
theorem getD_psA {f : Row → Row} {bank P} (hP : PSA f bank P) (i : Nat) : AvailableA bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr ⟨false, rf_zero⟩
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPoolA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots} (cs : List (Nat × Nat × Nat))
    {bank p P} (hr : ReachA roots p bank) (hP : PSA f bank P) :
    ∃ next, ReachA roots (p + cs.length) next ∧ PSA f next (mkPoolA d P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    obtain ⟨next, h1, h2, h3, _⟩ := pay_nbPoolA dom c.1 _ _ hr hP (getD_psA hP c.2.1) (getD_psA hP c.2.2)
    have hP' : PSA f next (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) := fun v hv => by
      rcases List.mem_append.mp hv with hv | hv; exact h2 v hv; rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨out, o1, o2⟩ := ih h1 hP'
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def cutRestA (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRestA d P vs (Nat.add acc 1)
    else if avDA P m then cutRestA d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEvalBinA (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avDA c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && (cb || avDA c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
def cutEvalNotA (k : Nat) (rest : List Nat) (a z : Nat) (ka : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (bif ka && ca then 1 else 0))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem cutRestA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRestA d P l acc = some s0 →
      (∀ v ∈ l, AvailableA bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by simp only [cutRestA, Option.some.injEq] at h; exact ⟨(fun _ hv => by cases hv), by simp only [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRestA at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avDA P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [ha, Bool.or_true]); exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [hc, Bool.true_or]); exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]; simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢; omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with | nil => exact Nat.le_refl 0 | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka; simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]; exact Nat.add_le_add_right (cn_ok dom a) _
theorem kidOne_map (f : Row → Row) (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneW rest a z ka).map observe).map (restrictRows f) = RF f z :: kept ka (RF f a) (rest.map (RF f)) := by
  cases ka <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutPA (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ ReachA (roots.map observe) c.2.2.1 bank ∧ PSA f bank c.2.2.2 ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cutBin_sound {R T c k rest a b o ka kb} (hc : CutPA R T c) (ho : o < 2)
    (nd : (kidW rest a b (nbA o a b) ka kb).Nodup)
    (h : cutEvalBinA k rest a b (nbA o a b) ka kb c = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalBinA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1; set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nbA o a b) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avDA c.2.2.2 mb) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avDA c.2.2.2 mb); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (kb && !(cb || avDA c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nbA o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (nbA o a b)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        have hnb : RF f (nbA o a b) = combine o (RF f a) (RF f b) := by unfold RF; rw [W_nbA, obs_bin, restrict_comb]
        refine ⟨_, combine o (RF f a) (RF f b) :: bank, ReachA.two o ho hr (avDA_ok dom hP ha') (avDA_ok dom hP hb'),
          fun v hv => availableA_cons _ (hP v hv), hnb ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidW rest a b (nbA o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), AvailableA bank' v := fun v hv => by
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hkb rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka; exact kb' v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); exact kb' v hv
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nbA o a b)
    omega
theorem cutNot_sound {R T c k rest a ka} (hc : CutPA R T c)
    (nd : (kidOneW rest a (Nat.xor full a) ka).Nodup)
    (h : cutEvalNotA k rest a (Nat.xor full a) ka c = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ka).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalNotA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mz := Nat.land (Nat.xor full a) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + (bif ka && ca then 1 else 0)) =
        (sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (Nat.xor full a) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      rw [← hs0, e1, e2]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (Nat.xor full a)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨ha', hlt⟩ := h
        have hnot : RF f (Nat.xor full a) = inv (RF f a) := by unfold RF; rw [W_not, obs_neg, restrict_inv]
        refine ⟨_, inv (RF f a) :: bank, ReachA.one hr (avDA_ok dom hP ha'),
          fun v hv => availableA_cons _ (hP v hv), hnot ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidOneW rest a (Nat.xor full a) ka).map observe).map (restrictRows f)) := by
      rw [kidOne_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      cases ka
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kidOne_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (Nat.xor full a)
    omega
def mkCutA (Z : List SliceDA) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [])
  (s.1, s.2.1, c.2.length, mkPoolA s.1 (initPool s.1 s.2.2) c.2)
theorem cutsGoodA {R T} {Z : List SliceDA} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SlicePropA R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCutA Z), CutPA R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, []) ∈ Z := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PSA f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [])).1 (Z.getD q.1 (0, 0, [])).2.2) := fun v hv' => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'; rw [rf_land dom]; exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPoolA_ok dom q.2 (ReachA.start (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCutA, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_neg (f : Row → Row) (a : Sig) : rename f (neg a) = neg (rename f a) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_neg]
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := fun a b h => by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h; change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b; rw [bit_rename, bit_rename, hr] at he; exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem liveA_rename {T k t S} (h : LiveA T k t S) (f : Row → Row) (onto : Function.Surjective f) :
    LiveA (rename f T) k t (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) := ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.image_singleton]; exact LiveA.stop (pp _ hp)
  | @unary k t U a ha hf _ ih =>
    have fresh : rename f (neg a) ∉ (insert a U).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_neg] at fresh ih ⊢
    exact LiveA.unary (pp _ ha) fresh ih
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact LiveA.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) = (Nat.land v (loM i)).testBit (shM i + r.val) := Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r; have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'; exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_soundA {T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : ImpossibleA (W T) k ((s.map (permN l)).map W).toFinset) : ImpossibleA (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : ImpossibleA (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      ImpossibleA (W T) k (s.map W).toFinset := by
    intro l; induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : ImpossibleA (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' t' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := liveA_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' t' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s; rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb; exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2) (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x := Nat.mod_two_eq_zero_or_one x; have hmod_y := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide); omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0 <;> first | omega | exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2; have hd2 := Nat.div_add_mod (x + y) 2; omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_xor, Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0; rw [h1] at hadd; omega
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K; have hpos : 0 < 2 ^ K := Nat.two_pow_pos K; omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := Nat.eq_of_testBit_eq fun i => by
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  have he := and_sub_eq_xor v (2 ^ K - 1)
  change (2 ^ K - 1 - v).testBit i = _
  conv_lhs => rw [← allM_land_eq hv, show Nat.land (2 ^ K - 1) v = v &&& (2 ^ K - 1) from Nat.land_comm _ _]
  rw [he, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  cases v.testBit i <;> rfl
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := Nat.eq_of_testBit_eq fun idx => by
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]; cases hb : m.testBit idx; exact False.elim (h ⟨idx, hlt, hb⟩); rfl
    · simp only [hlt, decide_false]; exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, _, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, _, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]; rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft]
        simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]; change (2 ^ N - 1).testBit j = true; rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt; refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft, Nat.succ_mul]
      rw [decide_eq_true (by omega : i' * N + N + j ≥ N), Bool.true_and, show i' * N + N + j - N = i' * N + j by omega]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]; cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMaskU_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' _ run
  obtain ⟨v, hv, hne'⟩ := liveA_row_diff run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  apply hne'; rw [bit_W, bit_W]; exact hcov i j hi hj x hx (eidx.symm ▸ htb)
theorem killMaskM_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (nd : (l.map W).Nodup) (htight : l.length = k + 1)
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' hk run
  have hsz := (liveA_size run).2
  rw [List.toFinset_card_of_nodup nd, List.length_map, htight] at hsz
  have ht0 : t' = 0 := by omega
  obtain ⟨v, hv, hvp, hvq⟩ := mono_row_diffA run ht0 (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rw [bit_W] at hvp hvq
  have hwx := hcov i j hi hj x hx (eidx.symm ▸ htb)
  simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h; rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..); exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h; exact Or.inr (List.mem_cons_self ..); exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h; cases h; exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with | some blk => nth blk (Nat.mod i 16) | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev TabsA := List CutV × List (List Nat) × List Nat × List Nat
def TabsA.cuts (t : TabsA) : List CutV := t.1
def TabsA.perms (t : TabsA) : List (List Nat) := t.2.1
def TabsA.mts (t : TabsA) : List Nat := t.2.2.1
def TabsA.xts (t : TabsA) : List Nat := t.2.2.2
def hintOKBinA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalBinA k rest a b z ka kb c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def hintOKNotA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a z : Nat) (ka : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalNotA k rest a z ka c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidOneRaw rest a z ka
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
-- Each wire info entry: (w, uw, vw, vwM, kwU, kwM)
abbrev WIA := Nat × Nat × Nat × Nat × Nat × Nat
def suffOrA : List WIA → List (Nat × Nat)
  | [] => [(0, 0)]
  | (_, _, _, _, ku, km) :: ws => match suffOrA ws with
    | [] => [(ku, km)]
    | (su, sm) :: sfs => (Nat.lor ku su, Nat.lor km sm) :: (su, sm) :: sfs
def chkBrBinA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlen (Nat.add (bl ka) (bl kb))
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
def chkOpKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let mU0 := Nat.lor kRestU kzU
  let mM0 := Nat.lor kRestM kzM
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false false mU0 mM0 hs3
def pairKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let z0 := Nat.land a b
  match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
    else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z0 kaU kaM kbU kbM kRestU kRestM
      (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => none
  | some hs1 =>
  let z1 := Nat.lor a b
  if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
  else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z1 kaU kaM kbU kbM kRestU kRestM
    (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) (Nat.land (Nat.lor ua ub) (Nat.land vaM vbM)) prefWs bsWs hs1
def goBKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM : Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (b, ub, vb, vbM, kbU, kbM) :: bs, _ :: bsWs, _ :: sfs, prefU, prefM, hs =>
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    match pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM b ub vb vbM kbU kbM (Nat.lor prefU sfU) (Nat.lor prefM sfM) prefWs bsWs hs with
    | none => none
    | some hs' => goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefU kbU) (Nat.lor prefM kbM) hs'
  | _, _, _, _, _, hs => some hs
def goAKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, vaM, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    match goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs as asWs sfs prefU prefM hs with
    | none => none
    | some hs' => goAKA allM T k rlen n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def chkBrNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a z : Nat) (ka : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlenU (bl ka)
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
def goNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, _, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    let z := Nat.xor full a
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    let kRestU := Nat.lor prefU sfU
    let kRestM := Nat.lor prefM sfM
    match (if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
      else
        let kzU := kaU
        let kzM := Nat.land (Nat.sub allM ua) va
        let mU0 := Nat.lor kRestU kzU
        let mM0 := Nat.lor kRestM kzM
        match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z true (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs with
        | none => none
        | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z false mU0 mM0 hs1) with
    | none => none
    | some hs' => goNotA allM T k rlenU n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def mkWIA (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : WIA :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vwM := Nat.sub allM vw
  (w, uw, vw, vwM, Nat.xor uw vw, Nat.land uw vwM)
def stOKA (T : Nat) (k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWIA blkM pow2N repM allM PM QM)
    let sfs := suffOrA winfo
    match goAKA allM T k (s.length - 2) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs with
    | none => none
    | some hs1 =>
      if Nat.blt (Nat.add k 1) s.length then some hs1
      else goNotA allM T k (s.length - 1) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs1
def levelLoopA (T k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOKA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx s hs with
    | none => false
    | some hs' => levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx ss hs'
abbrev TabsPA (R : List Nat) (T : Nat) (t : TabsA) : Prop :=
  (∀ c ∈ t.cuts, CutPA R T c) ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOKA (T : Nat) (t : TabsA) : Bool :=
  t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsPA {R T t} (hc : ∀ c ∈ t.cuts, CutPA R T c) (h : tabsRestOKA T t = true) : TabsPA R T t := by
  simp only [tabsRestOKA, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1, h.1.2, h.2⟩
theorem nodup_map_permN (l : List Nat) (hl : ∀ j ∈ l, j < 5) (xs : List Nat) (h : (xs.map W).Nodup) :
    ((xs.map (permN l)).map W).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
    exact ⟨fun ⟨y, ⟨z, hz, eq1⟩, eq2⟩ => h.1 ⟨z, hz, permN_inj l hl (eq1 ▸ eq2)⟩, ih h.2⟩
theorem hintBin_soundA {R T t k next o rest a b ja jb i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (ho : o < 2) (nk : (kidW rest a b (nbA o a b) ja jb).Nodup)
    (hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a b (nbA o a b) ja jb i = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ja jb).toFinset := by
  unfold hintOKBinA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidRaw rest a b (nbA o a b) ja jb, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidRaw rest a b (nbA o a b) ja jb).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidRaw_nd nk)
        have hcard : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutBin_sound (ht.1 c (get16_mem hc1)) ho nk hi
theorem hintNot_soundA {R T t k next rest a ja i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (nk : (kidOneW rest a (Nat.xor full a) ja).Nodup)
    (hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a (Nat.xor full a) ja i = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ja).toFinset := by
  unfold hintOKNotA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidOneRaw rest a (Nat.xor full a) ja, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidOneRaw rest a (Nat.xor full a) ja).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidOneRaw_nd nk)
        have hcard : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidOneRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutNot_sound (ht.1 c (get16_mem hc1)) nk hi
def WInvA (P Q : List Nat) (x : WIA) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.2.2 < 2 ^ (P.length * Q.length) ∧ x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = x.1.testBit Q[j] ∧
    x.2.2.2.1.testBit (i * Q.length + j) = !(x.1.testBit Q[j]) ∧
    x.2.2.2.2.1.testBit (i * Q.length + j) = (x.1.testBit P[i] != x.1.testBit Q[j]) ∧
    x.2.2.2.2.2.testBit (i * Q.length + j) = (x.1.testBit P[i] && !(x.1.testBit Q[j]))
def KMaskCovA (P Q : List Nat) (mU mM : Nat) (l : List Nat) : Prop :=
  mU < 2 ^ (P.length * Q.length) ∧ mM < 2 ^ (P.length * Q.length) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mU.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mM.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true)
theorem kmCovA_zero (P Q : List Nat) : KMaskCovA P Q 0 0 [] :=
  ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, (fun _ _ _ _ _ hw => by cases hw), (fun _ _ _ _ _ hw => by cases hw)⟩
theorem kmCovA_lor {P Q u1 m1 u2 m2 l1 l2} (h1 : KMaskCovA P Q u1 m1 l1) (h2 : KMaskCovA P Q u2 m2 l2) :
    KMaskCovA P Q (Nat.lor u1 u2) (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, Nat.or_lt_two_pow h1.2.1 h2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.1 i j hi hj w hw hm.1; exact h2.2.2.1 i j hi hj w hw hm.2
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.2 i j hi hj w hw hm.1; exact h2.2.2.2 i j hi hj w hw hm.2
theorem kmCovA_single {P Q x} (hx : WInvA P Q x) : KMaskCovA P Q x.2.2.2.2.1 x.2.2.2.2.2 [x.1] := by
  refine ⟨hx.2.2.2.1, hx.2.2.2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.1; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.2; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
theorem wInvA_mk (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    WInvA P Q (mkWIA (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) (mkRep Q.length P.length)
      (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) (P.map (Nat.pow 2)) (Q.map (Nat.pow 2)) w) := by
  unfold mkWIA; dsimp only
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vwM := Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hvwM : vwM < 2 ^ (M * N) := sub_allM_lt
  refine ⟨huw, hvw, hvwM, Nat.xor_lt_two_pow huw hvw, Nat.and_lt_two_pow _ hvwM, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by rw [mul_mkRep_tb N M _ (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt : i * N + j < M * N := calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
    _ = (i + 1) * N := by rw [Nat.succ_mul]
    _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etvM : vwM.testBit (i * N + j) = !(w.testBit Q[j]) := by change (Nat.sub (2 ^ (M * N) - 1) vw).testBit (i * N + j) = _; rw [sub_allM_tb hvw hlt, etv]
  refine ⟨etu, etv, etvM, ?_, ?_⟩
  · rw [tb_xor, etu, etv]
  · rw [tb_land, etu, etvM]
theorem suffOrA_ok (P Q : List Nat) : ∀ (ws : List WIA), (∀ x ∈ ws, WInvA P Q x) →
    KMaskCovA P Q ((suffOrA ws).headD (0, 0)).1 ((suffOrA ws).headD (0, 0)).2 (ws.map Prod.fst)
  | [], _ => kmCovA_zero P Q
  | x :: xs, hxs => by
    have ih := suffOrA_ok P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCovA_single (hxs x (List.mem_cons_self ..))
    unfold suffOrA
    cases hs : suffOrA xs with
    | nil =>
      rw [hs] at ih; simp only [List.headD_nil] at ih ⊢
      have hl1 : Nat.lor x.2.2.2.2.1 0 = x.2.2.2.2.1 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      have hl2 : Nat.lor x.2.2.2.2.2 0 = x.2.2.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hl1, ← hl2, ← List.singleton_append]
      exact kmCovA_lor hx ih
    | cons sf tl =>
      rw [hs] at ih; simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCovA_lor hx ih
theorem kzA_cov {P Q : List Nat} {z kzU kzM : Nat}
    (hu : kzU < 2 ^ (P.length * Q.length)) (hm : kzM < 2 ^ (P.length * Q.length))
    (hb : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kzU.testBit (i * Q.length + j) = (z.testBit P[i] != z.testBit Q[j]) ∧
      kzM.testBit (i * Q.length + j) = (z.testBit P[i] && !(z.testBit Q[j]))) :
    KMaskCovA P Q kzU kzM [z] := by
  refine ⟨hu, hm, fun i j hi hj w hw h0 => ?_, fun i j hi hj w hw h0 => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).1; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).2; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem kidOneW_append_fin (rest : List Nat) (a z : Nat) (ja : Bool) :
    ((rest ++ z :: kept ja a []).map W).toFinset = (kidOneW rest a z ja).toFinset := by
  ext v; cases ja <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_assoc]
theorem impossibleA_zero_ne {T z : Nat} (hT : T < 2 ^ 64) (hz : z < 2 ^ 64) (hne : z ≠ T) :
    ImpossibleA (W T) 0 ([W z]).toFinset := by
  intro k t hk run
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨_, hset, _⟩ := run
  have hmem : W z ∈ ({W T} : Finset Sig) := hset ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
  exact hne (W_inj hz hT (Finset.mem_singleton.mp hmem))
theorem chkBrBinA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (hz_lt : nbA o a b < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ho : o < 2) (nk : (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).Nodup)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset)
    (hbr : chkBrBinA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a b (nbA o a b) ja jb mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  unfold chkBrBinA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb)))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hintBin_soundA ht hn ho nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidRaw (prefWs ++ bsWs) a b (nbA o a b) ja jb).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> cases jb <;> simp only [kidRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidRaw_fin]
      refine killMaskM_sound (kidRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hintBin_soundA ht hn ho nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + (bl ja + bl jb) = 0 := by
          have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (nbA o a b) T0
        · have hne : nbA o a b ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hjb : jb = false := by cases jb; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja hjb; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem chkOpKillA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat} {prefWs bsWs hs hs' : List Nat}
    (hT0 : T0 < 2 ^ 64) (ht : TabsPA R T0 t) (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k) (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nbA o a b) ∉ s.map W)
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hka : KMaskCovA t.mts t.xts kaU kaM [a]) (hkb : KMaskCovA t.mts t.xts kbU kbM [b])
    (hkz : KMaskCovA t.mts t.xts kzU kzM [nbA o a b])
    (hchk : chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      a b (nbA o a b) kaU kaM kbU kbM kRestU kRestM kzU kzM prefWs bsWs hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  set z := nbA o a b
  have hz_lt : z < 2 ^ 64 := by
    dsimp only [z, nbA]; cases Nat.beq o 0
    · exact Nat.or_lt_two_pow ha_lt hb_lt
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha_lt
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by cases jb; exact ndp.1.2; simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨fun hm => hfresh ((hperm.map W).mem_iff.mp ?_), kept_nd ja _ _ n1 n2⟩
    rcases mem_kept hm with h | h; rw [h]; exact List.mem_cons_self ..
    rcases mem_kept h with h | h; rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  unfold chkOpKillA at hchk; dsimp only at hchk
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1; set n0 := t.cuts.length; set nl := next.length
  set cuts := toC16 t.cuts; set nx := toC16 next
  set mU0 := Nat.lor kRestU kzU; set mM0 := Nat.lor kRestM kzM
  cases h1 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (kmCovA_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKillA_ok {R : List Nat} {T : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM o : Nat} {ja jb : Bool} {prefWs bsWs hs hs_out : List Nat}
    (hT : T < 2 ^ 64) (ht : TabsPA R T t) (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInvA t.mts t.xts (a, ua, va, vaM, kaU, kaM)) (hb : WInvA t.mts t.xts (b, ub, vb, vbM, kbU, kbM))
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hfresh : W (nbA o a b) ∉ s.map W) (hnot0 : W (nbA o a b) ≠ zero) (hnot1 : W (nbA o a b) ≠ one)
    (hpk : pairKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      s a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM prefWs bsWs hs = some hs_out) :
    ImpossibleA (W T) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kzU kzM hkz hchk =>
    chkOpKillA_ok hT ht hn ndW ho hperm hfit ha.2.2.2.2.2.1 hb.2.2.2.2.2.1 hfresh hkR (kmCovA_single ha) (kmCovA_single hb) (kzU := kzU) (kzM := kzM) hkz (hs := hs1) (hs' := hs2) hchk
  have hau := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).1
  have hav := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.1
  have havM := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.2.1
  have hbu := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).1
  have hbv := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.1
  have hbvM := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.2.1
  dsimp only at hau hav havM hbu hbv hbvM
  unfold pairKillA at hpk; dsimp only at hpk
  cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
      else chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
        a b (Nat.land a b) kaU kaM kbU kbM kRestU kRestM
        (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => rw [hr0] at hpk; cases hpk
  | some hs1 =>
    rw [hr0] at hpk; dsimp only at hpk
    have ho01 : o = 0 ∨ o = 1 := by omega
    rcases ho01 with rfl | rfl
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
      have hkz := kzA_cov (z := nbA 0 a b) (kzU := Nat.xor (Nat.land ua ub) (Nat.land va vb))
        (kzM := Nat.land (Nat.land ua ub) (Nat.lor vaM vbM))
        (Nat.xor_lt_two_pow (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1))
        (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.2.1 hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_land, tb_land, tb_land, tb_land, tb_lor, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.land a b).testBit _ != (Nat.land a b).testBit _)) ∧ (_ = ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
        rw [tb_land, tb_land]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs hs1 _ _ hkz hr0
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
      have hkz := kzA_cov (z := nbA 1 a b) (kzU := Nat.xor (Nat.lor ua ub) (Nat.lor va vb))
        (kzM := Nat.land (Nat.lor ua ub) (Nat.land vaM vbM))
        (Nat.xor_lt_two_pow (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1))
        (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow vaM hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_lor, tb_lor, tb_land, tb_lor, tb_land, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.lor a b).testBit _ != (Nat.lor a b).testBit _)) ∧ (_ = ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
        rw [tb_lor, tb_lor]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs1 hs_out _ _ hkz hpk
theorem goBKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} {a ua va vaM kaU kaM : Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRestU kRestM : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCovA P Q kRestU kRestM (pW ++ bW) ∧
      pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 kRestU kRestM pW bW hs' = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInvA P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goBKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hpk_eq : pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 (Nat.lor prefU sf.1) (Nat.lor prefM sf.2) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem goAKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goAKA allM T k rlen n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        cases hbk0 : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (sf :: sfs) prefU prefM hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (suffOrA tl) prefU prefM hs = some hs1 := by rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAKA allM T k rlen n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem chkBrNotA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a : Nat} {ja : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (ha_lt : a < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (nk : (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).Nodup)
    (rlen_eq : s.length - 1 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + bl ja ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset)
    (hbr : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 1)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a (Nat.xor full a) ja mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset := by
  have hz_lt : Nat.xor full a < 2 ^ 64 := Nat.xor_lt_two_pow (by decide : full < 2 ^ 64) ha_lt
  unfold chkBrNotA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 1) (bl ja)) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 1) (bl ja))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
        · rw [hi] at hbr; cases hbr
        · exact hintNot_soundA ht hn nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidOneRaw (prefWs ++ bsWs) a (Nat.xor full a) ja).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> simp only [kidOneRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidOneRaw_fin]
      refine killMaskM_sound (kidOneRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidOneRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
          · rw [hi] at hbr; cases hbr
          · exact hintNot_soundA ht hn nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + bl ja = 0 := by have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (Nat.xor full a) T0
        · have hne : Nat.xor full a ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem goNotA_ok {allM T k rlenU n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goNotA allM T k rlenU n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
      (x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
      (if Nat.beq (Nat.xor full x.1) 0 || Nat.beq (Nat.xor full x.1) full || mem1 (Nat.xor full x.1) s then some hs'
       else
         let kzU := x.2.2.2.2.1
         let kzM := Nat.land (Nat.sub allM x.2.1) x.2.2.1
         let mU0 := Nat.lor kRU kzU
         let mM0 := Nat.lor kRM kzM
         match chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) true (Nat.lor mU0 x.2.2.2.2.1) (Nat.lor mM0 x.2.2.2.2.2) hs' with
         | none => none
         | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) false mU0 mM0 hs1) = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goNotA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hstep : (if Nat.beq (Nat.xor full hd.1) 0 || Nat.beq (Nat.xor full hd.1) full || mem1 (Nat.xor full hd.1) s then some hs
            else
              let kzU := hd.2.2.2.2.1
              let kzM := Nat.land (Nat.sub allM hd.2.1) hd.2.2.1
              let mU0 := Nat.lor (Nat.lor prefU sf.1) kzU
              let mM0 := Nat.lor (Nat.lor prefM sf.2) kzM
              match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) true (Nat.lor mU0 hd.2.2.2.2.1) (Nat.lor mM0 hd.2.2.2.2.2) hs with
              | none => none
              | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) false mU0 mM0 hs1) with
        | none => rw [hstep] at hgo; cases hgo
        | some hs1 =>
          rw [hstep] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hstep⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goNotA allM T k rlenU n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hst'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' x hx
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hst'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem stStepA {R T E t k next s hs hs_out} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (h : stOKA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) s hs = some hs_out) :
    ImpossibleA (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOKA_ok hB
  unfold stOKA at h; dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := fun hm => by
      obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWIA (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInvA t.mts t.xts x := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact wInvA_mk t.mts t.xts (lt w hw)
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    cases hgoA : goAKA (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) s [] winfo s (suffOrA winfo) 0 0 hs with
    | none => rw [hgoA] at h; cases h
    | some hs1 =>
      rw [hgoA] at h; dsimp only at h
      rw [allM_eq] at hgoA h
      apply enum_stepA ndW hTm
      · intro hlen_ws a' ha' ka fresh hprop hlen
        rw [List.length_map] at hlen_ws
        have hblt_f : Nat.blt (Nat.add k 1) s.length = false := Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
        simp only [hblt_f, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        rw [← hfst] at ham
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hstep⟩ :=
          goNotA_ok winfo s [] 0 0 hs1 hs_out hfst.symm hwinfo (kmCovA_zero t.mts t.xts) h xa hxa
        rw [hfst, List.nil_append, exa] at hperm
        rw [exa] at hstep
        have hns := not_skip_of (W_not a ▸ hprop.1) (W_not a ▸ hprop.2) (W_not a ▸ fresh)
        simp only [hns, Bool.false_eq_true, ↓reduceIte] at hstep
        have hxa' : WInvA t.mts t.xts (a, xa.2.1, xa.2.2.1, xa.2.2.2.1, xa.2.2.2.2.1, xa.2.2.2.2.2) := exa ▸ hwinfo xa hxa
        have hkz : KMaskCovA t.mts t.xts xa.2.2.2.2.1 (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1) [Nat.xor full a] := by
          refine kzA_cov hxa'.2.2.2.1 (Nat.and_lt_two_pow _ hxa'.2.1) fun i j hi hj => ?_
          have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
          have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
          simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
          have hfp : full.testBit t.mts[i] = true := by
            have := bit_W ⟨t.mts[i], hpi.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hfq : full.testBit t.xts[j] = true := by
            have := bit_W ⟨t.xts[j], hqj.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hlt_ij : i * t.xts.length + j < t.mts.length * t.xts.length :=
            calc i * t.xts.length + j < i * t.xts.length + t.xts.length := Nat.add_lt_add_left hj _
              _ = (i + 1) * t.xts.length := by rw [Nat.succ_mul]
              _ ≤ t.mts.length * t.xts.length := Nat.mul_le_mul_right _ hi
          have hinv := hxa'.2.2.2.2.2.2 i j hi hj
          rw [tb_land, sub_allM_tb hxa'.1 hlt_ij, hinv.1, hinv.2.1, hinv.2.2.2.1, tb_xor, tb_xor, hfp, hfq]
          exact ⟨by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl,
                 by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl⟩
        have rp : ((s.map W).erase (W a)).Perm ((pW ++ bW).map W) := by
          have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1; exact e1.symm
        have rlen_eq : s.length - 1 = (pW ++ bW).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
        have lenr : ((s.map W).erase (W a)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
        have fits : (pW ++ bW).length + bl ka ≤ k := by
          have h' := hlen; unfold childOne at h'
          cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
        have ndp : ((a :: (pW ++ bW)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
        simp only [List.map_cons, List.nodup_cons] at ndp
        have nk : (kidOneW (pW ++ bW) a (Nat.xor full a) ka).Nodup := by
          refine List.nodup_cons.mpr ⟨fun hm => (W_not a ▸ fresh) ((hperm.map W).mem_iff.mp ?_), kept_nd ka _ _ ndp.2 ndp.1⟩
          rcases mem_kept hm with h' | h'; rw [h']; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ h'
        rw [Nat.add_sub_cancel]
        have heq : (childOne (s.map W) (W a) ka).toFinset = (kidOneW (pW ++ bW) a (Nat.xor full a) ka).toFinset := by
          unfold childOne kidOneW; rw [W_not]; ext v; cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
        rw [heq]
        cases h1 : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 1) t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) pW bW a (Nat.xor full a) true
            (Nat.lor (Nat.lor kRU xa.2.2.2.2.1) xa.2.2.2.2.1) (Nat.lor (Nat.lor kRM (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1)) xa.2.2.2.2.2) hs' with
        | none => rw [h1] at hstep; cases hstep
        | some hs2 =>
          rw [h1] at hstep; dsimp only at hstep
          cases ka
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (kmCovA_lor hkR hkz) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) false) hstep
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (by have hc := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_single hxa'); rwa [List.append_assoc] at hc) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) true) h1
      · intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
        have hac : a ≠ c := fun h => hab (by rw [h])
        rw [← hfst] at ham hcm
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨xc, hxc, exc⟩ := List.mem_map.mp hcm
        have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
        have hpairs := goAKA_ok winfo s [] 0 0 hs hs1 hfst.symm hwinfo (kmCovA_zero t.mts t.xts) hgoA xa hxa xc hxc hne_xc
        rw [Nat.add_sub_cancel]
        rcases hpairs with ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hkR (W_nbA d a c ▸ fresh) (W_nbA d a c ▸ hprop.1) (W_nbA d a c ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nbA d a c) ka kb).toFinset := by
            unfold childTwo kidW; rw [W_nbA]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
          rw [e]; exact r
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e := ((List.Perm.swap _ _ _).trans hperm).map W
            have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have hW : W (nbA d c a) = bin d (W a) (W c) := by rw [W_nbA, bin_comm]
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nbA d c a) kb ka).toFinset := by
            unfold childTwo kidW; rw [W_nbA, bin_comm]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
          rw [e]; exact r
theorem levelLoopA_ok {R T E t k next} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoopA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) Ws hs = true →
    LevelNA T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoopA at hl
    cases h1 : stOKA T k t.cuts.length next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStepA hB ht hn h1
      · exact levelLoopA_ok hB ht hn ss hs' hl st hst
def cfgChkA (t : TabsA) (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) && Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) && Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfgA (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : TabsA)
    (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) : Prop :=
  baseOKA T R E = true ∧ TabsPA R T t ∧ n0 = t.cuts.length ∧ M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧ blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧ allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧ cuts = toC16 t.cuts
theorem mkDagCfgA {R T E t n0 blkM M N pow2N repM allM PM QM} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hc : cfgChkA t n0 blkM M N pow2N repM allM PM QM = true) :
    DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM (toC16 t.cuts) := by
  simp only [cfgChkA, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN,
    Nat.eq_of_beq_eq_true hpow, Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep,
    Nat.eq_of_beq_eq_true hall, hPM, hQM, rfl⟩
theorem levelStepA_fast {R T E t k next Wpart n0 nl blkM M N pow2N repM allM PM QM cuts nx}
    (hs : List Nat) (hC : DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM cuts)
    (hI : LevelNA T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts t.perms nx Wpart hs = true) :
    LevelNA T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts⟩ := hC
  subst e0 epow eblk erep eall ePM eQM ecuts hnl hnx
  exact levelLoopA_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat := match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def unpack32 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let lo := Nat.mod w 18446744073709551616
    let hi := Nat.div w 18446744073709551616
    unpack16 [lo, hi] ++ unpack32 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 8 then let h := get16D pal b; rdNib pal h n bs (h :: acc)
    else if Nat.beq b 8 then let h := Nat.add prev 1; rdNib pal h n bs (h :: acc)
    else if Nat.blt b 11 then
      match bs with
      | x :: rest => let h := get16D pal (Nat.add 8 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 11 then
      match bs with
      | x :: rest => let h := Nat.add prev (Nat.add x 2); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 12 then
      match bs with
      | n0 :: n1 :: n2 :: rest2 => let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 13 then
      match bs with
      | a :: b2 :: rest2 => let h := get16D pal (Nat.add 40 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 => rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 14 then
          match rest with
          | b2 :: rest2 => let h := get16D pal (Nat.add 296 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 => let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 => let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack32 ws) []
def decOne (wt : List (List Nat)) (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, x => get16D wt (Nat.sub (Nat.mod x base) 1) :: decOne wt base f (Nat.div x base)
def decSt (wt : List (List Nat)) (base : Nat) (xs : List Nat) : List (List Nat) :=
  xs.map (decOne wt base 12)
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p; unfold PEqualNP.MetaComplexity.tableIndex; rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := fun k => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]; omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r); rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := fun r => by rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0; set a1 := bif b1 then 1 else 0; set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0; set a4 := bif b4 then 1 else 0; set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) : sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x; rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem tooSmall_aon {T V : Nat} {E} (hB : baseOKA T [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowNA [0, 1, 2, 3, 4, 5] T V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have b := baseOKA_ok hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable T r).symm)
  have out := get_repA (execute C.gates theInputs) C.output
  rw [goalEq] at out
  obtain ⟨k, u, S, hk, run, sub⟩ := extractA C.gates theInputs legal b.2.2.2 (out.resolve_right (fun hn => hn b.2.2.2))
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.1 a (List.mem_toFinset.mp ha); exact raw_requiredA run theInputs a sub r s hd iso
  have steps := list_runA (eq ▸ run) theInputs b.2.1 rfl
  obtain ⟨q, bank, built, hit, _⟩ := contractionA (observe_proper b.2.2.2) steps (theInputs.map observe) ReachA.start (fun _ h => Or.inl h)
  have bound := hf q bank built hit
  omega
def W_tab : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xff00ff00ff00ff00,0xeeeeeeeeeeeeeeee,0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff,0xfefefefefefefefe,0x1111111111111111,0xcccccccccccccccc,0xff000000ff000000,0xff00ffffff00ffff,0xf000f000f000f000,0xf0f0fffff0f0ffff,0xff000000ff0000],[0xfcfcfcfcfcfcfcfc,0xe0e0e0e0e0e0e0e,0xf0f00000f0f0000,0xeeee0000eeee0000,0xf0f00000f0f00000,0xfffff0f0fffff0f0,0xf1f1f1f1f1f1f1f1,0xfff0fff0fff0fff0,0xffffff00ffffff,0xfafafafafafafafa,0x3333333333333333,0xfefe0000fefe0000,0x101010101010101,0xffffff00ffffff00,0xfefef0f0fefef0f0,0xee00ee00ee00ee00],[0xfff0fffffff0ffff,0xe0e0e0e0e0e0e0e0,0xffffeeeeffffeeee,0xf000f0f0f000f0f0,0xffeeeeeeffeeeeee,0x303030303030303,0x5555555555555555,0xff11ff11ff11ff11,0xfe00fe00fe00fe00,0xffeeffeeffeeffee,0xfeeefeeefeeefeee,0xf000f000f000f00,0xfcccfcccfcccfccc,0xf000fffff000ffff,0xff111111ff111111,0xfff0f0f0fff0f0f0],[0xff0f0000ff0f0000,0xff00f000ff00f000,0xfff0fff0fff0fff,0xffee0000ffee0000,0xf0000000f0000000,0xee00ee00ee00ee,0xf0fff0fff0fff0ff,0xf1f10000f1f10000,0xf0fff0f0f0fff0f0,0xffeeff00ffeeff00,0xe0e00000e0e0000,0xfe000000fe000000,0xff0fff0fff0fff0f,0x1111ffff1111ffff,0xfe00f000fe00f000,0xf0ffff00f0ffff],[0xf000f0f0f000f0f,0x3300330033003300,0x2222222222222222,0xfe00fe00fe00fe,0xffccccccffcccccc,0xf0fffff0f0fffff,0xf000f000f000f0,0xfe00fefefe00fefe,0x101ffff0101ffff,0xeeeeee00eeeeee,0xf000ff00f000ff00,0xf111f111f111f111,0xffff0e0effff0e0e,0xff010101ff010101,0xe0effff0e0effff,0xfefefe00fefefe],[0xfe00fffffe00ffff,0xee00eeeeee00eeee,0xfef0fef0fef0fef0,0xee00ffffee00ffff,0xa0a0a0a0a0a0a0a0,0xdddddddddddddddd,0xe0e0ffffe0e0ffff,0xe0e0eeeee0e0eeee,0xff00f000ff00f0,0xf0ff0000f0ff0000,0xfefeeeeefefeeeee,0x8888888888888888,0x1010f0f01010f0f,0xfc00fc00fc00fc00,0xf1f11111f1f11111,0xfafa0000fafa0000],[0xff0eff0eff0eff0e,0xff110000ff110000,0xf0f0f000f0f0f00,0x11111100111111,0xee0eee0eee0eee0e,0xfeeef000feeef000,0xeeeee0e0eeeee0e0,0xff0fff00ff0fff00,0xf000f000f000f,0xfcfc0000fcfc0000,0xcc00cc00cc00cc00,0xfffef0f0fffef0f0,0xfffff000fffff000,0xeeeeffffeeeeffff,0xf00ffff0f00ffff,0xfcfcccccfcfccccc],[0xfeeefefefeeefefe,0xfffeff00fffeff00,0xeeeeee00eeeeee00,0xfcccfcfcfcccfcfc,0xc0c0c0c0c0c0c0c0,0xeee0eee0eee0eee,0xaa00aa00aa00aa00,0xff01ffffff01ffff,0x1ff01ff01ff01ff,0xefefeeeeefefeeee,0xf0f0f000f0f0f000,0xf0fef0fef0fef0fe,0x11ff11ff11ff11ff,0x11ffff0011ffff,0xfff00000fff00000,0xfff0ff00fff0ff00],[0xffff1111ffff1111,0xffaaaaaaffaaaaaa,0xf010f010f010f01,0xfe000000fe0000,0x1f1f1f1f1f1f1f1f,0xf0f0e0e0f0f0e0e,0xefefefefefefefef,0xfa00fa00fa00fa00,0xff0e0000ff0e0000,0xfef0fefefef0fefe,0xfefefffffefeffff,0xfff0f0f0fff0f0f,0xfefefe00fefefe00,0xee000000ee000000,0x33333300333333,0x3030303030303030],[0xfaaafaaafaaafaaa,0xf1f1fffff1f1ffff,0xff00ee00ff00ee,0xe000e000e000e000,0xffe0ffe0ffe0ffe0,0xf0e0f0e0f0e0f0e0,0xf0e0f0e0f0e0f0e,0xeeffeeeeeeffeeee,0xfff00000fff0000,0xeeffff00eeffff,0xeeffeeffeeffeeff,0xf222f222f222f222,0xecececececececec,0xeecceecceecceecc,0x1ff000001ff0000,0xf0fe0000f0fe0000],[0xfff1f0f0fff1f0f0,0xf0f01010f0f0101,0x11f111f111f111f1,0xe0eee0eee0eee0ee,0xfeee0000feee0000,0xeee0eee0eee0eee0,0xe0eeeee0e0eeeee,0xff0fff00ff0fff,0xfefefef0fefefef0,0xff000f00ff000f00,0xffff00f0ffff00f0,0x11ff111111ff1111,0xf100f100f100f100,0xf100f100f100f1,0xfa00fa00fa00fa,0xffff0f0fffff0f0f],[0xffff00ffffff00ff,0xcfcfcfcfcfcfcfcf,0xfeffff00feffff,0xf0e0f000f0e0f00,0xe0efefe0e0efefe,0xfffefefefffefefe,0xfff1f1f1fff1f1f1,0xf0f1f1f1f0f1f1f1,0xff030303ff030303,0x1f1f00001f1f0000,0xf0e0f000f0e0f000,0x11ff000011ff0000,0xf0e00000f0e00000,0xffeef0e0ffeef0e0,0xff01ff0fff01ff0f,0xfffefff0fffefff0],[0xeeff0000eeff0000,0x111011101110111,0xff11f111ff11f111,0xf1f1f100f1f1f100,0xf0f01010f0f01010,0xff001100ff001100,0xeefeeefeeefeeefe,0xfffaff00fffaff00,0xfffcfcfcfffcfcfc,0xff00ee00ff00ee00,0xfffcff00fffcff00,0xccfcccfcccfcccfc,0xc8c8c8c8c8c8c8c8,0xa0a0a0a0a0a0a0a,0x3222322232223222,0xf555f555f555f555],[0xf888f888f888f888,0x333033303330333,0xf01ffff0f01ffff,0x1ff010101ff0101,0xf101f101f101f101,0xf1111111f1111111,0xff001100ff0011,0xf111f1f1f111f1f1,0xff000e00ff000e,0xff0eff00ff0eff00,0xeee0e0e0eee0e0e,0xeee0eeeeeee0eeee,0xe000ffffe000ffff,0xe000e0e0e000e0e0,0x1ffffff01ffffff,0x10101ff010101ff],[0xf1f10101f1f10101,0xfef0fffffef0ffff,0xf0e0fffff0e0ffff,0xf0e00000f0e0000,0xff11ffffff11ffff,0xf0e0ffeef0e0ffee,0x1ff0fff01ff0fff,0xfe00f000fe00f0,0xee000000ee0000,0xefee0f00efee0f00,0xeefe00f0eefe00f0,0xff0fee0eff0fee0e,0xf0ffe0eef0ffe0ee,0xeeeee000eeeee000,0xeee0ffffeee0ffff,0x101111101011111],[0xff11f010ff11f010,0xfeeeeeeefeeeeeee,0xf010f010f010f010,0xee0e0000ee0e0000,0xffefeeeeffefeeee,0xe0e0f0f0e0e0f0f,0xefef0000efef0000,0xff0fffffff0fffff,0xffeeffffffeeffff,0xfe00ff00fe00ff00,0xf0e0f0f0f0e0f0f0,0xfa00fffffa00ffff,0xfa00fafafa00fafa,0xe0e00000e0e00000,0xfffffe00fffffe00,0xefef0f0fefef0f0f],[0xeeff00ffeeff00ff,0xffeefeeeffeefeee,0xeeee0e0eeeee0e0e,0xfafaaaaafafaaaaa,0xfc00fffffc00ffff,0xfc00fcfcfc00fcfc,0xfcccccccfccccccc,0x3f3f3f3f3f3f3f3f,0xa8a8a8a8a8a8a8a8,0x505050505050505,0xeaeaeaeaeaeaeaea,0xec00ec00ec00ec00,0x1313131313131313,0xeca0eca0eca0eca0,0xe0c0e0c0e0c0e0c0,0x1133113311331133],[0xeac0eac0eac0eac0,0xfeaafeaafeaafeaa,0x3ff03ff03ff03ff,0xf2f2f2f2f2f2f2f2,0xff01f101ff01f101,0xff010f0fff010f0f,0xfef0f000fef0f0,0xff010000ff010000,0xee0eeeeeee0eeeee,0xf0e0f0f0f0e0f0f,0xf1f0f0f0f1f0f0f,0xe0ffe0e0e0ffe0e0,0xffff00feffff00fe,0x110f1f00110f1f,0x10f0f00010f0f,0xf0f1fffff0f1ffff],[0x1110fff01110fff,0xfff0eee0fff0eee,0x11011100110111,0x101010f0101010f,0xfff1ff00fff1ff00,0xf0fefef0f0fefef,0xffeeff00ffeeff,0x1010f0f01010f0f0,0x1100ff001100ff00,0x1010ffff1010ffff,0xffffee0effffee0e,0x1111f1f11111f1f1,0x1100ffff1100ffff,0xe0eee0e0e0eee0e0,0x1100ff001100ff,0xff11ff00ff11ff],[0xeeee00eeeeee00ee,0xe0e0f0f0e0e0f0f0,0xee00ff00ee00ff00,0xffffe0e0ffffe0e0,0xffffee00ffffee00,0xf0f0e0e0f0f0e0e0,0xffccfcccffccfccc,0xffffffff00000000]]

def s0_T : Nat := 8029759185026510703
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[],[0]],[0,1,2,3,5,6],[4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [1,2,4,8,32,64]
def s0_QM : List Nat := [16,128]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,4,5,8,2,15,7,10,11,12,16,19,9,24,18],[25,23,3,13,14,6]]
def s0_d_2 : List (List Nat) := decSt W_tab 313 [0x687d,0xd9f7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelNA s0_T 2 s0_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 2 = s0_d_2.length := by decide +kernel
def s0_d_3 : List (List Nat) := decSt W_tab 313 [0x183f1,0x20e13,0x197789,0x18848,0x1e6b9,0x10d98e,0x18d2d,0x187d0,0x18c2b,0x1ae7b,0xa97e0,0x2585a,0x10a1fa7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [0x8080]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 13 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 313 [0x1e460ef,0x1d9eea7,0x1e460e8,0x18c79,0x2f86f2d5,0x1e460ae,0x1875b,0x1e46099,0x107a30]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 13) (nx := s0_x_3) (decHints s0_P 23 [0x9db4295bbb319cb884272b682cb8800]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 9 = s0_d_4.length := by decide +kernel
def s0_d_5 : List (List Nat) := decSt W_tab 313 [0x18c2b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_5 : LevelNA s0_T 5 s0_d_5 := levelStepA_fast (nl := 9) (nx := s0_x_4) (decHints s0_P 14 [0x888388885b88880]) s0_cfg s0_l_4 s0_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 6 := lowSearchA s0_B s0_l_5 (by decide +kernel)

def s1_T : Nat := 2170205185142300190
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16]
def s1_QM : List Nat := [1,32,64,128]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[1,0,4,6,2,3]]
def s1_d_2 : List (List Nat) := decSt W_tab 313 [0x143,0x4ea]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelNA s1_T 2 s1_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 2 = s1_d_2.length := by decide +kernel
def s1_d_3 : List (List Nat) := decSt W_tab 313 [0x1839c,0x13d,0x1875b,0x107a30]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 3 [0x81]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 4 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 313 [0x18c2b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 4) (nx := s1_x_3) (decHints s1_P 6 [0x843021]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 5 := lowSearchA s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 4412750543122677053
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[[1],[]],[0,2,3,4,5],[1,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [1,4,8,16,32]
def s2_QM : List Nat := [2,64,128]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,16,3,1,19,21,8,23,10,24,17,4,20,22,25,26],[27,9,11,2,12,13,14,15,7]]
def s2_d_2 : List (List Nat) := decSt W_tab 313 [0x1c2a,0xd85]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelNA s2_T 2 s2_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 2 = s2_d_2.length := by decide +kernel
def s2_d_3 : List (List Nat) := decSt W_tab 313 [0x2795d,0x26e000,0xd757d,0x26eb73,0x18d2e,0x6083d,0x2c52f,0x19f8d5,0x1e7e2,0x18c2b,0x10a150,0x18cf2,0x1079bf,0xa97e0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 2 [0x20]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 14 = s2_d_3.length := by decide +kernel
def s2_d_4 : List (List Nat) := decSt W_tab 313 [0x1e460ef,0x1d9eea7,0x183a0,0x1e4e718,0x1f13d924,0x1e460ba,0x18c4b,0x1e46099,0x107a30]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelNA s2_T 4 s2_d_4 := levelStepA_fast (nl := 14) (nx := s2_x_3) (decHints s2_P 22 [0x1b8747b298cb097685188482180]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 9 = s2_d_4.length := by decide +kernel
def s2_d_5 : List (List Nat) := decSt W_tab 313 [0x18c2b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelNA s2_T 5 s2_d_5 := levelStepA_fast (nl := 9) (nx := s2_x_4) (decHints s2_P 14 [0x8180a8888b8808899]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 6 := lowSearchA s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 1148716907985178609
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SlicePropA s3_R s3_T (6148914691236517205,6,[1,2,3]) := mkSliceA (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceDA := [(6148914691236517205,6,[1,2,3])]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[],[0,4,5,6,7,8,9,10,11],[1,2,3,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [1,16,32,64,128,256,512,1024,2048]
def s3_QM : List Nat := [2,4,8,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_6 : List (List Nat) := decSt W_tab 313 [0x57d3f66]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelNA s3_T 6 s3_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 2 [0x9fe0]) s3_cfg (LevelNA_nil s3_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 7 := lowSearchA s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 12392969376322333692
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SlicePropA s4_R s4_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceDA := [(6148914691236517205,5,[1,2,3])]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[],[2,3,4,5,6,7,8,9,11,13,15],[0,1,10,12,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,64,128,256,512,2048,8192,32768]
def s4_QM : List Nat := [1,2,1024,4096,16384]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 1 31 11 5 32 1162219258676257 36028797018963967 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := decSt W_tab 313 [0x57d3f66]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelNA s4_T 5 s4_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 2 [0x5e0]) s4_cfg (LevelNA_nil s4_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 6 := lowSearchA s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 4485090715960753726
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32]
def s5_QM : List Nat := [1,64,128]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,3,1,5,2]]
def s5_d_3 : List (List Nat) := decSt W_tab 313 [0x183a0,0x18c4b,0x107a30]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 3 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 313 [0x18c2b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 3) (nx := s5_x_3) (decHints s5_P 5 [0x43210]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 5 := lowSearchA s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 1152376138517843966
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SlicePropA s6_R s6_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceDA := [(6148914691236517205,5,[1,2,3])]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s6_QM : List Nat := [1,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 1 31 11 5 32 1162219258676257 36028797018963967 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := decSt W_tab 313 [0x57d3f66]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelNA s6_T 5 s6_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x8e0]) s6_cfg (LevelNA_nil s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 6 := lowSearchA s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 7957419012188434030
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceDA := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32,64]
def s7_QM : List Nat := [1,16,128]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,3,4,1,2]]
def s7_d_3 : List (List Nat) := decSt W_tab 313 [0x107a7f,0x1875b,0x107a30]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelNA s7_T 3 s7_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 3 = s7_d_3.length := by decide +kernel
def s7_d_4 : List (List Nat) := decSt W_tab 313 [0x18c2b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 5 [0x83810]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 5 := lowSearchA s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 13744632839234567870
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceDA := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[1],[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32,128]
def s8_QM : List Nat := [1,64]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 0 3 6 2 4 1365 4095 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,4,2,5]]
def s8_d_3 : List (List Nat) := decSt W_tab 313 [0x26eb74,0x18c4b,0x107a30]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelNA s8_T 3 s8_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 3 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := decSt W_tab 313 [0x18c2b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 3) (nx := s8_x_3) (decHints s8_P 5 [0x43810]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 5 := lowSearchA s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 13599952493558414524
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceDA := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,8,16,32,128]
def s9_QM : List Nat := [1,2,64]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,3,1,5,2]]
def s9_d_3 : List (List Nat) := decSt W_tab 313 [0x18c80,0x18c4b,0x107a30]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 3 = s9_d_3.length := by decide +kernel
def s9_d_4 : List (List Nat) := decSt W_tab 313 [0x18c2b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 3) (nx := s9_x_3) (decHints s9_P 5 [0x43210]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 5 := lowSearchA s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 4462572374221274606
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (12297829382473034410,6,[1,2,3]) := mkSliceA (w := 1) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SlicePropA s10_R s10_T (18374966859414961920,6,[0,1,2]) := mkSliceA (w := 8) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SlicePropA s10_R s10_T (1085102592571150095,5,[1,0,3]) := mkSliceA (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SlicePropA s10_R s10_T (3689348814741910323,5,[2,0,3]) := mkSliceA (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SlicePropA s10_R s10_T (6148914691236517205,5,[1,3,2]) := mkSliceA (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SlicePropA s10_R s10_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceDA := [(12297829382473034410,6,[1,2,3]),(18374966859414961920,6,[0,1,2]),(1085102592571150095,5,[1,0,3]),(3689348814741910323,5,[2,0,3]),(6148914691236517205,5,[1,3,2]),(17361641481138401520,5,[0,1,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2),(2,0,0),(0,4,2)]),(1,[(1,0,1)]),(1,[(1,0,1),(2,2,0),(0,4,3)]),(0,[(0,1,2)]),(1,[(1,0,2),(2,1,0),(0,4,3)]),(0,[]),(1,[]),(2,[]),(1,[(2,2,0)]),(3,[]),(3,[(0,0,2)]),(3,[(2,2,0)]),(0,[(0,0,2),(2,1,0)]),(1,[(1,0,1),(2,2,0)]),(3,[(2,0,0)]),(0,[(2,0,0)]),(4,[(0,2,1)]),(1,[(1,0,1),(2,1,0)]),(0,[(0,1,2),(2,0,0)]),(2,[(1,1,0)]),(0,[(0,1,2),(2,3,0)]),(5,[(1,0,1)]),(4,[]),(0,[(2,0,0),(0,3,2)]),(0,[(2,0,0),(2,1,0)]),(4,[(2,2,0)]),(0,[(2,1,0)]),(4,[(2,1,0)]),(0,[(2,0,0),(2,2,0)]),(0,[(2,1,0),(0,3,2)]),(0,[(2,1,0),(2,2,0)]),(2,[(2,0,0)]),(2,[(2,2,0)]),(0,[(2,2,0)]),(5,[]),(1,[(2,1,0)]),(2,[(2,1,0)]),(1,[(2,0,0)]),(4,[(2,0,0)]),(1,[(1,0,2),(2,1,0)]),(1,[(1,1,2),(1,0,3)]),(1,[(2,0,0),(1,3,1)]),(1,[(2,0,0),(1,3,2)]),(1,[(2,0,0),(2,1,0)]),(5,[(2,0,0)]),(1,[(2,0,0),(2,2,0)]),(1,[(2,1,0),(0,3,0)]),(1,[(2,1,0),(2,2,0)]),(5,[(2,1,0)]),(1,[(0,0,1)]),(5,[(2,2,0)]),(0,[(1,0,1)]),(0,[(0,0,2)]),(3,[(0,1,0)]),(1,[(0,0,2)]),(3,[(2,1,0)]),(0,[(0,0,1)]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(1,0,2)])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[[]],[1,2,3,5,6,7,8,10,11,12,13],[0,4,9,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32,64,128,256,1024,2048,4096,8192]
def s10_QM : List Nat := [1,16,512,16384,32768]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 60 31 11 5 32 1162219258676257 36028797018963967 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[9,7,5,6,22,35,1,15,34,3,26,8,37,31,10,33],[14,55,36,38,11,58,48,19,27,60,16,13,18,25,32,50],[52,61,64,65,66,74,44,46,62,21,77,79,86,49,51,0],[17,67,68,69,70,71,72,73,76,78,81,87,90,91,94,95],[63,24,28,41,75,43,45,82,47,84,88,89,92,93,23,80],[85,96,97,103,106,59,125,20,30,83,54,102,104,105,108,109],[112,113,114,115,120,121,123,2,12,29,56,57,98,99,100,101],[107,110,111,116,117,118,122,126,135,140,141,144,145,146,147,149],[155,164,166,39,42,53,119,124,127,128,129,130,131,132,133,134],[136,137,138,139,142,143,148,150,151,152,153,154,156,157,159,160],[161,162,163,165,4,40,158]]
def s10_d_2 : List (List Nat) := decSt W_tab 313 [0x5128]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelNA s10_T 2 s10_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_2 : 1 = s10_d_2.length := by decide +kernel
def s10_d_3 : List (List Nat) := decSt W_tab 313 [0x64ba9,0x49d8c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelNA s10_T 3 s10_d_3 := levelStepA_fast (nl := 1) (nx := s10_x_2) (decHints s10_P 2 [0x1a1a]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 2 = s10_d_3.length := by decide +kernel
def s10_d_4 : List (List Nat) := decSt W_tab 313 [0x1e8d93d,0x14f2d4,0x581cf35,0x489fc,0x581feb7,0x581cf2e,0x777fdad,0x664e85b,0x664e86b,0x590af2b,0x1091a7cdc,0x590c2bb,0x1091a906c,0x525476f4,0x5910a2a,0x5fc5057,0x6b2b444,0x19a73b4a,0x19d107fa,0x5b62168,0x664f840,0x58c76f4,0x1425ae3f,0x664f850,0x5a46204,0xcf3fa6f,0x5fc63ba,0x25496ea,0x5fc5050,0x9d3fe03f,0x5b62161,0x47707e08,0x58c76ed,0x147f1634,0x5a461fd,0x31bd7cc4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 16 [0x70d0bf3d9a8f3df3d1a81a70d870d70d,0x1a0e]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 36 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := decSt W_tab 313 [0x8323ecb07,0x832523a04,0x6c863f12c,0x6c863f125,0x18a238b204,0x6d36562b9,0x7600e4151,0x25ff3a0b19,0x6b6188729,0x58230d8,0x7067f2738,0x6b626fc39,0x706929635,0x590a5e8,0x581bba5,0x57d3712,0x6b6182559,0x581cf08,0x1da0238,0x24374c8fe,0x581bb9e,0x760129d,0x6b6fd3ef3,0x6b7a2b852,0x6b6fcc4c3,0x6b62284c3,0x35b197ef8,0x6b7a5b5b4,0x2495f3510,0x7d69b82ca,0x6b6fe4374,0x6b62284c6,0x7d516d221,0x6b7aa31c7,0x6c1bb7552,0x250deb380,0x6d3656b64,0x6d3656674,0x8a99745c7,0x7600e49fc,0x7600e450c,0x6b62284c9,0x6d35257fe,0x6d3521e97,0x25ff44a42c,0x25ff3e9abc,0x6c8f92d56,0x703191d27,0x7067f2fe3,0x7067f2af3,0x6b6228488,0x6b627606b,0x6b6272704,0x6b62704f0,0x255bbca8b,0x6b6271880,0x255b5e83b,0x7bd589fd8,0x65486b5,0x703192d0c,0x706929ee0,0x7069299f0,0x6cde537dd,0x5910a1a,0x6b2b434,0x6cde55e46,0x590d0b3,0x58c54b8,0x590ae9f,0x19a7142a,0x6c863a1b3,0x6cddf54fe,0x590c22f,0x19a131da,0x5864b48,0x57d9b2d,0x6b692a67b,0x5fc502a,0x254835a,0x6b622ab18,0x6c89377a6,0x2506a0ae6,0x6b64c7816,0x6b64c77c8,0x6b64c778c,0x5b6213b,0x20e546b,0x25069f139,0x58c54b1,0x14553ad8,0x6b622cd18,0x58c76c7,0x1e4a9f7,0x6c863d135,0x6c863a1ac,0x18a1d78713,0x6c1321e9e,0x24908b1de,0x8acb42c4e,0x6b63ab828,0x5a461d7,0x1fc9507,0x249091003,0x6c1321d65,0x249086749,0x5864b41,0xcf3b0e8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := levelStepA_fast (nl := 36) (nx := s10_x_4) (decHints s10_P 320 [0x96971a6269804d3b0888b620880b3882,0x981d80b80d00dfb64a4a9a5b694b7b61,0x62d69a80d1a62d843af2d00d63a3a0bf,0x8ebc94bc9ca91dfb0aa9b89ba5b80daa,0x3dca629fb0e3a14dba63a10dcaa1d60,0x90a1229091b5904cb2286a6eb7041210,0xb1a090deb47b4578cb4f9f91b4571941,0xa92ad7df9b5d4a5918d0db5d4a8b0d06,0xd2aa9b1dc1d2ada2a8b59092a54af0d8,0x51901d11d4ad1dda20d19c5d1a901dc5,0x2d62ae1d30d119e1dc1d6ba9a9d1d30d,0x520d31b7b9a8b70d0935fa21d5b19697,0xd1e69fa12d2ada6913d02d00d821df1d,0x2da2702d30d15812dfb59595b11d55e0,0x2920d32d0a31d2b1d32d5a40d28840d0,0x1dd1d51d899b791dab11d62d31d7940d,0x399b2932de1de1d41d14922d51d5497a,0x2daa52dc99b460afa52d892b485a851d,0xd71d0a31d0fa71d5a40d061dca52dba4,0x51d3958971d02d02d41d1561]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 107 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := decSt W_tab 313 [0x834b5b4c070,0x6cde53767,0x834b0337a08,0x6c863f0ff,0x2503a843f,0x6d351f3bc,0x57d373b,0x6b626fc29,0x590a5d8,0x57d36eb,0x6b61811c9,0x581bb78,0x1d9eea8,0x6b6fcc993,0x834b0c88f8e,0x834b033718e,0x6b61ce86b,0x2503a7bb0,0x6b6fe4844,0x834b0d7829a,0x8585f3d7346,0x834b0339b20,0x6b61d11fd,0x834b0339b0b,0x6c8641202,0x6b6230a5b,0x250de8c60,0x6d3656b44,0x7600e49dc,0x6d351fc67,0x6d351f777,0x25ff447d0c,0x6b622fe21,0x834b0c88f3f,0x6c8f90636,0x7067f2fc3,0x6b62704d4,0x834b5b4c02f,0x6b626ffe4,0x65486a5,0x706929ec0,0x590ae83,0x6cde53726,0x590a993,0x58c2d98,0x57d9b1d,0x6b622aaf1,0x57d61b6,0x6b622aadc,0x58c548b,0x1e487bb,0x57d3fa2,0x6b62283f8,0x834b0332a8f,0x6c863a186,0x2503a34c6,0x6b61ca1a9,0x57d5332,0x6b61ca1f6,0x6b61ca1a8,0x6b61ca16c,0x5864b1b,0x1de7e4b,0x2503a1b19,0x58c2d91,0x142564b8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 107) (nx := s10_x_5) (decHints s10_P 990 [0x5b192a50d0e193350d50d9a1230911a4,0xa8985a22929395a81d1090911450d00d,0xd60d1e0aac94b0a279797a0a50d50d3a,0xa002e60e8a0090d10d10d60d068ba260,0xd66191921920b66ba69c0d0668eb8a8,0xb1919f0d7b661e0b1e6e0d7b6f9eb19d,0x1d772080d0bd0d2e70c1d00040066dae,0xbf92929a0d5bbb6eb25b8b011d80d80,0xb3ab0d89f972d10d0e5b3b8930d2901d,0x260e7990d8b5e621d3a292920d7b20eb,0x21f1d1e1260d2460d40b30d797911d4b,0xb40418a23f1d31d440d1812d48313d02,0x22deb7b92eb775b9dbb90b9d5d712d0a,0x23646a22d4b0a26a0e7940d0a23d23d3,0x4ab42152d468841d4682091132d6626,0x909114561d7b925778bb9b90b9741d04,0x999899499423961d85a20e2942dfb810,0x79c94b0a34d34d371da999990a9a9994,0x9d9d90097b1ba6ac9c971d07ac96ac9,0x9d903d93d9833b244d246bd9091892d3,0xb2d0491b92da9994233dd974d09854d0,0x53de9e9b2d051ba2d7b91001043deaea,0xb8a499427a7a843d07ac94b0a7bd93d9,0x109091a0d291049c2d999930e49ea991,0xd398989c2d33939b0d0b04dab898fb8,0x4dd994d1863d30910383d9111284d24c,0xa9a983d30e4992da963d9919194cb42a,0x59b3d5a2d6973d07d0da3d0910193d8,0x19115595983d3554aeb7eb7b9b4d6959,0x7b1bbd2dd2d1919118c4d19190ed2d0e,0x3d1919d9e4d18c3d331ed911119e5d19,0x6da98e2d3190e49c3da91919f5d1919e,0xd696b2b326d5691b11916d4b6949490,0x66d5695969846d53be2d1e5d3d69c4df,0xd094e15576d59f4dab3555d4d4a595,0xd9933d9939392b1b06dcb312e39daf2d,0x27a6db1d886d4405dcbb1daba4d1e4b1,0xe2dd1d99b2d9905d997749b6d99cb42,0x727d1dcb83d1e799d6d99c6d777815d,0x96b8b292986d496ba9994255dd1d835d,0x996d2929a9e6d6ba9ea29291b35d16ba,0x794e4975de1d3b15d129229e1dc2d292,0x42440b83b25d3492497b71d7979a6d79,0x98352417dfa8f6d0024fadb93d1e01e,0xd590009527d0b6d326d5a3d50c1d062d,0xd2907d9b8937dfb5b109e98901d091f6,0xebc91e53db15d002d8920d898b4b3927,0xbb9cb25d053dc911dc9fbc97a6a7917d,0x6bb9e7db9847d74746d7b97b9005b98,0x5eb7b987dfa867d4005db9fafbb3d1e,0x66d5b4d1e0fbeb7b997d59c6d0595900,0xb59fbfb895967d5e97b90bb5a7dd6d05,0x7d892b47d59b7dfb59e989e995d35d1f,0x57d4e5a5d02d45dfb13b05b91d61d89a,0xb30b95d55da1d3505a1d22dc997dc92b,0x1e09fb65d17a6a7a6a30d6afb4b0a0e0,0x7a6e399b4be6d14d3091e3972d14d81d,0x9b4b75d03d3813921d03daa6a7a6a]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 66 = s10_d_6.length := by decide +kernel
def s10_d_7 : List (List Nat) := decSt W_tab 313 [0x6b6228412,0x57d36db,0x6b622840b,0x6b622842d,0x6b6230a3b,0x6d351fc47,0x6b622fe01,0x6b62704b4,0x590ae63,0x57d3f86,0x6b62283d1,0x57d3a96,0x6b62283bc,0x58c2d6b,0x1e4609b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelNA s10_T 7 s10_d_7 := levelStepA_fast (nl := 66) (nx := s10_x_6) (decHints s10_P 405 [0xd800d00224450d81a1e04e23444ab444,0xd68c0d22b0d06890d2e26ca0ba0db50,0xc1d224411123dda1115e23444f0d444e,0x442e3830d5e2ab44411d44420d23d118,0x300024d30d1110002020403388821d22,0x1cb60d040d34d111e082d24d11100100,0x922d090931d1d9010060d72d2ab40909,0x8a0020204051dd90e09141d032d60d30,0x3852d1e042d8a3e30009000338a6bca0,0x1d11171d108331911121214190d191a3,0x83354d191a0d199a331e18892d193e33,0x2b82d1e253d223343d18874d1933364d,0x20a4d40094d49888c2d22493b92d491b,0x41d000721d74bb0d070003083d00010,0xd0e5d0d4d088b3d585bc2d753ba2d500,0x12141e4d58bb84d72053b44d7f1d701,0x2d091112913d09111c0d2900d3109111,0x5d09109109e3d395b3b63d2909111395,0x395b3b73d29213961d29bbd0d2981d1f,0xb3b94d79233b40d793be0d79aa4e3e2d,0xb85]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_x_7 := toC16 s10_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_7 : 15 = s10_d_7.length := by decide +kernel
def s10_d_8 : List (List Nat) := decSt W_tab 313 [0x57d3f66]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_8 : LevelNA s10_T 8 s10_d_8 := levelStepA_fast (nl := 15) (nx := s10_x_7) (decHints s10_P 22 [0xda38888b0d23890d388aa281d289a21a]) s10_cfg s10_l_7 s10_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 9 := lowSearchA s10_B s10_l_8 (by decide +kernel)

def s11_T : Nat := 12393532334865820670
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceDA := [(6148914691236517205,5,[1,2,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[1,2,3,4,5,6,7,8,9,11,13,15],[0,10,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,64,128,256,512,2048,8192,32768]
def s11_QM : List Nat := [1,1024,4096,16384]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 1 15 12 4 16 18764998447377 281474976710655 s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := decSt W_tab 313 [0x57d3f66]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelNA s11_T 5 s11_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x7e0]) s11_cfg (LevelNA_nil s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 6 := lowSearchA s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 1148979747098853118
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,17,25),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (2459565876494606882,6,[2,3,4]) := mkSliceA (w := 1) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SlicePropA s12_R s12_T (4919131752989213764,6,[2,3,4]) := mkSliceA (w := 2) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SlicePropA s12_R s12_T (4222189076152335,5,[0,1,4]) := mkSliceA (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SlicePropA s12_R s12_T (18446462603027742720,7,[0,1,2,3]) := mkSliceA (w := 16) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SlicePropA s12_R s12_T (6148820867675914240,6,[1,2,3]) := mkSliceA (w := 16) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SlicePropA s12_R s12_T (1085102592571150095,6,[3,0,1,4]) := mkSliceA (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SlicePropA s12_R s12_T (6124988953138320640,5,[1,2,4]) := mkSliceA (w := 8) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SlicePropA s12_R s12_T (18374966859414961920,6,[0,1,2,4]) := mkSliceA (w := 8) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SlicePropA s12_R s12_T (1229782938247303441,5,[2,4,3]) := mkSliceA (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_9 : SlicePropA s12_R s12_T (23925738098196565,5,[2,1,4]) := mkSliceA (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_10 : SlicePropA s12_R s12_T (361700864190383365,5,[3,1,4]) := mkSliceA (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_11 : SlicePropA s12_R s12_T (6148914691236517205,9,[1,2,3,4]) := mkSliceA (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_12 : SlicePropA s12_R s12_T (9838263505978427528,6,[2,3,4]) := mkSliceA (w := 3) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_13 : SlicePropA s12_R s12_T (3689292520605548544,6,[0,2,3]) := mkSliceA (w := 16) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_14 : SlicePropA s12_R s12_T (217020518514230019,5,[3,0,4]) := mkSliceA (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_15 : SlicePropA s12_R s12_T (3674993371882992384,5,[0,2,4]) := mkSliceA (w := 8) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_16 : SlicePropA s12_R s12_T (14355442858917939,5,[2,0,4]) := mkSliceA (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_17 : SlicePropA s12_R s12_T (3689348814741910323,9,[0,2,3,4]) := mkSliceA (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_18 : SlicePropA s12_R s12_T (71777214294589695,6,[2,0,1,4]) := mkSliceA (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceDA := [(2459565876494606882,6,[2,3,4]),(4919131752989213764,6,[2,3,4]),(4222189076152335,5,[0,1,4]),(18446462603027742720,7,[0,1,2,3]),(6148820867675914240,6,[1,2,3]),(1085102592571150095,6,[3,0,1,4]),(6124988953138320640,5,[1,2,4]),(18374966859414961920,6,[0,1,2,4]),(1229782938247303441,5,[2,4,3]),(23925738098196565,5,[2,1,4]),(361700864190383365,5,[3,1,4]),(6148914691236517205,9,[1,2,3,4]),(9838263505978427528,6,[2,3,4]),(3689292520605548544,6,[0,2,3]),(217020518514230019,5,[3,0,4]),(3674993371882992384,5,[0,2,4]),(14355442858917939,5,[2,0,4]),(3689348814741910323,9,[0,2,3,4]),(71777214294589695,6,[2,0,1,4])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_18
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(2,2,0),(1,4,1)]),(1,[(0,1,2),(2,2,0),(1,4,0)]),(2,[(1,0,1)]),(2,[(1,0,1),(2,3,0)]),(2,[(1,0,1),(2,2,0)]),(3,[(1,0,1),(1,4,2),(2,3,0),(0,6,5)]),(3,[(1,0,1),(1,4,2),(2,5,0),(1,6,3)]),(0,[(0,1,2),(2,0,0),(0,4,2)]),(3,[(1,0,1),(1,4,2),(2,5,0)]),(1,[(0,1,2)]),(3,[(1,0,1),(1,4,2)]),(1,[(0,1,2),(2,2,0)]),(3,[(1,0,1),(1,4,3),(2,5,0),(1,6,2)]),(0,[(0,0,2),(2,1,0),(0,4,2)]),(4,[]),(5,[(1,1,2),(2,3,0)]),(4,[(2,0,0),(1,3,1)]),(6,[]),(4,[(2,1,0),(0,3,0)]),(7,[(1,0,1),(2,3,0)]),(8,[]),(7,[(1,0,1),(1,4,2)]),(3,[(1,0,1),(1,4,3)]),(3,[(1,0,1),(2,4,0)]),(3,[(1,0,1),(2,2,0)]),(3,[(1,0,1),(2,3,0)]),(8,[(0,2,1)]),(8,[(2,2,0)]),(8,[(2,1,0)]),(3,[(1,0,1),(1,4,2),(2,3,0)]),(1,[(2,0,0)]),(1,[(2,2,0)]),(1,[(2,1,0)]),(0,[]),(1,[(2,2,0),(1,3,1)]),(9,[]),(1,[(2,0,0),(2,2,0)]),(1,[(2,1,0),(0,3,2)]),(1,[(2,1,0),(2,2,0)]),(1,[(2,2,0),(1,3,0)]),(1,[(1,0,2),(0,1,2)]),(1,[(1,0,2),(0,1,3)]),(1,[(0,1,2),(2,0,0)]),(1,[(0,1,2),(2,3,0)]),(10,[]),(11,[]),(1,[(2,0,0),(0,3,2)]),(3,[(1,0,1),(1,4,2),(2,2,0)]),(7,[(1,0,1),(2,2,0)]),(1,[(2,0,0),(2,1,0)]),(0,[(0,0,2),(2,3,0)]),(3,[(1,0,1),(1,4,2),(0,5,3)]),(0,[(0,0,1),(1,0,1)]),(5,[(1,1,2),(2,4,0)]),(0,[(0,0,1)]),(1,[(0,0,2)]),(1,[(0,0,2),(2,2,0)]),(1,[(0,0,2),(0,1,2)]),(3,[(1,0,1),(1,4,2),(1,5,3)]),(1,[(0,0,2),(2,1,0)]),(8,[(0,0,2)]),(0,[(1,1,2),(0,0,3)]),(8,[(2,0,0)]),(3,[(1,0,1),(1,4,3),(2,2,0)]),(7,[(1,0,1),(2,4,0)]),(3,[(1,0,1),(0,2,3),(1,4,5)]),(3,[(1,0,1),(0,2,3),(1,2,3)]),(3,[(1,0,1),(2,4,0),(2,2,0)]),(3,[(1,0,1),(2,4,0),(2,3,0)]),(3,[(1,0,1),(2,2,0),(2,3,0)]),(3,[(1,0,1),(2,3,0),(0,5,4)]),(7,[(1,0,1),(1,4,3)]),(11,[(1,0,1),(2,3,0)]),(3,[(1,0,1),(1,4,3),(2,5,0)]),(3,[(1,0,1),(2,4,0),(1,5,3)]),(3,[(1,0,1),(1,4,3),(2,3,0)]),(0,[(1,1,2),(0,0,2)]),(3,[(1,0,2),(1,1,4)]),(11,[(1,0,1),(0,2,3),(2,3,0),(1,6,1)]),(2,[(2,2,0)]),(2,[]),(12,[(0,1,2),(2,2,0),(1,4,0)]),(12,[(2,2,0),(1,3,0)]),(10,[(2,2,0)]),(10,[(0,0,2)]),(0,[(0,1,2),(2,3,0)]),(10,[(2,0,0)]),(11,[(1,0,1),(2,2,0)]),(11,[(1,0,1),(2,2,0),(2,3,0)]),(13,[]),(2,[(2,1,0)]),(11,[(1,0,1),(0,2,3),(2,5,0),(2,3,0),(1,7,1)]),(1,[(1,0,1)]),(11,[(1,1,2),(2,3,0)]),(3,[(1,0,1),(0,4,2)]),(11,[(0,2,3),(2,0,0),(1,5,1)]),(11,[(2,3,0),(2,1,0),(0,5,0)]),(11,[(2,1,0),(2,0,0),(1,5,1)]),(11,[(2,2,0),(2,0,0),(1,5,1)]),(11,[(2,3,0),(2,0,0),(1,5,1)]),(1,[(1,0,2)]),(1,[(1,1,2)]),(11,[(1,0,1),(2,1,0),(0,5,3)]),(11,[(2,1,0),(0,0,3),(1,5,1)]),(11,[(2,2,0),(0,0,3),(1,5,1)]),(11,[(0,1,2),(2,3,0)]),(11,[(1,0,1),(2,2,0),(0,5,3)]),(11,[(1,0,1),(2,1,0),(2,3,0)]),(3,[(1,0,1),(0,4,3)]),(3,[(1,0,1),(1,4,3),(0,2,5)]),(11,[(0,1,2),(0,0,3),(1,4,5)]),(11,[(0,0,3),(1,4,1),(0,5,2)]),(3,[(1,0,1),(0,2,3)]),(3,[(1,0,1),(1,2,3)]),(11,[(0,0,3),(1,4,1),(2,5,0)]),(11,[(2,0,0),(2,1,0),(0,5,3)]),(11,[(0,2,3),(2,0,0),(1,5,4)]),(11,[(2,0,0),(2,2,0),(0,5,3)]),(11,[(2,1,0),(2,2,0),(0,5,3)]),(11,[(2,1,0),(2,3,0)]),(11,[(2,0,0),(2,1,0),(2,3,0)]),(11,[(2,2,0),(2,3,0)]),(11,[(2,0,0),(0,2,3),(2,5,0)]),(11,[(2,0,0),(2,2,0),(2,3,0)]),(11,[(2,1,0),(2,2,0),(2,3,0)]),(3,[(1,1,2),(1,0,2)]),(5,[(2,3,0)]),(14,[(2,2,0)]),(5,[]),(11,[(1,0,1),(0,2,3),(2,3,0)]),(12,[(0,1,2),(2,2,0)]),(1,[]),(14,[]),(12,[(2,1,0),(0,3,2)]),(12,[(2,1,0),(2,2,0)]),(11,[(1,0,1),(2,3,0),(1,5,1)]),(11,[(1,0,1),(2,3,0),(1,5,2)]),(12,[(2,2,0),(1,3,1)]),(12,[(2,2,0)]),(0,[(0,0,2),(0,1,2)]),(0,[(0,0,2),(2,1,0)]),(11,[(1,0,1),(0,1,3),(2,2,0)]),(0,[(0,0,2),(2,2,0)]),(0,[(1,0,2),(0,1,2)]),(0,[(1,0,2),(0,1,3)]),(12,[(2,1,0)]),(12,[(1,1,2)]),(11,[(1,0,1),(0,2,3)]),(12,[(0,1,2)]),(0,[(0,1,2),(2,0,0)]),(11,[(0,2,3),(2,1,0),(0,5,0)]),(11,[(1,0,1),(0,2,3),(2,1,0)]),(0,[(2,0,0)]),(0,[(2,0,0),(0,3,2)]),(0,[(2,0,0),(2,1,0)]),(11,[(2,2,0),(2,1,0),(0,5,0)]),(11,[(1,0,1),(2,1,0),(2,2,0)]),(0,[(2,0,0),(2,2,0)]),(15,[]),(16,[]),(3,[(1,1,2),(2,4,0)]),(3,[(1,1,2),(2,2,0)]),(11,[(1,0,1),(0,1,3),(2,2,0),(0,6,3)]),(3,[(1,1,2),(2,3,0)]),(11,[(1,0,1),(0,1,3),(2,2,0),(2,3,0)]),(11,[(1,0,1),(1,1,3),(2,2,0),(0,6,5)]),(12,[(0,1,2),(2,3,0)]),(11,[(1,0,1),(0,2,3),(2,3,0),(1,6,2)]),(3,[(1,0,2),(1,1,3)]),(3,[(1,1,2),(1,4,3)]),(11,[(1,0,1),(0,2,3),(2,1,0),(0,6,3)]),(14,[(0,0,2)]),(17,[(0,2,3),(2,1,0),(0,5,3)]),(11,[(1,0,1),(0,2,3),(2,1,0),(2,3,0)]),(17,[(0,2,3),(2,1,0),(2,3,0)]),(11,[(1,0,1),(0,2,3),(2,5,0),(2,3,0)]),(17,[]),(11,[(1,0,1),(1,2,3),(2,1,0),(0,6,5)]),(17,[(1,2,3),(2,1,0),(0,5,4)]),(11,[(1,0,1),(2,1,0),(0,5,3),(2,3,0)]),(11,[(1,0,1),(2,1,0),(0,5,3),(2,2,0)]),(14,[(2,0,0)]),(17,[(2,1,0),(0,4,3),(2,2,0)]),(17,[(2,1,0),(0,4,3),(2,3,0)]),(11,[(1,0,1),(2,1,0),(2,2,0),(0,6,3)]),(17,[(2,1,0),(2,2,0),(0,5,3)]),(17,[(2,2,0),(2,3,0)]),(11,[(1,0,1),(2,1,0),(2,2,0),(2,3,0)]),(17,[(2,1,0),(2,2,0),(2,3,0)]),(11,[(1,0,1),(2,1,0),(2,3,0),(1,6,2)]),(17,[(2,1,0),(2,3,0),(1,5,2)]),(17,[(2,1,0),(2,3,0)]),(11,[(1,0,1),(2,2,0),(0,5,3),(2,3,0)]),(11,[(1,0,1),(2,2,0),(2,3,0),(1,6,1)]),(18,[(2,3,0)]),(18,[]),(3,[(0,2,3),(1,2,3)]),(11,[(0,1,2),(0,2,3),(1,1,5),(2,3,0)]),(16,[(2,2,0)]),(11,[(0,1,2),(0,2,3),(2,3,0),(1,6,4)]),(3,[]),(3,[(2,2,0)]),(7,[(2,3,0)]),(11,[(1,1,3),(0,2,3),(1,0,5)]),(3,[(1,0,3),(1,1,4)]),(3,[(1,1,3),(2,4,0)]),(11,[(1,1,3),(2,1,0),(2,2,0),(0,6,4)]),(17,[(1,1,3),(2,1,0),(2,2,0),(0,6,4)]),(7,[]),(3,[(2,2,0),(2,3,0)]),(11,[(0,2,3),(1,0,4),(2,3,0),(1,6,2)]),(3,[(1,1,3),(2,2,0)]),(3,[(1,1,3),(2,3,0)]),(11,[(0,2,3),(2,1,0),(2,3,0),(1,6,2)]),(17,[(0,2,3),(2,1,0),(2,3,0),(1,6,2)]),(3,[(2,3,0)]),(11,[(0,2,3),(2,4,0),(2,3,0),(1,6,2)]),(3,[(1,1,3),(1,0,3)]),(11,[(0,2,3),(1,0,4),(2,3,0)]),(11,[(0,2,3),(1,0,4),(2,1,0)]),(9,[(2,2,0)]),(17,[(0,2,3),(2,1,0)]),(11,[(0,2,3),(1,0,4),(2,1,0),(2,3,0)]),(11,[(0,2,3),(1,0,4),(2,3,0),(1,6,1)]),(11,[(0,2,3),(1,1,4),(2,3,0),(1,6,1)]),(17,[(0,2,3),(1,1,4),(2,3,0),(1,6,1)]),(11,[(0,2,3),(2,1,0),(2,3,0),(1,6,1)]),(17,[(0,2,3),(2,1,0),(2,3,0),(1,6,1)]),(11,[(0,2,3),(2,1,0),(2,4,0),(2,3,0)]),(17,[(0,2,3),(2,1,0),(2,4,0),(2,3,0)]),(11,[(0,2,3),(2,4,0),(2,3,0),(1,6,1)]),(17,[(0,2,3),(2,4,0),(2,3,0),(1,6,1)]),(11,[(2,2,0),(0,4,3),(2,3,0)]),(17,[(2,2,0),(0,4,3),(2,3,0)]),(7,[(2,2,0)]),(11,[(2,1,0),(2,3,0),(1,5,2)]),(11,[(2,1,0),(2,2,0),(0,5,3),(2,3,0)]),(17,[(2,1,0),(2,2,0),(0,5,3),(2,3,0)]),(11,[(2,2,0),(0,4,1),(2,3,0),(1,6,5)]),(17,[(2,2,0),(0,4,1),(2,3,0),(1,6,5)]),(3,[(0,2,3),(1,1,4)]),(11,[(2,3,0),(1,4,2),(0,1,5),(1,1,5)]),(17,[(2,3,0),(1,4,2),(0,1,5),(1,1,5)]),(11,[(2,1,0),(0,4,0)]),(11,[(2,0,0),(1,4,1)]),(11,[(0,0,3),(1,4,1)]),(11,[(1,0,1),(0,1,3)]),(11,[(0,0,3),(2,1,0)]),(11,[(0,0,3),(2,2,0)]),(11,[(2,1,0),(0,4,3)]),(11,[(0,2,3),(1,0,4)]),(11,[(2,2,0),(0,4,3)]),(11,[(2,0,0),(2,1,0)]),(11,[(2,1,0)]),(11,[(2,0,0),(2,2,0)]),(11,[(2,2,0)]),(11,[(1,0,1),(2,1,0)]),(11,[(1,1,3),(2,1,0)]),(11,[(0,2,3),(2,4,0)]),(11,[(1,0,1),(1,1,3)]),(11,[(1,0,1),(1,2,3)]),(0,[(1,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(12,[]),(11,[(1,0,1),(1,1,2),(2,3,0)]),(11,[(1,0,1),(0,1,3),(0,2,3)]),(17,[(2,1,0),(0,4,3)]),(17,[(0,1,3),(2,2,0)]),(11,[(1,0,1),(0,1,3),(2,3,0)]),(11,[(1,0,1),(1,1,3),(0,2,3)]),(11,[(1,0,1),(1,1,3),(0,2,5)]),(11,[(1,0,1),(1,1,3),(2,2,0)]),(17,[(2,2,0)]),(17,[(0,1,2),(2,3,0)]),(17,[(2,2,0),(0,4,3)]),(11,[(1,0,1),(0,2,3),(2,5,0)]),(11,[(1,0,1),(1,2,3),(2,1,0)]),(17,[(1,2,3),(2,1,0)]),(11,[(1,0,1),(1,2,3),(2,2,0)]),(17,[(2,1,0),(2,2,0)]),(3,[(1,0,2),(2,3,0)]),(3,[(0,2,3)]),(11,[(0,1,2),(1,1,2),(2,3,0)]),(17,[(0,1,2),(1,1,2),(2,3,0)]),(11,[(0,1,2),(0,2,3),(2,3,0)]),(17,[(0,1,2),(0,2,3),(2,3,0)]),(11,[(0,1,2),(2,2,0),(2,3,0)]),(17,[(0,1,2),(2,2,0),(2,3,0)]),(11,[(0,1,2),(2,3,0),(1,5,4)]),(17,[(0,1,2),(2,3,0),(1,5,4)]),(11,[(0,1,2),(2,3,0),(1,5,2)]),(17,[(0,1,2),(2,3,0),(1,5,2)]),(3,[(1,2,3)]),(11,[(1,1,2),(0,2,3),(2,3,0)]),(17,[(1,1,2),(0,2,3),(2,3,0)]),(11,[(1,1,2),(0,4,3),(2,3,0)]),(17,[(1,1,2),(0,4,3),(2,3,0)]),(11,[(1,1,2),(2,1,0),(2,3,0)]),(17,[(1,1,2),(2,1,0),(2,3,0)]),(11,[(1,1,2),(2,2,0),(2,3,0)]),(17,[(1,1,2),(2,2,0),(2,3,0)]),(11,[(1,1,2),(2,4,0),(2,3,0)]),(17,[(1,1,2),(2,4,0),(2,3,0)]),(11,[(1,1,2),(2,3,0),(1,5,2)]),(17,[(1,1,2),(2,3,0),(1,5,2)]),(11,[(1,1,2),(2,3,0),(1,5,4)]),(17,[(1,1,2),(2,3,0),(1,5,4)]),(11,[(0,1,3),(1,4,2),(2,3,0)]),(17,[(0,1,3),(1,4,2),(2,3,0)]),(11,[(0,1,3),(2,2,0),(0,5,3)]),(17,[(0,1,3),(2,2,0),(0,5,3)]),(11,[(0,1,3),(2,2,0),(2,3,0)]),(17,[(0,1,3),(2,2,0),(2,3,0)]),(11,[(1,1,3),(0,2,3),(2,1,0)]),(17,[(1,1,3),(0,2,3),(2,1,0)]),(11,[(1,1,3),(0,2,3),(2,5,0)]),(17,[(1,1,3),(0,2,3),(2,5,0)]),(11,[(1,1,3),(0,2,4),(2,1,0)]),(17,[(1,1,3),(0,2,4),(2,1,0)]),(11,[(1,1,3),(2,1,0),(2,2,0)]),(17,[(1,1,3),(2,1,0),(2,2,0)]),(11,[(2,1,0),(2,2,0)]),(11,[(0,2,3),(1,1,4),(2,3,0)]),(17,[(0,2,3),(1,1,4),(2,3,0)]),(11,[(0,2,3),(2,1,0),(2,3,0)]),(11,[(0,2,3),(2,4,0),(2,3,0)]),(11,[(0,2,3),(2,2,0),(2,3,0)]),(11,[(0,2,3),(0,1,4),(2,3,0)]),(11,[(0,2,3),(2,1,0),(0,5,3)]),(11,[(0,2,3),(2,1,0)]),(11,[(0,2,3),(2,1,0),(2,4,0)]),(17,[(0,2,3),(2,1,0),(2,4,0)]),(17,[(0,2,3),(2,4,0),(2,3,0)]),(11,[(1,2,3),(2,1,0),(0,5,4)]),(11,[(1,2,3),(2,1,0),(2,2,0)]),(17,[(1,2,3),(2,1,0),(2,2,0)]),(11,[(2,1,0),(0,4,2),(2,3,0)]),(11,[(2,1,0),(0,4,3),(2,3,0)]),(11,[(2,1,0),(0,4,3),(2,2,0)]),(11,[(2,1,0),(2,3,0),(1,5,1)]),(17,[(2,1,0),(2,3,0),(1,5,1)]),(17,[(2,1,0),(0,4,2),(2,3,0)]),(11,[(2,1,0),(0,4,3),(1,5,2)]),(17,[(2,1,0),(0,4,3),(1,5,2)]),(11,[(2,2,0),(1,4,1),(2,3,0)]),(11,[(2,2,0),(2,3,0),(1,5,2)]),(17,[(2,2,0),(2,3,0),(1,5,2)]),(11,[(2,2,0),(0,4,1),(2,3,0)]),(17,[(2,2,0),(0,4,1),(2,3,0)]),(11,[(2,2,0),(2,3,0),(1,5,1)]),(17,[(2,2,0),(2,3,0),(1,5,1)]),(11,[(2,2,0),(2,3,0),(1,5,4)]),(11,[(2,3,0),(1,4,1),(0,5,2)]),(11,[(2,3,0),(1,4,2),(0,1,5)]),(17,[(2,3,0),(1,4,2),(0,1,5)]),(11,[(2,3,0),(1,4,2),(1,1,5)]),(17,[(2,3,0),(1,4,2),(1,1,5)]),(11,[(2,3,0),(1,4,2),(2,5,0)]),(17,[(2,3,0),(1,4,2),(2,5,0)]),(11,[(1,0,1)]),(11,[(1,0,1),(1,1,2)]),(17,[(0,1,3)]),(17,[(2,1,0)]),(11,[(1,1,2),(1,1,3)]),(17,[(1,1,2),(1,1,3)]),(11,[(1,1,2),(0,2,3)]),(17,[(1,1,2),(0,2,3)]),(11,[(1,1,2),(0,4,3)]),(17,[(1,1,2),(0,4,3)]),(11,[(1,1,2),(2,1,0)]),(17,[(1,1,2),(2,1,0)]),(17,[(1,1,2),(2,3,0)]),(11,[(0,1,3),(2,2,0)]),(17,[(1,1,3),(2,1,0)]),(11,[(1,1,3),(2,2,0)]),(17,[(1,1,3),(2,2,0)]),(17,[(0,2,3)]),(11,[(0,2,3),(1,1,4)]),(17,[(0,2,3),(1,1,4)]),(17,[(0,2,3),(2,4,0)]),(11,[(1,2,3),(2,1,0)]),(11,[(2,1,0),(0,4,2)]),(17,[(2,1,0),(0,4,2)]),(11,[(0,1,2)]),(17,[(0,1,2)]),(11,[(1,1,2)]),(17,[(1,1,2)]),(11,[(0,1,3)]),(11,[(0,2,3)]),(11,[(2,3,0)]),(17,[(2,3,0)])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[],[0]],[1,2,3,4,5,6,9,10,11,12,13,15,16,20,21,22,23,24,25,26,27],[0,8,17,18,19,28,29,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,512,1024,2048,4096,8192,32768,65536,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728]
def s12_QM : List Nat := [1,256,131072,262144,524288,268435456,536870912,2147483648]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 392 255 21 8 256 (ofL [72340172838076673,4521260802379792,1103823438081]) (ofL [1152921504606846975,1152921504606846975,281474976710655]) s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[2,44,80,35,14,4,33,3,20,17,89,128,31,79,195,10],[200,9,30,32,132,24,208,23,159,15,25,53,201,126,131,28],[215,34,158,194,62,19,26,55,22,64,100,18,27,38,11,83],[101,127,138,37,36,72,21,77,90,48,202,39,176,282,119,16],[47,67,54,112,45,121,191,29,49,92,43,8,68,145,148,94],[108,161,46,51,198,235,293,42,163,190,160,264,186,60,1,69],[113,125,234,40,322,87,135,137,209,280,105,253,136,249,93,221],[255,330,41,70,106,82,118,147,363,124,329,403,88,171,394,408],[130,188,409,410,56,273,392,399,59,461,232,274,393,397,402,404],[454,462,65,549,567,81,185,267,395,401,412,427,429,436,437,438],[460,464,484,490,535,542,580,78,102,107,152,325,5,6,396,398],[400,405,406,52,421,426,441,449,453,465,478,497,500,517,518,519],[523,531,548,571,578,172,174,233,240,326,407,50,418,423,57,430],[432,433,435,440,446,448,450,456,459,493,501,503,506,520,521,533],[534,74,541,543,566,572,579,583,589,606,411,420,434,439,442,444],[451,457,463,467,471,483,487,496,499,505,515,516,524,529,532,536],[537,545,547,551,565,570,574,588,603,618,7,419,424,425,428,443],[445,447,458,479,480,481,485,486,491,495,502,508,512,513,527,538],[544,546,554,559,563,575,585,590,593,598,601,619,129,146,278,381],[413,414,431,452,468,470,475,492,498,504,63,510,66,514,71,522],[525,528,539,550,560,564,569,573,581,582,584,595,597,602,607,609],[610,611,612,613,616,634,637,661,663,666,679,687,702,738,741,807],[863,1150,134,141,183,246,251,372,375,389,416,455,466,472,473,477],[482,488,489,507,509,511,526,540,552,557,558,561,562,576,577,586],[587,596,599,604,605,608,617,620,623,624,635,84,641,642,646,96],[659,667,668,670,671,672,690,691,692,697,701,703,709,710,729,736],[739,740,743,744,745,746,759,770,775,780,781,782,788,837,838,862],[866,867,873,874,879,990,1079,1147,1229,1237,1681,243,256,260,338,340],[377,415,417,422,469,474,476,494,530,553,568,592,600,614,615,621],[622,625,626,628,630,631,632,636,638,640,895,660,662,669,680,685],[688,693,695,696,698,704,705,708,712,713,730,731,737,748,753,760],[761,762,763,764,765,777,783,784,786,791,796,799,801,806,809,811],[822,833,853,868,869,871,876,877]]
def s12_d_2 : List (List Nat) := decSt W_tab 313 [0x5857]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelNA s12_T 2 s12_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_2 : 1 = s12_d_2.length := by decide +kernel
def s12_d_3 : List (List Nat) := decSt W_tab 313 [0x167193,0x3557c,0x137a4d,0x6bb7cf,0x355fc,0x749da8,0x35cd3,0x5f71,0x74a149,0x74a8a9,0x74ac46,0x5f6d,0x168fed,0xd86e0,0x12a7,0xd8743,0x3ffb010f,0x494c9e,0x26f0a1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelNA s12_T 3 s12_d_3 := levelStepA_fast (nl := 1) (nx := s12_x_2) (decHints s12_P 11 [0x85863d8888000ce5de5d]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 19 = s12_d_3.length := by decide +kernel
def s12_d_4_0 : List (List Nat) := decSt W_tab 313 [0x15f0b606,0x59e1c7d,0x3ca3002,0x2a0b3bed,0x3ac549a,0x15fc59ac,0x3a96447,0x283a6b67,0x420e7bd,0x9411e958,0x1daa399,0x15fc572c,0x15fc589b,0x1da4302,0x10898b0d,0x15fc53d4,0x3b5571d,0x108e0bf0,0x3bb46e2,0x5898810,0x17d03d95,0x758e4f3,0x4137384,0x839ecfa7,0x1dabc0d,0x1dae466,0x2bf2ab00,0x3cbb899,0x2beb4654,0x3c5e38e5,0x6ba1dbe,0x5923964,0xdd757,0x3ac6bd6,0x45b3ae0,0x3b55b3c,0x35cd5,0x58a04c6,0x5e47b1b,0x3c754dc,0x268d4a77,0x1092d15f,0x214295,0x45010,0x3a96f51,0xdbda4,0x10b07b4a,0x3b5a41a,0x10ec370d,0x10755ace,0x3b553db,0x108a1a06,0x3b58aa2,0x109d3e7c,0x3d1a9b7,0x3b58af9,0x109d3e78,0x15fc6374,0x5893ef8,0x109d0c50,0x45b3ad1,0x3b548e5,0x45b3b5d,0x413701c,0x107539cb,0x109d076c,0x8e94b14f,0x58db5fb,0x17d4a4f7,0x3c62aee5,0x1102091,0x3b9d476,0x15fc538f,0x1207a4,0x35cc6,0x15f7e88c,0x8ea22588,0x4b9bcb8,0x41c6849,0x749b2c,0x1ff5f0c,0x16053aa1,0x1202c0,0x1074fa37,0x3a9add7,0x1e086,0xd86a9,0x3acc20d,0x3c45772,0x5983dd8,0x3b5588a,0x3b55856,0x108f8aa1,0x3b0e87d,0xb22ca50,0x3bb4342,0x17cbcef5,0x107c6500,0x107c256c,0x3b59919,0x10dec2d4,0x1ff540b,0x3be5cae,0x1b95e401,0x3b553a6,0x10757342,0x1089d939,0x3d92cef,0x3c5e837a,0x3c5e53cb,0x10759b9b,0x97c8adf8,0x4241877,0x97f87cc2,0x15f0b25b,0x73273ec7,0x161d2952,0x5476245,0x3a9517e,0x1ffc586ca,0x3a96218,0x40c550c5,0x3b0db8d,0x3ffdc00f,0x40e7b03c,0x3bb7068,0x1803026b,0x4e9945e9,0x57d02d9d,0x16606ab6,0x55e8dd1b,0x15f083e5,0x4988b45,0x5ed5722,0x4196aa7,0x8ae9efaa,0x3bb98bc,0x1834511f,0x4988b4b,0x3bb3d7e,0x17c4c251,0xfc4f2731,0x2c1376fb,0x609be45,0x435d1ca,0xada40975,0x20f29a,0x3ca304b,0x3b6c76b,0x17d4a53e,0x17d4bfc1,0x55facaf1,0x55ebd0b5,0x3ee109a,0x55e8d5c5,0x17d4afe1,0x17c43e59,0x43a2265d,0x15f83f5b,0x1f9bffb,0x1701dd62,0x16053ae8,0x580a7a94,0x172eb620,0x55e90cca,0x14e8ba699,0x57cd365d,0x1611362e,0x2a0b50b6,0x1611412b,0x55f944ee,0x55e8ea8e,0x55f94feb,0x1605458b,0x3b6c722,0x125016d6,0x1b6c0b2b,0x15f0e102,0x16a534d7,0x16be9898,0x665bea9d,0x18166b4a,0x665bf1f3,0x18166b50,0x2a5d6b70,0x17e559b5,0x3ca361f,0x2a12b562,0x3bb57f4,0x17e51c97,0x3ac653d,0x3ca7472,0x3ca747a,0x2a0b45b5,0x3bb5812,0x59e412b,0x17e54145,0x40309bc,0x49654c89,0x3b785d6,0x3b6c7e9,0x57d3e66,0x58aadbb,0x12500bd5,0x2c79ae9,0x1e2e35b,0x3bc43e8,0x190599eb,0x3c8690ac,0x17c43739,0x8d891dfa,0x8cbde258,0x3a9625e,0x3fd184d,0x1eee270,0x3bb67e5,0x17c492af,0x17f89a40,0x3bbc5fe,0x186ba6d1,0x17c8b5be,0x8d891dff,0x8e023400,0x8cc58de6,0x8cc55bcd,0x3b0dbd3,0xb12627d,0x3ac9870,0x3bb8b5a,0x17cc0c24,0x5dcf433,0x1823f44d,0x66f6549,0x1859b685,0x3c56b5e3,0x1966caf9,0x17ca06e8,0x47a044ff2,0x4764444,0x3bb3de3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_0 : LevelNA s12_T 4 s12_d_4_0 := levelStepA_fast (nl := 19) (nx := s12_x_3) (decHints s12_P 119 [0xd2b0000c05548d0b46d865d88e5de5d0,0xc2b863d01b5563d502b072b0752b0748,0xf5d72ed78d63d5056d868d63d68d000,0xd588d99866d58d888d88d099878d774b,0x557b0a8d548d876d7790b17d63d66d76,0xd2ad548d2ad48d7b0b46d076d079898d,0xd7000c1b0b32d7b8075d848d2b048d48,0x75d5565d65da5da5]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_1 : List (List Nat) := decSt W_tab 313 [0xfc700a67,0x17ca0821,0x3cf9cbb3,0xce8a469f,0x41d36e89,0x3c57597e,0x17c53dce,0x43750bb,0x1102ae70,0x2f874730,0x109a0a1b,0x3cec0de,0x2fa058e9,0x15233848b,0x1b75258d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_1 : LevelNA s12_T 4 s12_d_4_1 := levelStepA_fast (nl := 19) (nx := s12_x_3) (decHints s12_P 3 [0xb5db5d0]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4 : List (List Nat) := (s12_d_4_0 ++ s12_d_4_1)
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := (LevelNA_append s12_l_4_0 s12_l_4_1)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 255 = s12_d_4.length := by decide +kernel
def s12_d_5_0 : List (List Nat) := decSt W_tab 313 [0x47da6a46f,0x48feda440,0x6b619128a,0x1d0ee7d913,0x14cfd8b64a0,0x47db295c6,0x47db2a6af,0x48ff995ab,0x6c4b325e9,0x6c4c7d2ca,0x1d1d8204e6,0x1ad2ff52b6,0x15f050d8,0x6b618e7bf,0x48feda431,0x1d0ee7c6bc,0x6f271b75a,0x47a3032f7,0x27a484d0a,0x47da70917,0x48fedc864,0x6b69423f2,0x1d0f140917,0x47dab8526,0x48ff24473,0x6bc0fd249,0x1d148fb76e,0x47a04a93b,0x4e05dde89,0x24397371c,0x47a03b856,0x243e667f9,0x48feda48a,0x49021f601,0x1d0ee8338d,0x1d4edfce0c,0x47db295c3,0x47db2a6ad,0x48ff995a9,0x6c4b3223e,0x6c4c7d058,0x1d1d820274,0x488fab54f,0x488cb2aea,0x47db2ba23,0x47db295cc,0x488cadf23,0x47db378ed,0x4e23027b5,0x4e23d9bda,0x4e23027a6,0x81a23a7aac,0x47db310ed,0x4a4148c05,0x47db2ae21,0x47db2acf0,0x488bc0374,0x48e25af5e,0x48e25c661,0x4889e1db1,0x47db2e00a,0x4889e50fa,0x47db29bc7,0x47db2acbd,0x488ba73a5,0x6c4cf2a03,0x4889e1da8,0x141eac3f73,0x35b2792560,0x6c4c7c2e4,0x6c4b78d33,0x488bbefec,0x1443225497,0x47db3122b,0x4889e831b,0x315d4e928b,0x312f6d3fd7,0x312f44e36f,0x315cf6636f,0x312d74004e,0x312d70fd01,0x4889e0a61,0x47e1e373b,0x490296bad,0x7484b8df6,0x1d57fead58,0x6dab8436,0x4c31f55b2,0x4af5e8f0,0x3a95106,0x47a03e1e5,0x1da7523,0x4c32fc12f,0x50c729f91,0x420e410,0x5bbabd394a,0xb54d7f1f1c,0x940d6ad3,0x4b12c0632,0x4abb4cf0a,0x548dfba3d,0x4abb056a4,0x4ab5824b2,0x4e5d4f13c,0x3effef76d2,0x48e4219f4,0x48e19bd8c,0x4ab5823ec,0x47dcefca4,0x6e76cda47,0x47dcf02c1,0x6e77158cc,0x47dab2260,0x4ab5ca260,0x6e77158be,0x553a74a93,0x5537ef1d8,0x47a03a738,0x4ab582457,0x4ab5823e3,0x3e941ddd96,0x6e781c43b,0x6ca3a76a3,0x1d2309854f,0x3b9c831,0x48e25b2de,0x15fc461c,0x1ae171a85c,0x3a950b7,0x141e94692c,0x1ae18213d9,0x15fc5380,0x47db320d7,0x4889e91c7,0x47e77ec64,0x47da6a472,0x579e0d834,0x430e19b356,0x47db2997d,0x6c4b2d18c,0x47db2ab83,0x6c4ba4b01,0x3b55715,0x47db2aa3d,0x5893d7b,0x47db2abac,0x488a2987a,0x6c4b74ed8,0x3adcf30,0x488a2889d,0x1424130500,0x48ff9993a,0x1d1d865ebd,0x6c4b2fd90,0x141e9a8765,0x47a03a118,0x1da3456,0x141e945e2b,0x488b2f7be,0x14382aee21,0x47db2a6e5,0x47e10c302,0x48ff995db,0x49057c31c,0x4136fd7,0x6c4b32722,0x6c4c814d0,0x6c4b31fcc,0x737d87445,0x1d1d823f96,0x1d90a7940f,0x839a5122,0x4a4149d1d,0x3cbbea5,0x4a4148bf6,0x2beb1f34,0x3ad4d53,0x6b6271ab4,0x47db2959d,0x47db2a69b,0x48ff99597,0x6c4b2f3c8,0x6c4c7ba56,0x1d1d81ec72,0x35a76e6e7e,0x4a40b8dbd,0x35a77a52e8,0x35b9c141e4,0x49c434ab33,0x3ad5bff,0x6b631918b,0x58939e0,0x10b07dbc,0x488c6ab40,0x5488a8ead,0x47db2b6b8,0x47db2ae2c,0x488c67b84,0x3b9d6e8,0x3ac549b,0x3ac9e98,0x5897d0f,0x3ad5c13,0x3c754d4,0x59b3b3a,0x3b55afc,0x3b55ac8,0x10928803,0x313a64eac0,0x312f50f60c,0x312f50d54c,0x313a64a2a4,0x2847bea8,0x3f28cba,0x312d73fcae,0x312d711b56,0x312d7ceede,0x3b5429d,0x47db2c666,0x47db2f740,0x48ff9c672,0x6c4ee9989,0x6c52a5413,0x1d1dbda835,0x10cccc6b,0x3b5733f,0x488d9d827,0x10b06b65,0x3b542e3,0x4889e991a,0x10752c58,0x488d9e324,0x3b5733b,0x48915ce96,0x3b5a415,0x1467c0bdd7,0x10b07666,0x14b1039c39,0x10ec30f0,0x488cb273f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_0 : LevelNA s12_T 5 s12_d_5_0 := levelStepA_fast (nl := 255) (nx := s12_x_4) (decHints s12_P 671 [0xb55e5d05563d1b471de5d4b553b79454,0x5579da0b19bb5571d71de5d8846d30dc,0xbf9882b091b09068d8e0d8090098b4b5,0xb0092a87a5840d56d090b2a78dd956d1,0x99a54619dbdb0009f5d0098490a9f5d5,0x53b4905517d588d5560d35559a59a44,0x59a59a531d55b49355566d366d01b9a0,0xa4d00b3d0817d0e9a59a3b9a388d9a35,0x60ddb0f2d059a60d1922d0b0d19f2d03,0xd11d01a901b108ab60f5d8b79822d04b,0xb0d1b360d9a58d9989a9a51a02d0abc0,0xa35d0f2d5b0ea63d554b5dab0d019b0d,0x35d02ed2ed6b1e0fb2ed76dd981d56de,0xad5598d898d022d5b0022d78d00db005,0x9019db011909a8d63d80e63d463d5792,0xd3ada5dfbab0940d75d02d508beb5090,0x1d0840d76da5d3b9b09c0d86b35d7ab5,0x27d2b8a5d3b75d11d80f02d19a902d01,0xf5bcb1950dcb48d24f50dcb48d22d51b,0x90f9a3b2dfb1e9a4662ad2aa8d4bda80,0xd010b99f3e9afb9a9a4494979799ab0d,0xa1583cd51ae0d84ad77b178b8d8b8db8,0x1a3ed79794adb9fb9f713a783a654ad1,0xb4b54b55004adc8d83cd7979fb54b9b5,0xb51a71d5adbb713a73a0b3a6fac8d793,0x2d5ed0988c5d5504ed5b2d531d55ad19,0x806ed76ad76ad06d37dc5dd8d093ad0a,0xb17a2d1b3ad47d03adfa05ed000ab3b7,0xf7bb713a73a57ad791547d1a81d7ad79,0xac5d71dc5d32d5ad31d8ad80fa706da0,0x79f1d37d9ad06d0fa06d37d0b7ad79f,0xa90a2df5d998ad56b09ad5f1d5f1da0f,0x4b7aad7a4d7a4d3b7804cd7b3d76b88,0xf1d57d06b000e0d9be0d57d77a2d3b78,0x53d5b55059a67d5b2d794954b5796555,0xc0d5bad5577d5cd077da2d031da2d000,0x55e8d6cd0e8db0d09ab0d0008c0d5490,0x31d67db2d50531d5550d549050d57ed,0x9a9a05cd9a059a4edb2d55531d31d6cd,0x9a8bad0e9ab2d531d3b77d0e31db2d5,0xb3d]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_1 : List (List Nat) := decSt W_tab 313 [0x488c6aed7,0x54893c51a,0x488c6ab31,0x488c663e7,0x488f63971,0x1450414f9f,0x5489802d2,0x5488a8e9e,0xfec6c25fe4,0x48e25d029,0x48e25af69,0x488c66321,0x6c4db197c,0x47db2b6ad,0x6c4db1f99,0x47db2b685,0x58949c3,0x47db29bd5,0x488c6692d,0x6c4db1f8b,0x47db2b704,0x5538b0470,0x47db34701,0x5538ae3b5,0x45b3acc,0x4889e5e6d,0x488c6638c,0x3b542c8,0x488c66318,0x144fe92563,0x6c4db2a88,0x58949bf,0x41c6a6c,0x6ca2e923a,0x58dae97,0x17d4aea3,0x14cb7c030,0x3b9c832,0x11fb60,0x3b9c491,0x15fc4880,0x41c756d,0x35cc1,0x3a96f11,0x15f06f17,0x3b54294,0x2feeb,0x1074b6f8,0x15fc537d,0x11fb5c,0x3acdf65,0x47db340a1,0x47db2964f,0x4896f4f31,0x3ac5449,0x430e19afb6,0x430e16ce5e,0x47da6b606,0x6c4b2d2c5,0x6b61b252c,0x47db2a693,0x48ff9958f,0x6c4c7b08e,0x1d1d81e2aa,0x47dae2f7b,0x6c4ba4c3a,0x536438e91,0x47db2a6a0,0x3ac603d,0x3b5584e,0x5893eb4,0x3b0e875,0x47dae3b9d,0x584cedb,0x3b548a5,0x3b54871,0x488a58866,0x107c1ba4,0x48ff0a731,0x3bb46d6,0x1d129671bc,0x17d02ee9,0x47da6c233,0x6b63d6d66,0x47a28b710,0x3a96f08,0x47a28b705,0x1ff4a43,0x47dbb8db2,0x3ac5b59,0x48ff09d80,0x3bb3d25,0x6cfaa4575,0x5924314,0x1d128a9853,0x17c45580,0x6c4b30eae,0x6c4b2cf1a,0x47db2a695,0x6c4c7b300,0x1d1d81e51c,0x141e9a9883,0x48955e5ac,0x27ce6c44c85,0x4889e584d,0x1074eb8b,0x141e9a58ef,0x488f1bd25,0x1074abf7,0x488b2f413,0x3b5536a,0x143826720e,0x10898fdd,0x47db2a6d8,0x4b47ea76e,0x47db2ec3f,0x48ff995ad,0x48ff9ec59,0x3b59914,0x6c4c804eb,0x49c434bc51,0x6c4c7c073,0x6c51cdfda,0x1d1d820758,0x49d67bab4d,0x1d1debffa4,0x10debcb7,0x1d1d81eee4,0x423f15d,0x50ff21364,0x97c8a6a2,0x74bf3621e,0x47e2145bb,0x47ef6f97c,0x4906834b7,0x74c084876,0x851510f6f,0x1da4c27a92,0x255db327e,0x47a124611,0x47a421bfd,0x255b1b19c,0x2902e3f28,0x1ad2fc5554,0x15f050d5,0x6b618ea31,0x48feda429,0x1d0ee7bcf4,0x6eec9ea88,0x47a2d3595,0x276a08038,0x47da7056c,0x48fedc5f2,0x6b68fa7df,0x1d0f110bb5,0x47dab817b,0x48ff24201,0x6bc0b5636,0x1d148cba0c,0x2439439ba,0x47a03b4ab,0x243e1ebe6,0x47da7b43d,0x6b7656568,0x1d0fc169f5,0x53d9336d2,0x3188d7dcd6,0x3188d6faa7,0x3188d3fd47,0x312f44e3a4,0x5d372efad,0x5d36ff24d,0x47da6a4b0,0x312d73fab6,0x53da09297,0x4d7462f4c,0x4d735bdc4,0x48e19bdc1,0x5df15abaf5,0x5ddd3febad,0x5df16b2672,0x53d94043a,0x53dd960dd,0x53d93220b,0x53d9024ab,0x47da6a4b1,0xf15e3a27c1,0x4d738b774,0x47da6a476,0x7439b24297,0x4d738bd91,0x47dab22fb,0x7439b6c11c,0x4d73a3c38,0x47dab2295,0x7439b6c10e,0x47a035835,0x74360ef6ae,0x47f53a85a,0x61ab80cc2,0x7439c72c8b,0x5de0e333dd,0x6b618bcf4,0x5de0eaad52,0x6bb976d91,0x5de2be8781,0x5df32ea15e,0x47da7b7e8,0x5de0e38973,0x6b769e17b,0x47dd45c13,0x4e289cf58,0x532f56964,0x4c71f4f41,0x4eb5533d7,0x47a03674a,0x8ccaf2db85,0x5d543d8c2,0x47a03674b,0x4a4356f2b,0x4b1309ab9,0x47dd39123,0x47dd37c96,0x47dc489c3,0x4b0f1bcea,0x5d7746a4e,0x4b112e83c,0x4b130824b,0x4b13085f2,0x4b0d3d7f5,0x4eb50a48b,0x45b9a94d30,0x405fba4,0x73273771,0x4bbdbd023,0x48e469260,0x48e469607,0x48e19bda0,0x4b0d3d727,0x47dd383ac]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_1 : LevelNA s12_T 5 s12_d_5_1 := levelStepA_fast (nl := 255) (nx := s12_x_4) (decHints s12_P 769 [0xd9a9ed22d0b0dcadb0df2d87cd0a4d00,0xd60d6beaf2d0f8deb7968d059adad60,0x1f8da2d0090a91a2d7cd016622d0cadb,0xdc0deadb0f18cda2dead79a2d008ed0b,0xb2d0d8d31d9edfa79157a02d8cd40d09,0x8d60d9a34f58d86d31dc5d32d86d999a,0xd37d9b40d09a1b9ab0f99e0dbbe0d9ad,0xfad9cdb0d0b0dfadb0d09d9ab0d37db0,0xb779cd31d31d5b31d67d5dad794b54b5,0x3d55516d51aaed88aed07758d0e4b77f,0xdb5b55059a96d5a30c0587d2e50bd86,0xed7997d3e081d76d81d0acd7981df8d0,0x581d55bcd75b00bacd744f7f2d0019d2,0x6ed7c9f7c0f01e7ea775bcd6b05535d5,0x774bb0d777ccd2b02b44f799994cd58d,0xbc0f60d3b60d87d9a864f32d54f804b7,0xf00e0f22d09922dcad00b0d3bbcd8991,0xbe0f529d5f1d74f1b0099d0f1e022de9,0xd63d67d516d5794b564f03e554f56b00,0x3b77b17fa6b3ad30c29d5d9f63d00b96,0xdbed81d0bed6b0001090e0d1bcb090ab,0xd70ea2d97d1100171b1acb546d73a7b0,0x1a2bcedf1d18cd40d0888ced31d10bac,0xb90a9cedeed71bded79177d7a81d01b1,0xfedeb1aa9c0d94f7adbcddedecd3afed,0xdcd75d009da4f02d0a902d84f02d009d,0xed5bb0a5d5a4f55a7db7d003beed081d,0x7d30d81d81d0ecd6b050fd81db5dcb5f,0xed09aa0f65db0db0d70b94f7981df0f2,0x49b907d50d50d1fd54f8ad1bdf9f76be,0xd9f32d0bdfa5ad31d31dca64f5adfed5,0xcd89987d32d9a71d9a87d31df9fa2d79,0xd9a32dcbded790e31d32d32d3b9ab0de,0xd48dfcd9bb9001e54b53b94f799a9a71,0xdf1d050050da4f49048d839d50d9adfa,0xf9f0799cd05f1d5f1dfcd51bb7d6b0fa,0x1a9ba7d79f1df1d01ff1d29d5f1d5f1d,0xa9ab0d0fdb2d0b2d9b796516d0dd50dd,0xbf0f0e9ab2d2bd2bd79eb1a49d49d799,0x93bd7a553bd3551dd583bd77377759a8,0x9a59a3bd49557949546b004b56534794,0x8f94bdf9554bd3555454981dd9a9a11f,0xb3d00a930049dbdb0a9fa01b49565d95,0x4cbdb0db00863dfb60d6b319eaf2d04,0xc0d02d011d01a90021f00bb66bb6000d,0x7b1ac0d8431d60d9a31d550dda3d95ab,0xb775db0db053d53d001090903199300d,0x3fd1bcb99eb6b0055b4f3559ab4f7734,0x80f1d031f32dc4f0081d0]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_2 : List (List Nat) := decSt W_tab 313 [0x47da6ab45,0x4b0d3de6c,0x6ece894ca,0x47dd37ed4,0x47dd37c63,0x47dab2274,0x4b0d8559b,0x6eced0bf9,0x5d570adc5,0x5d543d90b,0x47a03bfac,0x6b618760a,0x4b0d3d7f6,0x4b0d3d71e,0x45485c00b9,0x4e23d921b,0x4e23d95c2,0x4e22d243a,0x4e23028df,0x81a22e9025,0x47da6a446,0x4e2302407,0x47dab22cb,0x81a2330754,0x47de5e46f,0x48eb0b571,0x47e3d9bc6,0x47e3d9f6d,0x47da6a4b3,0x53298be35,0x76ead7493,0x4cff99318,0x1ad2d2863d,0x4bbdbabb2,0x4bbdbc2b5,0x4bbcb512d,0x4d033e00f,0x48e1e8046,0x47a0399d6,0x48e362bc2,0x47a1b4552,0x1ad2d28640,0x48e1e3c03,0x48e3626ea,0x1ad866136d,0x47f96f3a9,0x47a036d69,0x47a1b57da,0x24382547a,0x47fd5bca2,0x6bbea7300,0x47a0399cd,0x243c108b0,0x49cc6673e,0x6d8db1d9c,0x47a1b4549,0x260b1b34c,0x47da7bccc,0x6d85741f75,0x47f8246b7,0x6bb96fd15,0x49cc07b26,0x6d8d53184,0x47f02f2b1,0x6d8578af0a,0x47f96f3a0,0x914e9dbab,0x47da7be05,0x47b5ca492,0x47b1ddb90,0x47ae0a4c7,0x47da6a4b4,0x4e3a7e4c1a,0x47da74296,0x4e3a7e50d0,0x4e906886ac,0x6278652de,0x47a03f1cd,0x47a0355d8,0x4e3b0dc0d7,0x47daebc0b,0x4e3a85ca45,0x4e3a81b3ab,0x4e90688a59,0x62786568b,0x47f82a26a,0x4e3a813fb4,0x4e3a85be39,0x3adcf7f,0x4e3a81cfc5,0x4e3cd72df5,0x47f076b17,0x4e3b361b12,0x4e3a7f0352,0x4edb5573ca,0x629573f94,0x47de569df,0xf39b4403da,0xf39a8e6c01,0xf3987df22d,0x6b627e471,0x47de5691f,0x4902c6919,0x702d78dba,0x1d5ba68664,0x162f15e5,0x47de56f13,0x5bc0251,0x3e815d6,0x4c6c2a8e3,0x4e993c21,0x47de57a10,0x3bb7063,0x702ec4463,0x1d12c93f21,0x1802fc4e,0x4c1472cac,0x4c1472cb2,0x6b6615070,0xf3987e4d1f,0x312d936ae8,0x35a3d9f96e,0x4a408bd8d,0x35a409c838,0x49c0945b81,0x35a781c640,0x312d745228,0x312d741168,0x4cff9930e,0x3ef9f2a,0x57d02647,0x3ba1a0b,0x3ee1098,0x1ad2e16ce2,0x15f083df,0x430e1a0530,0x52b4930c7,0x4c146f0f2,0x4c15a5fc2,0x5965255828,0x73f281a23,0x3aca5d7,0x4196a9f,0x47e16bdc7,0x5ed5105,0x6de496666,0x52b4930cd,0x4c146f848,0x4c15a6718,0x5965255f7e,0x47da6ab81,0x6b6213ad6,0x6cde3b726,0x47a124d23,0x255ba4cd6,0x47da6d6f6,0x48fedaff0,0x6b656d999,0x1d0ef62343,0x47da72ef9,0x57dc237,0x6b618bf66,0x48feda3df,0x1d0ee7627a,0x47de9e8b5,0x4900112af,0x708578c20,0x1d26a9deca,0x255b18cee,0x255b15e78,0x47a421be5,0x2902e21d0,0x255b1af2a,0x47da6a481,0x6b619288c,0x1d0ee7ef15,0x35b7e170f4,0x11bd3c3b84a,0x35a78f2f78,0x35a77bc698,0x35a3d3fc38,0x6b6217cdc,0x35b9b5575d,0x49c428c0ac,0x35b9b9ce8c,0x49c42d37db,0x2c136fa5,0x6b6329386,0x603c381,0x42fd706,0xa6546fd1,0x11e0fd86eab,0x312f65db29,0x312f65db2f,0x283a654d,0x3ba3146,0x761e23c7d,0x3acbd12,0x435d1c2,0x609b828,0x6de496ef5,0x6b6215211,0x6daaf0405,0x47a1cc3fa,0x2628599b5,0x6cfaa3bb2,0x57dfe20,0x51ca9f151,0x4e077239c,0x4801306fb,0x3172f59e47,0x3172f59e4d,0x2847beef,0x313fd8dc66,0x317fc0eb26,0x313fbc8046,0x312ba199d6,0x313fd8dc6c,0x2847d972,0x317fc0eb2c,0x287c1e32,0x2847c992,0x2837580a,0x4c1902cf9,0x4c1902cff,0x3f28dc0,0x4d3aed068,0x5dcdcae8c,0x4d3927448,0x47a035ad1,0x4d3aed06e,0x3f2a784,0x5dcdcae92,0x4cb8ac8,0x3f297a4,0x3a95865,0x312f971786,0x31dcea5dd8,0x630a9d2eb,0x47a035a82]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_2 : LevelNA s12_T 5 s12_d_5_2 := levelStepA_fast (nl := 255) (nx := s12_x_4) (decHints s12_P 454 [0xd11dcb11d3fd101b1b4f840d0bca10d6,0xeb5fb0190bda3d4f58d3b3fb51a7a040,0x9ea7b6b993549301743a6d3321f68d09,0x3d0f2d0d9030d56d3fd5b08841f2a0bd,0x4fd8b1b0e1b4610d973d0606b32a387,0x51f0001010051f05fd02d4fd02d01609,0xa776336193ddb961f302dd73d02d19a9,0x49151a69d559d55b53554b59a59a54b7,0x50d5493550d579d379db0d09a053d53b,0x9d9a69d9a9a79799a89a59d359a4b579,0x7731e73a77c8d1a3cd513ed73a777a67,0x71f33e76bd737ea73b555bd35541f5bd,0x7a98a94dd3b55389d544555bdf986bd8,0x1a81f09496b6bd86fd3709b9881f71fb,0xb5ddf93b89df98881f49760af53d76fd,0xd69dd959d5d9899d51a6b09d0d6dd50,0x1ada8f98bdf97a10d10d557bd9a579d5,0xb0d06b0b0d53b49151a81d7a51a8bd15,0x7ea7998bbb713a7db50d5490550d5f1d,0xab71d8dd0709b978c7d71fb7facbbb80,0x8b30d8dd42d8c7dc5d498dd1ac7d091b,0xb3d940c7807b3d7fd7b3d051a6b09d0d,0x7791d80f9791d779bd01e7bb80777b3d,0xa4da4d940c7734b7a4d7642d80f9742d,0x10d791d80f97779bd377ea77bb8074b7,0x4442d73f97]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_3 : List (List Nat) := decSt W_tab 313 [0x312f97178c,0x312f6605f1,0x312d741160,0x312d91dc50,0x31dcea5dde,0x630a9d2f1,0x312d7e7370,0x3a95816,0x3adcf45,0x52c6d300e3,0x6ca2ee909,0x43b3cad7,0x43a4d09b,0x3df1db0,0x43a1d5ab,0x6b495f705b,0x4c1576260,0x4c146f0d8,0x59792ccfae,0x1ad2d27a03,0x1d22fd9378,0x6ca4f5334,0x690d5b2094,0x3ee1302,0x3ee1092,0x55ebca98,0x4c15769b6,0x4c146f82e,0x59792cd704,0x6ca3bea54,0x6b6211b0c,0x48e19c4a9,0x15f057e7,0x1ad2db6fac,0x6ca435db1,0x17d4a4e4,0x17d4a88b,0x57d8c6b,0x17c43703,0x1ad2d2afc4,0x49d4b0bd09,0x1ad3a0c562,0x52c4f32b10,0x3df1dea,0x52b0d85bc8,0x52c503968d,0x53dc5ff50,0x4bc178495,0x4bc177735,0x4bbdbabf2,0x3b9c4d8,0x43b244d4,0x3a96a78,0x43a1ea74,0x3ba9e17,0x15f0c5e6,0x43b24fd1,0x1758917c,0x4d033e005,0x3efced9,0x580a733e,0x4ce12798b,0x3bac2c5,0x4ce127991,0x3ee10bf,0x1ad31bb9d9,0x4b96c06,0x6b59d28a0c,0x57cd3657,0x48e6bf1a3,0x48e3aa07f,0x4a234a3df,0x1afb03c395,0x4ce22af3f,0x4ce123db7,0x691dbdcc55,0x1ad2d27a06,0x48e273400,0x1ad8572083,0x47f8800bf,0x1ad8572075,0x47a0c64f0,0x243736190,0x243736185,0x1aec649052,0x48e6bf1a9,0x48e3aa7d5,0x4a234ab35,0x1afb03caeb,0x48e3ae00e,0x3b9d943,0x3ca300b,0x16113011,0x4ce22b695,0x4ce12450d,0x691dbdd3ab,0x4cea34878,0x3ee1e03,0x3ee10a3,0x55f93ed1,0x48e19c4ac,0x15f057ea,0x1ad2db6d3a,0x48e273401,0x15fdc73f,0x3b6c72b,0x15fdc731,0x1ad2db8475,0x47a0c64b6,0x1e2f7f4,0x1e2f7e9,0x16053a8e,0x1ad2d283c0,0x15f061a4,0x1ad2d2852f,0x1ad382d846,0x1aec64905b,0x16053e35,0x1ad851345d,0x48e214811,0x48e3aa2fd,0x15f7db19,0x1ad85135cc,0x1baffa5cc3,0x1aec690ee0,0x758b060,0x1ad2d2c838,0x15f0a61c,0x47a0361c9,0x2438a09cd,0x47a230dd7,0x3a95f5d,0x4ce125795,0x1f9a031,0x351eb9e1e,0x1b6c03d5,0x1aec6490a0,0x1bcf1d152b,0x5ad49d3a9,0x47ea1c7c0,0x47da6a4b6,0x5ad0e0bb0,0x48024f747,0x43103cca8e,0x47eca20be,0x43103cca94,0x47eca20c4,0x43100bb8f9,0x47dc87189,0x430e19c468,0x430e378f58,0x47da6ab4b,0x47db41aa0,0x430e242678,0x47df8db9f,0x47da6a3e1,0x4de855757,0x71a9a0db5,0x4a2392253,0x6de4dd8b1,0x4a234a3d6,0x3367b64db1,0x4900e833b,0x1d371879f6,0x59e71d21b,0x52b4c21f1,0x47da6a42c,0xdb056b07f7,0x47da6a415,0x47dab229a,0x5968be3482,0x6d85741f6b,0x5297842de,0x48a797b0c,0x6c68e316a,0x6d8578a2d0,0x5aee67580,0x48a796f00,0x47f8800b6,0x902a2db91,0x48ff2271b,0x1d146bd6d6,0x55ace9291,0x24e67ee0e,0x17e23afc03a,0x47a04204b,0x243735684,0x48fee0314,0x1d0f5bca47,0x7f0726308,0x47df8e2f5,0x47da6ab37,0x4de855ead,0x71a9a150b,0x4a2421a79,0x6de56d0d7,0x4a234ab2c,0x3367bf45d7,0x4900e8341,0x1d3718814c,0x6df4a756d,0x68fb4bb22,0x47dc7c662,0x47dc7836c,0x4a286d82a,0x6de9b8e88,0x47dc78330,0x6de495c9e,0x47dc7894d,0x3ca3617,0x47dc7893f,0x59e1c7d,0x47dc783cb,0x47dc7832d,0x6de495f10,0x4a234a958,0x4a234a8ba,0x3ca3002,0x4a234a8af,0x2a0b3bed,0x47dc7943c,0x48ff0b84a,0x3bb57ef,0x6de5e442f,0x1d12ab594d,0x17e5167a,0x6b77d57ce,0x59e71d221,0x52b4c2947,0x52b492be7,0x47da6ab82,0xdb056b0f4d,0x47da6ab6b,0x4c1a0a997,0x47db41ac0,0x4c1546772,0x5968c72ca8,0x59651f6248,0x597b00bd6d,0x3ac5645]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_3 : LevelNA s12_T 5 s12_d_5_3 := levelStepA_fast (nl := 255) (nx := s12_x_4) (decHints s12_P 653 [0x19f9a1f10d10df4f1b091bfb7a1f773a,0xfabd32e57aabd73df4f19d900042df4f,0xd5b40cb0d000d61f00eac0d54905521,0xfb1e7bbd7ad7d85bf95bd7a50d549355,0xd097a7a71f9bd9fd37fb79dd4b78fd07,0x73f9779910d79dd492b8fdadd67a0b8f,0xb4d05add455878add410d8d7d10d9fd7,0xbd4bd16d1b35a9d45542a5556beb57a5,0x2d0b3d863d63db6db6d22d099ea00ea9,0x1f5b1f75b077f2d760dea22d61feaeaf,0xd5535b6d55bdd79937b0d77b1f550552,0x99bd60d9babd9a805f807ea7fd7b77bd,0xb53554b59a51af505596d63d558b1f59,0x374b7993b55afd31e541fafd77377755,0x815f01e7afd8b22c89dc22c31e7b22c7,0xd22d6ad55025f4596d563d5afd15f10d,0xb99eaea63d522d72edf2d3b060df2d60,0x7d71d8c1f074b765d77bfd804b774b7f,0xd74b7745f074b7779999c1f5bfd99dbd,0xd91d5845f998bbbbd9bd8cfd374b779d,0x9d2b77acdbfd60dcddf9780f92e7f991,0xcdadd91d91dc6d01e7cbd77807cdd771,0x737a9d777b0dcfd60da9dc6d8f9745fb,0xd410d25f1b35f63dc6d0bf977bbdd2af,0x6de1f3fd55cb057935d5cb535d2af7cd,0xf2dcb50cdd45554d95597d4fb2ede1f7,0x6dc6d8d90555d90dddddd55bfd055cb5,0xdd0b4d00eb4d2a559bd355b6d55b4d5b,0x29d5a8d555db55cfd355522db4d0b4d9,0x40c019db010965b9d79b9d2ad4052af4,0x5df1f06ddbd3ad09cbdbed65d09d30cc,0x964190909044dd9a4f1f9a50ddbdb0dc,0xd3afa840db910d7abc0d02d71911dcaa,0x9d7db497855ffaf98edd492b7adfd7ed,0xebd1a8a949c0d02fbfd8ebd00ba9b97c,0xd49b9c1fefd7efd0c9d71d55f8fbd71b,0xd65d30de7d99d7d65f75fd7d3a35f5eb,0xf90af097aefd30d02f71dfdd71d85f71,0x9ffda90cdca66f97a10d840d710d7ca7,0x91d71fb73a490cda9a]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_4 : List (List Nat) := decSt W_tab 313 [0x4ce5749,0x4cfd5f8,0x3a958e4,0x47da6ab8a,0x47db41adf,0x3ac55c1,0x1204a26adfb,0x3a95894,0x6b6213247,0x4d1bd0431,0x5993976f,0x88566cb348,0x47a0c5d58,0x6b62113b6,0x47a0c4d7b,0x24e64b86e,0x47dbb989c,0x48fedab08,0x6cfb79d8f,0x1d0ef0239b,0x47ebb38d7,0x7a763d1f5,0x6c68e5134,0x4d1bd0f2e,0x5993a26c,0x88567a229d,0x536438fbd,0x48a797c45,0x6c68e32a3,0x4a5fa9c,0x47db41a4d,0x6c68e2530,0x48a796eda,0x3b6c722,0x48a796ecf,0x1250020d,0x48ff0a86a,0x3bb480f,0x6c6edcefe,0x7259eead6,0x1d1297f06d,0x17d1ad9a,0x6b621534a,0x47e2bab7a,0x718c62ea2,0x47dfa56a9,0x6b621100b,0x1d0ef0260d,0x47ab83be2,0x47b166969,0x3209b345d,0x3aa12d6,0x1388c7316,0x24e6802d7,0x4dcb1784c,0x51ca9f89f,0x7aea5611f7,0x4e0594516,0x24e67bf98,0x47afe7e61,0x4e059451e,0x1e2ece8,0x4939577dc,0x24e811f91,0x2ad758086,0x21871992cf,0x48fedcad6,0x6b6226663,0x6b622679c,0x6b68233a6,0x6b647e6af,0x1ffd64b630a,0x1d0f170679,0x49d66fc0c6,0x1d0ef02fd5,0xac17b814aa,0xac17b82466,0x47dbb8da7,0x6b62e86b6,0x47dbb93c4,0x48feda630,0x6cfb1b177,0x1d0eea3783,0x47a036401,0x2437f4244,0x48feda3be,0x6b61864ec,0x6b6b68fa1,0x1d0ee73a21,0xac1673acbc,0x572943851,0x47da6b55e,0xd8c95662b4,0xac15e43cba,0x3a96195,0x47a18456a,0x1eed8a8,0x47da6ff57,0x48ff09d75,0x3bb3d1a,0x6b6883832,0x6cfaa3802,0x1d128a8ae0,0x17c4480d,0x47da6a401,0x48feda3d8,0x6b6188c0c,0x1d0ee759eb,0x47da71a30,0x57dad6e,0x47da6a3d2,0x6d85741f66,0x6d85742055,0x223d966223e,0x6d85741fa1,0x57d3710,0x47da73413,0x47a03653a,0x24380c0f5,0x4e05dbc4d,0x2436d5bc0,0x49399ef0b,0x218c8f4b46,0x47da6a3d3,0x48feda3ed,0x49021f5e5,0x6b619311b,0x6bc1150fa,0x6b61853ce,0x1d0ee77398,0x1d4edfabd0,0x49d67437f5,0x572943bf0,0xd8c95ad01b,0x47f82149e,0x8fb653239,0x47dab2266,0x48ff22243,0x6bb971589,0x77d54326e,0x1d1465eabe,0xac1673acc1,0x572943e6e,0x5297852c3,0x47dae2ed3,0xd8c95ddc29,0x606a025a7,0x8cc0d139,0x4833c03d5,0x6bf50ba33,0xac17bf9ddb,0xac15e74037,0xac15ebb62f,0x6bf5206c3,0x47df8de1d,0x4a23c2e61,0x6de50e4bf,0x3b0db0a,0x4833bc577,0xb1258b5,0x47dae78cc,0x48ff0a392,0x3bb4337,0x6bfabb83f,0x1d12920455,0x17cbc182,0x7ab02b686,0x47dac8721,0x877b77491,0x490b5f458,0x1e03d1c66b,0x47dab2286,0x48ff2225d,0x6bb973ca9,0x1d14660a88,0x6bc24bff7,0x29c2fddc7b3,0x3ad1036,0x47e3c232d,0x612b66b,0x47dab2257,0x6d85789deb,0x6d8579c0ea,0x223d96625eb,0x6d85789e26,0x581b595,0x8868b82a91,0x47e5b87e8,0xe86debccc2,0x47f8215d7,0x8fb66b0ea,0x3adb7b7,0x6bb96f6f8,0x6bb96c882,0x1d1465de84,0x8fb56778d,0x8fb564917,0x58e003d44,0x758a55f,0xf5d83ef945,0x47dab2258,0x48ff22272,0x48ff27f23,0x6bb978121,0x5857795,0x6bb97e1b8,0x6bb97046b,0x6bc0858d4,0x1d14662435,0x22a4bd9636c,0x1d14d7789e,0x22c87ee19cd,0x1d1465e84c,0x47e944fda,0x796e34199,0x6b618c09f,0x6b6185295,0x758bea7a7,0x1d71954716,0x71c6df41e,0x243deee84,0x59c9af1ff,0x47a03ee22,0x1151be241f6,0x47a035851,0x2437101dc,0x24389f159,0x35767464d,0x47a04bdfc,0x39cdb701b,0x47b26d88f,0x2fd6bcd,0x47a0357f7,0x2437093d2,0x1d9eb35,0x47a041683,0x7aea4d2399,0x244598336,0x47a03d5ae,0xc921220914]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_4 : LevelNA s12_T 5 s12_d_5_4 := levelStepA_fast (nl := 255) (nx := s12_x_4) (decHints s12_P 458 [0x2d73fb710d791d80fb77742d80fb742d,0xaf91df42c2b0991da2deba2deba9ca64,0x173a9b3a79942d3af190940d10df42c3,0xe7d9acdd31debd50dc9d4b6bf900f77b,0xd91d252c713a7ffd3a3a77702f9a31d,0x2f010d91deed791d71f973a3a8cedfbc,0xd8f97addecdadd50bc0d7fedc6d32f73,0x12f77a00f32f8f991d94fc0d7ad91dcb,0x42d719f9710d95f71909b910d10da9d7,0xbf910defd742d22f7fbd10d10d95f42f,0xf8bdf985f3bf910d75f10f2af50d32f0,0x81d81d581d56b00981da9d4afabfdda5,0x52f0052f27d20f2cd1a20fb5d4875d2a,0x1cd01cd065d30d0ed075dc5f40d80ed0,0xbcb0562f6b79b5d513ad507dbb05a5d5,0xb71d30d72f7927dd5f3b792cdd5feb00,0xb5db004bb551a6b09d0ddb51b4541cd0,0x45b7d8c5fa7d0dcde1f51a00f19b51ad,0xfd9173dbb05fd00b72f4c0d1a1b62f55,0xd6af09ca30d5af5af0b2f008a2f1aa2,0xc9d30dc2f0c0d02d6af8c2f80ca6af3,0x30de7d05f5fcb530f5ebdbb051ed01ed,0x90d95d951ed30d02f30d0b7af87afeb0,0xd911d5516f1a11a9af511d16f71fb7a,0xa90dddd99af5252c1a151a1aaaf511d0,0x5f5f530fd932f8d901ed050591d71fb7,0x582b06fd98af7b9b51ac7d11a1a30dd9,0xdada11d572c3dd019da7bda7ad0d2dd6,0x5da355bcbbb5db5fb02a352ab4dda335,0x2a3542f1abb55db52a]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_5 : List (List Nat) := decSt W_tab 313 [0x47a039d70,0x7f62768693,0x351eb9312,0x47a04bf3d,0x47a039d78,0x7f6276905b,0x24370a00c,0x1e03670,0x243e7e6aa,0x47e74eba9,0x6412edce8,0x4b47bfab3,0x490ba6cbe,0x47a332945,0x48feda458,0x490950d95,0x3bbc5f9,0x48feda438,0x7b24e2874,0x22ec7a61e7b,0x49c0ef8bae,0x7b079db57,0x1d1331e387,0x1e0948fb21,0x27de77c30,0x1d0ee7f66b,0x243def84c,0x1d105865ca,0x1939efc9,0x1ddb97a200,0x186ba0b4,0x49c0b53eb7,0x3c868956,0x1d0ee7cf4b,0x27de72b7e,0x1d0ee8311b,0x1d753d13e8,0x16085686,0x6d3776556,0x49005a9a8,0x1d2c46753b,0x262ce71561,0x49762aa14,0x262cfbf947,0x488c37e2a,0x144c5f3e65,0x488c365ff,0x47db33a8d,0x47db3c853,0x48ffa3a99,0x6c57c9d38,0x6c629f44e,0x1d1e4babe4,0x5e5c76a18,0x1bef5b7a47a,0x4892c0a25,0x4892c0a1c,0x14cc325947,0x5899ce3,0x6ca3a8421,0x1d2309a3dd,0x48e25cdc4,0x15fc6102,0x1ae1928b92,0x3ceac55,0x144c416d5a,0x1ae192968f,0x15fc60fe,0x47db2b463,0x488c37bb0,0x6c4d8320e,0x488c36bd3,0x144c48d206,0x48ff9b420,0x1d1da741f3,0x141e9b1b56,0x144c416259,0x488c376cc,0x144c56463f,0x48ffac9a6,0x1d1efa92c9,0x4a420a8a0,0x35c1483273,0x49ddd2c5bc,0x49e95f8bc,0x2efab71ae7,0x47a07f8d1,0x26bf33f8e1,0x6ca436523,0x1d22fd973f,0x49d4b3cb8c,0x7e2f2a72,0x16f71eb1b,0x1af0214e86,0x19d80e8204a,0x24918f01c,0x1aec649419,0x16054200,0x1f28c200,0x4974647dd,0x260a47da40,0x260a34750b,0x24918e51b,0x4939e923e,0x21923ad4a1,0x4b493e5c6,0x49de2df5e9,0x49ddf3a8f2,0x4902f6dc9,0x1d5f574194,0x6491827fe2,0x539cab54fe,0x539cab5ffb,0x1addcd806d,0x1aec649482,0x4909990e0,0x1de11c28b3,0x49d2d0e771,0x4a92e5c38d,0x1033b4114c9,0x49d2d18b0c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_5 : LevelNA s12_T 5 s12_d_5_5 := levelStepA_fast (nl := 255) (nx := s12_x_4) (decHints s12_P 211 [0x790dd531db9d792a57a9fd31e52a02a0,0x9a09a82f059aa6d79bbe0dcaf9a9acaf,0xf9a9aeaf79497bdd0d49d31d7911ddaf,0x2f9a9a799aa6dd2fda972cfb190e9aea,0x6fe2f0bfdae2f4af190bd2f2bd26f9a9,0x59f1df1d0e81d59d6d885959798f0d82,0x4d54b51bf00f72c6b04b54b555f1df1d,0xd1e081d36f81d1bd6d551bfd4d70d1d,0xf846f550c099550cf72c1e0eb02ed5bf,0x8382c650c56fd6dd6d00ed6d5f0d7946,0x16d2bf83cd593ed45d0b1bfd3d30d30d,0x9263d96d63d63d590b598296d63d0b59,0x3d6bd6d582c63d63dd6d8582c97d63d5,0x2dcd66f20b2929d183cab595966f01d6,0xb86bdb882f0ed6d88eb880dd66f4ba7d,0]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5 : List (List Nat) := ((s12_d_5_0 ++ (s12_d_5_1 ++ s12_d_5_2)) ++ (s12_d_5_3 ++ (s12_d_5_4 ++ s12_d_5_5)))
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := (LevelNA_append (LevelNA_append s12_l_5_0 (LevelNA_append s12_l_5_1 s12_l_5_2)) (LevelNA_append s12_l_5_3 (LevelNA_append s12_l_5_4 s12_l_5_5)))
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1321 = s12_d_5.length := by decide +kernel
def s12_d_6_0 : List (List Nat) := decSt W_tab 313 [0x57da0beb27b,0x6b618b949,0x588830535,0x6c3e831567c,0x14cfd8b5d4a,0x6b6193ae3,0x57daf58de4e,0x6c4b2e51c,0x3c2092c87d70,0x48e19e1fb,0x1ad2d29750,0x51fc3d606238,0x47da6a44c,0x57da0bea024,0x6b618a6f2,0x47dd7ffbf,0x47a3032ef,0x57da0eae27f,0x6b644e94d,0x57da66690d6,0x6bbc097a4,0x47a037791,0x5792e3d2686,0x243972d54,0x57da0be6803,0x47da6a3e9,0x57dba502033,0x593fd307311,0x48feda3ce,0x834a3df7d8e,0x6b6186eb4,0x853e709b03e,0x238bab4f01ac,0x1d0ee74db1,0x57daf58dbdc,0x6c4b2e2aa,0x57daf858ec2,0x47db2ba1e,0x5f88ce073ed,0x4e23027a1,0x57daf58c5e9,0x5ac92203b0b,0x57daf58ce78,0x47db2adf7,0x57db4e05ec7,0x48e25af34,0x47db295ad,0x57daf58cd31,0x47db2acb0,0x57daf58cd33,0x4889e1da0,0x6c4b2d3fe,0x4a4148bf5,0x57dd212dfa4,0x8467e9c3834,0x5ac923ca21e,0x4199c47a6ec6,0x57dd212e833,0x8467ea6af0b,0x48e25c798,0x47db29960,0x488bbefe4,0x6c4d0a642,0x47db295d6,0x312dacc4be,0x312f6d3c2a,0x313fc3eeb8,0x4d399e2ba,0x3c2092d44e46,0x3c209dbfbf36,0x430e5277c6,0x57de9d586c0,0x6ff2f8d8e,0x4017f8b,0x239dc86c307,0x3e51c15,0x3a950e0,0x4c31ad72d,0x4af16a6b,0x57dd7b6dfa5,0x57dd26b028a,0x4abb052f7,0x675b184c038,0x57db4fcc5da,0x48e421647,0x57dd212d36c,0x47dcf0043,0x57dd212d3af,0x47da6a3db,0x57dd212d36e,0x4ab5823db,0x6e76cda39,0x84d41661fa2,0x48e25b2d1,0x4889e0a21,0x1ae16d29d7,0x47db295e2,0x47db32a9d,0x47e77e8b7,0x51fc3d6c330e,0x51fc4857a3fe,0x47db29581,0x57daf58b9ae,0x8467e8d47bc,0x47db29b9e,0x3ac53f8,0x57daf5d3833,0x47db2992d,0x488a28895,0x57daf5d3825,0x6c4b73ef3,0x47db295a5,0x57daf58b9ab,0x8467e8d4a2e,0x4889e0f22,0x3a950ab,0x58b093a4da0,0x4889e0a18,0x58b093a4d95,0x141e945463,0x57daf6da3a2,0x47db2a691,0x593fd3c64d0,0x48ff9958d,0x846981f62f5,0x6c4c7ae1c,0x238bb9e99433,0x1d1d81e038,0x3cbb879,0x57daf8112a9,0x47da6afe9,0x57daf58c5da,0x6c4b2cca8,0x5ac92205bfb,0x4a40b8403,0x5ac92203afc,0x35a77a41ca,0x57daf8112b0,0x47da6b878,0x6c4b2d537,0x3b57341,0x47db2b687,0x3b9c834,0x3ac542c,0x3ac62af,0x3b55ac0,0x5894126,0x312d7d1f83,0x312f50f607,0x2847c854,0x3f29666,0x312d740042,0x312d73f691,0x312d7ceea2,0x430e22d28b,0x57daf94819d,0x6c4ee886b,0x3b58a68,0x239dc571dcc,0x3b57332,0x3b542bd,0x488d9d20a,0x10b06548,0x57daf85afb2,0x57daf815abf,0x488c6ab2c,0x675b1687a15,0x5488a8e99,0x57db4e07fb7,0x48e25d024,0x57daf8112a1,0x47db2b678,0x57daf8112e4,0x47db295b8,0x57daf8112a3,0x488c66310,0x6c4db196e,0x47db7119f,0x6ca3a6586,0x4b7ed55,0x3b9c825,0x3b9be74,0x3b5425d,0x15fc4263,0x3ac5461,0x47db3409c,0x430e19b34a,0x430e19a999,0x430e22a1aa,0x47db29582,0x47da6a621,0x57daf58bc12,0x6c4b2c2e0,0x47db29b9f,0x3ac53f9,0x3ac5058,0x3b54869,0x47db29b91,0x5892ecf,0x47da6c22b,0x3a96f00,0x47da6c228,0x57d5566,0x47db295b3,0x47db2957f,0x57daf58be84,0x6c4b2c552,0x4889e0f30,0x3b54288,0x4889e0efc,0x3b54254,0x4889e0ef1,0x1074a22f,0x47db2a68e,0x3ac53f5,0x48ff0a72c,0x3bb46d1,0x6c4c7aa71,0x58939d0,0x1d12966b9f,0x17d028cc,0x423f157,0x47e2134a3,0x57e369953fa,0x74bf35ac8,0x6b618b1f3,0x5d4cb893e2d,0x5de0e344fb,0x47a126803,0x57940576b3a,0x255b17208,0x3c2092c87afe,0x48e19df89,0x1ad2d294de,0x51fc3d605fc6,0x47da6a44e,0x57da0be965c,0x6b6189d2a,0x47dd5025d,0x47a2d358d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_0 : LevelNA s12_T 6 s12_d_6_0 := levelStepA_fast (nl := 1321) (nx := s12_x_5) (decHints s12_P 3307 [0x9609eb51abb1a3b1a865d4541a8e5d4,0x53b43b4551b41968d77709f97712d63a,0x51a72d1a72d55568d0964deb1a1b7a7a,0x88d4b53b791a8856deb51abb1a3b1a7a,0xb99f50cfb4b773aab5eb1a1a64951a88,0x2d576d572d435d77ea07f9f9eaea70ef,0x11b193466091b2bab5535d50555b5557,0x845498d30da8d4b498d010972d000109,0xa951a7a9b3b1abb9b5eb1a76fbb1a2ad,0x5d7775d7a9167cb3a73a160c3aa96a96,0xb71d82cd09b5d780642d77b9260c7b9a,0x49668d7a7a49360c7a49880ff935df9a,0xaeb1aeb1a8a9fd957b1a899f10b75d7a,0xd0a5d072d0ab2a083edbb575d1a49151,0xb5d5490550d555ad2a52a5c8db9f00c8,0x6d72d51a7a56d31d3b1a193466eb59b5,0x94ed51191b1946d578d72d5b2b2cd097,0x4fb44e72d02b4ba8d055edf5d9a472d1,0xb1ada07d17d4b2b6b98d72d88d31ddb5,0x1b2b5b2ad72d37d66ddbdad8d72d41a2,0x495564949551a88a0f4b554b5886ed09,0xd20d857d7920d20d16e0d00aad794cd5,0x6e8d80d680d80dbade0de0d15cd7977,0x98ed8098ed07cd097ede0de0d80d6cd,0xadfa8cad7944fafabad09b14b4797916,0xf8d440e997985b06b0ab46e8d068b79d,0x6f8d4949cad6090909b1e091798cd998,0xf09ca1090986d57d1091094909d49b0f,0xde0d00098fada9b0f6eada9a96cd034,0x6490bdb91b09d8b98b77d040daedb90e,0x110bd499cd496497ed5791a7a79479,0x97918b1687d06b1b8d0fb3301b8d8ed0,0xfa6495587d495db0312d1587d5eb1a37,0x6ad400796b2e051aeb1a16d079799b1,0x10d903ad9ed0008d14b11090916b06ad,0xdb12a06ddad000acd06d0096d03ad4b,0xab1c5dc5d5791a7a79416d0e7997d06d,0x9d8b79420d791680920d60997dc5d96d,0xdb2d0020d03032e0620d0007944f20d1,0x7988c0f20d6b00bcd794620d60e20db2,0x796b1e06b0b3d0b3d46b1e0796b1e0,0xc0f0a919d08dccd6b0a4d0a4d046b033,0x680d30b9860cd0fb944f854f00a9760c,0x9f4b2d54549e0f3d9f4b2deb3080d300,0x3999933300055549655524d5e4974f5e,0x80d33000680d3029deb3300995b0003,0xed3e38bed00a9a961e0a9a97e0b2deb3,0xb3a7d0649884f00b9b96300b9b90003d,0x491bbed49b2d29db2d5b2d51e498eede,0xdcd5ced54949649553e49894f5ecd549,0xb05b00e99f0f5b0620d8b7d7920d620d,0x39960f0f80d80d8881bd99bcdb7d00e5,0x839d99993399797941e5b05b04991936,0x1ca2fd0c0f760c1a91a92bd40949d798,0x8811fa9639d11d001bd0ea91a91a93bd,0x6cb19193fd34b46432d1fd49496b4f79,0xf19193b90319493b11f49601fc9f1e49,0xdb96d0f860c00eb90b90b9b9d4f31931,0xd5fcd7940efb449796495fd6791b2b1d,0xa05b54955b549580b4fd494bd496da29,0x2d0d939d1e0f2dead00859d0ea003dde,0x22d8cd00c4d035bd22d00079d0f2df,0x2dd79794871f0e796bd22d022d02a0dd,0x9096bd60d79d7b060d29d560d5b5560d,0x7981f80d4dd8b7941980d6b0680d6790,0xd6480d6b0fb1d30c04db01796b00118b,0x988e4f80d7946196680d4b480d80d680,0x1991f0b981fc4d19a9e4f0a94dd85dd7,0x999d0a9160a949d1e0ccd101790901b,0xd1081d86d0051a7a4999d02bd0116096,0x1ea902e097bd08b09a90a92fd1e016d,0x16dda9caa986d888bd0a9a9609bb3dd,0xd90ea2d34fa2d02b09a2d09098dd03bd,0xd0abd0f4f02d00087fda2da2d79859d0,0x2d02d0102d1dd02dfad7fd40d008bd40,0xbdbedc0d9cd2bc7dbbd4bd9a91b1d7d0,0x1a7dd7a7bd8fdabd9c0d81d96d79dd94,0xd7dc0dc0dd0d1c0dced5c0dc0d57a76f,0x6196099dd0b9060b9330007909609009,0x6be0d00db550d5abda499dd0193b0d0,0x54f02eb905e199fdb9009b9b90e0d3b9,0xd3db0e0ddb199be0d85bf4f0b9b9619,0x92ad4facdb0daed0b0db0d19b0d19ebe,0xd0badd5b2ab1f1bf1d0b6db0dabdb0d7,0x59fdbb2abdd7bf1d6bd2a4fd97d50d0b,0x60978d50dd7d50dd0d0550d5a9d50ddb,0xb4797931d47d7905f097b5fda7d6416d,0x1f31d08d31d89d7951f431d31d116d44,0xaafdf5d9a2dd61af19e0f6099a7ad79b,0x9c4d9abbd9a02dd479198b22c9a0e799,0x7925f7a0e7947979ecdfb44915f17d47,0x9a9adbdd31da1f31d7931d479431d8ad,0x9a35f66d9a7940e7949c1fda74f49bfd,0xb8dd1f000111b6d9a8fd9a79da845f9a,0xa1da1d0d1f1797918cbd00cdd6b11000,0xf73a7b173acdd73a32d3a83aa1d2af3a,0x5c6d51a88f1f4b51acbd791a88ddd1e1,0x12d612d712d12de0d00d1f15e1f1a1a1,0x555cbde0d0e0d855f77713b777cdd73a,0x794b5555f514955c6d51ae7d798c9d4b,0xa7b1732d3a73a73a0b3afa02f3afafa0,0x1a1a1559b53b79fbd3b79793b7912f73,0xfa75f00822fb2dfafa1e0fafa3e0512f,0xffd6ad00796b3e0790cdfa885f791e,0x4b110003ad85f00008d1e1f42c11796b,0x2dffd773a2efa252cfafa00f81d003af,0xd010f0042f00095f32d32f73af7b1fa3,0x2e79fbd7979a5ff1d32f06d001006d0c,0xd6e0a5f595fc5d00f1a179c5d22f553b,0x20d620d004af791b2db2d20d00620d20,0xb5fb3d00796b3e0790ed20d820f796,0x1dccd1796b00c5fa4d2e0796b6e0796b,0xd81d81d01cd14e0a957d20f008d1b118,0xc5f3b7b5f3b732d3a20d620d20d71d20,0xd00072ff1d00f1dd5f32d32d81cd132d,0x2d80d00680d3e0f1df1d62f01b977d0e,0x55af79b2fb2d54b55a2f092f082fb2db,0x995b1e0995b3e054955649495551a6af,0xa91e0b2db2d80d00680d80d6e0c2fb2d,0xf5f0b91e081eda9a90060a9a91e0e5f0,0xfb2d0806fb2d087afb9b90060b9b91e0,0xed4949b2dc2fb2d5b2d22fb2d564989a,0xf530f56495549498572c58372c5491b1,0xaf0efd099972c020d20d8daf7949498a,0x80d972c7975fe2f9988d2f0e99dbefdd,0xdf72c060bf80d680d80d75fe0d1e0d1,0x990e6b06b09960bf06001bfe0de0d8,0xf57d1482c49d18b79382c99846f3e5b,0x72c00d2f8866fa92fd109582c86da902,0xffdd6d82c7988a82ca9982c646f1ea9f,0x49092ce0df82c04932d0909e82c149fa,0xe0d49192c49982c656f1e49cbfdd6,0xcb0cd77d00cd03bfb908292ce0d9be0d,0x2e7967964984bf79f2fb95ba82c80eb9,0xc7996799f2f4949b82c6491bfc2f5e2f,0xb57913f579992c77803b3e73a9999892,0xb3e055992c505b5495491e51a96f5794,0x2e085bf1e03dd00a6fa30c995b1e0995,0x99f50c9999d6f81d00c6ff2d00f2d46f,0xc7c6f8099b5f32dffd777999981a2c0e,0xd382c1e0c4d00085a2c1e04a2c32d3a2,0x6f1e7986bf0e7923ff1d3a2c22d1e022,0x123f54a2c60dd6f5079a6f60dc2f5559,0x791791796b00aa2cfb11000796b0002e,0x797bf80d8ba2c790e80d0680d6680d79,0x1d033f000a9ba2c01ea2c81d081d5dd0,0x32daa2c32d3a32d80d680d71d80d81d8,0xbf2e0c4de0d00e0dbb32d32d833f03b7,0xc01b1110100609181de0df1d8bf00b97,0x2c3a7a9160c3aa9e6f01b2c16b000482,0xe6f30d807f1179f6f7171cd3a73a3a1b,0x1a9b576f99d1a86b2c1a3b4b581d3b79,0x7f00066f011106dd100a986d5f6f155,0x8782ca2de5f0cbf0a2d098dd17f0bbf1,0x81d27f0cb2ca2d79bb2c81d85bf00a2d,0x7f76a91a9ebc6f73a2bbbf3a72ea943f,0xda82c027f08bd0003c2c002c2c000883,0xf81d0a91b1181d81d83b37f02d001002,0xd5c0db82c1ed1a43f81d17fc7d30d857,0xf5c0d81d00f1a81d2bdbfd0d81dd6f81,0xdd0d1a118dc0d30f59b57dd76f7bd80c,0xbf1e7b9b97b97ac2c73ab9647f5ebfc0,0x7b9b9260cb9b978cc2c770eb9bc2c808,0x780d2c32d3a4968db37f80b98b9ab32f,0x992c32d95f32d12f0edb71d4982d2c3b,0x2d84d2c32d4949cbdbfd0d32d4a2c32d,0xfd0d496495be1f0e49360c494986d2c3,0x906e0d0b9b93e079e0d8b9012b8bcbf6,0x2c079e0d000b0d2e0e0d6e0d018d2c0b,0x3cf579f1d557967fe0d02cf07967f0ac,0xbe0d00bc2c5050d555498d2c51acd2c5,0x86fe0ded2c0dd2cb900b9b900e0d1e06,0xd00877fb9b92c2c081eb99b42f0fd2c,0x6fe0d87f053fcc2c00e0d1e0e0d009be,0x2cb0d3c2c079e0db0d3bff1d10f0b0d8,0xb77f1bf1d863ff1d0006be0d97ff1ddc,0x8bfbfd0d50df2ff1da5ff1d5597ff1d0,0xd5045d52bdd2c557bf1d8a7f523f5f1d,0xd067979fbd791a4bb9dfc2c50d47f5d0,0xf1e7963f0d2c1ab6bf4b54bf06f11ae0,0xc7913f797903f7931dcb82f1fbd798c7,0xddbd7979ab7b1d2c31d08dbb2c799a2,0xab57f057996f4b56be2c9aa2f79e0d1e,0xf096f0e799a8de2c0e79e0d5cf6b0e0d,0x549792bedd4e79c4de0d3d2c9a7c2c9b,0x8fe2c7e79a7f4d2ce6f6b2c79372ce7d,0xe79bb4b5d2c31d43f6cf797931ddbb2f,0xf4bcb0cf79492f2c9a6afe7d1a2bdfd0,0xf7d2c9a1cfabf79799a8883f2c2e7967,0x337cf53d00333b8d53d00033397fe7,0xb7f9712d6612d77cf770e0960e0988cf,0x3c4ff2c5454958cfd0d8ccf48acf777f,0xf0964d494959cf555d0d5d0d7a57a800,0xbeb557a6beb57a551a82d7a82d555ac,0x7773777cf7767677619a1d4955564955,0x355499cf55495498503c558cf4988f7f,0x9969964b7eaea67b6b4b771beb55f7f5,0x5551982d5803c582d408f77ea377f9fb,0x30309090463016eb5508f53554954449,0xab03ccb454dcfa03c4b4dcf300982d33,0xa973a7a9557a9beb557a51b7abb1a7a7,0xe719b928f78b961918f7806791d77a97,0x38f7b93642d1]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_1 : List (List Nat) := decSt W_tab 313 [0x57da0e7e51d,0x6b641ebeb,0x57da6639374,0x6bbbd9a42,0x47a03751f,0x5792e3a2924,0x243942ff2,0x57da0be6456,0x47da6a3e6,0x57dba502031,0x48feda3cc,0x834a3daff09,0x6b6186b09,0x853e709adcc,0x238bab4eff3a,0x1d0ee74b3f,0x5eb245847f4,0x72c7f5c46d3d,0x312d74aca5,0x57da198435d,0x6b6f24a2b,0x5eb24585083,0x72c7f5cee414,0x31769d6b19,0x4c537f9cb,0x3188d6f6fa,0x5d372ec00,0x3c20da13701f,0x3c20da1072bf,0x5eb2468a9aa,0x72c809cbe4c3,0x4d7462b9f,0x4c4ff2f32,0x4c4eebdaa,0x5df1563c70,0x5eb24591deb,0x668a27234c2,0x53d931e5e,0x5eb24583bbc,0x4d738bb13,0x4d735bdb3,0x5eb24583c34,0x47da6a410,0x7439b24289,0x4c4f1b75a,0x47da6a429,0x5d4cb891bff,0x72c7f5b57cc5,0x4c4f1bd77,0x47dab22ae,0x5d4cb8d9a84,0x4c4f33c1e,0x5d4cb8d9a76,0x5de0e7a144,0x5d4c7e5d016,0x5ddd3fd6e4,0x5d4cb9e05f3,0x72c80f4797fe,0x5df32a22d9,0x5f88d015713,0x57dd7ac6c89,0x5bca44f4671,0x57e120b53d5,0x4eb50a442,0x723ffabf8d6,0x591f448f01e,0x57dd793164a,0x57da0be1653,0x5bc3302089a,0x877a8550530,0x57dd78e92df,0x5ac92411e31,0x57dd78e9b6e,0x47dd3911d,0x57dd7eb31d8,0x4b1308245,0x405fb9e,0x723ffd8cdd9,0x57db50141ed,0x48e46925a,0x47dd378af,0x57dd78e86a7,0x47dd37c56,0x57dd78e86fe,0x47da6a3ef,0x57dd78e86a9,0x4b0d3d716,0x6ece88d74,0x57da1cf9301,0x5f89d479bc1,0x5f88cd911a5,0x5f8893144d5,0x57da0be1725,0x9e7f4ae55773,0x5f88cd496c9,0x4e23d9215,0x4e2301de2,0x5f88cd48202,0x4e2302189,0x81a22e88cf,0x57e59536dd4,0x57e595379fe,0x47e3d9bc0,0x57ded7d5fdb,0x57da107425b,0x5ac8e7feb59,0x5ac9227b82b,0x591bd875ecd,0x57da0ccf58e,0x57da0cd08ea,0x57da0be1629,0x57db880c951,0x57940575c91,0x834b5aa5927,0x5aca28762df,0x692be69aa35,0x5ac92144958,0x5ac92145cb4,0x5ac9218d8c3,0x5ac8e710bf3,0x57da0be165f,0x4199b5dfcb21,0x57e45389c1a,0x694fa7e6096,0x57da0d76c65,0x57da0d77fc1,0x57da0be163c,0x57dc54c1630,0x5794d22a970,0x5c99f31fa0b,0x5e234056246,0x57db4d46d14,0x57db4d48070,0x57db4d8fc7f,0x57da0be160f,0x591bd787f67,0x5eb34cb557b,0x4bbdbab88,0x591bdc1abc4,0x5e244787bf7,0x48e19bd81,0x48e19d0dd,0x591bd787f65,0x48e1e4cec,0x591bd787f78,0x47a03667c,0x57da0be4956,0x47dab6695,0x57da0be4958,0x47a0399c5,0x6b6185023,0x57da0d5f4d2,0x47dc31211,0x57da0d5f4d4,0x47a1b4541,0x6b62ffb9f,0x57da0be0513,0x57da236b8b6,0x57da0d5effa,0x57da0be1622,0x5ff4112a533,0x57da0be1609,0x5792e283669,0x834a37b32ff,0x47dab2252,0x57f72d09893,0x47dc30d39,0x57da651a34f,0x5ff411734c8,0x57da651a336,0x57da651a32b,0x47f96f398,0x6bbaba9f6,0x57da2383767,0x57da0be163d,0x57e036c208d,0x57da0be1606,0x834a37b3571,0x57afc7b123c,0x5792e28391a,0x5f1d4f321b2,0x5792e2838e3,0x47a036673,0x243823fa6,0x5fa5ae611f58,0x5fa5ae641cba,0x5fa587ff2cb0,0x5fa588129b80,0x5fa5846aceb0,0x5fa5ae641082,0x5fa5ae611322,0x5fa587ff2ce6,0x4d5c966,0x3a95197,0x5fa587ff2f01,0x4e3a813973,0x5fa587ff2ca9,0x5fa5f2045a02,0x57da0be055e,0x47da6a418,0x5fa5845bde38,0x4e3a813f90,0x5fa58803ab2e,0x5fa5f2045daf,0x47dab229d,0x5fa58803ab0a,0x4e3a82be37,0x4e3a813997,0x5fa587ff2cc4,0x5fa5884fe22c,0x4e3a7e44c4,0x5fa5845be0e9,0x5fa5e709f9d9,0x3a950fa,0x129d5723af61a,0x57ecc792dd5,0x892795c7116,0xf3987e24c6,0x57dee727954,0x47da6b08e,0x57ded7d5fcc,0x702d7669a,0x312d7429cf,0x3b9f1b2,0x430e19dcd7,0x3ac7d7e,0x3e815ce,0x47de568f6,0x5bbfc34,0x57da1074251,0x47da6df85,0x6b661491a,0x57da0ccf63e,0x129d571fc3cfb,0x312d936ae2,0x5ac8e7feb4f,0x4a4089673,0x5ac8e7feb4a,0x35a3d9f218,0x5ac9227b821]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_1 : LevelNA s12_T 6 s12_d_6_1 := levelStepA_fast (nl := 1321) (nx := s12_x_5) (decHints s12_P 2140 [0x7a7a1b7a7a498113cf908ff97a8ecf09,0x8513cd95d958313c00b18f7a4965bacf,0x3db02a3031963bb518f54905c0d559b5,0x495495913c2a52a51df813c331df028f,0x9cb4482d6ccf16eb5197a538f54931e5,0x2d3b2becf09803c82d55303c7a9a6ed0,0xdb067ad482def2c46d5347dccf09bcf8,0x3c847a82d557a82d7a82d32b4ba03c3,0xf2c2b2b6bdcf82d503c9aa0f4482d490,0x3cbb5499ad103c07d82d458ad003c7af,0x1e011601da49300d00d1a1d3682b5bb0,0xd60c41acb191a13c4d60cd60c0120ddb,0xfa651a1a4965524d4e492df1ab13c45,0xd1e000d00eb1ac5dfb400dd13c61fa,0xb30a4d400d30000d309000db3d00b3d4,0xdf20d196b46b4e13c1620d60e20d00d4,0xb4b46b420d620d620d6420d20d00d883,0x19a91b3df00a9523c00d88223c20d460,0x99399340e99cb196b9936191b023c0db,0xb3d973ff2d3e000d8873f9900d5df00e,0xa823c00022d01936b309093a23cf2d05,0xdfb60d6b41900dc23c00d7df22d06b32,0xe13cd23cfa0fa660d8a23c60d35b500,0x20d620d6420d20d00d5dfd23c20d620d,0x3c188888f23c20d465df1b4e23c4d13c,0xa90a9a9833c188df03dff23c1a90a953,0xe1988933ca9611d73f11d073f00ea90,0x33cb96023c033c00eb93b93b9db0e193,0x33c4e33c164940c6df494961900d81b9,0x600d490ba33c496da6b4df2e4969b09f,0x6b4233c1a0efb449496cb191900d043c,0x6a9333c0010b09609490bb33c4966b4,0xa90a90eb4433c0916a96090909dfa90,0x498ab533c0bb6433c6243c00a960523c,0x10343ca9009a9a98df01021f0c0d1a3b,0x733ca9443c0a90a90a92e0d9733c0101,0xb3011d933c02d00011dca00ca833c0a9,0x8f21fd9fba23c4b4bd911d21f58f11dc,0xb40c3c0d58f3b4905c0d1a8343cabd96,0xbdb57bda2ab40c7df2ad33c50d0b192a,0x3cc23c6743c0931dda58f5b493db58b7,0xa2dfda7aab00d6b400d498843c31d404,0x19e60c8a43c80ddada68ffb196b46b4d,0xc3f60c06b43c3e60c094cd53d479fa1b,0xea88e43c53d53d99b2d53dd43c4cdc43,0xb40d253cca153c41e43c8b094b499899,0x920d19093353c13353c120d053c1b7a3,0xd79888adf794453c791791794b407917,0x453cb2d0aad053da53caad53d953c020,0x3330033a4d53d3330008888b53c08b7d,0xd37920d0953ce0d163ceb3300063c53d,0x995df33b7d2e7988f06b0479ab419320,0xd063c74badf0e0960e8b7988898f448,0x909b63c0157d0909888ddf0998f20d61,0xbdf1a911d00c53c1b157d1d9edf09ca0,0x9ca6432d78f67d073c0909884bddf09,0xb863c09cb753c32d67dca461919173c3,0x2a77d40d573c319473c19193031983b3,0xb479792b2b3ba8f090b9853cf1d077d0,0x3bb8f8da163c583fd0d79d0d4797a79f,0x840d309ca0b095cd60a43ce60c091b2b,0x93bdb000d340b09e8d3b19100dbad80d,0xd6773c9b3a0909609093b1988773c49,0x3c2b16cd1c73c09b73c10d10da73c098,0xf11d11da73c090a9873c21f0d9ca18d7,0xda2bb73c82b1afb47a7edfb400d00d2b,0x913b53d6083c647cd31083c53d653dda,0xd636093083c188888183c460933c43c0,0x91783c44b1d993183c3198ed0353cb1,0x3c319a90383c13091fb7283c0909cb19,0x9090483d660983ddb0495683c1ab958,0x96194b479fa7961da7a01bdb011d010d,0xed653c09609f9adf60909f9f9cad4910,0x3632a2adadb9853cb90d9a9a911d9d99,0x9960909f9cb1930964783c620d4b400d,0xc3192a973c309609d9a9873c0a90773c,0xc4499bb999939988f00e992adb193883,0xc83d995df0c83cb1d993993bb9988983,0xb40ef9ea983cf8d997b193ea04ab4c83,0xab4cb999998fab499eaab499f98d83ca,0x293cd9d9eadbdf0193cea01bf98f83c,0xa319d94b0bd83c40ed9a83c73f08393c,0x63c02a8793c3693c2ab83c823c3883ce,0xfca10909270c2a3b0be83c41e2a8cd6,0xca8b09d83c3bcaa9caca0d9caca1fdfb,0xb40d40d02a40db93c3191931b198993c,0x4f9f96bf91b993c40dab0942d40d09d3,0x9ddf3a7b3a0960ba93cfb4091b7a5bb8,0x8d93ccaa96f83ca73c7d94bd9a93acaa,0xb96a8f72a3b0b2ab9f93c740d10d7709,0xb73c7ab8f7acb46bf9649641bd93c40d,0x3c1109d9a914186d09760c0be93cfb46,0x193c34fedf66092a3c0910901a3c09b6,0x1d09cdc8f1abb1a7afade63c040d040d,0x1cad9caca83a3cca09ca293c30dcacb1,0xa3cca09ca393cd73c0ca1cad9d9ca1d9,0xd00ca493c1a91ca8a3cca1ca07a3c085,0x93c0ba973d02d5a3c03a3c9a3c011d11,0x4a92bf56a3c1a4a3cd94bd94bd9bb2b9,0x883c1936609309346ba3c093ab2ba93c,0x9319b931938b192ab9ca3c196bdb557a,0xb0e2a8b2bb93c42a2aaed573c08da3c1,0xb1b8d8b2bc93c4b90bd673c55da5b2a5,0xb93db190b3c0a91a936fa3c1b1961f06,0x9a961e0a9a98e06191bdb0db19a900a9,0x2a00b9b96300b9b90003193e3d9d900a,0x90a9030da910961f6090a9111b3c3b2a,0x3ca91683b3c00936346ab30d2b3ca96a,0xa960ed91eeb411936a9609091b3ca91b,0xd7b3c02d002d01b2b3c6b3cd95b3ca9,0xd9a9ab30d9b3c09a9a90a9030d18b3c3,0x3cd9111d0a9118b3c18bb3c0ab3c0a90,0x2d011deb3cd9db3c0e4bd9d94bd9a98b,0xd02d02b9b3c00c3c811d73dfb3c11d00,0xb4db90b3c096091c3c02d73dfb0ba973,0x3c3682c3c0936148b9b4db9eb3c63b93,0xb192ab9b9b4dfb3c09b9b93b90e61f4c,0xb96192a2a2edb4e193885c3c191961fd,0xb16336e60c9c3c368c3c2a2a8b6b3cb9,0x14e36083cac3c31e1551a39c3ce60c18,0xa093aa1da1d3ac3c083c1a6da6d3bc3c,0x6d1a8dc3c1cc3c73a7b1773abc3c3a83,0x20d01e15cc3c1a1a1551a1a8fc3c9b5a,0xe300033000a6da6d020d10303000620d,0xd033680d30101d3ca6d33995b0099991,0x3c00a9a961000a9a90004e1e0da6d380,0x3cb9b90063b9b92e034d3c33b933382d,0x49a6d1ad0d8d3ce0da6d36497d3c185d,0x9499d3c1a5d3c492d3ca6d1d3ca6d50e,0x49493d3c1a61e4951ad0d49498ad3c54,0xa3add3c3a093a0967609cd3c0966d3c5,0x51aeb1aeb1ab1d1a1ab1dd8f73a7b173,0x1773afd3c8c3c3e60ceb51a1ad8f19b,0x3a7b8d19141f41f010e3c30300111b8d,0x1f1acbd19181e3c73a7b170e3c3a5b0e,0x1a1a1e3c15c6d1a87d1a4e3c1a3e3c54,0x10d35]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_2 : List (List Nat) := decSt W_tab 313 [0x4a40b93d5,0x5ac9227b81c,0x35a781beea,0x57da0ccf5b7,0x3c2092c864fc,0x3ef9f24,0x591bd875ec3,0x48e19c987,0x1ad2e1658c,0x57da0ccf5c3,0x51fc3d6049c4,0x57e29ce1354,0x57dc8ef5f97,0x4c146fcfd,0x57da0be09ef,0x57db880bd17,0x57940575057,0x834b5aa4ced,0x57e29ce135a,0x47e16bdd0,0x3aca5d2,0x57dc8ef5f9d,0x47dc7832b,0x5d0535fbb6e,0x4c146fd03,0x1607a9c77f8ef,0x47da6ab1b,0x47dba19eb,0x47a124d1b,0x57da0ccfcab,0x6b6270379,0x3ac4a94,0x47da6a42b,0x57da0be3be2,0x6b61842b0,0x57db880b832,0x6cddabf00,0x47a1245f3,0x47a1245cd,0x57940574de2,0x255b154b0,0x57da0fcd7ae,0x47da6d6f0,0x57dba502c4f,0x48fedafea,0x834b648bae1,0x834f03605a1,0x6b656d243,0x853e7187e7a,0x238bab5dcfe8,0x1d0ef61bed,0x57da0bec87d,0x6b618cf4b,0x5ac92144981,0x3c20b92d3916,0x5aca28762d5,0x4a418f829,0x35b7e1699e,0x692be69aa2b,0x5604d382f,0x11bd3c3b0f4,0x5ac923528a9,0x5ac9218cc89,0x5ac8e70ffb9,0x57da0be0a25,0x4199b5dfbee7,0x5ac923528af,0x4a40b9ecd,0x1607ac2dccd09,0x4a40b8eed,0x4a408918d,0x47da6ab51,0x5ac92145075,0x35a76e5743,0x5ac9218c7a4,0x35a772ce72,0x5ac8e70fd44,0x35a3cb0412,0x57da0be7de8,0x6b61884b6,0x5ac92293321,0x4199b67e2cdb,0x4199cf71d53c,0x35b9b55007,0x49c428b956,0x8fdbd491a1d,0x57e4560e052,0x47da6b94b,0x75a92a2d9,0x3ba2c62,0x3acb82e,0x42fd6fe,0x603bd64,0x694fa7e608c,0x562211e98,0x11e0fd86755,0x3c22cb532825,0x312f44f7f9,0x591bd91d59a,0x48e19d216,0x57e4c8835ae,0x57dc8ef6826,0x5d0535fc3f7,0x57da0be0a02,0x57dc54c09f6,0x5794d229d36,0x834c27599cc,0x57e4c8835b4,0x47e3324fa,0x3acbd0d,0x57dc8ef682c,0x47dc78332,0x5d0535fc3fd,0x47da6ab2e,0x47dc490c2,0x47a1cc3f2,0x6b6317a50,0x3ac4ac5,0x6b61859eb,0x6daa60bdf,0x47a1cbca4,0x2627ca18f,0x6cfaa3bac,0x57da0be7b77,0x47dab98b6,0x57da0be7b79,0x47a03cbe6,0x3c22df5028d4,0x312f555120,0x316d79eb0c,0x286d2b48,0x313fb7fce1,0x2847be95,0x2847c23c,0x283750b4,0x57dfa48a076,0x47defdfd2,0x650026263,0x529b857,0x4d38df0e3,0x3f28ca7,0x3f2904e,0x3a9510f,0x3c2092e93847,0x3c20d66b9fa0,0x3c2092ccdc27,0x3c208f250f57,0x3c2092e9384d,0x312d74115b,0x3c20d66b9fa6,0x3c2092c86014,0x312d74017b,0x3c2092c86016,0x312d71041b,0x3c2092c858ca,0x312d73f686,0x3c2092ccd74f,0x312d73fca3,0x312d757b4a,0x3c2092c858ee,0x3c208f250d13,0x3a950c0,0x651ebf2cf5c6,0x5c9f8b3ad4b,0x47db711e6,0x52b48c00ca,0x3df2018,0x3df1da8,0x43a4ca7e,0x5e23405623c,0x4cfe91dc8,0x6b495f6905,0x51fe89e80d9c,0x430ffb0428,0x57db4f54c65,0x5dff80119c5,0x4c1575eb3,0x57db4d8f045,0x57da0be09d5,0x591bd78732d,0x84d32cb6fc3,0x57db4f54c6b,0x47db72c69,0x5dff80119cb,0x4ce1544c9,0x3ee12fd,0x5d053701d24,0x4c1575eb9,0x47db71c89,0x47da6ab01,0x48e19c4a1,0x6ca2e7aff,0x6ca32f22e,0x3ac4a68,0x6b61822e6,0x48e19bd79,0x48e19bd53,0x15f05091,0x1ad2d27786,0x6ca435dab,0x17d4a4de,0x48e1a6607,0x1ad2d31b5c,0x4bbdbaf25,0x4bbcb3d9d,0x52c4eeac8b,0x4bc178490,0x3df2b19,0x3df1db9,0x3b9bebb,0x43b23eb7,0x3bae501,0x3efced3,0x591bdc1abba,0x48e19f936,0x1ad31bb283,0x5e244787bed,0x4cff69201,0x6b59d282b6,0x48e3a9cd2,0x4ce22ab92,0x591bd78732b,0x48e1e40b2,0x591bd78733e,0x47a035a42,0x1ad2d279f8,0x48e3a9cd8,0x3b9d93e,0x4ce22ab98,0x3ee1dfe,0x48e19c49f,0x3b9c95e,0x48e19c4b2,0x3a957d6,0x15f057dc,0x48e19bd55,0x3b9be69,0x48e19bd56,0x15f05094,0x1ad2d27514]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_2 : LevelNA s12_T 6 s12_d_6_2 := levelStepA_fast (nl := 1321) (nx := s12_x_5) (decHints s12_P 3000 [0xdeb5555e3c1db55da35e3c777110d77,0x341f783c000333770e3c3a86e3c20d32,0x9799ea53dea3ae3c41f003388e3c0033,0x7f9f977ce3c753d7be3c7fb998e3cf9f,0x1d5ee3c5b1d4de3c777379e3c77f9f97,0xeb555de3c3ae3c55442e51d3c55b519b,0x6cb7a1d61bcb7a1d0910dfe3c80d380d,0x381f3ca1d0f3c19cd3ca1d193a1d6a1d,0x353d37a93a2f3cca171f3c6090963f3c,0x3c3aa1d5b3af7f1b7a3f3c7a49b9740d,0xc3a73a609094f3c713a3a753d73a3afd,0x6886f3c709095f3c3a2bbe3c71e096e3,0x3c713a3a753d7e3c73a71d3a53d53d09,0xc53d8bf3c19af3c53ddd3c0e53d6099f,0xf9ef3c70e3a09663a73a093a53d09df3,0x3c3acaa92e3aff3c77b13a773abf3c3a,0x740db9104c2e7004c77b13a7cb3a5b5f,0xd8f7f3c8304cf9204c7733a42d776f3c,0x2b1e3c2b82b4f3c7a498504cf9de3cf9,0x109093331e11e09609090b8ff3c24d3a,0x31ef3cb1d3331131433416098704c331,0x804cbb1ab04c84540b704ca04c14904c,0x3c8c04c151aff3c24d159b59b50e1a49,0x24d153d3c1ac0d3e1a8e04cd957b1a2d,0xc0353d1930b3c0b93dbdb03bb51a004c,0x14c03104c192a304d3c30b3031919014,0x2e5014c314c2a52a55d3c114c214c331,0xd6eb50b1adc3c55204c24d356d3c550d,0x4cee3cb1d51a2e3c1844b1d341403cdd,0xc3c9a46d50b1ab9d7d3cb1d4bc04c130,0x49b1d31b4b404c3191b4b1d53ddbd8be,0x3cf1f1b7ab1d51ab1dfc3c9b51aeb1a,0x9d3c43b3b2b504cb1d3e3c44b1d541a6,0x14cdfd9b0d3c9a07db1d4ad3c4e3cedd,0x14c4549b19514c40b2b3b604c194e3c4,0xf92e70e3c19eb557a6beb1e54954986,0x19db5814c7773f97773afb4b77997bdb,0x799609096555814c32b5b555191983d4,0x83d5914c777cb7774b74b77fa7fb7096,0x555914cbb54545454951b7a5190b1919,0x7a49609098b97db0a97ca0096360912d,0x9a14c7717bb77096773a09670961b7a,0x3ab14c77112d91d77caa9773a77fb777,0x777096c14c77312d10d740db979b3a77,0x814c10df910dd14c771912d1e7f99b3a,0xc812d2b1e3c7a49a14cf14cf9e14cf98,0x559b55124cd9024cd95511d011d88b14,0x551ada2a52a50bdb0355b14c64d1c0d5,0x1b7bdb54540bdb0455c14c64d3db559b,0x4495551b4365f55d14c64dbb5559b555,0xb454224c2b1ada714cebddb543b45c9d,0x14c194e3c1b7ae7ddb5dada0be14c193,0xafa093afafa079fa4b579791adada0bf,0x793b793b79324c73a7b1732d3a73a0b3,0x995b00995b9e05324c1a1a150e4b53b,0x24c81d00a9a961000a9a90004e1796b0,0x4cf1db9b90060b9b93e0524c00b90004,0xc1a61e4951ad0d49490e794949797962,0xd7712df93a0967609096624c54949424,0x5724c164d41a1b7a53b4da724c777180,0x973a3a4f973aa24c3a924c3a3a824c55,0x7774f9f93e7b24c7fb996ad99ea0ea0f,0x961091cd3cfa6824cfa64b4fafa09f9,0x7a4906db98040d0a93aca1fa3b4b1609,0x4c713a3a771d0e3a73a0efac5d1bbb1a,0x24c3a71db24c71e2b71d3a73a60e09c2,0x71d3a73a924c096f24c71de24c70909d,0x9663a3a093add3c09034c713a3a7a24c,0xa134c77b1fa7cb0e3a370c3a3a7f93a0,0x7b1fa773ad24c3aca5bf93af93afa0b3,0x780fa42d777e24c740db9334c77234c7,0xcc5d1bc24c7a6bf9534cf9534cf9434c,0x1e11e0960e090b8134c4fa724cd8f034,0x9634cbb1a7b1ad9634ceb00110909000,0xb1ad98b45d9134c4100f1a96d9b54d94,0xbb5d9234c4151a424c1ac0d847b1a1a7,0x334c42a2a02a10f0acd524c0b0d08e8f,0x34c40a5f597d624c550d1e52a50e2a00,0xc1096eb511a1a534c1afbd1a16d9b554,0x9934ccaca4d9d91a911d0ca1ca19d760,0xc40dbb42a44f0b9860c02a319193309d,0x7740ef9773ab34c777b3d7a34c02a934,0xe000db3d00b3d400d1e000d00d1e0f97,0x34c0d34c000d00dc34cb3d1e000d00d3,0x4c78144c7f98f34cf9f9b3d7b3d74f9e,0xd94e0f9f9644c7544c74f977f9f9834,0x2a2a0002a4e0d9d9004bf34c40d9d900,0x967a4d7609744c30962a2a004b044c40,0xd3300f977740ecb4b7773a844c7fb70,0xd3332e03300d4b30a4d400d30000d0,0x4f9b44c3a44c000d00d944c4b330000d,0x54c78e44c7f98c44c99f9f9a4d7a4d7,0xf9f9354c7254c74f9cb990ef977f9f98,0x3193e3d9d9004bc44c41e0d9d97e0,0x4c824c60920d2a2a004bd44c43002a2a,0x34ca9cad9eb48cbbba34c6bbd34c4645,0xb144c096854c924c0983b0b2ab99bbbf,0xcbb7244cbb7096954ca24c71d3a7e3cb,0x54cbbb34c2b71d71db54c1a54c71df44,0x70c3a91d1cd773aa54c370cf920d098c,0xc120d91d254c91d7544c91d7caa991d3,0x54c2b10d72b10d77f910df991d91de54,0x4b442d42de54c020d42d740db9b54c7f,0x1cb4e01e18b0b30d1ccd0018b09ccd6,0x30d11eb0a9caeb00a9caa9ca4b30deb,0x73d00064c73d0073d30deb01a54c4e,0x2a30b944b473d73de54c0102d934c73d,0x54c4192a02a2a72f64f05e19db196b19,0x4b79900d6b400d55164c2a2a064c06b7,0x500d5500d5264c7773940c3e79999fb7,0x9a90060a9a9ae0264c555300d3e5364c,0x90063b9b92e03564c33b9333464c21fa,0x4e4955497b00d00d500d5664cb40cb9b,0x70967f98e3c6090964949664c5464c56,0x3d764c777320d7712df97f979e3c77fb,0x764c364d454ae3c554951b7a53b483d8,0x91b19309399ea69b99f97774f9777555,0x99a34cdb0cd3c991936996991b499fb9,0x9096f2d7a97864c0ca0a64c38864c994,0x64cb9740d3b64c99ea31922d7964c360,0xa7fb7fb9909660d08f1b7aa64c57a49c,0x9fb9999d64c7807bb7ea7fb7fb2e73ae,0xd70efb7ce3c7e64c37779bd7ea4e7999,0x909074c7f64c709099bd470c70e099b,0x9fb99b34cea7dd3ceaea64b09174c9bd,0x74c7f64c7caa97773a77474cea8274c1,0xc7710d7f9773a09667574c7809991d72,0x774c7f9777fb99674c7739942d2e7374,0x10df98974c7734b777074c740db97f98,0xf474c60d1be64c7a49d64cf8f10df9f9,0x9d95d9d91b8574c499814cde3c764cd8,0x574c40a23c5464c5c0d5559b55c74c5d,0x4cb4d33000909333003332e09009eb55,0x57df5542a51a49d74c7a593f52a2a5d7,0xdb03b4db93b904193db0192a5674c435,0x32a883c564c30b3006b9919f74c307b,0x64c4192e3000419301e192a30774c400,0x50d5542a555f74c192a56b1b43300bbb,0x51ac23c5513f551f2a5974c4355664c5,0xc596f2dd55505a74c1919084c50b9b55,0x1993f5c74c5dbc64c0ebb5519190b164,0x82d184c77ea3777eafb99ea470cfb993,0xda83c4e055184c53555b1e582d5803c5,0xb3ea33384cea3284cf2d05b3d973ff2,0xd484c22d06b32a823c00022db83c00,0xc60d35b5560d5b56b4164c00d584c00d,0xbb9988784c0e99bb99684c060d0b284,0x4c1e3b84c21fa84cf2d0030f2d784c5e,0x40cc84c22d003322d884c3e0564c3338,0x940c7779999470c9999e84c9999d84cb,0x94c00d5f84c940cc84c7a84c7399c34c,0x4c5300da6f5b55500d00d364c00d00d0,0xb0099991e300033000f84c60dd84c5b8,0x294c00041fc83c000333194ca6d33995,0xfb99294c799ea594cea3494c41f00338,0x1d994c77737394c77894c7794c7694c7,0x5994c3494c2e5194c55b55b1d5ee3c5b,0x394c77a94c7fb4b77f9294c99eaea055,0x583d4583dc94c583db94c7773f9f91e7,0xe99ea555b94c3494c55a6f55b555bb,0x94c0e94c994d94cea3d34c99fb99eaea,0x99e34cea0594c99eaea30e99fb99ea8f,0x2d7e94c04a4c99ea0993a4c381a4c994,0xf2d7d9f2d1a4c06a4c75a4c0f2df34cf,0xd72a4c3b64c99ea39987a4c99f2df83c,0x22d72a22df94c0b0daa4c79a4c322d22,0x4cf9ca4c0e7b42b7a4c99044c22d093c,0xb8a4c9960d184c60d35d3a4c50a4c5c6,0xeaea4c99eada4cea7144cfb99fb0e991,0x2b4c7ea1b4ca94cea7244cbb7778fa4c,0xea7794cfb0e99fb994b4c71d3b4c80ea,0xa94cea77894c77b4cea85b4c0e99344c,0x4c9bd3eaab4c79b4c7ea8b4c444c9bd7,0x2e72b4c7ea4c7f98cb4c777fb994b7bb,0xb4c778fb4c777c6ff2deb4c80544c91d,0x94b72c4c91d1c4c80f2d4b791df2d2b5,0xd3c4c73777ab4c76b4c778774c777fb9,0x742d22d2bfa4c7570c84c4c777c84c22,0x4c1ef96c4c42d1c4c7322d4b7644c42d,0xb994c2b7b4c60d2b0b4c60df8ff9f97c,0x3dd0ea04ea030ea1b82beb4c4cb99f90,0xe030dea1e03dd08c4c00fb5b030dea00,0x5bf059d034db99ea9c4ceb1e0f50cea2,0x4d908ac4cd900cb4c4d9d9000d9193c0,0x8b41e0db4c4a4c4cc4c3e0b6f069d2e0,0x555d6f579d1e588c4c55d909f50e8b4,0x5eb4c]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_3 : List (List Nat) := decSt W_tab 313 [0x48e1e3bda,0x3b9c486,0x48e1e3bdb,0x15f4cf19,0x3adcf05,0x15f4cf0b,0x48e19bd8d,0x3b9bea1,0x1ad2d28c4f,0x47a036cca,0x3a96a5e,0x47a036c90,0x1d9ffce,0x1d9ffc3,0x16053a88,0x47ea1c413,0x57da0be8a23,0x47daba762,0x47a03da92,0x57da16fe6b7,0x47da7351b,0x51fc3d811d0f,0x51fc3d64c0ef,0x51fc39bcf41f,0x51fc3d811d15,0x430e19c463,0x51fc3d6044dc,0x430e19b483,0x430e16b723,0x51fc3d603d92,0x430e19a98e,0x47da6a3f5,0x51fc3d64bc17,0x430e19afab,0x47dab227a,0x430e1b2e52,0x47df8d7f2,0x57dc8ef535f,0x47dc786ce,0x57dc8ef5361,0x4a234a3ce,0x57dc8ef535e,0x6de495a2c,0x52b4c1e44,0x5d0535faf30,0x4c149ee27,0x5d0535faf2f,0x5968b9b5fd,0x57da0c6fd10,0x57da0be09e8,0x5ff4112a529,0x57da0be09cf,0x5792e19437f,0x834a36c4015,0x47db41a4f,0x57da642b065,0x5ff4117288e,0x57da642b04c,0x1e0e526b8d031,0x57da642b041,0x47f8800ae,0x57da642b03e,0x6bb9cb70c,0x57da0be0a03,0x57e036c2083,0x57da0be09cc,0x834a36c4287,0x47a0c5013,0x5792e194630,0x5f1d4f31578,0x5792e1945f9,0x47a035a39,0x1e3a09863fffa,0x5792e1945ee,0x243734cbc,0x57dba50201b,0x593fd3072f9,0x48feda3b6,0x853e70992e6,0x238bab4ee454,0x1d0ee73059,0x47ea7bedd,0x47df8d7f8,0x57dc8ef5ab5,0x47dc78e24,0x57dc8ef5ab7,0x4a234ab24,0x57dc8ef5ab4,0x6de496182,0x47dc8556a,0x47dc7c65d,0x47dc78323,0x3ac650a,0x47dc78325,0x3ca2ffa,0x47dc78322,0x59e1660,0x47da7c7d3,0x52b4c1e4a,0x5d0535fb686,0x4c149f57d,0x4c146f81d,0x5d0535fb685,0x5968b9bd53,0x47da78f95,0x3ad39cc,0x47ecd1e26,0x4cfcafb,0x1607a9c77f407,0x1204a1c3c06,0x1607a9c77f409,0x1204a193ea6,0x47da6ab14,0x4e7abd11d,0x57da0c6fd11,0x47da6aafb,0x47a0c4d73,0x57da0c6fd03,0x6b62103d1,0x47e6bfe32,0x47db41a69,0x4e7abdc1a,0x47db41a50,0x18951e9b7d5,0x47db41a45,0x3b6c71a,0x47db41a42,0x58aad80,0x47da6ab2f,0x47df75947,0x47da6aaf8,0x57da0c6ff75,0x6b6210643,0x47ab83bda,0x47a0c5024,0x4dcb17844,0x47a0c4fed,0x3a957cd,0x18b8dfb70d6,0x47a0c4fe2,0x1e2e320,0x47dbb8d9f,0x48ff09d6d,0x3bb3d12,0x6b66ec4a9,0x6cfaa2e3a,0x1d128a8118,0x17c43e45,0x57da0be14cf,0x834a36653fd,0x57da0c11121,0xd266c79ca01b,0x47da6b5fb,0x57dc8ef55dd,0x57da0c110eb,0x6b61b17b9,0x47a0363f9,0x57da0be1389,0x6b6181a57,0x5297837e9,0xac15e7255d,0x3a9618d,0x47da6b4b5,0x57d47f3,0x57da0be3353,0x6b6183a21,0x3ac4a83,0x4d1bd042b,0x59939769,0x5ff4112a524,0x88566cabf2,0x57dba502017,0x834a3665536,0x57da0be14f8,0x57da16e680f,0x65f588d477d,0x57dba502024,0x47a036532,0x6b6181b90,0x47a035555,0x5792e134b2a,0x2436d51f8,0x47dbb9146,0x593fd3072f5,0x48feda3b2,0x8356520af69,0x853e7098e02,0x6cfaea569,0x238bab4edf70,0x1d0ee72b75,0x64fb400c95a,0x529783b88,0xd266c7a11c2e,0x57da63cc56c,0x47f821496,0x57da63cc426,0x6bb96caf4,0x529783e06,0x47dae2e60,0xac15e72b7a,0x47dae2f70,0x47dc7894c,0x3b0db02,0x47dae2e2a,0x584c168,0x47e6ef44b,0x47f1661ae,0x57e95a89fd3,0x7ab02a6a1,0x57da63ce3f0,0x6bb96eabe,0x47dab9644,0x3acc468,0x4d1bd07d8,0x59939b16,0x5ff411723a9,0x8856712a77,0x57da63cc595,0x57e7de5ec8c,0x65f5891c602,0x536438867,0x57dba549ea9,0x47f8215cf,0x6bb96cc2d,0x47dac5772,0x3ad8596,0x4a5f346,0x47dab224d,0x47dab2227,0x57da63cb7ec,0x6bb96beba,0x47f82088a,0x47f820864,0x3adcefc,0x47f820859,0x7589b97,0x48ff0a114,0x3bb40b9,0x6bbf66888,0x77d512660]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_3 : LevelNA s12_T 6 s12_d_6_3 := levelStepA_fast (nl := 1321) (nx := s12_x_5) (decHints s12_P 3221 [0xec4c05a4c0e94c30d393c2e0d9293c00,0x3c1d4ceb1e02b4c0d4c2e030dfc4c000,0xae082d4cd90fb4c0d9d9493c5e0f2d29,0x3d593c3e0e4d6e00c4c6a4c0009f4d4c,0xbec4cc74c4ed919f73d1c4c7a4c30007,0xea0019f52c4c8a4c4d90d97b284c1e51,0x6d4c30fb5b03b4dea384c3ea3004193,0xb4d3300470cea000333b4dea3384c300,0x355d84c5484c2e586d4c593f52a57d4c,0xc0b4d793c008d4c30332a693c0053c4c,0xbd4c33303b4dad4c0009d4c09a4c32a4,0x30022d693cdd4cb4d0033ab4ccd4c000,0x4cda2a04c4c32a002a893c03031b8d4c,0x1e2a005c4caa4c3393ffb0002e3000ed,0xc4cba4c42a32a23f6bd1e52b9d4cfd4c,0xc94c559b584c580e4c86bf871f519f56,0x909fd4c50cc4c09f57c4cca4c19084c5,0x83e4c8b794619662e4c7979e0d679647,0x911d0a911d0ca1ca4dd3e4c10918b798,0x81f3b95e4c01919319d96e4ccaca4d9d,0x93a096d30c60910962a6e4c40dbb42a,0x7e4c60980df973a3a4f9f97f9fa70e3a,0x3a0989e4c0983b8b19b95ba9cad9eb48,0xc80d71d71dee4c0de4cbb7098be4c71d,0xd91d7caa93a0f4c33fcb3ade4cf9fe4,0xb9ee4c570c10d10d710d91d91d1f4c08,0x8b095dd44b410d42d1f4c380d10d740d,0x914d960b30deb00cb000130d0beb05dd,0xad9cad9d900fe4c400d90ea2c00af411,0x1a9ca30deb00de4c001030dca30da9c,0x6e4c000e4d11d0011dd900f4c0d94e01,0x64fa09fa609fafa0911d73d1f4c3011d,0xa93a66098882f4c097e4cd94c193454c,0x6e94cd92f4cca0a9caa977b16a96a9ca,0x4c3193b8b193b97ab1b1960986f4c1a9,0x9f4c06f4cb962a4f4c3b40d800eb978f,0xcb41b7a0a4c45f4c1b7a49af4c4b4609,0x9f4c7a7f4c4967a51b7a7a1e1b7abf4c,0x964994554ccf4c10f3c999b996099b99,0x2f3c8b09005c19098ef4c19df4c1b6b9,0x96d9df4c864ca980a971105c11dcaca1,0x4dacb4ff4ca64c9b4b41909205c011da,0xb7bda205c496bb1a3f3c7a491b7a1bcb,0x9096305c6fb709619609096ca109a90,0xbbb1a4902d76f4c03b40d0b94a4c0b16,0xa010ea93bca405c7a91c0d75d7f4c1a1,0x71a911da97ca08505c109a95a4ccaa9c,0xa9ca1a96a4ca2deba9cacaa9705ca9ca,0xa05c7905c011d02d711d0a9ca0a9805c,0xa9b05c0ba902dd93c73d02d7505c002d,0xa93cd98a4cc0de93cd9c0dc05ca9caca,0xd18f205c5c0d605c1ac0dd05cc0d91d,0x3609096609096719f9609096b05c8a9c,0xb9350d38fdb51b7a7a49b64c10d28f19,0xc3093b40d40d10d10d3b942d40de05c7,0x8b193b40d3b910d3015cb978b194b905,0xd8f4c0b0d10d115c19b0d10d3193b40d,0xb40d3b96ba05cf9b0df93cb0da5d2ab0,0xa4c50d0a3c2a50d215c3b40d40db99b3,0xdb5d9f4c550df05c5da50d42dc93c2ab,0x96199aca4c60931d09631db05c49b950,0x9a27d44b199aaf4c9ac64c60910dfcf0,0x7a49ebf9b0dc05c99c64cf9f910d315c,0x4c9b0e7b41b7a9a0df7aabda1b1b7a9b,0x2e096093bd05cf99a415c9a90fda9abf,0x54c6fa2e0960909515c777fb7f97763a,0x66a9a96096888615c099e4cda4c10d78,0xca9a96ea4cca615cca7caa9caa96a93a,0xc15c710d73b40d740dab0910d0968a15,0xb096d15c40da15cb9640d815c40d0eb9,0x15c3bf97a490b4cf9915c7a49e15c091,0xb7763ad15c7ab15c4967a515c7a0e49f,0xc0909125c7954c63a025c7fb777092bb,0x3a625c3a766a98425c098225cbe4c1b4,0xa73a825c3a76a9a9725c717a54c3a73a,0x73a88925c71ca63ade4c2b4c7ca225cc,0x25c77e25c07ee4c740d1e7d25c09c25c,0xc040d925c76740d425cb54c778035c7f,0x5c71d034c8535cbb72b71d435c3a8235,0x71d235c30da25c71d4b4c71dd64c7a52,0xd7a025ca14c9f3c8835c71dab71d735c,0xf93a63a2e0963be25c76f7a2b725c671,0x5c3aaf3c3e0960909a35c73a3afb73a7,0x45c10d6888c35c0910d9960e99c54cb3,0x274ccaa9a93a8145ca97b3acf3cca090,0xd10d8b910d76445cca345ca96cac35c,0x10d6545cb9345c19640dd35c40d740d4,0x491b7a3bf9645c6bf9f35c474c6b09f9,0xa6fa73a3e0967a8445c4967aa35cdf3c,0x90ef9fafa73a4e09f973a3a4f9f9fa73,0x64b7773a3e09609f9f9845c7745c3a40,0x945c749b0e99f9f9775e09f97774cb99,0xccac45ca977b3aca09b45c6f9f9a45c7,0x1de45ca96ca945cca791da9a97b3ad45,0x7f45c40d10d42d3b40d775b0910d6ca9,0x640d42de45cb9640d845c40d7b93b40d,0x963a69b3a055c7717773a7f9712d709,0xa1b2c91d355c3a77b1f98155c3a71e3a,0xcb3a625ca2d10d720d91d09673a825c3,0xc7b9b97655c1e78455c370c1f98cb4c7,0x3a3af9755c0a9e54c7925c7a15c77455,0x4cf9eb4c91d234ca25cf9555c498855c,0xb15cc0d1b055c7a4949f6f8a55c91d13,0xc55c3a7a9a9755c61da9b14c004c2bab,0x55c711e73a791d7caa9d55c7a91fb73a,0x713a3a8f55c3a73aa93aa9145c73a3ae,0x4c7cb3acb2ca2dbbf265c7caa9165c3a,0x73aa93aa9cb3a3a8365c1370c855c8fb,0xc2e7665c7a93a73a91d71f93a565c3a7,0x7f02d78865c702d77765c0b91f4c7345,0xa91d8a65c0fbb97a97e45c02d7365c73,0x4c91dc0d91d465cdbf8c65c91d7caa93,0xcc0de65c91da65c61d4991d2c4c91d57,0xd445cc0d1b8d55cebfc0d8075c91df65,0x2d3a09093a62b765c61d3b49870ca991,0x967275c77b13a73a3a9b3af9f93a3a1,0x10d575c3a096475c77737f9375c3a777,0x3f910d8774c710d104c10db0dd25c80d,0x942d974cf9675c10d77f9675c10d665c,0x45c50de25c0b275c7a49775c42d674cf,0x5c777875c7b9b9765cd1db9c14c204c5,0xc75c42d77b75c40d7b9a75c7b93fb797,0x77f75c7b97e75c77d75c733a7710d777,0x7e75c10d875c10d185c740db9085c773,0x10d385c10d285c865c310d10d035c42d,0x910d42d334c42db0d135cc15cb0d485c,0xf91e7b9742d7585c42d965c655c19cbf,0x2d285c685c740db9a70c72b10d742d73,0x5cd1d4942d434c42d50d235c42d585c4,0x5c50d985c42d885c50d6c4c785c42da6,0x1d5b49b70cb942d335cd15c50d1b1ba7,0x34c10d7f9534c096435c31db65c755cd,0x535cf9685c370c855c47c4cf9a74cfa5,0x10df9f8ff910d9b3a10d404c09610d9a,0xf910d9a635ce15c9bf910d10dc65c499,0x10dd65c955c4cb99f8f0ef910da85cf9,0x9b097ac85c7ab85c3bf9496bf9f9570c,0xf14cd85c7a49735ceb1ef9885cf65c49,0xa49645c9a835cf9f9985c555ca55c4f9,0xf9675c5b075c4f9f14ce85ce14c604c7,0x75cb55c40ef988f85c9a935cf15c9b1e,0xa1a18d06dd8b09d908d8b09585c295c1,0x130d11b3c8395c81d395c86db63c7bd1,0x30d100130d495c08d16dd1b3c090a9,0x18d8795c1130da9a9695c01595c625c0,0xb518d1a7bd8995c1a1acb51b1a1a695c,0x40d02a40d040db95c003bb5725c151a9,0x8b093f4c4c95c040dab092b3c40d8bd0,0xa8f95c7ae95c48c4c30d7ac7d47ad95c,0xc76f7a9b099df7a3b99dbb1ada7ad0d7,0xa5c000b30d2a5c00101a5c0909009c95,0xeb0eb030d30da9130d0e091a5c790983,0xc40d08bd006a5c2e030d30d5a5c30d0b,0x595c19a5c0987a5c00260c5b090005a5,0xd9c4ccb51b1a30d7ad0dc7d8aa5ceb0,0xb99d8ea5c5da5c1aca5c7a7a5c0b71d3,0xa5c576f1a360c6b0bcb51a4a5c7ad0d3,0x5c5159b564d51b7a82b5c454580b5c48,0xc191911091bdb0191e11e09609eb5505,0xcdb00191b40411411fb2a3c6090184b5,0xdb0192e188b5cdb01911186b5c191155,0x7b5c54b5c14198ab5c191911255c305c,0x5c11a24d1a1a495b5c1a7a51a84843b4,0xdf17f695cd91151a07f44595c9b51a35,0x410cbf0bc4cd9a2dcb5cac4c8ddcb5ce,0x7f07fd073d3b40d0db5c319cc4c1bb2c,0xd91b2bd901d91d9eb5c0455c2a173d02,0xfb5c0019eb5cd9555c41abe6fa1fdb54,0x655cd973d03c2c0abd00db5c09bb95c0,0xd5fbf2aeb5c7a5c0c5c1c5c002a00c5c,0x1d047f5d7d55abc95c2e52c5c552a573,0xd9511a11d0a9ca48b4d931d795c755c6,0xc57f13c5c195baa5cd91c5c1855c409f,0x24f45b194c5c9acb3b895c52b111dd04,0x5cd90955c05d9d911d5c5c7c2c9bfbbd,0x7b846b2c4da5c7b1ac0d1a3b496c5cf9,0x9a55c4d9124c5c0d7c5c4d931d995cd9,0x4c1afbf04c0cf1a8c5cda3bea5c2c5cd,0xabf8fd4adda9c5c9adb4ba95c0e8b412,0xc01010011e01000c5cb55cd98ac5c1cf,0xa91cacadc5c11d0405c09d9cc5c07b3,0x3c5a3c0073d3a3cec5c2e0a9cad9a9ca,0x3c1d5ca9ca0d5cd9fc5c505c06f4c19b,0x5c583d5c30d2d5cd9ec4c30d6a3cd94a,0xd5c00fc5c605c7a7f4c1343c5c0d1adc,0xdcaad5c088d5c0097d5c30d6d5c01005,0x5c30dca5d5c8cd5c09cacafc4cbd5c30,0xd0e5c09fd5ceb0eb030d30d18b3c1bbd,0x1795c825c0001100ed5c8b3cca30d30,0xd4cca2e5cca00ea9fd5cca7d5c71e5c,0x25c3e5c10002bcd5c05e5c2e083e5c09,0xddd5c89e5ceb0130d8e5cca86e5c009,0xc30d6e5c30da25c30d1d4ccb51a1e5c3,0x25c4e5c11b9b59d5c58ce5c51a30dbe5,0x91e1ee5c015b31d0001ca7e5c576f1ab,0xbee5c1f5c1d910f5c0fe5ca962e00ea,0x5c051a3b4919b5c0d1a2f5c1a7b9b5d9,0xe15e55c55159b5c0d585f5cd95d9583f,0x4e17f5c0caca090ab3cca00d9ca001,0x9ca03e18af5c009f5cca0910008f5cca,0xf5c0005e18cf5c0f55c15e0bb3c8a3ca,0xaf5c1d911d8006c00065c705c110008e,0xf5c1a7f5c550e1a7b1ad9206cd9df5c5,0x3d4c1306c2d4c306c9b5165c1a11ab,0xd9406c11d0265cdb011000a9ca010001,0x365c01c5c11e002d3a3c0506c004d4c1,0x1bb1e5c406c5c0d4a3cd901d91d9606c,0xaca40d9d900d9a9001e1606c465cd9d9,0xe1d9d900706cca41000d9d9004e1d90c,0xa0ca10d9d900565c805c41000d9d9005,0x1da9ca10806c0ca09a90eb3cca000d9c,0x11d00d9906c0665c3d911d00011d2e01,0x58f2e5806c9b5a06c55d973d5d9906c,0xc3011dfb3c011d00073d11d00765cd1d,0x6c865c3011d1e011d00811d00b06c905,0xd9a3c0506c05e5cec5cd06c11d011dc0,0x73d11de06c73d965ca05cdb0d911d73,0x5606c6e5c5e06c73dc06c02d73d073d0,0x6c73d573d19f573da65c0b61d73daa3c,0x5cd1d561d5015d57e5cfc5c5b06c55f0,0x95a9cb11d48f1016c11d9b9e5cb65cb0,0x6c5bae5c1d5cd9011dc65c405d9c74cd,0xc05c4d90c74c0ed911d216cd9d911d11,0x9d919b51a8316c0e1a2ed9e4d11dd65c,0xdc0d4a9c0d51a516c3d5c0ed95e65cd,0xf06cc]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_4 : List (List Nat) := decSt W_tab 313 [0x1d128ef847,0x17c8b574,0x47e5e7ef6,0x57da0be3f8d,0x6b618465b,0x57da0be5456,0x6b6185b24,0x47e2bab74,0x57e036c207e,0x718c6274c,0x47dfa56a3,0x6b61817e5,0x57dba502019,0x8356520b1db,0x853e7099074,0x1d0ee72de7,0x55ace8b3b,0x5792e1680ca,0x243708798,0x47ae50d4a,0x47b1ddb88,0x57a420d35b7,0x357673c85,0x3aa3eda,0x1388c6bc0,0x5792e169593,0x243709c61,0x4dcb170f6,0x47a04167b,0x51ca9f149,0x5f1d4f31303,0x7aea4d19d1,0x4e0593dc0,0x243705922,0x47ae09137,0x4e0593dc8,0x1d9f4c2,0x47a04c2e0,0x493957086,0x24389b91b,0x30527bc10,0x2187109aa9,0x57dba502069,0x57e9d08a4f4,0x57dba5076e4,0x5c0aee39c8a,0x48feda3fe,0x48fedcad0,0x6b6197a77,0x6b6197bb0,0x853e709f244,0x6b6186fed,0x9691aa40037,0x853e773aea7,0x6b6822c50,0x5a30ef5cb69d,0x853e7099de7,0x238bab4f3c5c,0x6b6186897,0x238bab7eb31e,0x6b647df59,0x1d0ee78861,0x22c87e99b48,0x1d0f16ff23,0x49d66fb970,0x1d0ee737af,0x6d37767c8,0x1af031b8bd,0x47dbea99b,0x57dbe1d4ea3,0x6d3775571,0x4976298fe,0x59d178d04cb,0x262ce70b99,0x57dbe1d59a0,0x47dbea997,0x593fd4878e6,0x49005a9a3,0x8588cf4e683,0x6d3776072,0x238bc8ae2319,0x1d2c466f1e,0x4199c49fca64,0x48e25cdc6,0x488c37e22,0x6c4d83480,0x313fc40d46,0x4d39a0148,0x3c209de51ad4,0x57db022854c,0x6c57c8c1a,0x5e5b9f5df,0x57db4e0d2db,0x48e262348,0x57dafe6b9a7,0x4892c0a14,0x6c540c072,0x84d418b7b40,0x48e25cdb7,0x488c365bf,0x1ae1928575,0x51fc3d6c4df4,0x51fc487cff9c,0x47db2b413,0x488c36bcb,0x57daf7e1b5b,0x6c4d82229,0x57daf7e1549,0x846ac3a4e5c,0x4889e0f9b,0x58b36e751ce,0x488c365b6,0x58b36e751c3,0x144c415891,0x57daf7e2658,0x47db2b40f,0x593fd3c835e,0x48ff9b41b,0x846ac4f337b,0x6c4d82d2a,0x238bba0eefd1,0x1d1da73bd6,0x5acabbe5585,0x35c1185c53,0x57dbdf82044,0x57dbe0ce6d2,0x59416c718ee,0x8585f71c507,0x85878d888a5,0x23aaf47fcce1,0x4199b5e45d36,0x5ac922c41a4,0x4199d32e9367,0x41b02be8c583,0x5a30f304871a,0x6d366f62f,0x6d4d53592,0x48e37a6e8,0x6d35b3c8e,0x49e95f8b4,0x6daaaaf12,0x4975b26df,0x2623cc83b2,0x313fb800a8,0x4d38df4aa,0x3c208f29ada6,0x4973d4154,0x57dbe8300aa,0x57dbf7c9503,0x59417520f56,0x859093e21bd,0x85a3a64828e,0x23ab9e671209,0x73ca51ad00a,0x22aacdc2044b4,0x59da9c50476,0x59da9c5046d,0x2f5facf4b160,0x6d3eef7c4,0x84d32d00e12,0x6ca466c2e,0x1d23157ada,0x9a47aad449,0x1c14233865a,0x48e31ac11,0x16083f4f,0x1af01557b7,0x5ca5ce02f,0x47a07f891,0x1ad2d71847,0x25ff3e9847,0x1af0214724,0x1608490b,0x47dbe92b0,0x51fc39c1926e,0x8585f3786bc,0x57dbe0cde42,0x59416c7105e,0x85878ce1095,0x23aaf47554d1,0x8586a2d6e81,0x65f58a53638,0x57dbe0cde4f,0x4974647d5,0x6d35afe33,0x4974637f8,0x59cf4da6475,0x260a346b43,0x593fd4861b0,0x49005926d,0x238bc891c213,0x1d2c2a0e18,0x57da0c2a81b,0x834a911d11e,0x57933bed490,0x47a07f888,0x57933bed485,0x24918db53,0x57dba5023e2,0x47dbb9511,0x593fd3076c0,0x48feda77d,0x853e70e3135,0x6cfb3489c,0x238bab5382a3,0x1d0eebcea8,0x8585f378311,0x57dbe0cde44,0x85878ce1307,0x23aaf4755743,0x470c3aaa0ff2,0x2e75136ed286,0x59d5035ea54,0x25ff3e8d46,0x59d03721d12,0x497522eb1,0x2e945197dce5,0x2618d51d3c,0x57dbe0d3167,0x5c0aee6ab0d,0x59416c733d4,0x594184d337e,0x8587933b8d2,0x5a30f31974c8,0x85878ce207a,0x23aaf4a0b017,0x5a474bd3a6e4,0x23acd17646f1,0x23aaf475610b,0x57df12553c0,0x59449f44c6a,0x896f1b5b7a3,0x23e986c3bf7d,0x1b23399446,0x57df12e1afc,0x7068821ca,0x4ca6a7487,0x5db7c286f4c,0x649182761a,0x57df13a0a69]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_4 : LevelNA s12_T 6 s12_d_6_4 := levelStepA_fast (nl := 1321) (nx := s12_x_5) (decHints s12_P 2191 [0xc0d716c68f613c1a616cab8bce5cd9d9,0x16c3bde5c4d5c1ed9906ca06c075c4d9,0x609009e06cc16c175cd05c40ed98888,0x16c19005c00904d16c6100db01c3c096,0xc1ada7af16c4f74cb4d49b1909ef4c4e,0xc4da806c7a9b09014c7a7a9dd1b7ae16,0x49eb1a1adabb5c1a026c4541acb196b5,0xb42c3c609051a275c1a11a9b51a64d1a,0x4126c1934126c30b5c0375c333413031,0x60900555475c324d5551b7a5226c545,0x2a32a326c193c5c0575c001b434100db,0x43da114cda1df67f42a326c1a1b1b2a3,0xa2a5db5abdb51932cf43192a906c675c,0xcd2c42a226cdadbda93f59b4db53cf5d,0x3001934e192aa06c775c419db5da426c,0x826c198626c0e05c092a526c04c3c000,0x50d5726c5b4d8926c2ab4dda4bda40d3,0xd193da3c30019b06cf05c7bda39fdda,0x600b9019b93da3c319da3c3b9b26c03b,0x550d552a52a0bb26c32a3d26c0c26cb9,0xc00b9b96db00b9b90005ebb555b49355,0x2a00c75c015c4db002a2a0004e198e26,0x555236c5136c4bda2a5e26c3036c192a,0xe8f3336c0bb5d75c9b53555daf26c50d,0xc3c02a8bdb0336c0333436c30e75c193,0xc3b40d03e8f319e8f30536c040d5b095,0xa52a1b436c32a38636c0f75c30db06c3,0xb40d00191932ebb55085c535536c1e52,0xc550dda332a2a32a8836c0185cdb0303,0x9c06c285c2a2a353f436cdab26cda936,0xd06cb0db0d192ada3cb0d0ea3cb0d191,0x192ae8f834cb0db36c87f3cd1919a36c,0x6cdaa36cda1e2a32a2a8c36cfb5c485c,0x6c0c5c585c215c46b192a97fb6dc8dd3,0x2a2a3192a040dbb42a019b9002a333e0,0x50e2a01c5c685c4052a53b40d863fb1f,0x5da0e2a5785c2a2a31e58e36c1e5a26c,0xa2a2afd4c52af06c50d50d4b950d550d,0x4eb5c2c5c985c42a50d046c8a7fbdd5d,0x6c1ac7f1e4c5fd8146c790e4c146c05f,0x919afd482d446c4ed5084c346cd7f534,0x4ed82d19216c315c646c7b19546c82d1,0xc019b1d0e1b4b1d546c5cf5ed8746c9a,0x49584449490e72d4b1d195c5c946ca85,0x956549495844982d82d451aeb1a61a49,0x5f7bdacb4472d490e72d4a46c25f4554,0xcfe2c48a46c79046c7c5c7a6b09843c1,0xf2c555d85c35424d551b7ab1db1d4c46,0x9d46c1a0e82d4da3b482d6cf41ac46c0,0xe46cbb716c7a6b09414cda7abfd447a4,0x1a24d51a1aeb1aeb1a0eb1d4da3b4b1d,0xf46cd8d82d82d451a1ae85c1224c5844,0xd256ca16c415c156c19056cda9a35f,0xd4dadab16cfb19da456cda356cda9aab,0x6cda5b056c3f2c37d8556c9ad8db1db1,0x6cdab56c4f2ca56cac5c956c095c1985,0xbda93fda4bdadabc5c195c19856cda75,0xc16c295c19daa56cda256ce7fc56cdad,0x5993d5990d70d5a397990df0d93d893d,0x5985d85d59859597940ff0d5993dd56c,0xf56c39e56c2c9193d222c9108dc9166a,0x18d90d70d85ad0d5a066c5a5918de56c,0x6c580c580c293d0ec4d85990d9bd0d39,0x5bd0d20e45d366c597b59166c266c216,0xd70d79e3df0d0b5a66a59795aa3fa3f,0x93d597993d266cd4dd4d39d56c93d599,0x3d93d7993d2f3df3df56c8597944df0d,0x4dd4de56c93d79e3df0d93dd0d93d599,0xcf3df3d066c93d7944df0d93d79366cd,0xb80cb80c00079f0d00a0dd0d570d166,0x66cc80cc80c01f1db3f466cc80c00f0d,0xc70d70d1e80ce80c5f0df0d794bf0d5,0xd000f0d0f80cf80c00079f0d00566ce8,0xc52d8650c666cf0d0090c090c1e079f0,0x55d0d1a8b66c79a66c54b558866c1766,0xde0d50f106d66c650f50f2e15a0d556,0x62d0f0df0df4d0f0d06d66c0610e66ce,0x52d0e0de0d0001f0df66c62d36f36f0e,0xc52d650c650c6650cb3fd3d0b3f0076c,0x6c5d0d79f0d79f0d6a0d276c4bf0d176,0x4985d5a0d580b176ca0da0d70d6a0de6,0xc790c00081d36f008576c08590c0f4d0,0xf1df66c00c4d0876c550c000776c0590,0x6cf0df0d798a76cf0d976c550c550c00,0xd1c76c30d976c85d85d776c00e85d547,0xc1b111990c10981d6a152d650c0c4d28,0xa90c008d76c990c1f0d8576c0990c990,0xc90c01a90c650cd76c8a90c0d3d0f76c,0x6c81d70de76c30d186c28d11086ca90c,0x576fd90c9bd0d70d286cd90c70d70d77,0x70d0e0d061086cd90c9bd0d1d90cd90c,0x386c52d0152d0e0d52d06be0d00a3f55,0xdf1dab466c580c580ce0d0e0d52de0d,0x486c52df1d586c0486c580c580cf76cf,0xd0a3f5386ca3ff1dbb976cf1dab566c,0xd6a6a79a76c70d66a70da3fa3f086cd,0x6cd4dd4d79276cf0d8d4d766c14bf0df,0x61e0d966cf0d586cd4dd4d1b76cf0d37,0xd186c0476cf3d79f0de0d786cf0d476c,0xdd0d792ef0d79a0dd0d79f0dc4df3df3,0x6cd4dd4de76cf0dd4dd4da66cf0d3bd0,0x3df3d886cf0d79f0da0d70df3dc66c68,0x86c595acbdaa3b486cf3df3d286cf0df,0x6c2929ddd5985a70d39c6d90d70d5a8a,0x2929f1faadbdf3d59aa5ab9d1b595a98,0xa65f90db86cdfdf3db86ceddd4da86c,0xd5ab86ce7d295aebd8b59c9d8b595929,0xf0d93d893d5990d0b5a70d5afbd90d70,0x6ad290e8290e6ad5990d70d5a397990d,0x70d293900f90d70d295a5a823d01d01d,0x86c01d06d2c901d01d0e06dc86c5990d,0x6c90dc5d293b90d290e90d23d90d23dd,0xdc86c22a0c2903d03d10fd8bc2a0c2d8,0xc594a0c7b2a5fe8bc4a0c595903d5903,0xea4d23d01d01db3d290e8290eb3dd86,0xc2aaaae86c23d01d01da4d29991e829,0x909bcd4d03de86c25a0c7b272ff8bc5a,0x29839bcd4d2929bcf3d598b5919bc595,0x9bc580c289bc6a0c2979bc29859bcf3d,0x9b9bc90d31d90d59a9bca3ff86c03d29,0xbcf7d9b90d88f86c90d90dc931d59292,0xc2f7d63d0e59296c595af7d595913fc9,0x9f597a0c59aa5996fd9bc7a0c0e59096,0x93a6f60d85d0e598a0c396c597b0a592,0xd60d0e599a0c496c599a0c85d5985d5,0x2b25bfe9bcaa0c2960d595960d0aa6f6,0x2d8aa0c36f92d20baa0c2992d55d292d,0x6f29596c3e2b6ff9bcaa0caa0c55d229,0x6f0abcda0c8b0e5992d59592288aa0c3,0x2901d999962d9962d598da0c7b85959d,0xa0e4bb0d0e01d696c0a01d01d9901d8,0x9f23d8896c23d796c01d22d0a990e01d,0x796ce9d60d299985d85d696c290e60d2,0xfa0c290a23f2abcfa0c0e59a96c5903d,0xaa0e596bf3abcf7dd56c8f7d59796c59,0xcf7d599a2c4abc2ef7d59896c88f7d59,0x596cf7df7d496c63d59296c592929cbb,0x2ea2c5abc1b0c3941da96c59996c63d2,0x907fe3de6fe56c01db0d92d281b0c7b2,0xbf066c2944d6b2c7b5a9bff56c2944d5,0xa24b596c39bb2c392cbf217f3b0c39a,0xb5ac96c0bfb03d395b0c27f6abc4b0c,0x96c2b3b0c293943f7abc3b0c2992d22b,0xc88b0caa92d3c2c8abc8b0cb96c0a22c,0x247f9abc843d1e59fbfc96cd96c22d96,0xaabcdb0c92d298db0c5957f8bb0c595a,0xc298db0c92d0cf92d28db0c7b8597c2c,0xeb0d01dd96c8db0c2992d1cfbabcdb0,0xf96c01de96ce6db0daa23dc86c580c0a,0x50d5949b9a3f43d0e50d7b8bd86ce96c,0x96c3b90d90dc931d31d896c90dd4d95d,0xd290e9a29f23df96cc931d29996c23d0,0x23d90dd4d23db0d13d9a299929f23df3,0x9a23d0a6cc3f31d2923de1d31d31d23d,0xe592cf2967fe96c13d9a2923df3d290e,0xb0a5987faa53f0a386ca3fcd2c593cf0,0x66c8d96c0c0c29aa97fdabc0c0c166c2,0xf86c8590a6e2ceabc1c0c5903d5963f2,0xa96c5903da7f366c5903df96c21c0c29,0x2bc96c1c0c2903d43db7ffabc1c0c03d,0xaa5cff3d59296c1a6cd7f591a6c5ac7f,0x3d6cf5a2a6c0f2c2a6cfe2c290bbcf3d,0xc3ce7f591bbcf3d3a6c4f2c3a6c3f2cf,0xd59aa9a590d3cf3d9a8ec3cf3dbaaad,0x3c4a6cba60d5960d692929ba1d3c60d6,0x90d70d49393d3c90d70d5a5a5a6c592d,0x5d3c6a6c696a6c0a23aaaa4d3c0a3859,0x3cd4d50d595b4969596d3c50d50d59ba,0x59297d]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_5 : List (List Nat) := decSt W_tab 313 [0x4902f6674,0x8970b090c44,0x238bfbb5fea2,0x1d5f4e4aa7,0x5ac8eafc9fb,0x4195900045c6,0x5a2c756e5a07,0x6b5d89461d,0x1ad311443d,0x834b033c49c,0x593f9979ce5,0x2387457125e0,0x57df307fd63,0x594115a500d,0x8993fd71fee,0x23a4527e31c8,0x2dad29a66d6,0x5797ade90a3,0x3225531292e,0x41b020fa55fa,0x5a30e8161791,0x35e3cdfa0b,0x780fd6f45,0x544dfc202,0xfa4aee317d,0x6400bd277ef,0x5f671b4f5a2,0x316e2a5e12,0x313fb80111,0x48c4ed1cb,0x9a4969cd06,0x9a371b5992,0x4f6480e5f,0x9a33738f32,0x1d230c8a09,0x1d0ef1a399,0x5a450c172897,0x9b1f421b01,0x4bc8c1e83,0x539cab4ee1,0x48e22b86a,0x9a478e7343,0x9a3373a3fb,0x1ad2d798a8,0x9a479a62b0,0x1cb1abc9b0,0x6ba4d1601c,0x6b59e778f5,0x20eb06fee781,0x1aec7386e3,0x20eb193feb9e,0x18a1b839c6,0x21871b105b,0x57da0c87d57,0x593f9979cde,0x834b0339142,0x238745711d51,0x57da0c87d28,0x85e82b04dd04,0x85e82b04dd3f,0x6b62283f6,0x5793ae02438,0x2d4171e9093,0x5f65f67f98b,0x2d4170b2b5e,0x59884020d99,0x29148194f1f4,0x57da0c87d29,0x593f9979cf3,0x59439901d13,0x834b0335904,0x2387457136fe,0x23d57c45de1e,0x5a4740e5375b,0x57db3098174,0x5940bd8a0fb,0x84b01b198b7,0x239d96ef24c6,0x57db3098145,0x85e83d45e121,0x85e83d45e15c,0x6c8638813,0xa6c815f8d817,0x11c2e721a2600,0x58f8c5e2bad,0x1e1dba35aea0,0x84b01b12490,0x239d96eef8c2,0x1e1dba2546cd,0x18a1b82ec5,0x57db3098146,0x5940bd8a110,0x84b01b16079,0x239d96ef3e73,0x2a5b6c9975bda,0x239d96ef028a,0x834b03357cb,0x8fb8125747d,0x23ffdf8e6334,0x8b1c279f1fc,0x57a9ba0cbe3,0x3b0fad2b1,0x5793ae016f5,0x2d4170e6370,0x2503a1dc3,0x9648850e6c2f,0x5793ae094ac,0xf5e98f66eb52,0x5793ae05c6e,0x9bbf6fb45b99,0x5793ae05c76,0x9bbf6fb46561,0x5c0ab958d71,0x594cbb94e6f,0x49099898b,0x593f9979d3e,0x5a2ce4ec410c,0x238c7d7ae5c1,0x248830a3379a,0x1de11331c6,0x5a2c9da4270d,0x4a00886374,0x2387457192b1,0x30bfc62132c,0x240457b7cff6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_5 : LevelNA s12_T 6 s12_d_6_5 := levelStepA_fast (nl := 1321) (nx := s12_x_5) (decHints s12_P 680 [0xd4d9a699a4a6c9a69aa298d3c9a9af3d,0xa5a6c9aaa29bd3c9a9af3dad3c299d3c,0x86c3bbc3e3c5939986c2bbc2e3c6a6c9,0x9ba59baae3c884c0cb86c4bbc4e3c5aa,0x94bba59ba59ee3cc2d7c0c59ba80b695,0xb04c294a04c294904cba5969c2d3bba8,0xcecbcf04c4ae04c4a6cdcbcd04c594a8,0x24c4abb314cba214c6a6cfcbc114c5a6,0x2d595a90d70d0b5a5a224c90d70d21d1,0xdb0d85990d70d2939424c90d70d5a5a9,0x4c50d50d595903db0d2b0d29aa524cb0,0xdbc0c1e028e8f50d5950d7b85962,0x2901d829b3d01db3db3dcc0cf80cf80c,0xc0c5b4a064c8ec0c1e2dc0c01d01db3d,0x8ba592d0c59aaba364cc2debba590b8e,0x9c0d59c0d7b859464cc0dc0d5959bb1b,0x50d5929ba4d0c0a23290a22564c0a322,0x4c85d0c0e5950d5950d296959664c50d,0x5993fc2deb898ababa8598bb895959c7,0xa9d0c59296cbbbc084c6959c2deb890e,0xd0c1e0c2d85dba59699b60dad0c5959b,0xc0c00debcc0c87a6c590c590c03bd0cb,0xd0ef2d01d85d85dcd0c7a6c385d85d5c,0xc1e593d0c599a6c01df2d0a20e01d74,0x929baba599a6c59ed0c7b2b84c0dbced,0xaaa6cc2d59cd0c296959d84cc2dcd0c5,0xc60d290ac2d85d2960dc2d60d60dc2d9,0x59094c1dbcfd0c59396c59fd0cc2d9a6,0x59ba9a59aa6c59859fd0caa496c63d59,0xba0bba60d5960d692929ba194c60d60d,0xbac2dcd0c6959ba59ba494cc2dcd0c59,0x6c5963d59dbbc590e0c59c94c80e0c59,0x59596cebbccc4c895959280e0c895949,0x4a59282e0c890e5909f82e0c59894a1e,0x6e0c1e598bbcb4a219f84e0c2e594d4c,0x86e0c89a96c597e0c3cbc596e0cfd4c8,0x7b5ce9591b82b5c891b5cba0b5c89859,0x70d0b0e5abb5c90d70d21d59ab5c6b89,0xc96c5cbceb5c2b96c4cbcdb5c595a90d,0x892c5c591c5cd96c6cbc0c5c826dfb5c,0x888c5c89ba6c4dbc5c5c594c5c593c5c,0xb85f5c4a4f5c593f5c4abc5cca6c5dbc,0x70d0e5ada6c59006ca3d4adf5ca3d594,0xc9b13dd2d206c5990d70d5a39106c90d,0xc8ce0c859c06c2a06c591b606c28406,0xa59116c59016c4a8ce0ccb4a2e06c8ce,0xa888026c21dc16c5913dd2d80b616c4,0x50d5b49e95959f26c50d50d59e26c21d,0x9236c8ee0c5959136c8a59036c5b6959,0x8a28736c8a690b436c598ee0c5ae9595,0x3daa746cf3d1a6cacbc4bd36c21b936c,0x2949aaa9aba6c9a2aa0ad29846c9a9af,0x6c556cf3de46c2a6cbcbcc46ca3d946c,0xfa6c9aca6c9aaa29656c9a9af3d0adea,0xce9ea6c7dbc856c81f0c3a6cccbc756c,0x6c8dbca56c0b6c956c29421d0b6c81f0,0xc56cfa]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6 : List (List Nat) := ((s12_d_6_0 ++ (s12_d_6_1 ++ s12_d_6_2)) ++ (s12_d_6_3 ++ (s12_d_6_4 ++ s12_d_6_5)))
theorem s12_l_6 : LevelNA s12_T 6 s12_d_6 := (LevelNA_append (LevelNA_append s12_l_6_0 (LevelNA_append s12_l_6_1 s12_l_6_2)) (LevelNA_append s12_l_6_3 (LevelNA_append s12_l_6_4 s12_l_6_5)))
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 1325 = s12_d_6.length := by decide +kernel
def s12_d_7_0 : List (List Nat) := decSt W_tab 313 [0x47da6a426,0x58883052f,0x47da6a490,0x3498da57e8bc8,0x47db29591,0x3c2092c858da,0x48e19bd65,0x51fc3d603da2,0x47da6a417,0x47da6c84a,0x47dab4459,0x47a037789,0x57da0be2719,0x6b6182de7,0x47db2958f,0x47db29583,0x57daf58c5d9,0x5ac92203afb,0x57daf58ce68,0x47db2ade7,0x3c2092d44a99,0x47de26b93,0x3e51868,0x47dcefc96,0x57db4e05eb7,0x48e25af24,0x51fc3d6c2f61,0x57daf58b9a1,0x47db29920,0x57daf58b9a3,0x4889e0a10,0x57daf58b9a0,0x6c4b2c06e,0x47db2957d,0x4a40b8daf,0x47db29584,0x3ac53fb,0x312d74003d,0x47db2c658,0x3b5732d,0x47db2b673,0x47db71b4b,0x3b9c820,0x430e19b345,0x47db29575,0x3ac53ec,0x3ac4a3b,0x47db29577,0x3b5424c,0x47db29574,0x58928b2,0x47e21349d,0x47da6a420,0x34c491ad1885f,0x4c4f1b768,0x47a1245dd,0x3c2092c858d8,0x48e19bd63,0x51fc3d603da0,0x47da6a40f,0x47da6c5d8,0x47dab41e7,0x47a037517,0x57da0be24a7,0x6b6182b75,0x5d4cb89282a,0x47da75618,0x5d4cb8930b9,0x3c20da136c72,0x5d4cb9989e0,0x4c4ff2b85,0x4d738b766,0x5d4cb891bf2,0x4c4f1baf9,0x4c4eebd99,0x5d4cb891bf1,0x5de0e322bf,0x57dd78e86b5,0x47dd378a9,0x5f88cd48210,0x4e2301ddc,0x57da0ccf564,0x5ac9214492e,0x57da0d76c3b,0x57db4d46cea,0x48e19bd57,0x47da6a3d0,0x47da6b72c,0x57da0be15fc,0x47dab333b,0x57da0be15fe,0x47a03666b,0x6b6181cc9,0x5fa587ff38bb,0x5fa5ae640cd5,0x47da819b8,0x47ed318e4,0x4d5c5b9,0x5fa587ff2c83,0x4e3a813d12,0x5fa587ff2c85,0x4e3a7e3fb2,0x57ded7d5fcb,0x47de568ff,0x3ac7d79,0x47da6df7f,0x129d571fc3cf5,0x4a408966d,0x4a40b93cf,0x3c2092c864f6,0x48e19c981,0x51fc3d6049be,0x57da0ccf55a,0x47da6afd6,0x47da6a3c5,0x47dba1295,0x47a1245c5,0x57da0ccf555,0x6b626fc23,0x47da6a438,0x3c20b92d3910,0x4a418f823,0x5604d3829,0x5ac92144924,0x4a40b83f0,0x4a40b8797,0x4a4088a37,0x47da6a3fb,0x5ac9214491f,0x35a76e4fed,0x57e45389c0a,0x47e2d2a36,0x3acb829,0x562211e92,0x312f44f7f3,0x48e19d210,0x57da0d76c31,0x47da6b865,0x47da6a3d8,0x47dc4896c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_0 : LevelNA s12_T 7 s12_d_7_0 := levelStepA_fast (nl := 1325) (nx := s12_x_6) (decHints s12_P 4229 [0x8e5d33111e093331e11e091094b40e09,0x191961191112d09619091b1909090009,0xe09807d1edb0165d4b4db019db0db01,0x956d72d00111e090001e11e0910e1b19,0x972d72d0109094e01616090911e0900,0x1878d0066111090002e62e1791109011,0xe03072d72d0188d14e01e1609120d410,0x9366d72d1e017d5b4e099ea1e05b0443,0x2d72d0035d1e01609080d4400904b401,0x910e4b40976d0e093096090939f0e097,0x4f0c0966898d001109096090001e11e0,0x7d788d3a73a1b0e0965d0e091e609666,0x104e161116118875d72ad3a0909660b1,0xdb082cd002ada91161000a9ca00d911,0x75db90060003b40d0b902a1e080f2e03,0x83ed72d04ad1609824f72d44b4890f00,0x72d1a1b7a78dfb4472d56d72d1a1be5d,0x4972d8c8d472d1b0b2b98d72d66d72d5,0xb7af5d494968d546d1a84ed72d5ad72d,0x10999f527d1ab5d49a8d1a672d51a1,0x9098d8d0066000090003e63e06b0009,0x77d8b79857d3e679888887ad00986ed1,0x1a1d8ad1e01161611097ed798e8d6688,0xcad08b11a1d0a1d8ed1933017cd0179,0x96000db03007cd0112d9ad6060009001,0x16161109dad0012d012d6b0012d9ed61,0xd09b11fa04f8d1e07910101fa4cd0011,0x41efa001fafaaad0efa00fa9b1091ea,0xd0120d86d7909d0fafab0f1fafa798cd,0x20dfad020d791620d634f790920d7920,0xbd6b0aed6b06465f0c7920d49cd7920d,0x3330313de6797916d20d87d20d790,0xd3fad0035e68acd1e3006696d3334333,0x8ed5f0cccd4f8dde688c0f3bcd066819,0x874f66798e0f197b19d38db9cd790b0b,0x19957d5b05b000606000900dcd798888,0xd005b0996b04e0f996b99330606333e0,0xb0aed798cd000999967d0e5b0005b0a7,0x9fed09999eed09999499e9f0e9919d35,0x179680d694f790980d7980d0080decd7,0xb0646b7d7980d4791996d380d79a4f79,0x90916611bd0917979f0f80d0fd80d6,0x9a90a974f1e087d101a95cd001e1f9f1,0x1801f100939fa91139d09fcda91fd0a,0xd0a9a929d0ea9bcd0a90a9a9bad0ea90,0x9dbdb016603bd0908849d01ea9614bee,0xd1919b9331e0b9e8db90b93e011f6631,0x4fdb19b91e04bdb91ddb90b9f0f0b9de,0x84fb96b09d0b9b96cdb90b90083fd30b,0x6649798b79831fb9b949d0b9b960b9b9,0x49d8d78d49851f6b066fb4fb484fd791,0x49494bacd497986d79ead0e497ed7949,0x94931f492bd4979ecd79a7d4449dcd79,0x9f5d4949869d7949fb44983dd7949497,0x496d0d49494b97d49490bcad494937d4,0x1115bd011791114b1dd49495b1fd49,0x15bd011889d0071f8b1e1000a1d6bd0,0x11186fd1e0e4f12d016b3e012d81f65e,0x6b000af9b1e1000fa5dd000791101110,0x7ddfac7d1798bd0fa7bdfa6dd00199d,0xd7920df4f7920da1f07911017fd798dd,0xdbbd17979d7d6b0079abd6b00620d47,0x61e09fd0002e66b9e0101e799dd08fd2,0x6605f0bdd0668b6d05b6dd0008add006,0x792b2b2b6bd47db22cd3f7bd15dd81af,0xbd6688845f798c1f4e687bb6d08ebf4f,0xb006b0099c1f5b000606ae0102af798c,0xb9d99b6d0abd798bd000ddd6b1e0e1f5,0x10796b000dfd79edd0f1f99dbd09935f,0x680d65f7980d7980d9fd0797955f79,0x110139f1bd111e79e7d0ebd80dc9d06b,0x12fa9000a945f000bbd11102e102f1,0xa9cfda9bdd018efd1039d39ffcd8fbd,0x2b71f2e64f0c6688fdd085fa9614bdbd,0x2f000108882b3b12f664b2be1f6b4b2b,0xbf42cb900e7d000b9cbdb99e095f0603,0x9fdd060b9c6d6b8dd00820f08a5f0084,0x796b07964979798c5f797917989b3afb,0x79494badd79797fd7999d792b89d862f,0xb00f494bfbd7979dfd79ddd7949492af,0xd494ba9d2b4dd892f794979872f794b2,0x606009090009094b2b252c494b22f6d0,0x34000db066031e0b2f30312d090009,0x3332e090090900e0986af031e05af09,0x90930900e09009e5f82d33001e093330,0x309030982d82d3009093636333000360,0x6363381ed6633003096633006663300d,0xfa1d3300333a1d53d000362e3b2f0333,0xe0609020d04400904b400187af0033f5,0x41e3646333033382d82d0006f0193033,0xf82d330016f993300033399ea3633000,0x1b1982d30aaf333db036093db043039a,0x3090930e090094b409372c0961e0911e,0x66096609668baf330009096093330033,0xb16f706f77f5f71b0e095af0e0966096,0xca0a90d98e0100088daf7caf70909660,0xaf330363336338d2f00cafa90061e0a9,0xf00dafb93363003b40d0002a33301e3f,0xd56f1982d346f06098f72c82d44b48e2,0xaf1b7a1ed49d8d4482de5f82d7a6afe5,0x8382c47a1b0b2bbaf82d9af82d582d57,0x4937d1b7ac2f546d7a866f5582c51b7a,0xf526f5972c49572c7a682d58af530f49,0x19882c31911931900d3a1d330636090b,0x2c111911411119111ce6982c19303a1d,0xa00fa0fa606098b82c0191e166db00a8,0x82cfa000fa4d82c000d001660101193f,0xd020da82c20d1620d60920d020d20de,0xd4192c00d20d19092c00d3f82c00d00,0x3609000d00d20d886f20d646292c00d2,0x4bf19330994f2f1930db01930399336,0x3f99f82c00d099db00032e99093995b,0x82cee613fbb9919992c3892c09999419,0x91b403f42b192c00dd82c8a6f196f198,0x903a2c00d88d6f198b6f6619190bf2f1,0xa90a9006a2c6615a2ca9019364a2c0,0xa923fa90a9a9b6f086f0a9a9010100a9,0x892c00ea90a900aa2c109a2ca90006bf,0x8ca2ca9a9ba2c0a9a960a9a9c6fa911d,0x19db0192eb90319191b1919319331b19,0xea2c1919ba2c0b9b9631919d6f193bf0,0x94966fb4fb4191900d38bf060b0900d8,0xd13f00d4bf00de82c49b82c1e491ed4,0xd7b00d49490bca2cfb44493a2c00d7b0,0xabda982c30f4efb449e6fda00d1b2c00,0xf1e09494933fda4b23f494960e49c82c,0x90917f46888807f790966ed646ed09f6,0xd09647d620d40947d20d0909888cbf0,0x6ccd198fbf382c2c7988843f7920d092,0x9f6f09fc2c798888880cf8b79857f479,0xc094b461d2cbbf0d2c0b0964097ad0e0,0xd80d0961b41b190909a0f80d098882d2,0x419619197d2c1900d6d2c191910e1900,0x43f188cd2c091093cf3b1e19888d2c4b,0xf477fb1da1d53d8ad6fd2c61b193353d,0x9ad1919bbf0901b19337f1888888884c,0xd609109888885cf486b84cf83d12d609,0x44484cdfa62f2c6096d2c08ab07f16f8,0xf2f60930957f0488884f2c1e43f2c77f,0x44499ea68cf60957d7d2c191d2c33ea6,0xeacb17f0ab48888acf4445b87f9cf77f,0x448f7f1e4103c99ea67d99ea03f003c3,0x30e0914b4094b448888503c99403cab4,0x7bacff96b6b97f1b2e0977d090961e09,0x42e6096646638ff9888a03c0909609f9,0x66f97bbcff96b6bbb8d2c0e090cf0e4b,0x9613c1513c109098313cf9888ecf0909,0x85cda9ca67f08dbcbf11ca4881df6090,0xa182dfca89b3b2b603cd97b5ba7fd9a9,0xfd90ea9ca6b2d2c0cad9883dfa9e13cc,0x23cd98223cfcfa9b03cca67f0cd98bcc,0x3340ddc2c04885df6093523c3091b194,0x18f2aeb5bb7f2ab93b40de8d19193d2c,0xb2a8887df3b40d3a23c1940d5bfb3b,0x68f0c2a7cf2ab9b96cd3b40dec2ccb2c,0xb2e46444644f23c2a7b6b0dfb928f40d,0xb7a7ed1b7a4b5d2ce5f7afc2c27f56dc,0x1d6094b3b7b6b313c4938f7a646bc7f1,0x1d8b18033c668b18b14b1db1d1ea1d6a,0x60912d12da1db1d88233ca1d193a1d3b,0x83ddb012d383d12d18033c83d12d612d,0x9111ce612d83d88533c12d66db012d04,0x7e403330313de644001e1663e4111e41,0xc44933c3833c0662e4035e6441e30066,0x9661f33ca9e33c4d98c33c6b33c09a33,0x9a90a90d90ea91a91d9d90b333cd93ea,0x9443c4bd9d98243ca99dfa94bd9043ca,0x858fa9a960ea9833ca904b1ed92ea91a,0x19db1b42a8843c6743c0961fa94bd9d9,0x19db193b932a2ab900b433c2a3eb9663,0xdb195b0e2a8b43cb9a43cb95b2a58fdb,0xb043cb9b980eb905b0e2a2eb93b9d43c,0xe3111e43c1a1dfd2c1e32e1b95b2a2a4,0x32e1153c111053c38b11a1d3a1df43c2,0x68453c33353c8b1e1333a1d253c33311,0x88a53c366953c18753c32e6653c10166,0xe18d53c3333e1b1d77f3331116161091,0x31e1a1d063c31153c1e43c183fb1d331,0xb005bd17cd2e1b1db1d311163c4e3111,0x8cdf0191e1898fdb0088f2e1033c4cfd,0x933318ddf0e193331133c53f0e191e31,0x14111a1db63c011653c120d18a8f191,0xc399333b1db1d011edf193030001188f,0xfdf3033441e3441e3b1d87f1e3000753,0x30853c380d3073cb1d3300338e63c000,0x1619b1d303273c331911931b4319173c,0x9b1da1d573c19a1d3473c109373c096,0xd53ca1d63fa1df5f7a1d83a6a1d6093a,0x3c3a8b73c09a73c63a8886b5b2b98ff9,0x3a2bbdf7f91b78f3a183ca1d82bf78d7,0x88483c7383c3a283c7b1a1d1bc8f7edf,0xc6e2c33311141883c132e161783c0911,0xce18983c3311ab673c11333113111233,0xb773c11000d9111333ca7f000953c1a9,0xa53c3b91e3e83c6e3d83c38b83c0011a,0x83c0033ab873c13002a333433cb7f000,0x3c19b1d3393c18193cb1d414a1db1d8f,0x3fb1d1ab1dc7f7af89d5b453c49e5d49,0xb583cb1d073cb1d5b1d1a2bcdf44b1d8,0x8993c5893c1a8693c41a593cb1d2b0b2,0x982c8af54ddcad1a5badf49053c46d1a,0x3c5c83c1aa83c1abb973c124d2b663c5,0xb1909090094b40e1b190960900960909,0xc20d008b93c0db001e1bdb1e0db00091,0xc44db0004000db0032e0188f0112dd93,0x1383dd7f99db1e0300083d83d000e93,0xdb1e01a3c83d0db03008f93c419db3e,0xb00191b4043e040db0083dbe2c606009,0x61935a3c14a3c83d000db0082a3c19d,0xc612d6fb70912d712d783d12d1b19096,0xa3c12d8886a3cf91bf93c2b98f12dde2,0xc72bbdf7ca3c12d0910d612d10d12d8a,0x7da3c71912df910d3a3c710d0a3c7e93,0xee2ca92e010300113010088fa3c7ea3c,0x11931982b3c1e05b6a3c191d93e0533c,0xb008dffe2c19db0db000319191191933,0x191b1984b3c19db005b7a3c19319db0d,0x9733c0f2c19db00040e1911919319196,0x86b3c19db005b8a3c0edb0db0019db01,0x6fd191983d404191983d38b3c112d83d,0x5da1a3c83d583d52bcdf83d6cf49b93c,0xb3c59b3c83d0b0b0b0b3c44da4a3c83d,0xac93c5db591fdad5cb3c3b45bb3cdb5a,0x55b3c53b3c56b9a3c1964d2b663c5abd,0x791d3f9b1401fa2f2c009b19b1e17b3c,0x1d3f9b1110111db3c09b11fa04f8d1e0,0xc3c6b00fb3c9b1e1000faeb3c000791e,0x93c3c0662c3c1791c3c02e6791016660,0x1b41191183d3f2c6191b0edb0014c3c7,0xc3c83d1edb0185c3c4db019db0db0119,0x5b00044001e188c3c44402e144004e17,0x8ac3c4442e030440008bd08cd001c3c0,0x4faec3c0dc3c11fa09cc3c09616443e0,0xc3cd53cfa5f2cfa70e0b3a6fa6093a4b,0xfafa84d3c093d3c6fa8883bac3cf91b5,0x3cf973a6c3c778f3af9fa8d3cfa86d3c,0x9bd3c7ad3c3a9d3c3a4faf9bc3c7f99c,0x1b0f1154d1e13141161dd3c0911cd3cf,0x900118bfc3c41000d92e1d96f2c00c7d,0x111d9e7f002c3c1a911142e143e1d8fd,0xfd3cd900118b0d3c411e0]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_1 : List (List Nat) := decSt W_tab 313 [0x47a1cbc9c,0x6b63172fa,0x47da6a3f9,0x312f55511a,0x2847be8f,0x47defdfcc,0x3f28ca1,0x3c2092c858c2,0x312d73f67e,0x3c2092c858be,0x312d73fa25,0x3c2092c858c0,0x312d70fcc5,0x5c99f31f9fb,0x4bbce44af,0x3df2013,0x4cfe91dc2,0x430ffb0422,0x57db4d46ce0,0x47db7118c,0x47db71533,0x47da6a3ab,0x48e19bd4b,0x6ca2e73a9,0x48e19bdd1,0x4bbdbab78,0x3df2b14,0x48e19f930,0x4cff691fb,0x48e19bd4d,0x3b9be61,0x48e19bd49,0x3b9c208,0x48e19bd5c,0x3a95080,0x15f05086,0x47da6a405,0x47da73515,0x51fc3d603d8a,0x430e19a986,0x51fc3d603d86,0x430e19ad2d,0x430e16afcd,0x47dc78321,0x4c149ea7a,0x57da0be09c2,0x47dab2701,0x57da0be09c4,0x47a035a31,0x57da0be09c1,0x6b618108f,0x47dc78327,0x3ac6505,0x4c149ea80,0x1204a1c3109,0x47da6aaee,0x3ac5525,0x47da6aaf0,0x3a957c5,0x47da6aaed,0x57d3e2b,0x57da0be04ea,0x47da6a616,0x47da6a3a4,0x3ac4a30,0x47da6a3be,0x4e7abd117,0x57da0be04eb,0x47da6a3a5,0x47a03554d,0x57da0be04dd,0x6b6180bab,0x47dab2229,0x3ac504d,0x47e6ef43e,0x47dab2243,0x4e7abd4c4,0x47dab222a,0x18951e9b07f,0x47dab221f,0x3adcef4,0x47dab221c,0x581b55a,0x47da6a3c8,0x47da6a3d9,0x47df75941,0x47da6a3a2,0x57da0be074f,0x6b6180e1d,0x47a0357ed,0x47ae50d42,0x47a0357fe,0x4dcb170ee,0x47a0357c7,0x3a95077,0x18b8dfb6980,0x47a0357bc,0x1d9eafa,0x47dbb8d99,0x48ff09d67,0x3bb3d0c,0x6b6b67e83,0x6cfaa26e4,0x1d128a79c2,0x17c436ef,0x47dbea99d,0x3c2092e05eaf,0x48e31c33a,0x51fc3d784377,0x47dbea98e,0x4976298f6,0x57dbe1d4886,0x6d3774f54,0x5ac92205989,0x47db2b415,0x3c2092d46927,0x47db33a7f,0x47db30997,0x57db4e07d45,0x48e25cdb2,0x51fc3d6c4def,0x47db2b406,0x57daf7e1541,0x488c365ae,0x57daf7e153e,0x6c4d81c0c,0x4a4208180,0x6b6bd442f9d09,0x8585f41eee7,0x5ac92144ceb,0x6effeb80753db,0x4199d319a5b9,0x8585f4c65be,0x47dbfc7b7,0x48e31bd23,0x47dbe9293,0x47dc48d37,0x4975b26d7,0x6d36fdd35,0x313fcfe443,0x4d3a5d845,0x3c2092e04779,0x3c2092c85c89,0x3c20ac5ef629,0x6b6bdee16e231]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_1 : LevelNA s12_T 7 s12_d_7_1 := levelStepA_fast (nl := 1325) (nx := s12_x_6) (decHints s12_P 4299 [0xdd009d003c3c0b91e00e3c00030db000,0x3c1e41e3c2a1e08b1d3c402a002a7cf8,0xad1a2b0c3c49db3c56d84442e3c4442e,0x2d3c4451a7c3c583f1ae82c55b99d2be,0x90e095f0c096091e3c5fd3c1ad8f1a8b,0x4b2e4d93cb63c444090934f094b44641,0x7e3c2e42e01044f82c6e0448883e3c1e,0xe3c08be3c004489e3c0abdaed0443e08,0x3031344092c333636309300044ee3c0d,0x481f3c3d7d0bd0441e3008fe3c7e4033,0xf3c07f3c1446f3c35f3c083f3c2e4034,0x920df920d06f20d88d4409620d6420d8,0x3cf92bbe3cf97e3cf98c3c620d6091b0,0x920ddf3c20d8bf3c20df9f989f3cf93f,0xf98e3cf9f99c3cf9e93cedf09f9620df,0x88ef3c420df9f94f3cf90f3cf9f9ce3c,0xbd187d154dd91441d91018204c11ef98,0x1018404cd9d90ef3c4e011101a93e3cb,0x9004bd94e3c0ed986f0d954dd911d9d9,0x604c04b9f3c41d9d95f3cd900d9de3cd,0x3c3bf00443196b1b4402a010704c1ed9,0x804c2a2a0004c196b193032a4e0b95e,0xc0e2a9dd16d030904c6b192a002a2a00,0xe3001e2a604c05baf3c402a005b2a6e3,0xf2f00d3999934341e0303998cf993993,0xd33993334e03330333a04c99330994,0xd066603d04c00dc04c991e30099b04c,0x14c00d66f04c3e04c06600daf0c36660,0x40431e0fdf30383d9cf6060090030000,0x2e3000314c83d0003008114c42e03db0,0x9636614c0441e3008414c444191e344,0x996fb79b4b7499814c6b99339909714c,0xf93ce63c114cd53c99bcf0e9916f7996,0x9f14c6998d14c99888914cf9414c7e3c,0xc8f7214c778f7cb998224c99998024c0,0x24c7424c7499f9514cf98e3cf970a3c7,0x92c000e04c0a97e013e0724cf9624c75,0xc0933824cd91e09b914c40d900d9ccf8,0x32aef2c992c333000193341e31363924,0x24c3a24c2a33009ba14c432a1e31e033,0xcf04c3b9333000438c24c3341e30333b,0x1e4e24c2a33009bb14c431e03332aff2,0xa04ce5f5ddda7d5034c1b1e41b44f24c,0x5073c5314c583f52b4bf9af51bd04c49,0xe0333e24c5a24c5824c59bc14c441a3c,0x4c82d3300134c993300033399ea39931,0xd0995b00039999103c993993995b0023,0x9999434c3334c0999949903f999e3c00,0xe8f099634cae3c00d0b9d5b003534cbb,0x3000b34c399333a34c00d934c99834c3,0xb1d3300338d34c000c34c303b1df7f1e,0xc34c30383d303cb9d05b2e03000f34c,0x9344c5b099244c83d0003008044c445e,0x3c0e99134c0e9917d9940e99444c9939,0xcf9888544cbe3cf9ac3c1bd34c999950,0x9bc3c1be34ccb998c44c998a44c99944,0x30008354c00254cf9888e44c499ce3cf,0x5e0d9603c000dbd0eed000408554c1e0,0x8a54c00088754cd9007b544cde3cd9,0x33d54cd9c54c07b644c40d908f2b334c,0x834c3434c3330008c24c1e303338e54c,0xc30388064c2a007b744c1e03332a803c,0x844c43ee3c2a02adcfeddfed0e3f8364,0xecd66d034c44664c1e4564c2ac54c07b,0x93b1b4b3b7b944c441b3b3b1b234cdfd,0x419090994f094b44641909609764c0e0,0x109144a64c198864c1e4b2e419173c44,0x3e419111e41911144db055f1a4f11616,0x9680d6480d193d64c0440191e18b64c,0x4c680d6091b0980df980daaf80d35d44,0xd80d8074c80df9f98e64cf9414cf9b6,0xef9c64c0ef910d273c09f9680df980d1,0x574c01ef9474c10d8274c480df9514c0,0xa9864cc9d00fd0441774cd9045b19308,0x8874cd9d90274c00d9d90101d9000,0xd9004bd9964c0ed911d010a74cd90d9,0xf0e193319193193191ed9f8f03be64c4,0x9db0192a01919a64c192a2ae7df0f0e3,0x96093e609619192a2af8f03bf64c431,0x4c0e093097f3cdc3c5a3c473c6609666,0xf74c09098d74c66d64c344c614c409c7,0xc090911b19573c19666091e6091e6888,0x98484c66409384c1b19814c198f3cec3,0x68b0909884c0909166a98684c091b191,0xa4bd9a9484c08d74ca9115bf988984c6,0x9f3c0d3c6a3c773ca9ecfa970ea92ad3,0x9888f84ca9a9e84ca910ea98c84c544c,0x4ca9a9fcf0ea9caf4bd90ea9584ca90a,0x10d090936619888394c6a9e64c644c91,0xb1919b933b9f74c0f988794c68ab0909,0x4c7a3c873cb9113c0eb9daf7b9b972ad,0x94cb9b9b94cb93db19b95b394cf64cb1,0xdf0eb975d5b2a0eb9084cb90b98888c,0x909f96648bb6bc84c8b9af3c1d3cb9b9,0x184c4984a4cf9f93a4cf9669b09091b0,0x49313cf94949eaf49a5d441e49684c49,0xffb449ab594cf9944cf9c14cf92d3c0e,0x9284c0e4987a4cf96a4cf9496bf94938,0x9a3c973c4949972c0e49b5d49784c0e4,0xcaa3cd73c09666093e66b2b7bd84c649,0x44cd14c0909aa4c0e099a4c09bf3c6d3,0xcba3ce73c888da4c09098ba4c66074ca,0xc174cb44ce14c092b4c091b4ccf3c7d3,0x10d82bf092e609668885b4c39f0983b4,0xab4c0910d8224cdf3c8d3c09099b4c09,0x609668eb4c0909db4c10d8bb4c660909,0x91c4c090c4c09f9f9ca3c183c666096,0x98884c4c6609093c4c092c4c090e1b09,0xa889c4c3a8c4c7093a6612f8b0909f9f,0x83c3a4c4ca9bb4ca985b8ba4ca95bf93,0x4c71a9274ce44c78ef3cad3c3ada3c73,0x24c5c4ca9cb4ca98888fc4c85fa988cc,0xfb78b98884d4c34da96cf0c374cf44c4,0xb9b96bda4c7bf97ad4c10d9d4c78d4c7,0x24c7004c7ea3c7483c76c4cb9db4c10d,0xb988888dd4cb985b4d4c73b9474c10d6,0x4c84db96ef0c104cbd3c7c4cb96bea4c,0x986e4c1ef95e4c0e1b09f96498cb7bcc,0xcf90b3c583cf9f94949eb4c496bfa4c4,0xb3b7b09f46bf9f9254cf9724c0ef9cd3,0x4c496b0b4c498ae4cf99e4cf98e4c496,0x49f1a96b3b7bec4c4496f91b3c683cfb,0xc613c00fcd1a91e1ce4c10111d948f00,0x49f1fcd1de4c09bd74c0404c101a33,0x1f4c000504c11102e10f4c111018ee4c,0xd1e4b40e1b190e096090982f4c003b4c,0x354c0204c101b33c0e094a2c0e092b1b,0x4c0962b1bd884f4c039f10909609574c,0xf14f0c09674c454c0304c1018f4c097f,0x3c1df330014333193363093889f4c039,0x91118cf4c33018c4c984c2e3013311c3,0x11db0196e1d33c813c61ef4c1091db01,0x948f8105c111919119c4ca84c418ff4c,0x101efd101f2e1012bce4c100101c1d9a,0xd9d96605c098405c0ac4c305c000d911,0x1d9913c6a2c03b02f3bf9f119705c304,0x4d1bc4cb84c4805cd98554c00d9d9110,0xb4f4c000b05c4e030db0a05cd9905c05,0x4c000043ca13cfdd049d2e0905c0003,0x11d94bd9118b48b48c05ccc4cc84c106,0x3bcf4c493b1b2f4c8f05cd909b305cd9,0x83cd9b13c4bfbd2bd2cd44d9a05cd91b,0x5c09fd9754cd950ed9fd3c7b1a2b3cb,0x4c8415cd98215cd9d9115cd9d8f84d9c,0xb1fd27d1a205c1adf4c5eb1a3b1b4bde,0xc4cd84c161d3b3c5c83c1a23f54b22f5,0x5c10a911d9815c2dfca8615c00d05c5e,0xca874c854c09dfa9e13cca6bfa900191,0x25c1088d15c088a15c0e84c8b09193f,0x91188225c039f14b4c125c974c954c01,0x96100011625c11101a9a9001525c111a,0x10011100d9000a90008725c0011a9a,0x102e18925c000d4cf84c312e0243c3df,0x25c11000343c023c11c25c1b25c10001,0xa9235c2df88f25c11001d4c094c1e18d,0x4dfaa2c0d91110525c15b915c8335c00,0x2d4c194c54d1e05c535cd98a54c00d9,0x1935c1835c1d9d900d94e1735cd9635c,0x11d9d9003d4c294c4111a35c1010001,0x58f223cba2cbe0c35c000b35c0100,0xc08045c0f35c008d35c4d4c394c30f8f,0x9f494c84d034d068f323c0635c06ba15,0x15c8445cd9d90d94b0ed910ed98245c1,0x423cd9ca2cd2fd9d9735cd94b0b2b6bb,0x5c6d4c594c461dd9d9d54cd9824c0ed9,0xb2b6bc15c8845cd9745cd9645cd93bd3,0xbe35c7d4c694c461d34d61d7bf26f4b0,0x3c3e093bd094b40e0960909a45c0e093,0x35c0090961b19b24c3704c019d83c374,0xdb03111441e1191166110918b45c193b,0x45c193118d4c794c11db033e1843c5df,0xf45c3133001e3943c73f33630930008d,0x196191b198055c1e3009d4c894c33343,0xa823c1919faf395f11f041919255c191,0xd4c994c40e198c24c332a01919e83c32,0x455c05b2a339b41b4355c6b193c35c0a,0x2a355c4bda1bd45c49b45c19192a332a,0xc2a52a54b3cf83c2a6dfea2ce2f42f44,0xc2a555c2aa24c542ad35cbd4c0e2ae24,0x155c5e45c5495c45cda755cda2a2a655,0x4c3d1d5b3c5093c533fda0bf510f1dd5,0x919b9336b0e19855c0e19e35c5cd4ca9,0x31919804c0a43c3b40d4bdb903191931,0x3b55c333b9338955cf35c0b94cab09,0xd55c0033b9b9630033c55c33303b9b90,0x9db03331919065c6b1e19f55cdb1e198,0x5c00ed4cc94c1319db00b43c7df00031,0xc43cc23c33465c30003365c301e3816,0xdb0e198665c3300fd4cd94c1e3565c30,0xd02a33365c31919b55c31919865c0e19,0x5c00e4ce94c19319192a02ad23c20f3f,0x23c52fc4f80fb65c19a65c19965c2a04,0x5c2a145cb05c1e4cf94c4192a0e3c2ae,0x4c43330300033d65c32a2a0002a3e3c6,0xb0e2a201c32a6b192a332a2a002e4c0a,0xc65c2a965c2a3b2b2b955ce65c2a02a5,0xd2a2a1e3c0e2af23c2a0ed31f90f2a2a,0xc2a564cf65c2a245cc05c3e4c1a4c4d1,0xdd1db5fd4f99f3b2b2ba55c175c2a075,0xc5f84fd4ad345cd05c4e4c2a4c4d1d84,0xe3c48b3c393c448bf46f6375c09275c8,0xc4664c4f24c442e3c419575c3475c442,0xed44e65c455c54d805c9b305c5e4c3a4,0xe19493c1b446191b0e1956f1962f51f3,0x5c6e4c4a4c41b444034c41b444191910,0x75c4419675cd5f2dd3cd441e19445cf0,0xe3f19545c015c7e4c5a4c4034c444197,0x49b3c593c4949975c0e49875c3efb7e4,0x72f83dd5ad6e4075ccb745c115c1e496,0xc88d75cab3c893c1b2c582c4988a75c8,0x5c655ca05c085c8215c9e4c6a4c44cb3,0xabda8185ce6fda866f92f69d4ed4e417,0xae4c7a4c44cb3cda8385cbb3cda8993c,0xa2f79d5ed1e4355cda755cda845c415c,0x65c985c945c515cbe4c8a4c44888585c,0x9c91139392221ec91e1d3fc91113939c,0xe26a6c966a1301cc913939a85c93d22c,0x2293d62d2222ef4d3e293d93d2c91394,0x2392b85c93d2262d9962d62d229962d2,0x1b93d93d250f50f2226ac9610e59f239,0xc91e149fc911139c85c0e39639391b39,0xb1e2f85c4e28d85c22c9c9116392221e,0x398095c52db952d52d2262b90e52d2e5,0xa85c93d5a8495c93d26ac9618295c93d,0x5c93db85c93d5949bb93da0d0ed0d93d,0xc594993dbb93d8695c5a095ca0da0dd8,0xe85c5a6d0d4959a0d5b2ed0d595a8895,0x1c16066a16a04e1195c59a0d49a0da0d,0x111601c2e1a95c00501c11f0d0060050,0x601c9b1e1f0db95c0fa601cfa601c079,0x66a16a301c111701c111d95cf0dc95c0,0x1f0df95cf0d0e95cf0d060e701c6301c,0x10002e6796e16a111f0df0d0a5c701c1,0x5c2e63a5c6e16a1d3f11181a5c00661e,0x61012e018a5cf0d86a5c661e1f0d84a,0x62d0f0d05b06060794a5c62d062d0006,0x5c0e62d00e95cf0db95c0009a5c0062d,0x62d62daa5c09962d62d9962d07962d5a,0x50f0f0d1f0d1f0dca5cf0dba5c062d99,0x50fda5cf0d0650f50f67961f0d179f0d,0xfa5c11139f28d116a11f0df0dea5c50f,0x611baa5c0a928da928d028d11128d1e1,0xe03b5c652d66011001880b5c028da911,0x5c52d52d0ea5c0b9052d6a5c52d052d4,0xbc95c0086b5c052d52d005b5c52d004b,0x2db952d52d0b5c060b90e52d7a5c52d2,0xf0d06a0d66a0d11798ab5cf0d188b5c5,0xcf0da0da0d1a5cf0dd95cf0d70d8cb5c,0xf0dca5cf0d9a5c49a0da0d7979a0d8a5,0xea0d79a0d8eb5cf0d8b5ca0da0d1b5c,0xd491ea0d2a5ca0da95c70d80c5cf0d49,0x10e393b4b5ca0d49a0da0d2b5c70d6d0,0xc92b393911aa221e2b0e391e15bdc911,0x5a2c5c295a89da0d884c5c2982c5c2aa,0xa4dd90d70d5aab5aa0dd0d887c5c8b59,0x3d6ac986a2ec95985a5a70d393c5c595,0x8ac5c01d01dc912d3923d01d01d1ec93,0x59ec5c298cc5c8b0e592c5c6fdaa29aa,0x9498b593c5c595aa0dd0d91f7cac901c,0xd29fc5c5a29295a8b5959ac5c59901c3,0x95a99d90d70da85c5a70d5aab5aa0dd0,0x1e1d3fc911139395985a5a70d8b595a5,0x1c2220d5c93d22c9c91139392221ec9,0xa01ca01c297b2e2297b2228bd8cac0ea,0x9111f6d1e39292e39297b221d5c6ad22,0xd5c92d22c9c91129392221ec91e1c7dc,0x9c923d1d5c01dc9c91efa4ec9293ec92,0xe25d5c4e24d5c23d3d5c01dc9c9fafa2,0xb3f7b203dc01cb3fb3f8dd9cac0eb3f1,0xa2e29fc5c1e296d5c03d3d5c06d22b3f,0xd01c597fdacacd01cd01c70d0d5c70d5,0xd5c90d2d5c5ad01c70d2929c5d59595a,0xe2297b222abdbcac0ee01c2226d5c594,0xc222297b227d5cb3d22e01ce01c297b2,0xb220a0e7b20a297b220ad7dccac0ef01,0x93939297b20a8d5ca4d22f01cf01c2e7,0x17b4e20ec911bbdc91f6d92d393992d2,0xdc9c933d6ac986ac9290ec992d92d2c9,0x9d5cc99b2923d8d5c23d01d7d5c23d01,0xd9dddcac011c20aad5c3baa21b23d23d,0x3d03d9d5c2011c29b9d5d5b0c2252dd3,0x598b5959ecaca0d8cd5c29bd5c0]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_2 : List (List Nat) := decSt W_tab 313 [0x8590929340f,0x73c94a7b659,0x6b6b2358ff3fc,0x591db4f4941,0x6b6be0405af20,0x59da9c50465,0x8591f1800fb,0x57db4d470a7,0x84d50055695,0x4f6589726,0x5e79b46bf,0x48e31ac04,0x48e19c114,0x4973d4114,0x1af00c60ca,0x47dbf2028,0x51fc3d782c41,0x51fc3d604151,0x51fc56f6daf1,0x57dbdf7f0a1,0x6b6bd442524f9,0x8585f3776d7,0x57dbe00e78e,0x47dbe9260,0x4974637f0,0x57dbe00e780,0x6d35aee4e,0x57da0c2a813,0x47a07f880,0x57da0c2a810,0x6b61caede,0x57dbdf7f09e,0x6b6bd4425276b,0x8585f377949,0x5b106a4e187,0x59ce9e47cbb,0x4973d410b,0x59ce9e47cb0,0x25ff3e837e,0x57dbe0cd6ed,0x47dbe9c1c,0x593fd485a5b,0x490058b18,0x85878c519a8,0x6d366e50f,0x238bc888cb26,0x1d2c21172b,0x129d5723df37f,0x6b6fbd6738fa5,0x896f185e183,0x3c20930a1b80,0x48e5b800b,0x51fc3da20048,0x47de86daf,0x4ca6a747f,0x57df125240f,0x7067f2add,0x834fcfcda18,0x3c20b93db6e8,0x6effa3a7126c8,0x4195558378a6,0x6effeb29a938a,0x4199cdace568,0x4cff99b9a,0x20cbd59fa17a,0x57da0c87d81,0x6b6999520f608,0x834b03347e6,0x6b6b6a22e01f0,0x851bd4053ce,0x5794061c38b,0x6b13fb7880b30,0x2dad29a5d0e,0x6b699d523bc54,0x57da0fcd406,0x6b6b8cc06352d,0x593f99c1db0,0xa08b9b2175b27,0x834f0318d39,0xa2e958cfd1c78,0x2b75c485bdabf6,0x23874af29e13,0x41add2a49b7c,0x15b05ea4dd3a2,0x6effead18e452,0x4199c82b3630,0x6effa34ef7a02,0x41955001cbe0,0x6b6999521380e,0x834b03389ec,0x6effeb45f8bef,0x50350ea2382faa,0x41b00eb951dd,0x5a30d5d51374,0x92caafc13bd,0x48ebfa85e,0x47e4c9602,0x544dfc1fa,0x780f47858,0x15dc15fa0d03b,0x834b0335f21,0x86161d15075,0x5794d2d106a,0x2ea772b59b5,0x853e722fde2,0x31a7f6b82f,0x313fc6f372,0x312bac0d02,0x6b0e11623,0x4d39ce774,0x47a0dcdfd,0x3c20a17086a0,0x47a0dcdae,0xbc8d698c8c91,0x4f64b0bb7,0x4f6480e57,0x9a371262a5,0x832cb5b1e06b,0x84d4516e70c,0x834b033281c,0x591bd82e661,0x1ad2dced2f,0x20cbd01df4b4,0x84d4c5d8ea9,0x1d22fd9c04,0x4f708eb9e,0x4bc8c1e7e,0x4f6587ff0,0x4f6480e68,0x48e19c17d,0x9a47857c56,0x48fa162c5,0x4d033e891,0x20cc1ce7bb79,0x8340d26c49d4,0x591bd82e664,0x1ad2dced32,0x20cbd01df242,0x591cfc3ea81,0x1ae51df14f,0x48c4ed18b,0x1ae51df141,0x20cbd01e097d,0x5793ae02b8e,0x2503a325c,0x2503a3251,0x1aec6498de,0x57da0c87d4b,0x57db3098168,0x51fc4c086b68,0x6b6999520ed79,0x834b0333f57,0x5e4701a2129,0x6d857427f7,0x755168fd66252,0xa6b1aae8b430,0x6b6b8cc01b435,0xa086b6e6fb43c,0x7ca9344c6d013,0x6b6b8cc01b442,0x5793ae02430,0x834b03320c6,0x5793ae01453,0x6b138fbf8cfb8,0x2d4170b2196,0x57dba5f16ac,0x6d1f0904705a3,0x593f9979cb8,0xa2e95877b6d40,0x853f9550a2f,0x2b75c4803bfcbe,0x23874570eedb,0x6b6afe69ef4ee,0x84b01b146cc,0x5e470290f2e,0x6d858315fc,0x75516a217666f,0xa6b1bd29b84d,0x7ca935707d430,0x65f589c3e05,0x6b6b8de42b85f,0x58f8c5e2ba5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_2 : LevelNA s12_T 7 s12_d_7_2 := levelStepA_fast (nl := 1325) (nx := s12_x_6) (decHints s12_P 4296 [0x9fcac4949a0d5949d0d598fd5c29ed5c,0xcc980dc959495959496a4949592936d4,0xb296a1e5c80d6a290ec929c92966a0da,0xc0a6ac92933d1dac62d2e5caaaac9c9a,0xe2962d2dac999962d62d99f4dfb6a1e5,0xd0ac9293e5c9955d55d99292999990a3,0x52d52db9d3d52d4e5c8aaaa0a23dac52,0x96ab9b95b0cc01cd5d2c01c24dacb9b9,0x6a296a296e5c90d295e5cb95b0c5b0cb,0x5c591e295dac4949a0da0d49d0da0d29,0x9c901d86a290e995e5c494990d496a2e,0x923d3e01dc9999933d62d33d6a62d999,0x2929aa298e5c59297e5c01d01d74d992,0xf59a0d59a0dd0dddd6dac40f599e5caa,0x597e5c5940f2960d594959491e595a40,0xd22990e62db9d9962d9962d2235e2359,0xd1e99220a222ae5c8a0c62d992362d62,0xbe5c9a0c999920a221e992e20a9999b9,0xdbd7dac790c790c55d28ce5c1e27b2e2,0x74d790c790c7b292d55d2228b790c222,0x2d1e99fe5c9999293e99ee5c92d2274d,0x29997d5c23d1d5c0e01d999962d99996,0x20a20a221f5c23d0f5c01d74d74d9999,0x3d411cedd8dac0e411c222311c220a2,0xd0f5c22d22411c411c290a03d3e5c1e2,0xb85c40f599e5c1e2983f5c2e292f5c03,0xbe5c60d0e5971bc40f59dfd9dac0e40f,0xe392f5c591f5c60dee5c5940f40f2929,0x12e29c9c90e29393929291155fc91110,0x95f5c92d292d7b22297b2aac92b39391,0x2d28511c7b22a9c928d1c9dadac511c3,0xdc923dc923d33d6acb86a290e80d92d9,0xaaaa8aa23d23d6f5c60fab2923d01d23,0x5b0caa2aa22aad3de7dbdac711c2311c,0xa6a41d2992d66aaa03d6f5c2711c29aa,0x22c992d0e3923902fc91c85c39139aa0,0xf5cfbd0d88f5c3939297f5c22b3917b2,0xd5a8af5c5a5a8b5992d5afbdd85c297,0xd70de85c5a70d5a5a5929295a5ad0dd,0x8d13922c9c91159e1d70d39595a22f9,0x2c91398f5c222c9efdc910e3922b3939,0xcdac08d08d1df5c292d41dc908d1cf5c,0x2d8ce5c2292dc9c9a2dc992d108d175f,0xc4e2006c92dff5c2f6dc908d129ef5c9,0xddddacc90cc90c5b0c2ff5c20a3e2106,0x14dc90cc90c2239202d5b0cc90cc90cf,0x6c92d2a9c928d1393992d92d8206c14d,0xdedac18d5a006c92dcf5c29e1d18d840,0xd18d2992dee5c92d5992d90d92d70d0c,0x6c59c0d90d18d70d2d5c5a92d206ce1,0xc18d18d70d5a5929e1de1d5a18d70d86,0xd18d70d295a39e1dc0d5918d59ffdfda,0x901d806c01dc933d6a86a306c59e1de1,0x14db90a6f5c1e01db9b952db9b90a0eb,0x1eb90a3eb901d8a06c01d01d1eb9906c,0x4d14db9b92b96ab94b3d5c01db9b952d,0x6c23d01d8e06c23dc933d6a86a8c06c1,0x3d4d5c23d90d4949a0d4949290e49801,0xd1e49c06ce1d492923d1f5c23d7e5c2,0xd4949a0d1e49293e498416c23d8216c9,0x6a2b906ce1de1d494929496a49ac5c90,0xa22aa2aa295f0eacc4d229aa6ac92396,0xa0a716c0a29616caa806c2fb29aa228a,0xd916c59816c592903d595942f29616ca,0xe597b5910f1eac7b594990d595a5bd0,0x911c1921952ddb1919906c5945d0a50d,0x52d252d11952d25b5c52d52d21923219,0xc4d220a2aa2aa2aab9aa2bb52daaa16c,0x16caac4daafba06c2c4daaaa220f3eac,0x3dc4d52f4eac0ec4df85cc4d2b0daac,0xb0d106c2c4dfb29aa03d4e5c03d5d5c2,0x8e16c03d252d5b20a3baad16c03db06c,0xed5eac45d095c59d16c03db16cb903d,0x6c45d2903d5e5c03d6d5c03d5903d45d,0x50d03d8026c5945d03d2f5c5903d8b20,0x5f6eac0e45d195c7b595974bc0e5945d,0xde3dd06c50d306c5945d45d8b59243db,0x5c295a4b5c5cc5f7eace3d66a8295ce3,0xce3d3f5c8b5990d295aaa0a6a41d29fc,0x9e3de3d1cd8eac2ee3d29ebe06c398f5,0x5c2931dbd5c29fc5c298226c2941d0e2,0xdf6def5ce3de3d294f5c298e5c29296e,0xa44d62f9eac44d495c29296b6bf06c31,0x5c29aa6ac9aadd5c29aa39aa6c5c66aa,0x95c44d44d29aaaaab406c44d29aa299e,0xe29aa426c2929aa44dd5faeac0e44d5,0x6c9aab9f5c44d44d299e5c0e29aa526c,0xe3da0dd0d8695ce3de3d4e29311caa11,0xaf5ce3d29ec5c5929292b8c5c72fbeac,0xe3de3d82fceac2ee3d6e29cb216c7f5c,0x6c826ce3de3d292931ded5c8626c0e29,0xd92fdeac44d895c0e297b3b316c31d00,0x90d9a0e5cec5c5a2b9c5ca0dd0d44d44,0x95c44d44d4e29616c3bcb606c44d2949,0xd29299a88926c44d44da2feeac0e44d9,0x3cc9139d16cc26c516c9aabbf5c44d44,0xad692b3914e696ac92b0e392933d6a15,0x8f26c5aba0ad5a453ca0d8d26c390ad0,0x70d39ba5a36dadf90d70d5aab5aa0d49,0xac92b39392933d6a653cc9139ba85a5a,0xc0a3332330ad0ad22b391aa692692226,0xa0a2969692226969290a0a330e69753,0x33d6a853c0a32136c0ad69690a0a2233,0x1117e39aa0ad690a2369696ac9aa3929,0x236c22c9c9111b392221ec91e1953cc9,0x2220a0a33a53c0a33323369436c4e698,0x736c3933d6a8536c0a0a22336a690a0a,0x294949b53c4949a0d836caa0ad696ac9,0x36c49236c490ad136c0adba49490ad5a,0xe49a0d49498a36cba4949936c5a49495,0x336c5a49496a0e495936d291e49c53c1,0xd483f90d70d51d5a5a51d636cba4949,0xa5a5a90d70d0b5a5a495a49295aab5aa,0xc239c9169269220e392b3913988fc91b,0x4c0c5a2c5cfeaccdfe939c36c4c0c4c0,0xfac5a70d5a663c90d70de36c5ad36c59,0x21da8f69595a5a90d70d393c5c5a85a0,0x359baba8b11c396bba6bbab8f8b11cba,0xe690a0a20a0a0e69332330e69fdf0a33,0x6cba51d89f36c4c0c2269690a0a33220,0xa59e5bcbad11c4073c8d11ce951d5904,0x6cba59898951d51dba59136cba60d29b,0x696989396a41d6c1dba59ba8d11c69f3,0x9146c6939c9151d0e691e39883cc913b,0x5a346c5a4bba983c89146c294246c398,0xe5aa83c90d70dba0e5a4929295a5a44,0xf5bcb83c8446c39ba5a90d70d51d39ba,0xac83c90d70d3e5a8646c4a594a5a236c,0x5a90d70d51d39336c5a85a06bc5a70d5,0x6c690a69216bc69369e83c0a3269e959,0xc846c946c6969846c2690a3e98a69243,0x8f11c1ebaa46c8aba8aba536c26bcf83,0x959636cba50dba5936bcbaf11cba093c,0x21cbae95ad26ca5bc193c59ba83b51d6,0x51d6989394c5c6a41d1fac6c1d293c81,0x6c398121c046c51dba5ac36c0b5a8989,0x9e95a5c5c736c2fac46bc393c51d3b44,0x8be26caa293fac8bb5bc1b4493caa195,0x1d51d691b246caa1969e96b8951d6c5c,0xfaca0d4793c85b1e51df26cc5bc693c5,0xb51dd36c898951d51d8951d7c5c49294,0x8c5c936c5fac66bc893c892b3b146c85,0x21c4a93c87b51d89a36c76bc993ce36c,0xce9e36c9c5c9b036c9a296fac9bd5bc3,0x8621ce9e9e2d89e9e2d5982b346c8321,0x98621c695a60d8b5959621c459591a3c,0x59a0d4594a3c8821ce9e2de9e9e2d1e5,0x21ce9598959895989594959498b59a0d,0x46c4ab46c4a59592b3ca3d2a3d0e5988,0xd59a21c593b3c8a21cba595aba5959c,0x598a594b3c21de926959598a21c5939c,0x95921d59595b3c8c21c5a59ba5a21d8a,0x96b3c8921de928959598c21c596921d5,0x7b3c8e21c5a59ba59498b59421d59895,0xb69bc5c8fac8b3c59598e21c59e91e59,0x5989e2d8959cc5c9facab3c8959596b3,0x21d5a21d29dc5c21d4afacbb3c89be2d,0x5921d21db46c8031ce9e2d895989d46c,0xe9e36c4929ec5c21d4bfaccb3c8bbe2d,0x5aa0d49295a295a2921d21dc46c8231c,0x70d1e8b595a0c3c90d70ddfac5a70dab,0x20e7b222e7b2221c3c1e992285985a5a,0xcc91117e39297b229999229999297b22,0xe46c92d22c9c9111b392221ec91e12c3,0x6a2b9b92e2b9b93c3c1eb91e2f46c4e2,0x1e49a0d49496e29056c03db9b922b9b9,0x6c5a49496a294949595a0e2949494c3c,0x1d4597c3c8dbe2d89e2d056c594949e4,0x5a4a5a4a0e598431c3959895a498b592,0x70dd8f90d70d5aba894a4929295a5a44,0x889594a90d70d89392d5c5a90dffac5a,0xc5a70d5afd3c90d70d894a1e5a4a5a4a,0xe9594a90d70d8939595ae46c5a85ab7b,0xbc2631cc7bc2631c30e3c8631c8156c,0xc898a8a28a5d5c2731cf46c2b0d0a8a2,0xc591e3c8831cba59598a590e8a228631,0x1c056c5950d5930bc59831cd7bc59831,0x5a45a2e3c29459598831c8926d5c5993,0x3d3e8590b5a5a2945afc5c5a295acfac,0xcb3d297b2e22929ae3c08bcbc0cb3db,0xa31ca31c55d4a7e22929456cb3d1e2bc,0x5da31ca31c8924a4a2224a4a222de3c8,0x8a222ee3c80ec31c8a7e24a4a22b31c5,0x38a8a22d31c8c31cc31c8928a8a2228a,0x4e7b20a0a696929292f3c0a3330e6923,0xc8e31ce31c55d7e229290a0a69692233,0x5de31ce31c891e24a4a2224a4a2225f3,0x32336f3c0a33369bb6e694a4a22f31c5,0x204d8a8a220a0a333b69220a0a20a0a3,0xdc3d604c8041c04d2204d222556c04d2,0xaa0e197ee904d04d8041c23902d14d04,0x98a2aaaaad5caaaa191970bc1919904c,0xaa2929aa8b598a8a556c2aaaa191989e,0x4cc2dad0cad0cbaa0dbaa0d4959656c,0xa99e22bbaba59ad0c0e8b5959ba59bad,0xca9a922a9a96a2a9a93e2a9a9e04c1e,0x4c0a33323369856c6969292e69756c3d,0xc4d0c0a0a22336a690a0a2220a0a33f0,0x290e4959ba014c3e49a0d49496e29956,0x89e2de2d4949956cba756c5949496a1e,0x959498b59a0d59a0d459314c8341ce2d,0x4a4a0e598341c6959895989f36cba594,0x824ce9d38d59595a0e59a56c594a4a59,0xe9d59756c59c0d5938d5948bc5938d59,0x9baba44bab56cba8a8a0e59e9d38d892,0x591adba59a24cc2d1ad898aba5a49292,0x32e90a29348a59c2d1ad3b6959ba2bba,0xa0a856c690a6923358bc693692c24c0a,0xa33389bb6923ee98a6920a389222690,0x220a0a3389bb2e6920a0a0e69233d24c,0xc898aba59ba29ba4e98a595b6b3b6969,0xa50dba5968bcba741cba59e24cc2d741,0x4f24c2948a59c2d741c3b6959ba956cb,0x5a0e595a298b598e5c5929445951bc59,0x4034c294445959859294e9e9c56c59e9,0x929656c29299e5c29294438bc4461bc4,0xe69e9b56cbaa56c592929440ee959ba2,0x6969220a0a33af0c0a3331e20a0a2330,0xccc0c062d5b062d2e3d56c9d0c0a0a33,0xcc0c62d991e3e56c09962daf0c333356,0x4d8b3d0cbd0ce8fb8bc0ebd0cbe2f56c,0xe69166c3d0c066cf2d22bd0cbd0c7b27,0x1e20a0a33834c0a333233856c6969294,0xa296e0a266c4d0c0a0a223329690a0a,0x456cdc0c01d0a0a99990e9b62d99990a,0xc1e29366cdc0c0a0a066c01d9999290a,0xcad0cbaae5cad0c592929656c2929466,0x5c60d5959baa34cc8bcad0c60d60dd56,0x366c60d266cba166c59ad0c60d2929be,0x92226969290a0a330e69b34c0a333233,0xa333566c0ad69690a0a22330a0a29696,0x332220a0a20a0a0e69332330e69c34c0,0x51d59046cba51d666c4c0c2269690a0a,0xd29ba5929bcba841c4f34cc2d841cba,0x59bac2d841c69666cba59ba59566cba6,0x4c8341ce959e2d8959e2d766c59e2dba,0xbe5c5960d8b595981bc59341c4595924,0x9894a992962d40e598341c69666cba59,0x5c2d9d4a25d291bc225d554cd9d25d26,0x5d25d4a22d9d25d894a4a2224a55d2ce,0xd22654cd9d25d25d55d222894a2855d2,0x5d25d89866c3e2de5c2d9d2e2a1bc225,0x594459594a966c590e8898891e2855d2,0x1bc5938d59754ce9d38d59ba59298b59,0x5d94d59e9d38d80e59ee5c59e9d5959b,0x4a55d24a25d2a54cd9d25d6e2f2d74d2,0xd25d55dbe2855d25d25d4a2d9d25d24a,0x855d25d25d22966ca66c3e2b54cd9d25,0xdc41c04db41cc54c80eb41c6e2e4d9e2,0xc6e4ab66c04dc41c8b41cb41c6922204,0x54ce9d0e38d0e59e9de9d5938d38da56,0x38d38d894a24a166ce9d59e8bc38d59d,0x29baba44bab56cba8a59b66c59e9de9d,0x9f8bcba1adba59064cc2d1adba59ba29,0x20a0a3359c2d1ad6959ba266cba2bba5,0xa2332364c0a369269aa0a6969193692,0xa3335e692220a0a338a20a3698a220a,0xa220a0a336969b56c21d20a0a233464c,0x1ad2bba59bad41c2bba1ad1adc66c3e8,0x698a2f5cd41c59f1bc1ad59564c5b1ad,0x664c29444b66c59d41cc2d1ad1ad898a,0x466c1e2983f5c0e2919bc1e4802bc444,0x866c966c59292944e9c56c59766c5959,0xe41c8939e939894a6a41d6c1dc66c592,0x9224a25f5c22b0c22bc2e41c774c2b0c,0x41c4e239239a9c928d14a222b0ce41c8,0x3d22a3d4a22b0ce41c24a22a74c2b0ce,0x1c69202d14da3dc3df8f8f41c1e2e4da,0xf66c4bbacf4c4bba8d66c89a3d04d8f4,0xba5a5959df4cc2d151c59ba4929a0d48,0x39116c1d39ff4cc91ba59c2d151cba39,0x1e922e96b892893939893939c986a41d,0x3911e9e90e39005cc91118176ce939c9,0x9e93939c9c911e92e92e39c9c9e9e90e,0xa890b89276c59294105c3989e98376ce,0x9295a295a5a45a45a205c90d70d5a895,0xc89892945a595a90d70d0b5a51d5a5a4,0xc405cc3f69f4a3939595a8f5c52bc305,0x2bc805c89392df5ca2bc705c2cf5c92b,0x204db9cb52d32576c69e9866c39ef5cb,0xd2ff5c26b0cc2bc2351c905c6b0c351c,0xd44a2394a394a676c26b0c351c8a3904,0xb42bc69fa05cc3f69f6bba894a4929a0,0x6c22e9676c4ac3f69f89397b7f5cc3f7,0xe4d2b05ce6de4d2576c2aa0a22193277,0xa2876ce6de4d4a04d2106c2e6d2e2bc2,0xcf2bcc05c8a676c43dd1d876c976c228,0xdd1d0e59ba59a76c59598a5904d59206,0xc5915d59d05c95d15d5943d43d5959d1,0x1d879f79f95d15d4a2306c5995d5903b,0xb5aa3d2a9c928d1e05c879f898894a3,0xce9e66c2944a976c39879f89966c4a59,0xd59a3d39a3d546c406c13bcf05c39b76,0x13dd2d894ae9c76c9a292913dd2d44d2,0xd76cab9f5c13d13dab62bcd2dd2d015c,0x215c892944a5a4a213dd2d8594a4aa3d,0x9f894a31d879f79f4a4a5a89af5c72bc,0x879f894ac46c59c0de1d79f61d315c87,0x6c33bc415c5ae76c21d076c294a76c4a,0x2913dd2d44d2d0e889c46c5a2b746c60,0xb82bcd2dd2d515c13dd2d21df76c9a29,0xc2876c13dd2d4a8086cabbf5c13d13da,0xc0d59151c598486c4a59925c4a598286,0x593b151cba5939a25c3b151c595a5959,0x8686c2c91395e21ec91e1d25cc914e39,0x9c91139392221ec91e1e25cc91118e39,0xa786c59e1d61df25c394aa3d8886c22c,0xd5b61d035c90d2b591e5a4a5a4aa86c4,0x35c25a5990d70d5a0b5ae1d5ae1d5b61,0x939222a9c928d1435c8751c391e23923,0xc22a66c39535c4ab86ca3d28751ce923,0x39635c6b0c351c3e202d14dfbc3d2c86,0xd86c6b0c351c2976c]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_3 : List (List Nat) := decSt W_tab 313 [0x84b01b1283b,0x5aef0e8ac,0x57db3098115,0x6b6afe69ec8ea,0x84b01b11ac8,0x58f8c5e1e3a,0x48c4ed182,0x58f8c5e1e2f,0x18a1b824fd,0x593fd3f698a,0x48ffc9a47,0x84b0210c496,0x238bbd9a5b9d,0x1d2132a7a2,0x6b69995210e7c,0x834b033605a,0x57e4364a96a,0x6b7122f3e335c,0x8ad4a50853a,0x57e0713f5e1,0x834b0331d1b,0x6b6b8cc01b437,0xa2e95877b6fb2,0x23874570f14d,0x47b2e50ce,0x17e23ba3366,0x6b138fbfc1a21,0x2d4170e6bff,0x5f1d4fd88ac,0x6400bd277e7,0x744ad69fc1089,0x9648850e6267,0x5f64d26f566,0x2d4170e28c0,0x5f64d26f56e,0x2503a2750,0x59871c1097c,0x2d4172788b9,0x28fe3016ea7f,0x6b6b8cc61655a,0x70895d44a6d50,0x593f9bd00e6,0xa2e95fc7b037d,0x8352532a71e,0x6e45d4a865bf43,0xa2e95877b7d25,0x2b75c4adf378fc,0x834ddea8d1f,0x238773286b19,0x5a472ea4333e,0x23874570fb15]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_3 : LevelNA s12_T 7 s12_d_7_3 := levelStepA_fast (nl := 1325) (nx := s12_x_6) (decHints s12_P 1069 [0x69fb86c59c0de1d69f61d4a2394a394a,0xcc3f69f4a4a39735cc3f69fc3fc3f69f,0x1189392221ec91e1a35cc91118e39d86,0x6de4d2e2a3da9c928d13924a4a22c9c9,0x6c2e6de4d694aa3d222a3d2a3d2c35ce,0x6c59594a04d59d35c4ae86ca3d224ae8,0x5d59e35c95d15d2e59e1d5961d5a59f8,0xd2202d14de4dc3d2295d15d8a295d591,0xce6de4d692a3d045ce6de4d2e2a3d2a3,0xe6de6d2e4de4de6da3de4da3d2a3d096,0x3d04de6d04de4d145ce6d0ee4d2c86c2,0x2204da3d29f04de6de6de4de4de924aa,0xd15d5929f04d096c02d14d15dc3d204d,0x4a04d95d04d15d245c95d15d59d86c95,0xd04d15d04d5904db66c5904d95d15dcb,0x5995d95d5915d15d5995d5915d595995,0x5d15d15d8a594a59204d345c95d0e15d,0x45c13dd2d39296ca3d386c13dd2d95d9,0x94aa56c4a59a9c9a3d13d28d1a3dd2d4,0x3d396c0e13d0ed2d4a2a3d13dd2d8985,0x3d13d4a4aa3dd2d545c13d0ed2d4a4aa,0xe4da3d13d13dd2dd2d894a2a56c0e4aa,0xd5a595ae1de1d5a5b61d61d2e5a2e4a,0x13dd2d4a4a5990d70d4a4a39645c90d7,0xd2d61dd2dd2d845c13dd2d5a8b3b586c,0x3e4ae86cf86c13dd2d894ac0d813d13d,0x2dd2d945c13d0ed2d8596c0e13d0ed2d,0x29f796c13d13dd2dd2d890e9b13d13dd,0xc5a896c8959d45c895a49a0de9176c89,0xc90d2b595a49495a29a0dab5a421d476,0xc1d2f45c0a3595a90d70d5a0b1e5ae45,0xc20a30e698939692696b890a6a41d236,0xcba4bba89996c055cbb6989996c69d66,0x51d0eba498b59ba459155cc2d951ca96,0x41d26c1d2255caa19baba59c2d951c69,0x6ce9b76c2aa19226b3b69893922e926a,0x6d898ab96c5a4929a0d48a698a698ab9,0x1d846c21df9d616c21d26d34bc355c82,0x16c44bc455c3b69e98ae86c826d3b692,0x6bba816c54bc655cba21d8a5959bb697,0x1c898aa96c21d9a29a51c4b56cbadb89,0xb21d59eb43d916c21dd1d64bc755c8a5,0x1919f55caa0e196ee98af86c8a51c894,0x6c22aaaa19196ae922aaaa2aaaa19192,0xa2aaaa191921919065caa0e196ee98c9,0xc69e96ce98a8a22aaaa191989e922aaa,0x590a6c59f96c8a165c21d8a59c96c9cb,0x5c8c51c59bad96c50d5959acbcc51c0e,0x6932365c0a3e9598c51c5a5969595926,0xe9156c6921a6c6920a3bb69156c690a2,0xa3692e920e0a23332565c0a369156c69,0xa8aba8a3a6c665c1a6c698a6982a6c20,0xa86b43d59bad1d59765cc2d951c59bab,0x32865caa19e9bb692ecbba59c2d951cb,0x98a8a698a84a6c2aa19e92692aa0a219,0xf9d21d26d21d5a6c5950d21d26d5b696,0x8fb8a8a69b16c84bc965c826d1a6c21d,0xcaa0ac16c19394bcb65caa19e9e9096c,0x8a698a8a86a6c776caa19e98a156c256,0xdc65c80e26d7a6c21df9d21d26d21d3e,0x6d26d895be98ad16cf9df9da4bc26d26,0x51ce65c8e51c8a8a69e929f876cf9d82,0x898598a59b90a8e16cf51c52d38b4bce,0xdbaba59ba2bba1ad590e8a2976c8e51c,0xf65cc2d061cba596b43d43dbabad1dd1,0xd8a8ac66c598a59c2d061c8a8a695959,0x6c8e51cd1d8d4bce51c175c8e51cba21,0xbc475c676ca76c8e51c898a50d43d802,0x6c8a6c326c05bc575c598a6c5a226cf4,0x9a6caa2915bc86dbc1b4775caa1959c5,0xd76cba6caa192e951d0e6b8951d426c8,0xc51d51d89ca6c626c35bcd75c8951de9,0xc69598951d59498b59a0d4e75cc2d161,0x895aca6c726c45bcf75cba59bac2d161,0xd0b8951dda6cadbc385c826c55bc085c,0x9295aab5aa0d4485c90d70d0e51d8921,0xd70d39d46c595a898951d51d5a495a4,0xdbc261c4785c8261c51d51d89595a5a9,0xe91b6c21d0b6c926c8ea6c9a2965bc8b,0xd475bc885c8461c3b6c086c2b6c8261c,0x86c8461ce91b6c21d0b6c21d29a26c21,0x4b6c21d9a29661c4b56c21dbb21d21d1,0xb6c21df9dc26c21d26d95bc985c8661c,0x796c8661c4b21d3]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7 : List (List Nat) := ((s12_d_7_0 ++ s12_d_7_1) ++ (s12_d_7_2 ++ s12_d_7_3))
theorem s12_l_7 : LevelNA s12_T 7 s12_d_7 := (LevelNA_append (LevelNA_append s12_l_7_0 s12_l_7_1) (LevelNA_append s12_l_7_2 s12_l_7_3))
def s12_x_7 := toC16 s12_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_7 : 518 = s12_d_7.length := by decide +kernel
def s12_d_8_0 : List (List Nat) := decSt W_tab 313 [0x47da6a3b4,0x47db29573,0x3ac53e7,0x47da6a3b2,0x4c4f1b74c,0x47da6a3a6,0x4e3a813965,0x47da6afd0,0x4a40b83ea,0x47da6b85f,0x312d73f678,0x47db71186,0x3b9be5b,0x430e19a980,0x47da6a39c,0x3ac4a28,0x47da6a398,0x3ac4dcf,0x47da6a39a,0x3a9506f,0x47da6a397,0x57d36d5,0x47dbea989,0x47db2b401,0x57dbdf7f924,0x5ac922c3086,0x57dbdf801b3,0x47dbea372,0x3c2092e04024,0x57dbe82ef8c,0x57dbe94dfd8,0x57db4ec5442,0x48e31a4af,0x51fc3d7824ec,0x57dbdf7f094,0x47dbe9253,0x47da6a763,0x57dbdf7f096,0x4973d4103,0x57dbdf7f093,0x6d351f761,0x57df1252ca0,0x47de8665a,0x57da1074add,0x16c25f85d669023,0x5ac8e7ff3db,0x5ac9227c0ad,0x4983d37703795c,0x591bd87674f,0x643d670aba31e4,0x57da0c87d1b,0x57db88b3043,0x5794061c383,0x6b6999aa26e3b,0x834b5b4c019,0x498402684acd26,0x5aca2876b61,0x692be69b2b7,0x5ac92233fb5,0x5ac8e7b72e5,0x57da0c87d51,0x6effe9ad7e035,0x4199b5ea3213,0x57e6b9a82aa,0x47e4c8ead,0x694fa7e6918,0x3c22cb5330b1,0x591bd91de26,0x57da0c87d2e,0x57dc5567d22,0x5794d2d1062,0x834c2800cf8,0x3c22df503160,0x313fb8056d,0x57dfa48a902,0x4d38df96f,0x4983d376fef864,0x3c2092d74f53,0x4983d376fef866,0x3c208f2f8283,0x61121c8c61e,0x4f64b0462,0x5e234056ac8,0x51fe89e81628,0x57db4e36371,0x57da0c87d01,0x591bd82e659,0x84d32d5e2ef,0x4f658789b,0x591bdc1b446,0x5e244788479,0x591bd82e657,0x48e28b3de,0x591bd82e66a,0x47a0dcd6e,0x1ad2dced24,0x57da16fef43,0x643d670ab5b0ec,0x51fc3d6f341b,0x51fc39c7674b,0x57da0c87d14,0x5ff4112adb5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_8_0 : LevelNA s12_T 8 s12_d_8_0 := levelStepA_fast (nl := 518) (nx := s12_x_7) (decHints s12_P 4271 [0x6d10160960968d664865d0946d0e5d09,0xd668d668835d066d117d688d09878d05,0xf6699f666880f66888875d662ad666a8,0xad68ad68888888888c8d6683ed668824,0x64b487cd097ed0e5d09888877d688889,0xf68cd098f8d3dad009ed3609cad66a8d,0x66aed6199cd666cad2e68886d309d0b0,0x98bcd6644f19897d1e6acd6198880bd,0x864f4666092ad6098ccd7cd098c9f65d,0x8eed45e6a7d48888bed629d4b48e9f48,0x6644888b7d1e6a4f694f644466ecd644,0x39d1abeb8b9ed3fb75d181fd6f9fe5d1,0x883fd3b4f14bd18882fd32bd180dd048,0xd04fd080dd0abd9f619d4f0db0fba5d0,0x18879d1969d1959d082dd41951f0195f,0xf039d14eb0bd08eb8b5d1889d671f65d,0xd46dd099d10af1891f46fd04e4f40181,0x4e4f49b2bd648bd444abdadfbdb56d7b,0xf01e488888a1f447fd48dd447dd4c7d4,0xd039d34cb8abf8d389fd69dd7cd3fb24,0x1af305f08b1f4b6d4c7d405fd02fd3a9,0xd8bfd474f88c22cfba9f78db22c4afd3,0x4419dbfb4adf5dc6d48888835f7dd46f,0x19888ddd4b6d444e1f444193bd642af4,0xb0f66617d6466655f666dfd6661e4edd,0xd6888885b7b9b9b9bbb9b11f66bed666,0x85fab67b9b9b9bbb9b1dd75f6efd68fb,0xeb8fb66d1418810f142f061888888888,0x3b7bcfd088b99d159d0b4f18beb97d08,0xd7bab05f8bebab09d88888888820f08b,0xe5f3c2f19636af1988892f8bc9dc1d34,0x93fd38beb44f1986d35cdc8d0431ed19,0x888886b92f08b3bedd19afd3bbd069d1,0xbe7dc1d84dab6dd8bdcdbadb9f35d888,0xd5ad76d8daf1e4caf44464448eb9b9b8,0xc6d4b22c4447bd49bc4f44a7d4abcbe8,0x98d826f4d2f4972c47b4b9b9b8b02f44,0x7b4b9b9b8b12fc1d49b31fabcb6cd4ed,0xa33d633d633d861c6a6633d8e2f39239,0x8856f233d6a33d646f398f72c26a33d6,0x188a82c4e6982c666882c6866f1582c1,0x110e3933d396391b39888e82c1e6d82c,0x1e2b0e39292c23939290e391e15edc91,0x1c961c12139886f20ac92b1e3911220a,0x292c23939961c16aa6a1aa1d8db84c96,0x9aa22aa2212d86aaa41dc9aac9c92239,0x96391b3984bf2aa2aaf2fc9239961c12,0x20e392911137dc9111e2f3910e3933d3,0x2c92b1e39117b22290ec929397b20e39,0xd3f16edc84cd3fd3f1992c139892c7b2,0xfc996f39d3f12913f229c9fac9239291,0x7dd84c301c301c10bf139b6f295bf2a6,0x92920dc929397b2396296a0e29301c14,0x29d6f7b22929c6f7b2296a2941d2929c,0x6a6a1e293a2c22a2cc91a2c39301c129,0xd2b3982e6ae84c1e6a33d33d60e6a33d,0x2c20a6a6a1e86a6a220a2e6a296ec941,0xe6af84c1e6a33d33d60e6a33d6a6a84a,0xe6a6a2c1ec9291ec941dc9a61c2b3981,0x222ba2c2989a2c6a6a1e86a6a29823f2,0xf4df4d220a33d2626a0a9ad094c0ef4d,0x99220a6a26a2c90a27b2e20a22390a29,0x7b20a20aca2c9922f4df4d7b2292923f,0xd4b4cf4d24cd194c0ef4df72cf4d27bf,0xf4df4d296bf33f992c6f2913f22229f4,0xc0e59f1bf59f2f6f29e6f21b2c998bf2,0x7f29391e29aa26296a0e29aa2aad294,0x9bf259f59f7b2296a29c90e29aa22929,0xd39396396a1b39391e29abfaa6b2c80d,0x11146f3910e392939bbf0e3923941d41,0xc9112221ec91a2c0e3920e391e157dc9,0x398bb2c39241d05d2b3949f1817f22c9,0xf2a9c9a9c949f149f167d394c49f49f1,0xa6a60e6a8827f205dc949f141d393b8b,0x3b3b8b4ba6fc9f2f81e6a33d3e6a41d6,0xa39aa60a6aaa888dbf05d86a6a41d6a,0x5cd494c0e5b222290afbfaa6a0ac9aa2,0xab99a2cb9aa20a1e2aa20a0ed3daa20a,0x9f222d3d83bdbfb922d3dd3dabfaa20,0xf2d3dd3dbad594c0ed3d56f5b2280cf2,0x2987bebfb927f2d3dd3d41d2b95b4b5b,0xd0d8ec2c1e296a0e298cc2c1e296296a,0xfbd0dfbd0dd0de8d694c0ed0d382cd0d,0x2c29494a2c2929b6f29892c291b86f29,0xc493b17fd0dd0d2929f6f297bf0e29ba,0xd82d2c29492980d2cfbd0d293b1b2c2,0xb1b3bfd0dd0d6cd794c0ed0d482cd0dd,0xb393b1b3c2c493bcbfd0dd0d41d2949c,0xe391169691fdc91110e3933d3933d391,0xe39110e69c9c969693939692e394d2c0,0xafcd6a66a6a33d6a6a85d2c6969c92b1,0x396a6a88d2c691e6a7d2c3923941d3e6,0x39639c1d3939dc9111883cf696a6a2cf,0x69690e391b391b3941d391169690e396,0xd2c51d69691e39c9c9110e693e39c9c9,0xb394d2c39c9291139ad4c391401fc91e,0x51d51d693939c914e690e39691e39c92,0x392b2e3911e91894c3912e390ddc9111,0x39c9c911e922fd2c2e39c9c9e9c9292c,0x939310ebb1e693949d0a331877f2e91e,0xe69390ac9310ebb0e69390ac90ebb1e6,0x9c9291139dd4c39142bdc91853fe9bb0,0x92223939fd2c239890e39c92b397d2c3,0x94692fd0a33351d51d23939c91bb6926,0xa8d2c690a692969330e69233ed4c6936,0x6969893b1e69893b1e690a0a0e6920a0,0x363f51d69692269690a0a3322297f692,0x9e9c9267f690a29e912fd4c69343bd0a,0x39e951d692690a36969e939bb696b3b6,0x9692e391b3941d41d3939639c1dc1d39,0x90e391169690e394bdc911189396e2c3,0x9c9c91139390e693939690e39c9c9696,0x4c3910e39b4fc9111ce398a7f6969393,0x9392224a0e391ec92cf392b0e391e10e,0xa33369be2c9e698c7f223939c9c9113,0xa3cf690a0e69332331e4c6930e693fd,0xf2269690a0a333969228a0e690a0a20a,0xf2c398ee2c51d89398936dc924d185c,0x94c5bbd4c24d4c4f36d24d6cfe951d69,0x2c51d5a6b36d86f5b5d2c492951d24d9,0x4d51d63f51dba51d5a0b77f898951ded,0x82f2c896b36d51d24d51d1b0ba7f36d2,0x4d424d31f36d0e24d85f2c51d4f2c51d,0xd2936d24d24da94c24d24d5bcd4c24d2,0xb4cf5936d36d3bf36d36d5b6d2c4936,0xe2cbad7f5ab7f5a36d36d24d24d3951d,0x3912dc99b7b2c61c1c61c424fd8c61cd,0x1c8989e922289222e922692e239fd2c2,0x23692235fd8e61ce61c3e2de2d2228c6,0xd0a99e9290a20a69220ae2d3e61ce943,0x926922f61c0ae61c389e9e93e23969e2,0x19e919221951f8071c071c19e7fe2d2e,0xa6a26a241daae9aa22aae2d196262c1d,0xc19e9e922e96b892893e2892e922e2da,0x23922b39217cfe2d222e922171caa071,0xc2112159d8271c271c13926922393969,0x9394a3e2371cc9a92c9c92c9271c1271,0x939bb69bb69e988cf1e2371cc9271c1e,0x3e9219369daa1919369e9e939e9bb696,0x9e92e922aa0ae9e90ae92aa0a193e9e9,0xe96e9c1de98acfe9e922aa0a193bb69e,0xdaa0e19890ee939e9bb69e9e96ae941d,0x92e9aaaae9e92aaaa1919e9e92191979,0xd18ccfe9e922aaaa19190ee92e922e9e,0xe9e2d89289e9e9e2d69ff2c3912dc964,0x49294bfe2d64d64d4c94c5bdf3f64de9,0xe2d59e2de7fe2d59e2d590b77fe2df3f,0xe2d64de2d0b0b8cff3f64d8989e2d7cf,0xe64df7f0b8959103c21d59003c59f3f,0xf3f5964d64d459cb59d94ccb596bdf3f,0x64de9e2d0b4cf5949f3f8b59f3f5903f,0xd391b39ef2c59bcf599cf59f3ff3f64d,0x92911189dc9111f94c391393933d3933,0x22290ec92939293939a61c2b0e3920e3,0x66a6a33d6a6a303c7b22c92b1e39117b,0x6a29403c21e6a293923941d3e6a4dd6a,0x81faa1919108f29603c26a6a503c396a,0xae941d0ee922b391916e9c1d0ee92139,0x9e92e9e92e9239e96b8939e93939aa86,0x44e4f29444803ce2d1ee9239aac91918,0x89892929392929392929898944394439,0xfd294448989221e392929440e8922e39,0x3c21e2989892440a4c2444a05c21e46,0x29440e892e269289892292913f20e294,0x41d41d3939639c1dc1d393989893e229,0x9390afc911154d1e3969398939391b39,0x4a2e391ec996f392b39391e11a4c3913,0x39897e39dcf4a223939c9c9118939222,0x2b0e391e1b05c3910e3999dc9111892e,0x23939c9c91189391e20e391ec9503c39,0x1c0e571c2b03c222692e92e2a03c4a2,0xa571c3a4c2571c22c05c2571c2326ddc,0x8a228ac01c5bf2c01c22603c2b920a28,0xf3e8918f8a1e2c01cc01c571c571c892,0x442b905c1e47bd294440e8928f0e8928,0x9294b892c0e292b303c1e29444be94c4,0xdcf5a2929448989595a803c59ed2c5a2,0x89891e4244244c7d2944418f59a03c5a,0x29442e892e239289891e7b2297b22929,0x989415c445a4c447dd2944489893e229,0x2ecf229294422898938f2929c6f29298,0x891e466964c1d42448dd294448989fcf,0x396989891e296a696a2941d7b2292989,0x9444893b1e69222929447e8920e69269,0xc2929d6f29298989715c446a4c447fd2,0x89313c690df22929442e892698989113,0xd4a398989394a3923929293939443989,0x9c91a2c392b39117a4c39139abdc9154,0x671c2b39101c14a4a2c914e20e39239c,0x71c101c101c14a54d4a39394a4a39239,0xc9c94ac9671cc94a4a114a1101c1d7d6,0x1c189394a4a0df4a224aecf4a22a94a,0x6b898928a23927b241e4a48f2671cc91,0xa871c228a304f22bbd804f893b69e95b,0x204f8a8a2804fe95bbb692698a4e2b90,0x80e04f692513c5be98a228a8a222871c,0xe8a3a2c871c28a8a30e8a9a4c04f28fd,0xe8a48f2871c804f04f8928a22b98a0a0,0x939fd0a1e30e6933d6933d696a692331,0x2969290a0e6927b220a0a20e6920e692,0xe6a33d6a6a613c290a0a1e692233290a,0x2989f690e6a7b20e6a2696a6aadd6a61,0x71ca71c3913c296a6a813c691df21e6a,0xa0a69220ae2d362628b3369223a9d8a,0x28923b691e297f69269e2d0a6a26a2fb,0x3ce2d2226922b71c0aa71c3892e269e9,0x297b229298989446944244b6d29444a1,0x1e69222929440e89bb1e698989292969,0x5c294d21205f74d0e94d4e2396e2893b,0x74d74d2221df2a92c924a94d94d222d1,0x69b13c4a1e274d74d94d94d8924a224a,0xe6939696a6941d41d6969669c1dc1d69,0x20a0a3330e692331af0a333bb69693b1,0x20a0a333b698a1e691e20e690e0a0e69,0x693b1e6920e69290e694692df8a69692,0x15c6930e69233afd0a3333b698d13c69,0x91e20e690a0a813c690a0e6920a0a33e,0x8989023c3e893df8a6969220a0a333b6,0x15c1e43b4c44b22c294444df6b1e896b,0xd2cba1e291b613c1e297bf29291e41bc,0x13c592929448989e7f5963fbaa13c59e,0xc993223c369ea2caf0c33dfba2dfbab,0x290a38f7b233f990a26929325f925caf,0xd0a33373f295df0a523c69423c2af0c3,0x90a692969330e69233e25c69369469bf,0xa332226df692690a0a0e6920a0a823c6,0x1f8a71ca71c3a23c51d69692269690a0,0xa69220ae2d35b4c2a71c2432369223c,0x89895e26df69269e2d0a33f2992290a2,0xb1e244227dfe2d2226922b71c0aa71c3,0x22cfd74d0e94d8928c23c1e269222297,0x4d2228bf274d2224a94d2226b4c294d2,0xde23c4a2274d74d94d94decf4a5e24a7,0xd1f74d0e94d28f23c22274d74d294d94,0x94d8924a74d423c74d24a94da25c94d2,0x291e69446969233c4a133c274d74d94d,0x30e69233cdd0a3338d13c1e6920e6929,0xe690a0a523c690a0e6920a0a33b25c69,0x9c71c0a69201c3333c8a220a0a331e20,0x1c3cbdc71c201c201c3e3f8433c6926,0x33b69fcf8a28a0ae6fc71c0a8a38b4c2,0x8989733c3e898df8a133c2c71c0a201c,0x29f6f2929d25c449b4c44c6d294444df,0x294441b82be23c292944898981b73f29,0x41d29898944ab4c3944463964c1d4e1f,0x9e90e398989292907f390e291b396a29,0x4289892e91e392929443e89e939391e8,0x70f898939833c4a2894abb692297b224,0x22a9c99bf260f24a1bb4c270f2dbd60f,0x70f70f4a4a260f70f224a4a2392394a2,0x1f60f0e70f392933c4a24a22260f60f2,0x4a22a94ac90e4a60f24a4a10e4a70f2f,0x69bb695b1e4aa33c260f60f70f70f892,0x193eddaa19193e3f0ebb6969e9bb69bb,0x9e90ae9aa0aabfaa0ae9e93e9193db4c,0x98a8aa33c2aa0a1933b69e9e92e98a2e,0x3b0e69bb69696a6941d69669c1d69e9e,0x90ac9696922b39316969213942f0a331,0x8b33c69692390ac9312e692396969393,0x911639c1d39c1d39e9e90e3910fc9111,0x92e96e39c981b3941d3941d39e9e90e3,0x3939e9e93939c9c91189398d33c3939e,0x8f33c]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8_1 : List (List Nat) := decSt W_tab 313 [0x6b6999520bf11,0x57da0c87cfb,0x5793ae0144b,0x6b6999520bf03,0x834b03310e1,0x57db3098131,0x5ff41219bba,0x57db3098118,0x1e0e526c3435d,0x57db309810d,0x48c4ed17a,0x57db309810a,0x6c86387d8,0x57da0c87d2f,0x57e036c290f,0x57da0c87cf8,0x6b6999520c175,0x834b0331353,0x5793ae016fc,0x5f1d4fd88a4,0x5793ae016c5,0x47a0dcd65,0x1e3a0986e7326,0x5793ae016ba,0x2503a1d88,0x57dba5028a7,0x593fd307b85,0x48fedac42,0x853e7140612,0x238bab595780,0x1d0ef1a385]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_8_1 : LevelNA s12_T 8 s12_d_8_1 := levelStepA_fast (nl := 518) (nx := s12_x_7) (decHints s12_P 1483 [0x239f6d2b393954d139224a394ac9c911,0x239bb2c392b391c4c39139a5fc911e39,0xd41dc9654d81243c2c919df2224a0e39,0x4aff6d54d54d1e9343c692894a4a6af6,0x92bbbff6d2b394a154d12beb4c54d139,0x443c4a8c23c224a4a39392394ac9f6dc,0x2692e9268f4a58f254d39f6dc954d189,0xc3d2258f222d5d0a1e284d3222743c6e,0x214d222c3dc3d3c4c2c3d22220f14d0e,0x3c14d14dc3dc3d39248f22214d14d27f,0x9df4a39394aa9bb61d13939889889884,0xbb33c492929e1d61d4461d8b43c4a27b,0xb4c61d61d52fe1d61d89894a68f4a1b2,0xa5aebc7f8be1d3b17fe1de1d4a61d3bf,0x94a843ce1d61d4ae23c4a590e4aa03c4,0x8f43c4a8d43c4a8be1d4a61d4adcf5a8,0x33c59495a2929e1de1d61d5a4461d61d,0x93b0c4c0e61d5a0ede1d0e61d043c5ac,0xa9cf59d7f5ae1d593bcbf0ee1d5b61d5,0xc9c9e71c211943c59e1de1d61d61d394,0xe71ce71c139220e3922b39214a222a92,0xe71c169392e2f71cc92c9e71c12162f8,0x11d5fc9111393925e398153c22f71cc9,0xb393905d392b39c9c911393934d39139,0xf393922c9c9111e398353c3939222c92,0x954d18753c22a9f6dc9c954d54d118ad,0xff6d54d54d14a0e392f6d39f6dc954d3,0xc953c4a8f23c224ac9f6dc94a154d172,0x7e39b53c4aa53c2f6dc954d154d39a43,0xb391e2b393934d391391e182fc91114a,0xc911890e39c53c39239222393905d392,0x2d53c222c9222123922239394a4a22c9,0x2220e14d2220ec3d22292f14d0ec3dbe,0x14d2c3d22878f14d14dc3dc3d692a33c,0xd0ec3d2a53c214d14d2c3dc3d28063c2,0xdc3dc3d84d234d214d14dc3dc3da2f14,0xaa94ac94a61d4a14a390e4a888f14d14,0xb53c4a2b153c0ee1d0e61d8bdf4a4a24,0x1d4a4a61d4a61d61db2fe1d0e61d4a4a,0x61d890e4a233c4ab13c0e8be1d8be1de,0x8be1d4a61d4a663c4a2b78fe1de1d61d,0xd5afe1d0e61d2b253c0ee1d0e61d8ddf,0x1de1d61d61d8961d34d8be1de1d61d61,0x396a1b393941d39663939c1d392b83fe,0x3911bb690e39c2fc911189891e39e939,0x939c9c9113939e92693e39c9c9bb690e,0x6969669c1d69233e5f0a3338a8fbb693,0x69221e690a0a69696a6941d6920a0a33,0xdf1e69220a0a330e693b69b63c693969,0x9e9e63ce939e96ae941de96e9c1de98e,0xa193e9e91969ac4c1931edaa1919389e,0x98a2e9e9be2c69aa0ae9e9aa69fbfaa0,0x5bbb69d53c2aa0a193890ee98d13c696,0x698a073c2b90ad1d36969db896b89c8f,0x98ac8fbb21d1ba8f4929d1d4e9e98a69,0xa0e43d47f8a0ed1dbc4c30f43dd1d898,0x8a78f43dd1d0e8a3df8aba8a59db5cf8,0x3c21d8a8a173c8a43d8ad1d8a2dfba89,0x1dfdfbab8f5949ba2921dd1dba421d27,0xd59d1d21dd1dbacc4cd1d59f5f43d0ed,0x1d698abcf59de2c6b43deb43dba57f43,0xcaa1ee9975c191ee983f5943d43dd1dd,0x9369e9e920e69bb69e9473c5b1ee9373,0x69e9e922aa0a2aa0a193219306faa191,0x33369773c6923e698573c22aa0a19339,0xa69690a6920a0a33696936923316f0a,0x98973c6969220a0a331e69873c69220a,0x9e9e91969e9e9b73c0ee9aa0ee9190ee,0x1939afaa191938a6969773c69e9e9aa6,0x193bb69e9e98a2aa0a0cfaa0a193ec4c,0xf19d73ce9aae919e9c73c8a063c2aa0a,0xf311caa8a19fc4ce3f19aaf311ce3fe3,0xc743c311caae3f1989e98ab03c8aaa1c,0x36933233372c0a3338a5e69e73c8a163,0xb0e6926922269690a690a0a20a0a6969,0xa201c698a5be98a69698a8a220a0a333,0x43dd1dd1d2bf8a28ab98a0a8ad1d8a38,0x3d0ed1d8a8ae73c8ac73c8a2b573c43d,0xc2c43d43d8a8ad1d8a0d4cd1dd1dbaf4,0xc43d43dd1dd1d890e8a18f0e8a43d8aa,0xd183c8a43d8ad1d8a8df083c8a88f843,0xd1d572c43d0ed1d2b673c43d43dd1dd1,0x1dd1d89d1d84d8abc2c43d43d1d4cd1d,0xd482d4c444caf2944498f943c43d43dd,0x29296a2941d298cc2c0e2989894464c1,0x9e9383c69283c898928f89db0f2c8989,0xc7b9df29294489733c89023c898928f8,0xe44d4c44daf294448989db073c54d443,0x9896a2941d2e29ec2c2929898964c1d2,0xb0e894df896b0e89e9e9390ee96cf6b8,0xeaf2944489891ee9bdfb43c292944896,0x9483c89892929fc2c292989894419f44,0xae89e3fe9cdfc43c292944894df0e89e,0x3e2980d2c0e293e486d4c444d2f29444,0x3c8d43c2929448989f7f88583cab4f2c,0x5e48d4c4426f294446e89eb173c68f88,0x21d8983c103c21d85f2c5e292d2c2929,0x8f21d273c21dddff43c2929448989f7f,0x9293d2c2929449d4c44faf294443e89c,0xe73cd83c863c053c29294489898b83c2]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_d_8 : List (List Nat) := (s12_d_8_0 ++ s12_d_8_1)
theorem s12_l_8 : LevelNA s12_T 8 s12_d_8 := (LevelNA_append s12_l_8_0 s12_l_8_1)
def s12_x_8 := toC16 s12_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_8 : 133 = s12_d_8.length := by decide +kernel
def s12_d_9 : List (List Nat) := decSt W_tab 313 [0x3ac4a22,0x47dbe8afe,0x57da0ccfde6,0x5ac921451b0,0x57da0d774bd,0x3c2092c8614e,0x57db4d4756c,0x48e19c5d9,0x51fc3d604616,0x57da0c87cee,0x47db59a2d,0x57da0c87cf0,0x47a0dcd5d,0x57da0c87ced,0x6b62283bb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_9 : LevelNA s12_T 9 s12_d_9 := levelStepA_fast (nl := 133) (nx := s12_x_8) (decHints s12_P 691 [0x90f33d6a888888888888888888888e5d,0x8888824f33d6a33d6a65da9d861c6a6a,0x188886ed6a8d8d861c6a885ad6ab9f6a,0x1369b6d1398cbd61c1d39cb8081c081c,0x1cc90a6924f2b3989ad6ac941d39081c,0x9081c18bad695cd39867d2898aad3918,0x281c281c19887cd697ed396cd39181cc,0xaa281c196e9c1d19e919b1f281c19bb8,0x2867d2381caa6ae941daae9aaa9f381c,0xad2381caa281c1989e9f8d2e9dad29ed,0x1d417da61c481c481c488b0fe98cde9e,0xc941d29894481c48bdd481c148fdd61c,0xad398929a61c2984ada61cc929834f6a,0xa61c29481c4890bd289aed892399cd2a,0x1af4466d29444acd8996d216d3987d39,0x941d0e8929293cd29298989c1d0e8944,0x44f898919d8997d8989aed896b5cd898,0x14f14f41e89888c0f2929448989bcd89,0x9414f3448c5f63c1d4c22c14f435d89f,0x989f0a2929854f6a0a41d295ad89f298,0xe0f8997d892dad2bad69d9f2aad69892,0xf4bed8929d6974f69e9f289f2914f489,0x9f29894b2f14f415f14f476d89f14f14,0x14f419d890bd8ded8929ced89f294ed8,0x94425f4498d29444ecd89888dcd89f29,0x898941d0e8929295ed29298989c1d0e8,0x98a4f29294489e0f0e8994f0e89e9e8d,0x41d41d05dc9639c1dc1d34d11e890fde,0x75d05d34d34d18939881bd39f0f21b39,0xd05dc905d3934d134d18bfd34d134d39,0xd285b16d39ead27ed3905dc905dc98d8,0xdd0e05d0e34d88fcd205dc934d14bdc,0xd4b6be9f1e05d1e34da5d05d0e34d888,0x9669c1de98883bd05d05d34d34dc1d34,0xd84d33b69c4fe93fd69b4fe96a6941de,0xd0a84d384de984d6945f84d3b5dd5d84,0xf28cde97cd69d5d0ad5de9d5d6947dd5,0xd84d85b3bd2d5d0a84d30fde929d69d0,0x84d84d2cdd5d0e84d88884fdd5dd5d84,0x84d7b96dd5dd5d7add5dd5d84d84dcfd,0x9689c1d898bb6bfcdd5dd5d84d84dc1d,0x427d2944485bd1e8979d0e896a8941d8,0x898929892929a0f2929898948944d1f4,0x2929448989ecd89bed0e89acd896b8ed,0x681c4889d8971f8929894895b3b6b39d,0x298ad781c29681c4cdd681c480f8681c,0x3b6b01f781c29681c4c1d896bcad781c,0x5b]) s12_cfg s12_l_8 s12_n_8 rfl (by decide +kernel)
def s12_x_9 := toC16 s12_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_9 : 15 = s12_d_9.length := by decide +kernel
def s12_d_10 : List (List Nat) := decSt W_tab 313 [0x47da6ac28]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_10 : LevelNA s12_T 10 s12_d_10 := levelStepA_fast (nl := 15) (nx := s12_x_9) (decHints s12_P 31 [0xd41d41d1ec1d75dc1dc1de5d41d0ec1d,0x817d41d41dc1dc1d88888865d1e41d46,0x8888]) s12_cfg s12_l_9 s12_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 11 := lowSearchA s12_B s12_l_10 (by decide +kernel)

def s13_T : Nat := 3732920037313739514
def s13_R : List Nat := [0,1,2,3,4,5]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,32,34),(2,0,4),(3,17,25),(4,0,16),(5,2,34)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (14757395258967641292,11,[0,2,5,3,4]) := mkSliceA (w := 2) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceDA := [(14757395258967641292,11,[0,2,5,3,4])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[1,3,4,6,9,12,16,25,28,31,33,34,36,47,55,61],[0,2,8,17,20,32,63])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,64,512,4096,65536,33554432,268435456,2147483648,8589934592,17179869184,68719476736,140737488355328,36028797018963968,2305843009213693952]
def s13_QM : List Nat := [1,4,256,131072,1048576,4294967296,9223372036854775808]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 127 16 7 128 (ofL [72624976668147841,35461414388744]) (ofL [1152921504606846975,4503599627370495]) s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_11 : List (List Nat) := decSt W_tab 313 [0x3547b7aca86a0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_11 : LevelNA s13_T 11 s13_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x1ffe0]) s13_cfg (LevelNA_nil s13_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 12 := lowSearchA s13_B s13_l_11 (by decide +kernel)

def T_raw : Nat := 3732920037313739514
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s13_B (by change LowNA s13_R s13_T 12; exact s13_L) h hlt

end PEqualNP.Outside.L_lib_25131

theorem PEqualNP.Outside.L_lib_25131 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3732920037313739514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro h
  have hlb := PEqualNP.Outside.L_lib_25131.lower 11 h
  omega
