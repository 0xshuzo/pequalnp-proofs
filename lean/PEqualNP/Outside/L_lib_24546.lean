import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_24546.Base

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def Zcc (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
lemma ZZ {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
lemma Zis {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (Zcc d) b a := by
  rcases ZZ h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, Zcc, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
lemma ZoB {u d} (h : allowed u d) : allowed u (Zcc d) ∧ Zcc (Zcc d) = d := by
  rcases ZZ h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def ZU (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ ZU u target k (insert (bin d a b) U)
lemma ZU.stop {u} {target : Sig} (hp : proper target) : ZU u target 0 {target} := ⟨rfl, hp⟩
lemma ZU.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZU u target k (insert (bin d a b) U)) :
    ZU u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
lemma ZU.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), ZU u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (ZU.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZU u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (ZU.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : ZU u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma Zdi {u target k S} (h : ZU u target k S) : ∀ a ∈ S, proper a := by
  induction h using ZU.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma ZoC {u target k S} (h : ZU u target k S) : S.card ≤ k + 1 := by
  induction h using ZU.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma Zar (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma ZaE (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma Zaj (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma Zav (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
lemma Zao {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
lemma ZbJ (a : Sig) : nrm false a = a := rfl
lemma ZsF (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, Zaj, Bool.not_true]
lemma ZoD {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
lemma Zit (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
lemma Zjt (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, Zaj, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, Zit]
lemma Zcg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
lemma ZjI {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact Zcg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma ZaU (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
lemma ZoE (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply Zao
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ZaU, ha, hb, Zav, Zaj, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def ZaJ (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma Ziu (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Zao <;> intro i <;>
    simp only [Zav, Zar, ZaE, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma ZqU : neg zero = one ∧ neg one = zero := by decide
private lemma Zcs {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma Zju {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := Ziu a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := Ziu b
  by_cases he : a = b
  · subst b
    left
    rcases ZZ hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases Zcs ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases ZZ hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases ZZ hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases Zcs hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases ZZ hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases ZZ hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
lemma Zdj (a : Sig) : nrm true a ≠ one := by
  intro h
  have := ZsF a
  rw [h, ZaE] at this
  exact Bool.noConfusion this
lemma ZgN {u w a b} (d : Bool) (ha : ZaJ u w a) (hb : ZaJ u w b) :
    ZaJ u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := Zju (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold ZaJ
    simp only [ZbJ] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := ZoE d a b
    unfold ZaJ
    rw [eq]
    exact Zju e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨Zdj a, Zdj b⟩)
lemma ZaW {u w} {v : Sig} (h : v = zero ∨ v = one) : ZaJ u w v := by
  refine Or.inr fun hp => ?_
  have := ZjI hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma ZcL {u} (w : List Sig) (i : Nat) : ZaJ u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ZaW (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
lemma ZqV {w a} (h : ZaJ true w a) : ZaJ true w (neg a) := by
  unfold ZaJ
  rwa [Zjt]
def ZG (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma ZqW (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ZG g = false) :
    ZaJ u (w.map (nrm u)) (gv w g) ∨ (ZG g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : ZaJ u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply Zao
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ZaU, ZaE, Bool.and_true]; simp only [ite_true, ZaU, Zar, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (ZaW (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (ZcL w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact ZgN d (ZcL w i) (ZcL w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact ZaW (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, ZqU]))
    | cons i l => exact ZqV (ZcL w i)
private lemma ZoF {u target} {w : List Sig} {z : Sig} {k S c} (h : ZU u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ ZU u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := Zdi h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : ZU u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, ZU.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma ZoG (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (Zar _).symm
  | some a => rfl
private lemma ZsG (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, ZoG]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact ZaE _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [ZaU]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact Zar _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [ZaU]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [Zaj, Zar]
    | cons a l => exact Zaj _ _
private lemma Ziv (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, ZsG i g w (hg g (List.mem_cons_self ..))]
abbrev Zr (R : Type) := R → Bool
def inv {R} (a : Zr R) : Zr R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Zr R) : Zr R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Zr R) : Zr R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Zu {R} (a : Zr R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Zr R) : Nat := by
  classical exact if Zu a then 1 else 0
noncomputable def mass {R} (xs : List (Zr R)) : Nat := (xs.map cost).sum
def Zn {R} (u : Bool) (pool : List (Zr R)) (v : Zr R) : Prop :=
  v ∈ pool ∨ Zu v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Zr R)) := ∀ a ∈ xs, Zn u pool a
def ZC {R} (u : Bool) (roots : List (Zr R)) : Nat → List (Zr R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Zr R)) (a b : Zr R), ZC u roots p bank ∧ Zn u bank a ∧
      Zn u bank b ∧ c = combine op a b :: bank
lemma ZC.start {R u} {roots : List (Zr R)} : ZC u roots 0 roots := rfl
lemma ZC.two {R u} {roots : List (Zr R)} {p bank a b} (op : Bool) (h : ZC u roots p bank)
    (ha : Zn u bank a) (hb : Zn u bank b) : ZC u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
lemma ZC.ind {R u} {roots : List (Zr R)} {motive : ∀ p bank, ZC u roots p bank → Prop}
    (start : motive 0 roots ZC.start)
    (two : ∀ {p bank a b} (op : Bool) (h : ZC u roots p bank) (ha : Zn u bank a)
      (hb : Zn u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (ZC.two op h ha hb))
    {p bank} (h : ZC u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Zr R) : Nat → List (Zr R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Zr R) (rest : List (Zr R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
lemma Run.stop {R u} {goal : Zr R} : Run u goal 0 [goal] := List.Perm.refl _
lemma Run.perm {R u} {goal : Zr R} {s : Nat} {xs zs : List (Zr R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
lemma Run.two {R u} {goal : Zr R} {s : Nat} {a b : Zr R} {rest : List (Zr R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
lemma Run.ind {R u} {goal : Zr R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
lemma Zbm {R} (a : Zr R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
lemma ZgO {R} (a : Zr R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
lemma Zay {R} {a : Zr R} (h : Zu a) : Zu (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma ZaR {R} (a : Zr R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
lemma Zdq {R} (a : Zr R) : cost (inv a) = cost a := by
  have : Zu (inv a) ↔ Zu a := ⟨fun h => ZaR a ▸ Zay h, Zay⟩
  by_cases h : Zu a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Zu (inv a) from fun x => h (this.mp x), ite_false]
lemma ZaV {R u} {bank : List (Zr R)} {a} (hu : u = true) (h : Zn u bank a) : Zn u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (ZaR a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (Zay h))
  · exact Or.inl h
lemma ZhQ {R} {a b : Zr R} (op) (h : Zu a) (g : Zu b) : Zu (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
lemma ZhR {R u} (op) {a b : Zr R} {bank}
    (h : Zu a ∨ Zu b) (ha : Zn u bank a) (hb : Zn u bank b) : Zn u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
lemma ZaF {R u} {bank v} (w : Zr R) (h : Zn u bank v) : Zn u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
lemma ZjJ {R u} (roots : List (Zr R)) {p bank a b} (op) (hp : ZC u roots p bank)
    (ha : Zn u bank a) (hb : Zn u bank b) :
    ∃ q next, ZC u roots q next ∧ Zn u next (combine op a b) ∧
      (∀ v, Zn u bank v → Zn u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Zu a ∨ Zu b
  · refine ⟨p, bank, hp, ZhR op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Zu a <;> by_cases cb : Zu b
    · simp only [cost, ca, cb, ZhQ op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Zu a := fun h => c (Or.inl h)
    have cb : ¬Zu b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ZC.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => ZaF _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
lemma ZdA {R u} {bank : List (Zr R)} {d a b} (hd : allowed u d) (ha : Zn u bank a) (hb : Zn u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Zn u bank x ∧ Zn u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases ZZ hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, ZaV hu hb, rfl, Zdq b⟩
  · exact ⟨false, inv a, b, rfl, ZaV hu ha, hb, Zdq a, rfl⟩
lemma Zdk {R u} (roots : List (Zr R)) {p bank a b} (d) (hd : allowed u d) (hp : ZC u roots p bank)
    (ha : Zn u bank a) (hb : Zn u bank b) :
    ∃ q next, ZC u roots q next ∧ Zn u next (comb d a b) ∧
      (∀ v, Zn u bank v → Zn u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := ZdA hd ha hb
  rw [e, ← cx, ← cy]
  exact ZjJ roots op hp hx hy
lemma Zaz {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
lemma contraction {R u} {goal : Zr R} (nc : ¬Zu goal) {s ws}
    (h : Run u goal s ws) (roots : List (Zr R)) {p bank}
    (hp : ZC u roots p bank) (hs : supply u bank ws) :
    ∃ q next, ZC u roots q next ∧ Zn u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := Zdk roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases Zaz hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Zaz hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := ZgO a (kept kb b rest) ka
    have hlen' := ZgO b rest kb
    rw [Zbm] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [Zbm, Zbm]
    omega
def observe (a : Sig) : Zr Row := fun r => bit r a
def table (f : Zr Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma ZaA (f : Zr Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma Zbp (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact ZaA (observe v) ⟨j, hj⟩
lemma ZhS (f : Zr Row) : observe (table f) = f := by funext r; exact ZaA f r
lemma Zjv (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact Zaj _ _
lemma ZfW (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, Zav, comb]; split_ifs <;> rfl
lemma Zch {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
lemma ZaG {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
lemma ZaS (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma ZaK (a b : Sig) (U : Finset Sig) :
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
lemma ZqX {u} {T : Sig} {k S} (h : ZU u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using ZU.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := ZaG kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := ZaG ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [ZaS, ZaS, er]
      exact ZaK a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, Zch, Zch, ZfW] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma ZoH (f : Zr Row) : table (inv f) = neg (table f) := by
  rw [← Zbp (neg (table f)), Zjv, ZhS]
lemma Zjo (d : Bool) (f g : Zr Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply Zao; intro r; rw [ZaA, ZaU, ZaA, ZaA]; cases d <;> rfl
lemma Zbq {u} {bank : List (Zr Row)} {a} (h : Zn u bank a) :
    ZaJ u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply ZaW
    cases b
    · exact Or.inl (Zao fun i => (ZaA _ i).trans (Zar i).symm)
    · exact Or.inr (Zao fun i => (ZaA _ i).trans (ZaE i).symm)
  · have := ZoH a
    refine Or.inl ?_
    rw [← Zjt, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
lemma ZfX {u} {roots : List (Zr Row)} {p bank}
    (h : ZC u roots p bank) {T k S} (run : ZU u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ ZU u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using ZC.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, Zjo] at sub
    have rep := ZgN d (Zbq ha) (Zbq hb)
    obtain ⟨k', S', hk, run', sub'⟩ := ZoF (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def Zae (a : Sig) : Bool := !(bit 0 a)
lemma ZsH {u} {w : List Sig} (h : w.all Zae = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact ZoD (by have hw := List.all_eq_true.mp h a ha; simp only [Zae, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
lemma ZjK {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : Zae T = true) (nR : roots.all Zae = true)
    (h : ZC u (roots.map observe) p bank) (hit : Zn u bank (observe T)) :
    ∃ k S, k ≤ p ∧ ZU u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := Zbq hit
  rw [Zbp] at hm
  unfold ZaJ at hm
  rw [ZoD (by simp only [Zae, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := ZfX h (ZU.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, Zbp, List.map_id']
  rw [e, ZsH nR] at hs
  exact hs
lemma Zbc {u T k S} (h : ZU u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using ZU.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [Zav, Zav, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
lemma Ziw {u T k S} (h : ZU u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := Zbc h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
lemma Zct {u T k S} (h : ZU u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using ZU.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [Zav] at hp hn
      subst none
      rcases ZZ hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Zsf (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ZC u (roots.map observe) p bank → Zn u bank (observe T) → L ≤ p
def Zw (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬ZU u T k S
def Zcv (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
lemma Zdr {u roots T L} (hp : proper T) (nT : Zae T = true) (nR : roots.all Zae = true)
    (essential : ∀ a ∈ roots, Zcv T roots a)
    (noRun : Zw u T L roots.toFinset) : Zsf u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := ZjK hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact Ziw run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma Zbd {v : Sig} (hv : proper v) : ¬Zu (observe v) := by
  rintro ⟨b, h⟩
  have hr : ZaJ false [] v := by
    apply ZaW
    cases b
    · exact Or.inl (Zao fun i => (congrFun h i).trans (Zar i).symm)
    · exact Or.inr (Zao fun i => (congrFun h i).trans (ZaE i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
lemma ZoI (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
lemma ZjL (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def Zcw (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
lemma Zx (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
lemma ZQ (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
lemma Zal (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
lemma ZaX (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
lemma ZaM (w p : Nat) : Zcw w (Nat.pow 2 p) = w.testBit p := by
  unfold Zcw
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [ZQ, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [ZQ, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
lemma ZfY (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply Zao; intro r; rw [Zav, Zx, Zx, Zx]
  by_cases h0 : o = 0
  · subst h0; exact ZQ a b _
  by_cases h1 : o = 1
  · subst h1; exact Zal a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [ZaX, ZQ]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [ZaX, ZQ]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma ZqY (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
lemma ZoJ : W full = one := by
  apply Zao; intro r; rw [Zx, ZaE]; revert r; decide +kernel
lemma ZcM {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def Zah (R : List Nat) : List Sig := R.map fun i => W (xN i)
def ZY (u : Bool) (R : List Nat) (T L : Nat) : Prop := Zsf u (Zah R) (W T) L
def ZA (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (Zah R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev ZxW (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ Zae (W T) = true ∧ (Zah R).Nodup ∧ (Zah R).all Zae = true ∧
  (∀ a ∈ Zah R, Zcv (W T) (Zah R) a) ∧ proper (W T)
lemma ZbK {T R E} (h : ZA T R E = true) : ZxW T R := by
  simp only [ZA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ Zah R, Zcv (W T) (Zah R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [Zx, Zx]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [Zx, Zx]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (Zx 0 T).trans h0; simp only [Zae, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (Zx 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [Zae, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, Zar, Zar] at hd; exact hd rfl
      · intro hh; rw [hh, ZaE, ZaE] at hd; exact hd rfl
lemma ZxX {u T R E K} (hB : ZA T R E = true) (h : Zw u (W T) K (Zah R).toFinset) :
    ZY u R T (K + 1) := by
  have b := ZbK hB
  exact Zdr b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
lemma Zbu : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def Zak (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma Zbn {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
lemma ZoK {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (Zak ws a b d ka kb).length ≤ cap →
      Zw u T (cap - 1) (Zak ws a b d ka kb).toFinset) :
    Zw u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using ZU.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := Zdi tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, Zbn (hn.erase _) b, Zbn hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [ZaS, ZaS, er, he, her]
      exact ZaK a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := ZaG kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (Zak ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ZaG ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (Zak ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := ZoC tail
    have len : (Zak ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Zci (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def Zac (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def ZO (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def Zab (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
lemma Zcj (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zab rest a b z ka kb).map W).toFinset = (Zac rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [Zab, Zac, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
lemma ZdB (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (Zab rest a b z ka kb).length = (Zac rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [Zab, Zac, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
lemma ZjM {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ Zab rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [Zab, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
lemma ZgP {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (Zac rest a b z ka kb).Nodup) :
    ((Zab rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((Zab rest a b z ka kb).map W).toFinset.card = (Zac rest a b z ka kb).length := by
    rw [Zcj, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, ZdB]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
lemma ZbA : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (ZbA h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
lemma Zix {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
lemma ZgQ {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := Zix h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => ZcM (h2 x hx) (h2 y hy) e⟩
def Zt (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Zw u (W T) k (s.map W).toFinset
lemma Zs (u T k) : Zt u T k [] := fun _ h => by cases h
private lemma Zaw {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || ZO z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || ZO z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact ZoJ))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
lemma Zv {u R T E K W'} (hB : ZA T R E = true) (hI : Zt u T K W')
    (h : W'.contains (R.map xN) = true) : ZY u R T (K + 1) := by
  apply ZxX hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [Zah, List.map_map, Function.comp_def] using this
def Zm {R S : Type} (rows : S → R) (a : Zr R) : Zr S := fun r => a (rows r)
lemma ZhT {R S : Type} (rows : S → R) (k : Bool) (a : Zr R) (ws) :
    (kept k a ws).map (Zm rows) = kept k (Zm rows a) (ws.map (Zm rows)) := by cases k <;> rfl
lemma Zbr {R S : Type} (rows : S → R) (d) (a b : Zr R) :
    Zm rows (comb d a b) = comb d (Zm rows a) (Zm rows b) := by unfold comb; split_ifs <;> rfl
lemma Ziy {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (Zm rows goal) s (ws.map (Zm rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, ZhT, Zbr] at ih ⊢; exact Run.two op hd ka kb ih
lemma ZdC {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Zu (Zm rows goal)) {roots : List (Zr S)} {p bank L}
    (hp : ZC u roots p bank) (hs : supply u bank (ws.map (Zm rows)))
    (hl : ∀ q bs, ZC u roots q bs → Zn u bs (Zm rows goal) → L ≤ q) :
    L + mass (ws.map (Zm rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (Ziy rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev ZI := Nat × Nat × List Nat × Bool
def Zd (u : Bool) (R : List Nat) (T : Nat) (s : ZI) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ Zah R, Zn u (roots.map observe) (Zm f (observe a))) ∧
    ¬Zu (Zm f (observe (W T))) ∧
    ∀ p bank, ZC u (roots.map observe) p bank → Zn u bank (Zm f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def ZdD : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && ZdD xs
lemma ZoL {l : List Nat} (h : ZdD l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [ZdD, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def Zbv : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => Zbv vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
lemma Zck (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
lemma ZqZ (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    Zbv vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
lemma ZbC (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (Zbv vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [Zbv, ih _ _ hni, Zal, Zck, decide_eq_false hne, Bool.and_false, Bool.or_false]
lemma Ziz (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (Zbv vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [Zbv, List.getElem_cons_zero]
      rw [ZbC vs _ _ v hv_not, Zal, Zck, hw v (List.mem_cons_self ..), ZjL, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [Zbv, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [Zal, Zck, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def ZiA (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  ZdD vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := Zbv vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
lemma Zl {u R T E R' E' G d L vs w flip} (_hB : ZA T R E = true) (hB' : ZA G R' E' = true)
    (hL : ZY u R' G L) (h : ZiA u R T R' G d vs w flip = true) : Zd u R T (d, L, vs, flip) := by
  have b' := ZbK hB'
  simp only [ZiA, ZoI, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := ZoL hnd
  let f : Row → Row := fun r => ⟨Zbv vs w r.val, ZqZ vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := Zx _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ Zah R, Zn u ((Zah R').map observe) (Zm f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : Zm f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, Zx, Zbu ⟨vs[j], hi6⟩ (f r), Zbu ⟨j, hj6⟩ r]
        exact Ziz vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : Zm f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, Zbu ⟨i, hi6⟩ (f r)]
        exact ZbC vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, Zah R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : Zm f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact Zbd b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zm f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => Zbd b'.2.2.2.2.2 (by rw [← ZaR (observe (W G))]; exact Zay hc)
  · cases flip
    · have obs : Zm f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zm f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, Zx]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := ZaV hu ha
      rw [ZaR] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def ZiB (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => ZiB u (bif Zci u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def ZiC (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Zr Row := Zm f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Zr Row)) (P : List Nat) : Prop := ∀ v ∈ P, Zn u bank (RF f v)
lemma ZbD (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := Zx _ _
lemma ZfZ {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [Zx] at h; rw [ZbD, ZbD]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
lemma Zga {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [ZbD]; exact Nat.zero_testBit _
lemma ZoM {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
lemma ZvG {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [Zx] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [ZbD, ZbD]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
lemma ZjN {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Zu (RF f v) := by
      rw [← ZfZ dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, Zga]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, ZoM dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
lemma ZxY {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Zn u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← ZfZ dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, Zga]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, ZoM dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, ZvG dom] at e
    have e' := ZaV hu e; rwa [ZaR] at e'
lemma ZoN {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : Zci u o = true) (hr : ZC u roots p bank) (hP : PS u f bank P)
    (ha : Zn u bank (RF f a)) (hb : Zn u bank (RF f b)) :
    ∃ next, ZC u roots (p + 1) next ∧ PS u f next P ∧ Zn u next (RF f (nb o a b)) ∧ ∀ v, Zn u bank v → Zn u next v := by
  obtain ⟨e, he, heq⟩ := ZqY u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [ZfY, heq, ZfW, Zbr]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := ZdA (d := e) he ha hb
  refine ⟨_, ZC.two op hr hx hy, fun v hv => ZaF _ (hP v hv), ?_, fun v hv => ZaF _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
lemma Zjw {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Zn u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, Zga⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
lemma ZoO {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : ZC u roots p bank)
    (hP : PS u f bank P) : ∃ next, ZC u roots (p + cs.length) next ∧ PS u f next (ZiB u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, ZC u roots (p + 1) next ∧ PS u f next (bif Zci u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : Zci u c.1
      · refine ⟨_, ZC.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => ZaF _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := ZoN c.1 _ _ ho hr hP (Zjw hP c.2.1) (Zjw hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev ZP := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def Zap (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then Zap u d P vs (Nat.add acc 1)
    else if avD u d P m then Zap u d P vs acc
    else none
def ZbL (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def Zgb (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : ZP) : Bool :=
  match Zap u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
lemma ZbE {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Zn u bank (RF f v) :=
  ZxY dom hP (by simpa only [av, avD] using h)
lemma Zbw {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), Zap u d P l acc = some s0 →
      (∀ v ∈ l, Zn u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [Zap, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold Zap at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := Zbw dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ZbE dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := Zbw dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ZbE dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
lemma Zjx {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, Zbm]; exact Nat.add_le_add (ZjN dom v) ih
lemma ZgR {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Zr Row)) :
    ZbL d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [ZbL, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (ZjN dom a) _
lemma Zjy (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zac rest a b z ka kb).map observe).map (Zm f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [Zac, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def ZbY (u : Bool) (_R : List Nat) (T : Nat) (c : ZP) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Zr Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Zu (Zm f (observe (W T))) ∧ ZC u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, ZC u (roots.map observe) p bank → Zn u bank (Zm f (observe (W T))) → c.2.1 ≤ p
lemma ZoP {u R T c k rest a b o ka kb} (hc : ZbY u R T c) (ho : Zci u o = true)
    (nd : (Zac rest a b (nb o a b) ka kb).Nodup)
    (h : Zgb u k rest a b (nb o a b) ka kb c = true) :
    Zw u (W T) k (Zac rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold Zgb at h
  cases hr0 : Zap u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := Zbw dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (ZbL c.1 ka a + ZbL c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = ZbL c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = ZbL c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ZC u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Zn u bank' (RF f (nb o a b)) ∧
        (∀ v, Zn u bank v → Zn u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (ZbL c.1 ka a + ZbL c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := ZoN o a b ho hr hP (ZbE dom hP ha') (ZbE dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, ZbE dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((Zac rest a b (nb o a b) ka kb).map observe).map (Zm f)) := by
      rw [Zjy]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Zn u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact ZbE dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact ZbE dom r2 (hka rfl)
        · exact kb' v hv
    have bound := ZdC f (ZqX run _ nd rfl) nc r1 supp lo
    rw [Zjy, Zbm] at bound
    have m1 := ZgR dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := ZgR dom kb b (rest.map (RF f))
    have m3 := Zjx dom rest
    have m4 := ZjN dom (nb o a b)
    omega
def ZR (u : Bool) (Z : List ZI) (c : Nat × List (Nat × Nat × Nat)) : ZP :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, ZiB u (ZiC s.1 s.2.2.1) c.2)
lemma ZB {u R T} {Z : List ZI} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, Zd u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ZR u Z), ZbY u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (ZiC (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [ZfZ dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := ZoO q.2 (ZC.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ZR, Nat.zero_add] using b1, b2, lo⟩
def Zbk (_l : List Nat) (v : Nat) : Nat := v
lemma ZoQ : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (Zbk l a) = W (Zbk l b) → W a = W b := by
  intro l hl a b h
  exact h
def ZhU (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
lemma ZjO {u T k} (l : List Nat) (hT : ZhU T l = true) (s : List Nat)
    (h : Zw u (W T) k ((s.map (Zbk l)).map W).toFinset) : Zw u (W T) k (s.map W).toFinset := by
  rw [show (s.map (Zbk l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def Zy (q : KwD) : KwM := q
def ZjP (_T : Nat) (_q : KwD) : Bool := false
def ZoR (_l : List Nat) (_q : KwM) : Bool := false
lemma Zra {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : ZjP T q = true) (h : ZoR l (Zy q) = true) : Zw false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
lemma Zcu (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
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
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
lemma Zgc (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := Zcu (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
lemma Zbl {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
lemma ZaN (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := Zgc b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
lemma Zdl {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
lemma ZiD {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [ZQ, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
lemma Zdm {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← ZiD hv]
  rw [ZaN, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
lemma Zbe {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def ZV (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (ZV N m) (Nat.pow 2 N))
lemma Zcx (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (ZV N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [ZV, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := Zcx N m x hx
    change x * (1 + ZV N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (ZV N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * ZV N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + ZV N m * x * 2 ^ N < 2 ^ N + ZV N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = ZV N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * ZV N m + 1) * 2 ^ N := by rw [Nat.mul_comm (ZV N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
lemma Zcy (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (ZV N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (ZV N (m + 1)) = 2 ^ N * Nat.mul x (ZV N m) + x := by
      change x * (1 + ZV N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (ZV N m)]
      rw [Nat.mul_comm (ZV N m) x, Nat.mul_comm (x * ZV N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact Zcy N m x hx i' j (by omega) hj
def Zai (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif Zcw w m then blkM else 0) (Nat.mul (Zai blkM pow2N w ms) pow2N)
lemma ZiE (N w : Nat) : ∀ P : List Nat,
    Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, Zai, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := ZiE N w ps
    simp only [List.map_cons, Zai, List.length_cons, Nat.succ_mul, ZaM]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
lemma ZiF (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, Zai, Zal, ZaM]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact ZiF N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def ZN (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif Zcw w m then 1 else 0) (Nat.mul (ZN w ms) 2)
lemma ZbZ (w : Nat) : ∀ Q : List Nat, ZN w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, ZN, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := ZbZ w qs
    simp only [List.map_cons, ZN, List.length_cons, Nat.pow_succ, ZaM]
    change ((bif w.testBit q then 1 else 0) ||| (ZN w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
lemma Zdn (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (ZN w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, ZN, Zal, ZaM]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (ZN w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (ZN w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show ZN w (qs.map (Nat.pow 2)) * 2 = ZN w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (ZN w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show ZN w (qs.map (Nat.pow 2)) * 2 = ZN w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact Zdn w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
lemma Zgd {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Zw uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := Zbe hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := Zct run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [Zx]; exact hpi.2) (by rw [Zx]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [Zx] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := Zbc run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [Zx, Zx, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [Zx, Zx]; exact hw0 x hx
def Zcl : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: Zcl 15 [x] xs
  | n + 1, acc, x :: xs => Zcl n (x :: acc) xs
def Zi (l : List α) : List (List α) := Zcl 16 [] l
lemma ZoS {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ Zcl k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold Zcl at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold Zcl at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold Zcl at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
lemma ZoT {l b : List α} {x : α} (hb : b ∈ Zi l) (hx : x ∈ b) : x ∈ l := by
  rcases ZoS hb hx with h | h
  · cases h
  · exact h
def Zbx (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
lemma Zcz {l : List α} {i : Nat} {x : α} (h : Zbx (Zi l) i = some x) : x ∈ l := by
  unfold Zbx at h
  cases hb : nth (Zi l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact ZoT (ZbA hb) (ZbA h)
abbrev ZK := List ZP × List KwD × List (List Nat) × List Nat × List Nat
def ZK.cuts (t : ZK) : List ZP := t.1
def ZK.kws (t : ZK) : List KwD := t.2.1
def ZK.perms (t : ZK) : List (List Nat) := t.2.2.1
def ZK.mts (t : ZK) : List Nat := t.2.2.2.1
def ZK.xts (t : ZK) : List Nat := t.2.2.2.2
def ZdE (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match Zbx cuts i with
    | some c => Zgb u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match Zbx kwms (Nat.sub i n0) with
      | some q => ZoR (Zab rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), Zbx nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := Zab rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => ZO w s) else kd.all (fun w => ZO (Zbk l w) s))
    | _, _ => false
def ZS : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match ZS ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def Zby (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if ZdE u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def Zaa (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match Zby u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match Zby u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match Zby u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  Zby u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def ZaB (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZO z0 s then some hs
      else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || ZO z1 s then some hs1
      else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || ZO z2 s then some hs2
      else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || ZO z3 s then some hs3
    else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZO z0 s then some hs
      else Zaa false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || ZO z1 s then some hs1
    else Zaa false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def Zds (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match ZaB u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => Zds u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def Zge (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match Zds u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => Zge u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def ZvH (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := Zai blkM pow2N w PM
  let vw := Nat.mul (ZN w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def ZjQ (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(ZO T s)) then none
  else
    let winfo := s.map (ZvH u blkM pow2N repM allM PM QM)
    Zge u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (ZS winfo) 0 hs
def ZbM (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZP)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match ZjQ u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => ZbM u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev ZJ (u : Bool) (R : List Nat) (T : Nat) (t : ZK) : Prop :=
  (∀ c ∈ t.cuts, ZbY u R T c) ∧ t.kws.all (ZjP T) = true ∧ t.perms.all (ZhU T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def ZdF (T : Nat) (t : ZK) : Bool :=
  t.kws.all (ZjP T) && t.perms.all (ZhU T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
lemma ZH {u R T t} (hc : ∀ c ∈ t.cuts, ZbY u R T c) (h : ZdF T t = true) : ZJ u R T t := by
  simp only [ZdF, ZoI, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
lemma ZjR {u R T t k next o rest a b ja jb i} (ht : ZJ u R T t)
    (hn : ∀ s ∈ next, Zw u (W T) k (s.map W).toFinset)
    (ho4 : Zci u o = true) (nk : (Zac rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zab rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : ZdE u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next) rest a b (nb o a b) ja jb i = true) :
    Zw u (W T) k (Zac rest a b (nb o a b) ja jb).toFinset := by
  unfold ZdE at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : Zbx (Zi next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ Zab rest a b (nb o a b) ja jb, ZO (Zbk l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (ZbA hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [ZhU, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← Zcj]
          apply ZjO l hsym
          have hsub : (((Zab rest a b (nb o a b) ja jb).map (Zbk l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((Zab rest a b (nb o a b) ja jb).map (Zbk l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (Zbk l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, ZoQ l hlt5 he⟩
            exact hgen _ (ZgP nk)
          have hcard : (s.map W).toFinset.card ≤ (((Zab rest a b (nb o a b) ja jb).map (Zbk l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (Zcz hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : Zbx (Zi (t.kws.map Zy)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← Zcj]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Zcz hg)
          have hqok : ZjP T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (Zab rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [ZdB]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [Zac, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact Zra (ZgP nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : Zbx (Zi t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact ZoP (ht.1 q (Zcz hg)) ho4 nk hi
def ZaY (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ZF (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
lemma ZdG (u : Bool) (P Q : List Nat) : ZF u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
lemma ZW {u P Q m1 m2 l1 l2} (h1 : ZF u P Q m1 l1) (h2 : ZF u P Q m2 l2) :
    ZF u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [Zal, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
lemma ZaC {u P Q x} (hx : ZaY u P Q x) : ZF u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
lemma ZsI (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (ZN w (Q.map (Nat.pow 2))) (ZV Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    ZaY u P Q (w, Zai (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (Zai (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (Zai (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := Zai (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (ZN w (Q.map (Nat.pow 2))) (ZV N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := ZiE N w P
  have hvw : vw < 2 ^ (M * N) := Zcx N M (ZN w (Q.map (Nat.pow 2))) (ZbZ w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact Zdl
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := ZiF N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [Zcy N M (ZN w (Q.map (Nat.pow 2))) (ZbZ w Q) i j hi hj, Zdn w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, Zdm hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, ZQ, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, ZaX, etu, etv']
    simp only [↓reduceIte]
lemma ZgS (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, ZaY u P Q x) →
    ZF u P Q ((ZS ws).headD 0) (ws.map Prod.fst)
  | [], _ => ZdG u P Q
  | x :: xs, hxs => by
    have ih := ZgS u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := ZaC (hxs x (List.mem_cons_self ..))
    unfold ZS
    cases hs : ZS xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [Zal, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact ZW hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using ZW hx ih
lemma ZdH {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ZF u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
lemma ZdI {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ZF u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ Zdl
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [ZQ, Zdm hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [ZaX, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
lemma Zax (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (Zac rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [Zac, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
lemma Zcm {u : Bool} {R : List Nat} {T0 : Nat} {t : ZK} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : ZJ u R T0 t) (hn : ∀ sx ∈ next, Zw u (W T0) k (sx.map W).toFinset)
    (ho4 : Zci u o = true) (nk : (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zab (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : ZF u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : Zby u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Zw u (W T0) k (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold Zby at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : ZdE u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact ZjR ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact Zgd ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
lemma ZiG {u : Bool} {R : List Nat} {T0 : Nat} {t : ZK} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : ZJ u R T0 t) (hn : ∀ sx ∈ next, Zw u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : ZF u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : ZF u t.mts t.xts kaM [a]) (hkb : ZF u t.mts t.xts kbM [b])
    (hkz : ZF u t.mts t.xts kz [nb o a b])
    (hchk : Zaa u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Zw u (W T0) k (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : Zci u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [Zci, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (Zac (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := ZaG jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, ZaG ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases Zaz hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases Zaz h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ Zab (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases ZjM hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold Zaa at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := Zi t.cuts
  set kwms := Zi (t.kws.map Zy)
  set nx := Zi next
  set m0 := Nat.lor kRest kz
  cases h1 : Zby u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : Zby u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : Zby u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact Zcm ht hn opk nk sub rlen_eq hfit (ZW hkR hkz) (Zax (prefWs ++ bsWs) a b z false false) hchk
        · exact Zcm ht hn opk nk sub rlen_eq hfit (by have h := ZW (ZW hkR hkz) hkb; rwa [List.append_assoc] at h) (Zax (prefWs ++ bsWs) a b z false true) h3
        · exact Zcm ht hn opk nk sub rlen_eq hfit (by have h := ZW (ZW hkR hkz) hka; rwa [List.append_assoc] at h) (Zax (prefWs ++ bsWs) a b z true false) h2
        · exact Zcm ht hn opk nk sub rlen_eq hfit (by have h := ZW (ZW hkR hkz) (ZW hka hkb); rwa [List.append_assoc] at h) (Zax (prefWs ++ bsWs) a b z true true) h1
lemma Zjp {u : Bool} {R : List Nat} {T : Nat} {t : ZK} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : ZJ u R T t) (hn : ∀ sx ∈ next, Zw u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : ZaY u t.mts t.xts (a, ua, va, kaM)) (hb : ZaY u t.mts t.xts (b, ub, vb, kbM))
    (hkR : ZF u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : ZaB u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Zw u (W T) k (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    ZiG ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (ZaC ha) (ZaC hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold ZaB at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s then some hs
        else Zaa false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := Zaw hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := ZdH (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [ZQ, ZQ, Zal, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ZQ, ZQ]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := Zaw hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZO (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := ZdH (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [ZQ, Zal, ZQ, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [Zal, Zal]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s then some hs
        else Zaa true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZO (Nat.lor a b) s then some hs1
          else Zaa true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZO (Nat.xor a (Nat.land a b)) s then some hs2
            else Zaa true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := Zaw hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := ZdI (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ZQ, ZQ]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := Zaw hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZO (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := ZdI (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [Zal, Zal]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := Zaw hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZO (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := ZdI (u := true) (z := nb 2 a b) (@Zbl ua ub _ ha.1) (@Zbl va vb _ ha.2.1) (fun i j hi hj => by
              rw [ZaN, ZaN, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [ZaX, ZQ, ZaX, ZQ]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := Zaw hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || ZO (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := ZdI (u := true) (z := nb 3 a b) (@Zbl ub ua _ hb.1) (@Zbl vb va _ hb.2.1) (fun i j hi hj => by
              rw [ZaN, ZaN, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [ZaX, ZQ, ZaX, ZQ]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
lemma Zjz {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZP)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaY u P Q x) → ZF u P Q prefK prefWs →
    Zds u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (ZS ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      ZF u P Q kRest (pW ++ bW) ∧
      ZaB u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaY u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, ZaY u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := ZgS u P Q tl htl
      unfold Zds at hgo
      cases hst : ZS tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZS l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZS; cases ZS tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZS (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZS; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ZF u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := ZW hkP hsf_cov
        cases hpk_eq : ZaB u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : ZF u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZW (ZaC hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : Zds u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (ZS tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
lemma ZsJ {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZP)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaY u P Q x) → ZF u P Q prefK prefWs →
    Zge u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (ZS ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZF u P Q kRest (pW ++ bW) ∧
        ZaB u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZF u P Q kRest (pW ++ bW) ∧
        ZaB u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaY u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, ZaY u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold Zge at hgo
      cases hst : ZS tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZS l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZS; cases ZS tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZS (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZS; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : Zds u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : Zds u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (ZS tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zjz tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zjz tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : ZF u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZW (ZaC hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : Zge u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (ZS tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
lemma ZvI {u R T E t k next s hs hs_out} (hB : ZA T R E = true) (ht : ZJ u R T t)
    (hn : ∀ sx ∈ next, Zw u (W T) k (sx.map W).toFinset)
    (h : ZjQ u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next) s hs = some hs_out) :
    Zw u (W T) (k + 1) (s.map W).toFinset := by
  have b := ZbK hB
  unfold ZjQ at h
  dsimp only at h
  cases hpre : asc s && !(ZO T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := ZgQ ha
    have lt := (Zix ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := ZcM (lt x hx) b.1 e; subst this
      have : ZO x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (ZvH u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ZV t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, ZaY u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact ZsI u t.mts t.xts (lt w hw)
    apply ZoK ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : Zge u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
        s [] winfo s (ZS winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := ZsJ winfo s [] 0 hs hs_out hfst.symm hwinfo (ZdG u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        ZaY u t.mts t.xts (p1, u1, v1, k1) → ZaY u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ZF u t.mts t.xts kRest (pW ++ bW) →
        ZaB u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Zw u (W T) k (Zac (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact Zjp ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold Zak at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (ZfY d a c) fits
      have e : (Zak (s.map W) (W a) (W c) d ka kb).toFinset = (Zac (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold Zak Zac; rw [ZfY]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold Zak at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := ZoB hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [ZfY]; exact (Zis hd _ _).symm) fits
      have e : (Zak (s.map W) (W a) (W c) d ka kb).toFinset = (Zac (pW ++ bW) c a (nb (Zcc d) c a) kb ka).toFinset := by
        unfold Zak Zac; rw [ZfY, Zis hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
lemma ZcA {u R T E t k next} (hB : ZA T R E = true) (ht : ZJ u R T t)
    (hn : ∀ sx ∈ next, Zw u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    ZbM u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next) Ws hs = true →
    Zt u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold ZbM at hl
    cases h1 : ZjQ u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZV t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact ZvI hB ht hn h1
      · exact ZcA hB ht hn ss hs' hl st hst
def ZoU (t : ZK) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ZV t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ZL (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : ZK)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List ZP)) (kwms : List (List KwM)) : Prop :=
  ZA T R E = true ∧ ZJ u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = ZV t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = Zi t.cuts ∧ kwms = Zi (t.kws.map Zy)
lemma ZE {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : ZA T R E = true) (ht : ZJ u R T t)
    (hc : ZoU t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    ZL u R T E t n0 n1 blkM M N pow2N repM allM PM QM (Zi t.cuts) (Zi (t.kws.map Zy)) := by
  simp only [ZoU, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
lemma Zo {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : ZL u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : Zt u T k next) (hnl : nl = next.length) (hnx : nx = Zi next)
    (h : ZbM u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    Zt u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact ZcA hB ht hI Wpart hs h
def ZdJ (cs : List (List Nat)) (i : Nat) : Nat :=
  match Zbx cs i with | some v => v | none => 0
def ZiH : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: ZiH ws
def Zgf (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => Zgf v n (v :: acc)
def Zbz (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := ZdJ pal b
      Zbz pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := ZdJ pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        Zbz pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            Zbz pal prev n rest2 (Zgf prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else Zbz pal prev n rest (Zgf prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := ZdJ pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            Zbz pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            Zbz pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            Zbz pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            Zbz pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def Zb (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  Zbz pal 0 tokens (ZiH ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ZX : List Sig := Zah [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (ZX.getD i.val zero)
lemma ZsK : List.ofFn (fun i : Fin 6 => ZX.getD i.val zero) = ZX := rfl
lemma sampled (r : Row) : List.ofFn (sample r) = ZX.map (bit r) := by rw [← ZsK, List.map_ofFn]; rfl
lemma ZoV : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
lemma ZgT (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (Zx r (xN 0)).trans (Zbu 0 r)
  | ⟨1, _⟩ => exact (Zx r (xN 1)).trans (Zbu 1 r)
  | ⟨2, _⟩ => exact (Zx r (xN 2)).trans (Zbu 2 r)
  | ⟨3, _⟩ => exact (Zx r (xN 3)).trans (Zbu 3 r)
  | ⟨4, _⟩ => exact (Zx r (xN 4)).trans (Zbu 4 r)
  | ⟨5, _⟩ => exact (Zx r (xN 5)).trans (Zbu 5 r)
lemma ZoW (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (ZgT r)
  rw [he]; exact ZoV r
lemma ZiI (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [Zx]; simp only [fOf, ZoW]
lemma ZjA (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates ZX).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← ZoG, Ziv _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def ZhV (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
lemma ZiJ (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (ZhV b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [ZgT]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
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
lemma Zjq (x : Fin 6 → Bool) :
    sample (ZhV (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [ZiJ]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
lemma Zjr {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates ZX).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates ZX).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← Zjq x]
  change (C.wires (List.ofFn (sample (ZhV (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← ZjA C h C.output (ZhV (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', ZiI]
lemma ZoX (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
lemma ZaH (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact ZoX g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma Zbf (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, ZG g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [ZG, h, Bool.true_eq_false] at this
private lemma ZdK (gs : List Gate) (h : gs.countP ZG = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ ZG g = true ∧
      (∀ x ∈ pre, ZG x = false) ∧ (∀ x ∈ post, ZG x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : ZG g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP ZG = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : ZG x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma ZbN (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma ZbO (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma ZdL {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma Zbs (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma ZiK (gs : List Gate) :
    gs.countP ZG + gs.countP (fun q => !ZG q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases ZG g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def ZjS (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
def ZD (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ ZD T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        ZD T n k (m - 1) (insert (neg a) U))
lemma ZD.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, ZD T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
lemma ZD.stop' {T : Sig} (n k m : Nat) (hp : proper T) : ZD T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
lemma ZD.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : ZD T n k m (insert (bin d a b) U)) :
    ZD T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZD.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : ZD T n k m (insert (neg a) U)) : ZD T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZD.mono {T : Sig} : ∀ {n k m S}, ZD T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → ZD T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
lemma ZD.proper_mem {T : Sig} {n k m S} (h : ZD T n k m S) : ∀ x ∈ S, proper x := by
  refine ZD.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
  · intro _ _ hp x hx; rw [Finset.mem_singleton.mp hx]; exact hp
  · intro k m U a b d _ _ ha hb _ _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    · exact ih x (Finset.mem_insert_of_mem hx)
  · intro k m U a _ ha _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact ih x (Finset.mem_insert_of_mem hx)
lemma ZD.size {T : Sig} {n k m S} (h : ZD T n k m S) : S.card ≤ k + 1 := by
  refine ZD.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
  · intro _ _ _; simp only [Finset.card_singleton]; omega
  · intro k m U a b d _ hk _ _ _ hf ih
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
  · intro k m U a _ _ hf ih
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    omega
lemma ZD.diff {T : Sig} {n k m S} (h : ZD T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine ZD.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [Zav, Zav, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [Zaj, Zaj, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
lemma ZcN {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [Zav] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
lemma ZD.markov {T : Sig} {n k m S} (h : ZD T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine ZD.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (ZcN hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (ZcN hd h12) (ZcN hd h23) (ZcN hd h34)⟩
  · intro k m U a hm0 _ _ ih
    refine ⟨fun hm => absurd hm (by omega), fun hm r1 r2 r3 r4 h12 h23 h34 t1 t2 t3 t4 => ?_⟩
    have m1 : m - 1 = 0 := by omega
    have mono := ih.1 m1
    have sub : ∀ {r s}, LeS (insert a U) r s → ∀ e ∈ U, bit r e = true → bit s e = true :=
      fun hl e he => hl e (Finset.mem_insert_of_mem he)
    have ha := fun {r s : Row} (hl : LeS (insert a U) r s) => hl a (Finset.mem_insert_self _ _)
    cases e2 : bit r2 a
    · have e1 : bit r1 a = false := by
        cases e1 : bit r1 a
        · rfl
        · have := ha h12 e1; rw [e2] at this; exact Bool.noConfusion this
      have l : LeS (insert (neg a) U) r1 r2 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [Zaj, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [Zaj, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (Zm f (observe s))
lemma ZaZ (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (Zm f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
lemma ZcB (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (Zm f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
lemma Zas (f : Row → Row) (a : Sig) :
    Zm f (observe (neg a)) = inv (Zm f (observe a)) := by
  rw [Zjv]; rfl
lemma ZD.contract {T : Sig} {n k m S} (h : ZD T n k m S) (f : Row → Row)
    (nc : ¬Zu (Zm f (observe T))) :
    ∀ {roots : List (Zr Row)} {p bank}, ZC true roots p bank →
      (∀ s ∈ S, Zn true bank (Zm f (observe s))) →
      ∃ q next, ZC true roots q next ∧ Zn true next (Zm f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine ZD.ind (motive := fun k _ S => ∀ {roots : List (Zr Row)} {p bank}, ZC true roots p bank →
      (∀ s ∈ S, Zn true bank (Zm f (observe s))) →
      ∃ q next, ZC true roots q next ∧ Zn true next (Zm f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := Zdk roots d (Or.inl hd) hp ha hb
    rw [← Zbr, ← ZfW] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Zn true n1 (Zm f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [ZcB f hu] at le2
    have m1 := ZaZ f a (insert b U)
    have m2 := ZaZ f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Zn true bank (Zm f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [Zas]; exact ZaV rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [ZcB f hu, Zas, Zdq] at le2
    have m1 := ZaZ f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def ZaO (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
lemma ZdM {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply Zao; intro r; rw [Zaj, Zx, Zx, ZaX]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
lemma ZcO {T Tp : Nat} (h : ZaO T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [ZaO, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, ZdM])
lemma ZgU {T Tp : Nat} (h : ZaO T Tp = true) (f : Row → Row) {bank : List (Zr Row)}
    (ha : Zn true bank (Zm f (observe (W T)))) : Zn true bank (Zm f (observe (W Tp))) := by
  rcases ZcO h with e | e
  · rwa [← e]
  · rw [e, Zas] at ha
    have := ZaV rfl ha; rwa [ZaR] at this
lemma ZvJ {T Tp : Nat} (h : ZaO T Tp = true) (f : Row → Row)
    (nc : ¬Zu (Zm f (observe (W Tp)))) : ¬Zu (Zm f (observe (W T))) := by
  rcases ZcO h with e | e
  · rwa [e]
  · rw [e, Zas]; intro hc; exact nc (ZaR (Zm f (observe (W Tp))) ▸ Zay hc)
def ZbF (k : Nat) (l : List Nat) (c : ZP) : Bool :=
  match Zap true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma ZjT (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
lemma Zrb {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : ZP} (hc : ZbY true R Tp c) (hr : ZaO T Tp = true)
    (nd : (l.map W).Nodup) (h : ZbF k l c = true) : ∀ n m, ¬ZD (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold ZbF at h
  cases hr0 : Zap true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := Zbw dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Zn true bank (Zm f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (ZvJ hr f nc) hreach hs
    have hb := lo q nx r2 (ZgU hr f hT)
    rw [ZjT f nd] at le2
    have := Zjx dom l
    omega
def tbP (w r : Nat) : Bool := Zcw w (Nat.pow 2 r)
lemma ZoY (w r : Nat) : tbP w r = w.testBit r := ZaM w r
def ZcP (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma ZiL {T k m p q : Nat} {l : List Nat} (h : ZcP T m p q l = true) :
    ∀ n, ¬ZD (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZcP, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, ZoY] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (Zx r T).trans tp
  have ts : bit s (W T) = false := (Zx s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [Zx, Zx]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [Zx] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def Zcd (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
lemma ZgV {T k m c : Nat} {l : List Nat} (h : Zcd T m c l = true) :
    ∀ n, ¬ZD (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [Zcd, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, ZoY, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [Zx] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((Zx _ _).trans t1) ((Zx _ _).trans t2) ((Zx _ _).trans t3) ((Zx _ _).trans t4)
def ZjU (T p q : Nat) : Bool := Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q)
def ZhW (m p q : Nat) (l : List Nat) : Bool :=
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma Zrc {T m p q : Nat} {l : List Nat} (h1 : ZjU T p q = true) (h2 : ZhW m p q l = true) :
    ZcP T m p q l = true := by
  unfold ZcP; unfold ZjU at h1; unfold ZhW at h2; rw [h1, h2]; rfl
def ZiM (T c : Nat) : Bool :=
  tbP T (c % 64) && !(tbP T (c / 64 % 64)) && tbP T (c / 4096 % 64) && !(tbP T (c / 262144 % 64))
def ZdN (m c : Nat) (l : List Nat) : Bool :=
  Nat.ble m 1 && l.all (fun e => (!(tbP e (c % 64)) || tbP e (c / 64 % 64)) && (!(tbP e (c / 64 % 64)) || tbP e (c / 4096 % 64)) &&
    (!(tbP e (c / 4096 % 64)) || tbP e (c / 262144 % 64)))
lemma ZoZ {T m c : Nat} {l : List Nat} (h1 : ZiM T c = true) (h2 : ZdN m c l = true) :
    Zcd T m c l = true := by
  unfold ZiM at h1; unfold ZdN at h2; unfold Zcd
  simp only [Bool.and_eq_true] at h1 h2 ⊢
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  exact ⟨⟨⟨⟨⟨b1, a1⟩, a2⟩, a3⟩, a4⟩, b2⟩
def Zba (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: Zba w xs
def ZcQ (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || ZO z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def ZcR (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif ZO z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def Zbo (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then ZcQ s k m a b (Zba b (Zba a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => ZcR s k m a (Zba a s)) else [])
abbrev Zh := List Nat × Nat × Nat
def Zbg (T : Nat) (cuts : List ZP) (D : List Zh) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => ZbF k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => ZO x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then ZcP T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => Zcd T m c kid
  | none => false
def ZcS (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then ZhW m (c / 64) (c % 64) kid else ZdN m (c - 4096) kid)
def ZcT (T : Nat) (CP : List Nat) : Bool :=
  CP.all (fun c => bif Nat.blt c 4096 then ZjU T (c / 64) (c % 64) else ZiM T (c - 4096))
def Zaq (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || ZcS T CP kid m then Zaq T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif Zbg T cuts D CH kid k m h then Zaq T cuts D CH CP ks hs' else none
def Zcn (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) (e : Zh) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZO T e.1) then Zaq T cuts D CH CP (Zbo e.1 e.2.1 e.2.2) hs else none
def ZcK (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) : List Zh → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match Zcn T cuts D CH CP e hs with
    | none => false
    | some hs' => ZcK T cuts D CH CP es hs'
def Zsg (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else ZdJ WS (c % B - 1) :: Zsg WS B f (c / B)
def Zk (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List Zh :=
  cs.map (fun c => (Zsg WS B 16 (c / 4), t - c % 4, c % 4))
def unW (n : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => n % 18446744073709551616 :: unW (n / 18446744073709551616) f
def unB (b x : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => x % 2 ^ b :: unB b (x / 2 ^ b) f
def Zj (nc nD : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | p, h :: hs =>
    bif Nat.ble 1048576 h then (nc + (p + (h - 1048576) - 128)) :: Zj nc nD (p + (h - 1048576) - 128) hs
    else h :: Zj nc nD (bif Nat.ble nc h && Nat.blt h (nc + nD) then h - nc else p) hs
def Zsh (T : Nat) (e : Zh) : Prop := ∀ n, ¬ZD (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Zc (T : Nat) (D : List Zh) : Prop := ∀ e ∈ D, Zsh T e
lemma ZdO (T : Nat) : Zc T [] := fun _ h => by cases h
lemma Za {T D1 D2} (h1 : Zc T D1) (h2 : Zc T D2) : Zc T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
lemma ZbG {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    Zaq T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || ZcS T CP x.1 x.2.2) = true ∨
      ∃ h, Zbg T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold Zaq at hc
    cases he : (Nat.blt (k + 1) kid.length || ZcS T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : Zbg T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact ZbG ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact ZbG ks hs r hc x hx
lemma Zrd {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zh} {CH CP : List Nat}
    (hraw : ZaO T Tp = true) (hcuts : ∀ x ∈ cuts, ZbY true R Tp x) (hD : Zc T D) (hH : ZcT T CP = true)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || ZcS T CP kid m) = true ∨ ∃ h, Zbg T cuts D CH kid k m h = true) :
    ∀ n, ¬ZD (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, hcm, hc⟩ := List.any_eq_true.mp h
      have hh := List.all_eq_true.mp hH c hcm
      cases hb : Nat.blt c 4096
      · rw [hb] at hc hh; exact ZgV (ZoZ hh hc) n run
      · rw [hb] at hc hh; exact ZiL (Zrc hh hc) n run
  unfold Zbg at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact ZgV h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact ZiL h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (ZbA hn)
        have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hsub x hx
          simp only [ZO, List.any_eq_true] at this
          obtain ⟨y', hy', e'⟩ := this
          rw [← Nat.eq_of_beq_eq_true e']
          exact List.mem_toFinset.mpr (List.mem_map_of_mem hy')
        have eq : (kid.map W).toFinset = (e.1.map W).toFinset := by
          apply Finset.eq_of_subset_of_card_le sub
          rw [List.toFinset_card_of_nodup nd, List.length_map, ← Nat.eq_of_beq_eq_true hl]
          exact (List.toFinset_card_le _).trans (by rw [List.length_map])
        exact de n (eq ▸ run.mono hk hm)
  · rw [hb] at h; simp only [Bool.cond_true] at h
    cases hn : nth cuts hh with
    | none => rw [hn] at h; exact Bool.noConfusion h
    | some c =>
      rw [hn] at h
      exact Zrb (hcuts c (ZbA hn)) hraw nd h n m run
lemma Zco {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (Zba w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := Zco hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [Zba, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (ZcM (h x (List.mem_cons_self ..)) hw h')
      simp only [Zba, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
lemma ZiN (w : Nat) : ∀ (l : List Nat), ∀ x ∈ Zba w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold Zba at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ZiN w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
lemma Zpa {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
lemma ZjB {z : Nat} {s : List Nat} (h : z ∈ s) : ZO z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
lemma Zre (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
lemma ZiO {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : ZO z s = false := by
  cases hm1 : ZO z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
lemma ZjV {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zh} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaO T Tp = true) (hcuts : ∀ x ∈ cuts, ZbY true R Tp x) (hD : Zc T D) (hH : ZcT T CP = true)
    {e : Zh} {hs r : List Nat} (h : Zcn T cuts D CH CP e hs = some r) : Zsh T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold Zcn at h
  cases hst : (asc s && !(ZO T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := ZgQ hasc
  have s64 := (Zix hasc).2
  have allk := ZbG _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ Zbo s k m, (x.1.map W).Nodup → ∀ n, ¬ZD (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => Zrd hraw hcuts hD hH nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcM (s64 a ha) hT ea] at ha
    rw [ZjB ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcM (s64 a ha) hT ea] at ha
    rw [ZjB ha] at hTs; exact Bool.noConfusion hTs
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    obtain ⟨b, hb, rfl⟩ := memS (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hab : a ≠ b := fun e => hAB (by rw [e])
    have zp := tail.proper_mem _ (Finset.mem_insert_self _ _)
    have key : ∀ x y : Nat, x ∈ s → y ∈ s → x < y → (W x = W a ∧ W y = W b ∨ W x = W b ∧ W y = W a) → False := by
      intro x y hx hy hxy hcase
      have Seq : (s.map W).toFinset = insert (W x) (insert (W y) U) := by
        rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]; exact hS
        · rw [ex, ey, hS, Finset.insert_comm]
      have Zeq : bin d (W a) (W b) = W (nb d x y) := by
        rw [ZfY]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, Zpa hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := Zba y (Zba x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := Zco (s64 x hx) s s64'
        have h2 := Zco (s64 y hy) (Zba x s) (fun t ht => s64 t (ZiN _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ Zbo s k m := by
        unfold Zbo
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold ZcQ
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || ZO (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, ZoJ])⟩, ZiO hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, Zch, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [Zbn (swnd.erase _), Zbn swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (ZcM (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, ZaS, ZaS, restS, Zeq]
        congr 1
        exact ZaK (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, ZaG ka _ _ (ZaG kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases Zaz hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases Zaz hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases Zaz hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := ZdM.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := Zba a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := Zco (s64 a ha) s s64'
    have kmem : kid ∈ Zbo s k m := by
      unfold Zbo
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold ZcR
      dsimp only; rw [ZiO hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, Zch, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, ZaS, Zbn swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact Zre (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, ZaG ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases Zaz hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
lemma ZiP {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zh} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaO T Tp = true) (hcuts : ∀ x ∈ cuts, ZbY true R Tp x) (hD : Zc T D) (hH : ZcT T CP = true) :
    ∀ (D' : List Zh) (hs : List Nat), ZcK T cuts D CH CP D' hs = true → Zc T D'
  | [], _, _ => ZdO T
  | e :: es, hs, h => by
    unfold ZcK at h
    cases hst : Zcn T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ZjV hT hraw hcuts hD hH hst
      · exact ZiP hT hraw hcuts hD hH es hs' h x hx
lemma Zdo {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
lemma ZjW (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (ZG g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (ZG g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : ZG g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => ZbJ a)
    have r := ZqW false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold ZaJ represented at r; rw [ZbJ] at r
      exact absurd hp (r.resolve_left hn)
    · rw [ZbJ] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [ZG] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := Zcg hp
      exact ⟨w.getD i zero, Zdo rfl pa.1, pa, rfl⟩
lemma Zrf {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, ZD T n (gs.countP (fun g => !ZG g)) (gs.countP ZG) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, ZD.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !ZG g) = gs.countP (fun g => !ZG g) + (if ZG g then 0 else 1) := by
      rw [List.countP_cons]; try (cases ZG g <;> simp)
    have c2 : (g :: gs).countP ZG = gs.countP ZG + (if ZG g then 1 else 0) := by
      rw [List.countP_cons]; try (cases ZG g <;> simp)
    rw [c1, c2]
    set z := gv w g
    by_cases hz : z ∈ S ∧ z ∉ w
    · obtain ⟨hzS, hzw⟩ := hz
      have zp := run.proper_mem z hzS
      have hU : ∀ a ∈ S.erase z, a ∈ w := by
        intro a ha
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
        exact (List.mem_append.mp (sub a hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
      have hSz : insert z (S.erase z) = S := Finset.insert_erase hzS
      rcases ZjW w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply ZD.two' hd pa pb hab
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact hb)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hb
          · exact hU v hv
      · rw [hg]; simp only [ite_true, Nat.add_zero]
        refine ⟨n + 1, insert a (S.erase z), ?_, ?_⟩
        · apply ZD.one' pa
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          · exact hU v hv
    · refine ⟨n, S, run.mono (by split <;> omega) (by split <;> omega), ?_⟩
      intro a ha
      rcases List.mem_append.mp (sub a ha) with h | h
      · exact h
      · have := List.mem_singleton.mp h; subst this
        by_contra hw; exact hz ⟨ha, hw⟩
lemma Zjs {T p0 p1 p2 p3 : Nat} (hnm : ZjS T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP ZG := by
  classical
  simp only [ZjS, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP ZG := by
    by_contra hlt2
    have hle1 : C.gates.countP ZG ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ZoV ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP ZG) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, ZG g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        ZaH C.gates (Zbf C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (ZbO p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP ZG = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := ZdK C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [ZG, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        ZaH pre (Zbf pre lgpre hpre) (x p0) (x p1) rfl (ZbO p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        ZaH pre (Zbf pre lgpre hpre) (x p1) (x p2) rfl (ZbO p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        ZaH pre (Zbf pre lgpre hpre) (x p2) (x p3) rfl (ZbO p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [ZbN, ZbN]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [ZbN, ZbN]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := Zbs g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := Zbs g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := ZdL l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply ZaH post (Zbf post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := Zbs g hgop hpre01 hv1
        have hstep01 := ZdL l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply ZaH post (Zbf post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
lemma Zdz {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : ZaO T Tp = true) (hnm : ZjS T p0 p1 p2 p3 = true)
    (hB : ZA Tp [0, 1, 2, 3, 4, 5] E = true) (hf : ZY true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : Zc T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := Zjs hnm C legal correct
  have hsum := ZiK C.gates
  have b := ZbK hB
  have hT64 : T < 2 ^ 64 := by simp only [ZaO, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases ZcO hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply Zcg; rw [Zit]; exact b.2.2.2.2.2
  have goalEq : (execute C.gates ZX).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (ZjA C legal C.output r).trans ((correct (sample r)).trans (ZiI T r).symm)
  obtain ⟨n, S, run, sub⟩ := Zrf C.gates ZX legal pT (Zdo goalEq pT.1)
  have eqS : S = ZX.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases ZcO hraw with e | e
        · rwa [e]
        · rw [e, Zaj, Zaj]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP ZG
  · have nc : ¬Zu (Zm id (observe (W T))) := Zbd pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (ZC.start (u := true) (roots := ZX.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (ZgU hraw id hT)
    omega
  · have m2 : C.gates.countP ZG = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = ZX.toFinset := by
      simp only [ZX, Zah, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
noncomputable def Zgg (p : Nat → Bool) (l : List Nat) : Bool := List.rec true (fun h _ r => p h && r) l
lemma ZcU (p : Nat → Bool) : ∀ l, Zgg p l = l.all p
  | [] => rfl
  | h :: t => by show (p h && Zgg p t) = _; rw [ZcU p t]; rfl
noncomputable def Zdt (z : Nat) (l : List Nat) : Bool := List.rec false (fun x _ r => Nat.beq x z || r) l
lemma Zce (z : Nat) : ∀ l, Zdt z l = ZO z l
  | [] => rfl
  | h :: t => by show (Nat.beq h z || Zdt z t) = _; rw [Zce z t]; unfold ZO; rfl
noncomputable def Zca {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ r => r + 1) l
lemma ZcV {α : Type} : ∀ l : List α, Zca l = l.length
  | [] => rfl
  | _ :: t => by show Zca t + 1 = _; rw [ZcV t]; rfl
noncomputable def ZiQ {α : Type} (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun x _ r n => bif Nat.beq n 0 then some x else r (n - 1)) l
lemma ZjC {α : Type} : ∀ (l : List α) (n : Nat), ZiQ l n = nth l n
  | [], _ => rfl
  | x :: t, 0 => rfl
  | x :: t, n + 1 => by
    show (bif Nat.beq (n + 1) 0 then some x else ZiQ t (n + 1 - 1)) = _
    rw [show Nat.beq (n + 1) 0 = false from rfl, Nat.add_sub_cancel, ZjC t n]; rfl
abbrev ZbH := List (List Nat × Nat × Nat)
noncomputable def Zgh (l1 l2 : ZbH) : ZbH := List.rec l2 (fun h _ r => h :: r) l1
lemma ZcW (l2 : ZbH) : ∀ l1, Zgh l1 l2 = l1 ++ l2
  | [] => rfl
  | h :: t => by show h :: Zgh t l2 = _; rw [ZcW l2 t]; rfl
noncomputable def fmR (f : Nat → ZbH) (l : List Nat) : ZbH := List.rec [] (fun h _ r => Zgh (f h) r) l
lemma Zpb (f : Nat → ZbH) : ∀ l, fmR f l = l.flatMap f
  | [] => rfl
  | h :: t => by show Zgh (f h) (fmR f t) = _; rw [ZcW, Zpb f t, List.flatMap_cons]
noncomputable def ZiR (w : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun x xs r => bif Nat.beq x w then xs else x :: r) l
lemma ZjD (w : Nat) : ∀ l, ZiR w l = Zba w l
  | [] => rfl
  | x :: t => by show (bif Nat.beq x w then t else x :: ZiR w t) = _; rw [ZjD w t]; rfl
noncomputable def Zrg (s : List Nat) (k m a b : Nat) (rest : List Nat) : ZbH :=
  Zgh (let z := Nat.land a b
    bif Nat.beq z 0 || Nat.beq z full || Zdt z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
   (let z := Nat.lor a b
    bif Nat.beq z 0 || Nat.beq z full || Zdt z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
lemma ZsL (s : List Nat) (k m a b : Nat) (rest : List Nat) : Zrg s k m a b rest = ZcQ s k m a b rest := by
  unfold Zrg ZcQ
  have e10 : Nat.beq 1 0 = false := rfl
  simp only [e10, ZcW, Zce, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, nb, kept, List.append_nil,
    Nat.beq_refl, Bool.false_eq_true, cond_true, cond_false, ite_true, ite_false, List.cons_append, List.nil_append]
noncomputable def Zrh (s : List Nat) (k m a : Nat) (rest : List Nat) : ZbH :=
  let z := Nat.xor a full
  bif Zdt z s then [] else [(z :: a :: rest, k, m - 1), (z :: rest, k, m - 1)]
lemma ZsM (s : List Nat) (k m a : Nat) (rest : List Nat) : Zrh s k m a rest = ZcR s k m a rest := by
  unfold Zrh ZcR
  simp only [Zce, List.map_cons, List.map_nil, kept, ite_true, Bool.false_eq_true, ite_false]
noncomputable def ZjX (s : List Nat) (k m : Nat) : ZbH :=
  Zgh (bif Nat.blt 0 k then fmR (fun a => fmR (fun b =>
      bif Nat.blt a b then Zrg s k m a b (ZiR b (ZiR a s)) else []) s) s else [])
  (bif Nat.blt 0 m then fmR (fun a => Zrh s k m a (ZiR a s)) s else [])
lemma Zri (s : List Nat) (k m : Nat) : ZjX s k m = Zbo s k m := by
  unfold ZjX Zbo
  simp only [ZcW, Zpb, ZjD, ZsL, ZsM]
noncomputable def Zrj (p : Nat → Bool) (l : List Nat) : Bool := List.rec false (fun h _ r => p h || r) l
lemma ZjE (p : Nat → Bool) : ∀ l, Zrj p l = l.any p
  | [] => rfl
  | h :: t => by show (p h || Zrj p t) = _; rw [ZjE p t]; rfl
noncomputable def ZhX (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  Zrj (fun c => bif Nat.blt c 4096 then
      (bif Nat.beq m 0 then Zgg (fun e => !(tbP e (c / 64)) || tbP e (c % 64)) kid else Zgg (fun e => !(xor (tbP e (c / 64)) (tbP e (c % 64)))) kid)
    else Nat.ble m 1 && Zgg (fun e => (!(tbP e ((c - 4096) % 64)) || tbP e ((c - 4096) / 64 % 64)) &&
      (!(tbP e ((c - 4096) / 64 % 64)) || tbP e ((c - 4096) / 4096 % 64)) &&
      (!(tbP e ((c - 4096) / 4096 % 64)) || tbP e ((c - 4096) / 262144 % 64))) kid) CP
lemma ZsN (x y : Bool) : (!(xor x y)) = (x == y) := by cases x <;> cases y <;> rfl
lemma ZiS (T : Nat) (CP kid : List Nat) (m : Nat) : ZhX CP kid m = ZcS T CP kid m := by
  unfold ZhX ZcS ZhW ZdN; rw [ZjE]; congr 1; funext c
  cases Nat.blt c 4096
  · simp only [Bool.cond_false, ZcU]
  · cases Nat.beq m 0 <;> simp only [Bool.cond_true, Bool.cond_false, ZcU, ZsN]
noncomputable def avR (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ r => (Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || r) P
lemma Zpc (u : Bool) (d : Nat) (m : Nat) : ∀ P, avR u d P m = avD u d P m
  | [] => rfl
  | x :: t => by
    show ((Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || avR u d t m) = _
    rw [Zpc u d m t]; unfold avD; rfl
noncomputable def ZhY (u : Bool) (d : Nat) (P : List Nat) (l : List Nat) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun acc => some acc) (fun v _ r acc =>
    bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then r (Nat.add acc 1)
    else bif avR u d P (Nat.land v d) then r acc else none) l
lemma Zdu (u : Bool) (d : Nat) (P : List Nat) : ∀ (l : List Nat) (acc : Nat), ZhY u d P l acc = Zap u d P l acc
  | [], _ => rfl
  | v :: vs, acc => by
    show (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then ZhY u d P vs (Nat.add acc 1)
      else bif avR u d P (Nat.land v d) then ZhY u d P vs acc else none) = _
    rw [Zap, Zpc, Zdu u d P vs, Zdu u d P vs]
    cases (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) <;> cases avD u d P (Nat.land v d) <;> rfl
noncomputable def ZiT (k : Nat) (l : List Nat) (c : ZP) : Bool :=
  match ZhY true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma Zpd (k : Nat) (l : List Nat) (c : ZP) : ZiT k l c = ZbF k l c := by
  unfold ZiT ZbF; rw [Zdu]
noncomputable def ZhZ (T : Nat) (cuts : List ZP) (D : List Zh) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h (Zca cuts) then (match ZiQ cuts h with | some c => ZiT k kid c | none => false) else
  let h1 := h - Zca cuts
  bif Nat.blt h1 (Zca D) then (match ZiQ D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq (Zca e.1) (Zca kid) && Zgg (fun x => Zdt x e.1) kid
    | none => false) else
  let h2 := h1 - Zca D
  bif Nat.blt h2 4096 then ZcP T m (h2 / 64) (h2 % 64) kid else
  match ZiQ CH (h2 - 4096) with
  | some c => Zcd T m c kid
  | none => false
lemma Zrk (T : Nat) (cuts : List ZP) (D : List Zh) (CH : List Nat) (kid : List Nat) (k m h : Nat) :
    ZhZ T cuts D CH kid k m h = Zbg T cuts D CH kid k m h := by
  unfold ZhZ Zbg; simp only [ZcV, ZjC, ZcU, Zce, Zpd]
noncomputable def ZdP (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) (ks : ZbH) : List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → Option (List Nat)) (fun hs => some hs) (fun x _ r hs =>
    bif Nat.blt (x.2.1 + 1) (Zca x.1) || ZhX CP x.1 x.2.2 then r hs else
    match hs with
    | [] => none
    | h :: hs' => bif ZhZ T cuts D CH x.1 x.2.1 x.2.2 h then r hs' else none) ks
lemma ZcC (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) :
    ∀ (ks : ZbH) (hs : List Nat), ZdP T cuts D CH CP ks hs = Zaq T cuts D CH CP ks hs
  | [], _ => rfl
  | (kid, k, m) :: ks, hs => by
    show (bif Nat.blt (k + 1) (Zca kid) || ZhX CP kid m then ZdP T cuts D CH CP ks hs else
      match hs with
      | [] => none
      | h :: hs' => bif ZhZ T cuts D CH kid k m h then ZdP T cuts D CH CP ks hs' else none) = _
    cases hs with
    | nil => rw [Zaq.eq_2, ZcV, ZiS T]; simp only [ZcC T cuts D CH CP ks]
    | cons h hs' => rw [Zaq.eq_3, ZcV, ZiS T]; simp only [Zrk, ZcC T cuts D CH CP ks]
noncomputable def stR (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) (e : Zh) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(Zdt T e.1) then ZdP T cuts D CH CP (ZjX e.1 e.2.1 e.2.2) hs else none
noncomputable def ZdQ (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) (D' : List Zh) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true) (fun e _ r hs =>
    match stR T cuts D CH CP e hs with
    | none => false
    | some hs' => r hs') D'
lemma ZiU (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) :
    ∀ (D' : List Zh) (hs : List Nat), ZdQ T cuts D CH CP D' hs = ZcK T cuts D CH CP D' hs
  | [], _ => rfl
  | e :: es, hs => by
    have hst : stR T cuts D CH CP e hs = Zcn T cuts D CH CP e hs := by
      unfold stR Zcn; rw [Zce, Zri, ZcC]
    show (match stR T cuts D CH CP e hs with
      | none => false
      | some hs' => ZdQ T cuts D CH CP es hs') = _
    rw [hst, ZcK]
    cases Zcn T cuts D CH CP e hs with
    | none => rfl
    | some hs' => exact ZiU T cuts D CH CP es hs'
lemma ZiV {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zh} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaO T Tp = true) (hcuts : ∀ x ∈ cuts, ZbY true R Tp x) (hD : Zc T D) (hH : ZcT T CP = true)
    (D' : List Zh) (hs : List Nat) (h : ZdQ T cuts D CH CP D' hs = true) : Zc T D' :=
  ZiP hT hraw hcuts hD hH D' hs (by rw [← ZiU]; exact h)
end PEqualNP.Outside.L_lib_24546.Base

namespace PEqualNP.Outside.L_lib_24546
namespace SmallFloor
open PEqualNP.Outside.L_lib_24546.Base
def ops (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]

theorem op_mem {u d} (h : allowed u d) : d ∈ ops u := by
  rcases ZZ h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals first | (cases u <;> decide) | decide

def bits : List Bool := [false,true]

end SmallFloor
namespace RestrictedFloor
open PEqualNP.Outside.L_lib_24546.Base

def acceptsCut (u : Bool) (k : Nat) (l : List Nat) (c : ZP) : Bool :=
  match Zap u c.1 c.2.2.2 l 0 with
  | none => false
  | some count => decide (k + c.2.2.1 < c.2.1 + count)

theorem cut_sound {u R T k l c} (hc : ZbY u R T c)
    (nd : (l.map W).Nodup) (h : acceptsCut u k l c = true) :
    Zw u (W T) k (l.map W).toFinset := by
  intro j hj run
  obtain ⟨f, roots, bank, dom, nc, reach, supplies, lower⟩ := hc
  unfold acceptsCut at h
  cases calcBound : Zap u c.1 c.2.2.2 l 0 with
  | none => rw [calcBound] at h; contradiction
  | some count =>
    rw [calcBound] at h
    simp only [decide_eq_true_eq] at h
    obtain ⟨known, eq⟩ := Zbw dom supplies l 0 count calcBound
    have supp : supply u bank (((l.map W).map observe).map (Zm f)) := by
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩ := ha
      exact known b hb
    have bound := ZdC f (ZqX run _ nd rfl) nc reach supp lower
    have listEq : (((l.map W).map observe).map (Zm f)) = l.map (RF f) := by
      simp only [List.map_map, Function.comp_def, RF]
    rw [listEq] at bound
    have massLB := Zjx dom l
    omega

theorem cut_at {u R T k c} {ws : List Sig} (hc : ZbY u R T c)
    (nd : ws.Nodup)
    (h : acceptsCut u k (ws.map BitVec.toNat) c = true) :
    Zw u (W T) k ws.toFinset := by
  have he : (ws.map BitVec.toNat).map W = ws := by
    simp [List.map_map, Function.comp_def, W, BitVec.ofNat_toNat]
  simpa only [he] using cut_sound hc (he.symm ▸ nd) h

theorem bank_valid {u R T Z} (hz : ∀ s ∈ Z, Zd u R T s)
    (i : Nat) (cs : List (Nat × Nat × Nat)) (hi : i < Z.length) :
    ZbY u R T (ZR u Z (i, cs)) := by
  apply ZB (C := [(i,cs)]) hz
  · simpa using hi
  · simp

end RestrictedFloor

namespace BranchFloor
open PEqualNP.Outside.L_lib_24546.Base SmallFloor RestrictedFloor
def same (s t : List Sig) : Bool :=
  s.all t.contains && t.all s.contains

theorem same_set {s t} (h : same s t = true) : s.toFinset = t.toFinset := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  ext v
  simp only [List.mem_toFinset]
  exact ⟨h.1 v, h.2 v⟩

def expand (u : Bool) (T : Sig) (k : Nat) (ws : List Sig) (accept : List Sig → Bool) : Bool :=
  !ws.contains T && decide ws.Nodup &&
      ws.all fun a => ws.all fun b => (ops u).all fun d =>
        let z := bin d a b
        a == b || ws.contains z || z == zero || z == one ||
          bits.all fun ka => bits.all fun kb =>
            let kid := Zak ws a b d ka kb
            decide (k+1 < kid.length) || accept kid

theorem expand_sound {u T k ws accept}
    (hchild : ∀ kid, accept kid = true → Zw u T k kid.toFinset)
    (h : expand u T k ws accept = true) : Zw u T (k+1) ws.toFinset := by
  simp only [expand, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, List.all_eq_true] at h
  apply ZoK h.1.2 (by simpa using h.1.1)
  intro a ha b hb d hd ka kb ab fresh properZ len
  have hh := h.2 a ha b hb d (op_mem hd)
  have hka : ka ∈ bits := by cases ka <;> decide
  have hkb : kb ∈ bits := by cases kb <;> decide
  simp only [beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hh
  rcases hh with ((((bad | bad) | bad) | bad) | hh)
  · exact (ab bad).elim
  · exact (fresh bad).elim
  · exact (properZ.1 bad).elim
  · exact (properZ.2 bad).elim
  · rcases hh ka hka kb hkb with len' | pass
    · omega
    · exact hchild _ pass

end BranchFloor
namespace QuickFloor
open PEqualNP.Outside.L_lib_24546.Base SmallFloor BranchFloor RestrictedFloor
def collision (t f : Nat) : List Sig → Nat → Nat
  | [], m => m
  | w :: rest, m =>
    let l := m &&& w.toNat
    let r := m ^^^ l
    let hit := if (l &&& t) != 0 && (l &&& f) != 0 then collision t f rest l else 0
    if hit != 0 then hit else
      if (r &&& t) != 0 && (r &&& f) != 0 then collision t f rest r else 0

def short (T : Nat) (s : List Sig) : Bool :=
  let m := collision T (full ^^^ T) s full
  let p : Row := ⟨((m &&& T).log2)%64, Nat.mod_lt _ (by decide)⟩
  let q : Row := ⟨((m &&& (full ^^^ T)).log2)%64, Nat.mod_lt _ (by decide)⟩
  m != 0 && bit p (W T) && !bit q (W T) && s.all (fun a => bit p a == bit q a)

theorem short_sound {T s k} (h : short T s = true) : Zw true (W T) k s.toFinset := by
  unfold short at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨_,hp⟩,hq⟩,wires⟩ := h
  intro j _ run
  obtain ⟨a, ha, ne⟩ := Zbc run (fun bad => Bool.noConfusion (hp.symm.trans (bad.trans hq)))
  exact ne (wires a (List.mem_toFinset.mp ha))

def accept (T k : Nat) (cuts : List ZP) (known : List (List Sig)) (ws : List Sig) : Bool :=
  short T ws || known.any (same ws) || (decide ws.Nodup && cuts.any (acceptsCut true k (ws.map BitVec.toNat)))

theorem sound {R T k cuts known ws}
    (hc : ∀ c ∈ cuts, ZbY true R T c) (hw : ∀ s ∈ known, Zw true (W T) k s.toFinset)
    (h : accept T k cuts known ws = true) : Zw true (W T) k ws.toFinset := by
  simp only [accept, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | ⟨s,hs,he⟩) | ⟨nd,c,hm,ha⟩
  · exact short_sound h
  · rw [same_set he]; exact hw s hs
  · exact cut_at (hc _ hm) nd ha

def rejects (T : Nat) : Nat → List Sig → Bool
  | 0,s => !s.contains (W T)
  | k+1,s => short T s || expand true (W T) k s (rejects T k)

theorem rejects_sound (T : Nat) : ∀ k s, rejects T k s = true → Zw true (W T) k s.toFinset := by
  intro k
  induction k with
  | zero =>
    intro s h j hj run
    obtain rfl : j = 0 := by omega
    have mem : W T ∈ s := List.mem_toFinset.mp (run.1.symm ▸ Finset.mem_singleton_self (W T))
    simpa [rejects, mem] using h
  | succ k ih =>
    intro s h
    rcases Bool.or_eq_true_iff.mp h with cut | checks
    · exact short_sound cut
    · exact expand_sound ih checks
theorem node {R T k cuts known ws}
    (hc : ∀ c ∈ cuts, ZbY true R T c)
    (hw : ∀ s ∈ known, Zw true (W T) k s.toFinset)
    (h : expand true (W T) k ws (accept T k cuts known) = true) :
    Zw true (W T) (k+1) ws.toFinset :=
  expand_sound (fun _ hh => sound hc hw hh) h
end QuickFloor
open PEqualNP.Outside.L_lib_24546.Base SmallFloor RestrictedFloor BranchFloor
namespace SliceFor24546
def axes : List Nat := [0,1,2,3]
def goal : Nat := 9072639886836137448
theorem essential : ZA goal axes [(0,2,3),(1,1,3),(2,1,5),(3,0,8)] = true := by decide +kernel
def sa0 : List Nat := [0,1,2]
def st0 : Nat := 16782920098433788136
theorem se0 : ZA st0 sa0 [(0,2,3),(1,1,3),(2,1,5)] = true := by decide +kernel
def cut0 : ZI := (255,4,[0,1,2],false)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sf0 : ZY true sa0 st0 4 := by
  apply ZxX se0
  apply QuickFloor.rejects_sound
  decide +kernel
theorem cert0 : Zd true axes goal cut0 := Zl (w := 0) essential se0 sf0 (by decide +kernel)
def sa1 : List Nat := [0,1,2]
def st1 : Nat := 9404222468949967490
theorem se1 : ZA st1 sa1 [(0,0,1),(1,1,3),(2,1,5)] = true := by decide +kernel
def cut1 : ZI := (65280,4,[0,1,2],true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sf1 : ZY true sa1 st1 4 := by
  apply ZxX se1
  apply QuickFloor.rejects_sound
  decide +kernel
theorem cert1 : Zd true axes goal cut1 := Zl (w := 8) essential se1 sf1 (by decide +kernel)
def sa2 : List Nat := [0,1,2]
def st2 : Nat := 15625477333024561368
theorem se2 : ZA st2 sa2 [(0,2,3),(1,1,3),(2,0,4)] = true := by decide +kernel
def cut2 : ZI := (3855,3,[0,1,3],false)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sf2 : ZY true sa2 st2 3 := by
  apply ZxX se2
  apply QuickFloor.rejects_sound
  decide +kernel
theorem cert2 : Zd true axes goal cut2 := Zl (w := 0) essential se2 sf2 (by decide +kernel)
def sa3 : List Nat := [0,1,2]
def st3 : Nat := 9114861777597660798
theorem se3 : ZA st3 sa3 [(0,0,1),(1,0,2),(2,0,4)] = true := by decide +kernel
def cut3 : ZI := (61680,5,[0,1,3],false)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sf3 : ZY true sa3 st3 5 := by
  apply ZxX se3
  apply QuickFloor.rejects_sound
  decide +kernel
theorem cert3 : Zd true axes goal cut3 := Zl (w := 4) essential se3 sf3 (by decide +kernel)
def sa4 : List Nat := [0,1,2]
def st4 : Nat := 15625477333024561368
theorem se4 : ZA st4 sa4 [(0,2,3),(1,1,3),(2,0,4)] = true := by decide +kernel
def cut4 : ZI := (13107,3,[0,2,3],false)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sf4 : ZY true sa4 st4 3 := by
  apply ZxX se4
  apply QuickFloor.rejects_sound
  decide +kernel
theorem cert4 : Zd true axes goal cut4 := Zl (w := 0) essential se4 sf4 (by decide +kernel)
def sa5 : List Nat := [0,1,2]
def st5 : Nat := 9114861777597660798
theorem se5 : ZA st5 sa5 [(0,0,1),(1,0,2),(2,0,4)] = true := by decide +kernel
def cut5 : ZI := (52428,5,[0,2,3],false)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sf5 : ZY true sa5 st5 5 := by
  apply ZxX se5
  apply QuickFloor.rejects_sound
  decide +kernel
theorem cert5 : Zd true axes goal cut5 := Zl (w := 2) essential se5 sf5 (by decide +kernel)
def sa6 : List Nat := [0,1,2]
def st6 : Nat := 7957419012188434030
theorem se6 : ZA st6 sa6 [(0,0,1),(1,0,2),(2,3,7)] = true := by decide +kernel
def cut6 : ZI := (43690,4,[1,2,3],false)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem sf6 : ZY true sa6 st6 4 := by
  apply ZxX se6
  apply QuickFloor.rejects_sound
  decide +kernel
theorem cert6 : Zd true axes goal cut6 := Zl (w := 1) essential se6 sf6 (by decide +kernel)
def cuts : List ZI := [cut0,cut1,cut2,cut3,cut4,cut5,cut6]
theorem cuts_sound : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact cert0 | exact cert1 | exact cert2 | exact cert3 | exact cert4 | exact cert5 | exact cert6
end SliceFor24546
open PEqualNP.Outside.L_lib_24546.Base SmallFloor RestrictedFloor BranchFloor SliceFor24546
namespace SliceFor24546Floor
def w0 : Sig := W 9259542123273814144
def w1 : Sig := W 12297829382473034410
def w2 : Sig := W 14757395258967641292
def w3 : Sig := W 17361641481138401520
def w4 : Sig := W 18374966859414961920
def w5 : Sig := W 8102099357864587376
def w6 : Sig := W 9838263505978427528
def w7 : Sig := W 18413248040372076424
def w8 : Sig := W 8574984534393648896
def w9 : Sig := W 11574427654092267680
def w10 : Sig := W 13889313184910721216
def w11 : Sig := W 12249977906276641280
def w12 : Sig := W 47851476196393130
def w13 : Sig := W 17307597460963651632
def w14 : Sig := W 57421771435671756
def w15 : Sig := W 17908837185407744136
def w16 : Sig := W 768438411859724970
def w17 : Sig := W 17294086455919964160
def w18 : Sig := W 9869789184413698296
def w19 : Sig := W 67555025218437360
def w20 : Sig := W 12731870419501494448
def w21 : Sig := W 17601461820663854148
def w22 : Sig := W 4919131752989213764
def w23 : Sig := W 4968672104816067828
def w24 : Sig := W 5497853135693827148
def w25 : Sig := W 18420003542893920160
def w26 : Sig := W 6845575888801652480
def w27 : Sig := W 17050888365133589664
def w28 : Sig := W 2497847057451721386
def w29 : Sig := W 14699973487531969536
def w30 : Sig := W 11595820078744772844
def w31 : Sig := W 14703351238792891404
def w32 : Sig := W 10127624197330734220
def w33 : Sig := W 15875430926332779600
def w34 : Sig := W 5787213827046133840
def w35 : Sig := W 5826620925090222300
def w36 : Sig := W 4957412933946328268
def w37 : Sig := W 5832250510525092080
def w38 : Sig := W 16915778314696714944
def w39 : Sig := W 3038287259199220266
def w40 : Sig := W 4551519824092217130
def w41 : Sig := W 18422818335611355050
def w42 : Sig := W 9946914504871414282
def w43 : Sig := W 3526372316402430192
def w44 : Sig := W 14738254668489084040
def w45 : Sig := W 11683078652985254434
def w46 : Sig := W 922126094231669964
def w47 : Sig := W 17339123139398922400
def w48 : Sig := W 14719114078010526788
def w49 : Sig := W 17316604797659443280
def w50 : Sig := W 13901135314323947754
def w51 : Sig := W 8084084684473004080
def w52 : Sig := W 9857404096456984780
def w53 : Sig := W 5479838462302243852
def w54 : Sig := W 11596945995831746800
def w55 : Sig := W 15402545749803718080
def w56 : Sig := W 6124988953138320640
def w57 : Sig := W 16927600444109941482
def w58 : Sig := W 18386788988828188458
def w59 : Sig := W 15348501729628968192
def w60 : Sig := W 18429010879589711808
def w61 : Sig := W 4539697694678990592
def w62 : Sig := W 12259548201515919906
def w63 : Sig := W 759431075163933322
def w64 : Sig := W 12252792698994076170
def w65 : Sig := W 2495595223277773474
def s0 : List Sig := [w0,w1,w2,w3,w4]
def cs0 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(0,0,1)]),(3,[(2,0,1)]),(3,[(3,0,1)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n0 : Zw true (W goal) 5 s0.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs0.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s1 : List Sig := [w5,w1,w2,w3,w4]
def cs1 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,0,1)]),(3,[(2,0,1)]),(3,[(3,0,1)]),(5,[(3,0,1)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n1 : Zw true (W goal) 5 s1.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs1.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s2 : List Sig := [w5,w6,w1,w2,w3,w4]
def cs2 : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(3,[(0,0,1)]),(4,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n2 : Zw true (W goal) 5 s2.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs2.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s3 : List Sig := [w6,w1,w2,w3,w4,w7]
def cs3 : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(1,[(0,0,1)]),(4,[]),(5,[]),(5,[(3,0,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n3 : Zw true (W goal) 5 s3.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs3.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s4 : List Sig := [w8,w6,w1,w2,w3,w4]
def cs4 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(5,[]),(5,[(1,0,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n4 : Zw true (W goal) 5 s4.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs4.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s5 : List Sig := [w6,w9,w1,w10,w4]
def cs5 : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(5,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n5 : Zw true (W goal) 4 s5.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs5.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s6 : List Sig := [w6,w9,w1,w2,w3,w4]
def cs6 : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(3,[(0,0,1)]),(3,[(2,0,1)]),(4,[]),(5,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n6 : Zw true (W goal) 5 s6.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs6.map (ZR true cuts))) (known := [s5])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n5
  · decide +kernel
def s7 : List Sig := [w6,w11,w1,w2,w3,w4]
def cs7 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(4,[]),(5,[]),(5,[(0,0,2)]),(5,[(2,0,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n7 : Zw true (W goal) 5 s7.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs7.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s8 : List Sig := [w12,w6,w1,w2,w3,w4]
def cs8 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(4,[]),(5,[]),(5,[(0,0,2)]),(5,[(2,0,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n8 : Zw true (W goal) 5 s8.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs8.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s9 : List Sig := [w6,w1,w10,w3,w4]
def cs9 : List (Nat × List (Nat × Nat × Nat)) := [(1,[(0,0,1)]),(3,[]),(3,[(0,0,1)]),(3,[(2,0,1)]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n9 : Zw true (W goal) 5 s9.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs9.map (ZR true cuts))) (known := [s5])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n5
  · decide +kernel
def s10 : List Sig := [w6,w1,w13,w3,w4]
def cs10 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n10 : Zw true (W goal) 4 s10.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs10.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s11 : List Sig := [w14,w6,w1,w3,w4]
def cs11 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,1)]),(4,[]),(5,[]),(6,[]),(6,[(2,0,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n11 : Zw true (W goal) 5 s11.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs11.map (ZR true cuts))) (known := [s10])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n10
  · decide +kernel
def s12 : List Sig := [w1,w2,w3,w15,w4]
def cs12 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n12 : Zw true (W goal) 4 s12.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs12.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s13 : List Sig := [w16,w6,w2,w3,w4]
def cs13 : List (Nat × List (Nat × Nat × Nat)) := [(3,[(3,1,2),(3,3,0)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n13 : Zw true (W goal) 4 s13.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs13.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s14 : List Sig := [w6,w1,w2,w17,w3,w4]
def cs14 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n14 : Zw true (W goal) 5 s14.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs14.map (ZR true cuts))) (known := [s12,s13])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact n12
    · exact n13
  · decide +kernel
def s15 : List Sig := [w18,w1,w2,w3,w4]
def cs15 : List (Nat × List (Nat × Nat × Nat)) := [(3,[(3,0,2),(3,3,1)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n15 : Zw true (W goal) 4 s15.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs15.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s16 : List Sig := [w19,w6,w1,w2,w3,w4]
def cs16 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,1)]),(4,[]),(5,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n16 : Zw true (W goal) 5 s16.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs16.map (ZR true cuts))) (known := [s15])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n15
  · decide +kernel
def s17 : List Sig := [w6,w1,w2,w3,w4]
def cs17 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(3,[(0,0,1)]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n17 : Zw true (W goal) 6 s17.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := (cs17.map (ZR true cuts))) (known := [s0,s1,s2,s3,s4,s6,s7,s8,s9,s11,s14,s16])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact n0
    · exact n1
    · exact n2
    · exact n3
    · exact n4
    · exact n6
    · exact n7
    · exact n8
    · exact n9
    · exact n11
    · exact n14
    · exact n16
  · decide +kernel
def s18 : List Sig := [w1,w20,w2,w3,w4]
def cs18 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,0,1)]),(3,[(1,0,1)]),(3,[(3,0,1)]),(5,[(0,0,1)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n18 : Zw true (W goal) 5 s18.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs18.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s19 : List Sig := [w1,w2,w3,w21,w4]
def cs19 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n19 : Zw true (W goal) 4 s19.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs19.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s20 : List Sig := [w16,w22,w2,w3,w4]
def cs20 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n20 : Zw true (W goal) 4 s20.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs20.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s21 : List Sig := [w22,w1,w2,w17,w3,w4]
def cs21 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n21 : Zw true (W goal) 5 s21.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs21.map (ZR true cuts))) (known := [s19,s20])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact n19
    · exact n20
  · decide +kernel
def s22 : List Sig := [w23,w1,w2,w3,w4]
def cs22 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n22 : Zw true (W goal) 4 s22.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs22.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s23 : List Sig := [w19,w22,w1,w2,w3,w4]
def cs23 : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n23 : Zw true (W goal) 5 s23.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs23.map (ZR true cuts))) (known := [s22])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n22
  · decide +kernel
def s24 : List Sig := [w22,w1,w2,w3,w4]
def cs24 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(3,[(3,0,1)]),(5,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n24 : Zw true (W goal) 6 s24.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := (cs24.map (ZR true cuts))) (known := [s18,s21,s23])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact n18
    · exact n21
    · exact n23
  · decide +kernel
def s25 : List Sig := [w24,w1,w2,w3,w4]
def cs25 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,0,1)]),(3,[(1,0,1)]),(3,[(3,0,1)]),(4,[]),(5,[(0,0,1)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n25 : Zw true (W goal) 5 s25.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs25.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s26 : List Sig := [w24,w9,w1,w2,w3,w4]
def cs26 : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(3,[(1,0,1)]),(5,[(0,0,1)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n26 : Zw true (W goal) 5 s26.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs26.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s27 : List Sig := [w9,w1,w2,w3,w4,w25]
def cs27 : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(1,[(0,0,2)]),(2,[]),(3,[]),(3,[(3,0,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n27 : Zw true (W goal) 5 s27.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs27.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s28 : List Sig := [w26,w9,w1,w2,w3,w4]
def cs28 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(3,[(1,0,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n28 : Zw true (W goal) 5 s28.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs28.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s29 : List Sig := [w9,w11,w1,w2,w3,w4]
def cs29 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,0,2)]),(3,[(2,0,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n29 : Zw true (W goal) 5 s29.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs29.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s30 : List Sig := [w12,w9,w1,w2,w3,w4]
def cs30 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,0,2)]),(3,[(2,0,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n30 : Zw true (W goal) 5 s30.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs30.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s31 : List Sig := [w9,w1,w10,w2,w4]
def cs31 : List (Nat × List (Nat × Nat × Nat)) := [(1,[(0,0,2)]),(2,[]),(3,[]),(5,[]),(5,[(0,0,1)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n31 : Zw true (W goal) 5 s31.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs31.map (ZR true cuts))) (known := [s5])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n5
  · decide +kernel
def s32 : List Sig := [w1,w2,w27,w3,w4]
def cs32 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n32 : Zw true (W goal) 4 s32.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs32.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s33 : List Sig := [w28,w9,w2,w3,w4]
def cs33 : List (Nat × List (Nat × Nat × Nat)) := [(3,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n33 : Zw true (W goal) 4 s33.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs33.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s34 : List Sig := [w9,w1,w29,w2,w3,w4]
def cs34 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n34 : Zw true (W goal) 5 s34.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs34.map (ZR true cuts))) (known := [s32,s33])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact n32
    · exact n33
  · decide +kernel
def s35 : List Sig := [w30,w1,w2,w3,w4]
def cs35 : List (Nat × List (Nat × Nat × Nat)) := [(5,[(3,0,2),(3,3,1)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n35 : Zw true (W goal) 4 s35.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs35.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s36 : List Sig := [w14,w9,w1,w2,w3,w4]
def cs36 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,2)]),(2,[]),(3,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n36 : Zw true (W goal) 5 s36.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs36.map (ZR true cuts))) (known := [s35])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n35
  · decide +kernel
def s37 : List Sig := [w9,w1,w31,w2,w4]
def cs37 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n37 : Zw true (W goal) 4 s37.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs37.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s38 : List Sig := [w19,w9,w1,w2,w4]
def cs38 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,2)]),(2,[]),(3,[]),(6,[]),(6,[(2,1,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n38 : Zw true (W goal) 5 s38.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs38.map (ZR true cuts))) (known := [s37])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n37
  · decide +kernel
def s39 : List Sig := [w9,w1,w2,w3,w4]
def cs39 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(5,[]),(5,[(0,0,1)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n39 : Zw true (W goal) 6 s39.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := (cs39.map (ZR true cuts))) (known := [s0,s6,s25,s26,s27,s28,s29,s30,s31,s34,s36,s38])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact n0
    · exact n6
    · exact n25
    · exact n26
    · exact n27
    · exact n28
    · exact n29
    · exact n30
    · exact n31
    · exact n34
    · exact n36
    · exact n38
  · decide +kernel
def s40 : List Sig := [w32,w1,w2,w3,w4]
def cs40 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(3,[(0,0,1)]),(3,[(2,0,1)]),(3,[(3,0,1)]),(4,[]),(5,[(3,0,1)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n40 : Zw true (W goal) 5 s40.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs40.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s41 : List Sig := [w1,w2,w33,w3,w4]
def cs41 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n41 : Zw true (W goal) 4 s41.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs41.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s42 : List Sig := [w28,w34,w2,w3,w4]
def cs42 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n42 : Zw true (W goal) 4 s42.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs42.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s43 : List Sig := [w34,w1,w29,w2,w3,w4]
def cs43 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n43 : Zw true (W goal) 5 s43.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs43.map (ZR true cuts))) (known := [s41,s42])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact n41
    · exact n42
  · decide +kernel
def s44 : List Sig := [w35,w1,w2,w3,w4]
def cs44 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n44 : Zw true (W goal) 4 s44.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs44.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s45 : List Sig := [w14,w34,w1,w2,w3,w4]
def cs45 : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n45 : Zw true (W goal) 5 s45.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs45.map (ZR true cuts))) (known := [s44])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n44
  · decide +kernel
def s46 : List Sig := [w34,w1,w2,w3,w4]
def cs46 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(5,[]),(5,[(3,0,1)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n46 : Zw true (W goal) 6 s46.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := (cs46.map (ZR true cuts))) (known := [s40,s43,s45])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact n40
    · exact n43
    · exact n45
  · decide +kernel
def s47 : List Sig := [w36,w1,w2,w3,w4]
def cs47 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(3,[(1,0,1)]),(3,[(1,1,2)]),(3,[(2,1,2)]),(3,[(3,0,1)]),(4,[]),(5,[(0,0,2)]),(5,[(2,0,2)]),(5,[(3,0,2)]),(6,[(2,0,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n47 : Zw true (W goal) 5 s47.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs47.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s48 : List Sig := [w37,w1,w2,w3,w4]
def cs48 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(3,[(0,0,2)]),(3,[(2,0,2)]),(3,[(3,0,2)]),(4,[]),(5,[]),(6,[(2,1,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n48 : Zw true (W goal) 5 s48.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs48.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s49 : List Sig := [w1,w2,w38,w3,w4]
def cs49 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n49 : Zw true (W goal) 4 s49.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs49.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s50 : List Sig := [w39,w11,w2,w3,w4]
def cs50 : List (Nat × List (Nat × Nat × Nat)) := [(3,[(2,1,2),(3,3,0)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n50 : Zw true (W goal) 4 s50.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs50.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s51 : List Sig := [w11,w1,w10,w2,w3,w4]
def cs51 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(0,0,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n51 : Zw true (W goal) 5 s51.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs51.map (ZR true cuts))) (known := [s49,s50])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact n49
    · exact n50
  · decide +kernel
def s52 : List Sig := [w11,w1,w2,w3,w4]
def cs52 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(3,[(0,0,2)]),(5,[]),(5,[(0,0,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n52 : Zw true (W goal) 6 s52.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := (cs52.map (ZR true cuts))) (known := [s7,s29,s47,s48,s51])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact n7
    · exact n29
    · exact n47
    · exact n48
    · exact n51
  · decide +kernel
def s53 : List Sig := [w40,w1,w2,w3,w4]
def cs53 : List (Nat × List (Nat × Nat × Nat)) := [(3,[(2,0,1),(1,3,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n53 : Zw true (W goal) 4 s53.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs53.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s54 : List Sig := [w1,w10,w2,w3,w4,w41]
def cs54 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(1,0,2)]),(4,[]),(5,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n54 : Zw true (W goal) 5 s54.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs54.map (ZR true cuts))) (known := [s53])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n53
  · decide +kernel
def s55 : List Sig := [w42,w2,w3,w41]
def cs55 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n55 : Zw true (W goal) 3 s55.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := (cs55.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s56 : List Sig := [w43,w1,w2,w3,w41]
def cs56 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n56 : Zw true (W goal) 4 s56.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs56.map (ZR true cuts))) (known := [s55])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n55
  · decide +kernel
def s57 : List Sig := [w1,w29,w2,w3,w41]
def cs57 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(5,[]),(5,[(1,0,2)]),(5,[(2,0,2)]),(5,[(3,0,2)]),(6,[(0,0,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n57 : Zw true (W goal) 5 s57.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs57.map (ZR true cuts))) (known := [s56])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n56
  · decide +kernel
def s58 : List Sig := [w1,w44,w2,w3,w4]
def cs58 : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(3,[(0,0,1)]),(3,[(0,1,2)]),(3,[(2,0,1)]),(3,[(3,1,2)]),(4,[]),(5,[(1,0,2)]),(5,[(2,0,2)]),(5,[(3,0,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n58 : Zw true (W goal) 5 s58.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs58.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s59 : List Sig := [w45,w2,w3,w41]
def cs59 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n59 : Zw true (W goal) 3 s59.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := (cs59.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s60 : List Sig := [w46,w1,w2,w3,w41]
def cs60 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n60 : Zw true (W goal) 4 s60.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs60.map (ZR true cuts))) (known := [s59])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n59
  · decide +kernel
def s61 : List Sig := [w1,w2,w17,w3,w41]
def cs61 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(3,[(1,0,2)]),(3,[(2,0,2)]),(3,[(3,0,2)]),(6,[(0,1,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n61 : Zw true (W goal) 5 s61.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs61.map (ZR true cuts))) (known := [s60])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n60
  · decide +kernel
def s62 : List Sig := [w1,w2,w47,w3,w4]
def cs62 : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(3,[(1,0,2)]),(3,[(2,0,2)]),(3,[(3,0,2)]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n62 : Zw true (W goal) 5 s62.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs62.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s63 : List Sig := [w1,w2,w3,w4,w41]
def cs63 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(3,[(1,0,2)]),(5,[]),(5,[(1,0,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n63 : Zw true (W goal) 6 s63.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := (cs63.map (ZR true cuts))) (known := [s54,s57,s58,s61,s62])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact n54
    · exact n57
    · exact n58
    · exact n61
    · exact n62
  · decide +kernel
def s64 : List Sig := [w1,w48,w2,w3,w4]
def cs64 : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(3,[(0,1,2)]),(3,[(1,0,1)]),(3,[(2,0,2),(3,3,1)]),(3,[(3,0,1)]),(3,[(3,1,2)]),(4,[]),(5,[(0,0,2)]),(5,[(1,0,2)]),(5,[(2,0,2)]),(6,[(0,0,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n64 : Zw true (W goal) 5 s64.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs64.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s65 : List Sig := [w1,w2,w49,w3,w4]
def cs65 : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(3,[(0,0,2)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(4,[]),(5,[]),(5,[(2,0,2),(3,3,1)]),(6,[(0,1,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n65 : Zw true (W goal) 5 s65.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs65.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s66 : List Sig := [w1,w50,w2,w3,w4]
def cs66 : List (Nat × List (Nat × Nat × Nat)) := [(3,[(2,0,2),(1,3,1)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n66 : Zw true (W goal) 4 s66.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs66.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s67 : List Sig := [w12,w1,w10,w2,w3,w4]
def cs67 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(2,0,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n67 : Zw true (W goal) 5 s67.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs67.map (ZR true cuts))) (known := [s66])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n66
  · decide +kernel
def s68 : List Sig := [w12,w1,w2,w3,w4]
def cs68 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(3,[(2,0,2)]),(5,[]),(5,[(2,0,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n68 : Zw true (W goal) 6 s68.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := (cs68.map (ZR true cuts))) (known := [s8,s30,s64,s65,s67])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact n8
    · exact n30
    · exact n64
    · exact n65
    · exact n67
  · decide +kernel
def s69 : List Sig := [w51,w52,w1,w3,w4]
def cs69 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n69 : Zw true (W goal) 4 s69.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs69.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s70 : List Sig := [w52,w1,w3,w4]
def cs70 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,1)]),(3,[(3,0,2),(3,3,1)]),(4,[]),(5,[(3,0,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n70 : Zw true (W goal) 5 s70.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs70.map (ZR true cuts))) (known := [s69])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n69
  · decide +kernel
def s71 : List Sig := [w52,w1,w2,w3,w4]
def cs71 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(3,[(0,0,1)]),(3,[(1,1,2)]),(3,[(2,0,1)]),(3,[(2,1,2)]),(3,[(3,0,2),(3,3,1)]),(4,[]),(5,[(0,0,2)]),(5,[(1,0,2)]),(5,[(3,0,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n71 : Zw true (W goal) 5 s71.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs71.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s72 : List Sig := [w53,w54,w1,w2,w4]
def cs72 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n72 : Zw true (W goal) 4 s72.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs72.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s73 : List Sig := [w54,w1,w2,w4]
def cs73 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,2)]),(2,[]),(3,[(3,0,2)]),(5,[(3,0,2),(3,3,1)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n73 : Zw true (W goal) 5 s73.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs73.map (ZR true cuts))) (known := [s72])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n72
  · decide +kernel
def s74 : List Sig := [w54,w1,w2,w3,w4]
def cs74 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(3,[(0,0,2)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(4,[]),(5,[]),(5,[(3,0,2),(3,3,1)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n74 : Zw true (W goal) 5 s74.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs74.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s75 : List Sig := [w1,w2,w55,w3,w4]
def cs75 : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(3,[(2,0,1),(3,3,2)]),(3,[(3,0,2),(1,3,1)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n75 : Zw true (W goal) 4 s75.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs75.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s76 : List Sig := [w39,w56,w2,w3,w4]
def cs76 : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(4,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n76 : Zw true (W goal) 4 s76.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs76.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s77 : List Sig := [w56,w1,w10,w2,w3,w4]
def cs77 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(3,0,2)]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n77 : Zw true (W goal) 5 s77.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs77.map (ZR true cuts))) (known := [s75,s76])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact n75
    · exact n76
  · decide +kernel
def s78 : List Sig := [w56,w1,w2,w13,w3]
def cs78 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n78 : Zw true (W goal) 4 s78.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs78.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s79 : List Sig := [w14,w56,w1,w2,w3]
def cs79 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(5,[]),(5,[(0,0,2)]),(5,[(1,0,2)]),(5,[(3,0,2)]),(6,[(2,0,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n79 : Zw true (W goal) 5 s79.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs79.map (ZR true cuts))) (known := [s78])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n78
  · decide +kernel
def s80 : List Sig := [w56,w1,w31,w2,w3]
def cs80 : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n80 : Zw true (W goal) 4 s80.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs80.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s81 : List Sig := [w19,w56,w1,w2,w3]
def cs81 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(3,[(0,0,2)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(6,[(2,1,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n81 : Zw true (W goal) 5 s81.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs81.map (ZR true cuts))) (known := [s80])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n80
  · decide +kernel
def s82 : List Sig := [w56,w1,w2,w3,w4]
def cs82 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(3,[(3,0,2)]),(5,[]),(5,[(3,0,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n82 : Zw true (W goal) 6 s82.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := (cs82.map (ZR true cuts))) (known := [s70,s71,s73,s74,s77,s79,s81])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact n70
    · exact n71
    · exact n73
    · exact n74
    · exact n77
    · exact n79
    · exact n81
  · decide +kernel
def s83 : List Sig := [w1,w10,w2,w57,w3,w4]
def cs83 : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(3,[(1,0,1)]),(3,[(2,0,1)]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n83 : Zw true (W goal) 5 s83.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs83.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s84 : List Sig := [w39,w1,w2,w3,w58]
def cs84 : List (Nat × List (Nat × Nat × Nat)) := [(3,[(2,0,1),(3,3,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n84 : Zw true (W goal) 4 s84.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs84.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s85 : List Sig := [w39,w1,w2,w59,w3]
def cs85 : List (Nat × List (Nat × Nat × Nat)) := [(3,[(2,0,1),(1,3,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n85 : Zw true (W goal) 4 s85.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs85.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s86 : List Sig := [w39,w1,w2,w3,w4]
def cs86 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,0,1)]),(3,[(1,0,1)]),(3,[(2,0,1)]),(5,[(2,0,1)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n86 : Zw true (W goal) 5 s86.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs86.map (ZR true cuts))) (known := [s50,s76,s84,s85])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact n50
    · exact n76
    · exact n84
    · exact n85
  · decide +kernel
def s87 : List Sig := [w1,w10,w2,w3,w58]
def cs87 : List (Nat × List (Nat × Nat × Nat)) := [(3,[(2,0,1),(1,3,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n87 : Zw true (W goal) 4 s87.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs87.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s88 : List Sig := [w1,w10,w2,w59,w3]
def cs88 : List (Nat × List (Nat × Nat × Nat)) := [(3,[(2,0,1),(3,3,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n88 : Zw true (W goal) 4 s88.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs88.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s89 : List Sig := [w39,w1,w10,w2,w3,w4]
def cs89 : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(3,[(1,0,1)]),(3,[(2,0,1)]),(4,[]),(5,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n89 : Zw true (W goal) 5 s89.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs89.map (ZR true cuts))) (known := [s87,s88])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact n87
    · exact n88
  · decide +kernel
def s90 : List Sig := [w1,w10,w2,w3,w4,w60]
def cs90 : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[(1,1,2)]),(3,[(3,1,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n90 : Zw true (W goal) 5 s90.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs90.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s91 : List Sig := [w61,w1,w10,w2,w3,w4]
def cs91 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[(1,1,2)]),(3,[(3,1,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n91 : Zw true (W goal) 5 s91.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs91.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s92 : List Sig := [w1,w10,w2,w3,w4]
def cs92 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(5,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n92 : Zw true (W goal) 6 s92.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := (cs92.map (ZR true cuts))) (known := [s0,s9,s31,s51,s54,s67,s77,s83,s86,s89,s90,s91])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact n0
    · exact n9
    · exact n31
    · exact n51
    · exact n54
    · exact n67
    · exact n77
    · exact n83
    · exact n86
    · exact n89
    · exact n90
    · exact n91
  · decide +kernel
def s93 : List Sig := [w28,w1,w2,w3,w4]
def cs93 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(3,[(1,0,1)]),(3,[(1,0,2)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(5,[]),(5,[(0,0,2)]),(5,[(2,0,2)]),(6,[(0,0,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n93 : Zw true (W goal) 5 s93.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs93.map (ZR true cuts))) (known := [s33,s42])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact n33
    · exact n42
  · decide +kernel
def s94 : List Sig := [w42,w1,w2,w3,w4]
def cs94 : List (Nat × List (Nat × Nat × Nat)) := [(3,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n94 : Zw true (W goal) 4 s94.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs94.map (ZR true cuts))) (known := [s55])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n55
  · decide +kernel
def s95 : List Sig := [w43,w1,w2,w3,w4]
def cs95 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(3,[(0,1,2)]),(3,[(2,1,2)]),(3,[(3,1,2)]),(5,[(2,1,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n95 : Zw true (W goal) 5 s95.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs95.map (ZR true cuts))) (known := [s56,s94])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact n56
    · exact n94
  · decide +kernel
def s96 : List Sig := [w1,w29,w2,w3,w4]
def cs96 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(3,[(0,1,2)]),(5,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n96 : Zw true (W goal) 6 s96.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := (cs96.map (ZR true cuts))) (known := [s34,s43,s57,s93,s95])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact n34
    · exact n43
    · exact n57
    · exact n93
    · exact n95
  · decide +kernel
def s97 : List Sig := [w62,w1,w2,w3,w4]
def cs97 : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(3,[(0,0,2)]),(3,[(1,0,1)]),(3,[(2,0,1)]),(3,[(2,1,2),(3,3,0)]),(3,[(3,0,2)]),(5,[]),(5,[(0,0,2)]),(5,[(2,0,2)]),(6,[(2,0,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n97 : Zw true (W goal) 5 s97.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs97.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s98 : List Sig := [w63,w1,w2,w3,w4]
def cs98 : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(5,[(2,0,2),(3,3,1)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n98 : Zw true (W goal) 4 s98.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs98.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s99 : List Sig := [w1,w2,w13,w3,w4]
def cs99 : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(3,[(0,1,2)]),(3,[(1,1,2)]),(3,[(2,1,2)]),(5,[(0,1,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n99 : Zw true (W goal) 5 s99.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs99.map (ZR true cuts))) (known := [s10,s78,s98])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact n10
    · exact n78
    · exact n98
  · decide +kernel
def s100 : List Sig := [w14,w1,w2,w3,w4]
def cs100 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(3,[(2,1,2)]),(5,[]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n100 : Zw true (W goal) 6 s100.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := (cs100.map (ZR true cuts))) (known := [s11,s36,s45,s79,s97,s99])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n11
    · exact n36
    · exact n45
    · exact n79
    · exact n97
    · exact n99
  · decide +kernel
def s101 : List Sig := [w16,w1,w2,w3,w4]
def cs101 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(3,[(0,0,2)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(4,[]),(5,[]),(6,[(0,1,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n101 : Zw true (W goal) 5 s101.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs101.map (ZR true cuts))) (known := [s13,s20])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact n13
    · exact n20
  · decide +kernel
def s102 : List Sig := [w45,w1,w2,w3,w4]
def cs102 : List (Nat × List (Nat × Nat × Nat)) := [(3,[(2,0,1),(1,3,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n102 : Zw true (W goal) 4 s102.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs102.map (ZR true cuts))) (known := [s59])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · exact n59
  · decide +kernel
def s103 : List Sig := [w46,w1,w2,w3,w4]
def cs103 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(3,[(0,1,2)]),(3,[(1,1,2)]),(3,[(2,1,2)]),(4,[]),(5,[(0,1,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n103 : Zw true (W goal) 5 s103.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs103.map (ZR true cuts))) (known := [s60,s102])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact n60
    · exact n102
  · decide +kernel
def s104 : List Sig := [w1,w2,w17,w3,w4]
def cs104 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(5,[]),(5,[(0,1,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n104 : Zw true (W goal) 6 s104.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := (cs104.map (ZR true cuts))) (known := [s14,s21,s61,s101,s103])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact n14
    · exact n21
    · exact n61
    · exact n101
    · exact n103
  · decide +kernel
def s105 : List Sig := [w64,w1,w2,w3,w4]
def cs105 : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(3,[(0,0,2)]),(3,[(2,0,2)]),(3,[(3,0,2)]),(4,[]),(5,[]),(5,[(2,1,2),(3,3,0)]),(6,[(2,1,2)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n105 : Zw true (W goal) 5 s105.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs105.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s106 : List Sig := [w65,w1,w2,w3,w4]
def cs106 : List (Nat × List (Nat × Nat × Nat)) := [(3,[(2,0,1),(3,3,2)]),(3,[(2,0,2),(3,3,1)])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n106 : Zw true (W goal) 4 s106.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := (cs106.map (ZR true cuts))) (known := [])
  · exact ZB cuts_sound (by decide +kernel)
  · simp
  · decide +kernel
def s107 : List Sig := [w1,w31,w2,w3,w4]
def cs107 : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(3,[(0,1,2)]),(3,[(2,1,2)]),(3,[(3,1,2)]),(4,[]),(5,[(2,1,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n107 : Zw true (W goal) 5 s107.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := (cs107.map (ZR true cuts))) (known := [s37,s80,s106])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact n37
    · exact n80
    · exact n106
  · decide +kernel
def s108 : List Sig := [w19,w1,w2,w3,w4]
def cs108 : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(5,[]),(5,[(2,1,2)]),(6,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n108 : Zw true (W goal) 6 s108.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := (cs108.map (ZR true cuts))) (known := [s16,s23,s38,s81,s105,s107])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n16
    · exact n23
    · exact n38
    · exact n81
    · exact n105
    · exact n107
  · decide +kernel
def s109 : List Sig := [w1,w2,w3,w4]
def cs109 : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(5,[])]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem n109 : Zw true (W goal) 7 s109.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := (cs109.map (ZR true cuts))) (known := [s17,s24,s39,s46,s52,s63,s68,s82,s92,s96,s100,s104,s108])
  · exact ZB cuts_sound (by decide +kernel)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact n17
    · exact n24
    · exact n39
    · exact n46
    · exact n52
    · exact n63
    · exact n68
    · exact n82
    · exact n92
    · exact n96
    · exact n100
    · exact n104
    · exact n108
  · decide +kernel
theorem floor : ZY true axes goal 8 := by
  exact ZxX essential n109
end SliceFor24546Floor
open PEqualNP.Outside.L_lib_24546.Base RestrictedFloor
def target : Nat := 9220973602472655522
def axes : List Nat := [0,1,2,3,4,5]
theorem essential : ZA target axes [(0,0,1),(1,1,3),(2,3,7),(3,3,11),(4,32,48),(5,15,47)] = true := by decide +kernel
def sc : ZI := (14757170082422194176,8,[0,2,3,5],false)
theorem sc_ok : Zd true axes target sc := by
  apply Zl (w := 18) essential (E' := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]) (R' := [0,1,2,3]) (G := 9072639886836137448) (by decide +kernel) SliceFor24546Floor.floor
  decide +kernel
def bank : ZP := ZR true [sc] (0,[])
theorem bank_ok : ZbY true axes target bank := by
  apply bank_valid (Z := [sc])
  · intro s hs; exact (List.mem_singleton.mp hs).symm ▸ sc_ok
  · decide
theorem signed : ZY true axes target 10 := by
  apply ZxX essential
  apply cut_at bank_ok (by decide +kernel)
  decide +kernel
end PEqualNP.Outside.L_lib_24546

open PEqualNP.Outside.L_lib_24546 PEqualNP.Outside.L_lib_24546.Base
theorem PEqualNP.Outside.L_lib_24546 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool =>
    (9220973602472655522 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro hyp
  apply Zdz (T := target) (Tp := target) (V := 12) (Lf := 10) (p0 := 1) (p1 := 3) (p2 := 31) (p3 := 63) (E := [(0,0,1),(1,1,3),(2,3,7),(3,3,11),(4,32,48),(5,15,47)]) (by decide +kernel) (by decide +kernel) essential signed (by decide) _ hyp (by decide)
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  intro n
  exact PEqualNP.Outside.L_lib_24546.Base.Zrb (T := PEqualNP.Outside.L_lib_24546.target) (l := PEqualNP.Outside.L_lib_24546.axes.map PEqualNP.Outside.L_lib_24546.Base.xN) PEqualNP.Outside.L_lib_24546.bank_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) n 2
