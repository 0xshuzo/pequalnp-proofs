import PEqualNP.Outside.L_meta_9752
import PEqualNP.Outside.L_meta_9774

namespace Normalize9809
open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_9752.Engine (Wire inv comb combine kept Run Reach Available
  supply Constant restrictRows avail_inv inv_inv' available_cons)
abbrev Sig := BitVec 16384
def zero : Sig := 0
def one : Sig := BitVec.allOnes 16384
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 16384) (a : Sig) : Bool := a.getLsbD i.val
theorem bit_zero (i) : bit i zero = false := by simp [bit,zero]
theorem bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
theorem bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
theorem get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
theorem extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Row := Fin 16384
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem map_available {R S : Type} {f : S → R} {pool : List (Wire R)}
    {base : List (Wire S)} {a : Wire R} (h : Available true pool a)
    (sup : supply true base (pool.map (restrictRows f))) :
    Available true base (restrictRows f a) := by
  rcases h with m|⟨c,e⟩|⟨_,m⟩
  · exact sup _ (List.mem_map_of_mem (f:=restrictRows f) m)
  · exact Or.inr (Or.inl ⟨c,by rw [e];rfl⟩)
  · have invA := sup _ (List.mem_map_of_mem (f:=restrictRows f) m)
    change Available true base (inv (restrictRows f a)) at invA
    simpa only [inv_inv'] using avail_inv rfl invA

theorem map_reach {R S : Type} {f : S → R} {rr : List (Wire R)} {base : List (Wire S)}
    {p bank} (run : Reach true rr p bank) (initial : supply true base (rr.map (restrictRows f))) :
    ∃ bs, Reach true base p bs ∧ supply true bs (bank.map (restrictRows f)) := by
  induction run using Reach.ind with
  | start => exact ⟨base,Reach.start,initial⟩
  | @two p bank a b op h ha hb ih =>
    obtain ⟨bs,level,sup⟩ := ih
    have aa := map_available ha sup
    have bb := map_available hb sup
    refine ⟨_,Reach.two op level aa bb,?_⟩
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    rcases List.mem_cons.mp hw with rfl|m
    · have eq : restrictRows f (combine op a b) = combine op (restrictRows f a) (restrictRows f b) := by
        cases op <;> rfl
      rw [eq]
      exact Or.inl (List.mem_cons_self ..)
    · exact available_cons _ (sup _ (List.mem_map_of_mem (f:=restrictRows f) m))

abbrev X := Fin 14 → Bool
def origin : X := fun _ => false
noncomputable def chart : Row ≃ X := by
  classical
  let e : Row ≃ X := Fintype.equivOfCardEq (by simp [Row, X])
  exact e.trans (Equiv.swap (e 0) origin)

theorem chart_zero : chart 0 = origin := by
  classical
  simp [chart]

theorem transportRun {R S : Type} (z : S → R) {u : Bool} {t : Wire R} {k ps}
    (h : Run u t k ps) : Run u (restrictRows z t) k (ps.map (restrictRows z)) := by
  exact PEqualNP.Outside.L_meta_9752.Engine.restrict_run z h

theorem live_of_reach {ps : List (Wire X)} {f : Wire X} {k bank}
    (initial : ∀ v∈ps, v origin=false) (start : f origin=false) (somewhere : ∃ x, f x=true)
    (h : Reach true ps k bank) (out : Available true bank f) :
    ∃ j ws, j≤k ∧ Run true f j ws ∧ ws.Nodup ∧ ∀ w∈ws, w∈ps := by
  classical
  let pack : Wire X → Sig := fun w => table (restrictRows chart w)
  let words := ps.map pack
  have obs (w : Wire X) : observe (pack w) = restrictRows chart w := observe_table _
  have packBit (w : Wire X) (r : Row) : bit r (pack w) = w (chart r) := bit_table _ _
  have unpack (w : Wire X) : restrictRows chart.symm (observe (pack w)) = w := by
    funext x
    change bit (chart.symm x) (pack w) = w x
    rw [packBit,Equiv.apply_symm_apply]
  have hp : proper (pack f) := by
    constructor
    · intro bad
      obtain ⟨x,hx⟩ := somewhere
      have z := packBit f (chart.symm x)
      rw [bad,bit_zero,Equiv.apply_symm_apply,hx] at z
      contradiction
    · intro bad
      have z := packBit f 0
      rw [bad,bit_one,chart_zero,start] at z
      contradiction
  have rootsEq : words.map observe = ps.map (restrictRows chart) := by
    simp only [words,List.map_map]
    apply List.map_congr_left
    intro w _
    exact obs w
  have init : supply true (words.map observe) (ps.map (restrictRows chart)) :=
    fun w m => Or.inl (rootsEq.symm ▸ m)
  obtain ⟨bs,bh,sup⟩ := map_reach h init
  have endv := map_available out sup
  rw [←obs f] at endv
  have basePlain : words.all plainWord = true := by
    apply List.all_eq_true.mpr
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    simp [plainWord,packBit,chart_zero,initial v hv]
  have rootPlain : plainWord (pack f)=true := by simp [plainWord,packBit,chart_zero,start]
  obtain ⟨j,S,hj,run,sub⟩ := reach_live hp rootPlain basePlain bh endv
  have calcRun := transportRun chart.symm (list_run run S.toList S.nodup_toList (by simp))
  rw [unpack] at calcRun
  refine ⟨j,_,hj,calcRun,?_,?_⟩
  · rw [List.map_map]
    apply List.Nodup.map _ S.nodup_toList
    intro s t eqn
    apply bit_ext
    intro i
    have v := congrFun eqn (chart i)
    change bit (chart.symm (chart i)) s = bit (chart.symm (chart i)) t at v
    simpa using v
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    have ht' := sub t (Finset.mem_toList.mp ht)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht'
    rwa [unpack]

end Normalize9809
namespace Normalize9809
open PEqualNP.Outside.L_meta_9752.Engine
abbrev Normalizer := ∀ {ps : List (Wire X)} {f : Wire X} {k : Nat} {bank : List (Wire X)}
    (initial : ∀ v∈ps, v origin=false) (start : f origin=false) (somewhere : ∃ x, f x=true)
    (h : Reach true ps k bank) (out : Available true bank f),
    ∃ j ws, j≤k ∧ Run true f j ws ∧ ws.Nodup ∧ ∀ w∈ws, w∈ps
end Normalize9809
namespace PEqualNP.Outside.L_meta_9809.Binary
def targetFn (x : Fin 14 → Bool) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
end PEqualNP.Outside.L_meta_9809.Binary

namespace PEqualNP.Outside.L_meta_9809.ForkProjection
open PEqualNP.Outside.L_meta_9752.Engine
abbrev X := Fin 14 → Bool
abbrev goal := PEqualNP.Outside.L_meta_9809.Binary.targetFn
def raw (i : Fin 14) : Wire X := fun x => x i
def ports : List (Wire X) := List.ofFn raw
def pin (i : Fin 14) (x : X) : X := fun j => if j=i then false else x j
def trial (i j t : Fin 14) (c b : Bool) : X :=
  fun v => if v=i then b else if v=j then c else decide (v=t)
def gate (d : Fin 4) (i j : Fin 14) : Wire X := comb d.val (raw i) (raw j)
set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem runs_agree {R : Type} {u : Bool} {p n : R} {v : Wire R} {k ws}
    (h : Run u v k ws) (ok : ∀ w∈ws, w p=w n) : v p=v n := by
  induction h using Run.ind with
  | stop => exact ok v (by simp)
  | perm perm h ih => exact ih (fun w m => ok w (perm.mem_iff.mp m))
  | @two k a b rest d hd ka kb h ih =>
    apply ih
    have aa := ok a (by simp)
    have bb := ok b (by simp)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | z
    · rcases allowed_four hd with rfl|rfl|⟨_,rfl⟩|⟨_,rfl⟩ <;>
        simp [comb,combine,inv,aa,bb]
    · rcases mem_kept z with rfl|z
      · exact aa
      · rcases mem_kept z with rfl|z
        · exact bb
        · exact ok _ (by simp [z])

theorem cost_positive {R : Type} {xs : List (Wire R)} {w : Wire R}
    (hm : w∈xs) (hc : Constant w) : 1 ≤ mass xs := by
  classical
  induction xs with
  | nil => simp at hm
  | cons a xs ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp hm with rfl|hi
    · simp [cost,hc]
    · have := ih hi
      omega

end PEqualNP.Outside.L_meta_9809.ForkProjection
namespace PEqualNP.Outside.L_meta_9809.Clamp
open PEqualNP.Outside.L_meta_9752.Engine

def Build {R : Type} (roots ws : List (Wire R)) (p : Nat) :=
  ∃ bank, Reach true roots p bank ∧ supply true bank ws

theorem rest_mem {R : Type} {a b w : Wire R} {ka kb : Bool} {rest}
    (m : w∈kept ka a (kept kb b rest)) : w∈a::b::rest := by
  rcases mem_kept m with rfl|m
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept m))

theorem next_build {R S : Type} (f : S → R) {ws : List (Wire R)}
    {base : List (Wire S)} {a b d ka kb p} {rest : List (Wire R)}
    (order : (a::b::rest).Perm ws) (hd : allowed true d)
    (before : Build base (ws.map (restrictRows f)) p) :
    Build base ((comb d a b::kept ka a (kept kb b rest)).map (restrictRows f)) (p+1) := by
  obtain ⟨bank,hr,hs⟩ := before
  have incoming (v : Wire R) (hv : v∈a::b::rest) : Available true bank (restrictRows f v) :=
    hs _ (List.mem_map_of_mem (f:=restrictRows f) (order.mem_iff.mp hv))
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime hd (incoming a (by simp)) (incoming b (by simp))
  refine ⟨_,Reach.two op hr hx hy,?_⟩
  intro v hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  rcases List.mem_cons.mp hw with rfl|zz
  · rw [restrict_comb,e]
    exact Or.inl (List.mem_cons_self ..)
  · exact available_cons _ (incoming w (rest_mem zz))

def Stable {R S : Type} (f : Bool → S → R) (w : Wire R) :=
  ∀ x, w (f false x)=w (f true x)

theorem stable_comb {R S : Type} {f : Bool → S → R} {a b d}
    (hd : allowed true d) (ha : Stable f a) (hb : Stable f b) :
    Stable f (comb d a b) := by
  intro x
  rcases allowed_four hd with rfl|rfl|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [comb,combine,inv,ha x,hb x]

theorem forced {R S : Type} {f : Bool → S → R} {key a b : Wire R} {d}
    (hd : allowed true d) (key_at : ∀ t x, key (f t x)=t) (uses : a=key ∨ b=key) :
    ∃ t : Bool, Constant (restrictRows (f t) (comb d a b)) := by
  rcases uses with rfl|rfl
  · rcases allowed_four hd with rfl|rfl|⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨false,false,by funext x;simp [restrictRows,comb,combine,key_at]⟩
    · exact ⟨true,true,by funext x;simp [restrictRows,comb,combine,key_at]⟩
    · exact ⟨false,false,by funext x;simp [restrictRows,comb,combine,key_at]⟩
    · exact ⟨true,false,by funext x;simp [restrictRows,comb,combine,inv,key_at]⟩
  · rcases allowed_four hd with rfl|rfl|⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨false,false,by funext x;simp [restrictRows,comb,combine,key_at]⟩
    · exact ⟨true,true,by funext x;simp [restrictRows,comb,combine,key_at]⟩
    · exact ⟨true,false,by funext x;simp [restrictRows,comb,combine,inv,key_at]⟩
    · exact ⟨false,false,by funext x;simp [restrictRows,comb,combine,key_at]⟩

theorem clamp_bound {R S : Type} (f : Bool → S → R) (key goal : Wire R)
    (roots : Bool → List (Wire S)) (L : Nat)
    (key_at : ∀ t x, key (f t x)=t)
    (sensitive : ¬ Stable f goal)
    (nc : ∀ t, ¬Constant (restrictRows (f t) goal))
    (floor : ∀ t p bs, Reach true (roots t) p bs → Available true bs (restrictRows (f t) goal) → L≤p)
    {k ws p} (run : Run true goal k ws)
    (clean : ∀ w∈ws, w=key ∨ Stable f w)
    (prepared : ∀ t, Build (roots t) (ws.map (restrictRows (f t))) p) : L+2 ≤ k+p := by
  induction k generalizing ws p with
  | zero =>
    have mem : goal ∈ ws := run.mem_iff.mp (by simp)
    rcases clean _ mem with eq|alt
    · exact False.elim (nc false ⟨false,by funext x;simpa [restrictRows,eq] using key_at false x⟩)
    · exact False.elim (sensitive alt)
  | succ k ih =>
    obtain ⟨d,ka,kb,a,b,rest,hd,order,tail⟩ := run
    let out := comb d a b
    let keep := kept ka a (kept kb b rest)
    have left := clean a (order.mem_iff.mp (by simp))
    have right := clean b (order.mem_iff.mp (by simp))
    by_cases trigger : a=key ∨ b=key
    · obtain ⟨t,project⟩ := forced hd key_at trigger
      obtain ⟨bank,exec,sup⟩ := prepared t
      have supply' : supply true bank ((out::keep).map (restrictRows (f t))) := by
        intro v hv
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
        rcases List.mem_cons.mp hw with rfl|h
        · exact Or.inr (Or.inl project)
        · exact sup _ (List.mem_map_of_mem (f:=restrictRows (f t)) (order.mem_iff.mp (rest_mem h)))
      have bound := projected_bound (f t) tail (nc t) exec supply' (floor t)
      have one : cost (restrictRows (f t) out)=1 := by simp [cost,out,project]
      change L + mass ((out::keep).map (restrictRows (f t))) ≤ p+k at bound
      simp only [List.map_cons,mass_cons,one] at bound
      omega
    · have sa : Stable f a := left.resolve_left (fun e => trigger (Or.inl e))
      have sb : Stable f b := right.resolve_left (fun e => trigger (Or.inr e))
      have cleaned : ∀ w∈out::keep, w=key ∨ Stable f w := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl|h
        · exact Or.inr (stable_comb hd sa sb)
        · exact clean w (order.mem_iff.mp (rest_mem h))
      have born (t : Bool) : Build (roots t) ((out::keep).map (restrictRows (f t))) (p+1) :=
        next_build (f t) order hd (prepared t)
      have low := ih tail cleaned born
      omega
end PEqualNP.Outside.L_meta_9809.Clamp
namespace Moves9809
open PEqualNP.Outside.L_meta_9752.Engine
open PEqualNP.Outside.L_meta_9809.ForkProjection (runs_agree cost_positive)
open PEqualNP.Outside.L_meta_9809.Clamp (Stable Build clamp_bound)
abbrev V := Fin 14
abbrev X := V → Bool
def raw (i : V) : Wire X := fun x => x i
def ports := List.ofFn raw
def atBit (i : V) (b : Bool) (x : X) : X := Function.update x i b
def atom (v : Nat) : X := fun i => v.testBit i.val
def P (f : Wire X) (n : Nat) := ∀ k bank, Reach true ports k bank → Available true bank f → n ≤ k
abbrev Origin (f : Wire X) := f Normalize9809.origin=false
def flip (f : Wire X) (p : V) (z : Nat) : Bool :=
  f (atBit p false (atom z)) != f (atBit p true (atom z))
theorem base0 (w : Wire X) (m : w∈ports) : w Normalize9809.origin=false := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
  rfl
theorem supplyRows (p : V) (b : Bool) {ws : List (Wire X)} (hw : ∀ w∈ws,w∈ports) :
    supply true ports (ws.map (restrictRows (atBit p b))) := by
  intro u hu
  obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hu
  obtain ⟨q,rfl⟩ := List.mem_ofFn.mp (hw _ hm)
  by_cases e : q=p
  · subst q
    exact Or.inr (Or.inl ⟨b,by funext x;simp [restrictRows,atBit,raw]⟩)
  · have same : restrictRows (atBit p b) (raw q) = raw q := by
      funext x
      simp [restrictRows,atBit,raw,Function.update_of_ne e]
    exact same.symm ▸ Or.inl (List.mem_ofFn.mpr ⟨q,rfl⟩)
theorem changes (f : Wire X) (p : V) (z : Nat) (ok : flip f p z=true) :
    ¬Stable (atBit p) f := by
  intro order
  have h := order (atom z)
  simp [flip,h] at ok
theorem essential {f : Wire X} (p : V) {k ws} (run : Run true f k ws)
    (sub : ∀ w∈ws,w∈ports) (sens : ¬Stable (atBit p) f) : raw p ∈ ws := by
  by_contra missing
  apply sens
  intro x
  apply runs_agree run
  intro w m
  obtain ⟨q,rfl⟩ := List.mem_ofFn.mp (sub _ m)
  have diff : q ≠ p := by rintro rfl;exact missing m
  simp [raw,atBit,Function.update_of_ne diff]
theorem nonConst {f : Wire X} {z t : Nat} (a : f (atom z)=false) (b : f (atom t)=true) :
    ¬Constant f := by
  rintro ⟨v,rfl⟩
  simp_all
theorem stepOne (norm : Normalize9809.Normalizer) (f : Wire X) (p : V) (b : Bool) (n z hi lo zt : Nat)
    (orig : Origin f) (hit : f (atom hi)=true) (sens : flip f p z=true)
    (off : f (atBit p b (atom lo))=false) (onv : f (atBit p b (atom zt))=true)
    (minor : P (restrictRows (atBit p b) f) n) : P f (n+1) := by
  intro k bank h out
  obtain ⟨j,ws,hj,run,_,sub⟩ := norm base0 orig ⟨atom hi,hit⟩ h out
  have live := essential p run sub (changes _ _ _ sens)
  have money := projected_bound (atBit p b) run (nonConst (f:=restrictRows (atBit p b) f) off onv)
    (p:=0) Reach.start (supplyRows p b sub) minor
  have hc : Constant (restrictRows (atBit p b) (raw p)) :=
    ⟨b,by funext x;simp [restrictRows,atBit,raw]⟩
  have massPos := cost_positive (List.mem_map_of_mem (f:=restrictRows (atBit p b)) live) hc
  omega
theorem stepTwo (norm : Normalize9809.Normalizer) (f : Wire X) (p : V) (n z hi lo zt : Nat)
    (orig : Origin f) (hit : f (atom hi)=true) (sens : flip f p z=true)
    (off : ∀ b, f (atBit p b (atom lo))=false) (onv : ∀ b, f (atBit p b (atom zt))=true)
    (minor : ∀ b, P (restrictRows (atBit p b) f) n) : P f (n+2) := by
  intro k bank h out
  obtain ⟨j,ws,hj,run,_,sub⟩ := norm base0 orig ⟨atom hi,hit⟩ h out
  have cleaned : ∀ w∈ws,w=raw p ∨ Stable (atBit p) w := by
    intro w m
    obtain ⟨q,rfl⟩ := List.mem_ofFn.mp (sub _ m)
    by_cases e : q=p
    · exact Or.inl (congrArg raw e)
    · exact Or.inr (by intro x;simp [atBit,raw,Function.update_of_ne e])
  have prepared (b : Bool) : Build ports (ws.map (restrictRows (atBit p b))) 0 :=
    ⟨ports,Reach.start,supplyRows p b sub⟩
  have paid := clamp_bound (atBit p) (raw p) f (fun _ => ports) n
    (by intro t x;simp [raw,atBit]) (changes _ _ _ sens)
    (fun b => nonConst (f:=restrictRows (atBit p b) f) (off b) (onv b)) minor run cleaned prepared
  omega
end Moves9809
namespace PEqualNP.Outside.L_meta_9809.SeedDeck
open PEqualNP.Outside.L_meta_9752.Engine
abbrev X := Fin 14 → Bool
def raw (v : Fin 14) : Wire X := fun x => x v
def roots := List.ofFn raw
def edges : List (Fin 14 × Fin 14) := [(0, 8), (0, 10), (1, 7), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11), (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]
def goal (m : Nat) (x : X) :=
  edges.any (fun e => m.testBit e.1.val && m.testBit e.2.val && x e.1 && x e.2)
def Bound (mask k : Nat) := ∀ p bank, Reach true roots p bank → Available true bank (goal mask) → k≤p

theorem map_available {R S : Type} {f : S → R} {pool : List (Wire R)}
    {base : List (Wire S)} {a : Wire R} (h : Available true pool a)
    (sup : supply true base (pool.map (restrictRows f))) :
    Available true base (restrictRows f a) := by
  rcases h with m|⟨c,e⟩|⟨_,m⟩
  · exact sup _ (List.mem_map_of_mem (f:=restrictRows f) m)
  · exact Or.inr (Or.inl ⟨c,by rw [e];rfl⟩)
  · have invA := sup _ (List.mem_map_of_mem (f:=restrictRows f) m)
    change Available true base (inv (restrictRows f a)) at invA
    simpa only [inv_inv'] using avail_inv rfl invA

theorem map_reach {R S : Type} {f : S → R} {rr : List (Wire R)} {base : List (Wire S)}
    {p bank} (run : Reach true rr p bank) (initial : supply true base (rr.map (restrictRows f))) :
    ∃ bs, Reach true base p bs ∧ supply true bs (bank.map (restrictRows f)) := by
  induction run using Reach.ind with
  | start => exact ⟨base,Reach.start,initial⟩
  | @two p bank a b op h ha hb ih =>
    obtain ⟨bs,level,sup⟩ := ih
    have aa := map_available ha sup
    have bb := map_available hb sup
    refine ⟨_,Reach.two op level aa bb,?_⟩
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    rcases List.mem_cons.mp hw with rfl|m
    · have eq : restrictRows f (combine op a b) = combine op (restrictRows f a) (restrictRows f b) := by
        cases op <;> rfl
      rw [eq]
      exact Or.inl (List.mem_cons_self ..)
    · exact available_cons _ (sup _ (List.mem_map_of_mem (f:=restrictRows f) m))

def image (map : List Nat) (i : Fin 14) := inputs.getD (map.getD i.val 11) zero
def embed (map : List Nat) (r : Row) : X := fun i => bit r (image map i)

theorem seed {m k s : Nat} (map : List Nat) (lower : Face true m k)
    (valid : ∀ i : Fin 14, image map i=zero ∨ image map i∈varsX m)
    (evaluate : ∀ r : Row, goal s (embed map r) = bit r (graphGoal m)) : Bound s k := by
  intro p bank run out
  have initial : supply true ((varsX m).map observe) (roots.map (restrictRows (embed map))) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    change Available true ((varsX m).map observe) (observe (image map i))
    rcases valid i with z|mem
    · rw [z]
      exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
    · exact Or.inl (List.mem_map_of_mem (f:=observe) mem)
  obtain ⟨bs,hr,hs⟩ := map_reach run initial
  have h := map_available out hs
  have eq : restrictRows (embed map) (goal s)=observe (graphGoal m) := funext evaluate
  rw [eq] at h
  exact lower _ _ hr h

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem s16252 : Bound 16252 17 :=
  seed [11, 11, 0, 1, 2, 3, 4, 11, 5, 6, 7, 8, 9, 10] h4063_17 (by decide +kernel) (by decide +kernel)

theorem s16245 : Bound 16245 17 :=
  seed [1, 11, 2, 11, 0, 3, 4, 11, 8, 6, 9, 5, 7, 10] h4063_17 (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_meta_9809.SeedDeck
namespace Init9809
open PEqualNP.Outside.L_meta_9752.Engine
open Moves9809
abbrev Goal := PEqualNP.Outside.L_meta_9809.SeedDeck.goal
def f0 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def f1 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def f2 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def f3 (x : X) : Bool := (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def f4 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false
def f5 (x : X) : Bool := (x 0 && x 8) || (x 0 && x 10) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11) || false

private theorem m16252 (norm : Normalize9809.Normalizer) : P f3 17 := by
  have eq : f3 = Goal 16252 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9809.SeedDeck.goal,PEqualNP.Outside.L_meta_9809.SeedDeck.edges,f3,List.any,Nat.testBit] <;> ac_rfl
  rw [eq]
  exact PEqualNP.Outside.L_meta_9809.SeedDeck.s16252

private theorem step0 (norm : Normalize9809.Normalizer) : P f2 18 := by
  apply stepOne norm f2 0 false 17 256 257 0 260 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 0 false) f2 = f3 := (by funext x; simp [restrictRows,atBit,f2,f3,Function.update] <;> ac_rfl)
  rw [e]
  exact m16252 norm

private theorem m16253 (norm : Normalize9809.Normalizer) : P f2 18 := step0 norm

private theorem m16245 (norm : Normalize9809.Normalizer) : P f4 17 := by
  have eq : f4 = Goal 16245 := by
    funext x
    simp [Goal,PEqualNP.Outside.L_meta_9809.SeedDeck.goal,PEqualNP.Outside.L_meta_9809.SeedDeck.edges,f4,List.any,Nat.testBit] <;> ac_rfl
  rw [eq]
  exact PEqualNP.Outside.L_meta_9809.SeedDeck.s16245

private theorem step1 (norm : Normalize9809.Normalizer) : P f5 18 := by
  apply stepOne norm f5 3 false 17 0 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 3 false) f5 = f4 := (by funext x; simp [restrictRows,atBit,f5,f4,Function.update] <;> ac_rfl)
  rw [e]
  exact m16245 norm

private theorem m16381 (norm : Normalize9809.Normalizer) : P f1 20 := by
  apply stepTwo norm f1 7 18 8 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by intro b; cases b <;> decide +kernel) (by intro b; cases b <;> decide +kernel)
  intro b
  cases b
  · have e : restrictRows (atBit 7 false) f1 = f2 := (by funext x; simp [restrictRows,atBit,f1,f2,Function.update] <;> ac_rfl)
    rw [e]
    exact m16253 norm
  · have e : restrictRows (atBit 7 true) f1 = f5 := (by funext x; simp [restrictRows,atBit,f1,f5,Function.update] <;> ac_rfl)
    rw [e]
    exact step1 norm

private theorem step2 (norm : Normalize9809.Normalizer) : P f0 21 := by
  apply stepOne norm f0 1 false 20 128 257 0 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : restrictRows (atBit 1 false) f0 = f1 := (by funext x; simp [restrictRows,atBit,f0,f1,Function.update] <;> ac_rfl)
  rw [e]
  exact m16381 norm

private theorem m16383 (norm : Normalize9809.Normalizer) : P f0 21 := step2 norm

theorem board21 (norm : Normalize9809.Normalizer) : P PEqualNP.Outside.L_meta_9809.ForkProjection.goal 21 := by
  have eq : PEqualNP.Outside.L_meta_9809.ForkProjection.goal = f0 := by
    funext x
    simp [PEqualNP.Outside.L_meta_9809.ForkProjection.goal,PEqualNP.Outside.L_meta_9809.Binary.targetFn,f0]
  rw [eq]
  exact m16383 norm
end Init9809
namespace Normalize9809
open PEqualNP.Outside.L_meta_9752.Engine (Wire Run restrictRows)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_9809.ForkProjection (goal ports raw)
noncomputable def packWire (w : Wire X) : Sig := table (restrictRows chart w)
theorem packedBit (w : Wire X) (r : Row) : bit r (packWire w) = w (chart r) := bit_table _ _
theorem unpacked (w : Wire X) : restrictRows chart.symm (observe (packWire w)) = w := by
  funext x
  change bit (chart.symm x) (packWire w) = w x
  rw [packedBit,Equiv.apply_symm_apply]
theorem physicalLive (C : Circuit) (fan : FanInTwo C) (ev : ∀ x, C.eval (List.ofFn x)=goal x) :
    ∃ k ws,k ≤ C.gates.countP (fun g => !isNot g) ∧ Run true goal k ws ∧ ws.Nodup ∧ ∀ w∈ws,w∈ports := by
  classical
  let words := ports.map packWire
  have row (r : Row) : words.map (bit r)=List.ofFn (chart r) := by
    change ((List.ofFn raw).map packWire).map (bit r)=_
    simp only [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact packedBit _ _
  have correct : (execute C.gates words).getD C.output zero = packWire goal := by
    apply bit_ext
    intro r
    rw [←b_read,execute_bits _ _ _ (fun g hg => (fan g hg).1),row,packedBit]
    exact ev (chart r)
  have gp : proper (packWire goal) := by
    constructor
    · intro e
      let x : X := fun _ => true
      have hx : goal x = true := rfl
      have z := packedBit goal (chart.symm x)
      rw [e,bit_zero,Equiv.apply_symm_apply,hx] at z
      exact Bool.noConfusion z
    · intro e
      have hx : goal origin = false := rfl
      have z := packedBit goal 0
      rw [e,bit_one,chart_zero,hx] at z
      exact Bool.noConfusion z
  have init : bit 0 (packWire goal) = false := by rw [packedBit,chart_zero];rfl
  have plain : words.all plainWord = true := by
    apply List.all_eq_true.mpr
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    simp [plainWord,packedBit,chart_zero,raw,origin]
  have out := get_rep (u:=true) (execute C.gates words) C.output
  rw [correct] at out
  unfold Repr at out
  rw [nrm_id init] at out
  obtain ⟨k,U,hk,run,sub⟩ := extract C.gates words fan (fun h => Bool.noConfusion h) gp
    (out.resolve_right (fun hn => hn gp))
  rw [nrm_map plain] at sub
  have transported := transportRun chart.symm (list_run run U.toList U.nodup_toList (by simp))
  rw [unpacked] at transported
  refine ⟨k,_,hk,transported,?_,?_⟩
  · rw [List.map_map]
    apply List.Nodup.map _ U.nodup_toList
    intro s t eqn
    apply bit_ext
    intro i
    have h := congrFun eqn (chart i)
    change bit (chart.symm (chart i)) s = bit (chart.symm (chart i)) t at h
    simpa using h
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (sub u (Finset.mem_toList.mp hu))
    rwa [unpacked]
end Normalize9809
namespace Finish9809
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_9809.ForkProjection (goal)
def edgeList : List (Fin 14 × Fin 14) := [(0, 8), (0, 10), (1, 7), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11), (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]
def edgeGoal (x : Fin 14 → Bool) := edgeList.any (fun e => x e.1 && x e.2)
def edgeListN : List (Nat × Nat) := [(0, 8), (0, 10), (1, 7), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11), (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]
theorem sameEdges : edgeList.map (fun e => (e.1.val,e.2.val))=edgeListN := by decide
theorem meaning (x : Fin 14 → Bool) :
    edgeGoal x=true ↔ ∃ u v : Fin 14, (u.val,v.val) ∈ edgeListN ∧ x u=true ∧ x v=true := by
  rw [edgeGoal,List.any_eq_true,←sameEdges]
  constructor
  · rintro ⟨⟨u,v⟩,h,hv⟩
    exact ⟨u,v,List.mem_map.mpr ⟨(u,v),h,rfl⟩,(Bool.and_eq_true_iff.mp hv).1,(Bool.and_eq_true_iff.mp hv).2⟩
  · rintro ⟨u,v,hm,hu,hv⟩
    obtain ⟨⟨a,b⟩,hab,z⟩ := List.mem_map.mp hm
    have au : a=u := Fin.ext (congrArg Prod.fst z)
    have bv : b=v := Fin.ext (congrArg Prod.snd z)
    subst a; subst b
    exact ⟨(u,v),hab,Bool.and_eq_true_iff.mpr ⟨hu,hv⟩⟩

theorem literal (x : Fin 14 → Bool) : goal x = edgeGoal x := by
  simp [goal,PEqualNP.Outside.L_meta_9809.Binary.targetFn,edgeGoal,edgeList,List.any] <;> ac_rfl
theorem counts (gs : List Gate) :
    gs.countP (fun g => !Normalize9809.isNot g) + gs.countP Normalize9809.isNot = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.countP_cons,List.length_cons]
    cases h : Normalize9809.isNot g <;> simp [h] <;> omega
theorem lower22 (binary : ∀ C : Circuit, FanInTwo C →
    (∀ x, C.eval (List.ofFn x)=goal x) → 21≤C.gates.countP (fun g => !Normalize9809.isNot g)) :
    ¬ HasCircuitSize 14 goal 21 := by
  rintro ⟨C,fan,lim,h⟩
  have paid := binary C fan h
  have add := counts C.gates
  change C.gates.length ≤ 21 at lim
  have none : C.gates.countP Normalize9809.isNot=0 := by omega
  have mono : Monotone2 C := by
    intro g hg
    obtain ⟨kind,arity⟩ := fan g hg
    refine ⟨?_,arity⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at kind ⊢
    rcases kind with a|b|c
    · exact Or.inl a
    · exact Or.inr b
    · have yes : Normalize9809.isNot g=true := by simp [Normalize9809.isNot,c]
      have cnt := List.countP_pos_iff.mpr ⟨g,hg,yes⟩
      omega
  apply PEqualNP.Outside.L_meta_9774
  refine ⟨C,mono,?_,?_⟩
  · change C.gates.length ≤ 24
    omega
  · intro x
    rw [h,literal]
    exact meaning x
end Finish9809


theorem full22_9809 : ¬PEqualNP.MetaComplexity.HasCircuitSize 14
    PEqualNP.Outside.L_meta_9809.ForkProjection.goal 21 := by
  apply Finish9809.lower22
  intro C fan h
  obtain ⟨k,ws,hk,run,_,sub⟩ := Normalize9809.physicalLive C fan h
  have nc : ¬ PEqualNP.Outside.L_meta_9752.Engine.Constant PEqualNP.Outside.L_meta_9809.ForkProjection.goal := by
    rintro ⟨b,eq⟩
    have z := congrFun eq (fun _ => false)
    have o := congrFun eq (fun _ => true)
    change false = b at z
    change true = b at o
    exact Bool.noConfusion (z.trans o.symm)
  obtain ⟨q,bs,hr,got,fee⟩ := PEqualNP.Outside.L_meta_9752.Engine.contraction nc run
    PEqualNP.Outside.L_meta_9809.ForkProjection.ports (p:=0) PEqualNP.Outside.L_meta_9752.Engine.Reach.start
    (fun w hw => Or.inl (sub w hw))
  have floor := Init9809.board21 (@Normalize9809.live_of_reach) q bs hr got
  omega
