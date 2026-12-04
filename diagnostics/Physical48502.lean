import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The truth table, restrictions and search certificates below are instance-specific.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_48502
open PEqualNP.CircuitLowerBounds
def natLimbs (xs : List Nat) : Nat := xs.foldl (fun a n => (a <<< 80) + n) 0
def bitLimbs {n : Nat} (xs : List Nat) : BitVec n := BitVec.ofNat n (natLimbs xs)
abbrev Sig := BitVec 512
def zero : Sig := 0
def one : Sig := BitVec.allOnes 512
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

def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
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
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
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

-- Remove a last computed signal from a backward derivation. A gate whose value
-- is already available, or is unused by the suffix, needs no entry in the plan.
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

private lemma extract {u target} (gs : List Gate) (w : List Sig)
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

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega


abbrev Row := Fin 512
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

def inputs : List Sig := [(bitLimbs [0xaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa]),(bitLimbs [0xcccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc]),(bitLimbs [0xf0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0]),(bitLimbs [0xff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00]),(bitLimbs [0xffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000]),(bitLimbs [0xffffffff,0xffffffff0000,0xffffffff00000000,0xffffffff00000000ffff,0xffff00000000ffffffff,0xffffffff0000,0xffffffff00000000]),(bitLimbs [0xffffffff,0xffffffff000000000000,0xffffffffffffffff,65535,0xffffffffffff00000000,0xffffffffffff,0xffff0000000000000000]),(bitLimbs [0xffffffff,0xffffffffffffffffffff,0xffff0000000000000000,65535,0xffffffffffffffffffff,0xffffffff000000000000,0]),(bitLimbs [0xffffffff,0xffffffffffffffffffff,0xffffffffffffffffffff,0xffffffffffffffff0000,0,0,0])]
def graph : Sig := BitVec.ofNat 512 (0xfee8eac8eae0e880 * ((2^512-1)/(2^64-1)))
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 1 && x 2) || (x 0 && x 1 && x 3) || (x 0 && x 2 && x 3) || (x 1 && x 2 && x 3) || (x 0 && x 2 && x 4) || (x 1 && x 2 && x 4) || (x 0 && x 3 && x 4) || (x 0 && x 1 && x 5) || (x 1 && x 2 && x 5) || (x 0 && x 3 && x 5) || (x 1 && x 3 && x 4 && x 5) || (x 2 && x 3 && x 4 && x 5)
theorem edge_table : ∀ r : Row, bit r graph = edge (sample r) := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = inputs.map (bit r) := by
  rw [←input_list]
  rw [List.map_ofFn]
  rfl

theorem table_eval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates inputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega



def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2
def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))
theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by
  simpa [allowedB,allowed] using h
def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)

theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1)
    (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]
    exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)

def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none

theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction

def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih

def poolCut (u : Bool) (d : Sig) (L k p : Nat) (pool ws : List Sig) :=
  decide (k+p < L+ws.countP (isMaskedConstant d)) && ws.all (availableB u d pool)

theorem poolCut_sound {u raw T d L} (slice : Slice u raw T d L) (cs : List Choice)
    {pool ws cap} (built : makePool u d raw cs = some pool)
    (nd : ws.Nodup) (cut : poolCut u d L cap cs.length pool ws = true) :
    Impossible u T cap ws.toFinset := by
  intro k hk h
  obtain ⟨f,roots,dom,base,nc,lo⟩ := slice
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) base cs built
  simp only [poolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
  obtain ⟨ineq,all⟩ := cut
  have coveredS : supply u bank ((ws.map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact availableB_sound dom hs (List.all_eq_true.mp all a ha)
  have b := projected_bound f (list_run h ws nd rfl) nc hr coveredS lo
  have massLo := count_constants dom ws
  have hu := ineq
  simp only [Nat.zero_add] at b
  omega



abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]

theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp

theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _

theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl

def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm

def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) :
    Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)

def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))

theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩

theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL

theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) :
    Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL

def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩

def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)

theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  exact ok.1
theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run
  omega

def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)

theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩



def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 9).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def typeWord (t : Nat) : Sig := bin (t/81) (inputs.getD (t/9 % 9) zero) (inputs.getD (t % 9) zero)
def varsX (m : Nat) : List Sig := if m<512 ∨ 2048≤m then vars m else vars m ++ [typeWord (m/512-1)]
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else zero
def graphGoal (m : Nat) : Sig :=
  let x := vertex m
  if m=63 then (x 0 &&& x 1 &&& x 2) ||| (x 0 &&& x 1 &&& x 3) ||| (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 0 &&& x 1 &&& x 5) ||| (x 1 &&& x 2 &&& x 5) ||| (x 0 &&& x 3 &&& x 5) ||| (x 1 &&& x 3 &&& x 4 &&& x 5) ||| (x 2 &&& x 3 &&& x 4 &&& x 5) else
  if m=6159 then (x 0) ||| (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=4142 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) ||| (x 2 &&& x 5) else
  if m=4135 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 1 &&& x 5) else
  if m=4126 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4125 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4119 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) else
  if m=4111 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) else
  if m=2110 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 2 &&& x 5) ||| (x 4 &&& x 5) else
  if m=2109 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) else
  if m=2108 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 2 &&& x 5) ||| (x 4 &&& x 5) else
  if m=2107 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2103 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2101 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2099 then (x 0 &&& x 1) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) else
  if m=2095 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) else
  if m=2094 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3 &&& x 5) else
  if m=2093 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) else
  if m=2091 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) else
  if m=2087 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 5) else
  if m=2077 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2075 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) else
  if m=2063 then (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 1 &&& x 3) else
  if m=60 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) else
  if m=58 then (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=57 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=52 then (x 2 &&& x 4) ||| (x 2 &&& x 5) ||| (x 4 &&& x 5) else
  if m=45 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 0 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) else
  if m=44 then (x 2 &&& x 3) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) else
  if m=43 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 5) else
  if m=35 then (x 0 &&& x 1) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) else
  if m=28 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=26 then (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) else
  if m=25 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) else
  if m=21 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) else
  if m=19 then (x 0 &&& x 1) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) else
  if m=14 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=13 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) else
  if m=11 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) else
  if m=7 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) else
  (x 0 &&& x 1 &&& x 2) ||| (x 0 &&& x 1 &&& x 3) ||| (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 1 &&& x 4) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) ||| (x 0 &&& x 2 &&& x 5) ||| (x 1 &&& x 2 &&& x 5) ||| (x 1 &&& x 3 &&& x 5) ||| (x 0 &&& x 4 &&& x 5) ||| (x 2 &&& x 3 &&& x 4 &&& x 5)
def cube0 : Nat → Nat
  | 0 => 0xff
  | 1 => 0x55
  | 2 => 0x33
  | 3 => 0x11
  | 4 => 0xf
  | 5 => 0x5
  | 6 => 0x3
  | _ => 0x1
def cube3 : Nat → Nat
  | 0 => 0x101010101010101
  | 1 => 0x1000100010001
  | 2 => 0x10100000101
  | 3 => 0x100000001
  | 4 => 0x1010101
  | 5 => 0x10001
  | 6 => 0x101
  | _ => 0x1
def cube6 : Nat → Nat
  | 0 => (natLimbs [0x1000000000000,0x10000000000000001,65536,4294967296,0x1000000000000,0x10000000000000001])
  | 1 => (natLimbs [0x10000000000000000,65536,0,0x1000000000000,1])
  | 2 => (natLimbs [1,65536,0,0,0x10000000000000001])
  | 3 => (natLimbs [65536,0,0,1])
  | 4 => (natLimbs [4294967296,0x1000000000000,0x10000000000000001])
  | 5 => (natLimbs [0x1000000000000,1])
  | 6 => 0x10000000000000001
  | _ => 0x1
def subcube (z o : Nat) : Sig :=
  let fixed := z ||| o
  if z &&& o != 0 then zero else
    BitVec.ofNat 512 ((cube0 (fixed &&& 7)*cube3 ((fixed >>> 3) &&& 7)*cube6 ((fixed >>> 6) &&& 7)) <<< o)
def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)

def supportPairs (_ : Nat) (mask : Nat) : List (Sig × Row × Row) :=
  (selected mask).map fun (i,a) =>
    let r := (mask >>> (9+9*i)) &&& 511
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := (hints >>> (9*i)) &&& 511
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
def colFree (m z o : Nat) := m ^^^ (m &&& (z ||| o))
def chartGoal (m : Nat) : Sig := graphGoal m
def rawMask (m : Nat) (c : ColumnInfo) : Nat := m % 512+512*(c.1/512)
def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let (z,o,q,s,L) := c
  let ms := fixRows z o
  let raw := rawMask m c
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G &&
    (movedWord ms (subcube z o)==one) &&
    (if q=0 then checkEssential G (varsX free) xs && decide (L ≤ count-1)
     else properB (graphGoal q) &&
       checkLift (fixRows (colFree free q 0) 0) G (varsX free) (varsX q) (graphGoal q) xs &&
       decide (L ≤ prior q+count))

theorem col_sound {u} {m : Nat} (c : ColumnInfo) (prior : Nat → Nat)
    (valid : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (ok : colCheck m c prior = true) : Slice u (varsX (rawMask m c)) (chartGoal m) (subcube c.1 c.2.1) c.2.2.2.2 := by
  revert ok
  obtain ⟨z,o,q,s,L⟩ := c
  intro ok
  let ms := fixRows z o
  let raw := rawMask m (z,o,q,s,L)
  let free := colFree raw (z % 512) o
  let G := movedWord ms (chartGoal m)
  let xs := supportPairs (z/512+80) s
  change (((properB G && checkMap ms (varsX raw) (chartGoal m) (varsX free) G) &&
    (movedWord ms (subcube z o)==one)) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (proper_of _ ok.1.1.1)
  intro p bank hr ha
  have hh := ok.2
  by_cases hq : q=0
  · simp only [colCheck,hq,if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lower_count (proper_of _ ok.1.1.1) xs hh.1 p bank hr ha)
  · simp only [colCheck,hq,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.2.trans (lift_ok hh.1.2 (proper_of _ ok.1.1.1) (proper_of _ hh.1.1) (valid q) p bank hr ha)

def carryOK (old rep : Nat) (swaps : List Nat) :=
  (properB (graphGoal old) && plainWord (graphGoal old) && (varsX old).all plainWord) && properB (graphGoal rep) &&
    checkMap (swaps.map swapRows) (varsX old) (graphGoal old) (varsX rep) (graphGoal rep)
theorem carry_of {u old rep L swaps} (ok : carryOK old rep swaps = true)
    (h : Lower u (varsX rep) (graphGoal rep) L) : Lower u (varsX old) (graphGoal old) L := by
  simp only [carryOK,Bool.and_eq_true] at ok
  exact lower_map ok.2 (proper_of _ ok.1.1.1.1) ok.1.1.1.2 ok.1.1.2 (proper_of _ ok.1.2) h

def boundsBefore (entries : List (Nat × Nat)) (q : Nat) :=
  ((entries.find? (fun a => a.1 == q)).map Prod.snd).getD 0
theorem before_sound {u} (entries : List (Nat × Nat))
    (sound : ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2) (q : Nat) :
    Lower u (varsX q) (graphGoal q) (boundsBefore entries q) := by
  unfold boundsBefore
  cases h : entries.find? (fun a => a.1 == q) with
  | none => exact fun _ _ _ _ => Nat.zero_le _
  | some e =>
    have he := List.mem_of_find?_eq_some h
    have hit : (fun a : Nat × Nat => a.1 == q) e = true := List.find?_some (p:=fun a : Nat × Nat => a.1 == q) (a:=e) h
    have eq : e.1=q := beq_iff_eq.mp hit
    simpa only [Option.map_some,Option.getD_some,eq] using sound e he


abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2

def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True

theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩

theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true
       else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) :=
        fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)

def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)

theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1

def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he


abbrev Bits := BitVec 152
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 152 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 152 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 152 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 152 → Row) (x : Decor) := x.2 = pairSig r s x.1
def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)

theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  rw [h]
  unfold bv
  split_ifs <;> simp [hj]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]

def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)
def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[dbin ((bits >>> 8) &&& 3) a b])
theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def asRow (cols : Nat → Bits) (i : Fin 152) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel
theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨hv,rfl⟩
  next => contradiction
theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm

def liftGoal (m : Nat) (v : Nat → Bits) : Bits :=
  let x := fun j => if m.testBit j then v j else 0
  if m=63 then (x 0 &&& x 1 &&& x 2) ||| (x 0 &&& x 1 &&& x 3) ||| (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 0 &&& x 1 &&& x 5) ||| (x 1 &&& x 2 &&& x 5) ||| (x 0 &&& x 3 &&& x 5) ||| (x 1 &&& x 3 &&& x 4 &&& x 5) ||| (x 2 &&& x 3 &&& x 4 &&& x 5) else
  if m=6159 then (x 0) ||| (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=4142 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) ||| (x 2 &&& x 5) else
  if m=4135 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 1 &&& x 5) else
  if m=4126 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4125 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4119 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) else
  if m=4111 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) else
  if m=2110 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 2 &&& x 5) ||| (x 4 &&& x 5) else
  if m=2109 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) else
  if m=2108 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 2 &&& x 5) ||| (x 4 &&& x 5) else
  if m=2107 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2103 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2101 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2099 then (x 0 &&& x 1) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) else
  if m=2095 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) else
  if m=2094 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3 &&& x 5) else
  if m=2093 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) else
  if m=2091 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) else
  if m=2087 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 5) else
  if m=2077 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2075 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) else
  if m=2063 then (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 1 &&& x 3) else
  if m=60 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) else
  if m=58 then (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=57 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=52 then (x 2 &&& x 4) ||| (x 2 &&& x 5) ||| (x 4 &&& x 5) else
  if m=45 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 0 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) else
  if m=44 then (x 2 &&& x 3) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) else
  if m=43 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 5) else
  if m=35 then (x 0 &&& x 1) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) else
  if m=28 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=26 then (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) else
  if m=25 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) else
  if m=21 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) else
  if m=19 then (x 0 &&& x 1) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) else
  if m=14 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=13 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) else
  if m=11 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) else
  if m=7 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) else
  (x 0 &&& x 1 &&& x 2) ||| (x 0 &&& x 1 &&& x 3) ||| (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 1 &&& x 4) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) ||| (x 0 &&& x 2 &&& x 5) ||| (x 1 &&& x 2 &&& x 5) ||| (x 1 &&& x 3 &&& x 5) ||| (x 0 &&& x 4 &&& x 5) ||| (x 2 &&& x 3 &&& x 4 &&& x 5)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  by_cases hFull : m=63
  · simp only [graphGoal,liftGoal,if_pos hFull,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h0 : m=6159
  · simp only [graphGoal,liftGoal,if_neg hFull,if_pos h0,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h1 : m=4142
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_pos h1,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h2 : m=4135
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_pos h2,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h3 : m=4126
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_pos h3,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h4 : m=4125
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_pos h4,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h5 : m=4119
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_pos h5,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h6 : m=4111
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_pos h6,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h7 : m=2110
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_pos h7,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h8 : m=2109
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_pos h8,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h9 : m=2108
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_pos h9,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h10 : m=2107
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_pos h10,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h11 : m=2103
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_pos h11,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h12 : m=2101
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_pos h12,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h13 : m=2099
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_pos h13,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h14 : m=2095
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_pos h14,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h15 : m=2094
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_pos h15,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h16 : m=2093
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_pos h16,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h17 : m=2091
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_pos h17,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h18 : m=2087
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_pos h18,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h19 : m=2077
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_pos h19,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h20 : m=2075
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_pos h20,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h21 : m=2063
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_pos h21,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h22 : m=60
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_pos h22,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h23 : m=58
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_pos h23,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h24 : m=57
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_pos h24,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h25 : m=52
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_pos h25,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h26 : m=45
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_pos h26,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h27 : m=44
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_pos h27,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h28 : m=43
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_pos h28,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h29 : m=35
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_pos h29,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 5 (by decide)]
  by_cases h30 : m=28
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_pos h30,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h31 : m=26
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_pos h31,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h32 : m=25
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_pos h32,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h33 : m=21
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_pos h33,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h34 : m=19
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_pos h34,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 4 (by decide)]
  by_cases h35 : m=14
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_pos h35,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h36 : m=13
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_pos h36,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h37 : m=11
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_pos h37,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide)]
  by_cases h38 : m=7
  · simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_pos h38,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide)]
  simp only [graphGoal,liftGoal,if_neg hFull,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
  simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
abbrev Cov := Bits × Bits × Bits

def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)

def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2



theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]

def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb

theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha

theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))

theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl

def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩


def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0

def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws)).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ hx
  · exact scalarPoolCut_sound (pValid _ hp) nd ok

abbrev CovPair := Cov × Bool
def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)
def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b

theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)
theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length =
      ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]

def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))
def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 152 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)

def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov u ws,pools,links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact closeChild_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc test k hk h

def testPair (ctx : NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem opsOf_mem {u d} (h : allowed u d) : d ∈ opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [opsOf]
  · cases u <;> simp [opsOf]
  · simp [opsOf]
  · simp [opsOf]
def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
    bs.all (fun b => (opsOf ctx.2.2.2.1.2).all (testPair ctx a b))
def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs

theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => h.1 b bm d (opsOf_mem hd)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => h.1 a haTail d (opsOf_mem hd)
      · exact ih h.2 haTail hbTail

theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]

theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail

theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,mem_delone wn,mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩

theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all

theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto

theorem node_sound {u raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov u ws,pools,links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : testPair (cap,ws.length,ws,preCov u ws,pools,links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (testPair_at test ka kb)
  rcases all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)


theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm

def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]

def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k hk run

abbrev Packing := Nat × Nat × Nat × Nat × Nat × Nat × Nat × (Nat → Nat)
def emptyPacking : Packing := (0,0,0,0,0,0,0,fun _ => 0)
def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)


def lookupWord (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 16 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none


def lookupShort (nb slots sw vw iw pw : Nat) (data : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let a := h % nb
  let sh := packedAt data (a*sw) sw
  let row := (h/nb+sh) % slots
  let word := packedAt data (nb*sw+row*vw) vw
  if (word >>> (iw+pw)) == h/(nb*slots) % 4 then
    some (word &&& ((1 <<< iw)-1),(word >>> iw) &&& ((1 <<< pw)-1))
  else none


abbrev Forest := Nat × Nat × (Nat → Bits × Bits) × List ColumnInfo × List (List Nat) ×
  (Nat → Packing) × (Nat → Nat → Option (Nat × Nat))
def Forest.mask (g : Forest) : Nat := g.1
def Forest.mode (g : Forest) : Bool := !(g.1.testBit 10)
def Forest.cap (g : Forest) : Nat := g.2.1
def Forest.samples (g : Forest) : Nat → Bits × Bits := g.2.2.1
def Forest.cols (g : Forest) : List ColumnInfo := g.2.2.2.1
def Forest.autos (g : Forest) : List (List Nat) := g.2.2.2.2.1
def Forest.levels (g : Forest) : Nat → Packing := g.2.2.2.2.2.1
def Forest.index (g : Forest) : Nat → Nat → Option (Nat × Nat) := g.2.2.2.2.2.2

def wiresOf (g : Forest) :=
  let ws := rawDecor g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)
  ws
theorem wires_faithful (g : Forest) : ∀ a ∈ wiresOf g,
    faithful (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2) a := by
  exact raw_faithful g.mask (fun j => (g.samples j).1) (fun j => (g.samples j).2)

def targetOf (g : Forest) := chartGoal g.mask
def chartSamples (m : Nat) (v : Nat → Bits) :=
  liftGoal m v
theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := by
  exact bit_liftGoal m v i
theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 152) (hq : chartSamples m q = 0) :
    properPairs (chartGoal m) (asRow p) (asRow q) := by
  intro i
  simp only [chart_bit,hp,hq,BitVec.getLsbD_allOnes,i.isLt,decide_true,BitVec.getLsbD_zero]
  simp
def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w::ws => if bits &&& 1 == 1 then w::selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws
theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons a ws ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)

def prefixWidth (d : Nat) := 10*(d-1)
def denseRowWidth (d flags : Nat) := flags % 16 + (if d=0 then 0 else 10) + flags/16
def denseRowStart (d raw dict : Nat) :=
  (dict % 65536)*prefixWidth d + (dict/65536)*(raw+d)

namespace PriorLibrary
def forestRecord (tab : Packing) (raw i : Nat) : Nat :=
  let (_,d,_,dict,flags,_,marker,word) := tab
  let width := 10*d+raw+d
  if marker<1024 then packedAt word (i*width) width else
    let off := denseRowStart d raw dict+i*denseRowWidth d flags
    let pre := packedAt word off (flags % 16)
    let lastBits := if d=0 then 0 else 10
    let last := packedAt word (off+flags % 16) lastBits
    let mask := packedAt word (off+flags % 16+lastBits) (flags/16)
    let base := (dict % 65536)*prefixWidth d
    packedAt word (pre*prefixWidth d) (prefixWidth d) |||
      (last <<< prefixWidth d) ||| (packedAt word (base+mask*(raw+d)) (raw+d) <<< (10*d))


def storedDepth (_g : Forest) (depth : Nat) := depth
def readNode (g : Forest) (k i : Nat) : Nat × List Decor × List Decor :=
  let raw := wiresOf g
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*storedDepth g depth
  let width := len+raw.length+depth
  let recp := forestRecord (g.levels k) raw.length i
  let stored := recp &&& ((1 <<< len)-1)
  let ops := stored
  let bank := decodeBank depth ops raw
  (ops,bank,selectLive (recp >>> len) bank)

def getFieldV (x pos width : Nat) := (x >>> pos) &&& ((1 <<< width)-1)
def chosenSteps (bank : List Decor) (ops paid : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let more := chosenSteps bank (ops >>> 10) (paid >>> 1) n
    if paid &&& 1 == 0 then more else
      (getFieldV ops 8 2,(bank.getD (ops &&& 15) defaultDecor).1,
        (bank.getD (getFieldV ops 4 4) defaultDecor).1) :: more

def buildRule (g : Forest) (ops d : Nat) (bank : List Decor) (idx paid : Nat) : Option BoundPool :=
  (g.cols[idx]?).bind fun ci =>
    materialize g.mode (varsX (rawMask g.mask ci)) (chosenSteps bank ops paid d) (subcube ci.1 ci.2.1) ci.2.2.2.2

theorem buildRule_sound (g : Forest)
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    {i ops depth bank paid c} (h : buildRule g ops depth bank i paid = some c) :
    ValidPool g.mode (vars g.mask) (targetOf g) c := by
  unfold buildRule at h
  cases e : g.cols[i]? with
  | none => simp [e] at h
  | some ci =>
    simp only [e,Option.bind_some] at h
    apply materialize_sound _ h
    exact cols ci (List.mem_of_getElem? e)

def getPairs (data : Nat → Nat) (w v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | n+1,pos =>
    let x := packedAt data pos (w+v)
    (x &&& ((1 <<< w)-1),x >>> w) :: getPairs data w v n (pos+w+v)

def forceDatum {α : Type} : Nat → (Nat → α) → α
  | 0, next => next 0
  | n+1, next => next (n+1)

def readSortedHints (data : Nat → Nat) (dict cw d gapBits : Nat) :
    Nat → Nat → Nat → List (Nat × Nat)
  | 0,_,_ => []
  | left+1,st,first =>
    forceDatum st fun pos => forceDatum first fun base =>
    forceDatum (packedAt data pos 32) fun head =>
    forceDatum (Nat.log2 (head ^^^ (head+1))) fun ones =>
    forceDatum (base+(ones <<< gapBits)+packedAt data (pos+ones+1) gapBits) fun key =>
    forceDatum (packedAt data (dict+key*(cw+d)) (cw+d)) fun pair =>
      (pair &&& ((1 <<< cw)-1),pair >>> cw) ::
        readSortedHints data dict cw d gapBits left (pos+ones+1+gapBits) (key+1)

def promoteHints {α : Type} (a b : Nat) (xs : List α) : List α :=
  let rec collect : List α → Nat → List α → List α → List α → List α
    | [],_,first,second,other => first ++ second ++ other.reverse
    | x::tail,i,first,second,other =>
      if i=a then collect tail (i+1) [x] second other
      else if i=b then collect tail (i+1) first [x] other
      else collect tail (i+1) first second (x::other)
  collect xs 0 [] [] []

def forestHints (tab : Packing) (raw i : Nat) : List (Nat × Nat) :=
  let (num,d,cw,dict,flags,ow,marker,data) := tab
  if marker<1024 then
    let start := num*(10*d+raw+d)
    let pos := start+num*ow+packedAt data (start+i*ow) ow
    getPairs data cw d (packedAt data pos 6) (pos+6+marker)
  else
    let off := denseRowStart d raw dict + num*denseRowWidth d flags
    let pairs := off+num*ow
    let priority := decide (4096≤marker)
    let pos := pairs+(marker-(if priority then 4096 else 1024))*(cw+d)+packedAt data (off+i*ow) ow
    let n := packedAt data pos 5
    let gap := packedAt data (pos+5) 3
    if !priority || decide (n≤1) then readSortedHints data pairs cw d gap n (pos+8) 0 else
      let width := (n-1).log2+1
      let a := packedAt data (pos+8) width
      let b := if n=2 then 1-a else packedAt data (pos+8+width) width
      let extra := if n=2 then width else 2*width
      let xs := readSortedHints data pairs cw d gap n (pos+8+extra) 0
      promoteHints a b xs

def stateSet (g : Forest) (k i : Nat) := (readNode g k i).2.2.map Prod.fst
def linkedSet (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Sig) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).map fun perm => (stateSet g k pair.1).map (movedWord (perm.map swapRows).reverse)

theorem linkedSet_sound (g : Forest) (k : Nat)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (earlier : ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset)
    {pair out} (h : linkedSet g k pair = some out) :
    Impossible g.mode (targetOf g) k out.toFinset := by
  unfold linkedSet at h
  split at h
  · contradiction
  next valid =>
    cases e : g.autos[pair.2]? with
    | none => simp [e] at h
    | some perm =>
      simp only [e,Option.map_some,Option.some.injEq] at h
      subst out
      exact rotate_excluded (earlier _ (by omega)) _ (names _ (List.mem_of_getElem? e))

def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  decide values.Nodup && !(values.contains (targetOf g)) &&
    (if k=0 then true else testAll (k,ws.length,ws,preCov g.mode ws,rules,ls) ws)

theorem nodeVerified_sound (g : Forest) (k i : Nat)
    (samples : properPairs (targetOf g) (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2))
    (cols : ∀ ci ∈ g.cols, Slice g.mode (varsX (rawMask g.mask ci)) (targetOf g) (subcube ci.1 ci.2.1) ci.2.2.2.2)
    (names : ∀ x ∈ g.autos, autoOK (targetOf g) (x.map swapRows) = true)
    (prior : k>0 → ∀ j < (g.levels (k-1)).1, Impossible g.mode (targetOf g) (k-1) (stateSet g (k-1) j).toFinset)
    (checked : nodeVerified g k i = true) : Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [nodeVerified,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem] at checked
  have hN := checked.1.1
  have hT : targetOf g ∉ stateSet g k i := by simpa [stateSet] using checked.1.2
  by_cases h0 : k=0
  · subst k
    intro t lo h
    have ht : t=0 := by omega
    subst t
    generalize he : (stateSet g 0 i).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact hT (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  apply node_sound (raw:=vars g.mask) samples _ hN hT _ _ (by simpa only [h0,if_false] using checked.2)
  · intro v hv
    apply decode_faithful _ _ _ _ _ (wires_faithful g) v
    exact (selectLive_sub _ _).subset hv
  · intro p hp
    obtain ⟨⟨a,b⟩,_,h⟩ := List.mem_filterMap.mp hp
    exact buildRule_sound g cols h
  · intro tag xs hx
    have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using hx
    obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
    exact linkedSet_sound g _ names (prior (by omega)) h


def block (g : Forest) (k start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => nodeVerified g k (start+n) && block g k start n
theorem block_at {g k start n} (h : block g k start n=true) (j : Nat) (lo : start≤j) (hi : j<start+n) :
    nodeVerified g k j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at h
    by_cases eq : j=start+n
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)
theorem block_merge {g k start a b} (h : block g k start a=true)
    (h' : block g k (start+a) b=true) : block g k start (a+b)=true := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    simp only [block,Bool.and_eq_true] at h'
    simp only [Nat.add_succ,block,Bool.and_eq_true]
    exact ⟨by simpa [Nat.add_assoc] using h'.1,ih h'.2⟩

def checkedTables (g : Forest) (top : Nat) :=
  ∀ k ≤ top, block g k 0 (g.levels k).1 = true
def graphValid (g : Forest) (prior : Nat → Nat) :=
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 152) &&
  (chartSamples g.mask (fun j => (g.samples j).2) == 0) &&
  g.cols.all (fun c => colCheck g.mask c prior) &&
  g.autos.all (fun p => autoOK (targetOf g) (p.map swapRows))

theorem forest_all (g : Forest) (top : Nat) (prior : Nat → Nat)
    (lower : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geometry : graphValid g prior = true) (rows : checkedTables g top) :
    ∀ k ≤ top, ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [graphValid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at geometry
  intro k
  induction k with
  | zero =>
    intro hk i hi
    apply nodeVerified_sound g 0 i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2 (by omega)
    exact block_at (rows 0 hk) i (by omega) (by omega)
  | succ k ih =>
    intro hk i hi
    apply nodeVerified_sound g _ i (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2
      (fun _ => by simpa using ih (by omega))
    exact block_at (rows _ hk) i (by omega) (by omega)

def indexedRoot (g : Forest) (k i : Nat) (ws : List Sig) :=
  decide (i < (g.levels k).1) && sameWords (stateSet g k i) ws
theorem root_index {g top prior k i ws} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g top) (le : k ≤ top)
    (idx : indexedRoot g k i ws = true) : Impossible g.mode (targetOf g) k ws.toFinset := by
  simp only [indexedRoot,Bool.and_eq_true,decide_eq_true_eq] at idx
  rw [←sameWords_sound idx.2]
  exact forest_all g top prior low geom blocks _ le i idx.1

theorem lower_forest {g prior i hints} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g g.cap)
    (idx : indexedRoot g g.cap i (vars g.mask) = true) (hp : properB (targetOf g) = true)
    (ess : checkEssential (targetOf g) (vars g.mask) (graphPairs g.mask hints) = true)
    (all : (graphPairs g.mask hints).map Prod.fst = vars g.mask) :
    Lower g.mode (vars g.mask) (targetOf g) (g.cap+1) := by
  apply lower_impossible (proper_of _ hp) (essential_plain ess).1 (essential_plain ess).2 _ (root_index low geom blocks (Nat.le_refl _) idx)
  intro a ha
  apply essential_ok ess a
  rw [all]
  exact List.mem_toFinset.mpr ha

def Known (u : Bool) (entries : List (Nat × Nat)) := ∀ e ∈ entries, Lower u (varsX e.1) (graphGoal e.1) e.2
def extendKnown (old : List (Nat × Nat)) (L : Nat) (carries : List (Nat × List Nat)) :=
  carries.map (fun v => (v.1,L)) ++ old
theorem extend_ok {u old L m carries} (previous : Known u old)
    (main : Lower u (varsX m) (graphGoal m) L)
    (ok : carries.all (fun v => carryOK v.1 m v.2) = true) :
    Known u (extendKnown old L carries) := by
  intro e he
  rcases List.mem_append.mp he with hx | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact carry_of (List.all_eq_true.mp ok _ hv) main
  · exact previous e h
theorem baseKnown : Known true [] := by simp [Known]
theorem known_down {u es} (h : Known true es) : Known u es := fun e he => lower_down (h e he)
def lanePlace (v : Nat) (upper : Nat) := 2^153*upper+v
def combineLanes {α : Type} (f : α → Bits) : List α → Nat
  | [] => 0
  | x::xs => lanePlace (f x).toNat (combineLanes f xs)
def units : Nat → Nat
  | 0 => 0
  | n+1 => lanePlace 1 (units n)
theorem laneSmall (x : Bits) : x.toNat < 2^153 :=
  lt_trans x.isLt (by decide +kernel)
theorem place_and (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u &&& lanePlace b.toNat v = lanePlace (a &&& b).toNat (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_and,Nat.testBit_and]
theorem place_or (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ||| lanePlace b.toNat v = lanePlace (a ||| b).toNat (u ||| v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_or,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_or,Nat.testBit_or]
theorem place_xor (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ^^^ lanePlace b.toNat v = lanePlace (a ^^^ b).toNat (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_xor,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_xor,Nat.testBit_xor]
theorem lanes_and {α} (f g : α → Bits) (xs) :
    combineLanes f xs &&& combineLanes g xs = combineLanes (fun x => f x &&& g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_and,ih]
theorem lanes_or {α} (f g : α → Bits) (xs) :
    combineLanes f xs ||| combineLanes g xs = combineLanes (fun x => f x ||| g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_or,ih]
theorem lanes_xor {α} (f g : α → Bits) (xs) :
    combineLanes f xs ^^^ combineLanes g xs = combineLanes (fun x => f x ^^^ g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_xor,ih]
def fullMarks (r packed : Nat) := ((packed+r) >>> 152) &&& r
theorem unit_bit (n i : Nat) (hi : i<n) : (units n).testBit (153*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [units,lanePlace,Nat.testBit_two_pow_mul_add _ (by decide +kernel : 1 < 2^153)]
    cases i with
    | zero => simp
    | succ i =>
      have di : 153*(i+1)-153=153*i := by omega
      have ge : ¬153*(i+1)<153 := by omega
      simp only [ge,ite_false,di]
      exact ih _ (by omega)
set_option maxRecDepth 8192 in
theorem guardBit (a : Bits) : (a.toNat+1).testBit 152 = (a==BitVec.allOnes 152) := by
  by_cases h : a=BitVec.allOnes 152
  · subst a
    decide +kernel
  · have lim := a.isLt
    have ne : a.toNat ≠ 2^152-1 := by
      intro eq
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_allOnes] using eq
    have lt : a.toNat+1<2^152 := by omega
    rw [Nat.testBit_eq_false_of_lt lt]
    exact (beq_eq_false_iff_ne.mpr h).symm

set_option maxRecDepth 8192 in
theorem mark_at {α} (f : α → Bits) (xs : List α) (i : Nat) (hi : i<xs.length) :
    (fullMarks (units xs.length) (combineLanes f xs)).testBit (153*i) =
      (f xs[i]==BitVec.allOnes 152) := by
  simp only [fullMarks,Nat.testBit_and,Nat.testBit_shiftRight,unit_bit _ _ hi,Bool.and_true]
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [combineLanes,List.length_cons,units,lanePlace]
    have sum (u v x : Nat) : 2^153*u+x+(2^153*v+1)=2^153*(u+v)+(x+1) := by omega
    rw [sum,Nat.testBit_two_pow_mul_add _ (show (f a).toNat+1<2^153 from by have := (f a).isLt; omega)]
    have hi' : i < xs.length+1 := hi
    cases i with
    | zero => simpa using guardBit (f a)
    | succ i =>
      have ge : ¬153*(i+1)+152<153 := by omega
      have di : 153*(i+1)+152-153=153*i+152 := by omega
      simp only [ge,ite_false,di,List.getElem_cons_succ]
      apply ih i (by omega)


abbrev PackedSig := Nat × Nat
abbrev PackedCov := Nat × Nat × Nat

def packedSig {α} (s : α → Signals) (xs : List α) : PackedSig :=
  (combineLanes (fun x => (s x).1) xs,combineLanes (fun x => (s x).2) xs)
def packedCov {α} (c : α → Cov) (xs : List α) : PackedCov :=
  (combineLanes (fun x => (c x).1) xs,combineLanes (fun x => (c x).2.1) xs,
   combineLanes (fun x => (c x).2.2) xs)
def packedColumn (d : Bool) (a : PackedSig) :=
  if d then a.1 ^^^ (a.1 &&& a.2) else a.1 ^^^ a.2

theorem xor_meet (a b : Bits) : a ^^^ (a &&& b) = a &&& ~~~b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem packed_column {α} (s : α → Signals) (xs : List α) (d : Bool) :
    packedColumn d (packedSig s xs) = combineLanes (fun x => column d (s x)) xs := by
  cases d <;> simp only [packedColumn,packedSig,column,Bool.false_eq_true,ite_false,ite_true,lanes_and,lanes_xor,xor_meet]

def packedOp (op : Nat) (a b : PackedSig) : PackedSig :=
  if op=0 then (a.1 &&& b.1,a.2 &&& b.2) else if op=1 then (a.1 ||| b.1,a.2 ||| b.2)
  else if op=2 then (a.1 ^^^ (a.1 &&& b.1),a.2 ^^^ (a.2 &&& b.2))
  else (b.1 ^^^ (b.1 &&& a.1),b.2 ^^^ (b.2 &&& a.2))
theorem packed_op {α} (a b : α → Decor) (xs : List α) (op : Nat) :
    packedOp op (packedSig (fun x => (a x).2) xs) (packedSig (fun x => (b x).2) xs) =
    packedSig (fun x => (dbin op (a x) (b x)).2) xs := by
  by_cases h0 : op=0
  · simp only [packedOp,h0,ite_true,packedSig,lanes_and,dbin,bv]
  by_cases h1 : op=1
  · simp [packedOp,h1,packedSig,lanes_or,dbin,bv]
  by_cases h2 : op=2
  · simp [packedOp,h2,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv]
  · have e (x y : Bits) : ~~~x &&& y = y &&& ~~~x := BitVec.and_comm _ _
    simp only [packedOp,h0,h1,h2,ite_false,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv,e]

def takePacked (c : PackedCov) (a b : Nat) (ka kb : Bool) :=
  let without1 := fun w => c.1 ^^^ (c.1 &&& (c.2.1 &&& w))
  let without2 := c.1 ^^^ (c.1 &&& ((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b))))
  if ka then (if kb then c.1 else without1 b)
  else if kb then without1 a else without2

theorem takePacked_ok {α} (c : α → Cov) (a b : α → Bits) (xs : List α) (ka kb : Bool) :
    takePacked (packedCov c xs) (combineLanes a xs) (combineLanes b xs) ka kb =
    combineLanes (fun x => restCov (c x) (a x) (b x) ka kb) xs := by
  cases ka <;> cases kb <;>
    simp only [takePacked,packedCov,lanes_and,lanes_or,lanes_xor,xor_meet,restCov,takeOne,takeTwo,
      Bool.false_eq_true,ite_false,ite_true]

def contextWire (c : NodeContext) (i : Nat) := c.2.2.1.getD i defaultDecor
def checkAt (c : NodeContext) (i j op : Nat) (ka kb : Bool) :=
  let a := contextWire c i
  let b := contextWire c j
  evalMove c op a b (dbin op a b) ka kb
def combField (c : NodeContext) (d ka kb : Bool) (op i j : Nat) :=
  let a := contextWire c i
  let b := contextWire c j
  restCov c.2.2.2.1.1 (column d a.2) (column d b.2) ka kb |||
    column d (dbin op a b).2

def onMarks {α : Type} (f : α → Bool) (mask : Nat) : List α → Bool
  | [] => true
  | x::xs => if mask=0 then true else
    ((mask &&& 1 == 0) || f x) && onMarks f (mask >>> 153) xs
theorem marked_ok {α} (f : α → Bool) (mask : Nat) (xs : List α) (i : Nat) (hi : i<xs.length)
    (bitOn : mask.testBit (153*i)=true) (ok : onMarks f mask xs=true) : f xs[i]=true := by
  induction xs generalizing mask i with
  | nil => simp at hi
  | cons x xs ih =>
    have ne : mask≠0 := by intro e; simp [e] at bitOn
    simp only [onMarks,ne,ite_false,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    cases i with
    | zero =>
      have nonzero : mask &&& 1 ≠ 0 := by
        intro he
        have at0 := congrArg (fun n : Nat => n.testBit 0) he
        simp only [Nat.testBit_and] at at0
        change mask.testBit 0=true at bitOn
        simp [bitOn] at at0
      exact ok.1.resolve_left nonzero
    | succ i =>
      apply ih (mask:=mask >>> 153) (i:=i) (by simpa using hi) _ ok.2
      simpa only [Nat.testBit_shiftRight,Nat.mul_succ,Nat.add_comm] using bitOn

abbrev Batch := Nat × Nat × Nat × List PackedSig × PackedCov
def makeBatch (k n : Nat) (xs : List NodeContext) : Batch :=
  (k,n,units xs.length,(List.range n).map (fun i => packedSig (fun c => (contextWire c i).2) xs),
    packedCov (fun c => c.2.2.2.1.1) xs)
def laneWire (b : Batch) (i : Nat) := b.2.2.2.1.getD i (0,0)
theorem laneWire_at (k n) (xs) {i : Nat} (h : i<n) :
    laneWire (makeBatch k n xs) i = packedSig (fun c => (contextWire c i).2) xs := by
  simp [laneWire,makeBatch,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,h]

theorem masked_comp (d x : Sig) : masked d (neg x) = d ^^^ masked d x := by
  apply bit_ext
  intro r
  simp only [masked,neg,bit,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_xor,r.isLt,decide_true,Bool.true_and]
  cases d.getLsbD r.val <;> cases x.getLsbD r.val <;> rfl
def constantLoss (p : Decor → Bool) (a : Decor) (keep : Bool) :=
  if keep then 0 else (p a).toNat
theorem lossBound (p : Decor → Bool) (ws : List Decor) (a : Decor) (keep : Bool) :
    ws.countP p ≤ (delOne ws a keep).countP p + constantLoss p a keep := by
  cases keep
  · simp only [delOne,Bool.false_eq_true,ite_false,constantLoss,List.countP_erase]
    split
    next h => simp [h.2]; omega
    next => omega
  · simp [delOne,constantLoss]

theorem keptCount (p : Decor → Bool) (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    ws.countP p - constantLoss p a ka - constantLoss p b kb ≤
    (delTwo ws a b ka kb).countP p := by
  have h1 := lossBound p ws a ka
  have h2 := lossBound p (delOne ws a ka) b kb
  simp only [delTwo]
  omega

noncomputable def force {β : Type} (n : Nat) (f : Nat → β) : β := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
theorem force_eq {β : Type} (n : Nat) (f : Nat → β) : force n f = f n := by cases n <;> rfl
noncomputable def forceMap {α β : Type} (f : α → Nat) (l : List α) : (List Nat → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => force (f a) fun x => ih fun xs => k (x::xs)) l
theorem forceMap_eq {α β : Type} (f : α → Nat) (l : List α) (k : List Nat → β) : forceMap f l k = k (l.map f) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change force (f a) (fun x => forceMap f l fun xs => k (x::xs)) = _
    rw [force_eq,ih]
    rfl
def nmask (d : Nat) (a : Sig) : Nat := Nat.land a.toNat d
noncomputable def anyEq (m : Nat) (l : List Nat) : Bool := List.rec false (fun v _ ih => or (Nat.beq m v) ih) l
def nconst (d m : Nat) : Bool := or (Nat.beq m 0) (Nat.beq m d)
noncomputable def navail (u : Bool) (d : Nat) (pm : List Nat) (m : Nat) : Bool :=
  or (or (nconst d m) (anyEq m pm)) (and u (anyEq (Nat.xor d m) pm))
theorem nmask_eq (d a : Sig) : nmask d.toNat a = (masked d a).toNat := (BitVec.toNat_and _ _).symm
theorem beq_toNat (a b : Sig) : Nat.beq a.toNat b.toNat = (a==b) := by
  rw [Bool.eq_iff_iff,Nat.beq_eq,beq_iff_eq]
  exact BitVec.toNat_inj
theorem nconst_eq (d a : Sig) : nconst d.toNat (nmask d.toNat a) = isMaskedConstant d a := by
  rw [nmask_eq]
  have e : Nat.beq (masked d a).toNat 0 = (masked d a == zero) := by
    have z0 : zero.toNat=0 := by simp [zero]
    rw [←beq_toNat,z0]
  rw [nconst,e,beq_toNat]
  rfl
theorem anyEq_eq (x d : Sig) (pool : List Sig) : anyEq x.toNat (pool.map (nmask d.toNat)) = (pool.map (masked d)).any (fun v => v==x) := by
  induction pool with
  | nil => rfl
  | cons a l ih =>
    change or (Nat.beq x.toNat (nmask d.toNat a)) (anyEq x.toNat (l.map (nmask d.toNat))) = _
    rw [ih,nmask_eq,beq_toNat,List.map_cons,List.any_cons,Bool.beq_comm]
theorem navail_eq (u : Bool) (d a : Sig) (pool : List Sig) :
    navail u d.toNat (pool.map (nmask d.toNat)) (nmask d.toNat a) = availableB u d pool a := by
  have x : Nat.xor d.toNat (masked d a).toNat = (masked d (neg a)).toNat := by
    rw [masked_comp]
    exact (BitVec.toNat_xor _ _).symm
  rw [navail,nconst_eq,nmask_eq,x,anyEq_eq,anyEq_eq]
  simp only [availableB,isMaskedConstant]
def unav (u : Bool) (p : BoundPool) (w : Decor) : Nat := cond (availableB u p.domain p.wires w.1) 0 1
def slowCost (u : Bool) (p : BoundPool) (ws : List Decor) (k : Nat) (a b : Decor) (op : Nat) (ka kb : Bool) : Bool :=
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let cm := ws.countP const - constantLoss const a ka - constantLoss const b kb + (isMaskedConstant p.domain z).toNat
  (((ws.map (unav u p)).sum == cond ka 0 (unav u p a) + cond kb 0 (unav u p b)) &&
    decide (k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+cm)) &&
    (availableB u p.domain p.wires z || (availableB u p.domain p.wires a.1 && availableB u p.domain p.wires b.1))
def zN (op x y : Nat) : Nat := cond (Nat.beq op 0) (Nat.land x y) (cond (Nat.beq op 1) (Nat.lor x y)
  (cond (Nat.beq op 2) (Nat.xor x (Nat.land x y)) (Nat.xor y (Nat.land x y))))
theorem zN_eq (op : Nat) (d a b : Sig) : zN op (nmask d.toNat a) (nmask d.toNat b) = nmask d.toNat (bin op a b) := by
  have tn (x y : Sig) : Nat.land x.toNat y.toNat = (x &&& y).toNat := (BitVec.toNat_and x y).symm
  have tx (x y : Sig) : Nat.xor x.toNat y.toNat = (x ^^^ y).toNat := (BitVec.toNat_xor x y).symm
  have tor (x y : Sig) : Nat.lor x.toNat y.toNat = (x ||| y).toNat := (BitVec.toNat_or x y).symm
  simp only [nmask_eq]
  unfold zN
  by_cases h0 : op=0
  · subst h0
    change Nat.land _ _ = _
    rw [tn]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,ite_true,BitVec.getLsbD_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  by_cases h1 : op=1
  · subst h1
    change Nat.lor _ _ = _
    rw [tor]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,Nat.one_ne_zero,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_or]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e0 : Nat.beq op 0=false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
  have e1 : Nat.beq op 1=false := Bool.eq_false_iff.mpr (fun h => h1 (Nat.eq_of_beq_eq_true h))
  by_cases h2 : op=2
  · subst h2
    change Nat.xor _ (Nat.land _ _) = _
    rw [tn,tx]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e2 : Nat.beq op 2=false := Bool.eq_false_iff.mpr (fun h => h2 (Nat.eq_of_beq_eq_true h))
  rw [e0,e1,e2]
  change Nat.xor _ (Nat.land _ _) = _
  rw [tn,tx]
  congr 1
  apply bit_ext
  intro r
  simp only [masked,bin,bit,h0,h1,h2,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
  cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
def nloss (d x : Nat) (keep : Bool) : Nat := cond keep 0 (cond (nconst d x) 1 0)
theorem nloss_eq (d : Sig) (a : Decor) (keep : Bool) :
    nloss d.toNat (nmask d.toNat a.1) keep = constantLoss (fun w : Decor => isMaskedConstant d w.1) a keep := by
  rw [nloss,nconst_eq,constantLoss]
  cases keep
  · cases isMaskedConstant d a.1 <;> rfl
  · rfl
abbrev QS := Nat × Nat × Nat × Nat × Nat × List Nat × List Nat × Bool
noncomputable def quickSpec (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) : QS :=
  let d := p.domain.toNat
  let ms := ws.map (fun w : Decor => nmask d w.1)
  (d,ms.countP (nconst d),p.bound,Nat.add k p.paid,(ms.map fun m => cond (navail u d (p.wires.map (nmask d)) m) 0 1).sum,ms,p.wires.map (nmask d),u)
noncomputable def forceBool {β : Type} (b : Bool) (f : Bool → β) : β := Bool.rec (f false) (f true) b
noncomputable def forcePool {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) (f : QS → β) : β :=
  force p.domain.toNat fun d => forceMap (nmask d) p.wires fun pm => forceMap (fun w : Decor => nmask d w.1) ws fun ms =>
  force (ms.countP (nconst d)) fun c => force p.bound fun l => force (Nat.add k p.paid) fun t =>
  force (ms.map fun m => cond (navail u d pm m) 0 1).sum fun v => forceBool u fun u => f (d,c,l,t,v,ms,pm,u)
theorem forcePool_eq {β : Type} (u k ws p) (f : QS → β) : forcePool u k ws p f = f (quickSpec u k ws p) := by
  have e (b : Bool) (f : Bool → β) : forceBool b f = f b := by cases b <;> rfl
  simp only [forcePool,force_eq,forceMap_eq,e]
  rfl
noncomputable def forcePools {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (ps : List BoundPool) : (List QS → β) → β :=
  List.rec (fun f => f []) (fun p _ ih f => forcePool u k ws p fun q => ih fun qs => f (q::qs)) ps
theorem forcePools_eq {β : Type} (u k ws ps) (f : List QS → β) : forcePools u k ws ps f = f (ps.map (quickSpec u k ws)) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    change forcePool u k ws p (fun q => forcePools u k ws ps fun qs => f (q::qs)) = _
    rw [forcePool_eq,ih]
    rfl
def kwN (v : Nat) : Nat :=
  let n := v % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
abbrev Lane := NodeContext × Nat × Nat × List QS × List Nat × Nat
noncomputable def laneOf (c : NodeContext) : Lane :=
  let ws := c.2.2.1.map (fun w : Decor => w.1.toNat)
  (c,c.2.2.1.length,cond c.2.2.2.1.2 4 2,c.2.2.2.2.1.map (quickSpec c.2.2.2.1.2 (c.1-1) c.2.2.1),ws,(ws.map kwN).sum)
noncomputable def forceLanes {β : Type} (cs : List NodeContext) : (List Lane → β) → β :=
  List.rec (fun f => f []) (fun c _ ih f => force c.2.2.1.length fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
    forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
    forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => ih fun ys => f ((c,n,l,qs,ws,t)::ys)) cs
theorem forceLanes_eq {β : Type} (cs) (f : List Lane → β) : forceLanes cs f = f (cs.map laneOf) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    change force c.2.2.1.length (fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
      forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
      forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => forceLanes cs fun ys => f ((c,n,l,qs,ws,t)::ys)) = _
    rw [force_eq,force_eq,forceMap_eq,force_eq,forcePools_eq,ih]
    rfl
noncomputable def fastCost (s : QS) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (s.2.2.2.2.2.1.getD i 0) fun x => force (s.2.2.2.2.2.1.getD j 0) fun y =>
  let av := navail s.2.2.2.2.2.2.2 s.1 s.2.2.2.2.2.2.1
  let hi := Nat.add s.2.2.1 (Nat.sub (Nat.sub s.2.1 (nloss s.1 x ka)) (nloss s.1 y kb))
  let lo := s.2.2.2.1
  and (Nat.beq s.2.2.2.2.1 (Nat.add (cond ka 0 (cond (av x) 0 1)) (cond kb 0 (cond (av y) 0 1))))
  (cond (Nat.ble (Nat.succ lo) hi)
    (force (zN op x y) fun z => or (av z) (and (Nat.ble (Nat.add lo 2) hi) (and (av x) (av y))))
    (cond (Nat.ble lo hi) (nconst s.1 (zN op x y)) false))
theorem spec_get {d : Nat} (ws : List Decor) (i : Nat) (hd : nmask d zero=0) :
    (ws.map (fun w : Decor => nmask d w.1)).getD i 0 = nmask d (ws.getD i defaultDecor).1 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none => exact hd.symm
  | some v => rfl
theorem fast_slow {u k p ws i j op ka kb} (h : fastCost (quickSpec u k ws p) i j op ka kb=true) :
    slowCost u p ws k (ws.getD i defaultDecor) (ws.getD j defaultDecor) op ka kb=true := by
  have z0 : nmask p.domain.toNat zero=0 := by
    have : zero.toNat=0 := by simp [zero]
    simp [nmask,this]
  have su : (((ws.map (fun w : Decor => nmask p.domain.toNat w.1)).map fun m => cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) m) 0 1).sum) =
      (ws.map (unav u p)).sum := by
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro w _
    change cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) (nmask p.domain.toNat w.1)) 0 1 = _
    rw [navail_eq]
    rfl
  simp only [fastCost,quickSpec,force_eq,spec_get _ _ z0,su,List.countP_map,Function.comp_def,nconst_eq] at h
  generalize ws.getD i defaultDecor=a at h ⊢
  generalize ws.getD j defaultDecor=b at h ⊢
  replace h : and (Nat.beq (ws.map (unav u p)).sum (Nat.add (cond ka 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) 0 1)) (cond kb 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)) 0 1))))
   (cond (Nat.ble (Nat.succ (Nat.add k p.paid)) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb))))
    (or ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) (and (Nat.ble (Nat.add (Nat.add k p.paid) 2) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (and ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)))))
    (cond (Nat.ble (Nat.add k p.paid) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (nconst p.domain.toNat (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) false)) = true := h
  rw [zN_eq,nconst_eq,navail_eq,navail_eq,navail_eq,nloss_eq,nloss_eq] at h
  have ca : isMaskedConstant p.domain (bin op a.1 b.1)=true → availableB u p.domain p.wires (bin op a.1 b.1)=true := by
    intro zc
    simp only [availableB,isMaskedConstant,Bool.or_eq_true] at zc ⊢
    exact Or.inl (Or.inl zc)
  simp only [Nat.add_eq,Nat.sub_eq,Nat.succ_eq_add_one,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨hu,h⟩ := h
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨hu,?_⟩,?_⟩
  all_goals
    generalize ws.countP (fun w => isMaskedConstant p.domain w.1) - constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) a ka -
      constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) b kb = c at h ⊢
    generalize isMaskedConstant p.domain (bin op a.1 b.1)=r at h ca ⊢
    generalize availableB u p.domain p.wires (bin op a.1 b.1)=q at h ca ⊢
    cases h1 : Nat.ble (k+p.paid+1) (p.bound+c)
    · rw [h1] at h
      cases h2 : Nat.ble (k+p.paid) (p.bound+c)
      · simp [h2] at h
      · have := Nat.ble_eq.mp h2
        simp only [h2,cond_true,cond_false] at h
        subst h
        rw [ca rfl]
        simp <;> omega
    · rw [h1] at h
      have l1 := Nat.ble_eq.mp h1
      simp only [cond_true,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at h
      rcases h with rfl | ⟨l2,ha,hb⟩
      · simp <;> omega
      · first
        | (have : (!q).toNat ≤ 1 := Bool.toNat_le _
           omega)
        | simp [ha,hb]

theorem anyEq_iff (m : Nat) (l : List Nat) : anyEq m l=true ↔ m ∈ l := by
  induction l with
  | nil => simp [anyEq]
  | cons a l ih =>
    change or (Nat.beq m a) (anyEq m l)=true ↔ _
    rw [Bool.or_eq_true,ih,Nat.beq_eq,List.mem_cons]
noncomputable def linkAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (l.2.2.2.2.1.getD i 0) fun x => force (l.2.2.2.2.1.getD j 0) fun y => force (zN op x y) fun z =>
  Option.rec false (fun ys => forceMap (fun v => v) ys fun ys =>
    and (anyEq z ys) (and (l.2.2.2.2.1.all fun v => or (and (not ka) (Nat.beq v x)) (or (and (not kb) (Nat.beq v y)) (anyEq v ys)))
      (ys.all fun v => or (Nat.beq v z) (and (and (or ka (not (Nat.beq v x))) (or kb (not (Nat.beq v y)))) (anyEq v l.2.2.2.2.1)))))
    (fl (Nat.add (kwN z) (Nat.sub (Nat.sub l.2.2.2.2.2 (cond ka 0 (kwN x))) (cond kb 0 (kwN y)))))
theorem keySet_sum (xs : List Sig) : keySet xs = (xs.map keyWord).sum := by
  have go (a : Nat) : xs.foldl (fun v x => v+keyWord x) a = a+(xs.map keyWord).sum := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]
  exact (go 0).trans (Nat.zero_add _)
theorem delTwo_sum (f : Decor → Nat) {ws : List Decor} {a b : Decor} (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) (ka kb : Bool) :
    ((delTwo ws a b ka kb).map f).sum = (ws.map f).sum - (cond ka 0 (f a)) - (cond kb 0 (f b)) := by
  have er {l : List Decor} {x : Decor} (hx : x ∈ l) : (l.map f).sum = f x + ((l.erase x).map f).sum := by
    have := ((List.perm_cons_erase hx).map f).sum_eq
    rwa [List.map_cons,List.sum_cons] at this
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  have e1 := er ha
  have e2 := er hb
  have e3 := er hm
  cases ka <;> cases kb <;> simp only [delTwo,delOne,Bool.false_eq_true,ite_true,ite_false,cond_true,cond_false] <;> omega
theorem fastCost_good {u p k ws a b op ka kb} (ha : a∈ws) (hb : b∈ws) (ne : a≠b) (al : allowedB u op=true)
    (h : slowCost u p ws k a b op ka kb=true) :
    scalarPoolCut u p k ((delTwo ws a b ka kb).map Prod.fst) (movedChoice op a b)=true := by
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let rest := delTwo ws a b ka kb
  have ck := keptCount const ws a b ka kb
  change ws.countP const - constantLoss const a ka - constantLoss const b kb ≤ rest.countP const at ck
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨hu,hc⟩,hz⟩ := h
  have sum := delTwo_sum (unav u p) ha hb ne ka kb
  rw [hu] at sum
  have zs : ((delTwo ws a b ka kb).map (unav u p)).sum=0 := by omega
  have hs : (rest.map Prod.fst).all (availableB u p.domain p.wires)=true := by
    apply List.all_eq_true.mpr
    intro _ hm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    have v := List.sum_eq_zero_iff.mp zs _ (List.mem_map_of_mem hw)
    cases e : availableB u p.domain p.wires w.1
    · simp [unav,e] at v
    · rfl
  have opOK : (!(!availableB u p.domain p.wires z) || choiceOK u p.domain p.wires (movedChoice op a b))=true := by
    simp only [Bool.or_eq_true,Bool.and_eq_true] at hz
    rcases hz with hz | ⟨x,y⟩
    · simp [z,hz]
    · simp [choiceOK,movedChoice,x,y,al]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+(ws.countP const - constantLoss const a ka -
        constantLoss const b kb+(isMaskedConstant p.domain z).toNat) at hc
  dsimp only [rest] at hs
  have ez : choiceVal (movedChoice op a b)=z := rfl
  simp only [scalarPoolCut,ez,hs,opOK,Bool.and_true,decide_eq_true_eq,List.countP_cons,
      List.countP_map,Function.comp_def]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat <
      p.bound+(rest.countP const + if isMaskedConstant p.domain z then 1 else 0)
  cases hc' : isMaskedConstant p.domain z <;> simp [hc'] at hc ⊢ <;> omega

theorem zN_full (op : Nat) (a b : Sig) : zN op a.toNat b.toNat = (bin op a b).toNat := by
  have e (v : Sig) : nmask one.toNat v = v.toNat := by
    rw [nmask_eq]
    congr 1
    exact BitVec.and_allOnes
  have := zN_eq op one a b
  rwa [e,e,e] at this
theorem getW (ws : List Decor) (i : Nat) :
    (ws.map (fun w : Decor => w.1.toNat)).getD i 0 = (ws.getD i defaultDecor).1.toNat := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none =>
    have z0 : zero.toNat=0 := by simp [zero]
    exact z0.symm
  | some v => rfl
theorem wire_ne {c : NodeContext} {i j} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) : (contextWire c i).1 ≠ (contextWire c j).1 := by
  have gi : contextWire c i = c.2.2.1[i] := by simp [contextWire,List.getD_eq_getElem?_getD,hi]
  have gj : contextWire c j = c.2.2.1[j] := by simp [contextWire,List.getD_eq_getElem?_getD,hj]
  rw [gi,gj]
  intro e
  apply hij
  apply (List.Nodup.getElem_inj_iff nd (hi:=by simpa using hi) (hj:=by simpa using hj)).mp
  simpa using e
theorem link_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) (h : linkAt fl (laneOf c) i j op ka kb=true) :
    (c.2.2.2.2.2 (keySet (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))).any (sameWords
      (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))=true := by
  have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
    simp [contextWire,List.getD_eq_getElem?_getD,ht]
  have hne := wire_ne nd hi hj hij
  have ha := mem i hi
  have hb := mem j hj
  have hab : contextWire c i ≠ contextWire c j := fun e => hne (congrArg Prod.fst e)
  have kv (v : Sig) := kept_value nd ha hb ka kb v
  have sum := delTwo_sum (fun w : Decor => keyWord w.1) ha hb hab ka kb
  have wi : contextWire c i = c.2.2.1.getD i defaultDecor := rfl
  have wj : contextWire c j = c.2.2.1.getD j defaultDecor := rfl
  simp only [linkAt,laneOf,force_eq,getW,←wi,←wj,zN_full] at h
  generalize contextWire c i=a at *
  generalize contextWire c j=b at *
  change Option.rec false _ (fl (keyWord (bin op a.1 b.1)+(((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum -
    (cond ka 0 (keyWord a.1)) - (cond kb 0 (keyWord b.1)))))=true at h
  have tot : ((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum = (c.2.2.1.map (fun w : Decor => keyWord w.1)).sum := by
    rw [List.map_map]
    rfl
  rw [tot,←sum] at h
  have tag : keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst) =
      keyWord (bin op a.1 b.1)+((delTwo c.2.2.1 a b ka kb).map (fun w : Decor => keyWord w.1)).sum := by
    rw [keySet_sum,List.map_cons,List.sum_cons,List.map_map]
    rfl
  rw [←tag] at h
  generalize keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst)=t at h ⊢
  cases hf : fl t with
  | none => simp [hf] at h
  | some ys =>
    obtain ⟨xs,hx,rfl⟩ := hfl t ys hf
    rw [hf] at h
    simp only [forceMap_eq,List.map_id',Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,anyEq_iff,Nat.beq_eq,Bool.not_eq_true'] at h
    obtain ⟨h1,h2,h3⟩ := h
    have back {v : Sig} (hv : v.toNat ∈ xs.map BitVec.toNat) : v ∈ xs := by
      obtain ⟨w,hw,e⟩ := List.mem_map.mp hv
      exact BitVec.toNat_inj.mp e ▸ hw
    apply List.any_eq_true.mpr
    refine ⟨xs,hx,?_⟩
    simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq]
    constructor
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact back h1
      · obtain ⟨hw,va,vb⟩ := (kv v).mp hv
        obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hw
        rcases h2 _ (List.mem_map_of_mem hm) with ⟨x,y⟩ | ⟨x,y⟩ | x
        · rcases va with va | va
          · exact absurd (BitVec.toNat_inj.mp y) va
          · simp [va] at x
        · rcases vb with vb | vb
          · exact absurd (BitVec.toNat_inj.mp y) vb
          · simp [vb] at x
        · exact back x
    · intro v hv
      rcases h3 _ (List.mem_map_of_mem hv) with x | ⟨⟨x,y⟩,m⟩
      · exact List.mem_cons.mpr (Or.inl (BitVec.toNat_inj.mp x))
      · refine List.mem_cons_of_mem _ ((kv v).mpr ⟨?_,?_,?_⟩)
        · obtain ⟨w,hw,e⟩ := List.mem_map.mp m
          exact BitVec.toNat_inj.mp e ▸ List.mem_map_of_mem hw
        · rcases x with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
        · rcases y with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
noncomputable def fallbackAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  or (and (and (Nat.ble (Nat.succ i) l.2.1) (and (Nat.ble (Nat.succ j) l.2.1) (and (Nat.ble (Nat.succ op) l.2.2.1) (not (Nat.beq i j)))))
    (or (l.2.2.2.1.any fun s => fastCost s i j op ka kb) (linkAt fl l i j op ka kb))) (checkAt l.1 i j op ka kb)
theorem fallback_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (h : fallbackAt fl (laneOf c) i j op ka kb=true) :
    checkAt c i j op ka kb=true := by
  simp only [fallbackAt,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨⟨hi,hj,ho,hn⟩,h | h⟩ | h
  · have hi := Nat.ble_eq.mp hi
    have hj := Nat.ble_eq.mp hj
    have ho := Nat.ble_eq.mp ho
    change Nat.succ i ≤ c.2.2.1.length at hi
    change Nat.succ j ≤ c.2.2.1.length at hj
    change Nat.succ op ≤ cond c.2.2.2.1.2 4 2 at ho
    have al : allowedB c.2.2.2.1.2 op=true := by
      cases hu : c.2.2.2.1.2 <;> simp [hu] at ho <;> simp [allowedB] <;> omega
    have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
      simp [contextWire,List.getD_eq_getElem?_getD,ht]
    obtain ⟨_,hm,ok⟩ := List.any_eq_true.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    have hne := wire_ne nd hi hj (fun e => by simp [e] at hn)
    have closed := fastCost_good (mem i hi) (mem j hj) (fun e => hne (congrArg Prod.fst e)) al (fast_slow ok)
    have cut : c.2.2.2.2.1.any (fun p => scalarPoolCut c.2.2.2.1.2 p (c.1-1)
        ((delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst)
        (movedChoice op (contextWire c i) (contextWire c j)))=true :=
      List.any_eq_true.mpr ⟨p,hp,closed⟩
    simp only [checkAt,evalMove,closeChild,cut,Bool.or_true]
    repeat' split
    all_goals rfl
  · have cut := link_sound nd hfl (Nat.ble_eq.mp hi) (Nat.ble_eq.mp hj) (fun e => by simp [e] at hn) h
    simp only [checkAt,evalMove,closeChild,cut,Bool.true_or]
    repeat' split
    all_goals rfl
  · exact h
def swapIdx (v t : Nat) : Nat := cond (Nat.beq t (v &&& 15)) (v >>> 4) (cond (Nat.beq t (v >>> 4)) (v &&& 15) t)
def validSwap (v : Nat) : Bool := and (Nat.ble ((v &&& 15)+1) (v >>> 4)) (Nat.ble ((v >>> 4)+1) 9)
set_option maxRecDepth 8192 in
theorem swap_table : ∀ v : Fin 144, validSwap v.val=true → ∀ t : Fin 9, swapIdx v.val t.val<9 ∧
    wordMove (swapRows v.val) (inputs.getD t.val zero) = inputs.getD (swapIdx v.val t.val) zero := by decide +kernel
theorem swap_input {v t : Nat} (hv : validSwap v=true) (ht : t<9) : swapIdx v t<9 ∧
    wordMove (swapRows v) (inputs.getD t zero) = inputs.getD (swapIdx v t) zero := by
  have lt : v<144 := by
    simp only [validSwap,Bool.and_eq_true,Nat.ble_eq,Nat.shiftRight_eq_div_pow] at hv
    omega
  exact swap_table ⟨v,lt⟩ hv ⟨t,ht⟩
def idxOf (perm : List Nat) (t : Nat) : Nat := perm.foldl (fun t v => swapIdx v t) t
theorem idx_move {perm : List Nat} (ok : perm.all validSwap=true) {t : Nat} (ht : t<9) :
    movedWord (perm.map swapRows).reverse (inputs.getD t zero) = inputs.getD (idxOf perm t) zero := by
  rw [movedWord,List.foldr_reverse,List.foldl_map]
  induction perm generalizing t with
  | nil => rfl
  | cons v perm ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨lt,e⟩ := swap_input ok.1 ht
    rw [List.foldl_cons,e,ih ok.2 lt]
    rfl
noncomputable def decodeN : Nat → Nat → List Nat → List Nat
  | 0,_,ws => ws
  | n+1,bits,ws => force (zN ((bits >>> 8) &&& 3) (ws.getD (bits &&& 15) 0) (ws.getD ((bits >>> 4) &&& 15) 0))
      fun z => decodeN n (bits >>> 10) (ws++[z])
theorem decodeN_eq (F : Sig → Nat) (F0 : F zero=0) (Fb : ∀ op a b, F (bin op a b)=zN op (F a) (F b))
    (n bits : Nat) (ds : List Decor) :
    (decodeBank n bits ds).map (fun w => F w.1) = decodeN n bits (ds.map fun w => F w.1) := by
  have gd (ds : List Decor) (i : Nat) : (ds.map fun w => F w.1).getD i 0 = F (ds.getD i defaultDecor).1 := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases ds[i]? with
    | none => exact F0.symm
    | some v => rfl
  induction n generalizing bits ds with
  | zero => rfl
  | succ n ih =>
    rw [decodeN,force_eq,decodeBank,ih,gd,gd,←Fb,List.map_append]
    rfl
theorem selectLive_map {α β : Type} (f : α → β) (bits : Nat) (ws : List α) :
    (selectLive bits ws).map f = selectLive bits (ws.map f) := by
  induction ws generalizing bits with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,selectLive,selectLive]
    split
    · rw [List.map_cons,ih]
    · exact ih _
noncomputable def fastState (g : Forest) (k i : Nat) (perm : List Nat) : List Nat :=
  let raw := (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*depth
  force (forestRecord (g.levels k) (selected g.mask).length i) fun rec =>
  selectLive (rec >>> len) (decodeN depth (rec &&& ((1 <<< len)-1)) raw)
theorem fastState_eq (g : Forest) (k i : Nat) {perm : List Nat} (ok : perm.all validSwap=true) :
    fastState g k i perm = ((stateSet g k i).map (movedWord (perm.map swapRows).reverse)).map BitVec.toNat := by
  let ms := (perm.map swapRows).reverse
  let F (a : Sig) : Nat := (movedWord ms a).toNat
  have F0 : F zero=0 := by
    change (movedWord ms zero).toNat=0
    rw [moved_eq_rename,(rename_constants _).1]
    simp [zero]
  have Fb (op a b) : F (bin op a b)=zN op (F a) (F b) := by
    change (movedWord ms (bin op a b)).toNat = zN op (movedWord ms a).toNat (movedWord ms b).toNat
    rw [zN_full,moved_eq_rename,rename_bin,moved_eq_rename,moved_eq_rename]
  have raw : (wiresOf g).map (fun w => F w.1) = (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat := by
    simp only [wiresOf,rawDecor,List.map_map]
    apply List.map_congr_left
    rintro ⟨j,a⟩ hm
    obtain ⟨hj,rfl⟩ := selected_entry hm
    exact congrArg BitVec.toNat (idx_move ok hj)
  have len : (wiresOf g).length = (selected g.mask).length := by simp [wiresOf,rawDecor]
  unfold fastState stateSet readNode
  rcases g.levels k with ⟨a,depth,b,c,d,e,f,data⟩
  simp only [force_eq,storedDepth,len]
  rw [List.map_map,List.map_map,selectLive_map,←raw,←decodeN_eq F F0 Fb]
  rfl
noncomputable def linkedFast (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Nat) :=
  if pair.1 ≥ (g.levels k).1 then none else
    (g.autos[pair.2]?).bind fun perm => cond (perm.all validSwap) (some (fastState g k pair.1 perm)) none
noncomputable def flOf (g : Forest) (k : Nat) : Nat → Option (List Nat) := fun tag => (g.index k tag).bind (linkedFast g (k-1))
noncomputable def batchMove (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) (ka kb : Bool) :=
  let (k,n,r,_,cov) := b
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  if len>k then true else
    let a := laneWire b i
    let b' := laneWire b j
    let z := packedOp op a b'
    let mask := fullMarks r (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b') ka kb ||| packedColumn (!u) z)
    onMarks (fun c => fallbackAt fl c i j op ka kb) mask xs

theorem batchMove_at {fl u} (k n) (xs : List NodeContext) {i j op : Nat} {ka kb}
    (hi : i<n) (hj : j<n) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (pass : batchMove fl u (makeBatch k n xs) (xs.map laneOf) i j op ka kb=true) :
    checkAt xs[q] i j op ka kb=true := by
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  have eval : checkAt xs[q] i j op ka kb =
      if len>k then true else if combField xs[q] (!u) ka kb op i j != BitVec.allOnes 152 then true
      else if !properB (dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1 ||
        xs[q].2.2.1.any (fun v => v.1==(dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1)
      then true else closeChild u xs[q].2.2.2.2.1 xs[q].2.2.2.2.2 (k-1)
        ((delTwo xs[q].2.2.1 (contextWire xs[q] i) (contextWire xs[q] j) ka kb).map Prod.fst)
        (movedChoice op (contextWire xs[q] i) (contextWire xs[q] j)) := by
    simp only [checkAt,evalMove,budget,arity,mode,len,combField] <;> rfl
  by_cases small : len>k
  · simp [eval,small]
  · let r := units xs.length
    let a := laneWire (makeBatch k n xs) i
    let b := laneWire (makeBatch k n xs) j
    let cov := packedCov (fun c : NodeContext => c.2.2.2.1.1) xs
    change (if len>k then true else onMarks _ (fullMarks r
       (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b) ka kb |||
        packedColumn (!u) (packedOp op a b))) (xs.map laneOf)) = true at pass
    rw [if_neg small] at pass
    have ca : a = _ := laneWire_at k n xs hi
    have cb : b = _ := laneWire_at k n xs hj
    dsimp only [r,cov] at pass
    rw [ca,cb,packed_op,packed_column,packed_column,packed_column,takePacked_ok,lanes_or] at pass
    by_cases hit : combField xs[q] (!u) ka kb op i j = BitVec.allOnes 152
    · apply fallback_sound nd hfl
      have m := marked_ok _ _ _ q (by simpa using hq) (by
        rw [mark_at _ _ _ hq]
        exact beq_iff_eq.mpr hit) pass
      simpa only [List.getElem_map] using m
    · rw [eval,if_neg small,if_pos (bne_iff_ne.mpr hit)]


noncomputable def batchPair (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) :=
  let f := batchMove fl u b xs i j op
  f false false && f true false && f false true && f true true
noncomputable def batchRow (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i : Nat) (js : List Nat) :=
    js.all (fun j => (opsOf u).all (batchPair fl u b xs i j))
noncomputable def batchRows (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) : List Nat → Bool
  | [] => true
  | i::js => batchRow fl u b xs i js && batchRows fl u b xs js

theorem batchRows_at {fl u} (k n) (xs : List NodeContext) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (js : List Nat)
    (bounds : ∀ j ∈ js, j<n) (allRows : batchRows fl u (makeBatch k n xs) (xs.map laneOf) js=true) :
    testAll xs[q] (js.map (contextWire xs[q])) = true := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [batchRows,Bool.and_eq_true,batchRow,List.all_eq_true] at allRows
    simp only [List.map_cons,testAll,testRow,Bool.and_eq_true,List.all_eq_true,List.mem_map]
    have hi := bounds i List.mem_cons_self
    refine ⟨?_,ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj)) allRows.2⟩
    rintro _ ⟨j,hj,rfl⟩ op hop
    have hj' := bounds j (List.mem_cons_of_mem _ hj)
    rw [mode] at hop
    have pass := allRows.1 j hj op hop
    have check := @batchMove_at fl u k n xs i j op
    simp only [batchPair,Bool.and_eq_true] at pass
    simp only [testPair,Bool.and_eq_true]
    exact ⟨⟨⟨check hi hj' hq budget arity mode nd hfl pass.1.1.1,check hi hj' hq budget arity mode nd hfl pass.1.1.2⟩,
      check hi hj' hq budget arity mode nd hfl pass.1.2⟩,check hi hj' hq budget arity mode nd hfl pass.2⟩

noncomputable def runBatch (fl : Nat → Option (List Nat)) (u : Bool) (k n : Nat) (xs : List NodeContext) :=
    batchRows fl u (makeBatch k n xs) (xs.map laneOf) (List.range n)
theorem runBatch_at {fl u k n} {xs : List NodeContext} {q} (hq : q<xs.length)
    (hb : xs[q].1=k) (ha : xs[q].2.1=n) (hm : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (hn : xs[q].2.2.1.length=n)
    (pass : runBatch fl u k n xs=true) : testAll xs[q] xs[q].2.2.1=true := by
  have all := batchRows_at k n xs hq hb ha hm nd hfl (List.range n) (fun _ => List.mem_range.mp) pass
  have eq : (List.range n).map (contextWire xs[q]) = xs[q].2.2.1 := by
    apply List.ext_getElem
    · simp [hn]
    · intro i h1 h2
      simp [contextWire,List.getD_eq_getElem?_getD,h2]
  rwa [eq] at all

def contextOf (g : Forest) (k i : Nat) : NodeContext :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  (k,ws.length,ws,preCov g.mode ws,rules,ls)


theorem flOf_ok (g : Forest) (k i tag : Nat) (ys) (h : flOf g k tag=some ys) :
    ∃ xs ∈ (contextOf g k i).2.2.2.2.2 tag, ys=xs.map BitVec.toNat := by
  change ∃ xs ∈ ((g.index k tag).bind (linkedSet g (k-1))).toList, _
  unfold flOf at h
  cases hp : g.index k tag with
  | none => simp [hp] at h
  | some pair =>
    simp only [hp,Option.bind_some,linkedFast] at h
    simp only [Option.bind_some,linkedSet]
    split at h
    · contradiction
    next v =>
      cases ha : g.autos[pair.2]? with
      | none => simp [ha] at h
      | some perm =>
        simp only [ha,Option.bind_some] at h
        cases hv : perm.all validSwap with
        | false => simp [hv] at h
        | true =>
          simp only [hv,cond_true,Option.some.injEq] at h
          refine ⟨(stateSet g (k-1) pair.1).map (movedWord (perm.map swapRows).reverse),?_,?_⟩
          · simp [v]
          · exact h.symm.trans (fastState_eq g _ _ hv)

def prelim (T : Sig) (c : NodeContext) :=
  let ws := c.2.2.1.map Prod.fst
  decide ws.Nodup && !(ws.contains T)
theorem from_context (g : Forest) (k i : Nat) :
    nodeVerified g k i = (prelim (targetOf g) (contextOf g k i) &&
      (if k=0 then true else testAll (contextOf g k i) (contextOf g k i).2.2.1)) := rfl

theorem makeBlock {g k start n} (h : ∀ (i : Nat), start ≤ i → i < start + n → nodeVerified g k i = true) :
    block g k start n=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [block,Bool.and_eq_true]
    exact ⟨h _ (by omega) (by omega),ih (fun i le lt => h i le (by omega))⟩

def contexts (g : Forest) (k start n : Nat) :=
  ((List.range n).map (start+·)).map (contextOf g k)
def header (g : Forest) (k start n ar : Nat) :=
  (contexts g k start n).all (fun c => c.2.1==ar && prelim (targetOf g) c)
noncomputable def rowCut (g : Forest) (k start n ar lo len : Nat) :=
  let xs := contexts g k start n
  let b := makeBatch k ar xs
  forceLanes xs fun ys => (List.range len).all (fun d =>
    let i := lo+d
    batchRow (flOf g k) g.mode b ys i (List.range' (i+1) (ar-(i+1))))
theorem rowCut_at {g k start n ar lo len} (h : rowCut g k start n ar lo len=true)
    (i : Nat) (l : lo ≤ i) (r : i < lo+len) :
    batchRow (flOf g k) g.mode (makeBatch k ar (contexts g k start n)) ((contexts g k start n).map laneOf)
      i (List.range' (i+1) (ar-(i+1)))=true := by
  simp only [rowCut,forceLanes_eq] at h
  have ha := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le l] using ha

theorem rowCut_merge {g k start n ar lo a b}
    (h : rowCut g k start n ar lo a=true) (t : rowCut g k start n ar (lo+a) b=true) :
    rowCut g k start n ar lo (a+b)=true := by
  simp only [rowCut,forceLanes_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have jlt := List.mem_range.mp hj
  by_cases first : j<a
  · exact rowCut_at h (lo+j) (by omega) (by omega)
  · exact rowCut_at t (lo+j) (by omega) (by omega)

theorem cutsRun {g k start n ar} (h : rowCut g k start n ar 0 ar=true) :
    runBatch (flOf g k) g.mode k ar (contexts g k start n)=true := by
  let xs := contexts g k start n
  have go (lo num : Nat) (eq : lo+num=ar) :
      batchRows (flOf g k) g.mode (makeBatch k ar xs) (xs.map laneOf) (List.range' lo num)=true := by
    induction num generalizing lo with
    | zero => rfl
    | succ num ih =>
      simp only [List.range'_succ,batchRows,Bool.and_eq_true]
      refine ⟨?_,ih (lo+1) (by omega)⟩
      have ok := rowCut_at h lo (by omega) (by omega)
      simpa only [show ar-(lo+1)=num by omega] using ok
  unfold runBatch
  rw [List.range_eq_range']
  exact go 0 ar (by omega)

theorem cutsBlock {g k start n ar} (hd : header g k start n ar=true)
    (h : rowCut g k start n ar 0 ar=true) : block g k start n=true := by
  apply makeBlock
  intro i lo hi
  let xs := contexts g k start n
  have hm : contextOf g k i ∈ xs := by
    apply List.mem_map.mpr
    exact ⟨i,List.mem_map.mpr ⟨i-start,List.mem_range.mpr (by omega),by omega⟩,rfl⟩
  obtain ⟨q,hq,e⟩ := List.getElem_of_mem hm
  have one := List.all_eq_true.mp hd _ hm
  simp only [Bool.and_eq_true,beq_iff_eq] at one
  have hb : xs[q].1=k := by rw [e]; rfl
  have ha : xs[q].2.1=ar := e ▸ one.1
  have nd : (xs[q].2.2.1.map Prod.fst).Nodup := by
    have p := one.2
    simp only [prelim,Bool.and_eq_true,decide_eq_true_eq] at p
    rw [e]
    exact p.1
  have hfl : ∀ tag ys, flOf g k tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat := by
    rw [e]
    exact fun tag ys h => flOf_ok g k i tag ys h
  have hm : xs[q].2.2.2.1.2=g.mode := by rw [e]; rfl
  have hn : xs[q].2.2.1.length=ar := by rw [e]; exact one.1
  rw [from_context,Bool.and_eq_true]
  refine ⟨one.2,?_⟩
  split
  · rfl
  · exact e ▸ runBatch_at hq hb ha hm nd hfl hn (cutsRun h)

def boxes (g : Forest) (k start n ar lo num : Nat) : Nat → Prop
  | 0 => rowCut g k start n ar lo num=true
  | d+1 => boxes g k start n ar lo (num/2) d ∧ boxes g k start n ar (lo+num/2) (num-num/2) d
theorem boxesCut {g k start n ar lo num d} (h : boxes g k start n ar lo num d) :
    rowCut g k start n ar lo num=true := by
  induction d generalizing lo num with
  | zero => exact h
  | succ d ih =>
    have v := rowCut_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self num 2)] using v

def cells (g : Forest) (k start n ar rows : Nat) : Nat → Prop
  | 0 => header g k start n ar=true ∧ boxes g k start n ar 0 ar rows
  | d+1 => cells g k start (n/2) ar rows d ∧ cells g k (start+n/2) (n-n/2) ar rows d
theorem cellsBlock {g k start n ar rows d} (h : cells g k start n ar rows d) :
    block g k start n=true := by
  induction d generalizing start n with
  | zero => exact cutsBlock h.1 (boxesCut h.2)
  | succ d ih =>
    have v := block_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self n 2)] using v

def listPieces {α} (f : α → Bool) (xs : List α) : Nat → Prop
  | 0 => xs.all f=true
  | d+1 => listPieces f (xs.take (xs.length/2)) d ∧ listPieces f (xs.drop (xs.length/2)) d
theorem pieces_all {α f xs d} (h : @listPieces α f xs d) : xs.all f=true := by
  induction d generalizing xs with
  | zero => exact h
  | succ d ih =>
    have ap : ((xs.take (xs.length/2)) ++ (xs.drop (xs.length/2))).all f=true := by
      simp only [List.all_append,ih h.1,ih h.2,Bool.and_self]
    simpa only [List.take_append_drop] using ap
theorem slice_self {u} {raw : List Sig} {T : Sig} {L : Nat} (pT : proper T) (h : Lower u raw T L) :
    Slice u raw T one L := by
  refine ⟨id,raw,fun r => bit_one r,fun a ha => ?_,observe_proper pT,h⟩
  exact Or.inl (List.mem_map_of_mem ha)

theorem plainA {u} {m q cap : Nat} {prior : Nat → Nat} (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (e : (graphGoal q == graphGoal m && (varsX q == vars m) && (prior q == cap+1) && properB (graphGoal m) &&
      decide (vars m).Nodup && poolCut u one (cap+1) cap 0 (vars m) (vars m)) = true) :
    Impossible u (graphGoal m) cap (vars m).toFinset := by
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩ := e
  have h := low q
  rw [e1,e2,e3] at h
  exact poolCut_sound (slice_self (proper_of _ e4) h) [] rfl e5 e6

theorem cut_root {u} {m cap : Nat} {prior : Nat → Nat} {ws : List Sig}
    (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q)) (ci : ColumnInfo)
    (ok : colCheck m ci prior = true)
    (cut : (decide ws.Nodup && poolCut u (subcube ci.1 ci.2.1) ci.2.2.2.2 cap 0 (varsX (rawMask m ci)) ws)=true) :
    Impossible u (graphGoal m) cap ws.toFinset := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cut
  exact poolCut_sound (col_sound ci prior low ok) [] rfl cut.1 cut.2

theorem index_root {u} {g : Forest} {m cap i : Nat} {prior : Nat → Nat} {ws : List Sig}
    (hm : g.mask=m) (hu : g.mode=u) (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : checkedTables g cap)
    (idx : indexedRoot g cap i ws = true) : Impossible u (graphGoal m) cap ws.toFinset := by
  subst hm
  subst hu
  exact root_index low geom blocks (Nat.le_refl _) idx

def essOK (m hints : Nat) : Bool :=
  let xs := graphPairs m hints
  properB (graphGoal m) && checkEssential (graphGoal m) (vars m) xs && (xs.map Prod.fst == vars m)
theorem plain_low {u} {m hints cap : Nat} (ok : essOK m hints = true)
    (a : Impossible u (graphGoal m) cap (vars m).toFinset) : Lower u (vars m) (graphGoal m) (cap+1) := by
  simp only [essOK,Bool.and_eq_true,beq_iff_eq] at ok
  apply lower_impossible (proper_of _ ok.1.1) (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 _ a
  intro v hv
  apply essential_ok ok.1.2 v
  rw [ok.2]
  exact List.mem_toFinset.mpr hv



def target (x : Fin 6 → Bool) : Bool := Nat.testBit (4276677320 * 2 ^ 32 + 3940608128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
theorem noNotReuse {gates : List Gate} (fit : ∀ g ∈ gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (h : ∀ g ∈ gates, g.op ≠ GateOp.not) :
    ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨ops,arity⟩ := fit g hg
  refine ⟨?_,arity⟩
  rcases ops with a | b | c
  · exact Or.inl a
  · exact Or.inr b
  · exact (h g hg c).elim


def instanceInputs : List Sig := vars 63
def sampleInstance (r : Row) (i : Fin 6) : Bool := bit r (instanceInputs.getD i.val zero)
theorem instanceList : List.ofFn (fun i : Fin 6 => instanceInputs.getD i.val zero) = instanceInputs := rfl
theorem instanceSampled (r : Row) : List.ofFn (sampleInstance r) = instanceInputs.map (bit r) := by
  rw [←instanceList,List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem instanceTable : ∀ r : Row, bit r graph = target (sampleInstance r) := by decide +kernel

theorem instanceEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates instanceInputs).getD i zero) =
      (C.wires (List.ofFn (sampleInstance r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),instanceSampled]
  rfl

def lowRow (i : Fin 6) : Row := Fin.ofNat 512 (([6, 5, 3, 3, 5, 3] : List Nat).getD i.val 0)
def highRow (i : Fin 6) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (([6, 5, 3, 3, 5, 3] : List Nat).getD i.val 0))

set_option maxHeartbeats 1000000 in
theorem allInstanceRequired :
    (∀ i : Fin 6, bit (lowRow i) graph ≠ bit (highRow i) graph) ∧
    (∀ i j : Fin 6, i ≠ j →
      bit (lowRow i) (instanceInputs.getD j.val zero) =
      bit (highRow i) (instanceInputs.getD j.val zero)) := by decide +kernel

theorem physicalSigned (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k instanceInputs.toFinset := by
  have goalEq : (execute C.gates instanceInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (instanceEval C legal C.output r).trans ((computes (sampleInstance r)).trans (instanceTable r).symm)
  have out := get_rep (u:=true) (execute C.gates instanceInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates instanceInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : instanceInputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ instanceInputs) : ∃ i : Fin 6, instanceInputs.getD i.val zero = a := by
    rw [←instanceList] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = instanceInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run instanceInputs (instanceInputs.getD i.val zero) sub (lowRow i) (highRow i)
        (allInstanceRequired.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply allInstanceRequired.2 i j
      rintro rfl
      exact hn rfl
  exact ⟨k,hk,eq ▸ run⟩
def g7Y : Array (Bits × Bits) := #[((bitLimbs [0xb5dfb5dfb5dfb5dfb5,0xdfb5dfb5dfb5dfb5dfb5]),(bitLimbs [0x942094209420942094,0x20942094209420942094])),((bitLimbs [0xeeeeeeeeeeeeeeeeee,0xeeeeeeeeeeeeeeeeeeee]),(bitLimbs [0x281228122812281228,0x12281228122812281228])),((bitLimbs [0xdb7bdb7bdb7bdb7bdb,0x7bdb7bdb7bdb7bdb7bdb]),(bitLimbs [0x38803880388038803,0x88038803880388038803])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g7C : List ColumnInfo := []
def g7A : List (List Nat) := [[],[33],[16],[16,32],[32,16],[32]]
def g7D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7
def g7L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g7D3)
  | _ => emptyPacking
def g7I (_ _ : Nat) : Option (Nat × Nat) := none
def g7 : Forest := ⟨7,3,fun i => g7Y[i]?.getD (0,0),g7C,g7A,g7L,g7I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g7P3_0 : block g7 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g7B3 : block g7 3 0 1=true := g7P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g7T : checkedTables g7 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g7 0 0 0 = true)
  · exact (rfl : block g7 1 0 0 = true)
  · exact (rfl : block g7 2 0 0 = true)
  · exact g7B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g7G : graphValid g7 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low7 : Lower true (varsX 7) (graphGoal 7) 4 := lower_forest (g:=g7) (i:=0) (hints:=262658) (before_sound [] baseKnown) g7G g7T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K7 := extendKnown [] 4 [(7,[]),(11,[50]),(13,[33,49]),(14,[16,32,48]),(19,[66,50]),(21,[33,65,49]),(25,[49,66]),(26,[16,48,66]),(28,[32,49,64,16]),(35,[82,50,67]),(44,[32,49,80,16,65]),(52,[32,65,80,48])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V7 : Known true K7 := extend_ok (m:=7) baseKnown low7 (by decide +kernel)
def g15Y : Array (Bits × Bits) := #[((bitLimbs [0xf8ef9fedfdb7fff1df,0x3fdbfb6fffe3be7fb7f6]),(bitLimbs [0x272b10255c88124e56,0x204ab910249cac409572])),((bitLimbs [0x7fff6f7ff2eebcfffe,0xdeffe5dd79fffdbdffcb]),(bitLimbs [0x81c4284fa0d1070388,0x509f41a20e0710a13e83])),((bitLimbs [0xf79ffb9e6ffdf7ef3f,0xf73cdffbefde7fee79bf]),(bitLimbs [0x8c6583126b02a118cb,0x624d6054231960c49ac])),((bitLimbs [0xbf77fef79f5f6f7eef,0xfdef3ebedefddffbde7d]),(bitLimbs [0x1a824e809761903504,0x9d012ec3206a093a025d])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g15C : List ColumnInfo := [(0,1,14,0,4),(0,2,13,0,4),(0,4,11,0,4),(0,8,7,0,4)]
def g15A : List (List Nat) := [[],[50],[33],[33,49],[49,33],[49],[16],[16,50],[16,32],[16,32,48],[16,48,32],[16,48],[32,16],[32,16,49],[32],[32,48],[32,49],[32,49,16],[48,16,33],[48,16],[48,32],[48],[48,33,16],[48,33]]
def g15D3 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [32808,0x23ca621021e02108010])
def g15D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x609085870,0x2f90810bc42043e08010])
def g15H4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3a2
def g15D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xd1027c10
def g15H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [7421982,0x4c10f000060058382588])
def g15D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3904f
def g15H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [145,0x710000000880280024])
def g15L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g15D3)
  | 4 => (3,2,2,0,0,5,0,g15D4)
  | 5 => (1,1,2,0,0,0,0,g15D5)
  | 6 => (1,0,2,0,0,0,0,g15D6)
  | _ => emptyPacking
def g15I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 3 0 5 1 0 g15H4
  | 5 => lookupWord 2 11 2 9 2 3 g15H5
  | 6 => lookupWord 1 11 0 9 0 5 g15H6
  | _ => fun _ => none
def g15 : Forest := ⟨15,6,fun i => g15Y[i]?.getD (0,0),g15C,g15A,g15L,g15I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15P3_0 : block g15 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g15B3 : block g15 3 0 2=true := g15P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15P4_0 : block g15 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g15B4 : block g15 4 0 3=true := g15P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15P5_0 : block g15 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g15B5 : block g15 5 0 1=true := g15P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15P6_0 : block g15 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g15B6 : block g15 6 0 1=true := g15P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15T : checkedTables g15 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g15 0 0 0 = true)
  · exact (rfl : block g15 1 0 0 = true)
  · exact (rfl : block g15 2 0 0 = true)
  · exact g15B3
  · exact g15B4
  · exact g15B5
  · exact g15B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15G : graphValid g15 (boundsBefore K7) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low15 : Lower true (varsX 15) (graphGoal 15) 7 := lower_forest (g:=g15) (i:=0) (hints:=403442182) (before_sound K7 V7) g15G g15T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K15 := extendKnown K7 7 [(15,[]),(23,[67]),(27,[50,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V15 : Known true K15 := extend_ok (m:=15) V7 low15 (by decide +kernel)
def g29Y : Array (Bits × Bits) := #[((bitLimbs [0xffffffffffffffffff,0xffffffffffffffffffff]),(bitLimbs [0x2e01448987032e0144,0x8987032e01448987032e])),(0x0,0x0),((bitLimbs [0xdcbfb7abfd3fdcbfb7,0xabfd3fdcbfb7abfd3fdc]),(bitLimbs [0xdc40593a7890dc4059,0x3a7890dc40593a7890dc])),((bitLimbs [0xebeddafdf3f9ebedda,0xfdf3f9ebeddafdf3f9eb]),(bitLimbs [0xe11a8d00b8e9e11a8d,0xb8e9e11a8d00b8e9e1])),((bitLimbs [0xb776edfedfceb776ed,0xfedfceb776edfedfceb7]),(bitLimbs [0x938f1014698e938f10,0x14698e938f1014698e93])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g29C : List ColumnInfo := [(0,1,28,0,4)]
def g29A : List (List Nat) := [[],[67],[50],[50,66],[66,50],[66]]
def g29D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g29L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g29D4)
  | _ => emptyPacking
def g29I (_ _ : Nat) : Option (Nat × Nat) := none
def g29 : Forest := ⟨29,4,fun i => g29Y[i]?.getD (0,0),g29C,g29A,g29L,g29I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29P4_0 : block g29 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g29B4 : block g29 4 0 1=true := g29P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29T : checkedTables g29 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g29 0 0 0 = true)
  · exact (rfl : block g29 1 0 0 = true)
  · exact (rfl : block g29 2 0 0 = true)
  · exact (rfl : block g29 3 0 0 = true)
  · exact g29B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29G : graphValid g29 (boundsBefore K15) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low29 : Lower true (varsX 29) (graphGoal 29) 5 := lower_forest (g:=g29) (i:=0) (hints:=344270831628) (before_sound K15 V15) g29G g29T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K29 := extendKnown K15 5 [(29,[]),(30,[16]),(39,[32,49,84]),(46,[16,84]),(53,[67,83])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V29 : Known true K29 := extend_ok (m:=29) V15 low29 (by decide +kernel)
def g43Y : Array (Bits × Bits) := #[((bitLimbs [0xefbfbc7efffaf53bdf,0x7f78fdfff5ea77befef1]),(bitLimbs [0x400990010200090080,0x13200204001201002640])),((bitLimbs [0x53d54fb9b3dd7feca7,0xaa9f7367baffd94f553e]),(bitLimbs [0x32144c862520802464,0x28990c4a410048c85132])),(0x0,0x0),((bitLimbs [0x90fec3ef3f5f8bdf21,0xfd87de7ebf17be43fb0f]),(bitLimbs [0x84a20350c05030c909,0x4406a180a0619212880d])),(0x0,0x0),((bitLimbs [0xfed87a65f6b61443fd,0xb0f4cbed6c2887fb61e9]),(bitLimbs [0x24f06a5a1d4154a649,0xe0d4b43a82a94c93c1a9])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g43C : List ColumnInfo := [(32,0,11,0,4)]
def g43A : List (List Nat) := [[],[49]]
def g43D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g43L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g43D4)
  | _ => emptyPacking
def g43I (_ _ : Nat) : Option (Nat × Nat) := none
def g43 : Forest := ⟨43,4,fun i => g43Y[i]?.getD (0,0),g43C,g43A,g43L,g43I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43P4_0 : block g43 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g43B4 : block g43 4 0 1=true := g43P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43T : checkedTables g43 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g43 0 0 0 = true)
  · exact (rfl : block g43 1 0 0 = true)
  · exact (rfl : block g43 2 0 0 = true)
  · exact (rfl : block g43 3 0 0 = true)
  · exact g43B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43G : graphValid g43 (boundsBefore K29) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low43 : Lower true (varsX 43) (graphGoal 43) 5 := lower_forest (g:=g43) (i:=0) (hints:=35184506307074) (before_sound K29 V29) g43G g43T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K43 := extendKnown K29 5 [(43,[]),(2087,[50]),(4135,[16,50]),(4142,[32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V43 : Known true K43 := extend_ok (m:=43) V29 low43 (by decide +kernel)
def g45Y : Array (Bits × Bits) := #[((bitLimbs [0xdefdfcf7fefffffede,0xfdfcf7fefffffedefdfc]),(bitLimbs [0x880848080000400888,0x8480800004008880848])),(0x0,0x0),((bitLimbs [0x6f4e177c79577eab6f,0x4e177c79577eab6f4e17]),(bitLimbs [0x41c61683e6220c9241,0xc61683e6220c9241c616])),((bitLimbs [0xa9b78bcded7ccf27a9,0xb78bcded7ccf27a9b78b]),(bitLimbs [0x10d781320c92362510,0xd781320c92362510d781])),(0x0,0x0),((bitLimbs [0xf522e75b2feb5e5df5,0x22e75b2feb5e5df522e7]),(bitLimbs [0x3430a7a450709a9034,0x30a7a450709a903430a7])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g45C : List ColumnInfo := []
def g45A : List (List Nat) := [[],[83],[50],[50,82],[82,50],[82]]
def g45D3 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x91e61230602790e2,0x19d43887948421af4244,0x2b10910ae42042b50810])
def g45D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x48f30918301f887e9,0xfc21fe21f843e887c10])
def g45H4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xab30a5e600b300,0xd269fa000074e14890])
def g45D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xf
def g45H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xf8c000000,31475821,0xd00000f0583000000024,0x5034d600000000000000,0x6480000000908007199,0x300000a7990170eea380,0x3a20000000000c01c,0x4344000008c000260009])
def g45L : Nat → Packing
  | 3 => (7,2,1,0,0,6,0,g45D3)
  | 4 => (7,1,1,0,0,6,0,g45D4)
  | 5 => (1,0,1,0,0,0,0,g45D5)
  | _ => emptyPacking
def g45I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 2 17 4 8 3 1 g45H4
  | 5 => lookupWord 6 61 1 10 3 3 g45H5
  | _ => fun _ => none
def g45 : Forest := ⟨45,5,fun i => g45Y[i]?.getD (0,0),g45C,g45A,g45L,g45I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45P3_0 : block g45 3 0 7=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g45B3 : block g45 3 0 7=true := g45P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45P4_0 : block g45 4 0 7=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g45B4 : block g45 4 0 7=true := g45P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45P5_0 : block g45 5 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g45B5 : block g45 5 0 1=true := g45P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45T : checkedTables g45 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g45 0 0 0 = true)
  · exact (rfl : block g45 1 0 0 = true)
  · exact (rfl : block g45 2 0 0 = true)
  · exact g45B3
  · exact g45B4
  · exact g45B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45G : graphValid g45 (boundsBefore K43) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low45 : Lower true (varsX 45) (graphGoal 45) 6 := lower_forest (g:=g45) (i:=0) (hints:=35184506568708) (before_sound K43 V43) g45G g45T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K45 := extendKnown K43 6 [(45,[]),(57,[50,66]),(58,[16,50,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V45 : Known true K45 := extend_ok (m:=45) V43 low45 (by decide +kernel)
def g60Y : Array (Bits × Bits) := #[(0x0,0x0),(0x0,0x0),((bitLimbs [0x75ef25b6f9ffa3f75e,0xf25b6f9ffa3f75ef25b6]),(bitLimbs [0x110025800680040110,0x2580068004011002580])),((bitLimbs [0x9af9fe4df6c77fe9af,0x9fe4df6c77fe9af9fe4d]),(bitLimbs [0x1480c0834002000,0x1480c08340020001480c])),((bitLimbs [0xd5b2db235de5bc7d5b,0x2db235de5bc7d5b2db23]),(bitLimbs [0x8cb40223a04a40d8cb,0x40223a04a40d8cb40223])),((bitLimbs [0xaf6772f89edee90af6,0x772f89edee90af6772f8]),(bitLimbs [0x87612706102325087,0x61270610232508761270])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g60C : List ColumnInfo := [(16,0,44,0,4)]
def g60A : List (List Nat) := [[],[84],[50],[50,84]]
def g60D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g60L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g60D4)
  | _ => emptyPacking
def g60I (_ _ : Nat) : Option (Nat × Nat) := none
def g60 : Forest := ⟨60,4,fun i => g60Y[i]?.getD (0,0),g60C,g60A,g60L,g60I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g60P4_0 : block g60 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g60B4 : block g60 4 0 1=true := g60P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g60T : checkedTables g60 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g60 0 0 0 = true)
  · exact (rfl : block g60 1 0 0 = true)
  · exact (rfl : block g60 2 0 0 = true)
  · exact (rfl : block g60 3 0 0 = true)
  · exact g60B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g60G : graphValid g60 (boundsBefore K45) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low60 : Lower true (varsX 60) (graphGoal 60) 5 := lower_forest (g:=g60) (i:=0) (hints:=141012905230336) (before_sound K45 V45) g60G g60T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K60 := extendKnown K45 5 [(2075,[32,81,49,67]),(2091,[32,65,49]),(2093,[16,64]),(2099,[32,49]),(2108,[67]),(4111,[64,81,32,49]),(4119,[48,81,32,33,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V60 : Known true K60 := extend_ok (m:=60) V45 low60 (by decide +kernel)
def g2063Y : Array (Bits × Bits) := #[((bitLimbs [0xe766ea5fceb4f8f1e7,0x66ea5fceb4f8f1e766ea]),(bitLimbs [0x4444e8a12342a1c744,0x44e8a12342a1c74444e8])),((bitLimbs [0xbe99ddfbbd5fff4fbe,0x99ddfbbd5fff4fbe99dd]),(bitLimbs [0xa0c9c00483800144a0,0xc9c00483800144a0c9c0])),((bitLimbs [0xd5fea7f7dff3bff0d5,0xfea7f7dff3bff0d5fea7]),(bitLimbs [0x812070a04085c3008,0x12070a04085c30081207])),((bitLimbs [0x7aa3796ebb2ef45f7a,0xa3796ebb2ef45f7aa379]),(bitLimbs [0x1a3239914c0370a21a,0x3239914c0370a21a3239])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2063C : List ColumnInfo := []
def g2063A : List (List Nat) := [[],[48,33]]
def g2063D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xf
def g2063L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g2063D3)
  | _ => emptyPacking
def g2063I (_ _ : Nat) : Option (Nat × Nat) := none
def g2063 : Forest := ⟨2063,3,fun i => g2063Y[i]?.getD (0,0),g2063C,g2063A,g2063L,g2063I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2063P3_0 : block g2063 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2063B3 : block g2063 3 0 1=true := g2063P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2063T : checkedTables g2063 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2063 0 0 0 = true)
  · exact (rfl : block g2063 1 0 0 = true)
  · exact (rfl : block g2063 2 0 0 = true)
  · exact g2063B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2063G : graphValid g2063 (boundsBefore K60) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2063 : Lower true (varsX 2063) (graphGoal 2063) 4 := lower_forest (g:=g2063) (i:=0) (hints:=268699652) (before_sound K60 V60) g2063G g2063T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2063 := extendKnown K60 4 [(2063,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2063 : Known true K2063 := extend_ok (m:=2063) V60 low2063 (by decide +kernel)
def g2077Y : Array (Bits × Bits) := #[((bitLimbs [0xfbdf7e77ffb7ffeff7,0xbefcefff6fffdfef7df9]),(bitLimbs [0x30528484009038006,0xa5090801207000c14a1])),(0x0,0x0),((bitLimbs [0xceff87fcf7dbd3799d,0xff0ff9efb7a6f33bfe1f]),(bitLimbs [0xc00a86832810687d80,0x150d065020d0fb002a1a])),((bitLimbs [0xa57a99dab24fef314a,0xf533b5649fde6295ea67]),(bitLimbs [0x807619e543389dc300,0xec33ca86713b8601d867])),((bitLimbs [0xff68fb9f7bfd2d97fe,0xd1f73ef7fa5b2ffda3ee]),(bitLimbs [0x2c48d3209500e00e58,0x91a6412a01c01cb1234c])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2077C : List ColumnInfo := [(0,8,21,0,4)]
def g2077A : List (List Nat) := [[],[66]]
def g2077D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g2077L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g2077D4)
  | _ => emptyPacking
def g2077I (_ _ : Nat) : Option (Nat × Nat) := none
def g2077 : Forest := ⟨2077,4,fun i => g2077Y[i]?.getD (0,0),g2077C,g2077A,g2077L,g2077I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2077P4_0 : block g2077 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2077B4 : block g2077 4 0 1=true := g2077P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2077T : checkedTables g2077 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2077 0 0 0 = true)
  · exact (rfl : block g2077 1 0 0 = true)
  · exact (rfl : block g2077 2 0 0 = true)
  · exact (rfl : block g2077 3 0 0 = true)
  · exact g2077B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2077G : graphValid g2077 (boundsBefore K2063) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2077 : Lower true (varsX 2077) (graphGoal 2077) 5 := lower_forest (g:=g2077) (i:=0) (hints:=71404093444) (before_sound K2063 V2063) g2077G g2077T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2077 := extendKnown K2063 5 [(2077,[]),(2094,[16,83,67]),(2101,[83])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2077 : Known true K2077 := extend_ok (m:=2077) V2063 low2077 (by decide +kernel)
def g4125Y : Array (Bits × Bits) := #[((bitLimbs [0x3f6997f9e86ed67ed3,0x2ff3d0ddacfda65fe7a1]),(bitLimbs [0x48800294810280910,0x52902050122000a520])),(0x0,0x0),((bitLimbs [0xdf4e679d13fb6bbe9c,0xcf3a27f6d77d399e744f]),(bitLimbs [0x10041410c4d00020,0x8282189a00040105043])),((bitLimbs [0x56f6d97ec5bd74aded,0xb2fd8b7ae95bdb65fb16]),(bitLimbs [0xb80211008502017004,0x22010a0402e008440214])),((bitLimbs [0xf69b7ce63e36cfed36,0xf9cc7c6d9fda6df398f8]),(bitLimbs [0x32040c22209000640,0x81844412000c81030888])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4125C : List ColumnInfo := [(1,0,28,0,4),(4,0,25,0,4),(8,0,21,0,4),(16,0,13,0,4)]
def g4125A : List (List Nat) := [[],[67],[50],[50,66],[66,50],[66],[32],[32,67],[32,48],[32,48,64],[32,64,48],[32,64],[48,32],[48,32,66],[48],[48,64],[48,66],[48,66,32],[64,32,50],[64,32],[64,48],[64],[64,50,32],[64,50]]
def g4125D3 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [32808,0x23ea6a1221e12148110])
def g4125D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x609085870,0x2fd0910bd42443e48110])
def g4125H4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x30b
def g4125D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xd1027d10
def g4125H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x18400000033,0x21b0a2400384b80,8])
def g4125D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3904f
def g4125H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x19408a200000,0xf02400000001880000])
def g4125L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g4125D3)
  | 4 => (3,2,2,0,0,5,0,g4125D4)
  | 5 => (1,1,2,0,0,0,0,g4125D5)
  | 6 => (1,0,2,0,0,0,0,g4125D6)
  | _ => emptyPacking
def g4125I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 3 0 5 1 0 g4125H4
  | 5 => lookupWord 2 23 2 9 2 3 g4125H5
  | 6 => lookupWord 1 17 0 9 0 5 g4125H6
  | _ => fun _ => none
def g4125 : Forest := ⟨4125,6,fun i => g4125Y[i]?.getD (0,0),g4125C,g4125A,g4125L,g4125I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4125P3_0 : block g4125 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4125B3 : block g4125 3 0 2=true := g4125P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4125P4_0 : block g4125 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4125B4 : block g4125 4 0 3=true := g4125P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4125P5_0 : block g4125 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4125B5 : block g4125 5 0 1=true := g4125P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4125P6_0 : block g4125 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4125B6 : block g4125 6 0 1=true := g4125P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4125T : checkedTables g4125 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g4125 0 0 0 = true)
  · exact (rfl : block g4125 1 0 0 = true)
  · exact (rfl : block g4125 2 0 0 = true)
  · exact g4125B3
  · exact g4125B4
  · exact g4125B5
  · exact g4125B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4125G : graphValid g4125 (boundsBefore K2077) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4125 : Lower true (varsX 4125) (graphGoal 4125) 7 := lower_forest (g:=g4125) (i:=0) (hints:=68853956612) (before_sound K2077 V2077) g4125G g4125T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4125 := extendKnown K2077 7 [(4125,[]),(4126,[16])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4125 : Known true K4125 := extend_ok (m:=4125) V2077 low4125 (by decide +kernel)
def g6159Y : Array (Bits × Bits) := #[((bitLimbs [0xc4ffcdee6badc4ffcd,0xee6badc4ffcdee6badc4]),0x0),((bitLimbs [0xb8d5f2e59eb2b8d5f2,0xe59eb2b8d5f2e59eb2b8]),(bitLimbs [0x98240c128a0098240c,0x128a0098240c128a0098])),((bitLimbs [0x13772bb9b6c713772b,0xb9b6c713772bb9b6c713]),(bitLimbs [0x1889020108f018890,0x20108f01889020108f01])),((bitLimbs [0x6bed357dd8546bed35,0x7dd8546bed357dd8546b]),(bitLimbs [0x6213420d0100621342,0xd01006213420d010062])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g6159C : List ColumnInfo := [(1,0,14,0,4)]
def g6159A : List (List Nat) := [[],[50],[33],[33,49],[49,33],[49]]
def g6159D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g6159L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g6159D4)
  | _ => emptyPacking
def g6159I (_ _ : Nat) : Option (Nat × Nat) := none
def g6159 : Forest := ⟨6159,4,fun i => g6159Y[i]?.getD (0,0),g6159C,g6159A,g6159L,g6159I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g6159P4_0 : block g6159 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g6159B4 : block g6159 4 0 1=true := g6159P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g6159T : checkedTables g6159 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g6159 0 0 0 = true)
  · exact (rfl : block g6159 1 0 0 = true)
  · exact (rfl : block g6159 2 0 0 = true)
  · exact (rfl : block g6159 3 0 0 = true)
  · exact g6159B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g6159G : graphValid g6159 (boundsBefore K4125) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low6159 : Lower true (varsX 6159) (graphGoal 6159) 5 := lower_forest (g:=g6159) (i:=0) (hints:=268961792) (before_sound K4125 V4125) g6159G g6159T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K6159 := extendKnown K4125 5 [(6159,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V6159 : Known true K6159 := extend_ok (m:=6159) V4125 low6159 (by decide +kernel)
def g31Y : Array (Bits × Bits) := #[((bitLimbs [0xce22ffffbffd6ffd66,0x8fabffdbeb97e7f1efe2]),(bitLimbs [0x1030085ae00f54506,0x1212d4222064661e262])),((bitLimbs [0xf5ff3e54ff529c6bdf,0x76ff85b7ff6b5fae165f]),(bitLimbs [0x250164bb50028860c1,0x40a81a7d4021dae0444])),((bitLimbs [0x39fc6dcfd5f5c7fda9,0x577672ff66ff78937b7c]),(bitLimbs [0x4016f952205a220811,0x567052d800d9d8907b18])),((bitLimbs [0xced5e0e069cbffd77d,0xfc993f7f9c3dc97ea1bb]),(bitLimbs [0xe0c8052083f8149378,0x9090341508f1811681bb])),((bitLimbs [0xfb7bb33f03ee3d62ff,0xebf4fdccf5c7b65ddc8d]),(bitLimbs [0x4cac98085d2042803c,0x7a840008e5d5a2591c8d])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g31C : List ColumnInfo := [(0,1,4126,0,7),(0,2,4125,0,7),(4,0,27,0,7),(8,0,23,0,7),(16,0,15,0,7),(0,4,2075,0,5),(0,8,4119,0,5),(0,16,4111,0,5),(1,0,30,0,5),(2,0,29,0,5),(1,2,28,0,4),(2,1,28,0,4),(4,1,26,0,4),(4,8,19,0,4),(4,16,11,0,4),(8,4,19,0,4),(8,16,7,0,4),(16,4,11,0,4),(16,8,7,0,4)]
def g31A : List (List Nat) := [[],[67],[50],[50,66],[66,50],[66],[16],[16,67],[16,50],[16,50,66],[16,66,50],[16,66]]
def g31D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xe0f6550d424c810
def g31D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [29361166,0x21188b8018101434,0x144622e00a06d1104802,0x55d2c6b62e95004bf745,0x95320423f3b0ca990211,0xfdd5644c810e9aa6a926,0x40866f6550932043c6a1,0xa8499021bc184604c810])
def g31H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x2fc48
def g31D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x270984068,0x800070908c22101a020,0x20282418158d088470,0x66303a22202c01c18148,0xc0e88880b0080501c000,0x10200e880842401c0001,0x39100e8808511080706,0x5448382c02424201c18,0x15120e08070000b09080,0x5a32302c01d1e1815109,0x20c8f0080605a2c14100,0x181c128c0e8808070000,0x908a4c3c2e160191a149,0x110c0e080b8780afa3a,0x2d9326b82baa526e901f,0x265156440da23056002f,0xe6114132df144504cb7d,0x4394620bfd8d520437d5,0x354810bfd95320437f65,0x4c810bf595320437c654,0xc810bfd9132042fd644c,0x810fb54932043ed424c8,0x10fe181320427f654c81,0x9e181544cb8d4350932])
def g31H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x110000000000,0x4080000000008dcb,0xa000003c452b51980000])
def g31D7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x111c182e4490e102,0xc2850003478d182c3054,0x811183840a0a18001020,0x3860b14182c4488c1c20,0x4840c0008880b9126346,0x881410300018384880c1,0x6224460d10282060003c,0x4880e152430708161038,0x1a24405490e1610380,0x1415204860c161c040a,0x1220385c8121c205840a,0x70a121c2e4088e161,0x300b24243860b902238,0x40b0818000e121c305c8,0x1318384840c00068f0b9,0x31824206000247870c17,0x204c60d1418058f0e182,0xe4098c1a282060003692,0x4ae862f5db43075769f5,0xa9c22b43e45a061001f,0xc504cbfa87107f8c620f,0xea9021fd32042fea8995,0xf55132f6a12657c504ca,0xfea7105f54e20bf28c41,0xee21882fea4085f54810])
def g31H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [131840,0xd100000000000,0x30a000000000629000,0xf00000000064,0x50000000000000008050,0x30900002c000,0,0x3c3000b042441c10,0x20700010dc01000,0,0xf2d0000004,0xe000000000000902e0b,0xe0c00000000000000,0x108000000000000000d,0x6c25000100000000000])
def g31D8 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [286671107,0xa106000a30a1641230c,0x284100b2241230e20810,0x9843c00fd32fe20fc10])
def g31H8 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x90600013,0xa0000000000000000000,0xb08000000000,0xb6e00000,0,0,0,0x2050000000000000000,0,0,0,0,0xb4d00000000000000,11,0x1000000000000000000,0xe2b00000000000,0,0x32000000010481ae14,0xe0c00000000000000080,0x200036660a0000000000,0,0,0xb650000000000000,0x27000000000000000000,0,0x20e30d7150000,0,0,0xa410000000000000000,0xd4b000000000a1c,0,0x240000d0970b0000006,0xad000000000000000000,0xd21c0060700000,0x8030000000,0,0,0,0])
def g31D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x20c4100bf
def g31H9 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x5040020800,0xf38000000041800c8400,832,0x4400ca6c900000c6400])
def g31L : Nat → Packing
  | 4 => (1,5,5,0,0,0,0,g31D4)
  | 5 => (7,4,5,0,0,8,0,g31D5)
  | 6 => (17,3,5,0,0,10,0,g31D6)
  | 7 => (15,2,5,0,0,11,0,g31D7)
  | 8 => (3,1,5,0,0,8,0,g31D8)
  | 9 => (1,0,5,0,0,0,0,g31D9)
  | _ => emptyPacking
def g31I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 5 0 6 0 2 g31H5
  | 6 => lookupWord 2 23 0 9 3 2 g31H6
  | 7 => lookupWord 6 97 0 12 5 3 g31H7
  | 8 => lookupWord 8 269 0 12 4 4 g31H8
  | 9 => lookupWord 2 29 0 10 2 4 g31H9
  | _ => fun _ => none
def g31 : Forest := ⟨31,9,fun i => g31Y[i]?.getD (0,0),g31C,g31A,g31L,g31I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P4_0 : block g31 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B4 : block g31 4 0 1=true := g31P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_0 : block g31 5 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B5 : block g31 5 0 7=true := g31P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_0 : block g31 6 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_2 : block g31 6 2 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_3 : block g31 6 3 14=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B6 : block g31 6 0 17=true := (@block_merge g31 6 0 2 15 g31P6_0 (@block_merge g31 6 2 1 14 g31P6_2 g31P6_3))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P7_0 : block g31 7 0 10=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P7_10 : block g31 7 10 5=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B7 : block g31 7 0 15=true := (@block_merge g31 7 0 10 5 g31P7_0 g31P7_10)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P8_0 : block g31 8 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B8 : block g31 8 0 3=true := g31P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P9_0 : block g31 9 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B9 : block g31 9 0 1=true := g31P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31T : checkedTables g31 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g31 0 0 0 = true)
  · exact (rfl : block g31 1 0 0 = true)
  · exact (rfl : block g31 2 0 0 = true)
  · exact (rfl : block g31 3 0 0 = true)
  · exact g31B4
  · exact g31B5
  · exact g31B6
  · exact g31B7
  · exact g31B8
  · exact g31B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31G : graphValid g31 (boundsBefore K6159) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low31 : Lower true (varsX 31) (graphGoal 31) 10 := lower_forest (g:=g31) (i:=0) (hints:=206561872390) (before_sound K6159 V6159) g31G g31T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K31 := extendKnown K6159 10 [(31,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V31 : Known true K31 := extend_ok (m:=31) V6159 low31 (by decide +kernel)
def g47Y : Array (Bits × Bits) := #[((bitLimbs [0x37ffbdff6cdeafaf7d,0x1b676e7f9bfeb7fa447d]),(bitLimbs [0xcb12628794d8088a11,0x3a4a66b8933823524479])),((bitLimbs [0xeeb1fad3ffff74fbff,0xfddcffd1762fcb8fbbeb]),(bitLimbs [0x450eaf405003601384,0x3d4c98185006808e83ab])),((bitLimbs [0xbf6f7fedf69edffe9e,0x8fffbc7faff53c79f777]),(bitLimbs [0xb0a50422293535280a,0xc731284504c11c793246])),((bitLimbs [0x56f6e9b6bb79fa9ffb,0xf7f35787719eef97599e]),(bitLimbs [0x6814159ab0c81047a,0xc0a15683a015f7815994])),(0x0,0x0),((bitLimbs [0xcf8b96bcb1f34743a4,0xfe99bfebcde9f666fe81]),(bitLimbs [0x389b3088d6289a43a6,0x60b845db99b91626fc01])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g47C : List ColumnInfo := [(32,0,15,0,7),(0,1,4142,0,5),(0,2,2093,0,5),(0,4,2091,0,5),(0,8,4135,0,5),(1,0,46,0,5),(8,0,39,0,5),(0,32,2063,0,4),(1,2,44,0,4),(8,4,35,0,4),(32,1,14,0,4),(32,4,11,0,4)]
def g47A : List (List Nat) := [[],[48,33]]
def g47D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x36c2a91e6123060297,0xba2c6292214b5d063149,0x10c6ea830a6488664521,0x85324428f398c4aa0214,0x75cc6255010878ecaa26,0x40863554185320433329,0xc2990210fdd9540c810])
def g47D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [7549812768,0x1040020020000128202c,0x44a080b010082000001,0x438302004141e282022,0xc6080f00800704290080,0x2c10800a0870404008,0x2c3841c2c28220506304,0x38040e0020e08585043,0x96e558ce268820c81a00,0x7e9d86d9a968d9d65d8a,0x5a13f47517428f63c0ea,0x358d030ca12346b1783c,0xa01b0027e62145309f9,0x94214c27c6508530dd14,0x4214c27d658c720dd944,0x21c827d65cca10dbd8c5,0x24436e6314910db58c52,0x4436c63149109f997324,0x433f54cc910db14b3244,0x33f548c910db14a32442,0x7c654c910cfd5132442f,0x4614c910cfd8d540433c,0x6355010cfd89540433c6,0x2550109f597320433d54,0xcc810cf552320436e528,0xc8109fd9532042bf644c,0x810cf551320436e524c8,0x10bd185320427d650c81,0xcf550320433954c8010])
def g47H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x1690000000000,781,0x8c000083c888ba600000,0x7880000006200240,360])
def g47D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [2068,0x10c81430811461440c20,0x46206144045945081108,0x1010c308224610210610,0x30601491840c18061851,0x30818102061440c1806,0x24510380518510308181,0x2061604042481851030,0x81c1000b205103081c00,0x208103081c001c818510,0x20700082481840c20700,0x9185102070007184081,0xc0018818510207000898,0x50c20701892070c24060,0xc20701050c2c042481c6,0x1648502092071438501c,0xa1c2050144081c041820,0x70103081c04081c03207,0x1628501ab2540a2d3ca6,0xa4bc9552323443e810f7,0x9dd3846ccc79742b8504,0x9190b1ec36c630b11442,0x4c3c06009c0fc1802102,0xa001ff50087faa010ff0,0x8530ff18e41fc21c83fc,0x65887fcca10ff19421ff,0x32443fc64887f4c910ff,0x99021fe32043fa64087f,0xc810bf28c437e528c2f,0x8a2985f94720be28a417,0xe52842f8a4885f94810f,0xd900213f54486f6a090d,0xe141219eaa0613d54882,0x7ea88857d4d10ae29a21,0x6f52442d8a4884f55010])
def g47H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x81a81641000c07cb18,0xf000214d10000007468c,0x8005351400000e408e54,0x30b00177c0069e61aa,0x5c00483741e338039d00,0xe4b8de9ca2802bcfa18,0xb0f041a3093000047441,0xa1b13b0c4d21d6b008bd])
def g47D7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [79508570896,0x6002906290620c004a50,0x6290620c00520a418830,0x109410620c004250629,0x620c0052506290620c0,0x520c520c4180094a0c4,0x188300129418a4188300,0x148314831060024c520c,0x418008310620c003a0c5,0x20c418009a4a5f89df97,0x2d9356d283d4bd2285c0,0xcc00fe21fd21fc21fe30,0xfd30fc30ff20fe20fd20,0xfc20ff10fe10fd10fc10])
def g47H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xf46050,0xeacf6bc4000b0a76ce,0x400011a4630f9204c200,0x345c9ea1d26781800d0c,0x2478df15339202108000,0x3148296e3535787a9,0x3001c7440984eaf61de4,0xd020000028ba94000000,0x116400000001a,0x2400000ec42880069200,0x3af07cd2b4650a40d])
def g47D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g47H8 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x4c000006,0x9800009700002ac00000,0x60d6d318b5d0d787,0x242865001042ba180112,0x2a1904fd1faa983e54])
def g47L : Nat → Packing
  | 4 => (10,4,4,0,0,6,0,g47D4)
  | 5 => (35,3,4,0,0,10,0,g47D5)
  | 6 => (35,2,4,0,0,11,0,g47D6)
  | 7 => (14,1,4,0,0,10,0,g47D7)
  | 8 => (1,0,4,0,0,0,0,g47D8)
  | _ => emptyPacking
def g47I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 2 41 0 9 4 1 g47H5
  | 6 => lookupWord 10 53 5 11 6 1 g47H6
  | 7 => lookupWord 11 71 5 11 6 1 g47H7
  | 8 => lookupWord 6 37 3 9 4 1 g47H8
  | _ => fun _ => none
def g47 : Forest := ⟨47,8,fun i => g47Y[i]?.getD (0,0),g47C,g47A,g47L,g47I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P4_0 : block g47 4 0 10=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B4 : block g47 4 0 10=true := g47P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5_0 : block g47 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5_1 : block g47 5 1 34=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B5 : block g47 5 0 35=true := (@block_merge g47 5 0 1 34 g47P5_0 g47P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_0 : block g47 6 0 11=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_11 : block g47 6 11 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_20 : block g47 6 20 15=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B6 : block g47 6 0 35=true := (@block_merge g47 6 0 11 24 g47P6_0 (@block_merge g47 6 11 9 15 g47P6_11 g47P6_20))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P7_0 : block g47 7 0 14=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B7 : block g47 7 0 14=true := g47P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P8_0 : block g47 8 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B8 : block g47 8 0 1=true := g47P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47T : checkedTables g47 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g47 0 0 0 = true)
  · exact (rfl : block g47 1 0 0 = true)
  · exact (rfl : block g47 2 0 0 = true)
  · exact (rfl : block g47 3 0 0 = true)
  · exact g47B4
  · exact g47B5
  · exact g47B6
  · exact g47B7
  · exact g47B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47G : graphValid g47 (boundsBefore K31) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low47 : Lower true (varsX 47) (graphGoal 47) 9 := lower_forest (g:=g47) (i:=0) (hints:=175922263886342) (before_sound K31 V31) g47G g47T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K47 := extendKnown K31 9 [(47,[]),(55,[16,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V47 : Known true K47 := extend_ok (m:=47) V31 low47 (by decide +kernel)
def g59Y : Array (Bits × Bits) := #[((bitLimbs [0x2fbf689f7fafff3ff5,0xaced337ebf3fdffb5657]),(bitLimbs [0xc0ca04300280eaf941,0xac4e28000c279fcb0646])),((bitLimbs [0xfa75f777f6fffad73f,0xff73fdcf4ecdf6a7bfe9]),(bitLimbs [0x8412c85e6d39008206,0xf06341c54e1a52263a69])),(0x0,0x0),((bitLimbs [0xd9f7dff6bbfb56dfcf,0xf7dbdeeb7ae56d75affc]),(bitLimbs [0x482d34002a06b7748d,0x5989c2ad2a101718db0])),((bitLimbs [0x77dbff997f57afabf6,0xffbc3777f5bbbbdef897]),(bitLimbs [0x2716a4d91ce1003f0,0x1390b3d7a0102094f097])),((bitLimbs [0xef3b9b7ae20d297058,0xdde6eeded7726c5b73aa]),(bitLimbs [0x65a64921847f672091,0xcc3a8fcb99527c5b7388])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g59C : List ColumnInfo := [(32,0,27,0,7)]
def g59A : List (List Nat) := [[],[49],[16,67],[16,64,48],[48,16,65],[48,65],[64],[64,49]]
def g59D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g59L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g59D7)
  | _ => emptyPacking
def g59I (_ _ : Nat) : Option (Nat × Nat) := none
def g59 : Forest := ⟨59,7,fun i => g59Y[i]?.getD (0,0),g59C,g59A,g59L,g59I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P7_0 : block g59 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B7 : block g59 7 0 1=true := g59P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59T : checkedTables g59 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g59 0 0 0 = true)
  · exact (rfl : block g59 1 0 0 = true)
  · exact (rfl : block g59 2 0 0 = true)
  · exact (rfl : block g59 3 0 0 = true)
  · exact (rfl : block g59 4 0 0 = true)
  · exact (rfl : block g59 5 0 0 = true)
  · exact (rfl : block g59 6 0 0 = true)
  · exact g59B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59G : graphValid g59 (boundsBefore K47) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low59 : Lower true (varsX 59) (graphGoal 59) 8 := lower_forest (g:=g59) (i:=0) (hints:=352050281976330) (before_sound K47 V47) g59G g59T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K59 := extendKnown K47 8 [(59,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V59 : Known true K59 := extend_ok (m:=59) V47 low59 (by decide +kernel)
def g61Y : Array (Bits × Bits) := #[((bitLimbs [0xfeefffefdfffffffff,0xfeff7fdfedbffefd6fff]),(bitLimbs [0x18820000a1a03e2e,0x29c0a470012ce7005fd])),(0x0,0x0),((bitLimbs [0xefd1ffbffcaff94ffd,0x4fe79eec77f3f33fbe99]),(bitLimbs [0x40695583b45d038140,0x4c67179c16e1110f3a98])),((bitLimbs [0xe7f790b3f3efe2f4a6,0x9f32ff6d576dafdbf5a0]),(bitLimbs [0xbc1487b8844656c4ac,0x3f6269aa47082cdbf500])),((bitLimbs [0xff7ee6df2f754ebf73,0xb9fce97f9bef7dc7d377]),(bitLimbs [0x7a63380c8450c14111,0xb441c17909e56187c227])),((bitLimbs [0xd91d6f51eedf57272d,0xe1bde6bbff705bf6b84e]),(bitLimbs [0xa9538ea55a00361829,0xb3b3a492f1a017f4b842])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g61C : List ColumnInfo := [(0,4,57,0,6),(0,16,45,0,6),(0,1,2108,0,5),(0,8,2101,0,5),(0,32,2077,0,5),(8,0,53,0,5),(32,0,29,0,5),(0,40,21,0,4),(8,1,52,0,4),(32,1,28,0,4)]
def g61A : List (List Nat) := [[],[83],[66],[66,83]]
def g61D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xe0800e08000000007194,0x8f309183014b9d352948,0x318deeca90a418d2f755,0x8420c63dbb2a0280636,0x99c44350821c5cc9310a,0x60862e64588530432729,0xac429821179cc6550810])
def g61D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x620800000f005801060,0x2c00870b8030e0e0040,0x20f0041700410184001,0x438507804000860a101,0x8806007003801c008004,0x1820010c085040,0xc142060010404a0d886,0xc41a000207402a00c507,0x4038a0c086c41a0082a0,0x150042c3a01870400608,0x70a100001000d1040020,0x1002030218406083122,0x61410208504102040,0x4001000800810008202,0x36cd4111028000f24a,0x464869011b22fc4b87d0,0x8e0b4097f8fa1ea3c077,0x4eb5c5b7e6b8d59a4b3c,0x65ec898ab0f612c0d7ea,0xf05c6b5964ac3550a894,0xaa8f4e899d29a3f46485,0xcfe1ef3c4738e09a6332,0x64cc31722d857ca91452,0x704ac9290a1de350638b,0xa15a2804607f0e41b02f,0x85206e0027e63946429f,0x98c5150a7e60145429f9,0x845050abe64d4831af59,0x3520c6f661d4831af992,0x520c6bd6494831dbd4a5,0x20c76d5214831bd98452,0xc67e65908319f596420,0xc67f65508319f195420c,0x6f46150831eb508420c6,0xf661d40319f982500c77,0xb5094031bbd89500c6ec,0x6254031bb988500c6ed6,0x214031bd984500c77950,0x140319f982538867e639,0x42219f59443086f66110,0xc21bb18d420876e53508,0x21eb10d420867e639472,0x9fd9431c827d650c720,0xdd94431c83766314520d,0xd18c514827e63145209f,0x994314827c650c520cfd,0x50314833c540c520dd14,0x4314827e63944209fd94,0x310827d650c420cf9503,0x10833d540c420bb98e21,0x836e5388420db988530,0x436d6214c109f9805304,0x37a6014c10d794c53042,0xed6214c10be98053042f,0xa60d48109fd95420427c,0x6550810bd18542042f86,0x508109f997320427d65,0xcc810d794f32042f661c,0xc810f594c31043f2600c,0x410fc58031042f965cc0,0x10fc98430042f6610c01,0xf50c430043d0310c010])
def g61H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x82a096956900a85a38,0x1c880600743c3591802])
def g61D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [5427441987,0x80314380314380318510,0x38051851030600071c61,0x440e0182802081800102,0x600040a00861440c100,0x61430814001881434041,0x430814001850d00c2441,0x8001492110442050c320,0x50c20052481851030802,0x8143040142441800148,0x1c51230c2c414002c40c,0x20500062481034820402,0x61440e10600081c6103,0x9106000920610308180,0x2081851024418002481,0x540e28001c8164503441,0x8002491851020500081c,0x61030b10500092061440,0xc2c41400287585903090,0x824818510309106000,0xb1851034418002061440,0xd1806595091040189202,0x4418001c92024418001c,0x81c50e2c701c40c2c701,0x460c2c701470c2c50148,0x1858e2c701c81c51238b,0x1c08fd9f53de7a4f01d4,0x393714dedb636369cce5,0x95315612bdd742dc594a,0xbd4ea8b4ce9491ba1c3f,0xc78ce29ad31e5d0ab135,0x2343d86d8c6162264408,0x690ae1141981b000ffa9,0x63fe520c7faa418ff14,0x831ff21063fd420c7f88,0x418ffd4031ff28063fd5,0xc7f8a018ff10c21fe1,0x8e41fc31883f862907f0,0xc420ff29821fc53043fe,0xa4087f54810fea1021ff,0x32043f860085f94642be,0x28a857c5050afca018df,0x94e21bf284437e53087d,0xa8410fbcc821bf28e417,0xc51482fca2107b88420b,0xf29e217e53042f8a6087,0xd0c410fd98021f830043,0x5a84214fd51209e2a241,0x74514827ca8104f55020])
def g61H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x1a1021dd045893a8948,0x1c01904a638622dccd83,0x8000d213518c0ba0ee06,0xd0f683aa200000001c49,0xe14003eeb8000643f810,0x89c79b4179e5898474e,0xba1fd864434808c257c,0x9f443c2c71a800316d80,0xa82803e46c00030b180,0x8000f1fc9d28b8862000,0x691921c092e09091c,0x370000000c604290,0x185d489833515d86ca,0x5aa2a111d87ca92a4040,0x4800256920c88998e400,0x1cb7f4b800045bc0a586,0x280cc08a9681f000135a,0x800b06000000071a5,0x12020d42838c1ad542b3,0x8e26384e04fb0bd2580,0x183d841b17d0ca35543,0x9c107bf6480102a85020,0x24048002000002a1c183])
def g61D7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [134738,0xc510c005250418a2180,0x941cc520c510c00598a,0x4188201d073106288404,0xa0e6290628840524e629,0x62886002d0731483144,0x30016731062886002528,0x398a418a21800c4a0c52,0xc51080a4a0c520c5108,0xa98e307cdca65d5f488,0xe52c8700e000fe42fd42,0xfc42fc31fe21fc21ff20,0xfe20fd20fc20ff10fc10])
def g61H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x20b00000016d4,0xd887e2e48e52945cc01,0x56f806a1e96b4d141,0xc617f28f5149830096c5,0x6012c314000404a1a95a,0xa9b12100000000000,0x32400048fd1800030ce,0x5d026a61d8da20508c25,0xc9798800040a08201,0x6d02d62e91a1bb03e234,0x13c2db2200020900052f,0xa1dc1000,0x20700000002b0005,0xfb1178c000327c1fb90,0x79ae12c19705c2a50e46,0xe8150000000630401a25,0xc5500bcc2c06cb008003])
def g61D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x805f
def g61H8 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xb0800b07400019541,0x800001e179c47b4d88a6,0xc49ddc0054817002e600,0x3760000065ac5f500032,0xc444280000383a825a18])
def g61L : Nat → Packing
  | 4 => (9,4,4,0,0,6,0,g61D4)
  | 5 => (77,3,4,0,0,11,0,g61D5)
  | 6 => (48,2,4,0,0,11,0,g61D6)
  | 7 => (12,1,4,0,0,10,0,g61D7)
  | 8 => (1,0,4,0,0,0,0,g61D8)
  | _ => emptyPacking
def g61I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 3 17 1 10 4 2 g61H5
  | 6 => lookupWord 26 127 7 13 7 2 g61H6
  | 7 => lookupWord 18 103 6 12 6 2 g61H7
  | 8 => lookupWord 6 37 3 10 4 2 g61H8
  | _ => fun _ => none
def g61 : Forest := ⟨61,8,fun i => g61Y[i]?.getD (0,0),g61C,g61A,g61L,g61I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P4_0 : block g61 4 0 9=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B4 : block g61 4 0 9=true := g61P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P5_0 : block g61 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P5_1 : block g61 5 1 76=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B5 : block g61 5 0 77=true := (@block_merge g61 5 0 1 76 g61P5_0 g61P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P6_0 : block g61 6 0 6=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P6_6 : block g61 6 6 19=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P6_25 : block g61 6 25 23=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B6 : block g61 6 0 48=true := (@block_merge g61 6 0 6 42 g61P6_0 (@block_merge g61 6 6 19 23 g61P6_6 g61P6_25))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P7_0 : block g61 7 0 12=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B7 : block g61 7 0 12=true := g61P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P8_0 : block g61 8 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B8 : block g61 8 0 1=true := g61P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61T : checkedTables g61 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g61 0 0 0 = true)
  · exact (rfl : block g61 1 0 0 = true)
  · exact (rfl : block g61 2 0 0 = true)
  · exact (rfl : block g61 3 0 0 = true)
  · exact g61B4
  · exact g61B5
  · exact g61B6
  · exact g61B7
  · exact g61B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61G : graphValid g61 (boundsBefore K59) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low61 : Lower true (varsX 61) (graphGoal 61) 9 := lower_forest (g:=g61) (i:=0) (hints:=176266131275788) (before_sound K59 V59) g61G g61T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K61 := extendKnown K59 9 [(61,[]),(62,[16,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V61 : Known true K61 := extend_ok (m:=61) V59 low61 (by decide +kernel)
def g2095Y : Array (Bits × Bits) := #[((bitLimbs [0xef7bf7dc69d2e57fe9,0x2d81dbdfff1bb498c6b6]),(bitLimbs [0x400000804001a00,0x400008642000088c000])),((bitLimbs [0xbee52d67f30fdabf1e,0xe3ff65278a9d4b45a95b]),(bitLimbs [0x4280018040ae80098,0xa0c1242108001005011a])),((bitLimbs [0xd58d6877eef5e8e82,0xd777babc9d6c0d7a1b0d]),(bitLimbs [0x50020324c390018503,0x41040a58944c0b701a05])),((bitLimbs [0x56f57faf8eb9a97677,0x33dcb78872e1e3b734c1]),(bitLimbs [0x124195c21040118005,0x131091180003eb1234c1])),(0x0,0x0),((bitLimbs [0x988bc6de9e338ff922,0x3c5a1e6bc877d5267ba2]),(bitLimbs [0x2b28dc4cd49940217e,0xe05a12408c3334262ba2])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2095C : List ColumnInfo := [(2,0,45,0,6),(0,32,6159,0,5),(1,0,2094,0,5),(4,0,43,0,5),(8,0,2087,0,5),(32,0,4111,0,5),(1,32,14,0,4),(36,0,11,0,4)]
def g2095A : List (List Nat) := [[],[50]]
def g2095D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x2776154d20
def g2095D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [2576,0x752083c2a540bfa8265,0x7f53482faa6907b4c920])
def g2095H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xe0
def g2095D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xd543218021d9,0x50ca4600ab80fd32fd20])
def g2095H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [55611392,0x2a000000003000000000,0,0x1c00000000000])
def g2095D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x163440df
def g2095H7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x440580000000a00
def g2095L : Nat → Packing
  | 4 => (1,3,3,0,0,0,0,g2095D4)
  | 5 => (4,2,3,0,0,6,0,g2095D5)
  | 6 => (2,1,3,0,0,6,0,g2095D6)
  | 7 => (1,0,3,0,0,0,0,g2095D7)
  | _ => emptyPacking
def g2095I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g2095H5
  | 6 => lookupWord 1 43 0 7 2 1 g2095H6
  | 7 => lookupWord 1 11 0 6 1 1 g2095H7
  | _ => fun _ => none
def g2095 : Forest := ⟨2095,7,fun i => g2095Y[i]?.getD (0,0),g2095C,g2095A,g2095L,g2095I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095P4_0 : block g2095 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2095B4 : block g2095 4 0 1=true := g2095P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095P5_0 : block g2095 5 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2095B5 : block g2095 5 0 4=true := g2095P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095P6_0 : block g2095 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2095B6 : block g2095 6 0 2=true := g2095P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095P7_0 : block g2095 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2095B7 : block g2095 7 0 1=true := g2095P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095T : checkedTables g2095 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2095 0 0 0 = true)
  · exact (rfl : block g2095 1 0 0 = true)
  · exact (rfl : block g2095 2 0 0 = true)
  · exact (rfl : block g2095 3 0 0 = true)
  · exact g2095B4
  · exact g2095B5
  · exact g2095B6
  · exact g2095B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095G : graphValid g2095 (boundsBefore K61) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2095 : Lower true (varsX 2095) (graphGoal 2095) 8 := lower_forest (g:=g2095) (i:=0) (hints:=35184506569218) (before_sound K61 V61) g2095G g2095T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2095 := extendKnown K61 8 [(2095,[]),(2103,[16,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2095 : Known true K2095 := extend_ok (m:=2095) V61 low2095 (by decide +kernel)
def g2107Y : Array (Bits × Bits) := #[((bitLimbs [0xf7af79b6bf7b2cbcd5,0x34d2bdf57c647cc6aa96]),(bitLimbs [0x80208010010000240,0x1000044100041000a880])),((bitLimbs [0xeedbaf5bd5eedbc3e6,0xd2edc22a93fff5292579]),(bitLimbs [0x12800100208000100,0x850000000124200111])),(0x0,0x0),((bitLimbs [0x327bb87f6df178312a,0xbb7b71c3d00b6bb554c6]),(bitLimbs [0x4211f1820946334811,0x8478628051084b951446])),((bitLimbs [0x52c8fce45f9c9eefc9,0x6b6f2ef8e4dc0659d223]),(bitLimbs [0xd095224c5401284807,0xa34202b88ec800c95222])),((bitLimbs [0x1956e3789d78e759dc,0x2d8c7cb78bb9da5e5d08]),(bitLimbs [0x4c0552e65201204a4,0x2c18382a8f30415e4408])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2107C : List ColumnInfo := [(1,0,58,0,6),(2,0,57,0,6),(8,0,2099,0,5),(16,0,2091,0,5),(32,0,2075,0,5),(24,0,35,0,4),(40,0,19,0,4),(48,0,11,0,4)]
def g2107A : List (List Nat) := [[],[84],[67],[67,83],[83,67],[83],[16],[16,84],[16,67],[16,67,83],[16,83,67],[16,83]]
def g2107D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xcc0764c93148110
def g2107D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x305080290c200,0x2a408282000001,0x10000107735b432b12,0xfae2cab26249f9e1c9b1,0x998130fce4ccb4644c34,0x326996c2a80651ddc56,0x550d20a5ae9196a29064,0xc654c9314821fba2c7a9,0x22187d936354910c3ec8,0x31aa48864c63d4952442,0x37bb2a4292219358d521,0x4910c3cc9a9c648862d6,0x454a324421fba2ca9922,0x11bdc9654c91087ee8b2,0x8648846d76d4832442a7,0x3aa641922193595320c9,0x10d9264b0064885c9731,0x4920442d4ba464902217,0x85c632481109e0ec98a4,0x887c1324c52044371b1,0xa4290221b858d2148110])
def g2107H4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xd
def g2107D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x81641000001001001,0x440400055230040c100,0xc10000400400800000,0x41081001101103080001,0x3047040070045c0200,0x1001030042c021850820,0x408f0082c020140c2041,0x40540c20040c20c014,0x2c03041c410810400400,0x400010020020400c6164,0xa81465230b014009106,0x5e137ede36cd835ad,0x5348cf336cab1ec6312b,0xd2e8b8adcb42caafab8a,0x9aa0a6a94a227c9c2649,0x4a4c9023a8ba2285a0a7,0xe1ec781da739bc6a99e6,0x61865d16e571505293e4,0xb126439083c0e4348c62,0xe8ae2a0a22408a1c84e0,0xa8240027f61542329fd8,0x1544ca7f61540329f593,0x534827d61d4d209fd915,0x34827f6154d20d7d4d53,0x482ef6254d209f995434,0x827d6550d20d7d4d4348,0x2ee658c920bb58632482,0xed644c920f3d4d324827,0xd63d4520db8cb514836d,0x32d4520b7d8d51482ef6,0x2545209f995314827c65,0x4c520f34c931482ee65c,0x8520dbd4d214836d5348,0x520fad8121482fb60485,0x209f58f524427d659491,0xdbd4a52442f96094910,0x9fd8d524435f6354910d,0x718d524437b6054910b7,0xd8d52442dc6354910dbd,0x4952442fb60549109f99,0x452442de6314910b758c,0x524436d52149109f9963,0x24427d658c910af99232,0x442bd648c910d7d4e324,0x436d528c910be5823244,0x27e654c9109f59532443,0x6d524c9109f994324427,0xd650c910dbd4832443cd,0x320c910be58032442fb6,0x348110be58d20443eb52,0x48110fa14920443ea324,0x8110fa4c920443f36148,0x110fc4c520443f121481,0x10d34c9500caad648c92,0x97d8d52443e12148110])
def g2107H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x80800000000000,0x60f0000000007300,0,0,0x2180000000000000000,6317324,0x300c0501900000000,0,9175040,0x116d3200000000060,0x9000d130000000000000,0x38cb26000000,0xfc60000005c500000,0,0x502000000,984832,0x74c0000000000000000,0x611000000000000000,0x51500000000000000,0,0xc400090dd14000000,0x717b4000000000,0x3200010000000000000,0x8210007e1,0x4040002c1000000000d0,0xa2330000000000000002,0xb000000000000000000,0,49200,0x310000000000,0x90e00000000000000000,0,0x7c7000d12000000,0x5e000080000])
def g2107D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x1470008518473148,0x310c24860014c5484418,0x821243000a20c0020a01,0xa01083000831060014a,0x31060018620c00298a41,0x5001ce62b2720808310,0x620a00398a4189218009,0x290590c003948180862d,0x6280073168314003906,0x90c00318a2486001c490,0xc00290710c0031071808,0x28840214931670318b31,0x670318b416703795dd72,0xdbbebba6e5d8a6097a5b,0x55dd2f3c49f10bf0e2b3,0x8c12b298218719885010,0xc3609012001ff53483fa,0xa6907f50d20ffa8a41fd,0x51483fa62907f48520ff,0xa9221fe52443faa4887f,0x14910ff19221fd32443f,0x864885f54232beaa2657,0xd500cafaa3905fd4d20b,0xea9a41ee32483da64905,0xfd4520f790a41ed21482,0xfea4885f54910fc90221,0x3e548ca7aa919734c832])
def g2107H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [7168,0x1cd1c00000000,320,0xe30100000003c0000000,0x30158cb000000000,0x10cb40000810000000,0x430d00000002852,0x80000001050400000000,0x3c1e8000000000,0x805de04c000,4297298213,0x75de084000583ea67482,0x88000100500000000000,0,0x501c00d00000001e0,0xe40000000000020b0000,2,0x13dc1040000000000000,0,0x7011714c0003c1300009,0x9000000000000000000,0,0x2088000000038857,0x2a00000000000000180,0x94451800090460000000,0x688100000001400888b0,0x3c0a253a0000a1,0x1880f800000000000000,0x381a30220,0,0,0x782d0000000000000000,0x629c0000000f67c00,46186496,2,0x61000000000000000000,0x15d78000262ac2d641b,0xf0359060a0a800000008,0x616e0bc0000000e16600,0x3846000000000000000,0,0,0,0x805c40400000,0,0xb03b08e8000,0x13090000000000000000,0,0,0x34218000d,0x2ca2500000000000000,0xd20e0000000,0x60b800004ca000000000,0x4c1c0000000000000,0xc00000000202488b,0x8000000182da41b00000,0x4002516e00,0,9,0x1b01140000000000000,98304,0x681c0000000000000000,0x201c19d8833a06282,0x1c000000010060003444,0x2c000492e0,0x142b80000000000000,0x40520001014,0x5c3ac648000000068122,0x81610800060ab711e41,0x1ec4e809200000000000,0x1225a98100000,0,0x1990000000000000000,0x1485c00000000,0,2585,0x802700000000000101b0,0,0x715e0000000,0,0,0,0x80f5274000000000000,0x606701f8000000000,0,0xa0774cbc000590f0,0x65c00028158000000000,0,0x400e0064000000000000,34,0x4c0002b0a00000000000,4394057728,0x241d18240001e0,0x30000103c00000000000,152,0x41058000003140000010])
def g2107D7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x65432918025d9,0x50ca4600a64329180219,0x50ca440865432910210c,0x8405ba8c66401a00fe32,0xfd32fc32ff20fd20fd10])
def g2107H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [3734,0x110c0520000004800,0x80b000000000040cb,0x67000000000000000000,0,0xc248002c0,0x20000000000000000000,0x731c0006ca0000003c12,0x381a0000001,0x9c8000c1000071140000,0x199b2d90b244e2b80,0x61ae59b25e4ab20,0xe0000003c64000000680,0x80000000418000000000,0x5053c240000000000000,0,0x19c5c7a43e00000000,0x318d81400000010,0x7824c0000000000002c2,0xe000e091810000884c0b,0x16560002254c2a,0x3036000b088,0x1743000204c6070,0x5400050664e6000a2980,0x5292d0603a0e5c5642,0xc50ea05000000030f000,6300,0x180c0000000000000,0xeb80000,0x781800000000000030,0x1042a0002071586000e0,0xc6b240000000000000e2,0x4820180000000100800])
def g2107D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x405f
def g2107H8 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xcb712bb2b,0x634462949261925750d8,0x400062fce80000000000,0xf3600000600001a08,0xe6d1000a3611000102f,0xb4184120a000172bc80])
def g2107L : Nat → Packing
  | 3 => (1,5,3,0,0,0,0,g2107D3)
  | 4 => (26,4,3,0,0,8,0,g2107D4)
  | 5 => (73,3,3,0,0,10,0,g2107D5)
  | 6 => (31,2,3,0,0,10,0,g2107D6)
  | 7 => (6,1,3,0,0,8,0,g2107D7)
  | 8 => (1,0,3,0,0,0,0,g2107D8)
  | _ => emptyPacking
def g2107I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 2 0 4 0 0 g2107H4
  | 5 => lookupWord 10 223 2 12 5 3 g2107H5
  | 6 => lookupWord 33 503 3 15 7 4 g2107H6
  | 7 => lookupWord 18 191 5 13 5 4 g2107H7
  | 8 => lookupWord 6 37 5 11 3 4 g2107H8
  | _ => fun _ => none
def g2107 : Forest := ⟨2107,8,fun i => g2107Y[i]?.getD (0,0),g2107C,g2107A,g2107L,g2107I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107P3_0 : block g2107 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2107B3 : block g2107 3 0 1=true := g2107P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107P4_0 : block g2107 4 0 26=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2107B4 : block g2107 4 0 26=true := g2107P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107P5_0 : block g2107 5 0 4=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107P5_4 : block g2107 5 4 69=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2107B5 : block g2107 5 0 73=true := (@block_merge g2107 5 0 4 69 g2107P5_0 g2107P5_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107P6_0 : block g2107 6 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107P6_3 : block g2107 6 3 14=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107P6_17 : block g2107 6 17 14=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2107B6 : block g2107 6 0 31=true := (@block_merge g2107 6 0 3 28 g2107P6_0 (@block_merge g2107 6 3 14 14 g2107P6_3 g2107P6_17))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107P7_0 : block g2107 7 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2107B7 : block g2107 7 0 6=true := g2107P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107P8_0 : block g2107 8 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2107B8 : block g2107 8 0 1=true := g2107P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107T : checkedTables g2107 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2107 0 0 0 = true)
  · exact (rfl : block g2107 1 0 0 = true)
  · exact (rfl : block g2107 2 0 0 = true)
  · exact g2107B3
  · exact g2107B4
  · exact g2107B5
  · exact g2107B6
  · exact g2107B7
  · exact g2107B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107G : graphValid g2107 (boundsBefore K2095) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2107 : Lower true (varsX 2107) (graphGoal 2107) 9 := lower_forest (g:=g2107) (i:=0) (hints:=35253225783810) (before_sound K2095 V2095) g2107G g2107T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2107 := extendKnown K2095 9 [(2107,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2107 : Known true K2107 := extend_ok (m:=2107) V2095 low2107 (by decide +kernel)
def g2109Y : Array (Bits × Bits) := #[((bitLimbs [0xa696457375f9fd2837,0xd2ac4d95db74ee9b720a]),(bitLimbs [0x496c00242342210108,0x109811109050a6037008])),(0x0,0x0),((bitLimbs [0xfdbdff1d7f0925d65f,0x7eebb3a92c35b84198b7]),(bitLimbs [0x2000010081c022000,0x40210201000410000017])),((bitLimbs [0x77445fbeaa6efa7bf5,0xbb74a652f79a33ac4d58]),(bitLimbs [0x800285000000040e00,0x2008440210000280c00])),((bitLimbs [0x58e7d3f399f263ca0b,0xe045cf6f946bcdf6a384]),(bitLimbs [0x2090780840205040a3,0x46400e04a308948380])),((bitLimbs [0xb28836c85f4ef08fcd,0xdd975172af955d1704e9]),(bitLimbs [0x2d010228f2a339500f,0x881e112c8ed24b1700e8])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2109C : List ColumnInfo := [(32,0,4125,0,7)]
def g2109A : List (List Nat) := [[],[50],[64],[64,50]]
def g2109D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g2109L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g2109D7)
  | _ => emptyPacking
def g2109I (_ _ : Nat) : Option (Nat × Nat) := none
def g2109 : Forest := ⟨2109,7,fun i => g2109Y[i]?.getD (0,0),g2109C,g2109A,g2109L,g2109I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109P7_0 : block g2109 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2109B7 : block g2109 7 0 1=true := g2109P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109T : checkedTables g2109 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2109 0 0 0 = true)
  · exact (rfl : block g2109 1 0 0 = true)
  · exact (rfl : block g2109 2 0 0 = true)
  · exact (rfl : block g2109 3 0 0 = true)
  · exact (rfl : block g2109 4 0 0 = true)
  · exact (rfl : block g2109 5 0 0 = true)
  · exact (rfl : block g2109 6 0 0 = true)
  · exact g2109B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109G : graphValid g2109 (boundsBefore K2107) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2109 : Lower true (varsX 2109) (graphGoal 2109) 8 := lower_forest (g:=g2109) (i:=0) (hints:=140806342311940) (before_sound K2107 V2107) g2109G g2109T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2109 := extendKnown K2107 8 [(2109,[]),(2110,[16,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2109 : Known true K2109 := extend_ok (m:=2109) V2107 low2109 (by decide +kernel)
def sliceTile (w : Nat) : Sig := BitVec.ofNat 512 (w * cube6 0)
abbrev PriorSlice := Nat × Nat × Nat × List Nat
def priorMove (code : Nat) : Move :=
  let i := code % 16
  let j := code % 128 / 16
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  if code < 128 then swapRows code else
  if code < 256 then (a &&& ~~~b, ~~~a &&& b, Fin.ofNat 512 (1 <<< j)) else
  if code < 272 then (zero,a,Fin.ofNat 512 (1 <<< i)) else
  if code < 288 then (~~~a,zero,Fin.ofNat 512 (1 <<< i)) else
  (~~~a,a,Fin.ofNat 512 (1 <<< i))
def signedFreeWord (base : List Sig) (v : Sig) :=
  freeWord base v || freeWord base (neg v)
theorem signedFreeWordAvailable {base v} (h : signedFreeWord base v=true) :
    Available true (base.map observe) (observe v) := by
  simp only [signedFreeWord,Bool.or_eq_true] at h
  rcases h with yes|yes
  · exact freeWord_ok yes
  · have invok := avail_inv (u:=true) rfl (freeWord_ok (u:=true) yes)
    simpa only [obs_neg,inv_inv'] using invok
def checkPriorSlice (K : List (Nat × Nat)) (c : PriorSlice) : Bool :=
  let tag := c.2.2.1
  let ms := c.2.2.2.map priorMove
  let v := movedWord ms graph
  let G := graphGoal tag
  K.contains (tag,c.2.1) && (movedWord ms (sliceTile c.1)==one) &&
    (vars 63).all (fun a => signedFreeWord (varsX tag) (movedWord ms a)) &&
    properB v && (v==G || v==neg G)
theorem priorSliceSound {K} (known : Known true K) {c : PriorSlice}
    (checked : checkPriorSlice K c=true) : Slice true (vars 63) graph (sliceTile c.1) c.2.1 := by
  let tag := c.2.2.1
  let ms := c.2.2.2.map priorMove
  let v := movedWord ms graph
  change ((((K.contains (tag,c.2.1) && (movedWord ms (sliceTile c.1)==one)) &&
    (vars 63).all (fun a => signedFreeWord (varsX tag) (movedWord ms a))) &&
    properB v) && (v==graphGoal tag || v==neg (graphGoal tag)))=true at checked
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq,List.all_eq_true] at checked
  obtain ⟨⟨⟨⟨member,dom⟩,free⟩,properV⟩,goal⟩:=checked
  have observed (a : Sig) : restrictRows (movedRow ms) (observe a)=observe (movedWord ms a) := by
    rw [moved_eq_rename,observe_rename]
  have low:=known (tag,c.2.1) member
  refine ⟨movedRow ms,varsX tag,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,dom,bit_one]
  · intro a ha
    rw [observed]
    exact signedFreeWordAvailable (free a ha)
  · rw [observed]
    exact observe_proper (proper_of v properV)
  · intro p bank path haveGoal
    rw [observed] at haveGoal
    change Available true bank (observe v) at haveGoal
    apply low p bank path
    rcases goal with eq|eq
    · rwa [eq] at haveGoal
    · rw [eq,obs_neg] at haveGoal
      simpa only [inv_inv'] using avail_inv (u:=true) rfl haveGoal

def priorRows : List PriorSlice := [(0xffffffff,9,47,[16,84,261]),
  (0xffff0000ffff,9,47,[16,33,260]),
  (0x5555555555555555,9,2107,[32,33,256,289,290,291,292,293]),
  (0xff00ff00ff00ff00,9,61,[33,66,67,275,288,289,290,292,293]),
  (0xffff0000ffff0000,9,47,[16,49,276,288,289,290,291,293]),
  (0xffffffff00000000,9,47,[16,33,50,84,277,288,289,290,291,292]),
  (0xf0f0f0f0f0f0f0f,8,2095,[33,66,67,84,258,288,289,291,292,293]),
  (0x3333333333333333,8,2095,[65,67,257,288,290,291,292,293]),
  (0xcccccccccccccccc,8,2095,[16,65,66,67,84,273]),
  (0xf0f0f0f0f0f0f0f0,8,2095,[16,66,67,274]),
  (0xffff,7,15,[260,261]),
  (0xff0000000000ff,7,15,[67,259,212]),
  (0x5050a0a05050a0a,7,15,[66,67,84,258,192,292]),
  (0xc0c03030c0c0303,7,15,[66,67,84,258,193]),
  (0xc0cc0c00c0cc0c0,7,15,[65,66,67,84,273,194,288,290,291,293]),
  (0xf0f000000000f0f,7,15,[66,67,258,212]),
  (0x1111111122222222,7,15,[65,66,67,257,208,293]),
  (0x3030303003030303,7,15,[65,66,67,257,210]),
  (0x30303030c0c0c0c0,7,15,[66,67,274,209,288,289,291,292]),
  (0x3333000000003333,7,15,[65,66,67,257,212]),
  (0x5500005555000055,7,15,[64,65,66,67,84,256,195]),
  (0x5500550000550055,7,15,[64,65,66,67,256,211]),
  (0x55005500aa00aa00,7,15,[67,275,208,288,289,290,292]),
  (0x5500aa005500aa00,7,15,[67,84,275,192,288,289,290,293]),
  (0x5555000000005555,7,15,[64,65,66,67,256,212]),
  (0xaaaa00000000aaaa,7,15,[64,65,66,67,272,212,289,290,291,292,293]),
  (0xcc0000cccc0000cc,7,15,[65,66,67,84,273,195,288,290,291,292,293]),
  (0xcccc00000000cccc,7,15,[65,66,67,273,212,288,290,291,292,293]),
  (0xf000f00000f000f0,7,15,[66,67,274,211,288,289,291,292,293]),
  (0xf0f000000000f0f0,7,15,[66,67,274,212,288,289,291,292,293]),
  (0xff0000000000ff00,7,15,[67,275,212,288,289,290,292,293]),
  (0xffff000000000000,7,15,[276,277,288,289,290,291]),
  (0xaa55aa55,6,45,[33,50,84,176,261]),
  (0xc3c3c3c3,6,45,[32,33,84,161,261]),
  (0xaa550000aa55,6,45,[33,50,176,260]),
  (0xc3c30000c3c3,6,45,[32,33,161,260]),
  (0x50a050a50a050a0,6,45,[32,33,50,84,176,210,291,293]),
  (0xa0a0505a0a05050,6,45,[33,50,83,84,192,210,293]),
  (0xc030c03c030c030,6,45,[32,33,50,84,177,210,293]),
  (0xc0c0c0c30303030,6,45,[33,84,161,209,290]),
  (0xf000f000f000f00,6,45,[33,67,258,275]),
  (0x1111888811118888,6,45,[144,192,292]),
  (0x1122448811224488,6,45,[32,49,176,193,291,292]),
  (0x3300330033003300,6,45,[67,257,275]),
  (0x4444444444444444,6,45,[16,65,66,67,256,273]),
  (0x4444888811112222,6,45,[32,33,50,83,84,192,209,292]),
  (0x5005a00a5005a00a,6,45,[32,49,178,192,292]),
  (0x5050505050505050,6,45,[16,66,67,256,274]),
  (0x9090090990900909,6,45,[144,194]),
  (0x9999000000009999,6,45,[84,144,212]),
  (0x9999000099990000,6,45,[144,276]),
  (0xa5a5a5a500000000,6,45,[33,84,160,277]),
  (0xcc00cc0000330033,6,45,[32,33,50,84,177,209]),
  (0xcc3300000000cc33,6,45,[32,33,50,84,177,212]),
  (0xcc33cc3300000000,6,45,[32,33,50,84,177,277]),
  (0xcccc000000003333,6,45,[32,33,50,83,84,193,209]),
  (0xf00f0000f00f0000,6,45,[32,49,178,276]),
  (0xf0f0000000000f0f,6,45,[32,49,83,84,194,210]),
  (0xff00ff,5,29,[32,49,259,261]),
  (0xffff00,5,43,[16,49,50,83,84,195,261,288,289,290,291]),
  (0xff00ff0,5,43,[82,83,84,178,261,288,289,290,292]),
  (0x33333333,5,29,[257,261]),
  (0x3333cccc,5,43,[81,82,84,193,261,288,289,290,291]),
  (0x5555aaaa,5,2075,[48,49,50,67,192,261,288,289,290,291]),
  (0x66666666,5,43,[80,33,82,83,84,144,261,288,290,291,292]),
  (0xaaaaaaaa,5,2075,[32,49,272,261]),
  (0xcccccccc,5,43,[16,33,84,273,261]),
  (0xf0f00f0f,5,43,[16,49,50,83,84,194,261,288,289,290,291,292]),
  (0xf0f0f0f0,5,2075,[274,261]),
  (0xff00ff00,5,43,[50,84,275,261]),
  (0xff000000ff,5,29,[32,33,50,84,259,260]),
  (0xff0000ff00,5,43,[16,50,83,84,260,211,288,289,290,291]),
  (0xf0f00000f0f,5,29,[33,84,258,260]),
  (0xf0f0000f0f0,5,43,[82,84,260,210,288,289,290,291]),
  (0xaaaa0000aaaa,5,2075,[32,33,50,84,272,260]),
  (0xcccc00003333,5,43,[16,50,83,84,260,209,288,289,290,291,293]),
  (0xcccc0000cccc,5,2075,[33,84,273,260]),
  (0xf0f00000f0f0,5,43,[16,274,260]),
  (0xff000000ff00,5,43,[50,275,260]),
  (0xf000f00f000f0,5,2075,[50,259,210,288,289,290,292]),
  (0x3300cc003300cc,5,2075,[49,50,84,259,193,288,289,290,293]),
  (0xaa005500aa0055,5,2075,[49,50,84,259,192,288,289,290,292,293]),
  (0xaa00aa00550055,5,2075,[50,259,208,288,289,290,292,293]),
  (0xaa00aaaa00aa00,5,29,[16,272,211,289,290,291,292]),
  (0xaaaa0000aaaa00,5,29,[16,33,84,272,195,289,290,291,293]),
  (0xcc00cc00330033,5,43,[16,50,84,259,209,288,289,290,292,293]),
  (0xcc00cc00cc00cc,5,43,[16,33,67,84,273,259]),
  (0xf0000f00f0000f,5,43,[16,49,50,259,194,288,289,290,292,293]),
  (0xf000f000f000f0,5,43,[16,67,274,259]),
  (0xff000000ff0000,5,43,[16,49,50,259,276,288,289,290,293]),
  (0xff00ff00000000,5,43,[16,50,84,259,277,288,289,290,292]),
  (0x505050550505050,5,29,[16,256,210,293]),
  (0x505505005055050,5,29,[16,84,256,194,292]),
  (0x550055005500550,5,29,[16,83,84,256,178,291]),
  (0x606060606060606,5,29,[32,82,83,84,144,258,289]),
  (0xa0a0a0a0a0a0a0a,5,43,[32,66,67,84,272,258]),
  (0xc0c0c0c03030303,5,2075,[258,209,288,289,291,292,293]),
  (0xc0c0c0c0c0c0c0c,5,43,[33,66,67,84,273,258,288,291,292,293]),
  (0xc0c0c0cc0c0c0c0,5,29,[273,210,288,290,291,292]),
  (0xcc00cc00cc00cc0,5,29,[83,84,273,178,288,290,292,293]),
  (0xf00000f0f00000f,5,2075,[49,84,258,195,288,289,291,292,293]),
  (0xf0f00000f0f0000,5,2075,[49,84,258,276,288,289,291,293]),
  (0xf0f0f0f00000000,5,43,[84,258,277,288,289,291,292]),
  (0x1111111144444444,5,29,[16,33,256,209,293]),
  (0x1111222211112222,5,29,[32,50,84,257,192,292]),
  (0x1111444411114444,5,29,[16,33,84,256,193,292]),
  (0x1144114411441144,5,29,[16,33,83,84,256,177,291]),
  (0x1212121212121212,5,29,[32,82,83,84,257,160,290]),
  (0x2222222222222222,5,43,[32,65,66,67,272,257]),
  (0x3030303030303030,5,43,[33,66,67,257,274,288,291,292,293]),
  (0x3030c0c03030c0c0,5,29,[33,84,274,193,288,289,291,293]),
  (0x3333000033330000,5,43,[33,257,276,288,290,291,293]),
  (0x3333333300000000,5,2075,[33,50,257,277,288,290,291,292]),
  (0x3c3c00003c3c0000,5,43,[81,83,161,276,289]),
  (0x3c3c3c3c00000000,5,43,[81,83,84,161,277,290]),
  (0x5500550055005500,5,2075,[32,33,83,84,256,275,289,290,292,293]),
  (0x5555000055550000,5,2075,[32,33,84,256,276,289,290,291,293]),
  (0x5555555500000000,5,2075,[32,33,256,277,289,290,291,292]),
  (0x55aa55aa00000000,5,43,[80,81,82,83,84,176,277,291]),
  (0x6600660066006600,5,29,[32,83,84,144,275,288,290,292,293]),
  (0xcc00cc0033003300,5,2075,[50,275,209]),
  (0xcccc0000cccc0000,5,29,[32,84,273,276,288,290,291,293]),
  (0xf0000f00f0000f00,5,2075,[49,50,84,275,194]),
  (0xf0f0f0f000000000,5,29,[32,33,274,277,288,289,291,292]),
  (0xff000000ff000000,5,29,[33,50,84,275,276,288,289,290,293]),
  (0xff00ff0000000000,5,29,[33,50,275,277,288,289,290,292]),
  (0xaaaa,4,7,[48,49,50,272,260,261]),
  (0xcccc,4,7,[49,50,273,260,261]),
  (0xf0f0,4,7,[50,274,260,261]),
  (0xff00,4,7,[275,260,261]),
  (0xf000f0,4,7,[50,67,274,259,261]),
  (0xf00f00,4,7,[178,194,261,291]),
  (0x3c003c0,4,7,[50,67,161,177,261,291]),
  (0xa500a50,4,7,[50,67,160,176,261,290]),
  (0xc0cc0c0,4,7,[49,50,273,194,261,292]),
  (0x22222222,4,7,[48,65,50,67,272,257,261]),
  (0x5500aa00,4,7,[275,192,261,292]),
  (0xcc330000,4,7,[177,276,261]),
  (0xcc000000cc,4,7,[49,50,67,84,273,259,260]),
  (0xa0a00000a0a,4,7,[48,49,66,84,272,258,260]),
  (0x30300000c0c0,4,7,[50,274,260,209,293]),
  (0xf00f00000000,4,7,[178,260,277]),
  (0xa0a00000a0a00,4,7,[48,49,66,84,272,258,195,292]),
  (0xf000000f00000,4,7,[259,276,210,293]),
  (0x3300cc00000000,4,7,[259,193,277,292]),
  (0x88004400880044,4,7,[49,50,67,84,273,259,192]),
  (0xaa0000000000aa,4,7,[48,49,50,67,272,259,212]),
  (0xaa000000550000,4,7,[259,276,208]),
  (0xaa005500000000,4,7,[259,192,277]),
  (0xcc000000330000,4,7,[259,276,209]),
  (0xf0000f00000000,4,7,[259,194,277]),
  (0xff000000000000,4,7,[259,276,277]),
  (0x404040440404040,4,7,[48,65,50,67,256,273,210,293]),
  (0x404080804040808,4,7,[49,66,84,273,258,192,292]),
  (0x440044004400440,4,7,[48,65,50,83,256,273,178,291]),
  (0x50005000a000a00,4,7,[50,67,258,275,208,293]),
  (0x5050a0a00000000,4,7,[50,258,192,277,292]),
  (0x600060006000600,4,7,[49,66,83,84,144,258,275,289]),
  (0x808020208080202,4,7,[48,49,66,84,272,258,193]),
  (0xc00000c0c00000c,4,7,[49,66,84,273,258,195]),
  (0xc000c0003000300,4,7,[50,67,258,275,209]),
  (0xc0c000003030000,4,7,[50,258,276,209]),
  (0xc0c00000c0c0000,4,7,[49,66,84,273,258,276]),
  (0xc0c030300000000,4,7,[50,258,193,277]),
  (0xf00000f00000000,4,7,[50,258,195,277]),
  (0xf0f000000000000,4,7,[50,258,276,277]),
  (0x1010101020202020,4,7,[49,66,257,274,208,293]),
  (0x1010404010104040,4,7,[48,49,66,84,256,274,193,292]),
  (0x1040104010401040,4,7,[48,49,66,83,84,256,274,177,291]),
  (0x1200120012001200,4,7,[49,66,83,84,257,160,275,290]),
  (0x3000030030000300,4,7,[49,50,67,84,257,275,194]),
  (0x3000300000300030,4,7,[49,66,257,274,211]),
  (0x3030030300000000,4,7,[49,50,257,194,277]),
  (0x3030303000000000,4,7,[49,66,257,274,277]),
  (0x3333000000000000,4,7,[49,50,257,276,277]),
  (0x4444000000004444,4,7,[48,65,50,67,256,273,212]),
  (0x5000005050000050,4,7,[48,49,66,84,256,274,195]),
  (0x5500000055000000,4,7,[48,49,50,67,84,256,275,276]),
  (0x5500550000000000,4,7,[48,49,50,67,256,275,277]),
  (0x5555000000000000,4,7,[48,49,50,256,276,277])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem priorRowsValid : priorRows.all (checkPriorSlice K2109)=true := by decide +kernel
theorem signedDomainPrices (c : PriorSlice) (hc : c ∈ priorRows) :
    Slice true (vars 63) graph (sliceTile c.1) c.2.1 := by
  exact priorSliceSound V2109 (List.all_eq_true.mp priorRowsValid c hc)


end PriorLibrary
def forestRecord (tab : Packing) (_raw i : Nat) : Nat := tab.2.2.2.2.2.2.2 i
def storedDepth (_g : Forest) (depth : Nat) := depth
def readNode (g : Forest) (k i : Nat) : Nat × List Decor × List Decor :=
  let raw := wiresOf g
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*storedDepth g depth
  let width := len+raw.length+depth
  let recp := forestRecord (g.levels k) raw.length i
  let stored := recp &&& ((1 <<< len)-1)
  let ops := stored
  let bank := decodeBank depth ops raw
  (ops,bank,selectLive (recp >>> len) bank)

def getFieldV (x pos width : Nat) := (x >>> pos) &&& ((1 <<< width)-1)
def chosenSteps (bank : List Decor) (ops paid : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let more := chosenSteps bank (ops >>> 10) (paid >>> 1) n
    if paid &&& 1 == 0 then more else
      (getFieldV ops 8 2,(bank.getD (ops &&& 15) defaultDecor).1,
        (bank.getD (getFieldV ops 4 4) defaultDecor).1) :: more

def triTile (w : Nat) : Sig := BitVec.ofNat 512 (w * (natLimbs [0x1000000000000,0x10000000000000001,0x10000,0x100000000,0x1000000000000,0x10000000000000001]))

def triMove (p : Nat) (w : Sig) :=
  if p=1 then movedWord ([swapRows 33, swapRows 84].reverse) w else
  w

def buildRule (g : Forest) (ops d : Nat) (bank : List Decor) (idx paid : Nat) : Option BoundPool :=
  (g.cols[idx]?).bind fun ci =>
    materialize g.mode (vars g.mask) (chosenSteps bank ops paid d) (triTile ci.1) ci.2.2.2.2

theorem buildRule_sound (g : Forest)
    (cols : ∀ ci ∈ g.cols, Slice g.mode (vars g.mask) (targetOf g) (triTile ci.1) ci.2.2.2.2)
    {i ops depth bank paid c} (h : buildRule g ops depth bank i paid = some c) :
    ValidPool g.mode (vars g.mask) (targetOf g) c := by
  unfold buildRule at h
  cases e : g.cols[i]? with
  | none => simp [e] at h
  | some ci =>
    simp only [e,Option.bind_some] at h
    apply materialize_sound _ h
    exact cols ci (List.mem_of_getElem? e)

def getPairs (data : Nat → Nat) (w v : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | n+1,pos =>
    let x := packedAt data pos (w+v)
    (x &&& ((1 <<< w)-1),x >>> w) :: getPairs data w v n (pos+w+v)

def forceDatum {α : Type} : Nat → (Nat → α) → α
  | 0, next => next 0
  | n+1, next => next (n+1)

def readSortedHints (data : Nat → Nat) (dict cw d gapBits : Nat) :
    Nat → Nat → Nat → List (Nat × Nat)
  | 0,_,_ => []
  | left+1,st,first =>
    forceDatum st fun pos => forceDatum first fun base =>
    forceDatum (packedAt data pos 32) fun head =>
    forceDatum (Nat.log2 (head ^^^ (head+1))) fun ones =>
    forceDatum (base+(ones <<< gapBits)+packedAt data (pos+ones+1) gapBits) fun key =>
    forceDatum (packedAt data (dict+key*(cw+d)) (cw+d)) fun pair =>
      (pair &&& ((1 <<< cw)-1),pair >>> cw) ::
        readSortedHints data dict cw d gapBits left (pos+ones+1+gapBits) (key+1)

def promoteHints {α : Type} (a b : Nat) (xs : List α) : List α :=
  let rec collect : List α → Nat → List α → List α → List α → List α
    | [],_,first,second,other => first ++ second ++ other.reverse
    | x::tail,i,first,second,other =>
      if i=a then collect tail (i+1) [x] second other
      else if i=b then collect tail (i+1) first [x] other
      else collect tail (i+1) first second (x::other)
  collect xs 0 [] [] []


def triUnpack (v width : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => (v &&& 255, (v >>> 8) &&& ((1 <<< (width-8))-1)) ::
     triUnpack (v >>> width) width n
def forestHints (tab : Packing) (_raw i : Nat) : List (Nat × Nat) :=
  let (num,d,_,_,_,_,_,f) := tab
  let v := f (num+i)
  triUnpack (v >>> 6) (8+d) (v &&& 63)

def stateSet (g : Forest) (k i : Nat) := (readNode g k i).2.2.map Prod.fst

def linkedSet (g : Forest) (k : Nat) (pair : Nat × Nat) : Option (List Sig) :=
  if pair.1 < (g.levels k).1 then some ((stateSet g k pair.1).map (triMove pair.2)) else none
def OrbitSound (g : Forest) : Prop := ∀ k i p, i < (g.levels k).1 →
  Impossible g.mode (targetOf g) k (stateSet g k i).toFinset →
  Impossible g.mode (targetOf g) k ((stateSet g k i).map (triMove p)).toFinset
theorem linkedSet_sound (g : Forest) (k : Nat) (hs : OrbitSound g)
    (earlier : ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset)
    {pair out} (h : linkedSet g k pair = some out) :
    Impossible g.mode (targetOf g) k out.toFinset := by
  unfold linkedSet at h
  split at h
  next ok => cases h; exact hs k _ _ ok (earlier _ ok)
  next bad => contradiction

def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  decide values.Nodup && !(values.contains (targetOf g)) &&
    (if k=0 then true else testAll (k,ws.length,ws,preCov g.mode ws,rules,ls) ws)

theorem nodeVerified_sound (g : Forest) (k i : Nat)
    (samples : properPairs (targetOf g) (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2))
    (cols : ∀ ci ∈ g.cols, Slice g.mode (vars g.mask) (targetOf g) (triTile ci.1) ci.2.2.2.2)
    (names : OrbitSound g)
    (prior : k>0 → ∀ j < (g.levels (k-1)).1, Impossible g.mode (targetOf g) (k-1) (stateSet g (k-1) j).toFinset)
    (checked : nodeVerified g k i = true) : Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [nodeVerified,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.contains_eq_mem] at checked
  have hN := checked.1.1
  have hT : targetOf g ∉ stateSet g k i := by simpa [stateSet] using checked.1.2
  by_cases h0 : k=0
  · subst k
    intro t lo h
    have ht : t=0 := by omega
    subst t
    generalize he : (stateSet g 0 i).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact hT (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  apply node_sound (raw:=vars g.mask) samples _ hN hT _ _ (by simpa only [h0,if_false] using checked.2)
  · intro v hv
    apply decode_faithful _ _ _ _ _ (wires_faithful g) v
    exact (selectLive_sub _ _).subset hv
  · intro p hp
    obtain ⟨⟨a,b⟩,_,h⟩ := List.mem_filterMap.mp hp
    exact buildRule_sound g cols h
  · intro tag xs hx
    have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using hx
    obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
    exact linkedSet_sound g _ names (prior (by omega)) h


def block (g : Forest) (k start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => nodeVerified g k (start+n) && block g k start n
theorem block_at {g k start n} (h : block g k start n=true) (j : Nat) (lo : start≤j) (hi : j<start+n) :
    nodeVerified g k j=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block,Bool.and_eq_true] at h
    by_cases eq : j=start+n
    · simpa [eq] using h.1
    · exact ih h.2 (by omega)
theorem block_merge {g k start a b} (h : block g k start a=true)
    (h' : block g k (start+a) b=true) : block g k start (a+b)=true := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    simp only [block,Bool.and_eq_true] at h'
    simp only [Nat.add_succ,block,Bool.and_eq_true]
    exact ⟨by simpa [Nat.add_assoc] using h'.1,ih h'.2⟩

def checkedTables (g : Forest) (top : Nat) :=
  ∀ k ≤ top, block g k 0 (g.levels k).1 = true

def SlicePrices (g : Forest) : Prop := ∀ ci ∈ g.cols,
  Slice g.mode (vars g.mask) (targetOf g) (triTile ci.1) ci.2.2.2.2
theorem triangle_all (g : Forest) (top : Nat) (prices : SlicePrices g) (syms : OrbitSound g)
    (samples : properPairs (targetOf g) (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2))
    (rows : checkedTables g top) :
    ∀ k ≤ top, ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  intro k
  induction k with
  | zero =>
    intro hk i hi
    exact nodeVerified_sound g 0 i samples prices syms (by omega) (block_at (rows 0 hk) i (by omega) (by simpa only [Nat.zero_add] using hi))
  | succ k ih =>
    intro hk i hi
    exact nodeVerified_sound g _ i samples prices syms (fun _ => by simpa using ih (by omega))
      (block_at (rows _ hk) i (by omega) (by simpa only [Nat.zero_add] using hi))

def lanePlace (v : Nat) (upper : Nat) := 2^153*upper+v
def combineLanes {α : Type} (f : α → Bits) : List α → Nat
  | [] => 0
  | x::xs => lanePlace (f x).toNat (combineLanes f xs)
def units : Nat → Nat
  | 0 => 0
  | n+1 => lanePlace 1 (units n)
theorem laneSmall (x : Bits) : x.toNat < 2^153 :=
  lt_trans x.isLt (by decide +kernel)
theorem place_and (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u &&& lanePlace b.toNat v = lanePlace (a &&& b).toNat (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_and,Nat.testBit_and]
theorem place_or (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ||| lanePlace b.toNat v = lanePlace (a ||| b).toNat (u ||| v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_or,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_or,Nat.testBit_or]
theorem place_xor (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ^^^ lanePlace b.toNat v = lanePlace (a ^^^ b).toNat (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_xor,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<153 <;> simp only [h,ite_true,ite_false,BitVec.toNat_xor,Nat.testBit_xor]
theorem lanes_and {α} (f g : α → Bits) (xs) :
    combineLanes f xs &&& combineLanes g xs = combineLanes (fun x => f x &&& g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_and,ih]
theorem lanes_or {α} (f g : α → Bits) (xs) :
    combineLanes f xs ||| combineLanes g xs = combineLanes (fun x => f x ||| g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_or,ih]
theorem lanes_xor {α} (f g : α → Bits) (xs) :
    combineLanes f xs ^^^ combineLanes g xs = combineLanes (fun x => f x ^^^ g x) xs := by
  induction xs with
  | nil => simp [combineLanes]
  | cons a xs ih => simp only [combineLanes,place_xor,ih]
def fullMarks (r packed : Nat) := ((packed+r) >>> 152) &&& r
theorem unit_bit (n i : Nat) (hi : i<n) : (units n).testBit (153*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [units,lanePlace,Nat.testBit_two_pow_mul_add _ (by decide +kernel : 1 < 2^153)]
    cases i with
    | zero => simp
    | succ i =>
      have di : 153*(i+1)-153=153*i := by omega
      have ge : ¬153*(i+1)<153 := by omega
      simp only [ge,ite_false,di]
      exact ih _ (by omega)
set_option maxRecDepth 8192 in
theorem guardBit (a : Bits) : (a.toNat+1).testBit 152 = (a==BitVec.allOnes 152) := by
  by_cases h : a=BitVec.allOnes 152
  · subst a
    decide +kernel
  · have lim := a.isLt
    have ne : a.toNat ≠ 2^152-1 := by
      intro eq
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_allOnes] using eq
    have lt : a.toNat+1<2^152 := by omega
    rw [Nat.testBit_eq_false_of_lt lt]
    exact (beq_eq_false_iff_ne.mpr h).symm

set_option maxRecDepth 8192 in
theorem mark_at {α} (f : α → Bits) (xs : List α) (i : Nat) (hi : i<xs.length) :
    (fullMarks (units xs.length) (combineLanes f xs)).testBit (153*i) =
      (f xs[i]==BitVec.allOnes 152) := by
  simp only [fullMarks,Nat.testBit_and,Nat.testBit_shiftRight,unit_bit _ _ hi,Bool.and_true]
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [combineLanes,List.length_cons,units,lanePlace]
    have sum (u v x : Nat) : 2^153*u+x+(2^153*v+1)=2^153*(u+v)+(x+1) := by omega
    rw [sum,Nat.testBit_two_pow_mul_add _ (show (f a).toNat+1<2^153 from by have := (f a).isLt; omega)]
    have hi' : i < xs.length+1 := hi
    cases i with
    | zero => simpa using guardBit (f a)
    | succ i =>
      have ge : ¬153*(i+1)+152<153 := by omega
      have di : 153*(i+1)+152-153=153*i+152 := by omega
      simp only [ge,ite_false,di,List.getElem_cons_succ]
      apply ih i (by omega)


abbrev PackedSig := Nat × Nat
abbrev PackedCov := Nat × Nat × Nat

def packedSig {α} (s : α → Signals) (xs : List α) : PackedSig :=
  (combineLanes (fun x => (s x).1) xs,combineLanes (fun x => (s x).2) xs)
def packedCov {α} (c : α → Cov) (xs : List α) : PackedCov :=
  (combineLanes (fun x => (c x).1) xs,combineLanes (fun x => (c x).2.1) xs,
   combineLanes (fun x => (c x).2.2) xs)
def packedColumn (d : Bool) (a : PackedSig) :=
  if d then a.1 ^^^ (a.1 &&& a.2) else a.1 ^^^ a.2

theorem xor_meet (a b : Bits) : a ^^^ (a &&& b) = a &&& ~~~b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem packed_column {α} (s : α → Signals) (xs : List α) (d : Bool) :
    packedColumn d (packedSig s xs) = combineLanes (fun x => column d (s x)) xs := by
  cases d <;> simp only [packedColumn,packedSig,column,Bool.false_eq_true,ite_false,ite_true,lanes_and,lanes_xor,xor_meet]

def packedOp (op : Nat) (a b : PackedSig) : PackedSig :=
  if op=0 then (a.1 &&& b.1,a.2 &&& b.2) else if op=1 then (a.1 ||| b.1,a.2 ||| b.2)
  else if op=2 then (a.1 ^^^ (a.1 &&& b.1),a.2 ^^^ (a.2 &&& b.2))
  else (b.1 ^^^ (b.1 &&& a.1),b.2 ^^^ (b.2 &&& a.2))
theorem packed_op {α} (a b : α → Decor) (xs : List α) (op : Nat) :
    packedOp op (packedSig (fun x => (a x).2) xs) (packedSig (fun x => (b x).2) xs) =
    packedSig (fun x => (dbin op (a x) (b x)).2) xs := by
  by_cases h0 : op=0
  · simp only [packedOp,h0,ite_true,packedSig,lanes_and,dbin,bv]
  by_cases h1 : op=1
  · simp [packedOp,h1,packedSig,lanes_or,dbin,bv]
  by_cases h2 : op=2
  · simp [packedOp,h2,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv]
  · have e (x y : Bits) : ~~~x &&& y = y &&& ~~~x := BitVec.and_comm _ _
    simp only [packedOp,h0,h1,h2,ite_false,packedSig,lanes_and,lanes_xor,xor_meet,dbin,bv,e]

def takePacked (c : PackedCov) (a b : Nat) (ka kb : Bool) :=
  let without1 := fun w => c.1 ^^^ (c.1 &&& (c.2.1 &&& w))
  let without2 := c.1 ^^^ (c.1 &&& ((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b))))
  if ka then (if kb then c.1 else without1 b)
  else if kb then without1 a else without2

theorem takePacked_ok {α} (c : α → Cov) (a b : α → Bits) (xs : List α) (ka kb : Bool) :
    takePacked (packedCov c xs) (combineLanes a xs) (combineLanes b xs) ka kb =
    combineLanes (fun x => restCov (c x) (a x) (b x) ka kb) xs := by
  cases ka <;> cases kb <;>
    simp only [takePacked,packedCov,lanes_and,lanes_or,lanes_xor,xor_meet,restCov,takeOne,takeTwo,
      Bool.false_eq_true,ite_false,ite_true]

def contextWire (c : NodeContext) (i : Nat) := c.2.2.1.getD i defaultDecor
def checkAt (c : NodeContext) (i j op : Nat) (ka kb : Bool) :=
  let a := contextWire c i
  let b := contextWire c j
  evalMove c op a b (dbin op a b) ka kb
def combField (c : NodeContext) (d ka kb : Bool) (op i j : Nat) :=
  let a := contextWire c i
  let b := contextWire c j
  restCov c.2.2.2.1.1 (column d a.2) (column d b.2) ka kb |||
    column d (dbin op a b).2

def onMarks {α : Type} (f : α → Bool) (mask : Nat) : List α → Bool
  | [] => true
  | x::xs => if mask=0 then true else
    ((mask &&& 1 == 0) || f x) && onMarks f (mask >>> 153) xs
theorem marked_ok {α} (f : α → Bool) (mask : Nat) (xs : List α) (i : Nat) (hi : i<xs.length)
    (bitOn : mask.testBit (153*i)=true) (ok : onMarks f mask xs=true) : f xs[i]=true := by
  induction xs generalizing mask i with
  | nil => simp at hi
  | cons x xs ih =>
    have ne : mask≠0 := by intro e; simp [e] at bitOn
    simp only [onMarks,ne,ite_false,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    cases i with
    | zero =>
      have nonzero : mask &&& 1 ≠ 0 := by
        intro he
        have at0 := congrArg (fun n : Nat => n.testBit 0) he
        simp only [Nat.testBit_and] at at0
        change mask.testBit 0=true at bitOn
        simp [bitOn] at at0
      exact ok.1.resolve_left nonzero
    | succ i =>
      apply ih (mask:=mask >>> 153) (i:=i) (by simpa using hi) _ ok.2
      simpa only [Nat.testBit_shiftRight,Nat.mul_succ,Nat.add_comm] using bitOn

abbrev Batch := Nat × Nat × Nat × List PackedSig × PackedCov
def makeBatch (k n : Nat) (xs : List NodeContext) : Batch :=
  (k,n,units xs.length,(List.range n).map (fun i => packedSig (fun c => (contextWire c i).2) xs),
    packedCov (fun c => c.2.2.2.1.1) xs)
def laneWire (b : Batch) (i : Nat) := b.2.2.2.1.getD i (0,0)
theorem laneWire_at (k n) (xs) {i : Nat} (h : i<n) :
    laneWire (makeBatch k n xs) i = packedSig (fun c => (contextWire c i).2) xs := by
  simp [laneWire,makeBatch,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,h]

theorem masked_comp (d x : Sig) : masked d (neg x) = d ^^^ masked d x := by
  apply bit_ext
  intro r
  simp only [masked,neg,bit,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_xor,r.isLt,decide_true,Bool.true_and]
  cases d.getLsbD r.val <;> cases x.getLsbD r.val <;> rfl
def constantLoss (p : Decor → Bool) (a : Decor) (keep : Bool) :=
  if keep then 0 else (p a).toNat
theorem lossBound (p : Decor → Bool) (ws : List Decor) (a : Decor) (keep : Bool) :
    ws.countP p ≤ (delOne ws a keep).countP p + constantLoss p a keep := by
  cases keep
  · simp only [delOne,Bool.false_eq_true,ite_false,constantLoss,List.countP_erase]
    split
    next h => simp [h.2]; omega
    next => omega
  · simp [delOne,constantLoss]

theorem keptCount (p : Decor → Bool) (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    ws.countP p - constantLoss p a ka - constantLoss p b kb ≤
    (delTwo ws a b ka kb).countP p := by
  have h1 := lossBound p ws a ka
  have h2 := lossBound p (delOne ws a ka) b kb
  simp only [delTwo]
  omega

noncomputable def force {β : Type} (n : Nat) (f : Nat → β) : β := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
theorem force_eq {β : Type} (n : Nat) (f : Nat → β) : force n f = f n := by cases n <;> rfl
noncomputable def forceMap {α β : Type} (f : α → Nat) (l : List α) : (List Nat → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => force (f a) fun x => ih fun xs => k (x::xs)) l
theorem forceMap_eq {α β : Type} (f : α → Nat) (l : List α) (k : List Nat → β) : forceMap f l k = k (l.map f) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change force (f a) (fun x => forceMap f l fun xs => k (x::xs)) = _
    rw [force_eq,ih]
    rfl
def nmask (d : Nat) (a : Sig) : Nat := Nat.land a.toNat d
noncomputable def anyEq (m : Nat) (l : List Nat) : Bool := List.rec false (fun v _ ih => or (Nat.beq m v) ih) l
def nconst (d m : Nat) : Bool := or (Nat.beq m 0) (Nat.beq m d)
noncomputable def navail (u : Bool) (d : Nat) (pm : List Nat) (m : Nat) : Bool :=
  or (or (nconst d m) (anyEq m pm)) (and u (anyEq (Nat.xor d m) pm))
theorem nmask_eq (d a : Sig) : nmask d.toNat a = (masked d a).toNat := (BitVec.toNat_and _ _).symm
theorem beq_toNat (a b : Sig) : Nat.beq a.toNat b.toNat = (a==b) := by
  rw [Bool.eq_iff_iff,Nat.beq_eq,beq_iff_eq]
  exact BitVec.toNat_inj
theorem nconst_eq (d a : Sig) : nconst d.toNat (nmask d.toNat a) = isMaskedConstant d a := by
  rw [nmask_eq]
  have e : Nat.beq (masked d a).toNat 0 = (masked d a == zero) := by
    have z0 : zero.toNat=0 := by simp [zero]
    rw [←beq_toNat,z0]
  rw [nconst,e,beq_toNat]
  rfl
theorem anyEq_eq (x d : Sig) (pool : List Sig) : anyEq x.toNat (pool.map (nmask d.toNat)) = (pool.map (masked d)).any (fun v => v==x) := by
  induction pool with
  | nil => rfl
  | cons a l ih =>
    change or (Nat.beq x.toNat (nmask d.toNat a)) (anyEq x.toNat (l.map (nmask d.toNat))) = _
    rw [ih,nmask_eq,beq_toNat,List.map_cons,List.any_cons,Bool.beq_comm]
theorem navail_eq (u : Bool) (d a : Sig) (pool : List Sig) :
    navail u d.toNat (pool.map (nmask d.toNat)) (nmask d.toNat a) = availableB u d pool a := by
  have x : Nat.xor d.toNat (masked d a).toNat = (masked d (neg a)).toNat := by
    rw [masked_comp]
    exact (BitVec.toNat_xor _ _).symm
  rw [navail,nconst_eq,nmask_eq,x,anyEq_eq,anyEq_eq]
  simp only [availableB,isMaskedConstant]
def unav (u : Bool) (p : BoundPool) (w : Decor) : Nat := cond (availableB u p.domain p.wires w.1) 0 1
def slowCost (u : Bool) (p : BoundPool) (ws : List Decor) (k : Nat) (a b : Decor) (op : Nat) (ka kb : Bool) : Bool :=
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let cm := ws.countP const - constantLoss const a ka - constantLoss const b kb + (isMaskedConstant p.domain z).toNat
  (((ws.map (unav u p)).sum == cond ka 0 (unav u p a) + cond kb 0 (unav u p b)) &&
    decide (k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+cm)) &&
    (availableB u p.domain p.wires z || (availableB u p.domain p.wires a.1 && availableB u p.domain p.wires b.1))
def zN (op x y : Nat) : Nat := cond (Nat.beq op 0) (Nat.land x y) (cond (Nat.beq op 1) (Nat.lor x y)
  (cond (Nat.beq op 2) (Nat.xor x (Nat.land x y)) (Nat.xor y (Nat.land x y))))
theorem zN_eq (op : Nat) (d a b : Sig) : zN op (nmask d.toNat a) (nmask d.toNat b) = nmask d.toNat (bin op a b) := by
  have tn (x y : Sig) : Nat.land x.toNat y.toNat = (x &&& y).toNat := (BitVec.toNat_and x y).symm
  have tx (x y : Sig) : Nat.xor x.toNat y.toNat = (x ^^^ y).toNat := (BitVec.toNat_xor x y).symm
  have tor (x y : Sig) : Nat.lor x.toNat y.toNat = (x ||| y).toNat := (BitVec.toNat_or x y).symm
  simp only [nmask_eq]
  unfold zN
  by_cases h0 : op=0
  · subst h0
    change Nat.land _ _ = _
    rw [tn]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,ite_true,BitVec.getLsbD_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  by_cases h1 : op=1
  · subst h1
    change Nat.lor _ _ = _
    rw [tor]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,Nat.one_ne_zero,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_or]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e0 : Nat.beq op 0=false := Bool.eq_false_iff.mpr (fun h => h0 (Nat.eq_of_beq_eq_true h))
  have e1 : Nat.beq op 1=false := Bool.eq_false_iff.mpr (fun h => h1 (Nat.eq_of_beq_eq_true h))
  by_cases h2 : op=2
  · subst h2
    change Nat.xor _ (Nat.land _ _) = _
    rw [tn,tx]
    congr 1
    apply bit_ext
    intro r
    simp only [masked,bin,bit,OfNat.ofNat_ne_zero,OfNat.ofNat_ne_one,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
    cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
  have e2 : Nat.beq op 2=false := Bool.eq_false_iff.mpr (fun h => h2 (Nat.eq_of_beq_eq_true h))
  rw [e0,e1,e2]
  change Nat.xor _ (Nat.land _ _) = _
  rw [tn,tx]
  congr 1
  apply bit_ext
  intro r
  simp only [masked,bin,bit,h0,h1,h2,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]
  cases a.getLsbD r.val <;> cases b.getLsbD r.val <;> cases d.getLsbD r.val <;> rfl
def nloss (d x : Nat) (keep : Bool) : Nat := cond keep 0 (cond (nconst d x) 1 0)
theorem nloss_eq (d : Sig) (a : Decor) (keep : Bool) :
    nloss d.toNat (nmask d.toNat a.1) keep = constantLoss (fun w : Decor => isMaskedConstant d w.1) a keep := by
  rw [nloss,nconst_eq,constantLoss]
  cases keep
  · cases isMaskedConstant d a.1 <;> rfl
  · rfl
abbrev QS := Nat × Nat × Nat × Nat × Nat × List Nat × List Nat × Bool
noncomputable def quickSpec (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) : QS :=
  let d := p.domain.toNat
  let ms := ws.map (fun w : Decor => nmask d w.1)
  (d,ms.countP (nconst d),p.bound,Nat.add k p.paid,(ms.map fun m => cond (navail u d (p.wires.map (nmask d)) m) 0 1).sum,ms,p.wires.map (nmask d),u)
noncomputable def forceBool {β : Type} (b : Bool) (f : Bool → β) : β := Bool.rec (f false) (f true) b
noncomputable def forcePool {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (p : BoundPool) (f : QS → β) : β :=
  force p.domain.toNat fun d => forceMap (nmask d) p.wires fun pm => forceMap (fun w : Decor => nmask d w.1) ws fun ms =>
  force (ms.countP (nconst d)) fun c => force p.bound fun l => force (Nat.add k p.paid) fun t =>
  force (ms.map fun m => cond (navail u d pm m) 0 1).sum fun v => forceBool u fun u => f (d,c,l,t,v,ms,pm,u)
theorem forcePool_eq {β : Type} (u k ws p) (f : QS → β) : forcePool u k ws p f = f (quickSpec u k ws p) := by
  have e (b : Bool) (f : Bool → β) : forceBool b f = f b := by cases b <;> rfl
  simp only [forcePool,force_eq,forceMap_eq,e]
  rfl
noncomputable def forcePools {β : Type} (u : Bool) (k : Nat) (ws : List Decor) (ps : List BoundPool) : (List QS → β) → β :=
  List.rec (fun f => f []) (fun p _ ih f => forcePool u k ws p fun q => ih fun qs => f (q::qs)) ps
theorem forcePools_eq {β : Type} (u k ws ps) (f : List QS → β) : forcePools u k ws ps f = f (ps.map (quickSpec u k ws)) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    change forcePool u k ws p (fun q => forcePools u k ws ps fun qs => f (q::qs)) = _
    rw [forcePool_eq,ih]
    rfl
def kwN (v : Nat) : Nat :=
  let n := v % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
abbrev Lane := NodeContext × Nat × Nat × List QS × List Nat × Nat
noncomputable def laneOf (c : NodeContext) : Lane :=
  let ws := c.2.2.1.map (fun w : Decor => w.1.toNat)
  (c,c.2.2.1.length,cond c.2.2.2.1.2 4 2,c.2.2.2.2.1.map (quickSpec c.2.2.2.1.2 (c.1-1) c.2.2.1),ws,(ws.map kwN).sum)
noncomputable def forceLanes {β : Type} (cs : List NodeContext) : (List Lane → β) → β :=
  List.rec (fun f => f []) (fun c _ ih f => force c.2.2.1.length fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
    forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
    forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => ih fun ys => f ((c,n,l,qs,ws,t)::ys)) cs
theorem forceLanes_eq {β : Type} (cs) (f : List Lane → β) : forceLanes cs f = f (cs.map laneOf) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    change force c.2.2.1.length (fun n => force (cond c.2.2.2.1.2 4 2) fun l =>
      forceMap (fun w : Decor => w.1.toNat) c.2.2.1 fun ws => force (ws.map kwN).sum fun t =>
      forcePools c.2.2.2.1.2 (c.1-1) c.2.2.1 c.2.2.2.2.1 fun qs => forceLanes cs fun ys => f ((c,n,l,qs,ws,t)::ys)) = _
    rw [force_eq,force_eq,forceMap_eq,force_eq,forcePools_eq,ih]
    rfl
noncomputable def fastCost (s : QS) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (s.2.2.2.2.2.1.getD i 0) fun x => force (s.2.2.2.2.2.1.getD j 0) fun y =>
  let av := navail s.2.2.2.2.2.2.2 s.1 s.2.2.2.2.2.2.1
  let hi := Nat.add s.2.2.1 (Nat.sub (Nat.sub s.2.1 (nloss s.1 x ka)) (nloss s.1 y kb))
  let lo := s.2.2.2.1
  and (Nat.beq s.2.2.2.2.1 (Nat.add (cond ka 0 (cond (av x) 0 1)) (cond kb 0 (cond (av y) 0 1))))
  (cond (Nat.ble (Nat.succ lo) hi)
    (force (zN op x y) fun z => or (av z) (and (Nat.ble (Nat.add lo 2) hi) (and (av x) (av y))))
    (cond (Nat.ble lo hi) (nconst s.1 (zN op x y)) false))
theorem spec_get {d : Nat} (ws : List Decor) (i : Nat) (hd : nmask d zero=0) :
    (ws.map (fun w : Decor => nmask d w.1)).getD i 0 = nmask d (ws.getD i defaultDecor).1 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none => exact hd.symm
  | some v => rfl
theorem fast_slow {u k p ws i j op ka kb} (h : fastCost (quickSpec u k ws p) i j op ka kb=true) :
    slowCost u p ws k (ws.getD i defaultDecor) (ws.getD j defaultDecor) op ka kb=true := by
  have z0 : nmask p.domain.toNat zero=0 := by
    have : zero.toNat=0 := by simp [zero]
    simp [nmask,this]
  have su : (((ws.map (fun w : Decor => nmask p.domain.toNat w.1)).map fun m => cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) m) 0 1).sum) =
      (ws.map (unav u p)).sum := by
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro w _
    change cond (navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat)) (nmask p.domain.toNat w.1)) 0 1 = _
    rw [navail_eq]
    rfl
  simp only [fastCost,quickSpec,force_eq,spec_get _ _ z0,su,List.countP_map,Function.comp_def,nconst_eq] at h
  generalize ws.getD i defaultDecor=a at h ⊢
  generalize ws.getD j defaultDecor=b at h ⊢
  replace h : and (Nat.beq (ws.map (unav u p)).sum (Nat.add (cond ka 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) 0 1)) (cond kb 0 (cond ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)) 0 1))))
   (cond (Nat.ble (Nat.succ (Nat.add k p.paid)) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb))))
    (or ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) (and (Nat.ble (Nat.add (Nat.add k p.paid) 2) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (and ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat a.1)) ((navail u p.domain.toNat (p.wires.map (nmask p.domain.toNat))) (nmask p.domain.toNat b.1)))))
    (cond (Nat.ble (Nat.add k p.paid) (Nat.add p.bound (Nat.sub (Nat.sub (ws.countP (fun w : Decor => isMaskedConstant p.domain w.1)) (nloss p.domain.toNat (nmask p.domain.toNat a.1) ka)) (nloss p.domain.toNat (nmask p.domain.toNat b.1) kb)))) (nconst p.domain.toNat (zN op (nmask p.domain.toNat a.1) (nmask p.domain.toNat b.1))) false)) = true := h
  rw [zN_eq,nconst_eq,navail_eq,navail_eq,navail_eq,nloss_eq,nloss_eq] at h
  have ca : isMaskedConstant p.domain (bin op a.1 b.1)=true → availableB u p.domain p.wires (bin op a.1 b.1)=true := by
    intro zc
    simp only [availableB,isMaskedConstant,Bool.or_eq_true] at zc ⊢
    exact Or.inl (Or.inl zc)
  simp only [Nat.add_eq,Nat.sub_eq,Nat.succ_eq_add_one,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨hu,h⟩ := h
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨hu,?_⟩,?_⟩
  all_goals
    generalize ws.countP (fun w => isMaskedConstant p.domain w.1) - constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) a ka -
      constantLoss (fun w : Decor => isMaskedConstant p.domain w.1) b kb = c at h ⊢
    generalize isMaskedConstant p.domain (bin op a.1 b.1)=r at h ca ⊢
    generalize availableB u p.domain p.wires (bin op a.1 b.1)=q at h ca ⊢
    cases h1 : Nat.ble (k+p.paid+1) (p.bound+c)
    · rw [h1] at h
      cases h2 : Nat.ble (k+p.paid) (p.bound+c)
      · simp [h2] at h
      · have := Nat.ble_eq.mp h2
        simp only [h2,cond_true,cond_false] at h
        subst h
        rw [ca rfl]
        simp <;> omega
    · rw [h1] at h
      have l1 := Nat.ble_eq.mp h1
      simp only [cond_true,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at h
      rcases h with rfl | ⟨l2,ha,hb⟩
      · simp <;> omega
      · first
        | (have : (!q).toNat ≤ 1 := Bool.toNat_le _
           omega)
        | simp [ha,hb]

theorem anyEq_iff (m : Nat) (l : List Nat) : anyEq m l=true ↔ m ∈ l := by
  induction l with
  | nil => simp [anyEq]
  | cons a l ih =>
    change or (Nat.beq m a) (anyEq m l)=true ↔ _
    rw [Bool.or_eq_true,ih,Nat.beq_eq,List.mem_cons]
noncomputable def linkAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  force (l.2.2.2.2.1.getD i 0) fun x => force (l.2.2.2.2.1.getD j 0) fun y => force (zN op x y) fun z =>
  Option.rec false (fun ys => forceMap (fun v => v) ys fun ys =>
    and (anyEq z ys) (and (l.2.2.2.2.1.all fun v => or (and (not ka) (Nat.beq v x)) (or (and (not kb) (Nat.beq v y)) (anyEq v ys)))
      (ys.all fun v => or (Nat.beq v z) (and (and (or ka (not (Nat.beq v x))) (or kb (not (Nat.beq v y)))) (anyEq v l.2.2.2.2.1)))))
    (fl (Nat.add (kwN z) (Nat.sub (Nat.sub l.2.2.2.2.2 (cond ka 0 (kwN x))) (cond kb 0 (kwN y)))))
theorem keySet_sum (xs : List Sig) : keySet xs = (xs.map keyWord).sum := by
  have go (a : Nat) : xs.foldl (fun v x => v+keyWord x) a = a+(xs.map keyWord).sum := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]
  exact (go 0).trans (Nat.zero_add _)
theorem delTwo_sum (f : Decor → Nat) {ws : List Decor} {a b : Decor} (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) (ka kb : Bool) :
    ((delTwo ws a b ka kb).map f).sum = (ws.map f).sum - (cond ka 0 (f a)) - (cond kb 0 (f b)) := by
  have er {l : List Decor} {x : Decor} (hx : x ∈ l) : (l.map f).sum = f x + ((l.erase x).map f).sum := by
    have := ((List.perm_cons_erase hx).map f).sum_eq
    rwa [List.map_cons,List.sum_cons] at this
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  have e1 := er ha
  have e2 := er hb
  have e3 := er hm
  cases ka <;> cases kb <;> simp only [delTwo,delOne,Bool.false_eq_true,ite_true,ite_false,cond_true,cond_false] <;> omega
theorem fastCost_good {u p k ws a b op ka kb} (ha : a∈ws) (hb : b∈ws) (ne : a≠b) (al : allowedB u op=true)
    (h : slowCost u p ws k a b op ka kb=true) :
    scalarPoolCut u p k ((delTwo ws a b ka kb).map Prod.fst) (movedChoice op a b)=true := by
  let const := fun w : Decor => isMaskedConstant p.domain w.1
  let z := bin op a.1 b.1
  let rest := delTwo ws a b ka kb
  have ck := keptCount const ws a b ka kb
  change ws.countP const - constantLoss const a ka - constantLoss const b kb ≤ rest.countP const at ck
  simp only [slowCost,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨hu,hc⟩,hz⟩ := h
  have sum := delTwo_sum (unav u p) ha hb ne ka kb
  rw [hu] at sum
  have zs : ((delTwo ws a b ka kb).map (unav u p)).sum=0 := by omega
  have hs : (rest.map Prod.fst).all (availableB u p.domain p.wires)=true := by
    apply List.all_eq_true.mpr
    intro _ hm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    have v := List.sum_eq_zero_iff.mp zs _ (List.mem_map_of_mem hw)
    cases e : availableB u p.domain p.wires w.1
    · simp [unav,e] at v
    · rfl
  have opOK : (!(!availableB u p.domain p.wires z) || choiceOK u p.domain p.wires (movedChoice op a b))=true := by
    simp only [Bool.or_eq_true,Bool.and_eq_true] at hz
    rcases hz with hz | ⟨x,y⟩
    · simp [z,hz]
    · simp [choiceOK,movedChoice,x,y,al]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat < p.bound+(ws.countP const - constantLoss const a ka -
        constantLoss const b kb+(isMaskedConstant p.domain z).toNat) at hc
  dsimp only [rest] at hs
  have ez : choiceVal (movedChoice op a b)=z := rfl
  simp only [scalarPoolCut,ez,hs,opOK,Bool.and_true,decide_eq_true_eq,List.countP_cons,
      List.countP_map,Function.comp_def]
  change k+p.paid+(!availableB u p.domain p.wires z).toNat <
      p.bound+(rest.countP const + if isMaskedConstant p.domain z then 1 else 0)
  cases hc' : isMaskedConstant p.domain z <;> simp [hc'] at hc ⊢ <;> omega

theorem zN_full (op : Nat) (a b : Sig) : zN op a.toNat b.toNat = (bin op a b).toNat := by
  have e (v : Sig) : nmask one.toNat v = v.toNat := by
    rw [nmask_eq]
    congr 1
    exact BitVec.and_allOnes
  have := zN_eq op one a b
  rwa [e,e,e] at this
theorem getW (ws : List Decor) (i : Nat) :
    (ws.map (fun w : Decor => w.1.toNat)).getD i 0 = (ws.getD i defaultDecor).1.toNat := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? with
  | none =>
    have z0 : zero.toNat=0 := by simp [zero]
    exact z0.symm
  | some v => rfl
theorem wire_ne {c : NodeContext} {i j} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) : (contextWire c i).1 ≠ (contextWire c j).1 := by
  have gi : contextWire c i = c.2.2.1[i] := by simp [contextWire,List.getD_eq_getElem?_getD,hi]
  have gj : contextWire c j = c.2.2.1[j] := by simp [contextWire,List.getD_eq_getElem?_getD,hj]
  rw [gi,gj]
  intro e
  apply hij
  apply (List.Nodup.getElem_inj_iff nd (hi:=by simpa using hi) (hj:=by simpa using hj)).mp
  simpa using e
theorem link_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) (h : linkAt fl (laneOf c) i j op ka kb=true) :
    (c.2.2.2.2.2 (keySet (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))).any (sameWords
      (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst))=true := by
  have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
    simp [contextWire,List.getD_eq_getElem?_getD,ht]
  have hne := wire_ne nd hi hj hij
  have ha := mem i hi
  have hb := mem j hj
  have hab : contextWire c i ≠ contextWire c j := fun e => hne (congrArg Prod.fst e)
  have kv (v : Sig) := kept_value nd ha hb ka kb v
  have sum := delTwo_sum (fun w : Decor => keyWord w.1) ha hb hab ka kb
  have wi : contextWire c i = c.2.2.1.getD i defaultDecor := rfl
  have wj : contextWire c j = c.2.2.1.getD j defaultDecor := rfl
  simp only [linkAt,laneOf,force_eq,getW,←wi,←wj,zN_full] at h
  generalize contextWire c i=a at *
  generalize contextWire c j=b at *
  change Option.rec false _ (fl (keyWord (bin op a.1 b.1)+(((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum -
    (cond ka 0 (keyWord a.1)) - (cond kb 0 (keyWord b.1)))))=true at h
  have tot : ((c.2.2.1.map (fun w : Decor => w.1.toNat)).map kwN).sum = (c.2.2.1.map (fun w : Decor => keyWord w.1)).sum := by
    rw [List.map_map]
    rfl
  rw [tot,←sum] at h
  have tag : keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst) =
      keyWord (bin op a.1 b.1)+((delTwo c.2.2.1 a b ka kb).map (fun w : Decor => keyWord w.1)).sum := by
    rw [keySet_sum,List.map_cons,List.sum_cons,List.map_map]
    rfl
  rw [←tag] at h
  generalize keySet (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst)=t at h ⊢
  cases hf : fl t with
  | none => simp [hf] at h
  | some ys =>
    obtain ⟨xs,hx,rfl⟩ := hfl t ys hf
    rw [hf] at h
    simp only [forceMap_eq,List.map_id',Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,anyEq_iff,Nat.beq_eq,Bool.not_eq_true'] at h
    obtain ⟨h1,h2,h3⟩ := h
    have back {v : Sig} (hv : v.toNat ∈ xs.map BitVec.toNat) : v ∈ xs := by
      obtain ⟨w,hw,e⟩ := List.mem_map.mp hv
      exact BitVec.toNat_inj.mp e ▸ hw
    apply List.any_eq_true.mpr
    refine ⟨xs,hx,?_⟩
    simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq]
    constructor
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact back h1
      · obtain ⟨hw,va,vb⟩ := (kv v).mp hv
        obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hw
        rcases h2 _ (List.mem_map_of_mem hm) with ⟨x,y⟩ | ⟨x,y⟩ | x
        · rcases va with va | va
          · exact absurd (BitVec.toNat_inj.mp y) va
          · simp [va] at x
        · rcases vb with vb | vb
          · exact absurd (BitVec.toNat_inj.mp y) vb
          · simp [vb] at x
        · exact back x
    · intro v hv
      rcases h3 _ (List.mem_map_of_mem hv) with x | ⟨⟨x,y⟩,m⟩
      · exact List.mem_cons.mpr (Or.inl (BitVec.toNat_inj.mp x))
      · refine List.mem_cons_of_mem _ ((kv v).mpr ⟨?_,?_,?_⟩)
        · obtain ⟨w,hw,e⟩ := List.mem_map.mp m
          exact BitVec.toNat_inj.mp e ▸ List.mem_map_of_mem hw
        · rcases x with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
        · rcases y with x | x
          · exact Or.inr x
          · refine Or.inl fun e => ?_
            subst e
            simp at x
noncomputable def fallbackAt (fl : Nat → Option (List Nat)) (l : Lane) (i j op : Nat) (ka kb : Bool) : Bool :=
  or (and (and (Nat.ble (Nat.succ i) l.2.1) (and (Nat.ble (Nat.succ j) l.2.1) (and (Nat.ble (Nat.succ op) l.2.2.1) (not (Nat.beq i j)))))
    (or (l.2.2.2.1.any fun s => fastCost s i j op ka kb) (linkAt fl l i j op ka kb))) (checkAt l.1 i j op ka kb)
theorem fallback_sound {c : NodeContext} {fl i j op ka kb} (nd : (c.2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ xs ∈ c.2.2.2.2.2 tag, ys=xs.map BitVec.toNat)
    (h : fallbackAt fl (laneOf c) i j op ka kb=true) :
    checkAt c i j op ka kb=true := by
  simp only [fallbackAt,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨⟨hi,hj,ho,hn⟩,h | h⟩ | h
  · have hi := Nat.ble_eq.mp hi
    have hj := Nat.ble_eq.mp hj
    have ho := Nat.ble_eq.mp ho
    change Nat.succ i ≤ c.2.2.1.length at hi
    change Nat.succ j ≤ c.2.2.1.length at hj
    change Nat.succ op ≤ cond c.2.2.2.1.2 4 2 at ho
    have al : allowedB c.2.2.2.1.2 op=true := by
      cases hu : c.2.2.2.1.2 <;> simp [hu] at ho <;> simp [allowedB] <;> omega
    have mem (t) (ht : t<c.2.2.1.length) : contextWire c t ∈ c.2.2.1 := by
      simp [contextWire,List.getD_eq_getElem?_getD,ht]
    obtain ⟨_,hm,ok⟩ := List.any_eq_true.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    have hne := wire_ne nd hi hj (fun e => by simp [e] at hn)
    have closed := fastCost_good (mem i hi) (mem j hj) (fun e => hne (congrArg Prod.fst e)) al (fast_slow ok)
    have cut : c.2.2.2.2.1.any (fun p => scalarPoolCut c.2.2.2.1.2 p (c.1-1)
        ((delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst)
        (movedChoice op (contextWire c i) (contextWire c j)))=true :=
      List.any_eq_true.mpr ⟨p,hp,closed⟩
    simp only [checkAt,evalMove,closeChild,cut,Bool.or_true]
    repeat' split
    all_goals rfl
  · have cut := link_sound nd hfl (Nat.ble_eq.mp hi) (Nat.ble_eq.mp hj) (fun e => by simp [e] at hn) h
    simp only [checkAt,evalMove,closeChild,cut,Bool.true_or]
    repeat' split
    all_goals rfl
  · exact h
def swapIdx (v t : Nat) : Nat := cond (Nat.beq t (v &&& 15)) (v >>> 4) (cond (Nat.beq t (v >>> 4)) (v &&& 15) t)
def validSwap (v : Nat) : Bool := and (Nat.ble ((v &&& 15)+1) (v >>> 4)) (Nat.ble ((v >>> 4)+1) 9)
set_option maxRecDepth 8192 in
theorem swap_table : ∀ v : Fin 144, validSwap v.val=true → ∀ t : Fin 9, swapIdx v.val t.val<9 ∧
    wordMove (swapRows v.val) (inputs.getD t.val zero) = inputs.getD (swapIdx v.val t.val) zero := by decide +kernel
theorem swap_input {v t : Nat} (hv : validSwap v=true) (ht : t<9) : swapIdx v t<9 ∧
    wordMove (swapRows v) (inputs.getD t zero) = inputs.getD (swapIdx v t) zero := by
  have lt : v<144 := by
    simp only [validSwap,Bool.and_eq_true,Nat.ble_eq,Nat.shiftRight_eq_div_pow] at hv
    omega
  exact swap_table ⟨v,lt⟩ hv ⟨t,ht⟩
def idxOf (perm : List Nat) (t : Nat) : Nat := perm.foldl (fun t v => swapIdx v t) t
theorem idx_move {perm : List Nat} (ok : perm.all validSwap=true) {t : Nat} (ht : t<9) :
    movedWord (perm.map swapRows).reverse (inputs.getD t zero) = inputs.getD (idxOf perm t) zero := by
  rw [movedWord,List.foldr_reverse,List.foldl_map]
  induction perm generalizing t with
  | nil => rfl
  | cons v perm ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨lt,e⟩ := swap_input ok.1 ht
    rw [List.foldl_cons,e,ih ok.2 lt]
    rfl
noncomputable def decodeN : Nat → Nat → List Nat → List Nat
  | 0,_,ws => ws
  | n+1,bits,ws => force (zN ((bits >>> 8) &&& 3) (ws.getD (bits &&& 15) 0) (ws.getD ((bits >>> 4) &&& 15) 0))
      fun z => decodeN n (bits >>> 10) (ws++[z])
theorem decodeN_eq (F : Sig → Nat) (F0 : F zero=0) (Fb : ∀ op a b, F (bin op a b)=zN op (F a) (F b))
    (n bits : Nat) (ds : List Decor) :
    (decodeBank n bits ds).map (fun w => F w.1) = decodeN n bits (ds.map fun w => F w.1) := by
  have gd (ds : List Decor) (i : Nat) : (ds.map fun w => F w.1).getD i 0 = F (ds.getD i defaultDecor).1 := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases ds[i]? with
    | none => exact F0.symm
    | some v => rfl
  induction n generalizing bits ds with
  | zero => rfl
  | succ n ih =>
    rw [decodeN,force_eq,decodeBank,ih,gd,gd,←Fb,List.map_append]
    rfl
theorem selectLive_map {α β : Type} (f : α → β) (bits : Nat) (ws : List α) :
    (selectLive bits ws).map f = selectLive bits (ws.map f) := by
  induction ws generalizing bits with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,selectLive,selectLive]
    split
    · rw [List.map_cons,ih]
    · exact ih _
noncomputable def fastState (g : Forest) (k i : Nat) (perm : List Nat) : List Nat :=
  let raw := (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat
  let (_,depth,_,_,_,_,_,data) := g.levels k
  let len := 10*depth
  force (forestRecord (g.levels k) (selected g.mask).length i) fun rec =>
  selectLive (rec >>> len) (decodeN depth (rec &&& ((1 <<< len)-1)) raw)
theorem fastState_eq (g : Forest) (k i : Nat) {perm : List Nat} (ok : perm.all validSwap=true) :
    fastState g k i perm = ((stateSet g k i).map (movedWord (perm.map swapRows).reverse)).map BitVec.toNat := by
  let ms := (perm.map swapRows).reverse
  let F (a : Sig) : Nat := (movedWord ms a).toNat
  have F0 : F zero=0 := by
    change (movedWord ms zero).toNat=0
    rw [moved_eq_rename,(rename_constants _).1]
    simp [zero]
  have Fb (op a b) : F (bin op a b)=zN op (F a) (F b) := by
    change (movedWord ms (bin op a b)).toNat = zN op (movedWord ms a).toNat (movedWord ms b).toNat
    rw [zN_full,moved_eq_rename,rename_bin,moved_eq_rename,moved_eq_rename]
  have raw : (wiresOf g).map (fun w => F w.1) = (selected g.mask).map fun e => (inputs.getD (idxOf perm e.1) zero).toNat := by
    simp only [wiresOf,rawDecor,List.map_map]
    apply List.map_congr_left
    rintro ⟨j,a⟩ hm
    obtain ⟨hj,rfl⟩ := selected_entry hm
    exact congrArg BitVec.toNat (idx_move ok hj)
  have len : (wiresOf g).length = (selected g.mask).length := by simp [wiresOf,rawDecor]
  unfold fastState stateSet readNode
  rcases g.levels k with ⟨a,depth,b,c,d,e,f,data⟩
  simp only [force_eq,storedDepth,len]
  rw [List.map_map,List.map_map,selectLive_map,←raw,←decodeN_eq F F0 Fb]
  rfl

def flOf (g : Forest) (k : Nat) : Nat → Option (List Nat) := fun tag =>
   (((g.index k tag).bind (linkedSet g (k-1))).map (List.map BitVec.toNat))

noncomputable def batchMove (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) (ka kb : Bool) :=
  let (k,n,r,_,cov) := b
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  if len>k then true else
    let a := laneWire b i
    let b' := laneWire b j
    let z := packedOp op a b'
    let mask := fullMarks r (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b') ka kb ||| packedColumn (!u) z)
    onMarks (fun c => fallbackAt fl c i j op ka kb) mask xs

theorem batchMove_at {fl u} (k n) (xs : List NodeContext) {i j op : Nat} {ka kb}
    (hi : i<n) (hj : j<n) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (pass : batchMove fl u (makeBatch k n xs) (xs.map laneOf) i j op ka kb=true) :
    checkAt xs[q] i j op ka kb=true := by
  let len := 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1))
  have eval : checkAt xs[q] i j op ka kb =
      if len>k then true else if combField xs[q] (!u) ka kb op i j != BitVec.allOnes 152 then true
      else if !properB (dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1 ||
        xs[q].2.2.1.any (fun v => v.1==(dbin op (contextWire xs[q] i) (contextWire xs[q] j)).1)
      then true else closeChild u xs[q].2.2.2.2.1 xs[q].2.2.2.2.2 (k-1)
        ((delTwo xs[q].2.2.1 (contextWire xs[q] i) (contextWire xs[q] j) ka kb).map Prod.fst)
        (movedChoice op (contextWire xs[q] i) (contextWire xs[q] j)) := by
    simp only [checkAt,evalMove,budget,arity,mode,len,combField] <;> rfl
  by_cases small : len>k
  · simp [eval,small]
  · let r := units xs.length
    let a := laneWire (makeBatch k n xs) i
    let b := laneWire (makeBatch k n xs) j
    let cov := packedCov (fun c : NodeContext => c.2.2.2.1.1) xs
    change (if len>k then true else onMarks _ (fullMarks r
       (takePacked cov (packedColumn (!u) a) (packedColumn (!u) b) ka kb |||
        packedColumn (!u) (packedOp op a b))) (xs.map laneOf)) = true at pass
    rw [if_neg small] at pass
    have ca : a = _ := laneWire_at k n xs hi
    have cb : b = _ := laneWire_at k n xs hj
    dsimp only [r,cov] at pass
    rw [ca,cb,packed_op,packed_column,packed_column,packed_column,takePacked_ok,lanes_or] at pass
    by_cases hit : combField xs[q] (!u) ka kb op i j = BitVec.allOnes 152
    · apply fallback_sound nd hfl
      have m := marked_ok _ _ _ q (by simpa using hq) (by
        rw [mark_at _ _ _ hq]
        exact beq_iff_eq.mpr hit) pass
      simpa only [List.getElem_map] using m
    · rw [eval,if_neg small,if_pos (bne_iff_ne.mpr hit)]


noncomputable def batchPair (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i j op : Nat) :=
  let f := batchMove fl u b xs i j op
  f false false && f true false && f false true && f true true
noncomputable def batchRow (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) (i : Nat) (js : List Nat) :=
    js.all (fun j => (opsOf u).all (batchPair fl u b xs i j))
noncomputable def batchRows (fl : Nat → Option (List Nat)) (u : Bool) (b : Batch) (xs : List Lane) : List Nat → Bool
  | [] => true
  | i::js => batchRow fl u b xs i js && batchRows fl u b xs js

theorem batchRows_at {fl u} (k n) (xs : List NodeContext) {q : Nat} (hq : q<xs.length)
    (budget : xs[q].1=k) (arity : xs[q].2.1=n) (mode : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (js : List Nat)
    (bounds : ∀ j ∈ js, j<n) (allRows : batchRows fl u (makeBatch k n xs) (xs.map laneOf) js=true) :
    testAll xs[q] (js.map (contextWire xs[q])) = true := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [batchRows,Bool.and_eq_true,batchRow,List.all_eq_true] at allRows
    simp only [List.map_cons,testAll,testRow,Bool.and_eq_true,List.all_eq_true,List.mem_map]
    have hi := bounds i List.mem_cons_self
    refine ⟨?_,ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj)) allRows.2⟩
    rintro _ ⟨j,hj,rfl⟩ op hop
    have hj' := bounds j (List.mem_cons_of_mem _ hj)
    rw [mode] at hop
    have pass := allRows.1 j hj op hop
    have check := @batchMove_at fl u k n xs i j op
    simp only [batchPair,Bool.and_eq_true] at pass
    simp only [testPair,Bool.and_eq_true]
    exact ⟨⟨⟨check hi hj' hq budget arity mode nd hfl pass.1.1.1,check hi hj' hq budget arity mode nd hfl pass.1.1.2⟩,
      check hi hj' hq budget arity mode nd hfl pass.1.2⟩,check hi hj' hq budget arity mode nd hfl pass.2⟩

noncomputable def runBatch (fl : Nat → Option (List Nat)) (u : Bool) (k n : Nat) (xs : List NodeContext) :=
    batchRows fl u (makeBatch k n xs) (xs.map laneOf) (List.range n)
theorem runBatch_at {fl u k n} {xs : List NodeContext} {q} (hq : q<xs.length)
    (hb : xs[q].1=k) (ha : xs[q].2.1=n) (hm : xs[q].2.2.2.1.2=u) (nd : (xs[q].2.2.1.map Prod.fst).Nodup)
    (hfl : ∀ tag ys, fl tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat)
    (hn : xs[q].2.2.1.length=n)
    (pass : runBatch fl u k n xs=true) : testAll xs[q] xs[q].2.2.1=true := by
  have all := batchRows_at k n xs hq hb ha hm nd hfl (List.range n) (fun _ => List.mem_range.mp) pass
  have eq : (List.range n).map (contextWire xs[q]) = xs[q].2.2.1 := by
    apply List.ext_getElem
    · simp [hn]
    · intro i h1 h2
      simp [contextWire,List.getD_eq_getElem?_getD,h2]
  rwa [eq] at all

def contextOf (g : Forest) (k i : Nat) : NodeContext :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList
  (k,ws.length,ws,preCov g.mode ws,rules,ls)



theorem flOf_ok (g : Forest) (k i tag : Nat) (ys) (h : flOf g k tag=some ys) :
    ∃ xs ∈ (contextOf g k i).2.2.2.2.2 tag, ys=xs.map BitVec.toNat := by
  change ∃ xs ∈ ((g.index k tag).bind (linkedSet g (k-1))).toList, _
  unfold flOf at h
  cases e : (g.index k tag).bind (linkedSet g (k-1)) with
  | none => simp [e] at h
  | some xs => exact ⟨xs,by simp [e],(Option.some.inj (by simpa only [e,Option.map_some] using h)).symm⟩

def prelim (T : Sig) (c : NodeContext) :=
  let ws := c.2.2.1.map Prod.fst
  decide ws.Nodup && !(ws.contains T)
theorem from_context (g : Forest) (k i : Nat) :
    nodeVerified g k i = (prelim (targetOf g) (contextOf g k i) &&
      (if k=0 then true else testAll (contextOf g k i) (contextOf g k i).2.2.1)) := rfl

theorem makeBlock {g k start n} (h : ∀ (i : Nat), start ≤ i → i < start + n → nodeVerified g k i = true) :
    block g k start n=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [block,Bool.and_eq_true]
    exact ⟨h _ (by omega) (by omega),ih (fun i le lt => h i le (by omega))⟩

def contexts (g : Forest) (k start n : Nat) :=
  ((List.range n).map (start+·)).map (contextOf g k)
def header (g : Forest) (k start n ar : Nat) :=
  (contexts g k start n).all (fun c => c.2.1==ar && prelim (targetOf g) c)
noncomputable def rowCut (g : Forest) (k start n ar lo len : Nat) :=
  let xs := contexts g k start n
  let b := makeBatch k ar xs
  forceLanes xs fun ys => (List.range len).all (fun d =>
    let i := lo+d
    batchRow (flOf g k) g.mode b ys i (List.range' (i+1) (ar-(i+1))))
theorem rowCut_at {g k start n ar lo len} (h : rowCut g k start n ar lo len=true)
    (i : Nat) (l : lo ≤ i) (r : i < lo+len) :
    batchRow (flOf g k) g.mode (makeBatch k ar (contexts g k start n)) ((contexts g k start n).map laneOf)
      i (List.range' (i+1) (ar-(i+1)))=true := by
  simp only [rowCut,forceLanes_eq] at h
  have ha := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le l] using ha

theorem rowCut_merge {g k start n ar lo a b}
    (h : rowCut g k start n ar lo a=true) (t : rowCut g k start n ar (lo+a) b=true) :
    rowCut g k start n ar lo (a+b)=true := by
  simp only [rowCut,forceLanes_eq]
  apply List.all_eq_true.mpr
  intro j hj
  have jlt := List.mem_range.mp hj
  by_cases first : j<a
  · exact rowCut_at h (lo+j) (by omega) (by omega)
  · exact rowCut_at t (lo+j) (by omega) (by omega)

theorem cutsRun {g k start n ar} (h : rowCut g k start n ar 0 ar=true) :
    runBatch (flOf g k) g.mode k ar (contexts g k start n)=true := by
  let xs := contexts g k start n
  have go (lo num : Nat) (eq : lo+num=ar) :
      batchRows (flOf g k) g.mode (makeBatch k ar xs) (xs.map laneOf) (List.range' lo num)=true := by
    induction num generalizing lo with
    | zero => rfl
    | succ num ih =>
      simp only [List.range'_succ,batchRows,Bool.and_eq_true]
      refine ⟨?_,ih (lo+1) (by omega)⟩
      have ok := rowCut_at h lo (by omega) (by omega)
      simpa only [show ar-(lo+1)=num by omega] using ok
  unfold runBatch
  rw [List.range_eq_range']
  exact go 0 ar (by omega)

theorem cutsBlock {g k start n ar} (hd : header g k start n ar=true)
    (h : rowCut g k start n ar 0 ar=true) : block g k start n=true := by
  apply makeBlock
  intro i lo hi
  let xs := contexts g k start n
  have hm : contextOf g k i ∈ xs := by
    apply List.mem_map.mpr
    exact ⟨i,List.mem_map.mpr ⟨i-start,List.mem_range.mpr (by omega),by omega⟩,rfl⟩
  obtain ⟨q,hq,e⟩ := List.getElem_of_mem hm
  have one := List.all_eq_true.mp hd _ hm
  simp only [Bool.and_eq_true,beq_iff_eq] at one
  have hb : xs[q].1=k := by rw [e]; rfl
  have ha : xs[q].2.1=ar := e ▸ one.1
  have nd : (xs[q].2.2.1.map Prod.fst).Nodup := by
    have p := one.2
    simp only [prelim,Bool.and_eq_true,decide_eq_true_eq] at p
    rw [e]
    exact p.1
  have hfl : ∀ tag ys, flOf g k tag=some ys → ∃ zs ∈ xs[q].2.2.2.2.2 tag, ys=zs.map BitVec.toNat := by
    rw [e]
    exact fun tag ys h => flOf_ok g k i tag ys h
  have hm : xs[q].2.2.2.1.2=g.mode := by rw [e]; rfl
  have hn : xs[q].2.2.1.length=ar := by rw [e]; exact one.1
  rw [from_context,Bool.and_eq_true]
  refine ⟨one.2,?_⟩
  split
  · rfl
  · exact e ▸ runBatch_at hq hb ha hm nd hfl hn (cutsRun h)

def boxes (g : Forest) (k start n ar lo num : Nat) : Nat → Prop
  | 0 => rowCut g k start n ar lo num=true
  | d+1 => boxes g k start n ar lo (num/2) d ∧ boxes g k start n ar (lo+num/2) (num-num/2) d
theorem boxesCut {g k start n ar lo num d} (h : boxes g k start n ar lo num d) :
    rowCut g k start n ar lo num=true := by
  induction d generalizing lo num with
  | zero => exact h
  | succ d ih =>
    have v := rowCut_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self num 2)] using v

def cells (g : Forest) (k start n ar rows : Nat) : Nat → Prop
  | 0 => header g k start n ar=true ∧ boxes g k start n ar 0 ar rows
  | d+1 => cells g k start (n/2) ar rows d ∧ cells g k (start+n/2) (n-n/2) ar rows d
theorem cellsBlock {g k start n ar rows d} (h : cells g k start n ar rows d) :
    block g k start n=true := by
  induction d generalizing start n with
  | zero => exact cutsBlock h.1 (boxesCut h.2)
  | succ d ih =>
    have v := block_merge (ih h.1) (ih h.2)
    simpa only [Nat.add_sub_of_le (Nat.div_le_self n 2)] using v

def triY : Array (Bits × Bits) := #[((bitLimbs [0x7ffff80063ff0fff,0xc07f0ffffc0ff007ffff]),(bitLimbs [0x14aca00021da068e,0xc85704c7544cf0014aca])),((bitLimbs [0xff83fff01f9c3ff100,0x7ffff3803ff01ff83fff]),(bitLimbs [0x558335310a882e4120,0x13aa7294197085583353])),((bitLimbs [0xfffc0fffe01fc1fe00,0x7f80fc003fffffffc0ff]),(bitLimbs [0xa9640bca601281bc48,0x6d1098202e973a9640bc])),((bitLimbs [0xfffff00fffe001ffff,0x8000ffffc0001fffff00]),(bitLimbs [0xfe7bc20473c001d973,0x3020ef3983020fe7bc20])),((bitLimbs [0xffffffe0000,0xffffffffe0000000]),(bitLimbs [0x3040040fbcff3c0080,0x40cbfe33ebc3040040])),((bitLimbs [0xfffffffffff,0xffff0000000000000000]),(bitLimbs [0xc002080fdf7ff1effc,0x7e7c0040000c0c002080])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def triC : List ColumnInfo := [(0xffffffff,0,0,0,9),(0xffff0000ffff,0,0,0,9),(0x5555555555555555,0,0,0,9),(0xff00ff00ff00ff00,0,0,0,9),(0xffff0000ffff0000,0,0,0,9),(0xffffffff00000000,0,0,0,9),(0xf0f0f0f0f0f0f0f,0,0,0,8),(0x3333333333333333,0,0,0,8),(0xcccccccccccccccc,0,0,0,8),(0xf0f0f0f0f0f0f0f0,0,0,0,8),(0xffff,0,0,0,7),(0xff0000000000ff,0,0,0,7),(0x5050a0a05050a0a,0,0,0,7),(0xc0c03030c0c0303,0,0,0,7),(0xc0cc0c00c0cc0c0,0,0,0,7),(0xf0f000000000f0f,0,0,0,7),(0x1111111122222222,0,0,0,7),(0x3030303003030303,0,0,0,7),(0x30303030c0c0c0c0,0,0,0,7),(0x3333000000003333,0,0,0,7),(0x5500005555000055,0,0,0,7),(0x5500550000550055,0,0,0,7),(0x55005500aa00aa00,0,0,0,7),(0x5500aa005500aa00,0,0,0,7),(0x5555000000005555,0,0,0,7),(0xaaaa00000000aaaa,0,0,0,7),(0xcc0000cccc0000cc,0,0,0,7),(0xcccc00000000cccc,0,0,0,7),(0xf000f00000f000f0,0,0,0,7),(0xf0f000000000f0f0,0,0,0,7),(0xff0000000000ff00,0,0,0,7),(0xffff000000000000,0,0,0,7),(0xaa55aa55,0,0,0,6),(0xc3c3c3c3,0,0,0,6),(0xaa550000aa55,0,0,0,6),(0xc3c30000c3c3,0,0,0,6),(0x50a050a50a050a0,0,0,0,6),(0xa0a0505a0a05050,0,0,0,6),(0xc030c03c030c030,0,0,0,6),(0xc0c0c0c30303030,0,0,0,6),(0xf000f000f000f00,0,0,0,6),(0x1111888811118888,0,0,0,6),(0x1122448811224488,0,0,0,6),(0x3300330033003300,0,0,0,6),(0x4444444444444444,0,0,0,6),(0x4444888811112222,0,0,0,6),(0x5005a00a5005a00a,0,0,0,6),(0x5050505050505050,0,0,0,6),(0x9090090990900909,0,0,0,6),(0x9999000000009999,0,0,0,6),(0x9999000099990000,0,0,0,6),(0xa5a5a5a500000000,0,0,0,6),(0xcc00cc0000330033,0,0,0,6),(0xcc3300000000cc33,0,0,0,6),(0xcc33cc3300000000,0,0,0,6),(0xcccc000000003333,0,0,0,6),(0xf00f0000f00f0000,0,0,0,6),(0xf0f0000000000f0f,0,0,0,6),(0xff00ff,0,0,0,5),(0xffff00,0,0,0,5),(0xff00ff0,0,0,0,5),(0x33333333,0,0,0,5),(0x3333cccc,0,0,0,5),(0x5555aaaa,0,0,0,5),(0x66666666,0,0,0,5),(0xaaaaaaaa,0,0,0,5),(0xcccccccc,0,0,0,5),(0xf0f00f0f,0,0,0,5),(0xf0f0f0f0,0,0,0,5),(0xff00ff00,0,0,0,5),(0xff000000ff,0,0,0,5),(0xff0000ff00,0,0,0,5),(0xf0f00000f0f,0,0,0,5),(0xf0f0000f0f0,0,0,0,5),(0xaaaa0000aaaa,0,0,0,5),(0xcccc00003333,0,0,0,5),(0xcccc0000cccc,0,0,0,5),(0xf0f00000f0f0,0,0,0,5),(0xff000000ff00,0,0,0,5),(0xf000f00f000f0,0,0,0,5),(0x3300cc003300cc,0,0,0,5),(0xaa005500aa0055,0,0,0,5),(0xaa00aa00550055,0,0,0,5),(0xaa00aaaa00aa00,0,0,0,5),(0xaaaa0000aaaa00,0,0,0,5),(0xcc00cc00330033,0,0,0,5),(0xcc00cc00cc00cc,0,0,0,5),(0xf0000f00f0000f,0,0,0,5),(0xf000f000f000f0,0,0,0,5),(0xff000000ff0000,0,0,0,5),(0xff00ff00000000,0,0,0,5),(0x505050550505050,0,0,0,5),(0x505505005055050,0,0,0,5),(0x550055005500550,0,0,0,5),(0x606060606060606,0,0,0,5),(0xa0a0a0a0a0a0a0a,0,0,0,5),(0xc0c0c0c03030303,0,0,0,5),(0xc0c0c0c0c0c0c0c,0,0,0,5),(0xc0c0c0cc0c0c0c0,0,0,0,5),(0xcc00cc00cc00cc0,0,0,0,5),(0xf00000f0f00000f,0,0,0,5),(0xf0f00000f0f0000,0,0,0,5),(0xf0f0f0f00000000,0,0,0,5),(0x1111111144444444,0,0,0,5),(0x1111222211112222,0,0,0,5),(0x1111444411114444,0,0,0,5),(0x1144114411441144,0,0,0,5),(0x1212121212121212,0,0,0,5),(0x2222222222222222,0,0,0,5),(0x3030303030303030,0,0,0,5),(0x3030c0c03030c0c0,0,0,0,5),(0x3333000033330000,0,0,0,5),(0x3333333300000000,0,0,0,5),(0x3c3c00003c3c0000,0,0,0,5),(0x3c3c3c3c00000000,0,0,0,5),(0x5500550055005500,0,0,0,5),(0x5555000055550000,0,0,0,5),(0x5555555500000000,0,0,0,5),(0x55aa55aa00000000,0,0,0,5),(0x6600660066006600,0,0,0,5),(0xcc00cc0033003300,0,0,0,5),(0xcccc0000cccc0000,0,0,0,5),(0xf0000f00f0000f00,0,0,0,5),(0xf0f0f0f000000000,0,0,0,5),(0xff000000ff000000,0,0,0,5),(0xff00ff0000000000,0,0,0,5),(0xaaaa,0,0,0,4),(0xcccc,0,0,0,4),(0xf0f0,0,0,0,4),(0xff00,0,0,0,4),(0xf000f0,0,0,0,4),(0xf00f00,0,0,0,4),(0x3c003c0,0,0,0,4),(0xa500a50,0,0,0,4),(0xc0cc0c0,0,0,0,4),(0x22222222,0,0,0,4),(0x5500aa00,0,0,0,4),(0xcc330000,0,0,0,4),(0xcc000000cc,0,0,0,4),(0xa0a00000a0a,0,0,0,4),(0x30300000c0c0,0,0,0,4),(0xf00f00000000,0,0,0,4),(0xa0a00000a0a00,0,0,0,4),(0xf000000f00000,0,0,0,4),(0x3300cc00000000,0,0,0,4),(0x88004400880044,0,0,0,4),(0xaa0000000000aa,0,0,0,4),(0xaa000000550000,0,0,0,4),(0xaa005500000000,0,0,0,4),(0xcc000000330000,0,0,0,4),(0xf0000f00000000,0,0,0,4),(0xff000000000000,0,0,0,4),(0x404040440404040,0,0,0,4),(0x404080804040808,0,0,0,4),(0x440044004400440,0,0,0,4),(0x50005000a000a00,0,0,0,4),(0x5050a0a00000000,0,0,0,4),(0x600060006000600,0,0,0,4),(0x808020208080202,0,0,0,4),(0xc00000c0c00000c,0,0,0,4),(0xc000c0003000300,0,0,0,4),(0xc0c000003030000,0,0,0,4),(0xc0c00000c0c0000,0,0,0,4),(0xc0c030300000000,0,0,0,4),(0xf00000f00000000,0,0,0,4),(0xf0f000000000000,0,0,0,4),(0x1010101020202020,0,0,0,4),(0x1010404010104040,0,0,0,4),(0x1040104010401040,0,0,0,4),(0x1200120012001200,0,0,0,4),(0x3000030030000300,0,0,0,4),(0x3000300000300030,0,0,0,4),(0x3030030300000000,0,0,0,4),(0x3030303000000000,0,0,0,4),(0x3333000000000000,0,0,0,4),(0x4444000000004444,0,0,0,4),(0x5000005050000050,0,0,0,4),(0x5500000055000000,0,0,0,4),(0x5500550000000000,0,0,0,4),(0x5555000000000000,0,0,0,4)]
def triD6 : Array (Array Nat) := #[#[0xc3ee42906187250c51,0xa3b688852087650530,0xc3be4a922197015131,0x2a41,0x0,0x2141]]
private def triD7Page0 : Array Nat := #[0x1478965497014910,0x187d85215760c810,0x14bd94e15760c810,0x14be94e15760c810,0x10fd985da540c810,0x10ff985da540c810,0x10fd985db540c810,0x10ff985db540c810,0x18dd8320d7610810,0x18bd985da4310810,0x14de932097610c10,0x18bc9521d644c810,0x14f59614f7150810,0x10fc976184354810,0x14f59610f7154810,0x10fd9620d7015021,0x18de8798e4358021,0x10fd9620d7095021,0x18f9766004308430,0x147d952117608430,0x14de932117608430,0x147e952117608430,0x14dc936117608430,0x18bf84a117608430,0x18f9766024308430,0x10fd985da5408430,0x10ff985da5408430,0x18dd76a0e5408430,0x10fe985d95210831,0x10fc976026250431,0x10fc976085358031,0x14ed921d47258031]
private def triD7Page1 : Array Nat := #[0x187c879955258031,0x10fc9760a6558031,0x10fc976004358831,0x10fc976005358831,0x10fc976005458831,0x10fc976026458831,0x10fe985d9520c440,0x10fc976026354841,0x18ed821c87158043,0x14f5911c87158043,0x14ed97194620c910,0x14f896549700c910,0x14f49654a710c910,0x14dd97197630c910,0x10fc989d95210910,0x10fd972195310910,0x14f8965497010910,0x14f49654a7110910,0x14ed9718c6214910,0x18dd8718c5318910,0x12f696a045318910,0x14bf945c97018d10,0x14f69690c7148110,0x14f69694c7148110,0x169f94608634c110,0x14f496548714c110,0x18dc8718d524c110,0x10fc981d9524c110,0x18f876600424c910,0x14bc94614764c910,0x14fb90614764c910,0x14bf94614764c910]
private def triD7Page2 : Array Nat := #[0x187f85a14764c910,0x10fd981da544c910,0x10ff981da544c910,0x18dc76a0e544c910,0x10fd981db544c910,0x10ff981db544c910,0x14f696cc87150110,0x10fd9818c7250110,0x18f476a045350910,0x1ce462cc87154110,0x14f696cc87154110,0x18f476a044354910,0x14bc9460c7654910,0x14fb9060c7654910,0x18df83a0c7654910,0x10fc966007355121,0x10fc966027395121,0x18dc869cd4214530,0x18bd842107648530,0x147d95a107648530,0x147e95a107648530,0x10fd981da5448530,0x10ff981da5448530,0x18dc861cd2150130,0x10fc972192150130,0x14de932087650530,0x18dc869cd21d0130,0x18bc869d1720c540,0x10ff989d83214540,0x18dc869cd3214540,0x10fc989d93214540,0x18f676e053214540]
private def triD7Page3 : Array Nat := #[0x10fc966027214541,0x10fc9660273d4941,0x10fc9660272d4d41,0x10fc976005458a21,0x15da932117008630,0x10fd985da5408630,0x18dd76a0e5408630,0x18dd7620d4214630,0x10ff98dda5448630,0x10fc976026250631,0x18dc8798d524c310,0x1cbd945d8540c810,0x18fd985d8540c810,0x18fe985d9540c810,0x14ff97615760c810,0x18fd985da540c810,0x18fd985db540c810,0x1cbe945db540c810,0x18fd985da5310810,0x18fd861cc5250410,0x14fd9614c7250410,0x18fe956187250c10,0x18fc976184354810,0x18fe9561a728c810,0x14fd9614e7290c10,0x18ff976184394810,0x14ff966007348421,0x14ff966007350421,0x12fe981cd2158021,0x12fe981d13158021,0x1a7f851d13158021,0x12fe981cd4158021]
private def triD7Page4 : Array Nat := #[0x12fd9620d5458021,0x11fe9720d5458021,0x1cdd541cd6358021,0x18fd985d84308430,0x18ff985d84308430,0x18fd985d85408430,0x18ff985d85408430,0x18fc985d95408430,0x1cbe945d95408430,0x18fe985d95408430,0x18ff875d95408430,0x1cbd769d15408430,0x1cbf84a117608430,0x18fd985da4308430,0x1cbd945da5408430,0x18fd985da5408430,0x18ff985da5408430,0x1cbf945da7408430,0x18fc956187250430,0x18fd865527188430,0x18fd9461a7188430,0x18ff9461a7188430,0x18fe985d95210831,0x18fd76e015210831,0x18fd76e016210831,0x18fd856017610831,0x1cdf936017610831,0x1cbf946017610831,0x14ff906157610831,0x18fe875944258031,0x12fd9894c7258031,0x18fd9121d5258031]
private def triD7Page5 : Array Nat := #[0x1af8842016258031,0x18fc872116258031,0x1cbc745907058831,0x16ec925907058831,0x14fc975907058831,0x12fe97e016458831,0x1cbc745937058831,0x16ec925937058831,0x18ff865d5720c440,0x18fd985da520c440,0x1ced755ca620c440,0x18fd875d6620c440,0x18fd926187154c40,0x18fe926187154c40,0x12ff9854c7258041,0x18fd9321d5258041,0x18fe9321d5258041,0x14fd9294f7058443,0x18fc906187250c51,0x18fd906187250c51,0x18fe906187250c51,0x18ff906187250c51,0x18fc869cd5208510,0x18ff97219520c910,0x18ff972195210910,0x18fc869cd5210910,0x18fe9661c3214510,0x18fd942197214d10,0x18ff942197214d10,0x1add8718c5318910,0x1cde755cc6318910,0x18fd879d46318910]
private def triD7Page6 : Array Nat := #[0x12fd97a0c6518910,0x18ff871915318910,0x1aec64e095318910,0x16ed921957318910,0x12fe981957318910,0x1a7d871965318910,0x1c7d751967318910,0x16ed921967318910,0x14fd9714f6218910,0x18fc97219524c110,0x1cbf941d8544c910,0x18ff981d8544c910,0x14fe97194624c910,0x14fe96e14764c910,0x18fc981d9544c910,0x18ff981da544c910,0x1cbc941db544c910,0x18ff981db544c910,0x14fe97197644c910,0x18ff981d84354910,0x18fc76a0c6254910,0x18fe871906354910,0x1cf59120c7654910,0x1c7e9520c7654910,0x14fe932107654910,0x14fe93a107654910,0x14fe96e0c7654910,0x18ff981db4354910,0x18ff981db6354910,0x18fe861937254d10,0x18ff97219528c510,0x18ff97219528c910]
private def triD7Page7 : Array Nat := #[0x12fe9818d52c4110,0x18fd8719462cc910,0x1ced8719462cc910,0x1a7c9321952d4110,0x18fd8718c62d4910,0x1ced8718c62d4910,0x1ece8318c62d4910,0x18fd952197010d21,0x18ff952197010d21,0x18fd932197015121,0x18ff932197015121,0x1af9546006318121,0x16f9901954318121,0x18fc766006550d21,0x18ff972195210530,0x18fd942197214530,0x18ff942197214530,0x18fd981d85448530,0x18ff981d85448530,0x1cbd941d87448530,0x1cbd842107648530,0x1cbc761d15448530,0x18fc871d95448530,0x1cbc941d95448530,0x18fc981d95448530,0x18fe981d95448530,0x18fd981da5448530,0x1cbf941da5448530,0x18ff981da5448530,0x18fc972192150130,0x18fc852087650530,0x14fd922147650530]
private def triD7Page8 : Array Nat := #[0x18ff981db5250530,0x18fd942197288530,0x18ff942197288530,0x18fc865517288530,0x18fd9721921d0130,0x18ff9721921d0130,0x18fd952197010931,0x15de932097014531,0x14fe962097014531,0x11fe989097014531,0x18fc922197015131,0x18fd922197015131,0x18fe922197015131,0x18ff922197015131,0x18fe9661c3214540,0x18fc9361c6214540,0x18fe9361c6214540,0x18fc932197214540,0x18fd932197214540,0x18fe932197214540,0x18ff932197214540,0x18fd912197214d40,0x18ff912197214d40,0x18ff981d85348540,0x18fe861d47348540,0x18ff981db5348540,0x14fe96cca71d4140,0x14fc965cb31d4140,0x18fe865cb31d4140,0x18fc9361c6214541,0x14fe9620d7014541,0x18fd922197014d41]
private def triD7Page9 : Array Nat := #[0x18ff922197014d41,0x1cfb865d5700ca10,0x18fd9661c3214610,0x18fc9521d3258610,0x1cf994e197008630,0x18fd9661c3214640,0x1d74855d5710cb10,0x1cf7865d5710cb10,0x18ff869cd5210b10,0x15f59294d7110f10,0x18fd7660a5310f10,0x11fd9894e7210f10,0x14fd9614e7290f10,0x19ed821c85150730,0x11fd981c85150730,0x18ff766085150730,0x19ed829ca51d0730,0x11fd989ca51d0730,0x18fd76e015210b31,0x14ff965497010b31,0x11fe989097014731,0x1cbf865d1720c740,0x18ff869c9720c740,0x147e21512803120645,0x38002ac2,(natLimbs [0x182fe,0x81dc00e08211d0104347]),(natLimbs [0xd,0x11c06e0021108584306]),0x3842c008000b01043c6,0x5801c000004b0104306,(natLimbs [0x120080,0x38010006001b012c008]),0x5801d60800658001746,0xb002e04a03]
private def triD7Page10 : Array Nat := #[0x221490404508504,0x6428e0c10bd0164045,0x382140fa0210fbc005,0x48012e06e0238060206,0x38018000002980a47c6,0x2701070188fb8085,(natLimbs [0x28,0x8cb81b202056c8001607]),0xe90558200a04,(natLimbs [0xb0,0x3801400190100304547]),0x20ac00220b414485c5,0x780ce0a11304704305,0x305820b08668084,(natLimbs [0x203,0x80e808e01e0308604407]),(natLimbs [0x200,0xf943b20e20b08668087]),0x78282382,(natLimbs [0x8,0x8d0050009a03086082c6]),(natLimbs [0xe0060,0x2000c00000bb012c048]),0x5801000e086580d8086,0x89801400220b087b8086,0xc800c00400848fc4286,(natLimbs [0xb0,0x30014006002c0388647]),(natLimbs [0x70,0x2680c00330018484547]),0x41109781043,(natLimbs [0xb099,0x83240682140b182cc007]),(natLimbs [0x30200040,0x10007017300184c0448]),(natLimbs [0x70,0x2e80c00130160484307]),(natLimbs [0x3190,0x2000780e00698020707]),(natLimbs [0x3190,0x5f01c00d30198020747]),(natLimbs [0x63200b0,0x28004000002c0380188]),0x4000c000006b0158046,(natLimbs [0x80,0x3801800520bc0534147]),0x612007b82817c4]
private def triD7Page11 : Array Nat := #[0x10d017c2,(natLimbs [0xc2090ff,0x1006423920838024188]),0x103200b10144184,0x17807b8010bc4,(natLimbs [0x6,0x831406411219c819c006]),0x5801c00600248fc4286,0x2401090a00cc47c5,0x81988320383,0x1b0058078851c145,0xca418a03e0268048206,0x120341958001584,0x2614c1902b01084,(natLimbs [0x340f306d,0x82ec00e1390338268088]),0x2700e60038201285,0x24c038073001c145,(natLimbs [0xc,0x45418e09d00805e40c6]),0xc0c003e0140444,0x8001090158281045,0x12a07c0280890645,0x865a0730148488385,(natLimbs [0x3212005b,0x80184fc0450f380e40c8]),0x640dc0460708908645,(natLimbs [0x182bf,0x15c00e08112c8188387]),0x2981,0x80024010004000540c6,(natLimbs [0x120070,0x30010005b00a81ac048]),(natLimbs [0x12130,0x7c41800a001f0130247]),(natLimbs [0x4100,0x48019608b00031d40c7]),(natLimbs [0x120070,0x30010004001a81ac008]),0x4886601c3,(natLimbs [0x9060,0x2800c001608c8200887]),0x2da09202885481c5]
private def triD7Page12 : Array Nat := #[0x601ee03500e0118a05,0x5c0398a03,0x2da0b202885481c5,0x64e07e0228564145,0x1c0452810ce4144,0x2a01,0x2801000510b40e20686,(natLimbs [0x1813c078016e040000,0x5801c00c002885e404b]),0x1d60940288500805,0x234f05f0102444,(natLimbs [0xa1e00bf,0x1144c122705380e80c8]),(natLimbs [0x20d,0x19c04e01e0208d04707]),(natLimbs [0xb0,0x243fc04009b0182247]),(natLimbs [0x243c0160070,0x20003c04006b01ac049]),0x281402910ce0104685,(natLimbs [0x70,0x2d80c00090ce0104687]),0x3280cc0405181564106,0x8ac002a0011450505,0x16a00b0081b04,(natLimbs [0x90,0x40014006002000d4007]),0x282620d40a015b8105,(natLimbs [0x120080,0x30014004001581d4008]),0x1200360044204,(natLimbs [0xb0,0x38018006002c0538107]),(natLimbs [0x90,0x3801800510bc0538107]),0x38018005903c0538106,(natLimbs [0x2f80fc060,0x1800800e006980cc009]),0xd0101282,0x4802000960300058086,0xa00100cb8084,0x2428012e0298200e85,0x3801800960300058086]
private def triD7Page13 : Array Nat := #[0x30014005a03c0388646,0x4a000e020e012c145,0x1f000ec003,0x1,0x101,0x20501e9c003,0x41,0x1,0x201742,0x5b0154043,0x588782,0x308742,0x247c2,0x216005080d8084,0x8442,0x6c8088703,0x5b014c043,0x16c0730130184,0x301002c2,0x601c006019c0324085,0x48108382,0x280d404a8150304,0x348100303,0x2a06019081042c4,0x304082,0x16145052824c0c4,0xd01882c2,0x41,0x20b50180003,0x1,(natLimbs [0xa0,0x83ac14404b04083082c7]),0xad82ac103]
private def triD7Page14 : Array Nat := #[0x101,0x258082,0xa0500508103,0x2381,0x101,0x432c042,0x41,0x432c042,0x22c042,0xd01000247c3,0x500500103,0x443121200470184305,0x204302,0x54822c003,0xc90542,0x28100642,0xc802ce051010029c006,0x71430404883,0x38a01182,0x3a80642,0x1550208000144,0x91801c143,0x7982b4083,0x6c00a401c3,0x94102,0x8821430480881b05,0x404460930103640405,0x80d90110850c105,0x10618124043,0x17a4642,0xc641,0x288282]
private def triD7Page15 : Array Nat := #[0x141,0x8e88182,0x288002,0x1c0860130601a04,0x481a02,0x1270308100404,0x2dc08419034cc145,0x130500181a43,0x2c00c80243,(natLimbs [0x193,0x3a40da0210604102a47]),(natLimbs [0xe054,0x82240c00421203082a47]),0xc80082,0xc80082,0x5880c2,0x181,0x41,0x1610588000a04,0x4181,0x224282,0x224282,0x2c001,0x2c50628501584,0xc142,0x1094828c0c3,0x80382,0x18080382,0x201d30518501584,0x21200601b1c004,0x48304142,0x284859c003,0x3800c2c2,0x1c001]
private def triD7Page16 : Array Nat := #[0x105001a4003,0x1f000ec003,0x1,0x21250098288004,0x10501e1c003,0x101,0x41,0x2018c2,0x1,0x200642,0x41,0xb281b4003,0x41610498180044,0x84c0f905b8181885,0x21c10800b08280845,0x27002c2,0x16500027447c4,0x4c50038184144,0x41,0x5a81c20aa024802c0c6,0x84102,0x4804c142,0x105001a4003,0x2c40ba81880c4,0x422105a8180004,0xada8194003,0x11c60111b03,0x116a0a103280002c5,0xee50b28054144,0x28581982,0x2a4282,0x2a4282]
private def triD7Page17 : Array Nat := #[0x182082,0x182082,0x18554082,0x2281,(natLimbs [0x159,0x82841020710110e24147]),0x41,0x224282,0xd0500224283,0x1,0x1,0x22c042,0x2441,0xa0500508103,0x2580c2,0xad82ac103,0x101,0xa582ac103,0x44ac042,0x44ac042,0x41,0x101,0x1c1620960200000185,(natLimbs [0x90,0x84141c00c1042809c147]),0x10448080003,0x204682,0x111a00200043,0x500500103,0x41,0x41,0x2a4282,0x68081,0x2480a00050100645]
private def triD7Page18 : Array Nat := #[(natLimbs [0xe,0x29812c03800d01017c6]),(natLimbs [0x850,0x4801960490003602287]),(natLimbs [0x4284640126080,0x33415a08901480180ca]),0x480182,0x480182,0x101,0x588a02,0x588a02,(natLimbs [0x831,0x6002c006e02700a4007]),(natLimbs [0x830,0x20802c006e0270098107]),0x182c02,0x16d0548002c04,0x8682821c3,0x4021c2,0x1,0x21620598180004,0x1,0xb8050804c00801c5,0x1580202,0x2b08700243,0x588a02,0x350118103,0x9302022c3,0x4822c2,0xe81,0xc0500110003,0x4482,0x19302180c3,0xc0500110003,0xb01,0xe81,0x580a02]
private def triD7Page19 : Array Nat := #[0x0,0x2c10880243,0x16001c2,0x6c8088703,0x104826c2,0x19039802c3,0x39814020910188380246,0x0,0x60021002c3,0x1920a80383,0x2b01300643,0x1584082,0x8041,0x50098042]
def triD7 : Array (Array Nat) := #[triD7Page0,triD7Page1,triD7Page2,triD7Page3,triD7Page4,triD7Page5,triD7Page6,triD7Page7,triD7Page8,triD7Page9,triD7Page10,triD7Page11,triD7Page12,triD7Page13,triD7Page14,triD7Page15,triD7Page16,triD7Page17,triD7Page18,triD7Page19]
def triH7 : Array (Array Nat) := #[#[0x6b58000]]
private def triD8Page0 : Array Nat := #[0x30f1d5644c410,0x30fdd6644c410,0x22f618744c810,0x22f21d644c810,0x22fa1e644c810,0x22f61b744c810,0x23de1d6118730,0x32f5da4310810,0x2af61a4310810,0x23f61a7210c10,0x32f5927314810,0x23f61a7214c10,0x23f61a7215010,0x23f61a7315010,0x2be6183244010,0x33edd83244010,0x33edd84344010,0x2be6185244010,0x33edd85244010,0x33edd85344010,0x33edd85444010,0x33edd95244010,0x33edda5344010,0x33eddb3244010,0x33eddb4244010,0x32f5907348410,0x32f9907348410,0x33b1c9624c410,0x23f21d624c410,0x33b1c96250410,0x23f21d6250410,0x23f6187350810]
private def triD8Page1 : Array Nat := #[0x23f6187250c10,0x33e61b7050c10,0x32f9907354410,0x23f6187354810,0x32f9907354810,0x33d98f7154810,0x23f6187254c10,0x23f6187255010,0x23f6187355010,0x2bba084358810,0x23fa1c4358810,0x2bba085358810,0x23fa1c5358810,0x2bba085458810,0x23f21d4358810,0x23f21d5358810,0x2bba0a4358810,0x23fa1e4358810,0x23fa1f4358810,0x23f61a728c810,0x32f5d84390810,0x2af6184390810,0x23f61a7290c10,0x32f9927394810,0x32f59273c8410,0x32f99273c8410,0x33b9c962d0410,0x23fe1d62d0410,0x23f61a73d0810,0x23f61a72d0c10,0x32f59273d4410,0x32f59273d4810]
private def triD8Page2 : Array Nat := #[0x23f61a73d4810,0x23fe197010c21,0x23fe197015021,0x23f61a7315021,0x33e1517018c21,0x33e5517018c21,0x33ee117018c21,0x33ddd95448421,0x33ddda4348421,0x33d6037648421,0x33da0f7648421,0x23f61b7050c21,0x33798f7050c21,0x23f6187355021,0x23f61b7055021,0x23fa1c4358021,0x29f2153158021,0x29fe153158021,0x23f21d4358021,0x3371cd6358021,0x23fa1e4358021,0x3371cf4358021,0x23fa1f4358021,0x2b720d6458c21,0x2b7a0e6458c21,0x33798d7090c21,0x3379cd6398021,0x2bee016398021,0x2bee016498021,0x23f61c4398421,0x23f61c5398421,0x23f61e4398421]
private def triD8Page3 : Array Nat := #[0x23f61e6308430,0x33b9c9620c430,0x23fe1d620c430,0x33e589700c430,0x23f61a720c430,0x33b9c96210430,0x23fe1d6210430,0x23f61e6310430,0x23f61a7210430,0x23f61a7110c30,0x23f61a7210c30,0x31f5da5314430,0x23f61e6314430,0x23f61a7115030,0x23fa1e6348430,0x23f6187250430,0x23f21d6250430,0x23fa1e6350430,0x23fa1e6354430,0x23f6187155030,0x2bda044358430,0x23fa1c4358430,0x2bda045358430,0x23fa1c5358430,0x2bda045458430,0x23f61e6388430,0x23f61a7188430,0x33b9c96290430,0x23fe1d6290430,0x23f61e6390430,0x23f61a7290430,0x23f61a7290c30]
private def triD8Page4 : Array Nat := #[0x31f5d85394430,0x39d14d6194430,0x33b9c96294430,0x23fe1d6294430,0x23f61e6394430,0x23f61a7294430,0x23f61a72cc430,0x33b9c962d0430,0x23fe1d62d0430,0x23f61e63d0430,0x23f61a72d0430,0x33b9c962d4430,0x23fe1d62d4430,0x23f61e63d4430,0x23f61a72d4430,0x23fe197010831,0x23f61a7210c31,0x23fe197014831,0x23fe197214c31,0x23f61a7214c31,0x23fe197015031,0x23fe197215031,0x23f61a7215031,0x2b7618524c431,0x337dd8524c431,0x337dd8544c431,0x337dda424c431,0x337ddb424c431,0x33b1c96250431,0x23f21d6250431,0x23fa1e6250431,0x33bdca6250431]
private def triD8Page5 : Array Nat := #[0x27d61b7154831,0x23f6187255031,0x23f61b7055031,0x23f61b7255031,0x2bd6043258031,0x23fa1c4258031,0x2bd6044358031,0x23fa1c5258031,0x2bd6045358031,0x29f6147258031,0x29fa147258031,0x23f21d4258031,0x23f21d5258031,0x33b1c96258031,0x23fa1e4258031,0x23fa1e4358031,0x23fa1e5258031,0x23fa1e5358031,0x33bdca6258031,0x23fa1f4258031,0x23fa1f5258031,0x23fa1c5358831,0x2bba085458831,0x2bb2096458831,0x2bb2096558831,0x23fa1e4358831,0x2bba0a6458831,0x32f5d84390831,0x23fe197090831,0x32f5db4290831,0x23fe197290c31,0x23f61a7290c31]
private def triD8Page6 : Array Nat := #[0x23fe197094831,0x23fe197294c31,0x2bee016498031,0x2bee016598031,0x33b5ca6298031,0x2be6026298031,0x2be6026498031,0x23f61c4398831,0x2bb6085498831,0x2bbe096498831,0x23f61e4398831,0x2bb60a6498831,0x2bb60a6598831,0x2b761852cc431,0x33b9c962d0431,0x23fe1d62d0431,0x33b5ca62d4431,0x23f61e62d4431,0x23f61a710c840,0x23f6187348440,0x23f618714c840,0x23f6187354440,0x23f6187154840,0x23f6187354840,0x23f6187154c40,0x2bda043258440,0x23fa1c3258440,0x23f21d3258440,0x2bd2055258440,0x23f21d5258440,0x2bd2055358440,0x23f21d5358440]
private def triD8Page7 : Array Nat := #[0x2bda063258440,0x23fa1e3258440,0x2bda065258440,0x23fa1e5258440,0x2bda065358440,0x23fa1e5358440,0x2bda073258440,0x23f61a718c440,0x23f61a718c840,0x23f61a7194840,0x23f61a7194c40,0x23f61a71cc840,0x23f6187354841,0x23f6187254c41,0x23f61b7054c41,0x29f6147258041,0x23f21d5258041,0x23f21d5358041,0x23fa1e5258041,0x23fa1e5358041,0x23f21d5358841,0x23fe197094841,0x23fe197294c41,0x23f61e5398841,0x23fa1e5358043,0x23fa1e5358443,0x23fe197194c43,0x23fe197294c43,0x23f61e5398443,0x23f61e5398843,0x23f6187350851,0x23f6187250c51]
private def triD8Page8 : Array Nat := #[0x23f61b7050c51,0x23f21d4258051,0x23f21d4358051,0x23fa1e4258051,0x23fa1e4358051,0x23f21d4358851,0x23fa1e4358851,0x23fe197090851,0x23f61a7290c51,0x33b5c8620c510,0x23f61f620c510,0x33b9cb620c510,0x3b318c620c910,0x23fa18760c910,0x2b7219320c910,0x277e1d320c910,0x37c5c5700c910,0x37c9c5700c910,0x37c9c6700c910,0x27da1a710c910,0x3b318f620c910,0x2bb61f620c910,0x3b3d8f620c910,0x23f61f6210510,0x33b9cb6210510,0x23f61c6310910,0x32f9da4310910,0x2afa1a4310910,0x3ab90f6210910,0x33b9cf6210910,0x3a7d906310d10,0x23f2197210d10]
private def triD8Page9 : Array Nat := #[0x27da1a7110d10,0x33718e7210d10,0x23fa1a7210d10,0x3a7d936310d10,0x33b5c86214510,0x31f9da5314510,0x39bd946214910,0x23f61c6314910,0x29f2195214910,0x35e5497014910,0x23f61e6314910,0x39bd976214910,0x397d946314d10,0x23f2197214d10,0x27da1a7114d10,0x33718e7214d10,0x23fa1a7214d10,0x397d976314d10,0x23f2197215110,0x23fa1a7215110,0x23fa1a7315110,0x23f61c4318910,0x23f61c5318910,0x2bb6086318910,0x2bb6086518910,0x2bbe095418910,0x2bb60a4318910,0x23f61e4318910,0x2bb60a5318910,0x23f61e5318910,0x2bb60b6418910,0x2bb60b6518910]
private def triD8Page10 : Array Nat := #[0x2af2117218d10,0x2afe117218d10,0x33d18c7148110,0x33718c724c110,0x23fa18724c110,0x33b1cb624c110,0x23fa1f624c110,0x23fa1c6350110,0x23fa187250110,0x33b1cb6250110,0x23fa1c6350910,0x23fa187350910,0x23fa187250d10,0x23fa1c6254110,0x33bdc86254110,0x23fa1c6354110,0x33d1887154110,0x23fa187254110,0x39b18b5254110,0x33b1cb6254110,0x23fa1f6254110,0x23fa1b7254110,0x23fa1c6354910,0x23fa187354910,0x23fa1e6354910,0x23fa187254d10,0x23fa187255110,0x23fa187355110,0x23fa1b7255110,0x23fa1c4358910,0x3371507358910,0x3375507358910]
private def triD8Page11 : Array Nat := #[0x3376107358910,0x3371cd4358910,0x23f21d4358910,0x23f61f628c510,0x33b9cb628c510,0x33761c638c910,0x3a718c4390910,0x32f9d84390910,0x2afa184390910,0x23f61c6390910,0x23f61e6390910,0x23f2197290d10,0x23fa1a7290d10,0x39718c5394510,0x31f9d85394510,0x33b5c86294510,0x23f61f6294510,0x33b9cb6294510,0x23f61c6394910,0x23f61e6394910,0x23f2197294d10,0x23f61c4398910,0x23f61c5398910,0x23f61e5398910,0x23f61c62cc110,0x23f21972cc110,0x33718e72cc110,0x23fa1a72cc110,0x23f61c62d0110,0x23f21972d0110,0x23fa1a72d0110,0x33b9cc62d0910]
private def triD8Page12 : Array Nat := #[0x23f61c63d0910,0x23f61e63d0910,0x23fa1a73d0910,0x33761c63d0d10,0x33718e72d0d10,0x23fa1a72d0d10,0x29f21952d4110,0x23f21972d4110,0x23f61f62d4110,0x33b9cc62d4910,0x23f61c63d4910,0x23f61e63d4910,0x23fa1a73d4910,0x33761c63d4d10,0x33718e72d4d10,0x23f61c43d8910,0x23f61c53d8910,0x2bba0863d8910,0x2bba0864d8910,0x2bba0865d8910,0x2bb20943d8910,0x23fe1d43d8910,0x2bb20953d8910,0x23fe1d53d8910,0x2bb20954d8910,0x23f61e43d8910,0x2bba0a43d8910,0x23f61f43d8910,0x2bba0b43d8910,0x3379cf63d8910,0x2bba0b63d8910,0x2bba0b65d8910]
private def triD8Page13 : Array Nat := #[0x2b7a0c65d8d10,0x2b7a0f64d8d10,0x2b7a0f65d8d10,0x23f2197010d21,0x31f9da5314521,0x23f2197015121,0x23fa1a7315121,0x2be6006318121,0x2be6006418121,0x2be6036318121,0x3379cf6318121,0x2be6036418121,0x23fa1b7050d21,0x23fa187355121,0x23fa1b7055121,0x31f9d85394521,0x2b7a0f64d8d21,0x23f61c6210530,0x23f2197210530,0x23f61c6214530,0x23f2197214530,0x23f2197115130,0x2bde055418530,0x3371cc6150130,0x2afa1b4150130,0x23fa1b7150130,0x23fa1c6250530,0x33bdc86250530,0x23fa1b7250530,0x23fa1c6254530,0x33bdc86254530,0x23fa1b7254530]
private def triD8Page14 : Array Nat := #[0x23fa1b7155130,0x23f2197288530,0x23f61c6294530,0x23f2197294530,0x23f61c61d0130,0x23f61c62d0130,0x2af21941d0130,0x23f21971d0130,0x23f21972d0130,0x33b5c862d4530,0x23f61c62d4530,0x23f21972d4530,0x31fd957010531,0x23f2197010931,0x31fd957010931,0x33b5c86214531,0x23f2197014931,0x23f2197015131,0x23f2197215131,0x2bbe095418931,0x31f1977050931,0x23fa1b7055131,0x23fa1b7255131,0x31f1957090531,0x31f1957090931,0x23f2197090931,0x33b5c86294531,0x23f2197094931,0x31fd9570d0931,0x2b7a0c42d8131,0x2bb2192108540,0x27be1d2108540]
private def triD8Page15 : Array Nat := #[0x36ed057008540,0x23fa1a7108540,0x26f61f4108540,0x23f61c620c540,0x2b7219310c540,0x277e1d310c540,0x23f219720c540,0x26f61f410c540,0x23f219710c940,0x33718e710c940,0x23fa1a710c940,0x23f61c6214540,0x23f2197214540,0x23f2197114940,0x23fa1a7114940,0x23f2197114d40,0x23f2197214d40,0x23fa1a7114d40,0x23f61c3218540,0x23f61c5218540,0x23f61c5318540,0x2bd6073218540,0x23f61c5318940,0x23fa187348540,0x33b1da2148540,0x23fa1a7348540,0x23fa18714c940,0x2bb61c6288540,0x23fa187388540,0x23f2197288540,0x2bba1b2188540,0x26f61f4188540]
private def triD8Page16 : Array Nat := #[0x23fa1a718c540,0x26f61f418c540,0x33718e718c940,0x23fa1a718c940,0x33b5c862cc540,0x23f21972cc540,0x23f21971cc940,0x23fa1a71cc940,0x26f61c32d0540,0x2afa1832d0540,0x2af21932d0540,0x26fe1d32d0540,0x23f61c61d4140,0x23f61c62d4140,0x23f21971d4140,0x23f21972d4140,0x23fa1a71d4140,0x23fa1a73d4140,0x33b5c862d4540,0x23f61c62d4540,0x23f21972d4540,0x23fa1a73d4540,0x23fa1a71d4940,0x23fa1a73d4940,0x23fa1a71d4d40,0x23f61c32d8540,0x23f61c52d8540,0x23f61c53d8540,0x2bd20532d8540,0x23fe1d32d8540,0x23f61e32d8540,0x2bda0732d8540]
private def triD8Page17 : Array Nat := #[0x23f61f52d8540,0x2bda0752d8540,0x23f61f53d8540,0x33b5c86214541,0x23f61c6214541,0x23f2197014d41,0x23f2197214d41,0x23fa1a7214d41,0x2bb6085318941,0x23f61c5318941,0x23f61c63d4941,0x23fa1a73d4941,0x23f61c53d8941,0x2bba0853d8941,0x23f2197010d51,0x23fa1a7210d51,0x23f61c63d0951,0x23fa1a73d0951,0x23fa1a72d0d51,0x23f61c43d8951,0x2bba0843d8951,0x23f61f43d8951,0x33b9c9620c610,0x33ee19700ca10,0x33b9c96210610,0x33ee197010a10,0x23f61e6310a10,0x23f61a7210e10,0x31f5da5314610,0x33ee197014a10,0x23f61e6314a10,0x23f61a7214e10]
private def triD8Page18 : Array Nat := #[0x23f61a7215210,0x23f61a7315210,0x23f6187350a10,0x23fa1e6350a10,0x27e6007250e10,0x23f6187250e10,0x33d98c7154a10,0x23f6187354a10,0x23fa1e6354a10,0x27e6007254e10,0x23f6187254e10,0x27e6007255210,0x23f6187255210,0x23f6187355210,0x23fa1c4358610,0x23fa1c5258610,0x23fa1c5358610,0x23f21d3258610,0x23f21d4358610,0x23f21d5258610,0x23f21d5358610,0x3371ce3258610,0x23fa1e3258610,0x23fa1e4258610,0x23fa1e5258610,0x23fa1e5358610,0x23fa1f4258610,0x23fa1f5258610,0x3371cf5358610,0x23fa1f5358610,0x2bba084358a10,0x23fa1c4358a10]
private def triD8Page19 : Array Nat := #[0x2bba085358a10,0x23fa1c5358a10,0x2bb2094358a10,0x23f21d4358a10,0x23f21d5358a10,0x23fa1e4358a10,0x23fa1f4358a10,0x2b720d628c610,0x33b9c9628c610,0x27e602728c610,0x27e602728ca10,0x23f61a728ca10,0x23f61e6390a10,0x23f61a7290e10,0x31f5d85394610,0x33b9c96294610,0x27e6027294610,0x23f61e6394a10,0x23f61e63d0a10,0x23f61a73d0a10,0x23f61a72d0e10,0x23f61e63d4a10,0x23f61a73d4a10,0x32f5da4310a21,0x23fe197010e21,0x23fe197014e21,0x23fe197015221,0x23f61a7315221,0x23f61b7050e21,0x23f61b7054e21,0x23f6187355221,0x23f61b7055221]
private def triD8Page20 : Array Nat := #[0x29f2153158221,0x29fe153158221,0x23fa1c4358a21,0x23f21d4358a21,0x2b720d6458e21,0x2b720d6558e21,0x2b7a0e6458e21,0x32f5d84390a21,0x3379cd6398221,0x2bee016398221,0x2bee016498221,0x2bee016598221,0x2be6026498221,0x23f61c4398621,0x23f61e4398621,0x33ee197008630,0x3376187348630,0x3376187350630,0x3376187354630,0x27720d7010a31,0x23fe197010a31,0x27720d7014a31,0x23fe197014a31,0x27720d7015231,0x23fe197015231,0x23fe197215231,0x33bdca6250631,0x23f61b7055231,0x23f61b7255231,0x23fa1c4258231,0x23fa1c5258231,0x23f21d4258231]
private def triD8Page21 : Array Nat := #[0x23f21d5258231,0x23fa1e4258231,0x23fa1e5258231,0x23fa1f4258231,0x23fa1f5258231,0x23fe197090a31,0x23fe197094a31,0x23f61c4298631,0x23f61c5298631,0x23fe1d4298631,0x23fe1d5298631,0x23f61e4298631,0x23f61f4298631,0x2b761852cc631,0x33b5ca62d4631,0x27e6007308640,0x23f6187308640,0x23f61e6308640,0x33b9c9620c640,0x23fe1d620c640,0x23f61a720c640,0x23f61a710ca40,0x23f61e6314640,0x23f61e6314a40,0x23f61a7114a40,0x23f61a7114e40,0x23f61a7214e40,0x23f6187348640,0x23fa1e6348640,0x23f618724c640,0x33b1c9624c640,0x23f21d624c640]
private def triD8Page22 : Array Nat := #[0x23f618714ca40,0x2bda043258640,0x23fa1c3258640,0x23fa1c5258640,0x2bda045358640,0x23fa1c5358640,0x23f21d3258640,0x23fa1e3258640,0x23fa1f5258640,0x23fa1f5358640,0x2bba085358a40,0x23fa1c5358a40,0x23f61e6388640,0x27e6027188640,0x23f61a7188640,0x23fe1d628c640,0x23f61a718c640,0x23f61a728c640,0x23f61a718ca40,0x23f61a728ca40,0x23f61e63c8640,0x23f61a72cc640,0x23f61a71cca40,0x33b9c962d4640,0x23fe1d62d4640,0x23f61e63d4640,0x23f61a72d4640,0x23f61a73d4640,0x23f61e63d4a40,0x23f61a71d4a40,0x23f61a73d4a40,0x23f61a71d4e40]
private def triD8Page23 : Array Nat := #[0x23fe197014e41,0x23fe197214e41,0x23fa1c5358241,0x23fa1f5258241,0x3371cf5358241,0x23fa1f5358241,0x23f61c5398a41,0x23f61a73d4a41,0x23fe197010e51,0x23fe197210e51,0x23f61a7210e51,0x23fa1c4358251,0x23fa1f4258251,0x3371cf4358251,0x23fa1f4358251,0x23fa1c4358a51,0x23fa1f4358a51,0x23f61c4398a51,0x23f61a73d0a51,0x23f61a72d0e51,0x277e1d320cb10,0x23f61c6310b10,0x23f61c6314b10,0x23f61c4318b10,0x23f61e4318b10,0x23f21d624c310,0x23f21d6250310,0x23fa1c6350b10,0x23f21d6254310,0x23fa1c6354b10,0x23fa1c4358b10,0x23fa1c5358b10]
private def triD8Page24 : Array Nat := #[0x23f21d4358b10,0x23f21d5358b10,0x23fa1e4358b10,0x23fa1f4358b10,0x23f61c6390b10,0x23f61c4398b10,0x23f61c5398b10,0x23f61e4398b10,0x23f61e5398b10,0x23f61e62cc310,0x23f61e62d0310,0x23f61c63d0b10,0x23fe1d62d4310,0x23f61e62d4310,0x27de1d2108730,0x23fe1d620c730,0x33e589700c730,0x23fe19720c730,0x23f61e620c730,0x26fe1d4110730,0x23fe1d6210730,0x23fe197210730,0x23f61e6210730,0x23f61a7210730,0x23fe197110f30,0x25fe1d5114730,0x23fe197214730,0x23f61e6214730,0x23fe197115330,0x23f61a7115330,0x23fe1d6118730,0x33de1d6118730]
private def triD8Page25 : Array Nat := #[0x23fe1d6218730,0x23fe1d6418730,0x23fe1d6518730,0x23f61e6218730,0x23f61e6418730,0x23f61e6518730,0x23fe1d6519330,0x23f6187150330,0x23f6187250330,0x23f21d6150330,0x23f21d6250330,0x3371ce6150330,0x23fa1e6150330,0x23f6187250730,0x33b1c96250730,0x23f21d6250730,0x23fa1e6250730,0x33bdca6250730,0x23f61b7250730,0x23fa1e6254730,0x33bdca6254730,0x23f61b7254730,0x23f6187155330,0x23f61b7155330,0x23fa1c4358730,0x23fa1c6458730,0x2bd2056258730,0x2bd2056458730,0x2bd2056558730,0x23fa1e5358730,0x2bda066258730,0x33bdca6258730]
private def triD8Page26 : Array Nat := #[0x2bda066458730,0x2bda066558730,0x23fa1f6558730,0x23fe1d6290730,0x23f61a7290730,0x23fe197190f30,0x23fe197290f30,0x31f5d85394730,0x23fe1d6294730,0x23fe197294730,0x23f61e6294730,0x23f61a7294730,0x23f61c5398730,0x2bde056498730,0x2bde056598730,0x23f61e4398730,0x23f61e5398730,0x2bd6066298730,0x2bd6066498730,0x2bd6066598730,0x2bd61f6198730,0x23fe1972cc730,0x2afe1941d0330,0x23fe1d61d0330,0x23f61e62d0330,0x23f61a72d0330,0x23fe1d62d0730,0x23f61a72d0730,0x23fe1d62d4730,0x23fe1972d4730,0x23f61e62d4730,0x23f61a72d4730]
private def triD8Page27 : Array Nat := #[0x3379ce64d8730,0x3379ce65d8730,0x2b7a0c4258331,0x23fa1c4358b31,0x23fa1c5358b31,0x23f61c4398b31,0x23f61e4398b31,0x23f61e5398b31,0x23f6187308740,0x26fe1d4108740,0x23f61e6308740,0x23f61a7108740,0x23f61a7208740,0x277e1d310c740,0x26fe1d410c740,0x23fe1d620c740,0x23fe19720c740,0x23f61e620c740,0x23f61a720c740,0x277e1d320cb40,0x23fe19710cb40,0x23f61a710cb40,0x23f6187348740,0x23fa1e6348740,0x23f61a7348740,0x23f618724c740,0x33b1c9624c740,0x23f21d624c740,0x23f618714cb40,0x2af6183250740,0x26fa1c3250740,0x26f21d3250740]
private def triD8Page28 : Array Nat := #[0x2afe193250740,0x23f6187354740,0x23fa1e6254740,0x33bdca6254740,0x23fa1e6354740,0x23f61b7254740,0x23f6187154b40,0x23f6187354b40,0x23fa1e6354b40,0x23f61b7154b40,0x23f6187154f40,0x23f6187254f40,0x23fa1c3258740,0x2bd2053258740,0x23f21d3258740,0x2bd2055258740,0x23f21d5258740,0x23f21d5358740,0x23fa1e3258740,0x23fa1e5258740,0x23fa1e5358740,0x23f21d5358b40,0x23f6187388740,0x26fe1d4188740,0x23fe197288740,0x23f61e6388740,0x23f61a7188740,0x26fe1d418c740,0x23fe1d628c740,0x23f61a718c740,0x23f61a728c740,0x23f61a718cb40]
private def triD8Page29 : Array Nat := #[0x23f61a728cb40,0x23fe1d6294740,0x23fe197294740,0x23f61e6294740,0x23f61e6394740,0x23f61a7294740,0x23f61e6394b40,0x23f61a7194b40,0x23fe197194f40,0x23fe197294f40,0x23f61a7194f40,0x23f61c3298740,0x2bde055298740,0x23fe1d5298740,0x23f61e5398740,0x23f61e5398b40,0x23f61873c8740,0x23f61e63c8740,0x23fe1972cc740,0x23f61a72cc740,0x23fe1971ccb40,0x23f61a71ccb40,0x23f61b7054f41,0x33b5ca6294741,0x23f61e6294741,0x23fe197294f41,0x2bb60a5398b41,0x23f61e5398b41,0x23f6187250f51,0x23f61b7050f51,0x2bb2094358b51,0x23f21d4358b51]
private def triD8Page30 : Array Nat := #[0x2bba0a4358b51,0x23fa1e4358b51,0x23fe197290f51,0x23f61a7290f51,0x2bb60a4398b51,0x23f61e4398b51,0x2afe117298f51,0x33f5d8430c810,0x2bf618430c810,0x33f5d8530c810,0x2bf618530c810,0x33f5d8540c810,0x33f5d9540c810,0x33f5d9710c810,0x33f5d9740c810,0x33f5d9750c810,0x33f211760c810,0x33f215760c810,0x33f611760c810,0x33f615760c810,0x33fa11760c810,0x33fa15760c810,0x33fe11760c810,0x33fe15760c810,0x33f5da430c810,0x2bf61a430c810,0x33f5da530c810,0x2bf61a530c810,0x33f5da540c810,0x2bf61a540c810,0x27f61e540c810,0x33f5da740c810]
private def triD8Page31 : Array Nat := #[0x33f5da750c810,0x33f5db540c810,0x2bf61b540c810,0x27f61f540c810,0x33f5d95310810,0x3b798d5310810,0x2bfe195310810,0x27fe1d5310810,0x33f20d7610810,0x33f60d7610810,0x33f6157610810,0x33fa0d7610810,0x33fe0d7610810,0x33fe157610810,0x33f5da5310810,0x27f61e5310810,0x33f2097610c10,0x33fe097610c10,0x33fe157610c10,0x33f5da5310c10,0x33f5d94314810,0x2bfe194314810,0x33f5da4314810,0x27fa0e7215010,0x2bf6184348410,0x3af5905348410,0x2bf6185348410,0x33fdd85348410,0x2bf618524c410,0x33fdd8524c410,0x33fdd8544c410,0x37b1cb424c410]
private def triD8Page32 : Array Nat := #[0x27fa1f424c410,0x33fddb424c410,0x33fdd8544c810,0x3bb152624c810,0x37d153714c810,0x2bf6183250410,0x27fa1c3250410,0x2bf6185250410,0x2bf6185350410,0x33f98c7250410,0x27fa0c7250410,0x33f1ce6250410,0x37b1cb3250410,0x2bf61b3250410,0x27fa1f3250410,0x33fddb3250410,0x2bf6185350810,0x33fdd85350810,0x37d14f7150810,0x2bf6183254410,0x33fdd83254410,0x2bf6184354410,0x33f98c7254410,0x33f1ce6254410,0x2bf6184354810,0x33fdd84354810,0x3bb10e6254810,0x37d10f7154810,0x2bf6185390810,0x2bf6185390c10,0x2bf6184394810,0x3af90c4298410]
private def triD8Page33 : Array Nat := #[0x2bfa0c4298410,0x2bf20d5298410,0x2bfa0e4298410,0x2bfa0f4298410,0x2bf20d5498810,0x2bf2095498c10,0x33f5d843c8410,0x2bf61843c8410,0x3af59053c8410,0x33f5d853c8410,0x2bf61853c8410,0x33f5d854c8410,0x33f5d852cc410,0x2bf61852cc410,0x33f5d854cc410,0x33f5d952cc410,0x3bb98952cc410,0x3af99152cc410,0x2bfe1952cc410,0x33f5d954cc410,0x33f5da42cc410,0x2bf61a42cc410,0x33f5db42cc410,0x2bf61843cc810,0x2bf61853cc810,0x33f5d854cc810,0x2bf61a43cc810,0x2fba0a43cc810,0x33f5db54cc810,0x2bf61b54cc810,0x27f61f54cc810,0x33f5d832d0410]
private def triD8Page34 : Array Nat := #[0x2bf61832d0410,0x33f98e72d0410,0x27fa0e72d0410,0x33f5db32d0410,0x2bf61b32d0410,0x33f5d832d4410,0x2bf61832d4410,0x2bfe1943d4810,0x27fe1d43d4810,0x27f61e43d4810,0x27fa0e72d5010,0x33f5d96510c21,0x33f5da5310c21,0x27f20d7015021,0x2bf6184348421,0x27fa1c4348421,0x33f98f7048421,0x2bf6185350421,0x27fa1c5350421,0x33f98f7050421,0x2bf6184354421,0x33f98f7054421,0x27f6187355021,0x27fa0f7055021,0x2bfa0c5458021,0x2bfa0c7458021,0x2bf20d2158021,0x2bf20d4158021,0x2bf21d4358021,0x3b71cd6358021,0x3af1d24358021,0x3b758e4358021]
private def triD8Page35 : Array Nat := #[0x2bf61a4358021,0x3b798e4358021,0x27fa1e4358021,0x2bfa1e4358021,0x3b71ce6358021,0x2bfa0e6458021,0x2bfa0f4158021,0x2bfa0f5158021,0x2bf6185458c21,0x27fa0f7059021,0x27f20d7095021,0x3af9915498021,0x2bfe195498021,0x2bf61a4398021,0x3b798e4398021,0x2bfa0e6498021,0x3af9915498c21,0x2bfe015498c21,0x2bfe195498c21,0x2bfe016498c21,0x33f5d854cc421,0x33f5d952cc421,0x33f98d70d0421,0x33f5d84308430,0x2fe6004308430,0x33f5d85408430,0x33f5d95408430,0x33f5d97408430,0x33f20d7608430,0x33f2117608430,0x33f6117608430,0x33fa0d7608430]
private def triD8Page36 : Array Nat := #[0x33fa117608430,0x33fe117608430,0x33f5da4308430,0x2fe6024308430,0x27f61e4308430,0x33f5da5408430,0x2bf61a5408430,0x27f61e5408430,0x2f7a0e5408430,0x33f5da7408430,0x37e209700c430,0x33f5d95210430,0x3bb9895210430,0x2fee015210430,0x2bfe195210430,0x27fe1d5210430,0x33f6117614430,0x33f5da4214430,0x27f61e4214430,0x33fdd95448430,0x37e5537048430,0x27fa1f5250430,0x33fddb5250430,0x37ed4b7050430,0x33f5da5488430,0x2bf61a5488430,0x27f61e5488430,0x39f14d6294430,0x39f14e6294430,0x27f61f4294430,0x2bfa084398430,0x2bfa085398430]
private def triD8Page37 : Array Nat := #[0x2bfa0a4398430,0x33f5d95210831,0x2bfe195210831,0x27fe1d5210831,0x33f5d96210831,0x33f5d96510831,0x33f6017610831,0x33f6157610831,0x33fa017610831,0x33f5d96414831,0x33f98d7014831,0x2bf6185250431,0x2bfe016250431,0x2bf6026250431,0x33f58b7050431,0x33f98f7054831,0x33f2037654831,0x33fe037654831,0x2bf6184258031,0x3af90c4258031,0x27fa1c4258031,0x2bf6085358031,0x33f1d47258031,0x33f9947258031,0x2bf6087558031,0x2bfe094158031,0x27f21d4258031,0x27f21d5258031,0x2bf21d5258031,0x39f9955258031,0x2fde055258031,0x2bfe195258031]
private def triD8Page38 : Array Nat := #[0x3bb1c96258031,0x3be2016258031,0x3bbdc96258031,0x3bee016258031,0x3af1d16458031,0x2bfe096458031,0x2bf61a4258031,0x27fa1e4258031,0x2bf60a4358031,0x2bfa1e4358031,0x2bf60a5358031,0x2bfa1e5358031,0x2bf60a6558031,0x2bfa1f3258031,0x3af5934258031,0x2bf61b4258031,0x27fa1f4258031,0x2bf60b5158031,0x33f5937258031,0x2bf6004358831,0x2bf6005358831,0x2bf6005458831,0x33fdd87058831,0x3af1d16458831,0x2bfe016458831,0x2bf6024358831,0x2bf6026458831,0x33f5937058831,0x33f90f7058831,0x33f9947259031,0x33f98d7090831,0x2bf6184298031]
private def triD8Page39 : Array Nat := #[0x3af9914298031,0x2bfe194298031,0x39f9955298031,0x2bfe195298031,0x2bfe195498031,0x2bf2096498031,0x33f5917298031,0x2bf61a4298031,0x2bfa0a6498031,0x3af5934298031,0x2bf61b4298031,0x33f5917098831,0x2bfe0162cc431,0x33f58970d0431,0x33f98d70d4831,0x33f5d95308440,0x3779cd5308440,0x2bfe195308440,0x27fe1d5308440,0x33f5da5308440,0x2bf61a5308440,0x33f5d9520c440,0x2bfe19520c440,0x27fe1d520c440,0x33f5d9720c440,0x2bfe19720c440,0x33f5d9750c440,0x33f609760c440,0x33f615760c440,0x33fa09760c440,0x33f5da520c440,0x3bb5ca620c440]
private def triD8Page40 : Array Nat := #[0x2bf61e620c440,0x33f5da720c440,0x27f21d5348440,0x33fdd95348440,0x33f1ce6254440,0x33f98c7154840,0x33f5d95388440,0x27fe1d5388440,0x3bd54d6188440,0x3bd94d6188440,0x33f5da5388440,0x2bf61a5388440,0x33f5d83294440,0x2bf6183294440,0x33f9ce6294440,0x33f5db3294440,0x2bf61b3294440,0x2bfa065398840,0x2fd20553c8440,0x2bfe1953c8440,0x27fe1d53c8440,0x2fd20552cc440,0x33f5d952cc440,0x2bfe1952cc440,0x27fe1d52cc440,0x33f5da52cc440,0x33f1ce6254441,0x2bf6026354841,0x33f98f7054841,0x33f1cc7258041,0x2bfa0c7258041,0x2bf6087358041]
private def triD8Page41 : Array Nat := #[0x2bf20d5258041,0x2bf21d5258041,0x2bf21d5358041,0x2bfe095358041,0x2bfa0e5258041,0x2bf60a5358041,0x2bfa1e5358041,0x33fdcf7258041,0x2bf60b7358041,0x33f54f7058841,0x33f1c87158043,0x2bf6087158043,0x2bf6047258043,0x2bf6065358043,0x2bf60a5358043,0x33fdcb7158043,0x2bf6025358443,0x2bf60a5358443,0x33f94f7058443,0x2bfa065398843,0x33f98f7050851,0x33f1cc7258051,0x2bfa0c7258051,0x2bf21d4358051,0x2bfa0e4258051,0x2bfa1e4358051,0x33fdcf7258051,0x2bfe014358851,0x2bf6024358851,0x33f50f7058851,0x33f90f7058851,0x33f98d7090851]
private def triD8Page42 : Array Nat := #[0x2bf2195208510,0x27f61e5308510,0x33f9da5308510,0x2bfa1a5308510,0x27f61f3208510,0x2bf219520c510,0x27fe1d520c510,0x27f61e420c510,0x2bfa1a420c510,0x3bb194620c910,0x27f61c650c910,0x33f9d8650c910,0x2bf219520c910,0x33f9d9520c910,0x27fe1d520c910,0x37e549700c910,0x37e5d5700c910,0x37d5d5710c910,0x33f5d9750c910,0x33f9d9750c910,0x37e5d6700c910,0x37e9d6700c910,0x37d54a710c910,0x37d5d6710c910,0x33f9da750c910,0x33f216760c910,0x33fe16760c910,0x27f61f520c910,0x33f9db520c910,0x3bbd97620c910,0x3b7197630c910,0x3b7d97630c910]
private def triD8Page43 : Array Nat := #[0x33f9db650c910,0x2bf2195210510,0x33f18e7210510,0x2bf2195210910,0x33f9d95210910,0x27fe1d5210910,0x2bf2195310910,0x33f9d95310910,0x27fe1d5310910,0x37e5497010910,0x37e54d7010910,0x37d54a7110910,0x3bb54f6210910,0x27f61c3214510,0x33f9d83214510,0x2bfa183214510,0x39f94c6214510,0x33f9cc6214510,0x27f61e4214510,0x3bb18b3214510,0x27f61f3214510,0x33f9db3214510,0x2bfa1b3214510,0x3bb18c6214910,0x27f61c6314910,0x33f9d86314910,0x39fd946314910,0x3bbd8f6214910,0x33f9db6314910,0x39fd976314910,0x27f2197214d10,0x3b718c5318910]
private def triD8Page44 : Array Nat := #[0x27f61c5318910,0x2fda045318910,0x2bfa185318910,0x39fd945318910,0x3b75cc6318910,0x3bb6086318910,0x3b79cc6318910,0x3bba086318910,0x39f5d46518910,0x2bfa0c6518910,0x2bf2195318910,0x2fbe095318910,0x27fe1d5318910,0x2bf20d5418910,0x33f9d97318910,0x39f1965318910,0x2fb60a5318910,0x27f61e5318910,0x2bfa1a5318910,0x3b718f5318910,0x2fb60b5318910,0x27f61f5318910,0x2bfa1b5318910,0x2bfa0f6518910,0x2bfa086418d10,0x2bf2095418d10,0x2bf2195418d10,0x2bf2097018d10,0x33f5c97018d10,0x33f5d17018d10,0x33f5d57018d10,0x33f5d17218d10]
private def triD8Page45 : Array Nat := #[0x33fd917218d10,0x2bfa0b6518d10,0x37d90c7148110,0x37d94c7148110,0x2bf2194348110,0x33f1da4348110,0x2bfa1a4348110,0x27fa1e4348110,0x3b7608634c110,0x3b7610634c110,0x3b7614634c110,0x37d548714c110,0x3b718d524c110,0x33f1d9524c110,0x2bf219524c110,0x27f21d524c110,0x33f1d8424c910,0x2fe600424c910,0x2bfa18424c910,0x27fa1c424c910,0x33f1d8524c910,0x27fa1c524c910,0x33f1d8544c910,0x33f1d8624c910,0x33f1d8644c910,0x33f1d8654c910,0x27fa1c654c910,0x33f210764c910,0x33f214764c910,0x33f610764c910,0x33f614764c910,0x33fa10764c910]
private def triD8Page46 : Array Nat := #[0x33fa14764c910,0x33fe10764c910,0x33fe14764c910,0x33f1d9544c910,0x33f1da424c910,0x33f1da524c910,0x27fa1e524c910,0x33f1da544c910,0x2f7a0e544c910,0x2bfa1a544c910,0x27fa1e544c910,0x33f1db544c910,0x2bfa1b544c910,0x27fa1f544c910,0x33f1db644c910,0x33f1db654c910,0x37dcc87150110,0x33f18c7250110,0x2bf2193250110,0x27f21d3250110,0x2bfa1b3250110,0x27fa1f3250110,0x33f1d85350910,0x2fda045350910,0x2bfa185350910,0x33f1db5350910,0x33f1d86550d10,0x33f1cc6254110,0x37dcc87154110,0x33f18c7254110,0x2bf2193254110,0x27f21d3254110]
private def triD8Page47 : Array Nat := #[0x3bb18b3254110,0x2bfa1b3254110,0x27fa1f3254110,0x39f18f5254110,0x33f1d84354910,0x2fda044354910,0x2bfa184354910,0x27fa1c4354910,0x33f1d86254910,0x33f1d86354910,0x27fa1c6354910,0x33f1d86454910,0x33f20c7654910,0x33f2107654910,0x33f60c7654910,0x33fa0c7654910,0x33fa107654910,0x33fe007654910,0x33fe0c7654910,0x2bf6026354910,0x33f1db4354910,0x27fa1f4354910,0x33f1db6354910,0x33f1d86454d10,0x33fa107654d10,0x27fa1b7254d10,0x33f50f7058910,0x33f9d84388510,0x2bfa184388510,0x33f9da5388510,0x2bfa1a5388510,0x2bf219528c510]
private def triD8Page48 : Array Nat := #[0x33f9d9528c510,0x33f9d9548c510,0x33f9da428c510,0x2bfa1a428c510,0x37761c638c910,0x3b7d94638c910,0x27f61c658c910,0x2bf219528c910,0x33f9db658c910,0x27f61c5390910,0x2fda045390910,0x2bfa185390910,0x3af1906390910,0x27f61c6390910,0x33f9d86390910,0x27f61c6590910,0x27f61f5390910,0x3af1936390910,0x33f9db6390910,0x33f9d83294510,0x2bfa183294510,0x3bbd883294510,0x39f14c6294510,0x33f9cc6294510,0x33f18e7294510,0x3bb18b3294510,0x33f9db3294510,0x2bfa1b3294510,0x39f14f6294510,0x27f61c6394910,0x39f1976394910,0x33f9db6394910]
private def triD8Page49 : Array Nat := #[0x27f2197294d10,0x2bfa0c62c4110,0x2bf21952c4110,0x2bfa1a53c4110,0x3bb18b32c4110,0x2bfa1b32c4110,0x33f61c63c8110,0x2bf21953c8110,0x2bfa1a53c8110,0x37d94e71c8110,0x3bb54f62c8110,0x2bf21952cc110,0x27fe1d52cc110,0x3bb19462cc910,0x3bb55062cc910,0x27f61c62cc910,0x37b61c62cc910,0x3bbd9462cc910,0x27f61c65cc910,0x33f9d865cc910,0x33f9d954cc910,0x27f61f54cc910,0x33f9db54cc910,0x2bfa1b54cc910,0x33f9db65cc910,0x33f9cc62d0110,0x2bf21932d0110,0x27fe1d32d0110,0x2bf21952d0110,0x27fe1d52d0110,0x2bf21953d0110,0x27fe1d53d0110]
private def triD8Page50 : Array Nat := #[0x33f18e72d0110,0x3b760863d0d10,0x33f9cc62d4110,0x2bf21932d4110,0x2efe1132d4110,0x27fe1d32d4110,0x2bf21943d4110,0x27f61e43d4110,0x37dcca71d4110,0x3bb18b32d4110,0x27f61f32d4110,0x2bfa1b32d4110,0x3bb18c62d4910,0x27f61c62d4910,0x37b61c62d4910,0x27f61c63d4910,0x33f9d863d4910,0x2bf21943d4910,0x27f61e43d4910,0x3bbd8f62d4910,0x33f9db63d4910,0x37761c63d4d10,0x27f21972d4d10,0x2fda0453d8910,0x2bfa1853d8910,0x3b7d8c53d8910,0x39fd9453d8910,0x2bfa1a53d8910,0x2bfa1b53d8910,0x2bf60865d8d10,0x33f19672d8d10,0x2bf60b65d8d10]
private def triD8Page51 : Array Nat := #[0x2bf60865d9110,0x2bfa1a420c521,0x33f18d7010521,0x27f2197010d21,0x33f2197010d21,0x33fe197010d21,0x33f18d7014521,0x27f2197015121,0x27f6027315121,0x27f61c4318121,0x3be6006318121,0x2bf2194318121,0x3af1915418121,0x2bf2195418121,0x2bf6006418d21,0x3af1915418d21,0x2bf2195418d21,0x2bfe015418d21,0x33f5d17018d21,0x33fd917018d21,0x33f9d27018d21,0x33fd957019121,0x33f1d86550d21,0x27f6007355121,0x33f18d7094521,0x27f6027395121,0x2bfa1843d8121,0x27fa1c43d8121,0x3afd9043d8121,0x39f94c51d8121,0x2bfa0c51d8121,0x2bfa0c54d8121]
private def triD8Page52 : Array Nat := #[0x2bfa1854d8121,0x3be60063d8121,0x2bf21943d8121,0x2bfa0e41d8121,0x2bfa0e51d8121,0x2bfa0f64d8121,0x2bf60064d8d21,0x27f60273d9121,0x33f9d95408530,0x3775527308530,0x2bf2195210530,0x33f9d95210530,0x27fe1d5210530,0x2bf2194214530,0x3779cd4214530,0x33f9d94214530,0x27f61e4214530,0x3779ce4214530,0x33f9da4214530,0x33f1d85448530,0x33f1d87448530,0x33f2107648530,0x33f6007648530,0x33f6107648530,0x33fa107648530,0x33fe007648530,0x33fe107648530,0x33f1d95448530,0x33f1da5448530,0x2bfa1a5448530,0x27fa1e5448530,0x33f1db7448530]
private def triD8Page53 : Array Nat := #[0x3771cd2150130,0x2bf2192150130,0x27f21d2150130,0x33fd8b7150130,0x33f2087650530,0x33f2147650530,0x33fe087650530,0x33f1db5250530,0x27fa1f5250530,0x33f1db4254530,0x27f61e5488530,0x33f9da5488530,0x2bfa1a5488530,0x27f61f4294530,0x2bf21921d0130,0x3779cd21d0130,0x3af18941d0130,0x3afd8941d0130,0x2bf21952d0130,0x33fd8971d0130,0x33f5cb61d0130,0x2bf60854d8530,0x2bf2195210531,0x33f2197010931,0x27fe017214531,0x27f61e4214531,0x33f2197014931,0x27fe017215131,0x33f2107654931,0x33fd897090531,0x33fd897094531,0x27fe017294531]
private def triD8Page54 : Array Nat := #[0x27fe017295131,0x2bf60851d8131,0x2bf60a41d8131,0x2bf60a51d8131,0x2bf60054d8931,0x36f9cf4108540,0x2bf61c620c540,0x2bf219720c540,0x36f9d1720c540,0x33f9d9720c540,0x33f9da720c540,0x33f20a760c540,0x33fe0a760c540,0x36f5cb410c540,0x27f61c3214540,0x33f9d83214540,0x2bfa183214540,0x33f9cc6214540,0x2bf2193214540,0x3779cd3214540,0x33f9d93214540,0x2fde053214540,0x27fe1d3214540,0x27f61e3214540,0x33f9da3214540,0x33f20a7614540,0x33f20e7614540,0x33fe0a7614540,0x33fe0e7614540,0x27f61f3214540,0x33f9db3214540,0x2bfa1b3214540]
private def triD8Page55 : Array Nat := #[0x33f18e7114940,0x2bfa045318940,0x33f1d83148540,0x2bfa183148540,0x27fa1c3148540,0x33f1d85148540,0x2bfa185148540,0x33f1d85348540,0x2bfa185348540,0x27fa1c5348540,0x33f1d87348540,0x2bfa187348540,0x33f1d87548540,0x33f20c7648540,0x33f2147648540,0x33fe0c7648540,0x33f1da3148540,0x27fa1e3148540,0x33f1db5348540,0x2bfa1b5348540,0x33f1db7348540,0x33f1d8514c540,0x2bfa18514c540,0x33f1db524c540,0x2bfa1b524c540,0x36f5cb418c540,0x2bfa1831c8540,0x27f61c51c8540,0x2bfa1851c8540,0x27f61c53c8540,0x33f9d853c8540,0x2bfa1853c8540]
private def triD8Page56 : Array Nat := #[0x3bd14c61c8540,0x33f9db53c8540,0x2bfa1b53c8540,0x27f61c51cc540,0x2bfa1851cc540,0x33f9db52cc540,0x2bfa1b52cc540,0x2efa0c32d0540,0x33f9cc61d4140,0x33f9cc62d4140,0x2bf21921d4140,0x2bf21931d4140,0x2bf21932d4140,0x33f18a71d4140,0x33f18e71d4140,0x2bfa1b31d4140,0x2bfa1b32d4140,0x33f5cb61d4140,0x33f9cc62d4540,0x2bf21932d4540,0x2bfa1b32d4540,0x33f18e71d4940,0x2bf60853d8540,0x2bf60b53d8540,0x33f9cc6214541,0x33f18d7014541,0x27fe017214541,0x27f6027214541,0x33f20a7614541,0x33f20e7614541,0x33fe027614541,0x33fe0a7614541]
private def triD8Page57 : Array Nat := #[0x33f2197014d41,0x27fe017214d41,0x27f6027214d41,0x2bf2097018d41,0x2bfa0a7018d41,0x33f18d70d4941,0x27f60273d4941,0x27fe0172d4d41,0x27f60272d4d41,0x2bf60851d8141,0x2bfa0c51d8141,0x2bf60853d8141,0x2bfa0f52d8141,0x2bf60b53d8141,0x2bf60053d8941,0x2bf60a75d8143,0x2bf2097018d51,0x2bfa0f42d8151,0x27f61e5308610,0x27fe1d520c610,0x27f61e420c610,0x37e5d5700ca10,0x3bee19700ca10,0x33f5d9750ca10,0x33f5d95210610,0x33f98e7210610,0x33f5d95310a10,0x2bfe195310a10,0x27fe1d5310a10,0x37e54d7010a10,0x37ee0d7010a10,0x27f61c3214610]
private def triD8Page58 : Array Nat := #[0x33f5da4214610,0x27f61e4214610,0x39f94e6214610,0x33f9ce6214610,0x27f61f3214610,0x37e20d7014a10,0x37ee0d7014a10,0x2bf6185350a10,0x2bf6184354a10,0x33fdd84354a10,0x37d10c7154a10,0x2bf6185390a10,0x33f9ce6294610,0x33f98e7294610,0x2bf6184394a10,0x2bf20d5498a10,0x2bf2095498e10,0x33f5d954cca10,0x2bf61b54cca10,0x27f61f54cca10,0x27f61e43d4a10,0x33f98d7010a21,0x33f98d7014a21,0x27fa1c5350621,0x33fdd85350621,0x33f98f7050621,0x33fdd84354621,0x33f98f7054621,0x2bfa0c4258221,0x3af5904358221,0x2bfa0c5458221,0x2bf20d4158221]
private def triD8Page59 : Array Nat := #[0x2bf20d6458221,0x2bfa0e4258221,0x2bfa0e5258221,0x2bfa0e6458221,0x2bfa0f2158221,0x2bfa0f4158221,0x2bfa0f5158221,0x2bf6004358a21,0x2bf6005458a21,0x2bf6026458e21,0x33f98d7090a21,0x2bfa0e6498221,0x2bf20d5498621,0x2bfe015498e21,0x2bfe016498e21,0x2bf6026498e21,0x33f98d70d0621,0x33f5d85408630,0x33f5d95408630,0x37e1517008630,0x37e2117008630,0x37e5517008630,0x37ee117008630,0x33f5da5408630,0x2bf61a5408630,0x27f61e5408630,0x2f7a0e5408630,0x2f720d5210630,0x33f5d95210630,0x2bfe195210630,0x27fe1d5210630,0x27f61e5210630]
private def triD8Page60 : Array Nat := #[0x2f720d4214630,0x33f5d94214630,0x2bfe194214630,0x27fe1d4214630,0x33f5da4214630,0x27f61e4214630,0x33fdd85448630,0x3771507348630,0x3775507348630,0x3776107348630,0x377a107348630,0x33fdd95448630,0x2bf61a5448630,0x2f7a0e5448630,0x27fa1e5448630,0x33fdda5448630,0x3771cf5250630,0x27fa1f5250630,0x33fddb5250630,0x3771cf4254630,0x27fa1f4254630,0x33fddb4254630,0x33f5d85488630,0x33f5da5488630,0x2bf61a5488630,0x27f61e5488630,0x2f7a0e5488630,0x2bf61b5488630,0x27f61f5488630,0x2f7a0f5488630,0x27f61f5290630,0x27f61f4294630]
private def triD8Page61 : Array Nat := #[0x33fdd85250631,0x2bfe016250631,0x2bf6026250631,0x33f58b7050631,0x2bf6087558231,0x2bfe094158231,0x2bf60b5158231,0x2bf6005458a31,0x33f58970d0631,0x37e20d7008640,0x37e5cd7008640,0x37e9cd7008640,0x37ee0d7008640,0x33f5d97308640,0x33f5da7308640,0x27f61c520c640,0x33f5d9720c640,0x2bfe19720c640,0x3bb5ca620c640,0x2bf61e620c640,0x2bf61b520c640,0x27f61c3214640,0x33f5d93214640,0x3779cd3214640,0x27fe1d3214640,0x27f61e3214640,0x33f9ce6214640,0x33f5db3214640,0x27f61f3214640,0x33f98e7114a40,0x2bf6185348640,0x2bf61b5348640]
private def triD8Page62 : Array Nat := #[0x2bf61b524c640,0x2bf6185388640,0x2bf61b5388640,0x27f61c528c640,0x2bf61b528c640,0x2bfa045398a40,0x2bf61b52cc640,0x33f9ce62d4640,0x33f98e71d4a40,0x2bf6085358241,0x2bf6087358241,0x2bf6087558241,0x2bf60b5158241,0x2bf60b5358241,0x2bf6005358a41,0x33f98d70d4a41,0x2bf6087358251,0x2bfa0f4258251,0x2bf60b7358251,0x2bf6004358a51,0x2bf6034358a51,0x33f98d70d0a51,0x33f5d8530cb10,0x2fd604530cb10,0x2fb608530cb10,0x2bf618530cb10,0x33f5d9520cb10,0x2bfe19520cb10,0x27fe1d520cb10,0x33f5d9540cb10,0x37d14d710cb10,0x37d549710cb10]
private def triD8Page63 : Array Nat := #[0x37d551710cb10,0x37d5d5710cb10,0x37d94d710cb10,0x37d9cd710cb10,0x37d9d5710cb10,0x37dd49710cb10,0x2bfe19710cb10,0x3bde19710cb10,0x33f5d9750cb10,0x33f5da430cb10,0x2fb60a430cb10,0x2bf61a430cb10,0x33f5da530cb10,0x2fb60a530cb10,0x2bf61a530cb10,0x33f5da750cb10,0x33f5db320cb10,0x33f5db520cb10,0x27f61f520cb10,0x33f5db540cb10,0x2bf61b540cb10,0x27f61f540cb10,0x33f5d95210b10,0x2bfe195210b10,0x27fe1d5210b10,0x33f5d95310b10,0x2bfe195310b10,0x27fe1d5310b10,0x3779cd6310b10,0x27fe1d6310b10,0x37d5497110b10,0x37d54d7110b10]
private def triD8Page64 : Array Nat := #[0x37d94d7110b10,0x33f5da5310b10,0x27f61e5310b10,0x3779ce6310b10,0x37d94d7110f10,0x33f5da5310f10,0x33f5d94314b10,0x2bfe194314b10,0x33f5da4314b10,0x27fa0e7215310,0x33fdd83248710,0x27fa1c4348710,0x27fa1c5348710,0x27fa1e4248710,0x33fdda4248710,0x27f21d524c310,0x3b798d524c310,0x37d54b714c310,0x27f21d524c710,0x35f1d6424c710,0x27fa1e424c710,0x27fa1f424c710,0x2fd604424cb10,0x2bf618424cb10,0x27fa1c424cb10,0x33fdd8424cb10,0x33fdd8544cb10,0x27fa1e424cb10,0x33fdda424cb10,0x2bf61b544cb10,0x27fa1f544cb10,0x33fddb544cb10]
private def triD8Page65 : Array Nat := #[0x33f98c7250310,0x27fa0c7250310,0x27f21d3250310,0x27fa1f3250310,0x37d4cb7150310,0x37dccb7150310,0x27fa1c3250710,0x37bdc83250710,0x33fdd85250710,0x27fa1c5350710,0x33fdd85350710,0x27fa0c7250710,0x37b1cb3250710,0x27fa1f3250710,0x27fa0f7250710,0x2bf6185350b10,0x33fdd85350b10,0x33fddb5350b10,0x33f98c7254310,0x33f1ce6254310,0x39f98f5254310,0x33fdd84354710,0x2fd6044354b10,0x2bf6184354b10,0x27fa1c4354b10,0x33fdd84354b10,0x3771cd6354b10,0x27f21d6354b10,0x3771ce6354b10,0x27fa1f4354b10,0x33fddb4354b10,0x27fa0f7255310]
private def triD8Page66 : Array Nat := #[0x27fa0c7259310,0x27fa0f7259310,0x2bfe19528cb10,0x33f5d9548cb10,0x2bf61b548cb10,0x27f61f548cb10,0x2fd6045390b10,0x2bf6185390b10,0x27f61c5390b10,0x27fe1d6390b10,0x27f61f5390b10,0x2bf6185390f10,0x2bf20d5498b10,0x2bf2095498f10,0x27fa0e7299310,0x27f20d7299710,0x37d50d71c8310,0x37d54d71c8310,0x37d94d71c8310,0x27fe1d52cc310,0x37dcc971cc310,0x37b9cb32cc310,0x2fd60442ccb10,0x2bf61842ccb10,0x2fd60443ccb10,0x2bf61843ccb10,0x2fba0843ccb10,0x2fd60453ccb10,0x2bf61853ccb10,0x2fba0853ccb10,0x33f5d854ccb10,0x2bf61a43ccb10]
private def triD8Page67 : Array Nat := #[0x2fba0a43ccb10,0x33f5db54ccb10,0x2bf61b54ccb10,0x27f61f54ccb10,0x27fe1d32d0310,0x27fe1d52d0310,0x27fe1d53d0310,0x37dcc971d0310,0x27f61e53d0310,0x33f9ce62d0310,0x33f98e72d0310,0x27fa0e72d0310,0x27f61f32d0310,0x27fa0e72d0710,0x27fe1d63d0b10,0x2efe1132d4310,0x27fe1d32d4310,0x27fe1d43d4310,0x37dcc971d4310,0x27f61e43d4310,0x33f9ce62d4310,0x27fa0e72d4310,0x27f61f32d4310,0x27f20d72d4710,0x2bfe1943d4b10,0x27fe1d43d4b10,0x27f61e43d4b10,0x27f20d72d5310,0x27fa0e72d5310,0x33f5d92108730,0x2bfe192108730,0x27fe1d2108730]
private def triD8Page68 : Array Nat := #[0x2bfe194108730,0x27fe1d4108730,0x27f61e4308730,0x2bfe195210730,0x27fe1d5210730,0x27f61e4214730,0x33f5c96118730,0x27fa1e5148730,0x27f21d2150330,0x33f1ca6150330,0x33f58b7150330,0x27fa1c5150730,0x33fdd85150730,0x27fa1f5250730,0x33fddb5250730,0x2bf6085458730,0x2bf60a5358730,0x2bf60a6458730,0x2bf60a6558730,0x2bf60b6558730,0x2bf6184288730,0x2bfe194188730,0x2bf61a5488730,0x27f61e5488730,0x27f61f4294730,0x2bfa0a4398730,0x2bfa0a6498730,0x2bfa0a6598730,0x33f9967298730,0x2bfa0b6198730,0x2bfa0b6498730,0x33f5d95210731]
private def triD8Page69 : Array Nat := #[0x27f6027210731,0x2fd2055210b31,0x33f5d95210b31,0x2bfe195210b31,0x27fe1d5210b31,0x33fe197010b31,0x27fe017210f31,0x27fe017214731,0x33f5da4214731,0x27f61e4214731,0x33f2197014b31,0x33fe197014b31,0x27fe017214f31,0x27fe017215331,0x27f6007255331,0x3af90c4258331,0x2bf6085358331,0x2bf60a4358331,0x2bf60a5358331,0x2bf6004358b31,0x2bf6005358b31,0x2bf6005458b31,0x2bf6024358b31,0x27f6007259731,0x27f6037259731,0x27fe017294731,0x27f6027294731,0x27fe017294f31,0x27fe017295331,0x27f6027295331,0x27f61c5298331,0x27fe1d5298331]
private def triD8Page70 : Array Nat := #[0x27f61e4298331,0x27f61f5298331,0x27f6027299331,0x27fe017299731,0x33f5d92108740,0x2bfe192108740,0x2dfe153108740,0x2bfe193108740,0x27fe1d3108740,0x2bfe193208740,0x2bfe195208740,0x3779cd5308740,0x2fde055308740,0x2bfe195308740,0x27fe1d5308740,0x2bfe197308740,0x2bf61a5308740,0x3b75ce6308740,0x2bf61e6308740,0x3b79ce6308740,0x2bfe1e6308740,0x36f5d27308740,0x33f5da7308740,0x33f5db3108740,0x27f61f3108740,0x33f5db3208740,0x27f61f3208740,0x36f5c9410c740,0x36f9c9410c740,0x2bfe19520c740,0x27fe1d520c740,0x36f5d1720c740]
private def triD8Page71 : Array Nat := #[0x33f5d9720c740,0x2bfe19720c740,0x2bf61e620c740,0x36f5d2720c740,0x33f5da720c740,0x2bfe19520cb40,0x27f21d5348740,0x27fa1e3248740,0x27f21d524c740,0x37e54b704c740,0x33f98c7254740,0x33f1ce6254740,0x33f98c7154b40,0x2bfe095358740,0x2bf60a5358740,0x2bf6183288740,0x2dfe153188740,0x2bfe193188740,0x27fe1d5388740,0x2bf61a5388740,0x33f98e7188740,0x36f5d27388740,0x27fe1d528cb40,0x33f5d83294740,0x33f9ce6294740,0x33f98e7294740,0x33f5db3294740,0x2bfa065398b40,0x2bf2097198f40,0x2bf2057298f40,0x2bfe1932c8740,0x2bfe1952c8740]
private def triD8Page72 : Array Nat := #[0x2fd20553c8740,0x2bfe1953c8740,0x27fe1d53c8740,0x2fd20552cc740,0x2bfe1952cc740,0x27fe1d52cc740,0x2bfe095358341,0x2bf60a5158341,0x2bfa0e5158341,0x2bf60a5358341,0x33f54f7058b41,0x33f98d7094741,0x33f9ce6294741,0x33f94d7098b41,0x2bfe017298f41,0x2bfe014358b51,0x2bf6024358b51,0x2bf2097098f51,0x2bfe017298f51,0x2bfa0a7098f51,0x37f9d5740c810,0x3bf615760c810,0x3bfa15760c810,0x37f5d6740c810,0x37fa147348410,0x37f1cc5250410,0x37f14c7250410,0x37f14e7290c10,0x37f6007348421,0x37f6007350421,0x37f5507358021,0x3bf6047358021]
private def triD8Page73 : Array Nat := #[0x3bf6107358021,0x3bf6187358021,0x3bf1cd2158021,0x3bf1d13158021,0x3bf1cd4158021,0x2ff20d5458021,0x3bf5516358021,0x3bf5526358021,0x3bf1d33158021,0x3bf54b3158021,0x2ff20d5498021,0x3bf5526398021,0x3bf5d95408430,0x3ef9d15408430,0x2ffe1d5408430,0x37f9d57408430,0x3bf6117608430,0x3bfe117608430,0x37f5527188430,0x2ffe015210831,0x2ffe016210831,0x3bf5884258031,0x3bf5944258031,0x3bf5907258031,0x3bf94c7258031,0x3bf98c7258031,0x3bf2116258031,0x3bfe116258031,0x3bf58a4258031,0x3bf5937258031,0x37f1d07058831,0x3bf5907058831]
private def triD8Page74 : Array Nat := #[0x37f1d37058831,0x3bf5937058831,0x37fdd37058831,0x2ffe016290831,0x2ff6035290831,0x37f5d5720c440,0x3bf5d6620c440,0x3bf54c7258041,0x3bf94c7258041,0x3bf6147358041,0x3bf6047358051,0x3bf6107358051,0x37f9cd5208510,0x37f9cd5210910,0x2ff61c5318910,0x3bf5d46318910,0x3bf9d46318910,0x3bf1915318910,0x3bf1957318910,0x37f9d57318910,0x2ff61e5318910,0x3bf1967318910,0x37f5d67318910,0x37f9d67318910,0x3bf14f6218910,0x3bf194624c910,0x3bfd94644c910,0x37f214764c910,0x37fe14764c910,0x3bf197644c910,0x3bf18c6254910,0x2ffa0c6254910]
private def triD8Page75 : Array Nat := #[0x3bf1906354910,0x37f20c7654910,0x37fe0c7654910,0x37f1937254d10,0x37f9cf5290910,0x3bf60863c4110,0x3bf61463c4110,0x3bf18d52c4110,0x3bf19462cc910,0x3fb61462cc910,0x3fba1462cc910,0x3bf18c62d4910,0x3fb60c62d4910,0x2ffa0c62d4910,0x3fba0c62d4910,0x37f2197010d21,0x3bf5506318121,0x3bf1954318121,0x3bf2057018d21,0x3bf2197018d21,0x37f5517018d21,0x2ff6006550d21,0x3bf90831d8121,0x3bf55063d8121,0x3bf55363d8121,0x37fdd47448530,0x3bf6107648530,0x3bfe107648530,0x3ef1d15448530,0x3bf1d95448530,0x2ff21d5448530,0x37f5517288530]
private def triD8Page76 : Array Nat := #[0x37f2097014531,0x37f9097014531,0x37fe097014531,0x37fe117014531,0x3bf219720c540,0x37f1d47348540,0x37fcca71d4140,0x3bf18b31d4140,0x37f5cb31d4140,0x3bf4cb61d4140,0x3bfccb61d4140,0x37f20d7014541,0x3fd215710cb10,0x3fde15710cb10,0x37f9cd5210b10,0x2ff60a5310f10,0x37f94e7210f10,0x37fa147348710,0x37f1ce4248710,0x37f1cc5250710,0x37f14c7250710,0x37f9cf5290b10,0x2ffa0f5290b10,0x2ff6085390f10,0x37f14e7290f10,0x37f1c85150730,0x2ff6085150730,0x2ff60a51d0730,0x37f9ca51d0730,0x2ffe015210b31,0x37f5497010b31,0x37f2097014731]
private def triD8Page77 : Array Nat := #[0x37f9097014731,0x37fe117014731,0x2ff6035290b31,0x3bf61e6308740,0x37f9c9720c740,0x3bfe19720c740,0x2ff205520cb40,0x201e81280940140c5,0x201d41680a80540c5,0x40640c4282b40bc5,(natLimbs [0x1f,0x203542680881087c0ac7]),0x1bc82a8081360300ac6,0x13603a40c1bc0bc5,(natLimbs [0x16816408,0x808017f80c1581600649]),(natLimbs [0x247,0xe42442981c2284a08507]),(natLimbs [0x303802,0x581e42847e4a08524048]),(natLimbs [0x1,0x400203981e4058081607]),0x1e40d8082664001646,(natLimbs [0x18,0x400581c4364018081607]),(natLimbs [0x203,0x802d81c4a24058081107]),(natLimbs [0x15,0x802581c01980847c1147]),0x2281782,(natLimbs [0x2c16c0,0xec02c180bd0c90b02288]),0xbc0380ac0c81fc5,(natLimbs [0x306,0x8c180bd0acc280f70207]),(natLimbs [0x1580bec1ac0,0x6c290b10ad0cac00044a]),(natLimbs [0x17804,0x6c06c290b10c80aec008]),0x440380c50b2c002286,(natLimbs [0x15,0x90b2c150ad0c80bc1fc7]),(natLimbs [0xb,0xc0450b01fd0cac140ac7]),0x2c16c010c90b00bc2286,0x15ac0c0bc0c01fc5]
private def triD8Page78 : Array Nat := #[(natLimbs [0x241,0x640242503580901c1647]),(natLimbs [0x242,0x641503182980901c1187]),(natLimbs [0x141680443e80,0x940c28808482601c418a]),(natLimbs [0x204408,0xc84940e80808428a01c8]),(natLimbs [0x15940f40,0x408601e80947c4188249]),(natLimbs [0x1b817802,0xf40408680947c4a201c9]),0x1400203981c0bc1f06,(natLimbs [0x17,0x800247d8080ac41a4107]),0x10647e4100ac0641cc6,(natLimbs [0x242e42,0x641ac0e4158098040f48]),0x1000415981c0bc1f46,(natLimbs [0x202,0x103242581d80a4141187]),(natLimbs [0x203982,0xc8af40242580a47e0208]),0x1000640d8080441ec6,0x2c00d80a4100441ec6,(natLimbs [0x206,0x802581c0198084281f07]),(natLimbs [0x83802d07301,0xf00ac0c418c28c05024a]),(natLimbs [0x107104801,0x801401300a0acc281349]),0x18701f008c001605,0x180160af0082005,(natLimbs [0x838c0,0xf01d027008c00c044188]),0x140010270080ac1186,0x100050270080440e86,0xc1486b01f008c101606,(natLimbs [0x1,0x400086b01f0090241387]),(natLimbs [0x1,0x400086b01cc0f0081347]),(natLimbs [0x17,0x40002b42282898080ac7]),0x242847d8088ac1345,0x247c42b4190bd8081f06,(natLimbs [0x1,0x400206981d80a4101607]),0x18080450280304,(natLimbs [0x240181,0x101e42e4a180987c0348])]
private def triD8Page79 : Array Nat := #[(natLimbs [0x241580,0x580a42e4a101d8280308]),(natLimbs [0x87141540e01,0xe8094044a1428418824a]),(natLimbs [0x87002,0xc01680a01c4a14281348]),0x1400015981c0bc1386,(natLimbs [0x1,0x400203981e40d8081347]),0x242641980901e4001646,0x10364264018118080446,0x100040440bc1145,0x2c0250a240421c5,0x2c00c1b047c17c5,(natLimbs [0x16006,0x581800981c15847c1148]),0x6601e01802dc005,0x6601e019c1402dc106,0x202f40e01806601dc106,0x32c082080850a2c106,(natLimbs [0x2c7c03,0x2c16c0908408c0a2c108]),0x161c0c08c0840bc09c6,0x17dc0808408c0a009c6,0x140024100ac17c5,0x2466c0a47c0ac0301186,(natLimbs [0x207005,0x981800981e0684281f08]),0x2c00c04042817c5,0x1c00805c1f80305,(natLimbs [0x83,0xb010c0f018c281040b07]),(natLimbs [0x306700740,0x884b018c0cc7c820c149]),0x174090640ac0a01186,(natLimbs [0x141541,0xc0f40817c20a01c2288]),0xb408c7f01c1f88681387,(natLimbs [0x286,0xb01f409066c0402c0a07]),(natLimbs [0x1,0x400086b01cc0c0301287]),(natLimbs [0x5,0xf408208c7e01d40c1207]),0x3201c2060184]
private def triD8Page80 : Array Nat := #[(natLimbs [0x246,0x641645206981c03002c7]),0x1410c0e01821c4,0xc100a021c3,0xc0c12021c3,(natLimbs [0x5d04,0x150250bcc2808c0ac8]),0x580080ac2004,0x650bcc7d01c2001386,0x100040a021c4,(natLimbs [0x141541,0x141e0b002c8268084188]),(natLimbs [0x2c01401,0x141e0b01180ea8081609]),(natLimbs [0x2a41681641180e,0x80ae0640b241d82402cb]),(natLimbs [0x1401000,0x40010b241c02d8081609]),(natLimbs [0x84941,0x680940541d4280a08248]),(natLimbs [0x1,0x400011b80e8080381347]),0x2401a80c0681f85,(natLimbs [0x1,0x400241d0b00a18081347]),(natLimbs [0x44401,0x801642980b00c1601308]),(natLimbs [0x2,0x1c0ce42980b00c1347]),0x247c4298080ac0e85,0x240180ac1f84,(natLimbs [0x2,0x401902f80e4058081087]),0x1000415a8082085,0x1b800247c0b00a24106,0x380c15947c2000b00e06,0x2401947e8081f81586,(natLimbs [0x2,0x40181f947e80e8080f47]),(natLimbs [0x2,0x401902f80d80a4141e47]),(natLimbs [0x445020c1,0x7008c28160c0441e80c9]),0x280cc2b0081bc1681306,(natLimbs [0xc24c2,0x816700902041cc0280c8]),(natLimbs [0xd106,0x8013008c2804a80d0208]),(natLimbs [0xc2502,0x380e02f008c04c0041c8])]
private def triD8Page81 : Array Nat := #[0x128080040ac2085,(natLimbs [0x1,0x40118082280a041c2087]),(natLimbs [0x143,0x941541e8088254100a07]),(natLimbs [0x1,0x400016780c8268081307]),(natLimbs [0x2,0x40181f947e80e8081307]),0x1400180a4100a01b46,(natLimbs [0x2,0x1c0ea47d80a4101607]),0x47e42980a80c1085,(natLimbs [0x180,0xd40147e80942a0214147]),(natLimbs [0x43,0x482680b40141d47c0a07]),(natLimbs [0x1,0x416b80c8268081087]),(natLimbs [0x2,0x401947c1f80ae8081087]),0x100064158080a01b46,(natLimbs [0x1401,0x400002c0ad8081608]),0x14154048240b00a05,0x1400011b80c0b01346,0x2401a0ad42280c1f86,0x140000a00b01345,(natLimbs [0x43541,0x8268094214294000a08]),0x100040eb80c0b01106,0x2401804280c1f85,(natLimbs [0x1,0x44464218080a01107]),0x2000a0a240421c5,(natLimbs [0x6603981,0xc00816a42841b00c1349]),(natLimbs [0x16,0xc0100060a020a4001b07]),0x1664281864001605,(natLimbs [0x15806581,0xc00841a42816700c1109]),0x2401b80d02c47c1b06,(natLimbs [0x6,0x780d02e4004bc0441207]),(natLimbs [0x6603981,0xc00902f80c41a4041109]),0xc188700f41fc4,0x1b2c080980a01fc5]
private def triD8Page82 : Array Nat := #[0x440380d50aec0421c6,(natLimbs [0x1b,0x2c0ac110d90ac1fc0a07]),(natLimbs [0x1b00a2c26c0,0x2c290ad0b10dac04038a]),(natLimbs [0x1b280,0xb40408601d47c8240a08]),(natLimbs [0x6,0x400808547c2680a14107]),0x310b147c2041605,0x3280a01d4102085,0x1602c82,(natLimbs [0x6,0x400902f80c0464101ec7]),0x2401b80d02c4281b06,0xa03981c0324164101607,(natLimbs [0x16816411,0x80e8160c1b0640b002c9]),(natLimbs [0x1701,0xc83811b80cc2817cc048]),0x168c280b280c1285,0x1380cc2804017c0e86,0xc281640b280c1045,(natLimbs [0x12,0x3016b80c044c1417c7]),0x300eb80c040c2817c6,(natLimbs [0x16380,0xf40906701c838c7c1208]),(natLimbs [0x8c7c1f,0xb01c16380f40817cc149]),0x202c01f80c2882082686,0xb408c7c1641f88a01347,(natLimbs [0x24018c10c7f40,0x906486b01e80c0e8088b]),(natLimbs [0x1,0x340906416b80c0441107]),(natLimbs [0x2401b40906,0x415b01cc7c11a80c080a]),0x201c17c2083,0x1c00811b80c0301f86,(natLimbs [0x1000,0x40eb80cc2417c0401048]),(natLimbs [0x16,0x4c2b01c19815a80c1107]),(natLimbs [0x83,0xb01e02f80c418c041107]),(natLimbs [0x1b00e,0x380ec04c7e01c2084188]),0x202f80c07021c4]
private def triD8Page83 : Array Nat := #[(natLimbs [0x6400,0x80e8c7f01c86a80c1208]),0x202f80c41a01c2005,0x47e42895981e80c1346,0x8520a241021c4,0x47e42a03981c0a01346,(natLimbs [0x3000,0x80ea47e03981e4101608]),(natLimbs [0x206806,0x400981e47c0864101608]),0x100041b02084,(natLimbs [0x6400,0x811a47c15981e4141608]),0xc2411821c3,0x14080402083,0x201d4082083,0x140a01c2083,0xc2416421c3,(natLimbs [0x16,0x8c2800701c1581201607]),0x202f80c424c000441206,0x3201cc102084,(natLimbs [0x3,0x80e8c7e80c0381347]),(natLimbs [0x204380,0xe02c424c284be01c1208]),(natLimbs [0x4b,0xe040c28c0016021e01c7]),0xc188700e81fc4,0x20400a10b142813601c6,(natLimbs [0x6,0x40160414280a10b01347]),(natLimbs [0x4083201c0e,0xb80c4254290b1400818a]),(natLimbs [0x4001,0x10b142883140201c1608]),0x44c0318098281585,(natLimbs [0x1,0x40010324258080681187]),(natLimbs [0x44d03242,0x401418d80982a40c41c9]),0x240198080690281186,(natLimbs [0x1a018802,0xe4250304ad80902841c9]),(natLimbs [0x242,0x402001d0318090281187]),(natLimbs [0x1a002,0x401980640e41580841c8])]
private def triD8Page84 : Array Nat := #[(natLimbs [0x2c0,0xc41f02b0080310201187]),0x1700700b0281580306,(natLimbs [0x1a018c014c2,0x4c0f02b00a033005020a]),(natLimbs [0x162030c0,0xcc2441f008c170050209]),(natLimbs [0x1a018802c00,0xcc24c1700b006031020a]),(natLimbs [0xc2701,0xb00b004c0cc1502041c8]),0x2401902300b0040e86,0x102300b028c0c03041c6,0x1400102300b0041606,(natLimbs [0xc0,0xf00b005020c1403041c7]),0x2c00d02300b0041106,(natLimbs [0xc26c0,0xc119023008c1441f0048]),0x2401902300b0041146,(natLimbs [0x41cc2,0x603302ac0f0090201188]),(natLimbs [0x2,0x401982825d80841c1187]),0x1400240d8098041846,0x2c00d8090281845,0x240198090281585,(natLimbs [0x1,0x40010324258098041587]),0x24141182883,0x6400a41640c0441206,0x2401a41640c0401286,0x1680a0044c1700417c6,(natLimbs [0x2cc2701,0xc00c1a417c28887e0289]),(natLimbs [0x106,0x402401b4080ac87c0e87]),(natLimbs [0x106,0x402c00f40b0040441107]),(natLimbs [0x22906402,0x401b00701f40887c1149]),(natLimbs [0x6,0x400903b01d0270040e87]),0x2c00c0400310281286,(natLimbs [0x11,0x806740c4bc0390281347]),0x6400b0041b41145,(natLimbs [0x18c1,0x421f4081620281580808])]
private def triD8Page85 : Array Nat := #[0x2401b00680c21c5,(natLimbs [0x4,0x2884b016207f00c1307]),0x304bf00c03a4140e06,0x4000b00680c0481086,(natLimbs [0x6,0x401cc141582c70041107]),(natLimbs [0x5,0xc00a03981c0480e90287]),0x640084198024100ac6,0x2401a4100ac1045,(natLimbs [0x106402,0xc00f40b01c83b0001208]),(natLimbs [0x106,0x402401b4080ac87c1187]),(natLimbs [0x106,0x402c00f40b01c87c1347]),(natLimbs [0x106402401,0xb40b01c868c130001389]),0x650bf0000ac1185,(natLimbs [0x6,0x400886b01d0270001387]),(natLimbs [0x2,0xc00d04a4181b207c1047]),(natLimbs [0x206,0x806581c0084190281607]),(natLimbs [0x6504028,0x808c0878084240a101c9]),0x101c17c2083,0x101c17c2083,0x86780b4000664182286,0x178080008644182286,0x18c22c2,(natLimbs [0x381780b80,0x78000ac4a02284e017c9]),0x1822817c3,0x15841821c3,0x28084182283,0x17c15821c3,0x380b4048648202085,0x17c1582083,0x340022817c3,(natLimbs [0x87002c01,0x780812901c4a14281349]),(natLimbs [0x87006b80812,0x901d4044a1428418824a])]
private def triD8Page86 : Array Nat := #[(natLimbs [0x1540412,0xb8094181614280381189]),(natLimbs [0x12,0xb80a47c4284a24110387]),(natLimbs [0x12,0xb80847e42a4a08690387]),(natLimbs [0x12,0xb80947d42a0254120387]),(natLimbs [0x142,0xc4a380812803a0254287]),(natLimbs [0x147c83803,0x942b4038088654101589]),(natLimbs [0x1b,0x401740e4280bc1581207]),0x22c1581f83,0x240380802c12a4180386,(natLimbs [0x1400,0x380812b40c1580381348]),(natLimbs [0x86483803b80b40,0x142947c05d410821404b]),(natLimbs [0x15a06901,0xd4008a00bd42881a0209]),0x247c42901c0581d45,(natLimbs [0x15b80b40,0x486542947c8214164189]),(natLimbs [0x1,0xc1078081fc0700e87]),0x47e4280bc1884,(natLimbs [0x147,0xc42a8090478220654247]),(natLimbs [0x2c0f80886402,0xc82c001428820048080a]),(natLimbs [0x15941780b40,0x486482142947c049400a]),(natLimbs [0x17f40,0x547d42b8088654141588]),(natLimbs [0x204,0x401340e4280bc15a4007]),0x1581f82,(natLimbs [0x243780,0x810582002e42a41a4008]),(natLimbs [0x1043,0x740c10780a4281581108]),(natLimbs [0x17c86780b40,0x542947c820059415400a]),(natLimbs [0x2d82000,0xe0450678084264001209]),(natLimbs [0x2,0xf8090664044a00381107]),0x106780811447c1585,(natLimbs [0x1,0xc01412b8081fc0a01207]),(natLimbs [0x103401c01380,0x8104c00c2b0210181f4a]),(natLimbs [0x28822,0x8020c00c0780a0642a48]),(natLimbs [0x15808780,0xa064c28288424c020209])]
private def triD8Page87 : Array Nat := #[(natLimbs [0x15901,0x8c1380a064424c140388]),0xc00c100380a00bc5,0x300080390182045,0xc041b7020c140a00bc6,0x20c142b78090182046,0x1580301fa0204,0x20201981f83,0x7012b808068c281606,0x3808038c102084,0x18058000640ac1605,0x2680b00ad82020822c6,(natLimbs [0x6401401,0x18220ac12810640c17c9]),(natLimbs [0x140540,0x28210ac82406540c4188]),(natLimbs [0x1401000,0x40010ae82006540c17c9]),(natLimbs [0x282,0x1b147c13b0081041647]),(natLimbs [0x2,0xc00c10647f0081864107]),0x15947c1070081854106,0x381202083,0x1400015822c4,(natLimbs [0x1,0x40018220ae41240c17c7]),(natLimbs [0x2c00,0xc12947e8210430081108]),(natLimbs [0x15947c12,0x90428208a04254170089]),(natLimbs [0x12,0x947e8210401170081687]),0x12a47e01d81a4170086,(natLimbs [0x2c00,0xc12a47e04182241417c8]),(natLimbs [0x241582,0x300a42a47c81b0424008]),(natLimbs [0x7104282,0x147c1288244194170089]),(natLimbs [0x2c00,0xc12947d04282141417c8]),(natLimbs [0x204002,0xc00d82247c08e41417c8]),(natLimbs [0x25024000,0x404282380947d4141609]),0x85a4160bc2284,(natLimbs [0x9883802c86780,0xac0c82d47d4248200d8b])]
private def triD8Page88 : Array Nat := #[(natLimbs [0x1,0x604582240e41417c7]),(natLimbs [0x2,0xc00e04582241641017c7]),0x2401b8090644281586,(natLimbs [0x2,0xc00d06780803a4141947]),0x1400102502005c1286,0x2e026021c000645,0x2e026021c14065c106,0x206780a02602002dc106,0x106780902502002ec106,0x178090650250201186,0x1400017c2284,0x140017c2283,0x1680e80ac1182881606,0x247e42812b80a4101606,(natLimbs [0x12,0xb80a42847ec0c9581347]),(natLimbs [0x12,0x802780a47c4291841f07]),(natLimbs [0x2001,0xec0c82f80817c2008]),(natLimbs [0x380,0x8866c0c82d47c8201347]),(natLimbs [0x1,0x400340c1580bc0381947]),0x241006817c1604,0x10780a47e42b01c82c6,0x10780847e4280ac1086,(natLimbs [0x15,0x947c08c81901d4140bc7]),0x2c00c17c1fc4,0x7017c1fc3,(natLimbs [0x17f80,0xac0c82e82104547c1108]),(natLimbs [0x380,0x8866c0c82d47c8201107]),(natLimbs [0x1b,0x400740e47c0bc1581987]),(natLimbs [0x106401,0x7809021018c2805c08c8]),(natLimbs [0x103001,0x102005b808c280850188]),(natLimbs [0x1,0x50678090200a00cc7]),(natLimbs [0x1401000,0x40000668201b00a017c9])]
private def triD8Page89 : Array Nat := #[(natLimbs [0x1ac01401,0x340c06408c15808417c9]),(natLimbs [0x16a43,0x408008982300a41802c8]),0x641601843,(natLimbs [0x1540,0x41b08a142b0082281208]),(natLimbs [0x47002,0xc00f0082a444a4281208]),0x2c00f0080382005,0x380a0181281594285,0x178094280681601286,(natLimbs [0x86780802,0xec0c82d4288200300889]),0x1ea0bc1582044,0x12b8081182884,0x380812a42a4180381646,(natLimbs [0x1,0x400012b80803a40c1347]),(natLimbs [0x47,0xe4291b02602c80bd0647]),0x2c00e04582240022c6,0x30094001842004,0x38081060181594285,(natLimbs [0x1282,0x10441078094281614008]),(natLimbs [0x86,0x78080654281608214007]),0x1c00e0458220bc2046,(natLimbs [0x141b80810,0x68200ac16542802c0d89]),(natLimbs [0x6643,0xad82380a42816a4188]),(natLimbs [0x1400,0x12b80ac0c1580381348]),(natLimbs [0xc0,0x15ac0f8081041841107]),0xc0780a0660202085,0x206b80a0642020205,(natLimbs [0x206b80,0xa064418c284a20201108]),0xc008af020c1017cc0c6,0x140008af02017c1186,0xc04847020c0cc1417c6,0x100048af02017c0e86,(natLimbs [0x7084702,0x2067808c10418c150249])]
private def triD8Page90 : Array Nat := #[0x1400006817c1385,(natLimbs [0x15,0xac0cc01024c7c17c0687]),(natLimbs [0x1,0x400012b808038c0c1347]),(natLimbs [0x102,0x7808c28c0c0384181287]),0x38094020644a14242286,0xc0022817c3,0x720201f80484,0xc1b80a0660202045,0xc18c1140c0681f85,0xc1940e0201f84,(natLimbs [0x16c0982,0x642b40c17c1581b24049]),0x247c4290480ae4145,(natLimbs [0x1b,0x182000ec0847c17c2087]),0x16011447c1584,0x2c0d40822c20a02021c6,0x2070069408c281e60246,0x140a0202083,0xb02082,0x520241fd4084,(natLimbs [0x1400,0x20ad8218260324101cc8]),0x580080704281585,(natLimbs [0x204002,0xd82000d8260304281d08]),(natLimbs [0x21,0xd0b047e4298240ac0847]),0xc0a02540c1fc4,0x1400012b8080ac1206,(natLimbs [0x1,0x400043a41d80c0bc1207]),0x38094288180ac1042886,0x124280bc0ae4005,(natLimbs [0x2,0x401906780a40580c0f47]),(natLimbs [0x101cc1,0xb80a06700cc14c104208]),0x10547c05e81c17d4106,0x247c428c208ad80c1286]
private def triD8Page91 : Array Nat := #[(natLimbs [0x2,0x410647c17d80e4101b07]),(natLimbs [0x1,0x400022f80a80d4101847]),(natLimbs [0x142,0x20ac81b40547e80c0bc7]),0x1400241180c0bc1846,0x1000481a80c21c5,0x144542280c8194140bc6,0x1000580e4140bc1846,(natLimbs [0x2,0x401906780980e4141bc7]),0x140124182080b02286,(natLimbs [0x1,0x41b380a80c8181087]),0x100040bc0ac1985,(natLimbs [0xa484,0x1680d42803700881c8]),0x280c21c1201d04,0x47e4288acc202c45,(natLimbs [0x2,0x40180da42980e4041b07]),(natLimbs [0x44802,0x1642980f0081b01208]),(natLimbs [0x648320ad42,0x42741780942a80c818a]),(natLimbs [0x1,0x410780a80d4001847]),0x1000640180c0bc1846,0x181580c28a4044,(natLimbs [0x46,0x40141724280380a24047]),0x104a41a40581580c0386,(natLimbs [0x10483042,0x540101e80d42a0b08189]),0x1b028a4024280a05,(natLimbs [0x2,0x401ac0982047c1b180c7]),(natLimbs [0x6,0x60458204be40180c1207]),(natLimbs [0x101,0x8c10c0b00cc140384247]),0x242580ec090280385,(natLimbs [0x204,0x2582001980c4281d07]),0x3000980e4140381946,0x242641980e01e4101046,(natLimbs [0x2,0x201d07241980e4101047])]
private def triD8Page92 : Array Nat := #[0x140001b18200a01d06,(natLimbs [0x140b40,0x8e80c81947d01c4248]),0x100060418200a01d46,(natLimbs [0x246601e40a42,0x582181580e4324064bca]),0x30670b0c280a00385,0x241c1fd87c0b01c45,(natLimbs [0x387c06,0xb8144844ac08c0b38108]),0x187d8294220320645,0x2c00c20187c0bc1846,0x287c8284340b10305,0x18687f80a81021c0a06,0x5d87c1fe41c0b05,(natLimbs [0xa,0x384ac1fc4db8100b07]),(natLimbs [0x83416740,0xe41d87c2002880bd8109]),0x11b40e87c8280501bc6,(natLimbs [0x1,0x400016740c0300b01e47]),(natLimbs [0x244,0x181380a41c0e80301587]),(natLimbs [0x17,0xf80800041d87c1580307]),(natLimbs [0x18402d41,0xd4001078088a207c8189]),(natLimbs [0x2,0xe41c00c28907c0be0287]),0x2c00c0b18100300f46,(natLimbs [0x2,0xf8081058104ac0301087]),(natLimbs [0x16,0x402401b40c0b107c0f47]),(natLimbs [0x2,0x181016740c0be02821c7]),(natLimbs [0x10,0x402401b80841d07c1587]),(natLimbs [0x1,0x400017f8080ac0301e47]),(natLimbs [0x10,0x402f8088290ac0300f47]),(natLimbs [0x10,0x402401b8080ac8280f47]),0x2030c270100b00ac5,(natLimbs [0x10,0x402001f8090188281f47]),0xc0064250320b025c6,0x1fd87c4700b241c1e46]
private def triD8Page93 : Array Nat := #[(natLimbs [0x1,0x400042ec0c4240b00e07]),(natLimbs [0x1,0x400103242640d8101b07]),0x20287c4700be8101846,(natLimbs [0x1,0x400042ec0c41c0bc0e07]),(natLimbs [0x2,0xc00c1fd87c0b04241e47]),0x48780403187c0b241c6,(natLimbs [0x8,0xd42458687c82a8100b07]),0x2401816421c4,0x55813a87c8280b105c6,(natLimbs [0x241,0x780817d81005e41c0307]),(natLimbs [0x380,0x800017c44240d8101847]),0x14ad4228100bc0a05,0x340c1640bd87c1846,0x340c1640b187c1b46,0x10324258101b01585,(natLimbs [0x307,0xd02ac0c1190b08304347]),(natLimbs [0x11801,0xec0f02907f0b08330048]),(natLimbs [0x30044a,0xc830c2780907f02885c8]),(natLimbs [0x283,0xc2707d02b80885c1bc7]),0x30080f42883,0x2c8a30080468100cc6,0x2c00c0370098100f46,(natLimbs [0x2,0xc0218101b02ca4001207]),0x2401a4030082285,(natLimbs [0x2581,0x22ac0c17e0281b00888]),0x28114000bc1844,0x10402f8088a10281846,0x2c00c0bd07c1845,0x2401821e0b107c1146,(natLimbs [0x2f80,0x81050324244ad8101088]),(natLimbs [0x10402001,0xd81380a4250301160289]),(natLimbs [0x2,0x401810780a40d8101087])]
private def triD8Page94 : Array Nat := #[(natLimbs [0x17,0xc00380803707c1580307]),(natLimbs [0x10,0x402c00f8088280301087]),0x10402401b8088281586,0x2030c25020c0f0101b06,(natLimbs [0x1,0x4002030c24c0f0101b07]),(natLimbs [0x1,0x400017f8090230101607]),0x2030c270101b01585,(natLimbs [0x2c00,0xe030c241078088281088]),(natLimbs [0x2030c2,0x78081044af011020c008]),(natLimbs [0x10,0x402401b808c0c8281087]),(natLimbs [0x1581048a,0x101c4254028120b08189]),(natLimbs [0x6402c00,0x88a026281140101c8189]),0x241b045815a02822c6,(natLimbs [0x6,0x604740c4bd07c15829c7]),0x15b40c11107c1845,(natLimbs [0x10484,0x4c0b020424c030100a08]),0x10188282c83,(natLimbs [0x5,0xc00a82104416207c0e87]),0x20458201142944,0x15ac0f0101101845,(natLimbs [0xc0,0xac0c159027010c001847]),(natLimbs [0x15802,0x401b40c466c0907c0f48]),(natLimbs [0x15,0x806740c00841907c0f47]),0x300080690280481186,(natLimbs [0x6,0x442ec0c00a4040480f47]),0x6400841a40e4040f46,(natLimbs [0x5,0xc00815ac0c8280381347]),(natLimbs [0x41812,0x8c06c0c1590bf0140388]),0x64008c0c0388281346,0x280901c2083,0x15b40c0640be4181b06,(natLimbs [0x87101,0xd4068084a14284188248])]
private def triD8Page95 : Array Nat := #[0xbe41822821c4,(natLimbs [0x1,0x40020bd41803a8081187]),(natLimbs [0x1,0x400015b40d8080381347]),0x11b010a47c4280ac8546,0xbe4280642880f45,0x1000c1fe8080700e86,(natLimbs [0x1,0x43740e4298081581107]),0x2c00e4058080381106,0x180a4041141584,0x140024100bc1585,0x16c0c82e8080381206,(natLimbs [0x382,0x20ac06641041980a40c7]),0x1400241180a40c1846,0x181201d80a4141605,0x100064140bc1585,0x682147c21c1628086,(natLimbs [0x180,0xa04640c06782041a4147]),0x1000640e4158081846,(natLimbs [0x382,0x20464124158084180647]),0x2c00d80a4164101846,0x240198084281585,0x10201f01f83,0x2c00d0200481f85,0x240180590201f85,(natLimbs [0x18,0xc000c0c2b42882280bc7]),(natLimbs [0x2,0x40181f8c7d0230081187]),(natLimbs [0x18,0x802c2c8c7c1f90200bc7]),(natLimbs [0x2,0x40181f8c7d0230080e87]),(natLimbs [0x2c06c0,0x2c1a0bc02f009020c0c8]),0x100050230082085,0xc1f8c7d06b0090201347,(natLimbs [0x2,0xc00cc7c1f90230081107])]
private def triD8Page96 : Array Nat := #[(natLimbs [0x2,0x40181f8c7d0230081147]),0x2c00c0310201f85,0x2c00d0200bc1f85,0x166c2ac030090201686,0x24019020c0c1f85,(natLimbs [0x2ec0c41,0x9072c13008c280390249]),(natLimbs [0x107001,0x4013008c2ac0c0381348]),(natLimbs [0x436c0,0xcc03008159024c284188]),0x15ac0f0081101845,(natLimbs [0x1048c0,0xf008418c7f020c110248]),(natLimbs [0x1,0x40008af0230090241187]),(natLimbs [0x1,0x48af0230090240e87]),0x140010270080681386,0x14000c0f0080381346,0x2e80b01c8244,0x41940c21c3,0x240d80806441a01c5,0x38220ac06640c4198086,0x41815821c3,0x2000c82ec0c2028086,0x140024118080681606,0x47e42901c0581045,0x8268081fc3,(natLimbs [0x12a47,0xe41706841806580a01c8]),(natLimbs [0x1,0x2c0c82e8210468081107]),0x140000680bc1185,0x1380bc1583,0x1400240d8080381346,0x100050468200bc0e86,0x100060458200bc1146,(natLimbs [0x8,0xd81d18647c42a4100a07]),(natLimbs [0x46401,0x6c0a4281610ae4041848])]
private def triD8Page97 : Array Nat := #[(natLimbs [0x46401,0x2c0a4281610ae4001848]),0x2c00c466c0847c1846,0x15981e4041141605,(natLimbs [0x46,0x6c0800247c0ae4101847]),(natLimbs [0x1,0x4466c0a41640c1847]),0x206805800981c4281606,0x2c00c466c084281846,(natLimbs [0x3010c0,0xc0f0670be01cc280708]),(natLimbs [0x30bf06,0x7004c7cc0e01cc140488]),0x5c0081590241fc5,(natLimbs [0x6,0x40081fcc7d0250201187]),0x140e01c2003,0x140e01c2003,0x204202413a0bcc2a01c6,0x47e4290380a24045,0x140a01c2083,0x14080ac2083,0x140a01c2003,0x14080402003,0x2070c041b20acc2a0246,0x140000a101c22c5,0x3000901d0182045,(natLimbs [0x12810,0x58158102480ac0640a08]),(natLimbs [0x1681641180e,0x80ae4224240a180802ca]),(natLimbs [0xe,0xa47c0ae42002d8081f07]),0x11a47c0ae4218081f46,(natLimbs [0x2c0846,0x781e03802e4280a24048]),(natLimbs [0x46,0x4016c0a4280a24041587]),0x47241ac084664001586,(natLimbs [0x46,0x4012c0a4280a24001587]),0x466c0980e4064001586,0x24018466c0847c1586]
private def triD8Page98 : Array Nat := #[0x6400a40180c0441206,(natLimbs [0x280b40,0x420a01d47e80c8184248]),0x24018466c084281586,0x300084264164101586,0x1400083b01c0a01286,0x100040400a01045,(natLimbs [0x1,0x740906701c83b00c1207]),(natLimbs [0x20a,0x8c2701c1f8c7c1cc7]),(natLimbs [0x340,0x8008c7f01c1f80a01347]),0x1340906700c0441106,0x1c00b00c0301f85,(natLimbs [0x1,0x60a0c2404300c1047]),(natLimbs [0x46,0x6c0800247c0a24101587]),(natLimbs [0x46,0x6c0800647c0a24141587]),(natLimbs [0x6,0x400825cc2901c0a01187]),0x10004c1844b00c21c6,0x101c1202083,0x4000825d01c2085,0x6400901c0a02005,0x3000901cc042085,0xa01fc2,(natLimbs [0x83042,0x540280d0b142a01c8188]),0x42ec0c41841c0678106,0x16c0c42c41c4181286,(natLimbs [0x1400,0x20bd41941e06a8101cc8]),0x203941541e80a8101606,(natLimbs [0x1,0x400203941e80a8101607]),0x140010b241c1601286,0x140010be4181581286,(natLimbs [0x2,0x401a06941e80a8100e87]),0x2001e8080728100e86,(natLimbs [0x10b,0xc02e4184ad07d8081087])]
private def triD8Page99 : Array Nat := #[0x2401980907c1585,0x2001d80907c1605,0x16c0c42c0bc0b01286,0x140028100bc1585,0x1400240c4180381286,(natLimbs [0x82,0x541681140e8080384187]),0x1400280940c0381946,0x1400240c41c0bc1286,0x20bcc1b01015b0085,(natLimbs [0x1,0x4000c1a0bf0130081587]),0x2c00f00804b0101086,0x3013008158c004,0x2401b00815b0101086,0x14000c0c0bc1bc5,0x140010230130081606,0x2c00f0100bc1085,0x2401b008c0f0101086,0x3013008160c004,0x2001c16300a07c1106,(natLimbs [0x1,0x400206941e80a8101607]),(natLimbs [0x10,0x787c4a041f8100644187]),0x2c00c41c4181f85,0x140028088268101586,0x2401841e40c1f85,(natLimbs [0x1,0x40010b241e40c4181287]),(natLimbs [0x1,0x40010be41a40c41c1287]),0x2001c41a40c1f85,(natLimbs [0x1,0x40020bd41a8128081587]),0x140000381281605,0x140004a24241281586,0x82681041a8094000386,0x2c00e8128080381106]
private def triD8Page100 : Array Nat := #[0x2401a8128080680e86,0x2c00d8118080381106,0x240198100b01145,0x2001e8100bc0e85,0x2c00d8100bc1085,0x2001d8100bc1145,0x2401a40d8098101086,(natLimbs [0x16402,0x401b40c466c0907c1308]),0x6416740c4bd07c1306,0x240180400588281046,(natLimbs [0x2,0xc00e030c240408281047]),0xad0528283,0x24018c0c0408281046,0x580088280a01b45,(natLimbs [0x6,0x40090364240460281147]),(natLimbs [0x16802,0x401b40c466c0907c1088]),(natLimbs [0x16,0x806740c4bd07c4241087]),0x6400a4041601085,0x2401812805c1fc5,0x2c00c1280301fc5,0x286b01d0568284,(natLimbs [0x2,0x701c018868c0c8281287]),0x5c0081601fc4,(natLimbs [0x6,0x400b01c868c0c8281347]),0xa30141b41204,(natLimbs [0x28406442,0xc00a406426c0d07c1089]),0x6400841a40e4041086,0x38178004e04a00ac22c6,(natLimbs [0x842c0c06541,0x800780942816081c088a]),(natLimbs [0x82ec0c06,0x780886542881c0700809]),(natLimbs [0x104,0x1405f808c2901c1207]),(natLimbs [0x1,0x400106780901c0a00c87])]
private def triD8Page101 : Array Nat := #[(natLimbs [0x1,0x40100040000640ac17c7]),0x2c00c10547c0b01206,(natLimbs [0x380,0x8866c0c82d47c81c1207]),(natLimbs [0x2,0xc00c12947c04141417c7]),(natLimbs [0x1,0x780886481d4141607]),(natLimbs [0x107001,0x4010128c290b20ac1348]),(natLimbs [0x1,0x410701d0b0c001607]),0x14000c100ac17c5,0x100040440e817c5,0x1400086b01c17c1386,(natLimbs [0x1701,0xc86812b808c28c0c1348]),(natLimbs [0xc084402c86780,0xac0c82d47d41881c0c8b]),(natLimbs [0x1,0x400012b01d0b00a01207]),0x138081040a0c281b46,0xb01c8690182045,0x6401d0b10182045,(natLimbs [0x1401,0x40000640b00a017c8]),0x2c00c2954280b01206,(natLimbs [0x84082ec0,0xf80802c03142881c0889]),0x2c00c0b02004,0x440cc22c3,0x9f8100bc48c2085,0x15941c02c17c1605,0x15a41c06582402c5,(natLimbs [0x1401000,0x400002e41c1580bc1609]),(natLimbs [0x1588300110a,0xc16808481b80808c160a]),0x42847f80f80843441c6,(natLimbs [0x1400,0x11b80c12b8080381348]),(natLimbs [0x47,0x43a41f80e4280bc1207]),(natLimbs [0x1418,0x411812b8094290ac1208]),(natLimbs [0x12,0x801780a4280a01b64047]),(natLimbs [0x2,0x401816a4280b24041587])]
private def triD8Page102 : Array Nat := #[0x42847f80f80841c4486,0x24001602c43,(natLimbs [0x1,0x141c18542b8081041607]),(natLimbs [0x102c02401,0xb80d0678084224040f49]),(natLimbs [0x102c02401,0xb80d06780841e4041089]),(natLimbs [0x44401801416,0x408808041c160064158a]),(natLimbs [0x16816,0x408808017c1600641588]),(natLimbs [0x1401,0x400015941c0641608]),(natLimbs [0x8,0xc7c02401806402c1307]),0x6404802c0404,(natLimbs [0x1401,0x400015941c0641608]),0x2c0340640684,(natLimbs [0x16,0x4c280181600640f402c7]),(natLimbs [0x1,0xc15816006442817c0807]),(natLimbs [0x2,0x401810647c0ae4101b07]),(natLimbs [0x2,0x1c10647c0a241017c7]),0x10547c8200500345,(natLimbs [0x16402001,0xf80d41147c1040501209]),(natLimbs [0x281,0xb40408147f00a81c02c7]),(natLimbs [0x2,0x401b40547c0501041587]),0x17e4102c83,0x8480a340542147c17c6,0x84b80c15941147c17c7,0x14101842083,(natLimbs [0x44,0x881b80f40415947c0bc7]),(natLimbs [0x83,0x247e0b04481624100bc8]),0x1000415b80c81821c6,0x144780c8194141580bc6,(natLimbs [0x1,0x44464224140bc1607]),(natLimbs [0x2,0x401902f80e4164101b07]),(natLimbs [0x2,0x401906780a4164101587]),(natLimbs [0x2401,0x812b80a80cc281681308])]
private def triD8Page103 : Array Nat := #[(natLimbs [0x2,0x401b80cc280641681307]),0x380c16021c17c4,0x202f80c0681f84,0x380e02c1b01f84,(natLimbs [0x2,0x401ac00c7c0581181b07]),0x20678081842084,0x20678081842084,0x380a06602f80c1fc5,0x380a06602f80c1fc5,(natLimbs [0x2,0x4018088c7c06402c0f47]),0x1400016780c17c1306,(natLimbs [0x1,0x400043a41e4100a017c7]),(natLimbs [0x2,0x40180ea47c0b24101587]),(natLimbs [0x2,0x1c0ea47c0be4101607]),0x47e42810780a80c1086,0x1000416b80c17c1086,(natLimbs [0x28c01,0x80040be47e41e4141608]),0x100041b38081601086,(natLimbs [0x43402,0x641641c0a247c17c8]),(natLimbs [0x2401,0x8164c2b80810680c0f48]),0x1581f82,0x380e02c0401f84,0xe8c7d0442c41305,0x118c7c0480581085,0x380a0641582084,0x23f80a064c2822c1586,0x20678080f42284,(natLimbs [0x16408,0x844408016041c0641588]),(natLimbs [0x1401,0x400002c0ac0bc1608]),0x47e4280b01cd0645,0x2401811b80f0081fc6,0x30081202083]
private def triD8Page104 : Array Nat := #[0x201b00a02004,(natLimbs [0x141b,0x412811b80d4290b01348]),0x1e0b00a02004,(natLimbs [0x100400e,0xb80d4290b01b41041109]),0x24000bc1841604,0x138094280441601046,(natLimbs [0x43,0x242044780a4280a01107]),0x3816ac2806402c1306,0x166c280641081685,(natLimbs [0x16,0xc1b0670b0c2802c0387]),(natLimbs [0x3,0xc281690bc03a80c0e07]),0x58008164c280ac1106,0x5c008168c280ac1206,(natLimbs [0x3,0x80e8c7e80c0381347]),0x64008118c7c0ac1106,(natLimbs [0x44001,0x401041b80982811841c8]),0x87e8280b01344,(natLimbs [0x16001,0x780941c15a82817c1388]),(natLimbs [0x47002,0xc01441c4ad8280bc08c8]),0x2c00c4180b01fc5,(natLimbs [0x1b403,0xb8004af8284d80b38048]),0x87e8280b01384,(natLimbs [0x11884b40,0xc87141c82682a80417c9]),(natLimbs [0x44,0xb40c1181d182a41c1347]),(natLimbs [0x203,0x801780a8280a01b01347]),0x1b580417c1604,0xac0340bc0e02005,0x1811b40c01c0b01fc6,(natLimbs [0x44,0x3780982815980441c7]),0x1400c0502001180686,0x10bc1582043,0x140004244200501186]
private def triD8Page105 : Array Nat := #[0x1c01640c17c1fc1206,0x1b542140e80417c5,(natLimbs [0x1b,0x400142084a80540c17c7]),(natLimbs [0x44401,0x801640d82a4258041b08]),(natLimbs [0x11,0x801ec0f07d0285841d07]),(natLimbs [0x302907,0xc11ac0c97d0b05870048]),0x107f0284ad420c242c46,0x307d02b4204acc0c1d06,0x240180680510281186,0x2c8a107c21c4,0x81a8054140380bc5,0x1820907c21c4,0x2c00c0380bd0281346,0x41d0282c43,0xc0502290284,0x1601382cc3,0xb24141b41304,0x2401a40e4158041b06,0x2001c17e40e07c1206,0x1417f80b0281580346,(natLimbs [0x64442034c2,0x7809020c0f02b00441ca]),(natLimbs [0x1,0x4002034c27004c0c1b07]),0x2034c25020c170041b06,(natLimbs [0x203,0x402cc2400d02087c1b07]),0x2401b0041b00e85,(natLimbs [0x1,0x400017f8090230041607]),(natLimbs [0x17,0xc02c00f80902087c1107]),0x2401b0041b01145,0x2001f00417c0e85,(natLimbs [0x44042c012c0,0xc02c42780982808c41ca]),0x87e8284340b28045,0x2c00c0b04241fc5]
private def triD8Page106 : Array Nat := #[0x15b8081601b01385,0x2c00c12021c4,0x87e82805041c1185,0x1400280417c1585,0x2401811821c4,0x240c17c1b41204,(natLimbs [0x1,0x380982a40c4418041847]),0x4181d02283,0x2c00e80417c1085,0x2c00c0bc1fc4,0x2c1b38088a107c1086,(natLimbs [0x1b002,0x401b80882ec0d07c1088]),0x17e07c1b43,(natLimbs [0x17c02,0x1f80882ec0d07c1108]),0x2f80817c4ad0281846,(natLimbs [0x11,0x802401b40c0b10281307]),(natLimbs [0x11,0x802001f40c0bd0281347]),0x1581b10283,(natLimbs [0x1b,0x401780b0280ac17c1307]),0xb0c141b41304,0x21c02f8090ac87c1b46,(natLimbs [0x21,0xc02401b80901c87c1147]),0x10181142cc3,(natLimbs [0x42c01,0x6c0c42041982805008c8]),0x16380815817c1385,(natLimbs [0x1,0x400011b40c0bc0381347]),(natLimbs [0x1,0x400011a4204ad80417c7]),(natLimbs [0x1,0x400011a4244a00b01307]),(natLimbs [0x1380,0x982a4244a04418041588]),(natLimbs [0x2,0x401a04182240e4141287]),(natLimbs [0x42,0x54148a20b280481901c7]),(natLimbs [0x6,0x402e0b08a28048181087])]
private def triD8Page107 : Array Nat := #[(natLimbs [0x1b406,0x582011b40c4be07c1348]),0x1b7020c170040a04246,(natLimbs [0x2b,0x6702000901887c1147]),0x4000a40e4118001846,0x2401a40c0424101046,(natLimbs [0x8a,0xd027023000c10418c0c7]),0x648af0210bc87c1186,(natLimbs [0x2c0,0xc0e8c1041b0010240687]),0x650bf0000681385,(natLimbs [0xe,0x80304bf40d0280381107]),0x400090280441605,0x424c130000380a05,0x30008038c101100a06,0xc100381141604,0x10150000aec0442c2c46,(natLimbs [0x3021,0x1c81f41481740080341,0xa4110be40cc0580842ce]),(natLimbs [0x84441ac11012c0500,0x40000bc0ac05580842cc]),(natLimbs [0x2702001a41741081240,0xf404805808844c0042cd]),(natLimbs [0x17441,0x900d0bc07ec018082288]),(natLimbs [0x17402901c81c41801,0x50bf40ec0022980ac10c]),(natLimbs [0x1026,0xc15816c1181340ec0580,0x6c0180180841881e820e]),0x181580980041ac102286,(natLimbs [0x176c1181181,0xc80022b40c41ac15808a]),(natLimbs [0x42c028419c14011c05c0,0x23680a81c264174430d]),(natLimbs [0x224084419c1,0x1c042b417402a808178a]),(natLimbs [0x22407dc15c0,0x20be81dc042644342c4a]),(natLimbs [0x7c,0x42d821c11c040000da81,0xc17a0bf40c236809c14e]),(natLimbs [0x234029c15c0,0x2460bdc1241a808228a]),(natLimbs [0x224178084,0x42c02942582081dc11c0,0x5c1740c2ae41a809c010]),(natLimbs [0x22407c42c419c15c1000,0x5c0281e808244434174d]),(natLimbs [0x2ac07c42c419c11c0,0x4809c00234844175c14c]),(natLimbs [0x17408ac15016c0100,0xbc41a40ec11808228c])]
private def triD8Page108 : Array Nat := #[(natLimbs [0x50027,0x2101c81f41481640e40,0x7400803418c1180842cf]),(natLimbs [0x17408041ac11012c0,0x50040bc0aec1580842cc]),(natLimbs [0x54,0x2702001b41081240f40,0x480640181d808c1442ce]),(natLimbs [0x174016c1,0x43c84c42d80ac049]),(natLimbs [0x240,0xc04c1443d80884c42c7]),(natLimbs [0x81681041,0x380ac0042cc0443c84c9]),(natLimbs [0x181ec1581740d80015,0x8436c1042d80841ac04c]),(natLimbs [0x816c1181180417415,0x981ec1442d80841ac00c]),(natLimbs [0x17400,0x6c02c1043d80884c42c8]),(natLimbs [0x240,0x4c00c1043d80884c42c7]),(natLimbs [0x302501881041040,0xc40780a804c0042c84cb]),(natLimbs [0xea82101,0xc81e41180ac154042749]),(natLimbs [0xe885703a42702081,0xf4100ac82d80ac16428c]),(natLimbs [0xe,0x802401980847c8af4047]),(natLimbs [0x81441701,0x2c000eb8094044a08ac9]),(natLimbs [0x168419c1741,0xe42a808404170228a]),(natLimbs [0x1f5425c1741141017,0x242a81c22a809c0e404c]),(natLimbs [0x2281f416a03942,0x681d411c0e80842947cb]),(natLimbs [0x169c1741141,0x2429425c0c2c2808228a]),(natLimbs [0x2c01f603802c419c1741,0x242a81e809c0e404170d]),(natLimbs [0x2281f416a03a81,0xc419c0c81d47c428170b]),(natLimbs [0x17011402e42441ac0,0x103981ec0d40580a47cc]),(natLimbs [0x302401d0181f,0x811811503940447f808a]),(natLimbs [0x19802481,0xdc168084064281f022c9]),(natLimbs [0x1ec81,0xc019c1642a4048bc1f08]),(natLimbs [0x22c1ec19,0x88bc42e81c42a80947c9]),(natLimbs [0x22c8bc07902682101,0x981d406c158081f042cc]),(natLimbs [0x41,0x94001ec21d80a47c8ac7]),(natLimbs [0x11,0x802401980847c8af4007]),(natLimbs [0x286802e82101ec0541,0x81ec0f6c0d80940247cc]),(natLimbs [0x301,0xa240041815a4078087]),(natLimbs [0x42f41481481340,0x80101c1f2c0cc050bcb])]
private def triD8Page109 : Array Nat := #[(natLimbs [0x242e42501e41ac1,0x42c981180ac0f022c00b]),(natLimbs [0x42c02641481741081340,0x480417ec0d80b0200f4d]),(natLimbs [0x2c426c16c11012c0,0x500417d01ec0d0b2c00c]),(natLimbs [0x41b41081340,0x48040441ed80b40c0f4a]),0x101100580ac002b45,(natLimbs [0x7c04403,0x902501980ac06c010ac9]),(natLimbs [0x301f81,0x780003540c41ac078088]),(natLimbs [0x82781441780040,0x3b80819540f01c130b]),(natLimbs [0x26c15016c0,0x100019403980ac050aca]),(natLimbs [0x102442,0x641807ec058090aec008]),(natLimbs [0x147d82201,0xc81e01a809c0740dc009]),(natLimbs [0x202442,0x5419c0602240f809c008]),(natLimbs [0xbc41b41481,0x740080341022c8bc228a]),(natLimbs [0x3282481b81441440,0xf00780040141015b808c]),(natLimbs [0x3082e42441b40,0xc80c00404580b4100f4b]),(natLimbs [0x1290bc42c82481,0xa414816c0d80b4100f4b]),(natLimbs [0x240180,0xad80a47e41815a4108]),(natLimbs [0x3,0x81441601041300440780,0x4000a301c41842f808d]),(natLimbs [0x2,0xe80140147e01e8182c47]),(natLimbs [0x381,0x50138030041584a301c7]),(natLimbs [0x42c42481b41481740,0x8000a101ec0d80b410c]),(natLimbs [0x82781441440f00780,0x4038080a141015b01cc]),(natLimbs [0xa2c15016c0,0x100002d412c0c0310b0a]),(natLimbs [0x42c027020018816c0,0xd81c1f40f442980b410c]),(natLimbs [0x12002e82,0x2c15012c0d81d0be4289]),(natLimbs [0x2024425419c1601,0x411c0d406023809c00b]),(natLimbs [0x42e42482441b41081,0x3404806c0f4140f4268c]),(natLimbs [0x1ac11012c0ec0,0x50040f44494150b0158b]),(natLimbs [0x22d04442c82,0x48181f1808c0501e47ca]),(natLimbs [0x241181240580,0x402c0ad80a41501e418a]),(natLimbs [0x2e81141280540,0x4046809415c0e8180f4b]),(natLimbs [0x42c02702101,0xc81c0181f180842a47ca])]
private def triD8Page110 : Array Nat := #[(natLimbs [0x2e82,0x101c81c1f047ec050bc8]),(natLimbs [0x2c582201c81,0xdc12019c0e80b415c04a]),(natLimbs [0x182e02,0x442541a02047f809c048]),(natLimbs [0x1f40f442f02001881,0x6c0d81c13580842b410c]),(natLimbs [0x10bc82702081a40c0f,0x641741181d80842842cc]),(natLimbs [0x42f02101c81c81341,0xac0c1101f042980b414c]),(natLimbs [0x102e024c2601b01500,0xcc0f00b000c10c0701cc]),(natLimbs [0x2e027014c14c0,0xc0a3008c28c18c0701cb]),(natLimbs [0x2,0x1b010c1100cc0f004c0,0x40b0c27008c1701c158d]),(natLimbs [0x2e027014c14c0f00,0xc000a3008c18c1301cc]),(natLimbs [0x3014c1700,0xc0002c1380bcc0701c9]),(natLimbs [0x2f02082301,0xdc0c0bcc1300b018c28a]),(natLimbs [0x82300c0a,0xcc14c1301f008c1a02c9]),(natLimbs [0x2ec15016c1100ac0,0x10001b6c0d4190b2c04c]),(natLimbs [0x42c,0x2501f41481481340080,0x1f341ac0cc0580b020e]),(natLimbs [0x242e41ac1641404,0x5809812c0d01f022c00b]),(natLimbs [0xb002c41ac16c11012c0,0x5004046c0d80901ec00d]),(natLimbs [0x42c,0x1a41481741081340480,0x6c0c044c0180b0200f4e]),(natLimbs [0x15802c41ac0d00,0xc0b0046c0580901ec00b]),0x101100580ac002b45,0x8108040470208010ac6,(natLimbs [0x7c04403,0x902501980ac06c010ac9]),(natLimbs [0xb002401ac1101,0x2c0500404580ac150acb]),(natLimbs [0x341340,0x40ac81980901ec170208]),(natLimbs [0x242e42641,0x80ad80882901f022c149]),0x8108048008170210ac6,(natLimbs [0x4403802902501,0x8016c0580ac02c110acb]),(natLimbs [0xb002401ac1501,0x6c0100003980ac110acb]),0x8158088010ae0385,(natLimbs [0xb002401ac1501,0x6c0100180803ac050acb]),(natLimbs [0x2702101f41481740080,0xa0c0580a40c42c1f0d]),(natLimbs [0xf4,0x2702241741081240f40,0x48040a181d808c0042ce])]
private def triD8Page111 : Array Nat := #[(natLimbs [0x7e82102,0x101c81ec0580ac010a09]),(natLimbs [0x50027,0x2101c81f41481640e40,0x74008024a0c1180842cf]),(natLimbs [0xa381481041,0x280780041b80842e0aca]),(natLimbs [0xbe82,0x81ec12c018090a042c8]),(natLimbs [0xa002740,0xcc10c0180843c84c42c9]),(natLimbs [0x102481041040e80,0x44078080a0c0042c84cb]),(natLimbs [0xb2c1501440,0x6c010000c98080ac434a]),(natLimbs [0xc842c82441b41481,0x7400802c0f404434268c]),(natLimbs [0x241581640,0x18000ad80901c1184a09]),(natLimbs [0x381441701380040,0xa380841a40442f01cb]),(natLimbs [0xb00a4,0x43402ec15016c0ec0100,0x14040240a180902101cf]),(natLimbs [0x42c42481b41481740,0x8000a101ec0d80b404c]),(natLimbs [0x2401ac11012c0,0x50040ac0454010b0158b]),(natLimbs [0x242741081340,0x48044180ac047400268a]),(natLimbs [0x11904402,0x401b415808c108af4009]),(natLimbs [0x102701841481041,0x118117809400c0d044b]),(natLimbs [0x102701b01441440,0x40eb808139400c11044b]),(natLimbs [0x201041300440,0x40a380a40041842e04ca]),(natLimbs [0x42,0xd41000340ec1481c22c7]),(natLimbs [0x5e826822c0900a41181,0xc22ec1581940640c42cd]),0x240415817e4004,(natLimbs [0x42f02741481641081,0x3400086c0d01c22f020c]),(natLimbs [0x82d02381441441280c80,0x780008408f01d02422cd]),0x24164124064010a01586,(natLimbs [0x8c42f02,0x6414816c0c42b02021c9]),(natLimbs [0x1f845882c41680f80,0x840808c10941301c428c]),(natLimbs [0x202,0x401a4164024110ac1587]),(natLimbs [0x22c,0x42f024812c0f40880886,0x58181f3414c0501f020e]),(natLimbs [0x202580e40580646,0x485581a47c02e4150acb]),(natLimbs [0x2c442,0xc40846581e4104298188]),0x2c2060404284520306,(natLimbs [0x2c824821c0f00840,0xb01f018114c06064c7cc])]
private def triD8Page112 : Array Nat := #[(natLimbs [0x13802c82,0x340b01cc100301f82489]),(natLimbs [0x1cc067,0x14c17010c13004c0700,0xc000b002e01c0a0248f]),(natLimbs [0x2c82401b000c0,0x1f0c7c0b0064c10248b]),0x340b01f018408c0c1f86,0xc0c22c21c3,(natLimbs [0xc7c02b01,0xf40ac0cc04c110650309]),(natLimbs [0x2c1740,0x2c7c13901cc0c22ec108]),(natLimbs [0x190,0x42d01c408c07400c00c7,0xd032c0f409041018c10e]),(natLimbs [0x2c1640,0x7402c7c0a101ec1022c8]),(natLimbs [0x1f813,0x8400c7f40b01cc120a08]),(natLimbs [0x1,0x340b01f0184081f82487]),0xa022c21c3,(natLimbs [0x2,0xc40813a01dc0c1941f87]),(natLimbs [0x2c82601c01b01,0x4c17000c0105c0b0128b]),(natLimbs [0x2c82601c01b01,0xc13004c050580b0104b]),0x1018c7c21c3,(natLimbs [0x13808041441040,0x207f01f40442f018450b]),(natLimbs [0x201441,0x700045603e40442e0408]),(natLimbs [0x11802,0x901d0a2c14c0501b4088]),0xc2b40819421c4,(natLimbs [0x42d01cc14c07400c0103,0x139042c0cc1101b408d]),(natLimbs [0x32c1,0x74010400a340ac1101c8]),(natLimbs [0x2cc14c07400c0,0x2040031c0e01f408194b]),0xc101190a0c284,(natLimbs [0x82482300d008c6,0x701c0a3018c1202cc28b]),(natLimbs [0x2d01,0xf408c0821cc110a0c288]),(natLimbs [0x1408c0740,0xc00c64c7e01e0a01209]),(natLimbs [0x1b006442e826c0900,0x80ac03ac0501d022c00c]),(natLimbs [0x1,0x6404002081ac11012c0,0x900ac05006c142090acd]),0x202401a4164001190ac6,(natLimbs [0x38032c15016c0,0x100180ac040ac0a082cb]),(natLimbs [0x20a,0xf417400c0482c85e0a07])]
private def triD8Page113 : Array Nat := #[(natLimbs [0x7c41c41882,0xd0bd0b380ec0580ac00a]),(natLimbs [0x41c41882d0b,0xd0b002b80ec1580ac10a]),0x181580980041ec1022c6,(natLimbs [0x1,0xc15c1180dc05c0016816,0x408808041e80841882cd]),(natLimbs [0x2360b0,0x82c028419c1401380dc0,0x23023841dc06808430f]),(natLimbs [0x21816407c82d,0x421c1780dc020bc419c0,0x543980c0bc23a809c111]),(natLimbs [0x15c15415014c088081c1,0x5c11c05c000ac0a082cd]),(natLimbs [0x88,0x82c02841c419c14011c0,0x2360be0b380e809c04e]),(natLimbs [0x224,0x15e0be0b007c82dc15c0,0x1c0780e41e41a809c10e]),(natLimbs [0x2468,0x43242101c41ec1501401,0x2c010001398080a082ce]),(natLimbs [0x341481041200,0xe40740085082e0ac430a]),(natLimbs [0x3,0x2702101c41f81441680,0x780040280c430c13808d]),(natLimbs [0xb041c01401280,0xc00043d80ac0482c44cb]),(natLimbs [0x41641081,0x240044c82cc0580843c9]),(natLimbs [0x302101c81681041,0x280380841cc0443c82cb]),(natLimbs [0x44c81,0x441640082cc0780843c8]),(natLimbs [0x8882ec15816c0180,0x81380c41c41980ac04c]),(natLimbs [0x20e9c11c042a416,0x80ac0ea80806602d0a0b]),(natLimbs [0x1e402441c01901,0x280c11906980842ac14b]),0x82d80b40428ac145,(natLimbs [0x86702c82641a40,0xbc858067405808440b]),(natLimbs [0x102c82c01,0xf00e4001e447c8bf4049]),(natLimbs [0x1f802d01c81441780c28,0x8134412800439407808d]),0x142000541680820947c6,(natLimbs [0x13,0x642041e41580820a47c7]),(natLimbs [0x1f802f02081841,0x780c1bc134c1042b808b]),(natLimbs [0x82c42501e41a80,0xd00c02ac1402ec110b0b]),(natLimbs [0x1,0x82d82a02442602042141,0xd41a00d80c066809c10d]),(natLimbs [0x1f802c82441419,0x804780c10941042b808b]),(natLimbs [0x102c82,0xc02680c19847d0b2c008]),(natLimbs [0x206443182e02141dc1,0x54040b006605e809c00c]),(natLimbs [0x18401,0x6c1000082c44d0bec048])]
private def triD8Page114 : Array Nat := #[(natLimbs [0x18446c02441481,0x2400c0443d80882c44cb]),(natLimbs [0x43502442081681041,0x2c00187808c0444c82cc]),(natLimbs [0x19,0xa80547e80a82482d0ac7]),0x280a80547d4028190ac6,(natLimbs [0x2d0144168101fb80,0xc1b4410108434c07808c]),(natLimbs [0xc1,0x4c03008c0701cc181587]),(natLimbs [0xc1,0xc07008c0301cc181587]),(natLimbs [0x3000c000b,0xc7e80f008c1b01cc109]),(natLimbs [0x1,0x6403882c81c41a80ec0,0x900ac1581d06842a424d]),(natLimbs [0x21c86702241,0xb408808c1581c162428a]),(natLimbs [0x17c0e446401f80f80,0x8408135038c14428160c]),(natLimbs [0x1b2c1541540,0xac0140041881e424118a]),0x1b140ac1420881c5,(natLimbs [0x1425c174101b,0x2429c0980d412038118a]),(natLimbs [0x1d603942780,0xdc0a41802c429c14118a]),(natLimbs [0x1d40bc065425c1,0x642a81e41a039c08118b]),(natLimbs [0x242,0x44180e8046c1042821c7]),(natLimbs [0xac,0x9902641181240a40580,0x416e41806580e401820e]),(natLimbs [0x13a42402,0x41804780f41021c4289]),(natLimbs [0xbe02c82f41481700,0xc80c80201c827410864c]),(natLimbs [0x202c82f41481700,0xc80c80201c81b410864b]),(natLimbs [0x6441a41581600d80,0xe40180015a4118260b0c]),(natLimbs [0x101a41181240a40580,0x406580c0be426415820c]),0x4182140281c25c4bc6,(natLimbs [0x9b012982,0x1c0647dc0a81e4141609]),(natLimbs [0x41b414c16410c10c0740,0xc0040816101c2a0118d]),(natLimbs [0x8,0xb01700b00301cc108a07]),(natLimbs [0x41,0x4838c2840b01cc042a07]),(natLimbs [0x823010c1300,0xb004c0701e80cc24104a]),(natLimbs [0x102ec1240940,0xac050e8c1406504017ca]),(natLimbs [0x2411c1180e40,0xa40404502d01e418104a]),0x2c80c0401f84bc5]
private def triD8Page115 : Array Nat := #[(natLimbs [0x2f014c1700,0xc0018780c0b0c2422ca]),(natLimbs [0x1f8120838418400c7,0xf80cc2402f40b01cc10c]),(natLimbs [0x1f814,0x8404c7f40a044160c148]),0x1c1610644081a817c6,(natLimbs [0x104102e418c1b41340,0x6c2740802d01cc14104c]),(natLimbs [0x302e41b40,0x6400c7cc2482101c2c89]),(natLimbs [0x11b013e,0x41b410c1300c40b404c0,0x4c2504102f40901cc14f]),0x2c0241a81b04,0x2c601d4081b02085,0x2c4181a81b04,(natLimbs [0x27812810,0x604440a02f80cc241b09]),0x161c00c101a81b01186,(natLimbs [0x194067414c17400c001a,0xa02f80e01cc10c04c24d]),(natLimbs [0x15c06441b,0x414c1440a404c0740380,0xcc001634082a101cc110]),(natLimbs [0x1f813442440,0xc7cc18c1340b01c164a]),(natLimbs [0x823014c1700b00,0xc0019701e80cc2422cb]),(natLimbs [0x88c2,0x401cc18408c110641a88]),(natLimbs [0x823010c13004c0,0x402701c19a80cc142a0b]),(natLimbs [0xc2,0x401cc18408c150641a87]),(natLimbs [0x202f410c1080,0xf40b40402e01cc24104a]),(natLimbs [0xccc24c1740816411,0x80eb01c40a80c02d064c]),(natLimbs [0x1aa464c1b417402c0019,0x6c2502f80d01cc10c04d]),(natLimbs [0x241b414c14c0,0x7400c00408c2501c118a]),0x19740b01cc042085,(natLimbs [0x18402f01,0xc1080cc280b0c241049]),(natLimbs [0x11,0xa4094081b101dc102087]),(natLimbs [0x82301b014c1500b00,0xc00c6701cc0702485cc]),(natLimbs [0x82301b010c1100b00,0x4c04c6701cc03024858c]),(natLimbs [0x82080d008c6,0x701b01cc0202f024c7ca]),(natLimbs [0x2c1,0x2c04045418040162c087]),(natLimbs [0x1b204442b80ec0,0x9c0202cc11424c0601cb]),(natLimbs [0x41b414c17400c0,0x1d0c6402601cc10118b])]
private def triD8Page116 : Array Nat := #[(natLimbs [0xc64,0x82301b014c17000c0005,0x301c06402cc1280f024e]),(natLimbs [0x3414c1540,0xb400c00c6601c1641349]),(natLimbs [0x2,0x46541a415c16409c0440,0x40be00c06420901dc10d]),(natLimbs [0xbd82201d01e01a01,0x5c1600180e025c12064c]),(natLimbs [0x10504001180e40,0x9c0802d02e41901d428b]),(natLimbs [0xad02641581640a40,0x180241980e4118201b0c]),(natLimbs [0x6441b414c14c1,0x3400c0016101f408118b]),(natLimbs [0x102cc1b41700f40012,0x2c2402d01cc04c13408c]),(natLimbs [0x67414c1,0x7400c0101cc134081609]),(natLimbs [0x1040,0x4102e418c1b41300f40,0x6c2402cc0101f408c14e]),(natLimbs [0x43410c1340,0x4c0640101cc17408160a]),0xc24c18c1340821cc286,(natLimbs [0x1b202f41700cc0740,0xc0002cc1201f408c18c]),0x3240901dc102085,(natLimbs [0x6441b414c14c0,0x7400c0016101f408164b]),(natLimbs [0x3414c1700c80f4001b,0x2cc0602e01f408c18c]),(natLimbs [0xc1b41700f402c0019,0x502ec2501cc10c07408c]),(natLimbs [0x3241b414c1,0x7400c00c2501f408118a]),(natLimbs [0x11,0xa418c0a46501dc102087]),(natLimbs [0xaf,0x41481741081340480740,0x80082700e01c86602ce]),(natLimbs [0x41a,0x41581600d80e4018000b,0x6640646411901d824e]),(natLimbs [0x101a41181240a40580,0x406580c0be426401820c]),(natLimbs [0xe901c41,0xc0b2c0d80882ac150309]),(natLimbs [0x302101,0xc41e8140eb8084a28288]),(natLimbs [0xe,0x84158084ac82885d0307]),(natLimbs [0x302101c81,0x40e841c4178084a38049]),(natLimbs [0x11402e422812c0,0x141ec0d809805032c14b]),(natLimbs [0x4708001190b,0x341c115804c14855030a]),(natLimbs [0x102041e81,0x11806b40c0148282a09]),(natLimbs [0x1,0xc41740e4010b08bc25c7]),(natLimbs [0x82702101e81841,0x840e80040041780825cb]),(natLimbs [0x1ac1581,0x6812c0180041c8bc1189])]
private def triD8Page117 : Array Nat := #[(natLimbs [0x2c81483,0x182b40d0b180580a41c9]),(natLimbs [0x44483182502,0x181b40d80ac1441c828a]),(natLimbs [0x1edc1581,0x340d40e8288301188bc9]),(natLimbs [0x1ec1988b,0xc83340c82a809c141189]),(natLimbs [0x199c1740,0xd40e80a8288bc1188309]),(natLimbs [0x242102041c01,0x811b40c11180882ac14a]),(natLimbs [0x203,0xa82b40c81a80541c8bc7]),(natLimbs [0x81740,0xe03a82a80881941e8048]),(natLimbs [0x26c1581,0x6c0180180841c8301189]),(natLimbs [0x102041f0184144000e,0x80470301ef808c0f804c]),(natLimbs [0xe842,0x501e41ac158050b2c0c8]),(natLimbs [0x201d41540,0xc0bd42280811a81a0289]),(natLimbs [0x182c82241901805,0xe42402d80980641641cb]),(natLimbs [0xea42,0x41d01ac158050bec0c8]),(natLimbs [0x303102442081680,0x4001878084178044acb]),(natLimbs [0x18542,0x680680a031c160204ac8]),(natLimbs [0x18441d81,0x1c0dc0280a8060214709]),(natLimbs [0x11402e42281,0x2c0141ec0d8050bec14a]),(natLimbs [0x108d03042c02080,0x11741cc14855804470b]),(natLimbs [0x8bc02c41d01410,0xac0c1d7401805808830b]),(natLimbs [0x42c82401,0xc10ac0d80902b4148309]),(natLimbs [0xac02c42602141,0xd40e80a8054154ae818b]),(natLimbs [0xb40a083002c41d01,0x4417402c0c1098048bcc]),(natLimbs [0xb,0xc02001d0298088a34147]),0xbf004c14c1e0a30086,(natLimbs [0x1b701881441,0x780a800c0f80441f030a]),(natLimbs [0x81,0x44140e903180485d0b07]),(natLimbs [0x102301c81,0x40e84204178084a38049]),(natLimbs [0x82442502281,0x88144178068004af808a]),(natLimbs [0x2,0x40180b08298090aec147]),0xad0b08bc25c4,(natLimbs [0x102c,0x82502041e81841840e80,0x4000db8080acc17804e])]
private def triD8Page118 : Array Nat := #[(natLimbs [0xb,0x240188298090aec147]),0x468048a021c4,(natLimbs [0x2702201c81c01,0xa40c82c80e02b414864b]),(natLimbs [0x6582e02101980e40a42,0x581c02c0ac0bd806414d]),(natLimbs [0x201dc16409409c0202,0x8c0c1682a417f0041a4c]),(natLimbs [0x1681400a0c1,0x740a1e702b01c17c118a]),(natLimbs [0x1a416882001cc14810c0,0xf40b0282a7004c2417cd]),(natLimbs [0x822018c0f0084081f,0x701cc2406411887c248c]),0x11a028c0c87d0641a46,0xc24c1906487c1a45,(natLimbs [0x82,0x301c0a0c2487cc0c29c7]),0xa0c1404411817c5,(natLimbs [0x19882200cc0f0081a,0x701f00406411887cc24c]),0xc24c1906487c1a45,(natLimbs [0x26c1,0x5c16c01c0300417d0ac8]),(natLimbs [0xa005,0x8c1702b0040acc260648]),(natLimbs [0x182201d01e01,0x80bdc17006025c0e064a]),(natLimbs [0x2c15c1640,0xac01c0300405c17c1b09]),(natLimbs [0x1b004,0xc1702a05cc2700417c8]),(natLimbs [0x19,0x8c1702b00605cc2017c7]),(natLimbs [0x1c0067024c2701,0x8c1840b004c14c2205cb]),(natLimbs [0x198067020c2301cc1,0xc810408c1700605cc24c]),(natLimbs [0x22c15c1,0x6c01c0005f0041b017c9]),(natLimbs [0x3024c27018c1806,0x405700680cc64c17020b]),(natLimbs [0x19812b008c0,0xa00280f004c14c27020a]),(natLimbs [0xb103602,0x601b00580e021c160649]),(natLimbs [0x12,0x8c08c1701b004c1c1607]),(natLimbs [0x202101980e40a46402,0xd81e4240ac0bd802410c]),(natLimbs [0x2,0xc11c1240940ac05c0402,0xf01cc0c04b00017c19cd]),0x8234080a301c22c0e86,(natLimbs [0xc2,0x401cc1800c40906419c7]),(natLimbs [0xa,0x82300b01cc1017c0e87])]
private def triD8Page119 : Array Nat := #[(natLimbs [0x2028c2,0x401cc18408c1106419c8]),(natLimbs [0x101dc1,0x1409c0604b00017dc0c8]),(natLimbs [0x82301,0x81cf01cc10c0f0241048]),(natLimbs [0x5002c82301a00,0xc08006701cc130010bcb]),(natLimbs [0x182201d01e01,0x80bdc13002025c0e064a]),(natLimbs [0x182101,0xdc0dc070020660bdc108]),(natLimbs [0x202180c0a,0xc02d04a41981e4101049]),(natLimbs [0x82f41081340,0xc80f404804c140be418a]),(natLimbs [0x4082f,0x2501b810412c0c00b80,0x4404400114c1501f020f]),(natLimbs [0x4002c41ac11012c0500,0x6c010200bec0d01ec14d]),(natLimbs [0x106401b41081240f00,0xb4048040bcc1415b01cc]),(natLimbs [0x6482d01f,0x81441781041380440780,0x4000a380842441b0210]),(natLimbs [0x11b1,0x6402c42641b41081340,0x48064002c9020c16044e]),(natLimbs [0x102f81041300f80,0x44041cd1b0c141b7020b]),(natLimbs [0x1158,0x6502c81b81441700c00,0xb80040013501cc12038e]),(natLimbs [0x1064,0x41b41481400f00880740,0x801158135020c1301ce]),(natLimbs [0x1c1340,0x4023808866419c001588]),(natLimbs [0xe8066c1780,0x8070841418414c00228a]),(natLimbs [0x2426c1141100940,0x6c15418864022c00158b]),(natLimbs [0x2d02301f41081,0x3404804114c140be418b]),(natLimbs [0x11442c82281ec1101,0x240ec05006c1417e0bcc]),(natLimbs [0x2001c01881781041,0x38044041601140bc17cc]),(natLimbs [0x202c42d82201d81,0xdc1140e808419426064b]),0xe817c2283,0x180e817c2284,(natLimbs [0x102401,0x581100d80480017c2288]),0x1480017c2284,0xea8084182284,(natLimbs [0x1c1,0x16842e808419c001587]),(natLimbs [0x202c42,0xdc1140dc0601c17d0bc8]),0xe817c2283,(natLimbs [0x1024016c1181,0x100d80442ec0017c158a])]
private def triD8Page120 : Array Nat := #[(natLimbs [0x7086542,0x401584380a419c002289]),0x1c0017c2283,(natLimbs [0x2001f81041300,0xf8044041980e805417cb]),(natLimbs [0x19842c82281ec1101,0x240ec05006c0017e0bcc]),0x105c00864048229c146,(natLimbs [0x1425c1180,0xb40741886640c159c009]),0x1424107418058229c146,(natLimbs [0x242500,0x8866c01418022c142288]),0x82e42880cc1428b01c6,(natLimbs [0x13406641581,0x440e00a42a01c4a0118a]),(natLimbs [0x1,0x6482d02301c81f40c80,0xf00847e42b808426418d]),(natLimbs [0x22886502e42501ec0,0xd00e80841842a47d038c]),(natLimbs [0x1600e442c01b80,0xc40c13447c4280bd038b]),(natLimbs [0xe802481c01,0xb00814f404c0c47d038a]),(natLimbs [0xe886642502101c41a41,0x2809012c1540503ac0cd]),(natLimbs [0x8ac064817012c0,0x38084142094044a1038b]),(natLimbs [0x22,0x9c0e0060644194260387]),(natLimbs [0x142601,0x8419c16406039c0e0648]),(natLimbs [0x22804001,0x9c0d80a01c42a039c149]),0x2066021c0c20b4045,(natLimbs [0x64048,0x81b81041280c40f80440,0x41d40e901c471403020f]),(natLimbs [0x2401ac1101,0x2c050041d4104058158a]),(natLimbs [0x1d506642441b41081,0x300b40480740015a0acc]),(natLimbs [0x10444a81,0x380942a02301d4148a09]),(natLimbs [0x281141010,0x78094280ad4008a01589]),(natLimbs [0x20806442d01c81b80,0xc40c137808c1042b020c]),(natLimbs [0x106,0x741300b4041588a301c7]),(natLimbs [0x381,0x380500101c4484a30207]),(natLimbs [0xa0866c11012c0,0x500410101c1d4058448b]),(natLimbs [0x106,0x741300b4048a015b01c7]),(natLimbs [0x1dc06542dc1340,0x742b808866418823400b]),(natLimbs [0x2c0,0xc4714194001ee8201f87])]
private def triD8Page121 : Array Nat := #[(natLimbs [0x10002e426c1141040e80,0x942941ac0c864821400d]),(natLimbs [0x1426c1280b4041e,0xc86542b418821400168b]),(natLimbs [0x159c1,0x340742817c821c0f4008]),(natLimbs [0x2e426c1,0x1411429418822c0c1049]),(natLimbs [0x15a425426c1280b40486,0x542b419414822c0d400d]),0x38084241581f84,(natLimbs [0x241b412c0,0x6c2802380906415ac009]),0xc001f41581f84,(natLimbs [0x306,0x7410448c2881cc001587]),(natLimbs [0x341,0xc10c00424c281581047]),(natLimbs [0x1f741,0x300ac05064c281581988]),(natLimbs [0x2c806a03,0xac11c0022a0214182a09]),0x64019c000681581dc6,(natLimbs [0x1680e,0x840f809c020654182288]),0x64425c05c001581dc6,(natLimbs [0x2c815a03ac1,0x2c0f808c2a065418298a]),(natLimbs [0x11442401b410c1,0x380a064c28c14c00158b]),(natLimbs [0x14c427410c1,0x38080e81f9020c144a0a]),(natLimbs [0x8a,0xcc7f808424c170204a07]),(natLimbs [0x8ac404c7,0xc44b808040c0cc170209]),(natLimbs [0x301c81f0088081f,0x2064c2f020c13018c28b]),(natLimbs [0x106ac1,0x6c0006942403817ec0c8]),(natLimbs [0x11741,0x3809064c2a418c001588]),0xc140bc2283,(natLimbs [0x4040,0x4204c7f8082b4158c148]),(natLimbs [0xc1,0x4274138081f8c141587]),(natLimbs [0x241b41300ac0,0x5066c28169022c00274a]),0x270204a01f84,0x168473020c0c1f85,(natLimbs [0x426417410c1010,0xc28471065020c004a0b]),0x1f4c2e0201981f85,(natLimbs [0x137414c1700880,0xa064c28c06020c18118b])]
private def triD8Page122 : Array Nat := #[(natLimbs [0x1ec81c80b00,0xe067020c10c14c1a02ca]),(natLimbs [0x20,0xc2422c40c064228c287]),(natLimbs [0x268,0x1941200ccc14c10c0681,0xcc0010640e80a02cc18e]),(natLimbs [0x2,0xc15c16c11c12c06c01c0,0x12b02240c2688be064d]),(natLimbs [0x19416,0x2c16c02809c120641188]),(natLimbs [0xcc072c1,0x240ec068080e9c160649]),(natLimbs [0x2066022c1,0x6c0002e40dc101181dc9]),(natLimbs [0x6,0x641600a4000e022a4247]),(natLimbs [0x1ef410c13008c0,0x4c0206a066020c18168b]),(natLimbs [0x182e024425419c1,0x5807801c0201c129c10b]),(natLimbs [0x182e024425419c11c0,0xf805c0180201e065c14c]),(natLimbs [0x2741481740102,0x30080ac4a0c10c0d064b]),(natLimbs [0x2ec15016c0500101,0xc13901ac0f00ac11064c]),(natLimbs [0x42c02401b41481700,0xb400800138c10868128c]),(natLimbs [0x2301b81441440780,0x1f008138160c11064c]),(natLimbs [0x2dc15c13407401c0,0xb012826840d0bc1dcc]),0x2023401c1011822c5,0x2023405c1420a40c5,0x1819c15c1240c0460646,(natLimbs [0x102082,0x281ec13406c041041608]),(natLimbs [0x1ac1101,0x1006c2540c046c150649]),(natLimbs [0x188,0xdb01e41b41081340480,0x64a0c25023008c1740ce]),(natLimbs [0x2001f81,0x4138044a0c242c90649]),(natLimbs [0xe0,0xac86482101ec1501500,0xac0100280ac04838274e]),(natLimbs [0x341,0x740f400864c0483a4247]),(natLimbs [0xe106481f41481700,0xb400800418c0740c838c]),(natLimbs [0x10ac06402781441780,0x4000e3808c044a0838c]),0x10110040182b42745,(natLimbs [0x2381041380b80,0x44050ac048c004a017cb]),(natLimbs [0x18c42641,0x807c86780940ec002289]),(natLimbs [0x1,0x1ec15416c1141140ec0,0x5405403808820426418d]),(natLimbs [0x869426c1541780940017,0xc83ac1086540c822c04d])]
private def triD8Page123 : Array Nat := #[(natLimbs [0x18c416c1141380940486,0x5426c1417d40c822c00d]),(natLimbs [0x84082ac1441380,0x942406540c414c02820b]),(natLimbs [0x20ac029c15809c0023,0x8235c100ac86a40c22cc]),(natLimbs [0x18c084864,0x2842581d419c11c0422,0x5c1780829a82240dc010]),(natLimbs [0x218,0x7c866425c17808005c0,0x820238425c1240c18ce]),(natLimbs [0x230,0x7c864424821c15c11c0,0x400380829a40c18c448e]),(natLimbs [0x236,0xac864029419c1401380,0x9c0027e425c0640c18ce]),(natLimbs [0x224,0x84864040029418015c1,0x3809c0642640dc0018ce]),(natLimbs [0x22407dc15c0,0x20ac83a425c0427c2c4a]),(natLimbs [0x23418c,0xcc07c865419c11c0400,0x20af80a426821c1640cf]),(natLimbs [0x2902442401418,0xd0af80ac0022d40ec10b]),(natLimbs [0x822c1501,0x6c01002c110ac22822c9]),(natLimbs [0xe886482281ec11012c0,0x500501f808426c14274d]),(natLimbs [0x2381041380b80,0x44040e8844c144a017cb]),(natLimbs [0x18e84e,0x43d024426418016c1100,0x80000ac822c0540c864f]),(natLimbs [0x7884f02780a80,0x42c43cc04c1540c864b]),(natLimbs [0x42c02502301c41641081,0x80843ec00c0740c864d]),(natLimbs [0x2380a80,0x84cc04c1540c4748649]),(natLimbs [0x2,0x84e43d02442681e41900,0x800418ec02c1140c864d]),(natLimbs [0x42c02502301c81041080,0x880443e404c0340c864d]),(natLimbs [0x2380a80,0x484cc00c1140c4748649]),(natLimbs [0x101,0xd417809402c1140c2287]),(natLimbs [0x18c426c1141380,0x840022817ec1540c820b]),(natLimbs [0x431c14411c0,0xd405c000318a201e064a]),0x24158170081041841646,(natLimbs [0x18c08b41481740080,0xaf009023410c0c22cc]),(natLimbs [0x1f81441780040043,0xc2782300700906445cc]),(natLimbs [0x182301f41481740,0x8001190230088a3410b]),(natLimbs [0xe082402001f81441700,0xb0078004014104a1064d]),(natLimbs [0x86402c42501,0xec14122c0f80903a428a]),(natLimbs [0x306482c42d02,0x240f00880842881d038a]),(natLimbs [0x42c,0x2502301c81c01881480,0xf0088081f410442b410e])]
private def triD8Page124 : Array Nat := #[(natLimbs [0x86442,0x501c12380a42903ac0c8]),0x380886447d40c2885,(natLimbs [0x142c42405a82147,0xd04002c12b009416818b]),(natLimbs [0x201441,0x5c11c054000ae0650bc8]),(natLimbs [0x1ec02241181,0x40e00a0401284a0168a]),(natLimbs [0x18c08304341081340,0x48040ad0200bcc0f414c]),(natLimbs [0x2001f81041,0x38044070000bd064458a]),(natLimbs [0x42502082301,0xf413406c070088a3414a]),(natLimbs [0x102301f41081,0x34048040eb0088a3414a]),(natLimbs [0x16882402381041300,0xb8044050414144a1064c]),(natLimbs [0x181,0x180e4298200824160bc7]),(natLimbs [0x18886402c42681d01e41,0x90181f380882047e428d]),0x82c42e40c81c1fb4146,(natLimbs [0x42c02502301c81c01880,0xf0088081281f042a47cd]),(natLimbs [0x301,0x88041f01fc16047c1f87]),(natLimbs [0x15901ec11412c0d40ec0,0x5404427809401416418d]),(natLimbs [0x188,0x2c42541040e402c1380,0x817c1fac0c274821414e]),(natLimbs [0x4,0x40547e82040d4142747]),(natLimbs [0x11886842641ac0,0xd40f80886482047e428b]),(natLimbs [0x2a0248,0x865419809c0540247c15,0x981c18a4241182ca414f]),(natLimbs [0x13811941,0x9c0d40380886447d4289]),(natLimbs [0x1380a247c02dc042a,0x42482047dc0e414260c]),(natLimbs [0x159419c0,0x647e425c0c11a4142609]),(natLimbs [0x13811942,0x9c0f80882242447c8649]),0x2480ae47c8640bc2606,(natLimbs [0x13802d81d41,0x9c0418a47e4254a02c8a]),(natLimbs [0x98,0x2c02701c01b41081240,0xc8074000b1808867414e]),(natLimbs [0x16486442681d01e41901,0xa40018b80ac0d416428d]),(natLimbs [0x1648af01901441700040,0x67808134c04c0c868d]),(natLimbs [0x188426c1141015,0xb8081f817d416c0c820b]),(natLimbs [0x4a083942501,0xd41b80940c822c0447ca]),0x86482047c2084]
private def triD8Page125 : Array Nat := #[(natLimbs [0x380840,0x60ae47c42641640d8208]),(natLimbs [0x181e015c1600,0xb2025c12809c0e064a]),(natLimbs [0x118402c42501a,0xc15016c1001280900ac0,0x10001b2c0c03901ec051]),(natLimbs [0x1185064,0x42c02741481641081240,0xf00b40080003b01c130f]),(natLimbs [0x2c425,0x1ac1101280900ac0500,0x6c00042c0c18501ec14f]),(natLimbs [0x1064,0x42c02401b41081300b40,0x4804800115020c1701ce]),(natLimbs [0x11b0,0x15906442641b41081300,0xb40480740d020c16044e]),(natLimbs [0x11b0,0x15802401ac1101280ac0,0x500400004140c046c14e]),(natLimbs [0x68,0x4404102501801680ac0,0x6c0003940c02901ec10e]),(natLimbs [0x1ac1501680ac010001b,0x115803813540d01ec10d]),(natLimbs [0x1,0x6402041b41481700b40,0x80340c134804c1301cd]),(natLimbs [0x1681641601180ea86,0x94194054000ae8201dcc]),(natLimbs [0x2425425c0,0x341810422886640c1689]),0x162c1682140c22c5,(natLimbs [0xe902301f41081,0x340480740cc140be418b]),(natLimbs [0x17a42402141040,0x141ac0086422940ec14b]),(natLimbs [0x101880,0x13680c1641fc47c1f88]),0x82c42e40c81c1fb4106,(natLimbs [0x42c,0x2502301c81c01881480,0xf0088081f410442b410e]),(natLimbs [0x82d426c1680813,0x4867419428821410118b]),(natLimbs [0x152c0,0xc40147c20203941017c8]),(natLimbs [0x2c1,0x541440c1f941082022c7]),(natLimbs [0x20406484042c02840c20,0xac1541b809412820c00d]),(natLimbs [0x16802,0x10138088ac1344a01f88]),(natLimbs [0x6a42542681ec1680b41,0x8865428869405412c0cd]),(natLimbs [0x2ec1,0x54144101f8822c0c22c8]),(natLimbs [0x10802401ac1101280,0xac050041b14140ac158c]),(natLimbs [0x10906642441b41081,0x300b40480741415a0acc]),(natLimbs [0x106486741300,0xb406c0410882415a0aca]),(natLimbs [0x1f410,0x681280942b01d4008a08]),(natLimbs [0x6680,0x90081ad42c0ae8181fc8]),(natLimbs [0x1b406641181040,0xe00a40580601c1684a0b])]
private def triD8Page126 : Array Nat := #[(natLimbs [0x106486442741,0x300b406c0701c8a3414a]),(natLimbs [0x24018416c1101280,0xac050041b01080ac158c]),(natLimbs [0x106442741081300880,0xb40480400301c8a3414c]),(natLimbs [0x10,0x68128094294010ae8247]),(natLimbs [0x104442440420147,0xf809418042c0e821414b]),(natLimbs [0x159426c1280b41886,0x5428110821402c0d414c]),(natLimbs [0x15ac1141280,0x81781f8111414822c0ca]),0x24140bc2283,(natLimbs [0x341741,0x340740300882c8a301c8]),(natLimbs [0x82,0xc81080f0090660450b07]),(natLimbs [0x82,0x481881080ec010b10647]),(natLimbs [0x42741741340,0x6c07402c030088a301ca]),(natLimbs [0x341481741081340,0x480740080300b01c8a0b]),(natLimbs [0x2141541040,0xf00940540006482c1dca]),(natLimbs [0x1023,0x1c01881441741081300,0xb4064000bd064c0c14ce]),(natLimbs [0x42d,0x2301c01841741081080,0xf407008114472c01064e]),(natLimbs [0x142601841,0x9c11c0dc0201e065c149]),(natLimbs [0xbe02082181,0xdc13405c0e026065c14a]),0x8100bc2c90644,(natLimbs [0x20,0x1e81881781041300f80,0x6800400414163009064e]),(natLimbs [0x425c1340,0x40a3808864298159c009]),(natLimbs [0x6403042602,0x82181d809c160a1c10a]),(natLimbs [0x19803403041,0x44104044000be8204a0a]),(natLimbs [0x19803403,0x42540540017c4a28209]),0xa1400865c002281986,(natLimbs [0x44,0x8843808110c004a02287]),(natLimbs [0x424016c1141140,0xd40486780817ec00158b]),(natLimbs [0x2882281c01680,0x9008866c0042d0a2c10b]),(natLimbs [0x102402040f80a80,0x484c0a0c00c1042c864b]),(natLimbs [0x281,0xc15ac12c008650a042c7]),(natLimbs [0xa002502301c81041340,0xc80ac0443cc0086442cd]),(natLimbs [0x42,0x540d00ac0017ec142287])]
private def triD8Page127 : Array Nat := #[(natLimbs [0x1,0x42c42681d01e81541413,0xa82142802d405052818d]),0x8148000bf4050642c46,(natLimbs [0x824,0x42681b81441780040382,0x30108af009404c0d064e]),0x82c80d0664282cc5,(natLimbs [0x42c01e,0x81841701380c40e80040,0x253820137009405064f]),(natLimbs [0x2084a082701,0xc81b00982047cc0d064a]),(natLimbs [0x200,0x8a042402041881441700,0xb0108aec01404c0d064e]),(natLimbs [0x13641581,0x440e42b00803a4181189]),(natLimbs [0x865c1,0x5405c0028a40c1641608]),(natLimbs [0x1,0x42c42681d01e81141011,0x682142802d401056818d]),(natLimbs [0x44902341081340480,0x40000ac0bc058c0d064c]),(natLimbs [0xae81a418c2,0x4c13017008c0c83b400a]),(natLimbs [0x2001e81b01781041300,0xb804404c0d400449064d]),0x102301cc0f00847c22c6,(natLimbs [0x2,0x280f00801c0e847c22c7]),0x1c11c064000ae0644486,(natLimbs [0x102082301,0xf41300b406c048a34009]),(natLimbs [0x82c020,0x1e81841b01781041280,0xf00b804405400449064f]),(natLimbs [0x102301f41081,0x340480444b0088a3400a]),(natLimbs [0x2a0425c1340427415,0xb42886419b808823400c]),(natLimbs [0xa003042c41040f80,0x904542a864425402820c]),(natLimbs [0x1580a286403142,0xb809044425400066820b]),(natLimbs [0x19,0x8418414162c0e8201f87]),(natLimbs [0x10002c,0x426415416c1040d41380,0x942817ec0c274821400f]),(natLimbs [0x11802502301f00880,0x8153044198c0c47f400c]),(natLimbs [0x6504502441481,0x280c0eb808198428868b]),(natLimbs [0x159c1180b40,0x7428866424821c0f400a]),(natLimbs [0x2c425416c1,0x141017d428822c0c104a]),0x1654280ad4002768206,0x42640d8201f84,0x4481581f83,(natLimbs [0x341,0xc10c00418c281581047])]
private def triD8Page128 : Array Nat := #[(natLimbs [0x341300ac0,0x5066c2817cc0d022c009]),(natLimbs [0x17f41300,0xac04c29064c150481589]),(natLimbs [0x1b410c1300,0x8c05038c15064470158a]),(natLimbs [0x10041b410c10c0,0xcc284a1064c01020470b]),(natLimbs [0x15b410c1300880,0x8c2a064c0340cc26020b]),(natLimbs [0x46411c1200980,0xa40640d065021c02418b]),0x158c260201fa0585,(natLimbs [0xe80e006484002,0x340cc0cc1442b410c24b]),(natLimbs [0x17c86741481740,0x880b400800c100a301cb]),(natLimbs [0x6601a41581,0x64018018248500ac118a]),0x1b240417c1598241fc6,0x182445e40421c17c5,(natLimbs [0x1c981,0x480a42982640445d8208]),(natLimbs [0x6601a41181,0x24058058248540ac0e8a]),0x1b240417d8202085,0x2cc1624064004641586,0x1f0c070254081581fc6,0x14082282083,(natLimbs [0x3414c1740,0xc00119024c0f4081e49]),(natLimbs [0x340,0xc209020c13409024c287]),0x20b40d024c2b4081e46,(natLimbs [0x64053414c1440c00,0x7400c01c0a0241e4118c]),0x1290b0c11025020c286,0x1f90b1024c281e45,(natLimbs [0x1d006481c81840f02,0x700f021c08c1202cc28c]),(natLimbs [0x2022c1,0x640ec03026c09c101188]),0x2416c0a401025c102286,(natLimbs [0x202602,0x2c1640ec01c04166c088]),(natLimbs [0x11806c06640dc0,0xcc09024068429c141e4b]),(natLimbs [0x106c0,0x940882482140c47ec008]),0x6580a07042845a0686,(natLimbs [0x1cc06402601a41181,0x80a4058040ac168108c])]
private def triD8Page129 : Array Nat := #[(natLimbs [0x6604c42c02601441700,0x40203dc0a40445a06cd]),(natLimbs [0x3414c1,0x7400c01024c050b01588]),0x46702445c1fc4,(natLimbs [0x341,0x6c17400c110241590b07]),0x301300b007024c148ac6,(natLimbs [0x81b010c1,0x30080b3024c281048ac9]),(natLimbs [0xb081c81900cc2,0xf027008c03022064c7cb]),0x1020c7c2083,0x2280b02083,(natLimbs [0x1c4067414c1,0x7400c00c0d024c110b0a]),(natLimbs [0x81b00b000c0,0x640b3024c7cc108aca]),(natLimbs [0x81b010c1300b00,0x4c040640b3024c148acb]),(natLimbs [0x3414c14c1140cc0,0x7400c00c2e0260b0130b]),(natLimbs [0x68067414c14c0,0x7400c01c0a02740c1e4b]),(natLimbs [0x8006442c414411c0,0x840207f40702702045cc]),(natLimbs [0x242041d00e80,0x901c028866c150a2c10a]),(natLimbs [0x1,0x86542542201c41e01841,0x981600980802e80dc10d]),(natLimbs [0x9106482c42401e41,0xa4001e780980c47e428c]),(natLimbs [0x1e486502,0xc02401a8084290aec149]),(natLimbs [0x101e81,0x84101e413443b80c1f88]),(natLimbs [0x106482c42401f41443,0x81f012380980cc12428c]),(natLimbs [0x286502,0xe8268090084290aec108]),(natLimbs [0x86502,0xc0268081204290aec108]),(natLimbs [0x302081,0x84141bc13780cc101f88]),(natLimbs [0x286502,0xe8090082004290aec108]),(natLimbs [0x86502,0xc01a8081344290aec108]),(natLimbs [0x7c42442086,0x50ad0a380ac0580ec00a]),(natLimbs [0x88866c15816c0180,0x81380842442180ec04c]),(natLimbs [0x234,0x88864028424421c1401,0x1c020ae0a3809c0680ce]),(natLimbs [0x168165c15c11c05c0,0x8808042442280c864c]),(natLimbs [0x224,0x1660ae0a007c865c15c0,0x1c0780a42642280dc10e]),(natLimbs [0x2360a0864029c14011c0,0x2427808245c0680c468d])]
private def triD8Page130 : Array Nat := #[(natLimbs [0x88081c15c11c05c0,0x1681660a24240b0864c]),(natLimbs [0x22407c865,0x434424421419c15c0380,0x9c060ac16424680dc110]),(natLimbs [0x4244208650a,0xd0a002b80ac1580ec10a]),(natLimbs [0x42442241e41801401,0x244e43d80ec04864c]),(natLimbs [0x44c02441641081,0x240043cc0486580c46cb]),(natLimbs [0x64,0x82d02441c81681041280,0x40043f80846f80cc04e]),(natLimbs [0x1816c0180046,0xc468426c0580c0b2c10a]),(natLimbs [0x8ac05c02f816c1441240,0x6c0043105300980c468d]),(natLimbs [0x243042641b41481740,0x8008ac46b00980f410c]),(natLimbs [0x82681f81441700780040,0x28ac43046b00941380cd]),(natLimbs [0x241,0x640180e41182642017c7]),(natLimbs [0xa886402541f40540,0x5c0097e47f8088a01f0c]),(natLimbs [0x1108a006,0x541f80940447d4281f09]),(natLimbs [0x1100a941f40,0x5c0247e80d4048a02c4a]),(natLimbs [0xa886502c02442,0x241c19b80980c47e428b]),(natLimbs [0x82701,0xc41419810941380c1f88]),(natLimbs [0x1d819486502,0xc4238080f580e428448a]),(natLimbs [0x184,0x6482d02442081681041,0x380ac00434c0780c44ce]),(natLimbs [0x243c42502001,0x6c10000186c050ac864a]),(natLimbs [0x18446c02441481,0x2400c0443d80c86444cb]),(natLimbs [0x101,0x44101081b443780c1f87]),(natLimbs [0x4274148174008008a,0x8ac050c2300b40580cc]),(natLimbs [0x8ac8a2c1,0x7802c0105140580e0b09]),(natLimbs [0x1d082181580,0x8ae41240700980d818a]),(natLimbs [0x82181580,0x8ae41240700982580c9]),0x21c2cc2,(natLimbs [0x241581640180,0x24040a300980d826420a]),(natLimbs [0x281541680140,0x14040af00a80e821424a]),(natLimbs [0x30088080a,0xe064c04c0300f020c249]),0x2428808864c1428b01c6,(natLimbs [0x1981,0x48098004664040381708]),(natLimbs [0x301781041380440,0x40be01c42640046780cb])]
private def triD8Page131 : Array Nat := #[(natLimbs [0x1f846481b01780,0x840901c134c1042b80cb]),0x18118064000a01b016c6,(natLimbs [0x1600230140b,0xe04640640046442780ca]),0x282141940047d4282c86,(natLimbs [0x6641581640180,0x3980e412c09824130b]),(natLimbs [0x664118124040a,0x103ac0a41580d824108b]),(natLimbs [0x2,0x1441781041380440700,0x4000be01c42780c464d]),(natLimbs [0x6602c02201441700040,0xbe04e40442780c43cd]),(natLimbs [0x3010c1,0xb0c2b00c81cc241048]),(natLimbs [0x3014c17000c0,0x640b300c81cc10c24a]),(natLimbs [0xc1,0xc04c1700c1b0c260b07]),(natLimbs [0x6481f0180a,0x3021c08c0300f024c7ca]),0x141940287e8120b04ac6,0x1868100a021c4,(natLimbs [0x20,0x80187c8318101b01647]),(natLimbs [0x42,0xec1640ec0002c1341b07]),(natLimbs [0x2c1581,0x5812c018008181641b08]),(natLimbs [0x26c1,0x5816c018001648301b08]),0x83002416421c4,0x111c0287c8301641b06,(natLimbs [0x11883,0x541540d4028120b14248]),(natLimbs [0x47006702101f01441680,0xc0080eb810449028830d]),(natLimbs [0x44802c41d01,0x4812c0c2bc105028830a]),(natLimbs [0x106442c82402001,0xe40f00b00507c833028b]),(natLimbs [0x2e02280900,0x94000ad41c1068108a0a]),(natLimbs [0x106402001f41401,0x700b00581044885f028b]),(natLimbs [0x286442,0xe82681841902b8104ac8]),(natLimbs [0x242041e41501680,0xa805004105810220448b]),(natLimbs [0x82442681b01,0x7804423808c0f403810a]),(natLimbs [0x6702101f01,0x4414008c0d02844b810a]),0x1600640090284ac8306,(natLimbs [0x16242041d01680,0x9005810105000830220b])]
private def triD8Page132 : Array Nat := #[0x25c025c0e8101042bc6,0x44883000e8101042bc6,0x25c019c0e8101042bc6,(natLimbs [0x44,0x883002d4168101042bc7]),(natLimbs [0x6482f02101c41,0xb0140080a102844b07cb]),(natLimbs [0xfc0a086483002c41d01,0x50042bec0d401810448d]),(natLimbs [0x106402,0x1f00816507c8a04488]),(natLimbs [0x6585d02642082200808,0x2e41805d8124004acd]),(natLimbs [0x300880880,0x4108107010c1e0a0c009]),(natLimbs [0x864,0x2c42641ac1501680500,0x6c010000a38081e641ce]),(natLimbs [0x42c02741481640,0xf4008000a18101b2420b]),(natLimbs [0x65,0x2441b81441440f80780,0x40006b8080a041f810e]),(natLimbs [0x19886442641ac0d00,0xe80780822a41c1e6c00c]),(natLimbs [0x25c82c02740,0xc80c198c018101b2420a]),(natLimbs [0x1c486402c42501,0xe80a8050301f487c1fcb]),(natLimbs [0x42,0xf0081f420010487c1fc7]),(natLimbs [0x108064,0x82d02701c41f01841780,0x41f7808459420c03810f]),(natLimbs [0x1c4,0x866c15816c0d806c0180,0x380880c468425810420e]),0x80187ec0e4258120b06,(natLimbs [0x470068866c0d80,0xd80780842087ec00424b]),(natLimbs [0xeb805c0287dc0,0xf80a4258060304681e4b]),(natLimbs [0x2281140e8015c0f80,0x580642780a031c001e4c]),(natLimbs [0x11402f805805c0,0x287e42780a031c0c1e4b]),(natLimbs [0x68,0x86442641ac15016806c0,0x100241d0078081e6c0ce]),(natLimbs [0x6806701b81441780780,0x4001b7808c0c41f810d]),(natLimbs [0x1c416a4ac86641d00,0x7809422c0ec01810470c]),(natLimbs [0x16906503300880,0x44af420c0181085c470b]),(natLimbs [0x86402ec1581580,0x6c01803808426c0c1e4b]),(natLimbs [0xd886401,0x680500780940ec002889]),(natLimbs [0xd844903082,0x481a415810c0340c1b0a]),(natLimbs [0x86644402641e80500,0x419b80942087ec0105cc]),(natLimbs [0x42,0x700819b40c10487c1fc7])]
private def triD8Page133 : Array Nat := #[(natLimbs [0x106541680900,0x940140c41e806811424a]),(natLimbs [0x42c01b41481640,0xf4008001b58101b2420b]),(natLimbs [0x6c,0x6442d01a81780c40f80,0x78081b4068c0041e87ce]),(natLimbs [0x25c82c01b40,0xc80c1b4c018124201b0a]),(natLimbs [0x8482d01841680f80406,0x78081b5420418c03810d]),(natLimbs [0x48486402c00e80900,0x90041b542087ec01030c]),(natLimbs [0x42,0xf00887c1041f50301fc7]),(natLimbs [0x2064865c1,0x5c0d80a01e812031c009]),(natLimbs [0x16848486641e80900,0x9005422c0d811032c00c]),(natLimbs [0x16848447106401f00,0x880742181085cc01030c]),(natLimbs [0x18406d02c42441a81,0x40ac054038c0041f810c]),0x8248188048124204ac6,(natLimbs [0x16486402401a80,0x900a80500487d0aec00b]),(natLimbs [0xfd06444402c42740f00,0x88041980200ac87cc00d]),(natLimbs [0x86442301c41cc14c0,0xf008808c03013004c24c]),(natLimbs [0x2e82542,0x411417e81140105681c9]),(natLimbs [0x2e82142201,0x41141b2811401056818a]),(natLimbs [0x2281c404482f40c80,0xf004830c240b1813400c]),0x8248180b34002c885c6,(natLimbs [0x2884ac82081f00445,0x8c24831813008c0f028c]),(natLimbs [0x1641080ea40d80,0xe00700a40181181a41cb]),(natLimbs [0x242582641,0x981805d8130080e84ac9]),(natLimbs [0x6103,0x82481b00907f4008ac8]),(natLimbs [0x22806,0x82081d81300b4008a08]),(natLimbs [0xe,0xa80e81142540282017c7]),(natLimbs [0x2,0xe80900811410607c1847]),(natLimbs [0x10644270088041c,0x83342082507f40085cb]),(natLimbs [0xe106402001,0xf00880880507f4008a0a]),(natLimbs [0x6405c02e00808,0x103242641e4018104acb]),0x1b3010c001588bc5,(natLimbs [0xa,0x41cc03010c0f0208bc7]),(natLimbs [0x10,0x60b28110ad4028181587])]
private def triD8Page134 : Array Nat := #[0x648558100ac2085,(natLimbs [0x1600bc42,0xf80c40e0284244650b09]),(natLimbs [0x20803042f80c40,0xd80a01c41a02b810448b]),(natLimbs [0x1b015a02,0x8025c0dc0a07c1080dc9]),(natLimbs [0x1b018444,0xa811c0810a0280ac0dc9]),(natLimbs [0x18415,0x8449c0c0b207c1080dc8]),(natLimbs [0x1b015801,0x9c0dc0a02a07c1080dc9]),0x182181202845822c5,(natLimbs [0x202c42c02001f00,0xc40c0be028427810464b]),(natLimbs [0x202c42c02001,0xc40c2c841a02b810464a]),(natLimbs [0x2,0x81cc14c001601f0c187]),(natLimbs [0x2081,0xcc14c00c0a02c1f0c188]),(natLimbs [0xbe01d01980c40c06,0x64264098218124bc0e8c]),(natLimbs [0x202442402001f01,0xa80c42c40e02b810464b]),(natLimbs [0xbc02,0x1e40e0284244678108]),(natLimbs [0x2,0x1c41a40e02b8104647]),0x158c0f0101060b05,0x302701b0108ac1581046,(natLimbs [0x81e00,0xcc0c0b30101581044bc8]),(natLimbs [0xc2c81e018c0f00,0x8114c2702002f010104b]),(natLimbs [0x81f00806,0x4c0c0b0c03023010c249]),(natLimbs [0x2,0xc81e00cc0018422d0bc7]),0x10c20c1cc001ce0646,(natLimbs [0x104802081,0xcc10c048001601f4c189]),(natLimbs [0x81f00,0x802c13b0230140481288]),(natLimbs [0x82f,0x2501b81041380440440,0x3808116c0d01cc17020e]),(natLimbs [0x4102c02381041380,0x440680340cc178081b4c]),(natLimbs [0x102f81441700f80040,0x1158134c1b808c12038c]),0xe9c00174418229c146,0x10480a4182284,0x8018084182284,(natLimbs [0x15806d02c02401ac0,0xd00d80803901c42ac14c])]
private def triD8Page135 : Array Nat := #[(natLimbs [0x13641581,0x640180201d80a4181189]),(natLimbs [0xea42441,0x9011406c1580903ac0c9]),(natLimbs [0x1cc02401881441,0x74100e980b404c0d038b]),(natLimbs [0xe881,0x441780ac014044a10388]),0x142441a80a40421dc0c6,(natLimbs [0x6601841,0x9c15c02406039c0e8089]),(natLimbs [0x1b082f81041280f80440,0x4c1847081901d403808d]),(natLimbs [0x1b006d02c01a416c0d00,0xc06980813501c42a47cd]),(natLimbs [0x20842f80c40,0xd01c134c18c1042b808a]),(natLimbs [0x82e81140c80,0xe80a80540141681b01ca]),(natLimbs [0x2e81141,0xae80940142901e8189]),(natLimbs [0x101,0xf8138050004484a38087]),(natLimbs [0x41,0x9c10809c041b240016c7]),0x1c11c064001b04a05,(natLimbs [0x42c02482001881,0x640c1b010842980b410b]),(natLimbs [0x42c02482001881,0x240c1b013042980b414b]),(natLimbs [0x2d02,0x82000c1b047ec050bc8]),(natLimbs [0x1b182e02,0x442541847e01f809c049]),(natLimbs [0x42c02482001881,0x640c1b010842980b410b]),(natLimbs [0x2e81141280,0x54040ae80941501e818a]),(natLimbs [0x1b641181,0x240580580a01e4181689]),(natLimbs [0x42c82001881240,0xc1b013011042980b414b]),(natLimbs [0x2f01c81cc1,0x100c0bf02300b018c28a]),(natLimbs [0x1cc81f00,0xf020c14c13008c1a02c9]),(natLimbs [0x2902082281,0xc01442ec0180ac110a0a]),(natLimbs [0xa002502301c81041340,0xe40482043cc0086042cd]),(natLimbs [0x86502402081041040e80,0x44040a084cc0380842cd]),(natLimbs [0x102701841440,0x41380eb808c11400868a]),(natLimbs [0x241581640180,0x6581c85203a018118a]),(natLimbs [0x241181,0x24058040648540e81848]),(natLimbs [0x1f845882c41680f80,0x840803541010b01c428c]),(natLimbs [0x1b106404c02c022c16c0,0x900ac0d41101d036428d])]
private def triD8Page136 : Array Nat := #[(natLimbs [0x6601a41581480a40,0x18018248510364110acc]),(natLimbs [0x1b106402ec12c0900,0x8039416c0d01d04ac04c]),(natLimbs [0x201a41181180e40,0x58040648558264150acb]),(natLimbs [0xbf014c17064838c2,0xb01c02f40a024c048a0c]),(natLimbs [0xbe46642f41640cc0,0xf402c0101cc11024c04c]),(natLimbs [0xbc02c82081900,0xcc0300b01f026064c7cb]),(natLimbs [0x3014c1700,0xc000640bcc100ac1609]),(natLimbs [0x2f414c14c1140f40,0xc000bc06601e02408cc]),(natLimbs [0x67014c1700b00,0xc0301c0bc838c108a0b]),(natLimbs [0x82300b004c0,0x406701c0bcc7cc148a0a]),0xc14c0201e0bc1285,(natLimbs [0x3014,0xc17010c1340b004c0700,0xc000648200be01c8a0e]),(natLimbs [0x81b014c1700b00,0xc0002d05f02601c128b]),(natLimbs [0x81b010c1300b00,0x4c0402d05b02601c104b]),(natLimbs [0x3014c1,0x7000c00158c0417d0b08]),(natLimbs [0x15806602c02700,0xcc0d008c03018c7f020b]),(natLimbs [0x163414c1,0x7400c00c0602740c1b09]),(natLimbs [0x6602181e41581580c80,0xa40180002c0ae018134d]),(natLimbs [0x3414c17400c0,0x13802e01e024c07408a]),(natLimbs [0x17e06402f00,0x8c081f301cc10c2b018a]),(natLimbs [0xac064820818c1,0x100b00f02701e02cc28b]),(natLimbs [0x67414c14c1140b40,0xc000ac02e02601c08cc]),0xc14c020260ac1185,(natLimbs [0x2e01a41581580e40180,0xad8264040640b101cd]),(natLimbs [0x7e42,0x101c41ec058090a2c008]),(natLimbs [0x2a42101c41,0xc016c06c018090a2c10a]),(natLimbs [0x187c06542542201,0xc41e018419c0780dc00b]),(natLimbs [0x201c41,0xf81480981006443380c8]),(natLimbs [0x142542201c41,0xe01841981406780dc10a]),(natLimbs [0x201c41e01,0x841b814808065c1380c9]),(natLimbs [0x101c41c01,0x6c100b2c018090a2c049]),(natLimbs [0x6441641081,0x240044cc0486180c43ca])]
private def triD8Page137 : Array Nat := #[(natLimbs [0x302101c81441,0x280380c41cc0780843ca]),(natLimbs [0x7886406444c02,0xc814416400c0780843cb]),0x82442641847f8081186,(natLimbs [0x1e,0x40240184298090ae47c7]),0x1c1e580c47f4048bc6,(natLimbs [0x1e501e81881441680,0x380c134410439407808c]),0x81811380c4284478086,(natLimbs [0x43882442641,0xb416404c100eb80a428a]),0x2412180842ac110ac6,(natLimbs [0x1f41,0x441012043980c8be4288]),(natLimbs [0x12302101,0xc41780d400448c138089]),(natLimbs [0x1,0xa4141358084290aec107]),(natLimbs [0x302081b01441,0x41378081bcc1042b80ca]),(natLimbs [0x7c42,0x501e41ac0580d0b2c008]),(natLimbs [0x202442602,0x42141d41802f809c009]),(natLimbs [0x182a02442602,0x42141d41802f809c10a]),(natLimbs [0x2e02,0x442602042080f80825c8]),0x202602380825e80c5,(natLimbs [0x2842501e41,0x8016c06c0180d0b2c10a]),(natLimbs [0x44c02441641081,0x240043cc0486180c46cb]),(natLimbs [0x7886444c43c02f02481,0x4416412400c0780846cd]),(natLimbs [0x2d02441c81441280,0x40043f80846f80cc04c]),(natLimbs [0x42501e41,0x8016c12c0180d0b2c049]),(natLimbs [0x244502042241,0xec150104124078080e8a]),(natLimbs [0x82701c41,0x780c19810941042b8089]),0x2419980c47ec010b06,(natLimbs [0x102,0x42241c11844b80a4287]),0x10200f780c42844b8086,0xf580c4490b24285,(natLimbs [0x7c42,0x502241ac058090aec008]),(natLimbs [0x42502001,0x6c10186c018090aec049]),(natLimbs [0x18446c02441481,0x2400c0443d80c86044cb])]
private def triD8Page138 : Array Nat := #[(natLimbs [0x18502442081441,0x2c0043780cc0780844cb]),(natLimbs [0x7846c86443c02f02,0x4814416400c0780844cc]),(natLimbs [0x18446c02640,0x4c00c1180c43c86044ca]),(natLimbs [0x102442081041280,0x440418780cc0380844cb]),(natLimbs [0x28807846886402,0xe404c0043cc1380844cb]),(natLimbs [0x13082681,0x841780cc004454138089]),(natLimbs [0x101441780c10,0x81b4413400434c07808a]),(natLimbs [0x1b004c02401ac0900,0x811906541180c046428c]),(natLimbs [0xbf41481,0x480201e80c8274108649]),(natLimbs [0x341481,0x480201c81b41280c8648]),(natLimbs [0x241581640180,0x640b241101d80d824a]),0xc10c000401ce0645,(natLimbs [0x67014c17000c0,0x186044c13408c24158b]),(natLimbs [0x18701,0xc10c2a01f00cc241048]),(natLimbs [0xa006482301,0x9008c0301f00f024c7ca]),(natLimbs [0x241581640180,0x640b240580d01d824a]),(natLimbs [0x41c41,0x9c15c0c10781012a8088]),0x1c0387f81041dc0c22c6,0x1c0387e80841c4a022c6,(natLimbs [0x201c41dc1,0x4808106030065c0f8109]),(natLimbs [0x2c0180,0x12841d87d80ac0c1948]),(natLimbs [0x2c0,0x180041d87d8084a01947]),(natLimbs [0x3,0xb302101c81841700c40,0xc1ec0eb810470c03808d]),(natLimbs [0x14481ac15816c0180,0x340c12841c42d8108bcc]),(natLimbs [0x1f90b080187,0xf40c02c83581180a41ca]),0x2000a287c8bd41c5,0x28080a025c3,(natLimbs [0x10b002e41501,0x12b40c810c008bc444a]),(natLimbs [0x3,0x2101c81841680c0e844,0xb810418128471403808d]),(natLimbs [0x242101501,0x12ac0c1bd4018084489]),(natLimbs [0x42e82681,0x84181fb8094038104ac9]),(natLimbs [0x12b02101,0xc415403810c0c44b8089])]
private def triD8Page139 : Array Nat := #[(natLimbs [0x12881,0x841844b8114038084ac8]),(natLimbs [0x2e02140,0xc0ae80a81141d4028189]),(natLimbs [0x2e42,0x41c0a180940022c4488]),(natLimbs [0x82f02101,0xc4180a307d40044b8089]),(natLimbs [0x10902,0x642241980981241c0e88]),(natLimbs [0x12,0x881640d0bc1648290b07]),(natLimbs [0x1284a002,0x10104ac854828c0c4709]),(natLimbs [0x241501,0x81012b40cc008bd0b08]),0x81640c12816421d0bc6,(natLimbs [0x4a048402001d01,0x810128c0cc00854470b]),(natLimbs [0x12b0b302,0x101c41f810c004a38089]),(natLimbs [0x101,0x81012b40cc004448bc7]),0xbcc03010c1e0a30086,(natLimbs [0xac44402d01,0x81300740cc008bd0b0a]),(natLimbs [0x201d40c02,0xc11542280940207e8189]),(natLimbs [0x10a41,0x901a42580981241c0e88]),(natLimbs [0x1d082200cc0f00,0xb01c167010104c24828b]),(natLimbs [0x16482001cc1,0x4c000320650341d0c24a]),(natLimbs [0x16,0x4c0c04082a064c241d07]),(natLimbs [0x1640e803,0xb00cc0e01f010c241049]),(natLimbs [0xa082301,0x300b01cc0c104c248289]),0x34160c030101b10bc6,(natLimbs [0x6602101980e40a42,0x581c02c0be4000ad810c]),(natLimbs [0x16882001,0xcc10c0cc060641d4c249]),(natLimbs [0x822018c0f00,0x813802cc2701e07c128a]),(natLimbs [0x1340a005c820c1340,0x8c0701cc0f01484a064c]),0x198160c070141b10bc6,(natLimbs [0x6482301,0x805301cc0cc070270149]),(natLimbs [0x6402e02180e40a42,0x581c0300be4040ad814c]),(natLimbs [0x86642502041ac1101100,0xac050040b08440aec00d]),(natLimbs [0x306404641741300,0x880b404c008200ac42cb]),0x3813804c000bc42c8446]
private def triD8Page140 : Array Nat := #[(natLimbs [0x1064027,0x2082001a41741081240,0xf00b404804c0084442cf]),(natLimbs [0x42c02481ec1101240d00,0xec0500400041ac150b0d]),(natLimbs [0x2c42501f41081,0x340480740cc148b2418b]),(natLimbs [0x1c81781041380,0x440413c1140bc0b017cb]),(natLimbs [0x2a42501c41801,0x640c42d00ec02c110b0b]),(natLimbs [0x1864045426018419c1,0x2009809c060200adc00c]),(natLimbs [0x202c42c81,0xdc1140dc0441a0b1c149]),(natLimbs [0x142601,0x841940dc0042e0b1c108]),(natLimbs [0xb,0x81dc10229c0017dc147]),(natLimbs [0x1865426018419c1200,0x9809c05c160200ac42cc]),0xae8084a01584,0xb1c1140c42c17c1086,(natLimbs [0x42c81,0xdc1140dc0441a0b08448]),(natLimbs [0x10806803881,0x8048002b40ae4188b0a]),(natLimbs [0x10,0x806803881c1588b24187]),(natLimbs [0x81ec1181,0x100d80ac0022ac1417c9]),(natLimbs [0x2426c15016c0100,0x12941a40ec110b042cb]),(natLimbs [0x83b81481,0x41380a80780042442c9]),(natLimbs [0xc802401b41481640,0xe407400800c108b042cc]),(natLimbs [0xf442e42441ac1,0x1012c050040ad0b2c14b]),(natLimbs [0x81441,0x78138068000bc42e0ac8]),(natLimbs [0x1b41081240f40,0x48064001b4c148b042cb]),(natLimbs [0x81ec1181100d80,0x980442ec1415ac0017cb]),(natLimbs [0x865022c15016c1101280,0xac05006c010000ac42cd]),(natLimbs [0x42c81ec1101,0x240ec050044190b0844a]),(natLimbs [0x381041300f80,0x44041980e8054418844a]),(natLimbs [0x242,0x417ec12c0042d0b084c7]),(natLimbs [0x6482240,0x40b0c0043cc1084c42c9]),(natLimbs [0xb302501881041,0x40ec04c0086442c84cb]),(natLimbs [0x22886502ec0d00d0080b,0x81ec1441903842a424d]),(natLimbs [0x106482c82340c80c0b,0x101c47e42b808426418c]),(natLimbs [0x160,0x1240e406503842f80c40,0xf80801c47c0b0418428e])]
private def triD8Page141 : Array Nat := #[(natLimbs [0xea42501,0xc419012c15406c0d0b09]),(natLimbs [0x106402401841741240,0x8000b30388148af404c]),(natLimbs [0xb006503881,0x4416c038094044a08aca]),0x2c4a142a81e8b05,0x41041542a81c8b05,(natLimbs [0x15,0x881c019c0c42a0b14247]),(natLimbs [0x186542601841,0xa009809c164060208aca]),(natLimbs [0x142601,0x8419c0dc024060b1c148]),(natLimbs [0x11402e42501c41,0xac01012c0d406c150b0b]),(natLimbs [0x6503b02501b80840,0x11811401c47c0b1404c]),0x41880d42a81e8b05,(natLimbs [0x186443541,0x200980a4040ae021c149]),(natLimbs [0x102501,0xa41022e40d406c150b08]),(natLimbs [0x242,0x4418106c114010b08ac7]),(natLimbs [0x106402,0x48200180b047c8af4008]),(natLimbs [0xf402e42501,0xec06c0d4194010b2c10a]),0x203b80a4064004a042c6,(natLimbs [0x864,0x22c15016c1101280900,0xac05006c010000ae418e]),0x41441040040701d0b06,0x41441040440301d0b06,(natLimbs [0x42f01,0xc41440c400c110b022c8]),(natLimbs [0x6902c01ec15016c0,0xd00ec01002c1022d0b0c]),(natLimbs [0x82401f81041,0x38044000b04a02c9064a]),(natLimbs [0x4a282101ec1,0xac08002f00940ec14a]),(natLimbs [0xb1c1,0x240dc004a2022065c148]),0x41140c4060450b05,(natLimbs [0xb286682681,0x940c42902380b01ec10a]),(natLimbs [0xb006781441780,0x400c1380902301c4a0b]),0x41440003b01c4050b06,(natLimbs [0x341641080b40,0xb0418128c048210aca]),(natLimbs [0x1,0x1f41481641080b40080,0xb0418128838c0740cd]),(natLimbs [0xb006483b81441,0x7800403808c050ac4a0b])]
private def triD8Page142 : Array Nat := #[(natLimbs [0xb0865022c1501,0x6c0100241b8090aec04b]),(natLimbs [0x7d02442641,0x901886780ac06c010aca]),(natLimbs [0xb381441,0x7800400c100510ac4a09]),(natLimbs [0xb086502241ac1501,0x6c01003808426c110acc]),(natLimbs [0x6442c02482081041240,0x48040b043cc0340c84cd]),(natLimbs [0xb,0xc10c0140c86447484c7]),(natLimbs [0xb102,0x442641ac12c010ac8648]),(natLimbs [0x2c,0x82602241581580e40180,0x181e4100af0098ae418e]),(natLimbs [0x381601,0x300b00780042c4a20648]),(natLimbs [0x82442781441780,0x40300443300845c8acb]),(natLimbs [0x1f81441780,0x4000b14130090644a0a]),(natLimbs [0xb1c1601041,0x1405c02021c0e0650bca]),(natLimbs [0xb1c16010411c0,0xd405c004318a2022064b]),0x42441440041b01d0b06,0x426c1441301d0b01586,(natLimbs [0x15886404d02c02401ac0,0xd00e4040b1410046428d]),0x42441841440301d0b06,(natLimbs [0x18486404c04402d02501,0xac140b2c0d41101e428d]),(natLimbs [0x381601,0x300780202042c4a301c8]),(natLimbs [0x825023816c1501,0x4130078038084a301cb]),(natLimbs [0x64,0x82c82502041b81441440,0xf8004000a380941301ce]),(natLimbs [0xb0067,0x81441601041300440780,0x40042780a02301c42cf]),(natLimbs [0xf442c02401,0x881640c80c42b4108b0a]),(natLimbs [0xc802c42481e41901,0xac15006c0d4110b2c00c]),(natLimbs [0xc842641,0x9019006c0d412c010b09]),(natLimbs [0x2c,0x82602241181180e40580,0x581e4140af0098ae418e]),(natLimbs [0x2e82102280540600,0x5a81d47f009416818c]),(natLimbs [0x82581e41881,0x981180d80641700a400a]),(natLimbs [0x86404c44803802d02501,0x800d0000b047d01ec04d]),(natLimbs [0x82c42,0xd01e41240c4288b34148]),(natLimbs [0x12842c02401a41,0x81240c80c4288b3414b]),(natLimbs [0x1fc12482d02401f01,0x840f8081f04100b01f8c])]
private def triD8Page143 : Array Nat := #[(natLimbs [0x2e41,0x901800c1b447d0b24288]),0x2c4141b68b04,0x40440147e81c8b05,0x42441480e81e8b05,(natLimbs [0x164,0x12486902701901441780,0xb0004000640b0c048ace]),(natLimbs [0x16442641,0x90184164010b2c0e4289]),(natLimbs [0x6603a,0x1441601041380b00440,0x700040001c0b042442cf]),(natLimbs [0x41441,0x40440041b01e0b042c8]),(natLimbs [0xb006404a03841441040,0x207f80b40442701c42cd]),(natLimbs [0x101f41081,0x3404804c1740c8b24189]),(natLimbs [0x2a42501c41801,0x680901ac00866c110acb]),(natLimbs [0x6482081041240,0x48040b340cc0084c43cb]),(natLimbs [0xb081041,0x2804c0140c86443c84c9]),0x82c42e40c4288b34106,(natLimbs [0xf442c02401,0x881640c80c42b4108b0a]),(natLimbs [0x10d0c882d01841780,0x813781ec0c0b14101f8c]),0x40147e81c8b04a05,0xb08ac4a01f84,(natLimbs [0x2b407842c82,0x481a41640c42b4108b0a]),(natLimbs [0x1b402f020820c1100,0xf00880a06701f018c28c]),(natLimbs [0x8208080ae06,0x700cc14c1301cc1a02ca]),(natLimbs [0x41,0x440041a40701c42e0b07]),(natLimbs [0x41,0x40442640301c42e0b07]),(natLimbs [0x142601,0x8419c16021c12065c0c8]),(natLimbs [0x142601,0x8419c12021c16065c0c8]),(natLimbs [0x142601841,0x9c11c0dc02022065c149]),(natLimbs [0x20,0x1e81881781041380680,0x40041700c163009064e]),(natLimbs [0x1c15c1,0x140dc05c0202206442c8]),(natLimbs [0x381781,0x300b80780041842d0648]),0x8064244a08b04,0x81480083881e4244a06,(natLimbs [0x306741700,0x880b400c048200ac42c9])]
private def triD8Page144 : Array Nat := #[(natLimbs [0x2741481740,0x8000a0c0640c42c8b0a]),(natLimbs [0x306483,0xb81780b800418c0442c8]),(natLimbs [0x306741300,0x880b404c008200ac42c9]),(natLimbs [0x2741081340,0x48040a0c0240c42c8b0a]),(natLimbs [0x306,0x7813804418c0015a0ac7]),(natLimbs [0x7c86682081,0xe809009022c050a2c00a]),(natLimbs [0x2741481740,0x8000a0c1240c42c8b0a]),(natLimbs [0x86b81481,0x41380a80780041842c9]),(natLimbs [0x282,0x1b6c12c008650a042c7]),(natLimbs [0xa0,0x6402482081041340f00,0xa40480443cc0084c42ce]),(natLimbs [0x102481041040e80,0x44040a0864c0042c84cb]),(natLimbs [0x42681b81441780,0x4030101350654048acb]),(natLimbs [0x42c82401e81b80c40f00,0x84002500b140447d064d]),(natLimbs [0x11c,0x8a042401c41881441700,0x80b2c03010200c0d064e]),(natLimbs [0x43,0x5c15c0dc020220664047]),(natLimbs [0x29487042402001c41a80,0xf00840011940447d064d]),(natLimbs [0x2e82102281541,0x413a81d429405052818b]),(natLimbs [0x2e02241581580e40,0x18024040ad81f00a418c]),(natLimbs [0xa002001f81441780,0x40300a40441842e064c]),(natLimbs [0x1f81441780,0x4000b14070090644a0a]),(natLimbs [0xa006602381441780,0x40380a40441842f01cc]),(natLimbs [0x4a,0x41441040140681c8b07]),(natLimbs [0x301e81a418038c2,0x4c0f00b014c13403064b]),(natLimbs [0xf0,0x1e81b01781041300b80,0x44040b0c24c0d401064e]),(natLimbs [0x2000ec,0x8a042401c41b01481041,0x30080b2c05400c0d064f]),0x1c11c060664001590bc6,(natLimbs [0x82c01,0xe80f00900086847c22c8]),(natLimbs [0x2e82102201681141,0x11681d429401056818c]),(natLimbs [0x381,0x300b80640042c4a20647]),(natLimbs [0x1f81041380,0x44040b14030090644a0a]),(natLimbs [0x6781041380440,0x40b042640202042f01cb]),(natLimbs [0x106402,0x48200180b047c8af4008])]
private def triD8Page145 : Array Nat := #[(natLimbs [0x1180ed02,0x70184140b1044c0c1f89]),(natLimbs [0x86806502701841440,0x78081380e9400c11044c]),(natLimbs [0x6603a01041300440,0x40b240042780842e044c]),(natLimbs [0xa201041300,0x440640206441842e04ca]),(natLimbs [0x82e426c15,0x16c1101280900ac0500,0x6c0008780c41c17e4210]),(natLimbs [0x106641f414,0x81741081300c80f40480,0x740008780842415a4190]),(natLimbs [0x67814417,0x81041380f80440440008,0x442418441f8084181590]),(natLimbs [0x1b41481700f40,0x80008cc100b241c158b]),(natLimbs [0x8f02781441,0x7800400184c100b0158a]),(natLimbs [0x43302702101d01b81441,0x7800400c1005c13882cd]),(natLimbs [0x106402001e41881,0x880c1cc16380847e428b]),(natLimbs [0x1e402e,0x81881441780f80a80013,0x44110404380641cd404f]),(natLimbs [0x6702081841780f80,0x81bc13402c4281ccc10c]),(natLimbs [0x2c16c1,0x2c06c0002d42417e4208]),(natLimbs [0x8406701b81041000,0xb8044041b4c140ac158c]),(natLimbs [0x1c4,0x2c82441f81441780040,0x504310130040b1064e]),(natLimbs [0x15a81541600,0x68014030094110a281ca]),0x241640182641017c1586,(natLimbs [0x1840f80dc06484842441,0x941380c1cf808428158d]),(natLimbs [0x102641d01900,0xc22c1cd41380a428158a]),(natLimbs [0x6482701c41780f80,0x819810941002c1cc428c]),(natLimbs [0x86402641d01c01,0x900f8081581cc47e428b]),(natLimbs [0x12041f00c80f00880,0x8c02064c0602cc27020c]),(natLimbs [0x19b010c1300,0x4c0600280cc148bf020a]),(natLimbs [0x123414c1700880b40,0xc0206780e02cc24130c]),(natLimbs [0x1b2,0x417410c1300880b404c0,0x400202c85a064c24108e]),0x3413404c14c2417c1586,(natLimbs [0x102c01f41481700f40,0x800184850c0642417cc]),(natLimbs [0x2741481740,0x800034c100b241c158a]),(natLimbs [0x18446c06402441481080,0xf80ac0043cc0482c44cd]),(natLimbs [0x18406502442081441380,0xf80ac00434c0444c82cd]),(natLimbs [0x2c41780f80b4010141b,0x44101084340641ccc04d])]
private def triD8Page146 : Array Nat := #[(natLimbs [0x64c1,0x4808c00c1301c158c188]),(natLimbs [0x215b,0x414c16413400c0206401,0xf80815b80e02cc04c18e]),(natLimbs [0x113410c13404c0,0x606780f80a02cc180f4b]),(natLimbs [0x65858,0x46421422411c1180e40,0x780902f80e41e419c00f]),(natLimbs [0x2444c14c1,0xc0008806641cc181589]),(natLimbs [0x1f414c1,0x7400c00064c10c181589]),(natLimbs [0x6c04082c02401a80ec0,0x900906403901c42ac14d]),(natLimbs [0xac02f81441780040,0x41a40780e01c467020c]),(natLimbs [0x1b380,0xb4080ac47c81c1634048]),(natLimbs [0x106482e42501ec0,0x90080ac41842a47d038b]),(natLimbs [0x86502080,0xf4088080acc174041609]),(natLimbs [0x17c1240e40ac46402,0x4c178084084280a1038c]),(natLimbs [0x1981,0x480980046403a4041708]),(natLimbs [0x2381441780040,0xae40442700c46602cb]),(natLimbs [0x41,0x4044264030204660ac7]),(natLimbs [0x1b006c82c02401a41,0x40ad06505442901ec10c]),0x464c1040842b0210ac6,(natLimbs [0x1640ac091812c0,0x880a42a4198204640e8b]),(natLimbs [0x2001,0x98108098041b240016c8]),(natLimbs [0x2381041380440,0x40ac42640300c46602cb]),(natLimbs [0x2c0ae40,0x640002204780c4244649]),(natLimbs [0x204402f822,0x1441601041380f00440,0x70004000ac0204184650]),(natLimbs [0x2024c2702201b01,0x4c1300b00180cc0502cb]),(natLimbs [0x3023010c1300,0x4c040b3064c00c260aca]),(natLimbs [0x67023014c1,0x7000c000b0c10c260aca]),(natLimbs [0x67023010c1,0x3004c040b0c14c260aca]),(natLimbs [0x67,0x2081f01b014c1601100,0xb000c00184c0702485ce]),(natLimbs [0x6481f01b010c1100b00,0x4c04184c03023024858d]),(natLimbs [0x6481c80d00818,0x602f018c07023024c7cb]),(natLimbs [0x81f01b014c16007000c0,0x64053020c1280f024d]),(natLimbs [0xae04403402c41441040,0x607f80f40041b020464d]),(natLimbs [0x42441,0x441040441b0220ac4648])]
private def triD8Page147 : Array Nat := #[(natLimbs [0xac02e,0x1441781041380440700,0x40042780e01f020464f]),(natLimbs [0xac02e,0x1441781041380440700,0x40041b80e01f020464f]),(natLimbs [0x2201441781041380440,0x40af40042700c46602cd]),(natLimbs [0xac,0x6442402201441780d80,0xb00040240604c43e02ce]),(natLimbs [0xae01441700,0x40041a40602c466038a]),(natLimbs [0x9,0x8414410404c030210ac7]),0x404400c7f0210ac5,0x404400c7f0210ac5,0x414410c2b0210ac5,(natLimbs [0x41,0x440041a4070204660ac7]),(natLimbs [0x41,0x4044264030204660ac7]),(natLimbs [0x8c866426c1501501280,0xac0080408441841c228d]),(natLimbs [0x106641f41481701081,0x340008780842422a418c]),(natLimbs [0x306702442301b81,0x2c4c14c0f80a41f804b]),(natLimbs [0x1,0x6401b41481701081340,0x800163808c0e41c130d]),(natLimbs [0x16006781441781,0x380040380841c4a3804b]),(natLimbs [0x15906741481701,0x8134008038081344acb]),(natLimbs [0x25106482f40c80,0xf00808487c13482a418b]),(natLimbs [0xea86,0x702101c41c4a287f8048]),(natLimbs [0x81441,0x781380a8004204a38048]),(natLimbs [0xe906441,0x48130081384ac8284a09]),(natLimbs [0xe806702,0x101c41c00887c4a38049]),0xc0c1d241980421c5,(natLimbs [0x1fc01,0xb01011811447180421c8]),0x280482c21c1204,0x82e8044a021c4,(natLimbs [0x16a81,0x440e82941e80482c17c8]),(natLimbs [0x16813881,0x482e82941e8048514189]),0x1f8158084a01658046,0x18044a021c3,0x10150110018064204ac6,(natLimbs [0x64,0x82f02781441781380040,0xac03b80842041f804e])]
private def triD8Page148 : Array Nat := #[0x10150110018064244a06,(natLimbs [0x1b406781441,0x78138004038084a0228a]),(natLimbs [0x1d011,0x941540d4028060b14248]),(natLimbs [0x11,0x941540d4028060b14187]),(natLimbs [0x1fc02,0xe4181d340c13580421c8]),(natLimbs [0x6482702101,0xe81840c1d282887c250a]),(natLimbs [0x1d2c1640,0xf802c0042e8258101b09]),(natLimbs [0x2c1581,0x5806c018008181181b08]),0x1d180421c1184,0x340e03881a80421c5,(natLimbs [0x162c1640,0xf802c0181042c4341b09]),(natLimbs [0x2c1581,0x5806c018008241181b08]),(natLimbs [0x1fc82081f00,0x821c11487c828136418a]),(natLimbs [0x65027,0x1c41c4178104001c84a,0x38080e81d1420c0f804f]),(natLimbs [0x160064,0x3701f81441781001380,0x403808584c0c41b804f]),(natLimbs [0x1d082,0x701e8184154202ca8288]),(natLimbs [0x2c541,0xd81a42240e065c158288]),(natLimbs [0x6,0x404b8098064141584a07]),0x13681811821c4,(natLimbs [0x13,0x806780a4158041604ac7]),0xa3004c170208bcc0c6,(natLimbs [0x19a00cc0,0xe0030041188bcc170209]),(natLimbs [0x585064,0x42c01f41481701081240,0xf00b400800036424120f]),(natLimbs [0x306702781301003,0x8c14c0f80842241f804b]),(natLimbs [0x1,0x6402741481701081340,0x80003b808c0e41c130d]),(natLimbs [0xe806502,0x44200084a087f8044ac9]),0x301011811447180421c6,(natLimbs [0x6641581,0x60081398298041584a09]),(natLimbs [0xae86682ec1680980,0xb802c0042581041d804c]),(natLimbs [0xe90ac03c03442,0x41c05441940c87e828b]),(natLimbs [0x10801ac0,0xe8088042001b107c2289]),(natLimbs [0x2e02140e80,0x90080ad4168041b2818a])]
private def triD8Page149 : Array Nat := #[(natLimbs [0x13806642,0x102200a41d8041684a09]),(natLimbs [0x12c10886,0x68090090100a02002289]),0x134c170060a01b05,(natLimbs [0x2cc2,0xc1cc1702813a050c188]),(natLimbs [0x2cc2,0x4c18c1702813a050c1c8]),(natLimbs [0x106741481481340080,0x1b7423808c0e418134c]),(natLimbs [0x25106482f42081340c80,0xc047808c1482a418134d]),(natLimbs [0x81441,0x781380a80041c4a38048]),(natLimbs [0xe,0x90648130081381fc4a07]),(natLimbs [0x6701c81781040,0xe84178094204a3804b]),(natLimbs [0x82442502281881,0x44178128038084af804b]),(natLimbs [0x1d009402c42641,0xb40c21f8080acc141fcb]),(natLimbs [0x65,0x2c82441e81841b81040,0xdb8080ad420c17804e]),(natLimbs [0x81f00806,0x4c0c0b0c17023004c249]),(natLimbs [0x16011806,0x700cc0cc170060b0c249]),(natLimbs [0x3024c27018c1802,0xf0040acc140640b081cb]),(natLimbs [0x6481e00cc0f00,0x80b011b023004c14c24b]),(natLimbs [0x6602102181e01,0x80bdc0e027005c16034b]),(natLimbs [0x6642582641981,0xa41480802c45d804108b]),(natLimbs [0x1b008802,0xe8094094168068190ac9]),(natLimbs [0x2e02102201,0xd81c116019029c16064a]),(natLimbs [0x70064c2481cc1740,0xf02b0200be03700602cc]),(natLimbs [0x18,0x4c0c8af020c130241047]),(natLimbs [0x6405002c81f01,0xa00c083020c130010bcb]),(natLimbs [0x18002081c814c1,0xc08c0602c104114c18b]),(natLimbs [0x9b0c2402,0x81cc10c08c0411602c9]),(natLimbs [0xbc05,0xc130280b0c1b00202c8]),(natLimbs [0x41,0xc06810168030c15c007]),0x340c8001760bc4,0x340c1742b43,(natLimbs [0x41,0x4c018140e8034c12c047]),0x16441442d82a80c1686]
private def triD8Page150 : Array Nat := #[(natLimbs [0x102d01,0x180e80b0044028002b48]),0x201300601841808429c6,(natLimbs [0x4601,0x180b00540601a4041608]),(natLimbs [0x24802402,0x180b01dc0a80c42f0189]),(natLimbs [0x24802,0x1819809c0a80c16301c8]),(natLimbs [0xc0,0xe019c144281f842dc107]),0x1ec0e0654084,0x2c0c119c101284,0x42c064c0c3,(natLimbs [0x24801900,0xcc0d40a01e4090668209]),(natLimbs [0x1010c1,0x64c2801d40a4090308]),(natLimbs [0x24801d00,0xcc0d408c06409066c109]),(natLimbs [0x42,0xd40f008408467018c287]),0x1428c2a408065c12c0c6,0x1428c2802dc120a05,(natLimbs [0xa,0xd01006540a40a01d0307]),(natLimbs [0xac04,0x82140a06640a01dc148]),0x2c417e064408c2b0186,0xc2802d429c120a05,0x10bc41ac148290b2c106,0x41042819482ac178086,0x8144108281978085,(natLimbs [0xc1680,0xc031800c041980eac108]),0x20be43081180c2284306,0x20be0b1c104328085,(natLimbs [0x201981,0x441582842a0098104108]),(natLimbs [0xbc86446701,0xc81540a80300481c404a]),0x46601d4080bc8674046,(natLimbs [0x1b,0x1650654082a0c24c187]),(natLimbs [0x1b1014c1641,0x24094000ea405409064a]),(natLimbs [0x1ac04642641,0xa408064118041c101a8a]),(natLimbs [0x202,0x4c18c16408c020642a07])]
private def triD8Page151 : Array Nat := #[(natLimbs [0x6,0x40440424180ad4081607]),(natLimbs [0x26,0x81b0128c124182a0c247]),(natLimbs [0x2c,0x5410c04134278434c247]),(natLimbs [0x1b011906,0x4c26412409408134c189]),0x11a419c101a81b01606,0x428c120441b2c09c046,0x1b0044119c100424246,(natLimbs [0x46,0x5c10c080bc128c11c047]),0x101e408119c124245,(natLimbs [0x46,0x4c081342780bcc044347]),(natLimbs [0x46,0x54081348640bc41b4107]),(natLimbs [0xbc86446681540,0x840480301013481c410b]),(natLimbs [0x282581441,0x6810c000428044248309]),0x8bd40080141c8168186,(natLimbs [0x202,0x4c1a408c00c1606429c7]),0x2024c164082060641a46,0x2c0e065029c144,0x1ec0e0654084,0x2c0e065029c104,(natLimbs [0x102,0xc42e02180cc0e81540c7]),(natLimbs [0x42e823010c0,0xd00440102c0a2024414a]),0x1980a0424c030205,(natLimbs [0x2c,0x8168159c002744494187]),0x2a54140e8199c014186,(natLimbs [0x241901,0xa4001e5c054124150388]),(natLimbs [0x2c803,0x8c28c14c0c159c024188]),(natLimbs [0x19,0x8428c1603815ac0dc007]),0x44b020c143,0xa240c159c024185,(natLimbs [0x42c41,0x8c0dc001680a0c004488]),(natLimbs [0x42,0xcc0c1980e80a0c15c007]),0x17844a021c004]
private def triD8Page152 : Array Nat := #[(natLimbs [0x15803,0x9429414426418c15c008]),(natLimbs [0x86881640,0xcc01414104038c12c049]),0x38082b418c3,0x38084020ac18c4,(natLimbs [0x141481,0x140cc06410068c15c008]),(natLimbs [0x15,0x882cc0c1042764184247]),(natLimbs [0xa082,0xc42e02140cc0c4274148]),(natLimbs [0x118c1240e40,0x140003a414c0c82dc04a]),0x4154001882c84,0x42e4178081884,0x181182040403a4245,(natLimbs [0x42d010c0,0xf00419902e0240a04009]),(natLimbs [0x6806403,0x8818c0c82e40c0b301c9]),0xb301dc0082e40c5,(natLimbs [0x102c82d01cc0,0xc8000b204081540f008a]),0xa0425414c15c024186,(natLimbs [0x42,0x602140d400298159c147]),0x2426020199c004,(natLimbs [0x15882,0xd40cc0c19b4004264188]),(natLimbs [0x42,0x54142a0839428159c0c7]),(natLimbs [0x82,0xc42c41940c1980a24247]),0x8224241580a04,0x1b182017c3,0x2d41240cc101ff4086,0x1415000c0e4102290086,0x202ec0902140c4,0x46402cc083,0x2021c14429c101f85,0x2020410c1422886740c6,(natLimbs [0x206,0x5066409408134c130087]),0x1410c100641fe0b05,0x1410c100641fe0b05]
private def triD8Page153 : Array Nat := #[(natLimbs [0xc1,0x4068041e4070c01c147]),0x20ae0a1c1046a80c5,0x20ae46881022c4,0x4104281c482ac1780c6,0x10ac422c148290a2c106,0x8144108281c780c5,(natLimbs [0x202181,0x441582842a00d8104108]),(natLimbs [0x42401d818c0,0xa00040004a80846780ca]),(natLimbs [0x206701541441280,0x8c08405810200466408b]),0x46441a00280817c4486,0x301581041042a8081286,0x13483241d8104,(natLimbs [0x68c1680e80,0x58004001ee810c0c42ca]),(natLimbs [0x182,0x60004a20102298130147]),(natLimbs [0xbc04501700,0x48ac82e4002cd000818a]),0x28230144ac4228110106,(natLimbs [0x204,0x30058048202cc1b20007]),0x20430042cc8201b20006,(natLimbs [0x1,0xd80c40cc0a8084640e87]),0x281e019c15c0081c5,0x281e018109c144,(natLimbs [0x42e81,0xcc0c40102c0a28144148]),(natLimbs [0x3b01,0xc4124008b081f0044048]),(natLimbs [0x20b,0x201e4102058154120187]),0xb0414c0c42e80e0206,(natLimbs [0xb102c42,0xe01c41980cc0e81140c9]),(natLimbs [0xb102,0xe01d80c4010228002b48]),(natLimbs [0x2ca40,0x44000b10460184180848]),(natLimbs [0xa102,0xc42cc0e80019901c4008]),(natLimbs [0x42,0xd40c1348b081f010c0c7]),(natLimbs [0x40,0x8b041020402c22e4147]),(natLimbs [0x20b006804601,0xd81d00d40402e406018a])]
private def triD8Page154 : Array Nat := #[(natLimbs [0x84,0x90184184002c82c41587]),(natLimbs [0x42701,0x300840441c8641042c48]),0x1bc40482428c1605,(natLimbs [0x41,0x840020101a8141084147]),(natLimbs [0x46,0x700d40b0048ac1604047]),(natLimbs [0x182,0x1a0ae020c081b10247]),0x424c080ac4668080e86,(natLimbs [0xad02141441,0xc0840680a064465810a]),0x6441042a8080af0206,(natLimbs [0x46540,0x84048ac8201360184108]),0x280482d4183,0x41c81a8041618045,0x241c8198043,(natLimbs [0x2cc2c,0x480441c08e03487c81c8])]
def triD8 : Array (Array Nat) := #[triD8Page0,triD8Page1,triD8Page2,triD8Page3,triD8Page4,triD8Page5,triD8Page6,triD8Page7,triD8Page8,triD8Page9,triD8Page10,triD8Page11,triD8Page12,triD8Page13,triD8Page14,triD8Page15,triD8Page16,triD8Page17,triD8Page18,triD8Page19,triD8Page20,triD8Page21,triD8Page22,triD8Page23,triD8Page24,triD8Page25,triD8Page26,triD8Page27,triD8Page28,triD8Page29,triD8Page30,triD8Page31,triD8Page32,triD8Page33,triD8Page34,triD8Page35,triD8Page36,triD8Page37,triD8Page38,triD8Page39,triD8Page40,triD8Page41,triD8Page42,triD8Page43,triD8Page44,triD8Page45,triD8Page46,triD8Page47,triD8Page48,triD8Page49,triD8Page50,triD8Page51,triD8Page52,triD8Page53,triD8Page54,triD8Page55,triD8Page56,triD8Page57,triD8Page58,triD8Page59,triD8Page60,triD8Page61,triD8Page62,triD8Page63,triD8Page64,triD8Page65,triD8Page66,triD8Page67,triD8Page68,triD8Page69,triD8Page70,triD8Page71,triD8Page72,triD8Page73,triD8Page74,triD8Page75,triD8Page76,triD8Page77,triD8Page78,triD8Page79,triD8Page80,triD8Page81,triD8Page82,triD8Page83,triD8Page84,triD8Page85,triD8Page86,triD8Page87,triD8Page88,triD8Page89,triD8Page90,triD8Page91,triD8Page92,triD8Page93,triD8Page94,triD8Page95,triD8Page96,triD8Page97,triD8Page98,triD8Page99,triD8Page100,triD8Page101,triD8Page102,triD8Page103,triD8Page104,triD8Page105,triD8Page106,triD8Page107,triD8Page108,triD8Page109,triD8Page110,triD8Page111,triD8Page112,triD8Page113,triD8Page114,triD8Page115,triD8Page116,triD8Page117,triD8Page118,triD8Page119,triD8Page120,triD8Page121,triD8Page122,triD8Page123,triD8Page124,triD8Page125,triD8Page126,triD8Page127,triD8Page128,triD8Page129,triD8Page130,triD8Page131,triD8Page132,triD8Page133,triD8Page134,triD8Page135,triD8Page136,triD8Page137,triD8Page138,triD8Page139,triD8Page140,triD8Page141,triD8Page142,triD8Page143,triD8Page144,triD8Page145,triD8Page146,triD8Page147,triD8Page148,triD8Page149,triD8Page150,triD8Page151,triD8Page152,triD8Page153,triD8Page154]
def triH8 : Array (Array Nat) := #[#[0x10280046200040000008,0x84000802484082896018,0x20020180140040022aa0,0x104f00000000000000,0x28bd000000000000000,0x0,0x35c0000000000000,0x89000092d00000000000,0x28,0xb4840000000000000000,0x0,0x8ca0,0x0,0x24b1000000030e,0xc4000000000000000000,0x70000000c1b800000020,0x81a2ca5000146,0x0,0xf0000a10c00080f207d0,0x3c7b0000000000091302,0x50b621308a0000000000,0x0,0x40000000000000000000,0x186,0x3099000344b0000000,0x301c0,0xfc100000000000000000,0x833,0x0,0x910400000000,0x93b80000000000000000,0x27800064480000000000],#[0x351894240009,0x0,0x1911b3c0000000,0x0,0x2863f3d800000000,0x0,0x81ac000,0x0,0x1c8b9194000000000000,0xa248000000,0x90a23c000a2680002140,0xe230c800001cec00010,0x3180000002426820800,0xc0400000000000000000,0x18f4000000000000003,0x3e370000000e01800000,0x0,0x407c000f1e0,0xc0b800000000,0x15351f510ac0403c400,0x34e900000000000000,0xf16029472caceb0,0x2413e1a44ff00,0x0,0x5f640400000000000000,0xb2d800000000000003c,0x481000000061c400,0x34ba00000000000000,0x0,0xcfc105a0bf000000000,0xf4a,0x205570800000000],#[0x20000000000000000000,0xf48c0000000000d20d0f,0x268b0000000,0x0,0xc00000000006345cd300,0x831,0x711c00000000000000,0x831d48f3000281200000,0x182,0xcc98000,0x0,0xe9200003424000000000,0xc5ed16,0xd800039170000000b2a4,0x4,0x13a800,0x38c00000000000000000,0xc,0x0,0x940002c600000000000,0x2cf49fef700034440001,0x9c000000000018,0x0,0x1e800000000000000801,0xe,0x1d07a0d3832000000000,0x50800000000000000000,0x70240003315,0x5000000000000001bb00,0x34330000000c2ecc4,0x43c00000000000000066,0x5d0000000b2980003],#[0x2d30000000000,0x8f7000000000004d9000,0x3,0x0,0x0,0x0,0x0,0x0,0x0,0x836f8610000000d398,0x1087000000033680,0xe40c00001daca2000000,0x14400000029330000000,0x38000000000000031022,0xe2474fe31,0x1ab43b80da089819000,0xa05f12a0000,0xdc0000000000a0780,0x2c31000000,0x802fccc0000000,0x71fc00000020530,0x1c0807700,0x4b300000000003c70000,0x4da27ccd5f4bc0000003,0x100ce2854,0x73b6007948800,0x28f500000000000000,0x44da8b5c1bf8c20,0x0,0x83a00000000000000000,0x47805ab3e78cb0003,0xd30c0],#[0x0,0x508400033270e2,0xf80000000000000191d0,0x71,0xa0bc000000,0x34b29c00010080000000,0x3c0501a800000009,0xe280c39000000,0x3459c230000000,0x0,0xccd00,0x624c0000000000000,0x6c00030ce00000000000,0x5000000000000000000c,0xe0b683,0x311a0003459,0x0,0x2ca3000000000,0x825a14a49b32dc000000,0xd11a0f800030620003,0x0,0x70ac0000000000c1cc00,0x29040000000000003e,0xd050,0x2515000000000,0x0,0xdfd0388be00000000000,0x3d0c0000c,0x14360000000000000,0x1b400000030de0000000,0x5800091738d40000af52,0x28dd000000000000afa2],#[0x0,0x715800000038b40000,0x0,0xa3f40000000000000000,0x110a0000000,0x57000390000000000,0x192400030e5000000000,0x53840000000814000,0x1cf12400000000000000,0x949a4e7000000000021,0x0,0x2154b0e3480000000000,0xe12800000000000,0x80000002808000000000,0x33e,0x80c0000a1300000002,0xe450000000000000000,0x0,0xe2ac000,0xac000000181800000000,0x20ac0002519000002994,0x248e000,0x646c,0x80000000a12000000000,0x1f1888a06c0000003cb,0xc30487400008d0,0x0,0x341500,0x180f000,0x40f6c792236a950000,0x5b218000000000000000,0x80a903f00014d60001d3],#[0x0,0x2c9800000000002cc00,0x2caa0001403000000000,0x0,0x2a110dc2e40000000,0x112e00000,0x638000,0x284400003d2c00018e8,0x94000000000000000006,0xf418000000000004,0x8c8000352902b4000000,0x2,0x8a214e4a4c400000000,0x63bc0000000000144000,0x4fb0000000f0eeca4,0x13700000,0x3495000241d000247200,0x0,0x0,0xe74c84970002c2700000,0x9d3c9000050448a]]
private def triD9Page0 : Array Nat := #[0x4fb7644010,0x4f97018c21,0x4f77648421,0x4df764c431,0x4bf7650441,0x47f7654451,0x4dc7358910,0x6bd640c810,0x4fd760c810,0x6be640c810,0x4fd7610810,0x4fd7610c10,0x6bd6414810,0x4fd7614810,0x6bd6414c10,0x4fd7614c10,0x6bd6448410,0x6be6448410,0x4ff7648410,0x57c754c410,0x6bd644c410,0x6be644c410,0x57f754c410,0x4ff764c410,0x5bc744c810,0x6bd644c810,0x6ee624c810,0x6de634c810,0x6be644c810,0x5fb704c810,0x5f7714c810,0x5bf744c810]
private def triD9Page1 : Array Nat := #[0x4ff764c810,0x4ff7650410,0x5f77150810,0x4ff7650810,0x5fb7050c10,0x4ff7650c10,0x6be6454410,0x4ff7654410,0x6ee6254810,0x6be6454810,0x5f77154810,0x4ff7654810,0x6de6354c10,0x6be6454c10,0x4ff7654c10,0x4fc7358810,0x6ed628c810,0x6bd648c810,0x4fd768c810,0x6be648c810,0x4fd7690810,0x4fd7690c10,0x6ed6294810,0x4fd7694810,0x6be6494810,0x4fd7694c10,0x6de6394c10,0x6be6494c10,0x4fd7695010,0x4fe7398410,0x4fe7398810,0x6bd64c8410]
private def triD9Page2 : Array Nat := #[0x4fd76c8410,0x6be64c8410,0x6bd64cc410,0x4fd76cc410,0x6be64cc410,0x6bd64cc810,0x4fd76cc810,0x6de63cc810,0x6be64cc810,0x4fd76d0410,0x4fd76d0810,0x4fd76d0c10,0x6bd64d4410,0x4fd76d4410,0x6bd64d4810,0x4fd76d4810,0x6bd64d4c10,0x4fd76d4c10,0x4fd76d5010,0x4fd7610c21,0x4fd7018c21,0x4fe7318c21,0x4ff7648421,0x57c754c421,0x57f754c421,0x4ff764c421,0x4ff7650421,0x6de6350c21,0x5ef7250c21,0x4ff7650c21,0x4ff7654421,0x4fc7358021]
private def triD9Page3 : Array Nat := #[0x4fd7690c21,0x6de6390c21,0x5f57195021,0x4fd7695021,0x4fe7398421,0x4fd7098c21,0x4fd76cc421,0x4fd76d0421,0x4fd76d0c21,0x4fd76d4421,0x4fd7608430,0x6f5610c430,0x5f9700c430,0x4fd7610430,0x5f97010c30,0x4fd7614430,0x5dc7348430,0x6f66148430,0x5fb7048430,0x4ff7648430,0x5dc7350430,0x6f66150430,0x5fb7050430,0x4ff7650430,0x5dc7354430,0x6f66154430,0x4ff7654430,0x6f56188430,0x4fd7688430,0x6f56190430,0x4fd7690430,0x5f97090c30]
private def triD9Page4 : Array Nat := #[0x6f56194430,0x4fd7694430,0x4fd7695030,0x5de7395030,0x5f970cc430,0x6f661cc430,0x4fd76d0430,0x4fd76d4430,0x5f5710c831,0x4fd7610831,0x5f57110c31,0x4fd7614831,0x5f57114c31,0x4ff7650431,0x4ff7650831,0x4ff7654431,0x5f77154831,0x4ff7654831,0x4ff7058831,0x4fd7690831,0x5f57190c31,0x4fd7694831,0x5f57194c31,0x4fd7695031,0x4fd7098831,0x5f571cc831,0x6ee62cc831,0x4fd76d0431,0x4fd76d0831,0x4fd76d4431,0x4fd76d4831,0x4fd76d5031]
private def triD9Page5 : Array Nat := #[0x4fd7608440,0x4fd760c440,0x4fd760c840,0x6f66148440,0x4ff7648440,0x6f6614c440,0x5fb704c440,0x57f754c440,0x4ff764c440,0x6ee624c840,0x6de634c840,0x4ff764c840,0x4ff7654440,0x4ff7654840,0x4ff7654c40,0x4fc7358440,0x4fc7358840,0x6f56188440,0x4fd7688440,0x6f5618c440,0x4fd768c440,0x6ed628c840,0x4fd768c840,0x4fd7694440,0x4fd7694840,0x4fd7694c40,0x4fe7398440,0x4fe7398840,0x4fd76c8440,0x4fd76cc440,0x4fd76cc840,0x6de63cc840]
private def triD9Page6 : Array Nat := #[0x4ff7654441,0x4ff7654841,0x4ff7654c41,0x4fc7358041,0x6bd4158041,0x4fc7358841,0x4ff7058841,0x4fd7694841,0x4fd7694c41,0x4fd7098841,0x4fe7398841,0x4fd7098c41,0x4ff7058443,0x4ff7058843,0x4fd7098443,0x4fd7098843,0x4ff7650851,0x4ff7650c51,0x57c7354451,0x4fc7358051,0x4fc7358851,0x4ff7058851,0x4fd7690851,0x4fd7690c51,0x4fd7098851,0x4fe7398851,0x4fd7098c51,0x4fc7358054,0x4fc7358454,0x4ff7058454,0x4fd7098454,0x4fe7398454]
private def triD9Page7 : Array Nat := #[0x4fd7098c54,0x4fe7608510,0x4fe760c510,0x6dc630c910,0x5f9700c910,0x5f6710c910,0x4fe760c910,0x6ef620c910,0x4fe7610510,0x5f97010910,0x5f67110910,0x4fe7610910,0x6ef6210910,0x6dc6310d10,0x5f67110d10,0x4fe7610d10,0x4fe7614510,0x5f97014910,0x4fe7614910,0x6ef6214910,0x6dc6314d10,0x5f67114d10,0x4fe7614d10,0x4fe7318910,0x5f47148110,0x4fc7648110,0x6dc634c110,0x5f4714c110,0x4fc764c110,0x5bc744c910,0x4fc764c910,0x5bf744c910]
private def triD9Page8 : Array Nat := #[0x5f47150110,0x4fc7650910,0x4fc7650d10,0x5f47154110,0x4fc7654910,0x4fc7654d10,0x4fc7358910,0x4ff7058910,0x4fe7688510,0x4fe768c510,0x6dc638c910,0x4fe768c910,0x4fe7690510,0x4fe7690910,0x4fe7690d10,0x4fe7694510,0x4fe7694910,0x4fe7694d10,0x5f67195110,0x4fe7695110,0x4fe7398910,0x4fd7098d10,0x4fe7398d10,0x5f671c8110,0x4fe76c8110,0x6ef62c8110,0x6dc63cc110,0x5f671cc110,0x6ec62cc910,0x4fe76cc910,0x5f671d0110,0x6ec62d0910]
private def triD9Page9 : Array Nat := #[0x4fe76d0910,0x6dc63d0d10,0x4fe76d0d10,0x5f671d4110,0x6ec62d4910,0x4fe76d4910,0x6dc63d4d10,0x4fe76d4d10,0x4fe76d5110,0x4fe73d8910,0x4fe760c521,0x4fe7610521,0x4fe7610d21,0x4fe7614521,0x4fd7018d21,0x4fc7650d21,0x4fe768c521,0x4fe7690521,0x4fe7690d21,0x4fe7694521,0x4fe7695121,0x4fd7098d21,0x4fe7398d21,0x4fe76d0d21,0x4fe73d8121,0x5f97008530,0x5de7308530,0x4fe7608530,0x6f76108530,0x4fe7610530,0x5de7314530,0x4fe7614530]
private def triD9Page10 : Array Nat := #[0x4fc7648530,0x5dc7350130,0x4fc7650530,0x4fc7654530,0x6ec6288530,0x4fe7688530,0x4fe7690530,0x4fe7694530,0x4fe7695130,0x5de73d0130,0x4fe76d0530,0x4fe76d4530,0x4fe7610531,0x67f6510531,0x5de7310931,0x4fe7610931,0x6ef6210931,0x67f6510931,0x4fe7614531,0x5de7314931,0x4fe7614931,0x4fd7018931,0x67c6550931,0x4fc7650931,0x4fc7654931,0x67c6590531,0x4fe7690531,0x67c6590931,0x4fe7690931,0x4fe7694531,0x4fe7694931,0x4fe7695131]
private def triD9Page11 : Array Nat := #[0x6ec62d0931,0x4fe76d0931,0x67f65d0931,0x4fe76d4931,0x5de73d5131,0x4fe76d5131,0x4fd70d8931,0x5f97008540,0x4fe7608540,0x6f76108540,0x6ef6208540,0x6dc630c540,0x4fe760c540,0x6dc630c940,0x4fe760c940,0x4fe7614540,0x4fe7614940,0x4fe7614d40,0x4fe7318540,0x4fe7318940,0x4fc7648540,0x57c754c540,0x4fc764c540,0x4fc764c940,0x6ec6288540,0x4fe7688540,0x6dc638c540,0x4fe768c540,0x6dc638c940,0x4fe768c940,0x6f461c8540,0x4fe76c8540]
private def triD9Page12 : Array Nat := #[0x4fe76cc540,0x4fe76cc940,0x4fe76d4540,0x4fe76d4940,0x4fe76d4d40,0x4fe73d8540,0x4fe73d8940,0x4fe7614541,0x4fe7614d41,0x4fd7018941,0x4fe7318941,0x4fd7018d41,0x4fe76d4941,0x4fe76d4d41,0x4fe73d8141,0x4fd70d8941,0x4fe73d8941,0x4fd7018543,0x4fd7018943,0x4fd70d8543,0x4fd70d8943,0x4fe7610d51,0x4fd7018951,0x4fe7318951,0x4fd7018d51,0x4fe76d0951,0x4fe76d0d51,0x4fe73d8151,0x4fd70d8951,0x4fe73d8951,0x4fd7018554,0x4fe7318554]
private def triD9Page13 : Array Nat := #[0x4fd7018d54,0x4fe73d8154,0x4fd70d8554,0x4fe73d8554,0x5f9700ca10,0x4fd760ca10,0x5f97010a10,0x4fd7610a10,0x4fd7610e10,0x5f97014a10,0x4fd7614a10,0x4fd7614e10,0x5f4714ca10,0x5bc744ca10,0x5bf744ca10,0x4ff764ca10,0x5f47150a10,0x4ff7650a10,0x4ff7650e10,0x5f47154a10,0x4ff7654a10,0x4ff7654e10,0x4fc7358a10,0x4fd768ca10,0x4fd7690a10,0x4fd7690e10,0x4fd7694a10,0x4fd7694e10,0x4fd7695210,0x4fe7398a10,0x4fd76cca10,0x4fd76d0a10]
private def triD9Page14 : Array Nat := #[0x4fd76d0e10,0x4fd76d4a10,0x4fd76d4e10,0x4fd76d5210,0x4fd7610e21,0x4fd7614e21,0x4fd7018e21,0x57c754c621,0x57f754c621,0x5ec7250e21,0x4ff7650e21,0x4ff7654e21,0x4fc7358221,0x4fd7690e21,0x4fd7694e21,0x4fd7695221,0x4fd7098e21,0x4fd76d0e21,0x4fd76d4e21,0x4fd76d5221,0x5ee72d5221,0x5f97008630,0x4fd7608630,0x4fd7610630,0x4fd7614630,0x5dc7348630,0x4ff7648630,0x5dc7350630,0x4ff7650630,0x5dc7354630,0x4ff7654630,0x4fd7688630]
private def triD9Page15 : Array Nat := #[0x4fd7690630,0x4fd7694630,0x4fd7695230,0x5de7395230,0x4fd76d0630,0x4fd76d4630,0x4fd7610a31,0x4fd7614a31,0x4ff7650a31,0x4ff7654a31,0x4ff7058a31,0x4fd7690a31,0x4fd7694a31,0x4fd7695231,0x4fd7098a31,0x4fd76d0a31,0x4fd76d4a31,0x4fd76d5231,0x5f97008640,0x4fd7608640,0x4fd760c640,0x4fd760ca40,0x4fd7614640,0x4fd7614a40,0x4fd7614e40,0x4ff7648640,0x57c754c640,0x4ff764c640,0x4ff764ca40,0x4fc7358640,0x4fc7358a40,0x4fd7688640]
private def triD9Page16 : Array Nat := #[0x4fd768c640,0x4fd768ca40,0x4fe7398640,0x4fe7398a40,0x4fd76c8640,0x4fd76cc640,0x4fd76cca40,0x4fd76d4640,0x4fd76d4a40,0x4fd76d4e40,0x4fd7614e41,0x4fc7358241,0x6bf4158241,0x4fc7358a41,0x4ff7058a41,0x4fd7098a41,0x4fe7398a41,0x4fd7098e41,0x4fd76d4a41,0x4fd76d4e41,0x4ff7058643,0x4ff7058a43,0x4fd7098643,0x4fd7098a43,0x4fd7610e51,0x4fc7358251,0x4fc7358a51,0x4ff7058a51,0x4fd7098a51,0x4fe7398a51,0x4fd7098e51,0x4fd76d0a51]
private def triD9Page17 : Array Nat := #[0x4fd76d0e51,0x57e73d4651,0x4fc7358254,0x4fc7358654,0x4ff7058654,0x4fc7358a54,0x4ff7058a54,0x4fd7098654,0x4fe7398654,0x4fd7098a54,0x4fe7398a54,0x4fd7098e54,0x5f5710cb10,0x4fd760cb10,0x5f57110b10,0x4fd7610b10,0x5f57110f10,0x4fd7610f10,0x4fd7614b10,0x5f57114f10,0x4fd7614f10,0x4fe7318b10,0x6de634c310,0x5f7714c310,0x57c754c710,0x57f754c710,0x5bc744cb10,0x5fb704cb10,0x5bf744cb10,0x4ff764cb10,0x5f77150310,0x4ff7650b10]
private def triD9Page18 : Array Nat := #[0x5fb7050f10,0x4ff7650f10,0x5f77154310,0x4ff7654b10,0x4ff7654f10,0x4fc7358b10,0x4fd768cb10,0x4fd7690b10,0x4fd7690f10,0x4fd7694b10,0x4fd7694f10,0x5f57195310,0x4fd7695310,0x4fe7398b10,0x5f571c8310,0x5f571cc310,0x6de63cc310,0x4fd76ccb10,0x5f571d0310,0x4fd76d0b10,0x4fd76d0f10,0x5f571d4310,0x4fd76d4b10,0x4fd76d4f10,0x4fd76d5310,0x4fd7608730,0x5de7308730,0x4fe7608730,0x6f5610c730,0x5f9700c730,0x4fd7610730,0x4fe7610730]
private def triD9Page19 : Array Nat := #[0x5f97010f30,0x4fd7614730,0x5de7314730,0x4fe7614730,0x6f56118730,0x6bd6419330,0x4fc7648730,0x5fb7048730,0x4ff7648730,0x5dc7350330,0x4fc7650730,0x5fb7050730,0x4ff7650730,0x4fc7654730,0x4ff7654730,0x4fd7688730,0x4fe7688730,0x4fd7690730,0x4fe7690730,0x5f97090f30,0x4fd7694730,0x4fe7694730,0x4fd7695330,0x4fe7695330,0x6f76198730,0x5f970cc730,0x6f661cc730,0x5de73d0330,0x4fd76d0730,0x4fe76d0730,0x4fd76d4730,0x4fe76d4730]
private def triD9Page20 : Array Nat := #[0x57d75d9330,0x57e75d9330,0x4fd7610b31,0x5de7310b31,0x5f67110f31,0x4fd7614b31,0x5de7314b31,0x5f67114f31,0x4ff7650b31,0x5f47154b31,0x4ff7654b31,0x4ff7058b31,0x4fd7690b31,0x5f67190f31,0x4fd7694b31,0x5f67194f31,0x4fd7695331,0x4fd7098b31,0x5f671ccb31,0x4fd76d0b31,0x4fd76d4b31,0x4fd76d5331,0x5de73d5331,0x4fd7608740,0x4fd760c740,0x4fd760cb40,0x4ff7648740,0x5fb704c740,0x57f754c740,0x4ff764c740,0x4ff764cb40,0x4ff7654740]
private def triD9Page21 : Array Nat := #[0x4ff7654b40,0x4ff7654f40,0x4fc7358740,0x4fc7358b40,0x4fd7688740,0x4fd768c740,0x4fd768cb40,0x4fd7694740,0x4fd7694b40,0x4fd7694f40,0x4fe7398740,0x4fe7398b40,0x4fd76c8740,0x4fd76cc740,0x4fd76ccb40,0x4ff7654f41,0x4fc7358341,0x4fc7358b41,0x4ff7058b41,0x4fd7694f41,0x4fd7098b41,0x4fe7398b41,0x4fd7098f41,0x4ff7058743,0x4ff7058b43,0x4fd7098743,0x4fd7098b43,0x4ff7650f51,0x4fc7358351,0x4fc7358b51,0x4ff7058b51,0x4fd7690f51]
private def triD9Page22 : Array Nat := #[0x4fd7098b51,0x4fe7398b51,0x4fd7098f51,0x6fd760c810,0x7be4310810,0x6fe6310810,0x5fe7310810,0x5fe7210c10,0x6fe6314810,0x5fe7314810,0x5fe7214c10,0x5fe7215010,0x5fe7315010,0x7f83244010,0x7f84344010,0x7f85244010,0x7f85344010,0x7f85444010,0x7f95244010,0x7f95444010,0x7fa4244010,0x7fa5344010,0x7fb3244010,0x7fb4244010,0x5fc7348410,0x6fe6348410,0x5fc724c410,0x6fd624c410,0x5fc7250410,0x5fc7350410,0x6fd6250410,0x6fe6250410]
private def triD9Page23 : Array Nat := #[0x6fe6350410,0x5fc7350810,0x6fe6350810,0x5fc7250c10,0x5fc7254410,0x5fc7354410,0x6fe6254410,0x6fe6354410,0x5fc7354810,0x6fe6354810,0x5fc7254c10,0x5fc7255010,0x5fc7355010,0x6fc4358810,0x6fc5358810,0x6fc5458810,0x6fd4358810,0x6fd5358810,0x6fd5458810,0x6fe4358810,0x6ff4358810,0x5fe728c810,0x7bc4390810,0x6fe6390810,0x5fe7390810,0x5fe7290c10,0x6fe6394810,0x5fe7394810,0x5fe7294c10,0x5fe7295010,0x5fe7395010,0x6fc3298410]
private def triD9Page24 : Array Nat := #[0x6fc4298410,0x6fc4398410,0x6fc5298410,0x6fc5398410,0x6fc5498410,0x6fd4298410,0x6fd5298410,0x6fd5498410,0x6fe4298410,0x6fe4398410,0x6fe5398410,0x6ff3298410,0x6ff4298410,0x6fc4398810,0x6fc5398810,0x6fc5498810,0x6fd5498810,0x6fe4398810,0x6fe5398810,0x6fc5498c10,0x6fd5498c10,0x6fe63c8410,0x5fe73c8410,0x6fd62cc410,0x6fe62cc410,0x6fd62d0410,0x6fe63d0410,0x5fe72d0410,0x5fe73d0410,0x6fe63d0810,0x5fe73d0810,0x5fe72d0c10]
private def triD9Page25 : Array Nat := #[0x6fd62d4410,0x6fe62d4410,0x6fe63d4410,0x5fe73d4410,0x6fe63d4810,0x5fe73d4810,0x5fe72d4c10,0x5fe72d5010,0x5fe73d5010,0x5fd7010c21,0x5fd7610c21,0x5fd7015021,0x5fd7615021,0x5fe7315021,0x6fc5418c21,0x6fd5418c21,0x7f44348421,0x7f45348421,0x7f45448421,0x5fc7348421,0x7f55448421,0x7f64348421,0x6fe6348421,0x5ff7048421,0x5ff704c421,0x5fc7350421,0x6fe6350421,0x5ff7050421,0x5ff7050c21,0x5fc7354421,0x6fe6354421,0x5ff7054421]
private def triD9Page26 : Array Nat := #[0x5fc7355021,0x7be6455021,0x5ff7055021,0x5ff7655021,0x6fc4358021,0x6fc5458021,0x5fc7358021,0x6fc7358021,0x6fc7458021,0x6fd2158021,0x6fd3158021,0x6fd4158021,0x6fd4358021,0x6fd5158021,0x6fd5458021,0x6fd6358021,0x6fd6458021,0x6fe4358021,0x6fe6358021,0x6fe6458021,0x6ff3158021,0x6ff4158021,0x6ff4358021,0x6ff5158021,0x6ff7358021,0x6ff7458021,0x6fd6458c21,0x6fe6458c21,0x5ff7058c21,0x5fc7359021,0x6fe6559021,0x5ff7059021]
private def triD9Page27 : Array Nat := #[0x7f44388421,0x7f45388421,0x7f45488421,0x7f55488421,0x7f64388421,0x7dd6390c21,0x5fd7090c21,0x5fd7690c21,0x7de6390c21,0x5fd7095021,0x5fe7395021,0x6fd6398021,0x6fd6498021,0x6fe6398021,0x6fe6498021,0x5fe7398021,0x6fc4398421,0x6fc5398421,0x6fc5498421,0x6fd5498421,0x6fe4398421,0x6fc5498c21,0x6fd5498c21,0x6fd6498c21,0x6fe6498c21,0x5fe7399021,0x5fd70d0421,0x6fe63d0421,0x5fe73d0421,0x5fd70d0c21,0x6fe63d4421,0x5fe73d4421]
private def triD9Page28 : Array Nat := #[0x6fd7608430,0x6fe6308430,0x6fd620c430,0x6fe620c430,0x5fe720c430,0x6fd6210430,0x6fe6210430,0x6fe6310430,0x5fe7210430,0x5fe7110c30,0x5fe7210c30,0x77e5314430,0x6fe6214430,0x6fe6314430,0x5fe7214430,0x5fe7115030,0x6fe6348430,0x5fc7250430,0x6fd6250430,0x6fe6250430,0x6fe6350430,0x5fc7254430,0x6fe6254430,0x6fe6354430,0x5fc7155030,0x6fc4358430,0x6fc5358430,0x6fc5458430,0x6fd5458430,0x6fe5358430,0x6fe6388430,0x5fe7188430]
private def triD9Page29 : Array Nat := #[0x6fd6290430,0x6fe6390430,0x5fe7290430,0x5fe7190c30,0x5fe7290c30,0x77c5394430,0x6fd6294430,0x6fe6294430,0x6fe6394430,0x5fe7294430,0x5fe7195030,0x5fe7295030,0x6fc4398430,0x6fc5398430,0x6fc5498430,0x6fd5498430,0x6fe4398430,0x6fe5398430,0x6fc5498c30,0x6fd5498c30,0x6fd7198c30,0x6fd7498c30,0x6fe7198c30,0x6fe7498c30,0x6fd62cc430,0x6fe62cc430,0x5fe72cc430,0x6fd62d0430,0x6fe63d0430,0x5fe72d0430,0x6fd62d4430,0x6fe62d4430]
private def triD9Page30 : Array Nat := #[0x6fe63d4430,0x5fe72d4430,0x5fd7010831,0x5fd7610831,0x7be4310831,0x5fd7010c31,0x5fd7210c31,0x5fe7210c31,0x77d5214831,0x5fd7014831,0x5fd7614831,0x6fe6314831,0x5fd7014c31,0x5fd7214c31,0x5fe7214c31,0x7bd6415031,0x77d6515031,0x5fd7015031,0x5fd7215031,0x5fd7615031,0x5fe7215031,0x7dc524c431,0x7dc544c431,0x7dd524c431,0x7dd544c431,0x7de424c431,0x7df424c431,0x5fc7250431,0x6fd6250431,0x6fe6250431,0x5ff7050431,0x5ff7250431]
private def triD9Page31 : Array Nat := #[0x7be6450831,0x5ff7050831,0x5ff7650831,0x5fc7254431,0x6fe6254431,0x5ff7054431,0x6fe6354831,0x77e6554831,0x5ff7054831,0x5ff7654831,0x5fc7255031,0x5ff7055031,0x5ff7255031,0x5ff7655031,0x6fc3258031,0x6fc4258031,0x6fc4358031,0x6fc5258031,0x6fc5358031,0x6fc5458031,0x5fc7258031,0x6fc7258031,0x6fc7458031,0x6fc7558031,0x6fd4158031,0x6fd4258031,0x6fd5158031,0x6fd5258031,0x6fd5458031,0x6fd6258031,0x6fd6458031,0x6fd6558031]
private def triD9Page32 : Array Nat := #[0x6fe4258031,0x6fe4358031,0x6fe5258031,0x6fe5358031,0x6fe6258031,0x6fe6358031,0x6fe6458031,0x6fe6558031,0x6ff3258031,0x6ff4158031,0x6ff4258031,0x6ff5158031,0x6ff5258031,0x5ff7258031,0x6ff7258031,0x6ff7458031,0x6ff7558031,0x6fc4358831,0x6fc5358831,0x6fc5458831,0x6fd5458831,0x6fd6458831,0x6fd6558831,0x6fe4358831,0x6fe6258831,0x6fe6458831,0x6fe6558831,0x5ff7058831,0x5fc7259031,0x6fe6359031,0x6fe6559031,0x5ff7059031]
private def triD9Page33 : Array Nat := #[0x5ff7259031,0x5fc7259431,0x6fe6359431,0x5ff7059431,0x7bc4390831,0x5fd7090831,0x5fd7690831,0x6fe6390831,0x7bf4290831,0x5fd7090c31,0x5fd7290c31,0x5fe7290c31,0x5fd7094831,0x6fe6394831,0x5fd7094c31,0x5fd7294c31,0x5fe7294c31,0x5fd7095031,0x5fd7295031,0x5fe7295031,0x6fd6498031,0x6fd6598031,0x5fd7298031,0x6fe6298031,0x6fe6498031,0x6fe6598031,0x5fe7298031,0x6fc4398831,0x6fc5398831,0x6fc5498831,0x6fd5498831,0x6fd6498831]
private def triD9Page34 : Array Nat := #[0x6fd6598831,0x5fd7098831,0x6fe4398831,0x6fe5398831,0x6fe6498831,0x6fe6598831,0x6fc5498c31,0x6fd5498c31,0x6fd6599031,0x5fd7099031,0x5fd7299031,0x5fe7299031,0x5fd7299431,0x6fe6399431,0x7dc52cc431,0x7dc54cc431,0x7dd52cc431,0x7dd54cc431,0x6fd62cc431,0x7de42cc431,0x6fe62cc431,0x7df42cc431,0x5fd70cc831,0x6fd62d0431,0x5fd70d0431,0x5fd72d0431,0x5fe72d0431,0x7bd64d0831,0x5fd70d0831,0x5fd76d0831,0x6fe63d0831,0x6fd62d4431]
private def triD9Page35 : Array Nat := #[0x5fd72d4431,0x6fe62d4431,0x5fd70d4831,0x6fe63d4831,0x5fd70d5031,0x5fd72d5031,0x5fe72d5031,0x6fe6308440,0x5fe7308440,0x6fd620c440,0x6fd760c440,0x6fe620c440,0x5fe710c840,0x5fc7348440,0x6fe6348440,0x6fd624c440,0x5fc714c840,0x5fc7354440,0x6fe6254440,0x6fe6354440,0x5fc7154840,0x5fc7354840,0x6fe6354840,0x5fc7154c40,0x6fc3258440,0x6fd3258440,0x6fd5258440,0x6fd5358440,0x6fe3258440,0x6fe5258440,0x6fe5358440,0x6ff3258440]
private def triD9Page36 : Array Nat := #[0x6fd5358840,0x6fe6388440,0x5fe7388440,0x6fd628c440,0x5fe718c440,0x5fe718c840,0x6fd6294440,0x6fe6294440,0x6fe6394440,0x5fe7394440,0x6fe6394840,0x5fe7194840,0x5fe7394840,0x5fe7194c40,0x6fc3298440,0x6fd5298440,0x6fe5398440,0x6ff3298440,0x6fe5398840,0x6fe63c8440,0x5fe73c8440,0x6fd62cc440,0x6fe62cc440,0x5fe71cc840,0x5fc7254441,0x5fc7354441,0x6fe6254441,0x5ff7054441,0x5fc7354841,0x6fe6354841,0x5ff7054841,0x5fc7254c41]
private def triD9Page37 : Array Nat := #[0x5ff7054c41,0x5ff7254c41,0x6fc7258041,0x6fc7358041,0x6fd5158041,0x6fd5258041,0x6fd5358041,0x6fe5258041,0x6fe5358041,0x6ff7258041,0x6ff7358041,0x6ff7558041,0x6fd5358841,0x5fd7094841,0x6fe6394841,0x5fe7394841,0x5fd7094c41,0x5fd7294c41,0x5fe7294c41,0x6fe5398841,0x6fc7158043,0x6fc7258043,0x6fe5358043,0x6ff7158043,0x6ff7258043,0x6ff7558043,0x6fe5358443,0x5fd7094c43,0x5fd7194c43,0x5fd7294c43,0x5fe7194c43,0x5fe7294c43]
private def triD9Page38 : Array Nat := #[0x6fe5398443,0x6fe5398843,0x5fc7350851,0x6fe6350851,0x5ff7050851,0x5fc7250c51,0x5ff7050c51,0x6fc7258051,0x6fc7358051,0x6fd4258051,0x6fd4358051,0x6fe4258051,0x6fe4358051,0x6ff7258051,0x6ff7358051,0x6ff7458051,0x6fd4358851,0x6fe4358851,0x5fd7090851,0x6fe6390851,0x5fe7390851,0x5fd7090c51,0x5fe7290c51,0x6fe4398851,0x6fc6308510,0x5fe7308510,0x6fc620c510,0x5fd720c510,0x5fe720c510,0x6ff620c510,0x7ec620c910,0x7dc630c910]
private def triD9Page39 : Array Nat := #[0x5fc760c910,0x7dd320c910,0x7f9700c910,0x7f5710c910,0x6fd760c910,0x7fa700c910,0x7f6710c910,0x5fe730c910,0x5fe760c910,0x6fe760c910,0x7df320c910,0x7ef620c910,0x7df630c910,0x6fc6210510,0x6fc6310510,0x5fe7210510,0x6ff6210510,0x6fc6310910,0x7be4310910,0x5fe7310910,0x7dc6310d10,0x5fd7210d10,0x5fe7210d10,0x5fe7610d10,0x7df6310d10,0x7bf6410d10,0x6fc6214510,0x6fc6314510,0x5fd7214510,0x77e5314510,0x5fe7214510,0x5fe7314510]
private def triD9Page40 : Array Nat := #[0x7ec6214910,0x6fc6314910,0x77d5214910,0x6fe6314910,0x5fe7314910,0x5fe7614910,0x7ef6214910,0x77f6514910,0x7dc6314d10,0x5fd7214d10,0x5fe7214d10,0x5fe7614d10,0x7df6314d10,0x77f6514d10,0x5fd7215110,0x5fe7215110,0x5fe7315110,0x5fe7615110,0x7bf6415110,0x77f6515110,0x6fc4318910,0x6fc5318910,0x6fc5418910,0x6fc6318910,0x6fc6418910,0x6fc6518910,0x6fd5418910,0x6fe4318910,0x6fe5318910,0x5fe7318910,0x6ff6218910,0x6ff6418910]
private def triD9Page41 : Array Nat := #[0x6ff6518910,0x6fc5418d10,0x6fc6418d10,0x6fc6518d10,0x6fd5418d10,0x6fd7018d10,0x5fd7218d10,0x6fd7218d10,0x6fd7418d10,0x6fd7518d10,0x5fe7218d10,0x6fe7218d10,0x6fe7418d10,0x6fe7518d10,0x6ff6418d10,0x6ff6518d10,0x5fe7219110,0x6ff6019110,0x6ff6519110,0x5fd7219510,0x5fe7219510,0x5fe7319510,0x6fc6348110,0x5fc724c110,0x6ff624c110,0x5ff724c110,0x5fc764c910,0x6fc6350110,0x5fc7250110,0x5fc7350110,0x6ff6250110,0x5ff7250110]
private def triD9Page42 : Array Nat := #[0x6fc6350910,0x5fc7350910,0x5fc7250d10,0x5fc7650d10,0x5ff7250d10,0x6fc6254110,0x6fc6354110,0x5fc7254110,0x5fc7354110,0x77f5254110,0x6ff6254110,0x5ff7254110,0x6fc6354910,0x5fc7354910,0x5fc7654910,0x6fe6354910,0x5fc7254d10,0x5fc7654d10,0x5ff7254d10,0x5fc7255110,0x5fc7355110,0x5fc7655110,0x5ff7255110,0x6fc4358910,0x6fc5458910,0x6fd4358910,0x6fd5458910,0x6fc6388510,0x5fe7388510,0x5fd728c510,0x5fe728c510,0x6ff628c510]
private def triD9Page43 : Array Nat := #[0x7dc638c910,0x5fe728c910,0x5fe768c910,0x7df328c910,0x6fc6390510,0x5fd7290510,0x5fe7390510,0x6ff6290510,0x7bc4390910,0x6fc6390910,0x7bc6490910,0x6fe6390910,0x5fe7390910,0x5fe7690910,0x7bf4290910,0x5fd7290d10,0x5fe7290d10,0x77c5394510,0x6fc6294510,0x6fc6394510,0x5fd7294510,0x5fe7294510,0x5fe7394510,0x6ff6294510,0x6fc6394910,0x77c6594910,0x6fe6394910,0x5fe7394910,0x5fe7694910,0x77c6594d10,0x5fd7294d10,0x5fe7294d10]
private def triD9Page44 : Array Nat := #[0x5fe7694d10,0x5fd7295110,0x5fe7295110,0x5fe7395110,0x6fc4398910,0x6fc5398910,0x6fc5498910,0x6fd5498910,0x6fe5398910,0x6fc5498d10,0x6fd5498d10,0x7f832c4110,0x7f843c4110,0x7f852c4110,0x7f853c4110,0x7f854c4110,0x6fc62c4110,0x6fc63c4110,0x7f952c4110,0x7f954c4110,0x7fa42c4110,0x7fa53c4110,0x7fb32c4110,0x7fb42c4110,0x6ff62c4110,0x6fc63c8110,0x5fe73c8110,0x6fc62cc110,0x5fd72cc110,0x5fe72cc110,0x6ff62cc110,0x7ec62cc910]
private def triD9Page45 : Array Nat := #[0x5fc76cc910,0x5fe76cc910,0x7ef62cc910,0x6fc62d0110,0x6fc63d0110,0x5fd72d0110,0x5fe72d0110,0x5fe73d0110,0x6ff62d0110,0x7ec62d0910,0x6fc63d0910,0x6fe63d0910,0x5fe73d0910,0x5fe76d0910,0x7ef62d0910,0x5fd72d0d10,0x5fe72d0d10,0x6fc62d4110,0x6fc63d4110,0x77d52d4110,0x5fd72d4110,0x5fe72d4110,0x5fe73d4110,0x6ff62d4110,0x7ec62d4910,0x6fc63d4910,0x6fe63d4910,0x5fe73d4910,0x5fe76d4910,0x7ef62d4910,0x7dc63d4d10,0x5fd72d4d10]
private def triD9Page46 : Array Nat := #[0x5fe72d4d10,0x5fe76d4d10,0x5fd72d5110,0x5fe72d5110,0x5fe73d5110,0x6fc43d8910,0x6fc53d8910,0x6fc54d8910,0x6fc63d8910,0x6fc64d8910,0x6fc65d8910,0x6fd43d8910,0x6fd53d8910,0x6fd54d8910,0x6fe43d8910,0x5fe73d8910,0x6ff43d8910,0x6ff63d8910,0x6ff64d8910,0x6ff65d8910,0x6fc64d8d10,0x6fc65d8d10,0x5fd72d8d10,0x5fe72d8d10,0x6ff64d8d10,0x6ff65d8d10,0x6fc65d9110,0x5fd72d9110,0x5fe73d9110,0x6ff60d9110,0x5fd72d9510,0x5fe72d9510]
private def triD9Page47 : Array Nat := #[0x5fe73d9510,0x6ff60d9510,0x5fd700c521,0x6fc6310521,0x5fd7010521,0x5fd7010d21,0x5fe7610d21,0x7bf6410d21,0x6fc6314521,0x5fd7014521,0x77e5314521,0x5fe7314521,0x5fd7015121,0x5fe7315121,0x5fe7615121,0x6fc6318121,0x6fc6418121,0x5fe7318121,0x6ff6318121,0x6ff6418121,0x6fc5418d21,0x6fc6418d21,0x6fd5418d21,0x5fd7018d21,0x6fd7018d21,0x6fd7418d21,0x6fe7018d21,0x6fe7418d21,0x6ff6418d21,0x5fd7019121,0x6ff6519121,0x5fc7650d21]
private def triD9Page48 : Array Nat := #[0x5ff7050d21,0x7bc6455121,0x5fc7355121,0x5fc7655121,0x5ff7055121,0x7ec4388521,0x7ec5388521,0x7ec5488521,0x7ed5488521,0x5fd708c521,0x6fc6390521,0x5fd7090521,0x5fe7390521,0x5fd7090d21,0x77c5394521,0x6fc6394521,0x5fd7094521,0x5fe7394521,0x5fd7095121,0x5fe7395121,0x6fc5498d21,0x6fd5498d21,0x5fd70d0d21,0x6fc31d8121,0x6fc41d8121,0x6fc43d8121,0x6fc51d8121,0x6fc54d8121,0x6fc63d8121,0x6fc64d8121,0x6fd43d8121,0x6fd54d8121]
private def triD9Page49 : Array Nat := #[0x6fe31d8121,0x6fe41d8121,0x6fe43d8121,0x6fe51d8121,0x6ff43d8121,0x6ff63d8121,0x6ff64d8121,0x6fc64d8d21,0x5fd70d8d21,0x6ff64d8d21,0x5fd70d9121,0x5fe73d9121,0x6fc6210530,0x5fd7210530,0x6ff6210530,0x6fc6214530,0x5fd7214530,0x5fd7115130,0x6fc5418530,0x6fd5418530,0x6fc7648530,0x6fc6150130,0x7bf4150130,0x6ff6150130,0x6ff6250130,0x5ff7150130,0x5ff7250130,0x6fc6250530,0x6ff6250530,0x5ff7250530,0x6fc6254530,0x5ff7254530]
private def triD9Page50 : Array Nat := #[0x5ff7155130,0x5fd7288530,0x5fd7290530,0x6ff6290530,0x6fc6294530,0x5fd7294530,0x6ff6294530,0x5fd7195130,0x5fd7295130,0x6fc61d0130,0x6fc62d0130,0x7bd41d0130,0x5fd71d0130,0x5fd72d0130,0x6ff61d0130,0x6ff62d0130,0x5fd72d0530,0x6ff62d0530,0x6fc62d4530,0x5fd72d4530,0x6ff62d4530,0x6fc54d8530,0x6fd54d8530,0x6fc6210531,0x5fd7010531,0x6ff6210531,0x5fd7010931,0x6fc6214531,0x5fd7014531,0x5fd7214531,0x5fd7014931,0x5fd7015131]
private def triD9Page51 : Array Nat := #[0x5fd7215131,0x6fc5418931,0x6fd5418931,0x5ff7050931,0x5ff7054931,0x5ff7055131,0x5ff7255131,0x5fd7090531,0x5fd7290531,0x6ff6290531,0x5fd7090931,0x6fc6294531,0x5fd7094531,0x5fd7294531,0x6ff6294531,0x5fd7094931,0x5fd7095131,0x5fd7295131,0x5fd70d0931,0x5fd70d4931,0x5fd70d5131,0x5fd72d5131,0x6fc41d8131,0x6fc42d8131,0x6fc51d8131,0x6fc52d8131,0x6fc54d8131,0x6fd42d8131,0x6fd52d8131,0x6fd54d8131,0x6fe41d8131,0x6fe42d8131]
private def triD9Page52 : Array Nat := #[0x6fe51d8131,0x6fe52d8131,0x6ff42d8131,0x6ff52d8131,0x6fc54d8931,0x6fd54d8931,0x6fc6308540,0x7ed2108540,0x5fe7108540,0x5fe7308540,0x7bf4108540,0x6fc620c540,0x7dd310c540,0x5fd720c540,0x5fe730c540,0x7be740c540,0x6fe760c540,0x7df310c540,0x7bf410c540,0x6ff620c540,0x5fd710c940,0x5fe710c940,0x5fe730c940,0x6fc6214540,0x6fc6314540,0x5fd7214540,0x5fe7314540,0x6fc6314940,0x5fd7114940,0x5fe7114940,0x5fe7314940,0x5fd7114d40]
private def triD9Page53 : Array Nat := #[0x5fd7214d40,0x5fe7114d40,0x6fc3218540,0x6fc5218540,0x6fc5318540,0x6ff3218540,0x6fc5318940,0x6fc6348540,0x5fc7348540,0x6fc7648540,0x7ee2148540,0x5fe7348540,0x6ff624c540,0x5ff724c540,0x5fc714c940,0x5ff714c940,0x6fc6388540,0x5fc7388540,0x5fd7288540,0x5fe7388540,0x7be7488540,0x6fe7688540,0x7ef2188540,0x7bf4188540,0x5fd728c540,0x5fe718c540,0x7df318c540,0x7bf418c540,0x6ff628c540,0x5fd718c940,0x5fe718c940,0x6fc63c8540]
private def triD9Page54 : Array Nat := #[0x5fe73c8540,0x6fc62cc540,0x5fd72cc540,0x6ff62cc540,0x5fd71cc940,0x5fe71cc940,0x7bc32d0540,0x7bd32d0540,0x7be32d0540,0x7bf32d0540,0x6fc61d4140,0x6fc62d4140,0x6fc63d4140,0x5fd71d4140,0x5fd72d4140,0x5fe71d4140,0x5fe73d4140,0x6ff61d4140,0x6ff62d4140,0x6fc62d4540,0x6fc63d4540,0x5fd72d4540,0x5fe73d4540,0x6ff62d4540,0x6fc63d4940,0x5fd71d4940,0x5fe71d4940,0x5fe73d4940,0x5fd71d4d40,0x5fd72d4d40,0x5fe71d4d40,0x6fc32d8540]
private def triD9Page55 : Array Nat := #[0x6fc52d8540,0x6fc53d8540,0x6fd32d8540,0x6fe32d8540,0x6ff32d8540,0x6ff52d8540,0x6ff53d8540,0x6fc53d8940,0x6fc6214541,0x6fc6314541,0x5fd7014541,0x5fd7214541,0x5fe7214541,0x5fe7314541,0x5fd7014d41,0x5fd7214d41,0x5fe7214d41,0x6fc5318941,0x6fd7018d41,0x6fd7218d41,0x6fe7018d41,0x6fe7218d41,0x6fe7518d41,0x6fc63d4941,0x5fd70d4941,0x5fe73d4941,0x5fd70d4d41,0x5fd72d4d41,0x5fe72d4d41,0x6fc51d8141,0x6fc53d8141,0x6ff52d8141]
private def triD9Page56 : Array Nat := #[0x6ff53d8141,0x6fc53d8941,0x6fd71d8143,0x6fd72d8143,0x6fe71d8143,0x6fe72d8143,0x6fe75d8143,0x5fd7010d51,0x5fe7210d51,0x6fc4318951,0x6fd7018d51,0x6fd7218d51,0x6fe7018d51,0x6fe7218d51,0x6fe7418d51,0x6fc63d0951,0x5fd70d0951,0x5fe73d0951,0x5fd70d0d51,0x5fe72d0d51,0x6fc43d8151,0x6ff42d8151,0x6ff43d8151,0x6fc43d8951,0x6ff43d8951,0x6fe6308610,0x5fe7308610,0x6fd620c610,0x6fe620c610,0x5fe720c610,0x7f9700ca10,0x6fd760ca10]
private def triD9Page57 : Array Nat := #[0x6fd6210610,0x6fe6210610,0x6fe6310610,0x5fe7210610,0x7be4310a10,0x6fe6310a10,0x5fe7310a10,0x5fe7210e10,0x77e5314610,0x6fe6214610,0x6fe6314610,0x5fe7214610,0x5fe7314610,0x6fe6314a10,0x5fe7314a10,0x5fe7214e10,0x5fe7215210,0x5fe7315210,0x5fc7350a10,0x6fe6350a10,0x5fc7250e10,0x5fc7354a10,0x6fe6354a10,0x5fc7254e10,0x5fc7255210,0x5fc7355210,0x6fc4358610,0x6fc5258610,0x6fc5358610,0x6fc5458610,0x6fd3258610,0x6fd4358610]
private def triD9Page58 : Array Nat := #[0x6fd5258610,0x6fd5358610,0x6fd5458610,0x6fe3258610,0x6fe4258610,0x6fe5258610,0x6fe5358610,0x6ff4258610,0x6ff5258610,0x6ff5358610,0x6fc4358a10,0x6fc5358a10,0x6fc5458a10,0x6fd4358a10,0x6fd5358a10,0x6fd5458a10,0x6fe4358a10,0x6ff4358a10,0x6fe6388610,0x5fe7388610,0x6fd628c610,0x5fe728c610,0x5fe728ca10,0x6fd6290610,0x6fe6390610,0x5fe7390610,0x7bc4390a10,0x6fe6390a10,0x5fe7390a10,0x5fe7290e10,0x77c5394610,0x6fd6294610]
private def triD9Page59 : Array Nat := #[0x6fe6294610,0x6fe6394610,0x5fe7294610,0x5fe7394610,0x6fe6394a10,0x5fe7394a10,0x5fe7294e10,0x5fe7295210,0x5fe7395210,0x6fc4398a10,0x6fc5398a10,0x6fc5498a10,0x6fd5498a10,0x6fe4398a10,0x6fe5398a10,0x6fc5498e10,0x6fd5498e10,0x6fd7298e10,0x6fd7498e10,0x6fd7598e10,0x6fe7298e10,0x6fe7498e10,0x6fe7598e10,0x7f832c4210,0x7f843c4210,0x7f852c4210,0x7f853c4210,0x7f854c4210,0x7f952c4210,0x7fa53c4210,0x7fb32c4210,0x7fb42c4210]
private def triD9Page60 : Array Nat := #[0x6fe63d0a10,0x5fe73d0a10,0x5fe72d0e10,0x6fe63d4a10,0x5fe73d4a10,0x5fe72d4e10,0x5fe72d5210,0x5fe73d5210,0x5fd700ca21,0x5fd7010a21,0x7be4310a21,0x6fe6310a21,0x5fe7310a21,0x7bd6410e21,0x5fd7010e21,0x5fd7610e21,0x5fd7014a21,0x6fe6314a21,0x5fd7014e21,0x5fd7614e21,0x7bd6415221,0x5fd7015221,0x5fd7615221,0x5fe7315221,0x6fc5418e21,0x6fd5418e21,0x5ff704c621,0x5fc7350621,0x6fe6350621,0x5ff7050621,0x5ff7050e21,0x5fc7354621]
private def triD9Page61 : Array Nat := #[0x6fe6354621,0x5ff7054621,0x5ff7054e21,0x5fc7355221,0x5ff7055221,0x5ff7655221,0x6fc3258221,0x6fc4258221,0x6fc4358221,0x6fc5258221,0x6fc5358221,0x6fc5458221,0x6fd3158221,0x6fd4158221,0x6fd4358221,0x6fd5158221,0x6fd5358221,0x6fd5458221,0x6fd6358221,0x6fd6458221,0x6fd6558221,0x6fe3258221,0x6fe4258221,0x6fe4358221,0x6fe5258221,0x6fe5358221,0x6fe6358221,0x6fe6458221,0x6fe6558221,0x6ff2158221,0x6ff3158221,0x6ff4158221]
private def triD9Page62 : Array Nat := #[0x6ff4358221,0x6ff5158221,0x6ff5358221,0x6fc4358a21,0x6fc5458a21,0x6fd4358a21,0x6fd5458a21,0x6fd6458e21,0x6fd6558e21,0x6fe6458e21,0x6fe6558e21,0x5ff7058e21,0x5fc7359221,0x6fe6559221,0x5ff7059221,0x5fc7359621,0x5ff7059621,0x5fd708ca21,0x7bc4390a21,0x5fd7090a21,0x6fe6390a21,0x5fe7390a21,0x5fd7090e21,0x5fd7690e21,0x7be6490e21,0x5fd7094a21,0x6fe6394a21,0x5fe7394a21,0x5fd7094e21,0x5fd7095221,0x5fe7395221,0x6fd6398221]
private def triD9Page63 : Array Nat := #[0x6fd6498221,0x6fd6598221,0x6fe6398221,0x6fe6498221,0x6fe6598221,0x5fe7398221,0x6fc4398621,0x6fc5498621,0x6fd5498621,0x6fe4398621,0x6fc5498e21,0x6fd5498e21,0x6fd6498e21,0x6fd6598e21,0x6fe6498e21,0x6fe6598e21,0x6fd6599221,0x5fd7099221,0x5fe7399221,0x7f554c8621,0x7f643c8621,0x6fe63c8621,0x5fd70d0621,0x6fe63d0621,0x5fe73d0621,0x5fd70d0e21,0x6fe63d4621,0x5fe73d4621,0x5fd70d4e21,0x5fd70d5221,0x5fe73d5221,0x6fd6210630]
private def triD9Page64 : Array Nat := #[0x6fe6210630,0x6fe6214630,0x6fd6250630,0x6fe6250630,0x6fe6254630,0x6fc5458630,0x6fd5458630,0x6fd6290630,0x6fd6294630,0x6fe6294630,0x6fc5498630,0x6fd5498630,0x6fd62d0630,0x6fd62d4630,0x6fe62d4630,0x5fd7010a31,0x5fd7014a31,0x5fd7015231,0x5fd7215231,0x6fd6250631,0x6fe6250631,0x5ff7050631,0x5ff7250631,0x5ff7050a31,0x6fe6254631,0x5ff7054631,0x5ff7054a31,0x5ff7055231,0x5ff7255231,0x6fc4258231,0x6fc5258231,0x6fc5458231]
private def triD9Page65 : Array Nat := #[0x6fc7258231,0x6fc7458231,0x6fc7558231,0x6fd4158231,0x6fd4258231,0x6fd5158231,0x6fd5258231,0x6fd5458231,0x6fe4258231,0x6fe5258231,0x6ff4158231,0x6ff4258231,0x6ff5158231,0x6ff5258231,0x6ff7258231,0x6ff7458231,0x6ff7558231,0x6fc5458a31,0x6fd5458a31,0x5fd7090a31,0x5fd7094a31,0x5fd7095231,0x5fd7295231,0x6fc4298631,0x6fc5298631,0x6fc5498631,0x6fd4298631,0x6fd5298631,0x6fd5498631,0x6fe4298631,0x6ff4298631,0x6fc5498a31]
private def triD9Page66 : Array Nat := #[0x6fd5498a31,0x7dc52cc631,0x7dc54cc631,0x7de42cc631,0x7df42cc631,0x6fd62d0631,0x5fd70d0631,0x5fd72d0631,0x5fd70d0a31,0x6fd62d4631,0x5fd72d4631,0x6fe62d4631,0x5fd70d4a31,0x5fd70d5231,0x5fd72d5231,0x5fc7308640,0x7f97008640,0x6fd7608640,0x6fe6308640,0x5fe7308640,0x6fd620c640,0x6fd760c640,0x6fe620c640,0x5fe720c640,0x6fd760ca40,0x5fe710ca40,0x6fe6214640,0x6fe6314640,0x5fe7214640,0x5fe7314640,0x6fe6314a40,0x5fe7114a40]
private def triD9Page67 : Array Nat := #[0x5fe7314a40,0x5fe7114e40,0x5fe7214e40,0x5fc7348640,0x6fe6348640,0x5fc724c640,0x6fd624c640,0x5fc714ca40,0x6fc3258640,0x6fc5258640,0x6fc5358640,0x6fd3258640,0x6fe3258640,0x6ff3258640,0x6ff5258640,0x6ff5358640,0x6fc5358a40,0x6fe6388640,0x5fe7188640,0x5fe7388640,0x6fd628c640,0x5fe718c640,0x5fe728c640,0x5fe718ca40,0x5fe728ca40,0x6fc3298640,0x6fc5298640,0x6fc5398640,0x6ff3298640,0x6fc5398a40,0x6fd7198e40,0x6fd7298e40]
private def triD9Page68 : Array Nat := #[0x6fe7198e40,0x6fe7298e40,0x6fe7598e40,0x6fe63c8640,0x5fe73c8640,0x6fd62cc640,0x6fe62cc640,0x5fe72cc640,0x5fe71cca40,0x6fd62d4640,0x6fe62d4640,0x6fe63d4640,0x5fe72d4640,0x5fe73d4640,0x6fe63d4a40,0x5fe71d4a40,0x5fe73d4a40,0x5fe71d4e40,0x5fe72d4e40,0x5fd7014e41,0x5fd7214e41,0x6fc5358241,0x6fc7258241,0x6fc7358241,0x6fc7558241,0x6ff5158241,0x6ff5258241,0x6ff5358241,0x6ff7258241,0x6ff7358241,0x6fc5358a41,0x6fc5398a41]
private def triD9Page69 : Array Nat := #[0x6fd62d4641,0x5fd72d4641,0x6fe63d4641,0x5fe73d4641,0x5fd70d4a41,0x6fe63d4a41,0x5fe73d4a41,0x5fd70d4e41,0x5fd72d4e41,0x5fd7010e51,0x5fd7210e51,0x5fe7210e51,0x6fc4358251,0x6fc7258251,0x6fc7358251,0x6fc7458251,0x6ff4258251,0x6ff4358251,0x6ff7258251,0x6ff7358251,0x6fc4358a51,0x6ff4358a51,0x6fc4398a51,0x5fd70d0a51,0x6fe63d0a51,0x5fe73d0a51,0x5fd70d0e51,0x5fd72d0e51,0x5fe72d0e51,0x7dd320cb10,0x7f5710cb10,0x6fd760cb10]
private def triD9Page70 : Array Nat := #[0x7f6710cb10,0x6fe760cb10,0x7df320cb10,0x6fc6310b10,0x7be4310b10,0x6fe6310b10,0x5fe7310b10,0x5fd7210f10,0x5fe7210f10,0x6fc6314b10,0x77d5214b10,0x6fe6314b10,0x5fe7314b10,0x5fd7214f10,0x5fe7214f10,0x5fd7215310,0x5fe7215310,0x5fe7315310,0x6fc4318b10,0x6fc5418b10,0x6fd5418b10,0x6fe4318b10,0x6fc5418f10,0x6fd5418f10,0x5fc7348710,0x5fc724c310,0x6fd624c310,0x5ff724c310,0x5fc724c710,0x5ff724c710,0x5fc7250310,0x5fc7350310]
private def triD9Page71 : Array Nat := #[0x6fd6250310,0x6fe6350310,0x5ff7250310,0x5fc7250710,0x5fc7350710,0x5ff7250710,0x6fc6350b10,0x5fc7350b10,0x6fe6350b10,0x5fc7250f10,0x5ff7250f10,0x5fc7254310,0x5fc7354310,0x6fd6254310,0x6fe6254310,0x6fe6354310,0x77f5254310,0x5ff7254310,0x5fc7254710,0x5fc7354710,0x6fc6354b10,0x5fc7354b10,0x6fe6354b10,0x5fc7254f10,0x5ff7254f10,0x5fc7255310,0x5fc7355310,0x5ff7255310,0x6fc4358b10,0x6fc5358b10,0x6fc5458b10,0x5fc7358b10]
private def triD9Page72 : Array Nat := #[0x6fd4358b10,0x6fd5358b10,0x6fd5458b10,0x6fe4358b10,0x6ff4358b10,0x5fc7258f10,0x5ff7258f10,0x5fc7259310,0x5fc7359310,0x5ff7259310,0x5fc7259710,0x5fc7359710,0x7df328cb10,0x7bc4390b10,0x6fc6390b10,0x6fe6390b10,0x5fe7390b10,0x7bf4290b10,0x5fd7290f10,0x5fe7290f10,0x6fe6394b10,0x5fe7394b10,0x5fd7294f10,0x5fe7294f10,0x5fd7295310,0x5fe7295310,0x5fe7395310,0x6fc4398b10,0x6fc5398b10,0x6fc5498b10,0x6fd5498b10,0x6fe4398b10]
private def triD9Page73 : Array Nat := #[0x6fe5398b10,0x5fe7398b10,0x6fc5498f10,0x6fd5498f10,0x5fd7299310,0x5fe7299310,0x5fe7399310,0x5fd7299710,0x5fe7399710,0x6fe63c8310,0x5fe73c8710,0x6fd62cc310,0x5fd72cc310,0x6fe62cc310,0x5fe72cc310,0x6fd62d0310,0x5fd72d0310,0x6fe62d0310,0x6fe63d0310,0x5fe72d0310,0x5fe73d0310,0x5fd72d0710,0x5fe72d0710,0x5fe73d0710,0x6fc63d0b10,0x6fe63d0b10,0x5fe73d0b10,0x5fd72d0f10,0x5fe72d0f10,0x77d52d4310,0x6fd62d4310,0x5fd72d4310]
private def triD9Page74 : Array Nat := #[0x6fe62d4310,0x6fe63d4310,0x5fe72d4310,0x5fe73d4310,0x5fd72d4710,0x5fe73d4710,0x6fe63d4b10,0x5fe73d4b10,0x5fd72d4f10,0x5fe72d4f10,0x5fd72d5310,0x5fe72d5310,0x5fe73d5310,0x7f52108730,0x7dd7308730,0x5fd7608730,0x6fd7608730,0x7f62108730,0x7de7308730,0x6fe7608730,0x5ff7608730,0x6fd620c730,0x5fd720c730,0x6fe620c730,0x5fe720c730,0x7bd4110730,0x6fd6210730,0x5fd7210730,0x5fd7610730,0x6fe6210730,0x5fe7210730,0x5fd7110f30]
private def triD9Page75 : Array Nat := #[0x5fd7210f30,0x5fe7110f30,0x5fe7210f30,0x77d5114730,0x5fd7214730,0x5fd7614730,0x77e5314730,0x6fe6214730,0x5fe7214730,0x7bd6415330,0x5fd7115330,0x5fd7615330,0x5fe7115330,0x6fd6118730,0x6fd6218730,0x6fd6418730,0x6fd6518730,0x5fd7218730,0x6fe6218730,0x6fe6418730,0x6fe6518730,0x5fe7218730,0x6fd6519330,0x5fd7119330,0x5fd7219330,0x5fe7119330,0x5fe7219330,0x7f87048730,0x6fc7648730,0x5fd7648730,0x7ee2148730,0x7fb7048730]
private def triD9Page76 : Array Nat := #[0x5ff7648730,0x6ff7648730,0x5fc7150330,0x5fc7250330,0x6fd6150330,0x6fd6250330,0x6fe6150330,0x7bf4150330,0x5ff7150330,0x5ff7250330,0x5fc7250730,0x6fd6250730,0x6fe6250730,0x5ff7250730,0x5ff7650730,0x5fc7254730,0x6fe6254730,0x5ff7254730,0x5ff7654730,0x5fc7155330,0x5ff7155330,0x5ff7655330,0x6fc4358730,0x6fc5358730,0x6fc5458730,0x6fc6458730,0x6fc6558730,0x5fc7258730,0x6fd5458730,0x6fd6258730,0x6fd6458730,0x6fd6558730]
private def triD9Page77 : Array Nat := #[0x6fe5358730,0x6fe6158730,0x6fe6258730,0x6fe6458730,0x6fe6558730,0x6ff6258730,0x6ff6558730,0x5ff7258730,0x5fc7159330,0x5fc7259330,0x6fe6559330,0x5ff7159330,0x5ff7259330,0x5fd7688730,0x6fd7688730,0x6fe7688730,0x7f72188730,0x5ff7688730,0x6fd6290730,0x5fd7290730,0x5fd7690730,0x5fe7290730,0x7bf4190730,0x5fd7190f30,0x5fd7290f30,0x5fe7190f30,0x5fe7290f30,0x77c5394730,0x6fd6294730,0x5fd7294730,0x5fd7694730,0x6fe6294730]
private def triD9Page78 : Array Nat := #[0x5fe7294730,0x77f5194730,0x5fd7195330,0x5fd7295330,0x5fe7195330,0x5fe7295330,0x6fc4398730,0x6fc5398730,0x6fc5498730,0x6fc6498730,0x6fc6598730,0x6fd5498730,0x6fd6498730,0x6fd6598730,0x5fd7298730,0x6fe4398730,0x6fe5398730,0x6fe6298730,0x6fe6498730,0x6fe6598730,0x5fe7298730,0x6ff6198730,0x6ff6298730,0x6ff6498730,0x5fd7199330,0x5fd7299330,0x5fe7199330,0x5fe7299330,0x6ff6599330,0x6fd62cc730,0x5fd72cc730,0x6fe62cc730]
private def triD9Page79 : Array Nat := #[0x5fe72cc730,0x7bd41d0330,0x6fd61d0330,0x6fd62d0330,0x5fd71d0330,0x5fd72d0330,0x6fe61d0330,0x6fe62d0330,0x5fe71d0330,0x5fe72d0330,0x6fd62d0730,0x5fd72d0730,0x5fd76d0730,0x5fe72d0730,0x6fd62d4730,0x5fd72d4730,0x5fd76d4730,0x6fe62d4730,0x5fe72d4730,0x6fd64d8730,0x6fd65d8730,0x5fd72d8730,0x6fe64d8730,0x6fe65d8730,0x5fe72d8730,0x5fd71d9330,0x5fd72d9330,0x5fe71d9330,0x5fe72d9330,0x5fd7010731,0x5fe7210731,0x5fd7010b31]
private def triD9Page80 : Array Nat := #[0x7be4310b31,0x5fd7010f31,0x5fd7210f31,0x5fe7210f31,0x5fd7014731,0x5fd7214731,0x5fe7214731,0x77d5214b31,0x5fd7014b31,0x5fd7014f31,0x5fd7214f31,0x5fe7214f31,0x5fd7015331,0x5fd7215331,0x5fe7215331,0x5ff7050b31,0x5ff7054b31,0x5fc7255331,0x5ff7055331,0x5ff7255331,0x6fc4258331,0x6fc4358331,0x6fc5258331,0x6fc5358331,0x6fc5458331,0x6fd4258331,0x6fd5258331,0x6fd5458331,0x6fe4258331,0x6fe4358331,0x6fe5258331,0x6fe5358331]
private def triD9Page81 : Array Nat := #[0x6ff3258331,0x6ff4258331,0x6ff5258331,0x6fc4358b31,0x6fc5358b31,0x6fc5458b31,0x6fd5458b31,0x6fe4358b31,0x5ff7058b31,0x5ff7059331,0x5ff7259331,0x5fc7259731,0x5ff7059731,0x5ff7259731,0x5fd7090731,0x5fd7290731,0x7bc4390b31,0x5fd7090b31,0x7bf4290b31,0x5fd7090f31,0x5fd7290f31,0x5fe7290f31,0x5fd7094731,0x5fd7294731,0x5fe7294731,0x5fd7094b31,0x5fd7094f31,0x5fd7294f31,0x5fe7294f31,0x5fd7095331,0x5fd7295331,0x5fe7295331]
private def triD9Page82 : Array Nat := #[0x5fd7298331,0x5fe7298331,0x6fc4398b31,0x6fc5398b31,0x6fc5498b31,0x6fd5498b31,0x5fd7098b31,0x6fe4398b31,0x6fe5398b31,0x5fd7099331,0x5fe7299331,0x5fd7099731,0x5fd7299731,0x5fe7299731,0x5fd70d0b31,0x5fd70d4b31,0x5fd70d5331,0x5fd72d5331,0x5fe72d5331,0x5fc7308740,0x7ed2108740,0x7f52108740,0x7bd4108740,0x7bd7408740,0x6fd7608740,0x7f62108740,0x6fe6308740,0x5fe7108740,0x5fe7208740,0x5fe7308740,0x7ef2108740,0x7dd310c740]
private def triD9Page83 : Array Nat := #[0x7bd410c740,0x6fd620c740,0x5fd720c740,0x7bd740c740,0x6fd760c740,0x6fe620c740,0x5fe720c740,0x5fe730c740,0x7df310c740,0x7dd320cb40,0x5fd710cb40,0x7bd740cb40,0x6fd760cb40,0x5fe710cb40,0x5fe730cb40,0x7df320cb40,0x5fc7348740,0x7ee2148740,0x6fe6348740,0x5fe7348740,0x7f72148740,0x6ff7648740,0x5fc724c740,0x6fd624c740,0x5ff724c740,0x5fc714cb40,0x5ff714cb40,0x7bc3250740,0x7bd3250740,0x7be3250740,0x7bf3250740,0x5fc7254740]
private def triD9Page84 : Array Nat := #[0x5fc7354740,0x6fe6254740,0x6fe6354740,0x5ff7254740,0x5fc7154b40,0x5fc7354b40,0x6fe6354b40,0x5ff7154b40,0x5fc7154f40,0x5fc7254f40,0x5ff7154f40,0x5ff7254f40,0x6fc3258740,0x6fd3258740,0x6fd5258740,0x6fd5358740,0x6fe3258740,0x6fe5258740,0x6fe5358740,0x6ff3258740,0x6fd5358b40,0x5fc7388740,0x7bd4188740,0x5fd7288740,0x7bd7488740,0x6fd7688740,0x6fe6388740,0x5fe7188740,0x5fe7388740,0x7bd418c740,0x6fd628c740,0x5fd728c740]
private def triD9Page85 : Array Nat := #[0x5fe718c740,0x5fe728c740,0x7df318c740,0x5fd718cb40,0x5fe718cb40,0x5fe728cb40,0x7df328cb40,0x6fd6294740,0x5fd7294740,0x6fe6294740,0x6fe6394740,0x5fe7294740,0x5fe7394740,0x5fd7194b40,0x6fe6394b40,0x5fe7194b40,0x5fe7394b40,0x5fd7194f40,0x5fd7294f40,0x5fe7194f40,0x5fe7294f40,0x6fc3298740,0x6fd5298740,0x6fe5398740,0x6ff3298740,0x6fe5398b40,0x6fd7198f40,0x6fd7298f40,0x6fd7598f40,0x6fe7198f40,0x6fe7298f40,0x5fc73c8740]
private def triD9Page86 : Array Nat := #[0x6fd76c8740,0x6fe63c8740,0x5fe73c8740,0x6fd62cc740,0x5fd72cc740,0x6fe62cc740,0x5fe72cc740,0x5fd71ccb40,0x5fe71ccb40,0x5ff7054f41,0x5ff7254f41,0x6fd5358341,0x6fe5158341,0x6fe5358341,0x6fd5358b41,0x6fd6294741,0x5fd7094741,0x5fd7294741,0x6fe6294741,0x6fe6394741,0x5fe7394741,0x5fd7094f41,0x5fd7294f41,0x6fe5398b41,0x6fd7098f41,0x6fd7298f41,0x6fd7598f41,0x6fe7098f41,0x6fe7298f41,0x5fc7250f51,0x5ff7050f51,0x5ff7250f51]
private def triD9Page87 : Array Nat := #[0x6fd4358351,0x6fe4358351,0x6fd4358b51,0x6fe4358b51,0x5fd7090f51,0x5fd7290f51,0x5fe7290f51,0x6fe4398b51,0x6fd7098f51,0x6fd7298f51,0x6fd7498f51,0x6fe7098f51,0x6fe7298f51,0x7fc430c810,0x7fc530c810,0x7fc540c810,0x7fd540c810,0x7fd710c810,0x7fd740c810,0x7fd750c810,0x7fe430c810,0x7fe530c810,0x7fe540c810,0x7fe740c810,0x7fe750c810,0x7ff540c810,0x7fd5310810,0x7fe5310810,0x7fe5310c10,0x7fd4314810,0x7fe4314810,0x7fc4348410]
private def triD9Page88 : Array Nat := #[0x7fc5348410,0x7fc5448410,0x7fc524c410,0x7fc544c410,0x7ff424c410,0x7fc544c810,0x7fc3250410,0x7fc5250410,0x7fc5350410,0x7ff3250410,0x7fc5350810,0x7fc3254410,0x7fc4354410,0x7fc4354810,0x7fc548c810,0x7fc5390810,0x7fc5390c10,0x7fc4394810,0x7fc43c8410,0x7fc53c8410,0x7fc54c8410,0x7fc52cc410,0x7fc54cc410,0x7fd52cc410,0x7fd54cc410,0x7fe42cc410,0x7ff42cc410,0x7fc43cc810,0x7fc53cc810,0x7fc54cc810,0x7fe43cc810,0x7ff54cc810]
private def triD9Page89 : Array Nat := #[0x7fc32d0410,0x7ff32d0410,0x7fc32d4410,0x7fd43d4810,0x7fe43d4810,0x7fd6510c21,0x7fe5310c21,0x7fc4348421,0x7fc5448421,0x7fc544c421,0x7fc5350421,0x7fc4354421,0x7fc7358021,0x7fd5458021,0x7fe4358021,0x7fc5458c21,0x7fd5458c21,0x7fd5498021,0x7fe4398021,0x7fc5498c21,0x7fd5498c21,0x7fc54cc421,0x7fd52cc421,0x7fc4308430,0x7fc5408430,0x7fd5408430,0x7fd7408430,0x7fe4308430,0x7fe5408430,0x7fe7408430,0x7fd5210430,0x7fe5210430]
private def triD9Page90 : Array Nat := #[0x7fe4214430,0x7fd5448430,0x7ff5250430,0x7fd5488430,0x7fe5488430,0x7ff5290430,0x7ff4294430,0x7fd5210831,0x7fd6210831,0x7fd6510831,0x7fd6414831,0x7fc5250431,0x7fc4258031,0x7fc7258031,0x7fc7458031,0x7fd4258031,0x7fd5258031,0x7fd5458031,0x7fe4258031,0x7ff4258031,0x7ff7258031,0x7ff7458031,0x7fc7058831,0x7fc7458831,0x7ff7058831,0x7ff7458831,0x7fd6290831,0x7ff5290831,0x7fc4298031,0x7fd4298031,0x7fd5298031,0x7fd5498031]
private def triD9Page91 : Array Nat := #[0x7fe4298031,0x7ff4298031,0x7fd5308440,0x7fe5308440,0x7fd520c440,0x7fd720c440,0x7fd750c440,0x7fe520c440,0x7fe720c440,0x7fd5348440,0x7fd5388440,0x7fe5388440,0x7fc3294440,0x7ff3294440,0x7fd53c8440,0x7fd52cc440,0x7fe52cc440,0x7fd5208510,0x7fe5308510,0x7ff3208510,0x7fd520c510,0x7fd540c510,0x7fe420c510,0x7fc650c910,0x7fd520c910,0x7fd750c910,0x7fe750c910,0x7ff520c910,0x7ff650c910,0x7fd5210510,0x7fd5210910,0x7fd5310910]
private def triD9Page92 : Array Nat := #[0x7fc3214510,0x7fe4214510,0x7ff3214510,0x7fc6314910,0x7ff6314910,0x7fc5318910,0x7fd5318910,0x7fd7318910,0x7fd7518910,0x7fe5318910,0x7fe7318910,0x7fe7518910,0x7ff5318910,0x7fd5418d10,0x7fd7218d10,0x7fd7518d10,0x7fe7218d10,0x7fe7518d10,0x7fd4348110,0x7fe4348110,0x7fd524c110,0x7fc424c910,0x7fc524c910,0x7fc544c910,0x7fc624c910,0x7fc644c910,0x7fc654c910,0x7fd544c910,0x7fe424c910,0x7fe524c910,0x7fe544c910,0x7ff544c910]
private def triD9Page93 : Array Nat := #[0x7ff644c910,0x7ff654c910,0x7fd3250110,0x7ff3250110,0x7fc5350910,0x7ff5350910,0x7fc6550d10,0x7fd3254110,0x7ff3254110,0x7fc4354910,0x7fc6254910,0x7fc6354910,0x7fc6454910,0x7ff4354910,0x7ff6354910,0x7fc6454d10,0x7fc4388510,0x7fe5388510,0x7fd528c510,0x7fd548c510,0x7fe428c510,0x7fc658c910,0x7fd528c910,0x7ff528c910,0x7ff658c910,0x7fc5390910,0x7fc6390910,0x7fc6590910,0x7ff5290910,0x7ff5390910,0x7ff6390910,0x7fc3294510]
private def triD9Page94 : Array Nat := #[0x7ff3294510,0x7fc6394910,0x7ff6394910,0x7fd52c4110,0x7fe53c4110,0x7ff32c4110,0x7fd53c8110,0x7fe53c8110,0x7fd52cc110,0x7fc52cc910,0x7fc62cc910,0x7fc65cc910,0x7fd54cc910,0x7fd75cc910,0x7fe42cc910,0x7fe52cc910,0x7fe75cc910,0x7ff54cc910,0x7ff65cc910,0x7fd32d0110,0x7fd52d0110,0x7fd53d0110,0x7fd53d0910,0x7fd32d4110,0x7fd43d4110,0x7fe43d4110,0x7ff32d4110,0x7fc62d4910,0x7fc63d4910,0x7fd43d4910,0x7fe43d4910,0x7ff63d4910]
private def triD9Page95 : Array Nat := #[0x7fc53d8910,0x7fd53d8910,0x7fe53d8910,0x7ff53d8910,0x7fd54d8d10,0x7fe420c521,0x7fc4318121,0x7fc5418121,0x7fd4318121,0x7fd5418121,0x7fd5418d21,0x7fd7018d21,0x7fc6550d21,0x7fc43d8121,0x7fc54d8121,0x7fd43d8121,0x7fd54d8121,0x7fd54d8d21,0x7fd5408530,0x7fd5210530,0x7fd4214530,0x7fe4214530,0x7fc5448530,0x7fc7448530,0x7fd5448530,0x7fe5448530,0x7ff7448530,0x7fd2150130,0x7ff5250530,0x7ff4254530,0x7fd5488530,0x7fe5488530]
private def triD9Page96 : Array Nat := #[0x7ff4294530,0x7fd21d0130,0x7fd52d0130,0x7fd5210531,0x7fe4214531,0x7fd720c540,0x7fe720c540,0x7fc3214540,0x7fd3214540,0x7fe3214540,0x7ff3214540,0x7fc3148540,0x7fc5148540,0x7fc5348540,0x7fc7348540,0x7fc7548540,0x7fe3148540,0x7ff5348540,0x7ff7348540,0x7fc514c540,0x7ff524c540,0x7fc31c8540,0x7fc51c8540,0x7fc53c8540,0x7fe31c8540,0x7ff53c8540,0x7fc51cc540,0x7ff52cc540,0x7fd71cc940,0x7fe71cc940,0x7fd21d4140,0x7fd31d4140]
private def triD9Page97 : Array Nat := #[0x7fd32d4140,0x7ff31d4140,0x7ff32d4140,0x7fd32d4540,0x7ff32d4540,0x7fc4308610,0x7fe5308610,0x7fd520c610,0x7fd540c610,0x7fe420c610,0x7fd750ca10,0x7fe750ca10,0x7fd5210610,0x7fd5310a10,0x7fc3214610,0x7fe4214610,0x7ff3214610,0x7fc544ca10,0x7fc5350a10,0x7fc4354a10,0x7fc4388610,0x7fe5388610,0x7fc548ca10,0x7fc5390a10,0x7fc3294610,0x7ff3294610,0x7fc4394a10,0x7fd54cca10,0x7ff54cca10,0x7fd53d0a10,0x7fd43d4a10,0x7fe43d4a10]
private def triD9Page98 : Array Nat := #[0x7fc544c621,0x7fc5350621,0x7fc4354621,0x7fc4358221,0x7fc4398221,0x7fc5408630,0x7fd5408630,0x7fe5408630,0x7fd5210630,0x7fe5210630,0x7fd4214630,0x7fe4214630,0x7fc5448630,0x7fd5448630,0x7fe5448630,0x7ff5250630,0x7ff4254630,0x7fc5488630,0x7fd5488630,0x7fe5488630,0x7ff5488630,0x7ff5290630,0x7ff4294630,0x7fc5250631,0x7fc5308640,0x7fd7308640,0x7fe7308640,0x7ff5308640,0x7fc520c640,0x7fd720c640,0x7fe720c640,0x7ff520c640]
private def triD9Page99 : Array Nat := #[0x7fc3214640,0x7fd3214640,0x7fe3214640,0x7ff3214640,0x7fc5348640,0x7ff5348640,0x7ff524c640,0x7fc5388640,0x7ff5388640,0x7fc528c640,0x7ff528c640,0x7fc53c8640,0x7ff53c8640,0x7ff52cc640,0x7fd32d4640,0x7ff32d4640,0x7fc530cb10,0x7fd520cb10,0x7fd540cb10,0x7fd650cb10,0x7fd710cb10,0x7fd750cb10,0x7fe430cb10,0x7fe530cb10,0x7fe650cb10,0x7fe750cb10,0x7ff320cb10,0x7ff520cb10,0x7ff540cb10,0x7fd5210b10,0x7fd5310b10,0x7fd6310b10]
private def triD9Page100 : Array Nat := #[0x7fe5310b10,0x7fe6310b10,0x7fe5310f10,0x7fd4314b10,0x7fd6314b10,0x7fe4314b10,0x7fe6314b10,0x7fc3248710,0x7fc4348710,0x7fc5348710,0x7fc5448710,0x7fe4248710,0x7fd524c310,0x7fc524c710,0x7fc544c710,0x7fd524c710,0x7fd544c710,0x7fe424c710,0x7ff424c710,0x7fc424cb10,0x7fc544cb10,0x7fe424cb10,0x7ff544cb10,0x7fd3250310,0x7ff3250310,0x7fc3250710,0x7fc5250710,0x7fc5350710,0x7ff3250710,0x7fc5350b10,0x7fd6350b10,0x7fe6350b10]
private def triD9Page101 : Array Nat := #[0x7ff5350b10,0x7fc3254710,0x7fc4354710,0x7fc4354b10,0x7fd6354b10,0x7fe6354b10,0x7ff4354b10,0x7fc5358b10,0x7fe4358b10,0x7fc5458f10,0x7fd5458f10,0x7fd528cb10,0x7fd548cb10,0x7ff528cb10,0x7ff548cb10,0x7fc5390b10,0x7fd6390b10,0x7fe6390b10,0x7ff5290b10,0x7ff5390b10,0x7fc5390f10,0x7fc5398b10,0x7fe4398b10,0x7fc5498f10,0x7fd5498f10,0x7fd43c8310,0x7fe43c8310,0x7fc53c8710,0x7fd52cc310,0x7fe43cc310,0x7fe53cc310,0x7ff32cc310]
private def triD9Page102 : Array Nat := #[0x7fc52cc710,0x7fc54cc710,0x7fd52cc710,0x7fd54cc710,0x7fe42cc710,0x7ff42cc710,0x7fc42ccb10,0x7fc43ccb10,0x7fc53ccb10,0x7fc54ccb10,0x7fd64ccb10,0x7fd74ccb10,0x7fe42ccb10,0x7fe43ccb10,0x7fe64ccb10,0x7fe74ccb10,0x7ff54ccb10,0x7fd32d0310,0x7fd52d0310,0x7fd53d0310,0x7fe53d0310,0x7ff32d0310,0x7ff32d0710,0x7fd63d0b10,0x7fe63d0b10,0x7fd32d4310,0x7fd43d4310,0x7fe43d4310,0x7ff32d4310,0x7fc32d4710,0x7fd43d4b10,0x7fe43d4b10]
private def triD9Page103 : Array Nat := #[0x7fd2108730,0x7fd4108730,0x7fd5408730,0x7fe4308730,0x7fd5210730,0x7fe4214730,0x7fd5448730,0x7fe5148730,0x7fd2150330,0x7fc5150730,0x7ff5250730,0x7fc4288730,0x7fd4188730,0x7fd5488730,0x7fd6488730,0x7fd7488730,0x7fe4288730,0x7fe5488730,0x7fe6488730,0x7fe7488730,0x7ff2188730,0x7ff4188730,0x7ff4294730,0x7fd52d0330,0x7fe51d0730,0x7fd5210731,0x7fd5210b31,0x7fe4214731,0x7fc5258331,0x7fc5458331,0x7fd5258331,0x7fd5458331]
private def triD9Page104 : Array Nat := #[0x7fe4258331,0x7fe5258331,0x7ff4258331,0x7ff5258331,0x7ff5290b31,0x7fc5298331,0x7fc5498331,0x7fd5298331,0x7fd5498331,0x7fe4298331,0x7fe5298331,0x7ff4298331,0x7ff5298331,0x7fd2108740,0x7fd3108740,0x7fd3208740,0x7fd5208740,0x7fd5308740,0x7fd7308740,0x7fe5308740,0x7fe7308740,0x7ff3108740,0x7ff3208740,0x7fd520c740,0x7fd720c740,0x7fe520c740,0x7fe720c740,0x7fd520cb40,0x7fd750cb40,0x7fd5348740,0x7fe3248740,0x7fd524c740]
private def triD9Page105 : Array Nat := #[0x7fe524c740,0x7fd3254740,0x7fe3254740,0x7fc3288740,0x7fd3188740,0x7fd5388740,0x7fd7388740,0x7fe3288740,0x7fe5388740,0x7fe7388740,0x7ff3188740,0x7fd528c740,0x7fe528c740,0x7fd528cb40,0x7fc3294740,0x7fd3294740,0x7fe3294740,0x7ff3294740,0x7fd32c8740,0x7fd52c8740,0x7fd53c8740,0x7fd52cc740,0x7fd72cc740,0x7fe52cc740,0x7fe72cc740,0x26038158110640b06,0x1001802e8181900e0187,0x180701182105e0a06,0x260380882c06c0ac6,0x1407c1602b01a01c6,0x280f82c0560485,0x1c0340670100b0120207]
private def triD9Page106 : Array Nat := #[(natLimbs [0x13216417c,0x8a0087c15a04404034a]),(natLimbs [0x418028,0x4002000178060568089]),(natLimbs [0xbe045,0x54020ad052021140309]),(natLimbs [0x16014018,0xe40e0bc8310a404404a]),(natLimbs [0x24030,0x5a084290102b0f84049]),(natLimbs [0x2045,0x340e8104ca02a000348]),(natLimbs [0xb00800c179,0x640e4283d83d404400b]),(natLimbs [0x164178,0xd8114150202b4054009]),(natLimbs [0xfa0f4048,0x600941485202056400a]),(natLimbs [0x284d,0x1a81015a0243f0208]),(natLimbs [0x1416848,0xc1140ad052024030209]),(natLimbs [0x5681a016014020,0x100004c1588b00e0bcc]),(natLimbs [0x50070056,0x416240081e0221501ca]),(natLimbs [0x2f03e04406d,0x4088084ca1f00f40cb]),(natLimbs [0x5e030055,0x516482803a0240340ca]),(natLimbs [0xab05007c096,0x101c41481e0223f01cb]),(natLimbs [0x880e012018028,0x4002000590b14040acc]),0x18170010105e0ac5,0x14168020405e0ac5,0xa0a03d010ad0560186,0x15a20a8280b05e0ac6,0x1416802010560bc5,0x15a21f000190560bc6,0xc0006c818ad05e0206,0x18170010405e0ac5,(natLimbs [0x588,0x5008004000ad05e0ac8]),(natLimbs [0x16024008,0xfc47c0b80c2080b0a]),(natLimbs [0x1,0x921a47c820b10118087]),(natLimbs [0x1600c008,0x1c81c5891f2080bca]),0x1cc8f8872080ac5,0x900d4040011f4040ac7,(natLimbs [0x88,0xca008050108a0574148])]
private def triD9Page107 : Array Nat := #[(natLimbs [0x16024030,0x10fc47c5681620a0b0a]),0xd4040a28fa07a0a0187,(natLimbs [0x3284c,0x8a062c90380a4054149]),0x3e06a8002f23e0206,(natLimbs [0x2c8058,0x700800c008ae20a0bc9]),0x1040be8fa020574146,0x5e03100d054040ac6,(natLimbs [0x410,0x900c0048fa0220a0ac8]),(natLimbs [0xc014020,0x100015a03c0201202ca]),(natLimbs [0x5,0x503a808588820560247]),0xa0b4010220201a0ac6,(natLimbs [0x5e014020,0x10002c8830824040aca]),0xa0a8050120a0560306,(natLimbs [0x2f01600c001,0x1f20c2c503880404410b]),(natLimbs [0x1a01281c030,0x100001c8f881208050b]),(natLimbs [0x5,0x1fa06201010110134147]),(natLimbs [0x58,0x30024184020223e0448]),0x140d0100a0220305,(natLimbs [0x15a024030,0x50034008f82b102054a]),(natLimbs [0x230,0x2fa3e15903a02a0a02c8]),(natLimbs [0xbc064,0x8a0080415a021154149]),(natLimbs [0x16402c048,0x60062b48090540404ca]),(natLimbs [0xb21181d00900c014020,0x10000460105800e02ce]),(natLimbs [0x10014020,0x100015a03c0200c02ca]),(natLimbs [0x1025,0xe0ad0121f01b0208]),(natLimbs [0x980b20c014020,0x20020000d0ad0560b0c]),(natLimbs [0x282a,0x14048281580c00e2288]),0x230204ca0243e0ac6,(natLimbs [0x1301c024030,0x5008004000114040acb]),0x2280900a0a0570206,(natLimbs [0x16406c,0x8a0087c158ad4080bc9]),(natLimbs [0x2b4040,0x5008004002074040a09])]
private def triD9Page108 : Array Nat := #[0xa0a0082b2070160bc6,(natLimbs [0x64,0x8a0a0ad0508a4020bc8]),(natLimbs [0x16024030,0x50042b88502b2020b0a]),(natLimbs [0x14a02c028,0x3004428512072020bca]),(natLimbs [0x34025038,0x600a01c85097206050a]),(natLimbs [0x15a264178,0xd00e0ad01204a01020a]),(natLimbs [0x16024030,0x415c4285682b2000b0a]),(natLimbs [0x6d,0x9a0b40d022020234008]),(natLimbs [0x528,0xb00800c850112000bc8]),0x5e036802044040ac6,(natLimbs [0x4b8,0x900c010852022000ac8]),(natLimbs [0x2c4058,0x900c00c8010440404c9]),(natLimbs [0xa008458,0x190080ac850b1050404a]),(natLimbs [0x2c028,0x4020032818070320189]),(natLimbs [0x2d059,0x8c0e80c80500840c010,0x10000400600700c02d0]),(natLimbs [0x700c810,0x1602402804002000510,0x80580a01182100e0191]),(natLimbs [0x1813030,0x1c10e0b08510320101c9]),(natLimbs [0x3008,0x12c0c4148182c23f01c8]),(natLimbs [0x51019020014020,0x100004c1608200e0a0c]),(natLimbs [0x161840c8,0x23e0ac1610410001ca]),0x147e8282ba080a05,0x1d81c8f82f2080a06,(natLimbs [0xc8,0xe0040010391f2080a08]),(natLimbs [0xb032004158,0x6123e2001610510401cb]),(natLimbs [0x1802804004004000,0x5680e16203019a0402cd]),(natLimbs [0x6501c008000,0x1900281c8f881050410b]),(natLimbs [0x7547e828,0x10b081903c1aa0802ca]),0x190104044582c20a0347,(natLimbs [0x22c0c8,0xb0060088090502603c9]),(natLimbs [0x1642303a032014020,0x10000400482f00e02cd]),0x5008004000190560a07,(natLimbs [0xc813022014020,0x3002000160101440acc])]
private def triD9Page109 : Array Nat := #[(natLimbs [0x116064058,0x5056428160ae202034a]),(natLimbs [0x64028,0x212e4280d2072020a09]),(natLimbs [0x10e0680c8,0xb0084001602b214048a]),(natLimbs [0x5e02c028,0x40020001602b050808a]),(natLimbs [0x2d0590740be82d,0x48060382c20201002cc]),(natLimbs [0xb4164230,0x3a8061601602b03202ca]),(natLimbs [0x4601201b018,0x1a00a42883a02144404b]),0x5a2021602b01721402c7,(natLimbs [0x5802c048,0x60082088502b404400a]),0x402f0160b04,(natLimbs [0x5d,0x5a0980c568820580bc8]),0x670182c1040bc5,(natLimbs [0x11402c028,0x4002003018820580bca]),0x7447c0410405802c6,(natLimbs [0xac0bc088,0xba0b80e8fa0200f410a]),0xac0670191f2080b06,(natLimbs [0x158058,0x900d80c0011f2080b09]),0x1188f90505802c5,(natLimbs [0x147c088,0xba0980d0108a00f4149]),(natLimbs [0x2c048,0x6c060048f88a20a0b09]),(natLimbs [0x6c05d,0x5a0980c410081440bc9]),(natLimbs [0x16014020,0x10002081602b1440bca]),(natLimbs [0xfe0be8f8,0xba0a16701a02011410a]),(natLimbs [0x5905802c048,0x600047c15a020fe410b]),(natLimbs [0x1d1,0x1f8061602b01420802c8]),(natLimbs [0xb40bc05d,0x4c0747c3fa02011414a]),(natLimbs [0x5a05802c048,0x600247c15a020fe414b]),(natLimbs [0x228048,0x800e0188090540402c9]),0x5803815b0110520202c7,0x5a0b21181d05805602c7,(natLimbs [0x2c8,0x46074045010580160ac8]),(natLimbs [0x8c02c048,0x600b80c5710a2020b0a])]
private def triD9Page110 : Array Nat := #[(natLimbs [0x2c048,0x60082b8850822000b09]),(natLimbs [0x1682c8,0x460741608302c01002c9]),(natLimbs [0x46034064038,0x50044280702840e404b]),0x5a2141601610101002c7,(natLimbs [0x3a032010016,0x3038428830870f6400b]),0x592144001600801621c7,(natLimbs [0x32024030,0x5847c038810ac410a]),(natLimbs [0x2401900c008001,0x1f00380c07207104410c]),(natLimbs [0x19012018008,0x5623e0b04080710e414b]),(natLimbs [0x49,0x1fc060202c02c20a2288]),(natLimbs [0x57008008008008,0x1900c003018970da414c]),(natLimbs [0x940700900b00c014020,0x100010603e03012064e]),(natLimbs [0x59032020010,0xe47d03880050410b]),0x3a23e1601610401002c7,(natLimbs [0x5a032020010,0x100f80c8311f100044b]),(natLimbs [0x1,0x1f08c1601610501002c7]),(natLimbs [0x2b40c8,0x900c0088290101604c9]),(natLimbs [0x1600580800e014020,0x100180c2508700c064d]),0x5a0b21181d02c05002c7,(natLimbs [0x1682c8,0x460740302b2070160a09]),(natLimbs [0x4601201b018,0x1900a0500390a15c404b]),(natLimbs [0x2301900a00b018,0xc2144240d20714a404c]),(natLimbs [0x640203a00d80c850,0xae0200700a81a10e400d]),(natLimbs [0xc80800c010010,0x3ac06424850a5200044c]),(natLimbs [0x10e064048,0x60042088210002602ca]),(natLimbs [0xb0058,0x500641d00a024140309]),(natLimbs [0x8c024030,0x5a0641c0d20a404804a]),(natLimbs [0x12020038,0x5a068090508a018804a]),0xa120304502b4140b06,(natLimbs [0x2c028,0x30184244520a4020b09]),(natLimbs [0x178,0xa16482803a0240340c8]),0x502cb0502c2078046]
private def triD9Page111 : Array Nat := #[0x5004b009052060b06,(natLimbs [0x590,0x900c015051034020b08]),0x41540c032021648046,(natLimbs [0x590,0xb4154240620240205c8]),(natLimbs [0xb201001c028,0x34144240620240205cb]),(natLimbs [0x590,0x8a016024030030140b08]),(natLimbs [0x590,0xb01001c01a0120a0bc8]),(natLimbs [0x208048,0x800e0190120120a05c9]),(natLimbs [0x24030,0x50b50280440280202c9]),(natLimbs [0x20038,0x580216a0540201202c9]),0x140d050084020bc5,(natLimbs [0x70,0xb00a00c83a0a4020bc8]),0xb205e8280420140540c7,(natLimbs [0x164024030,0x541441c1620140405ca]),0xa06829010091648046,(natLimbs [0x2c8040,0x700a8050120a2060309]),(natLimbs [0x16024030,0x316441d0084220a808a]),(natLimbs [0x2c8410,0xb01001c01a020140309]),(natLimbs [0x24040,0x700c4168188a0140549]),(natLimbs [0x22024030,0x58030082c40a00e02ca]),(natLimbs [0x20038,0x50b50280340280202c9]),(natLimbs [0x58,0x50062b5052010180b08]),0x900c015052024020ac7,(natLimbs [0x450,0x800e015052024020a08]),(natLimbs [0x818,0x5a4154240620240202c8]),(natLimbs [0x20a064058,0x900c2281602b40221ca]),(natLimbs [0x4d01c02c018,0x203281c848a220a804b]),(natLimbs [0x288410,0x19012018011054020ac9]),(natLimbs [0x900c0142d4,0xa03501c0cd0280202cb]),0x87c050a71320b05,(natLimbs [0xb406402c,0xa01d01c17c01016024a]),(natLimbs [0x3802c028,0x301d01e00c0a032024a])]
private def triD9Page112 : Array Nat := #[(natLimbs [0xc8,0xb006008458820140448]),(natLimbs [0x2300900d40c010,0x1a03281c828a215a804c]),(natLimbs [0x16020038,0x5005028140ad802064a]),(natLimbs [0xb4064028,0x281406a0380680202ca]),(natLimbs [0x900c0140d4,0x701740c2fc0a802064b]),(natLimbs [0xbe02c048,0x600b02804603802064a]),(natLimbs [0xe012016020038,0x58021b301c0a012064c]),(natLimbs [0x5602202c048,0x600b80e00c0a03201cb]),(natLimbs [0x58016020038,0x500180c43c0100c064b]),(natLimbs [0x1901c02c018,0x240e80045882208048b]),0x19012018011044000ac7,0x3f028160870240ac6,(natLimbs [0x48060080082cc,0xa0ad01c0cd0280002cc]),(natLimbs [0x59032018024,0xa0ad01c17c0001202cb]),0x102a0382f8000645,(natLimbs [0xde064059,0x600600826a07208028a]),(natLimbs [0x1a032025038,0x60040042708240007cb]),(natLimbs [0x10402c040,0x405101e05019800048a]),(natLimbs [0x19010010014,0xb215a0380681402cb]),(natLimbs [0x58,0x900c01000c001160ac8]),(natLimbs [0x901001c030,0x19a041602b40180002cb]),(natLimbs [0x64048,0x60070060008705802c9]),(natLimbs [0x2c048,0x60070060005f0100649]),(natLimbs [0x2c048,0x60050060008a0560649]),(natLimbs [0x64048,0x60050060005800e02c9]),(natLimbs [0x901001c030,0xba061b02fc01800064b]),(natLimbs [0xb00a010008,0x14422c4382b00e0bcb]),(natLimbs [0x480600a010008,0x102285908700e2c4c]),(natLimbs [0x1682c84607406680d,0x12163012080be02cd]),(natLimbs [0x2c03d,0x30d80182088b0ac0649]),(natLimbs [0x288058,0x6a078080388b11421c9]),(natLimbs [0x240380500940c008,0x14580804006116228d])]
private def triD9Page113 : Array Nat := #[(natLimbs [0x1d032022808,0x5fa0180a81809144208b]),(natLimbs [0x4a016024029,0xa02e030038b3114404b]),0x2024184510a0320386,0x8a05641b0104a2140387,(natLimbs [0x2500b01001c028,0x3c0422885106202038c]),(natLimbs [0x1280e0,0x19c0540280d0a0120389]),(natLimbs [0x5a033428025,0xb180a80a0811602cb]),(natLimbs [0x58,0x200215a8188b00e1f88]),(natLimbs [0x900c014000,0x56009808458170fe404b]),(natLimbs [0x8202c048,0x60084280b007166400a]),(natLimbs [0x38,0x6404428568a22000648]),(natLimbs [0x3d84101601001e,0x200a42808012144400c]),(natLimbs [0x1c033428045,0x1c0421c410a2013400b]),(natLimbs [0x32016808,0x59a1580904087a0002ca]),0x5601740f0110000e1f87,(natLimbs [0x2080900c01002e,0x2a06428080560fa400c]),(natLimbs [0x168230,0x3a01a032046020160a09]),(natLimbs [0x12820e,0x1c004242f02b00e0649]),(natLimbs [0x25041016014024,0x20020001400700c064c]),(natLimbs [0x280d,0x560b02080b1160648]),0x500448188b00e0646,(natLimbs [0x880900c014024,0x20020004590300e064c]),(natLimbs [0xae036,0x52020bc851031160689]),(natLimbs [0x820028,0x40020001580605e40c9]),(natLimbs [0x27c15c,0x6c004101791f2060389]),(natLimbs [0x61,0x1f08217c1590400e0648]),(natLimbs [0xb21201c030,0x30018080088b23e038b]),(natLimbs [0x8c024030,0xc040ac8f8a220840ca]),(natLimbs [0x251,0x1f80417c1590500e0648]),(natLimbs [0x2c038,0x60060048f82f4104149]),(natLimbs [0x12820030,0x10574030111f10440ca]),(natLimbs [0x64028,0x403806b010090160209])]
private def triD9Page114 : Array Nat := #[(natLimbs [0x941040580500800d010,0x10000700d009010064e]),(natLimbs [0x980b008004030,0x500021c1780e056288c]),(natLimbs [0x220380480600a013010,0x100040c4501003421ce]),(natLimbs [0x15819016024045,0x1a018085108b206208c]),(natLimbs [0x2c00600a010008,0x100af010a211640cc]),(natLimbs [0x4806016000450,0x2bc0447c0706c0fe410c]),(natLimbs [0x580800e00c001,0x1f20c203012080be410c]),(natLimbs [0x24038060060002b0,0x123e28b01081208068d]),(natLimbs [0x6c016024036,0x200247c0d82b0fe414b]),(natLimbs [0x5803002044040,0x23e17d04602100414c]),(natLimbs [0x2b00900e018018,0x123e00301081410414c]),0xf202414158070322287,(natLimbs [0x8b016024030,0x300404c8288a202064b]),0x67010080160a05,(natLimbs [0x1c02403005008004005,0x30161042505f010064e]),(natLimbs [0x2d059,0x740240300500840c008,0x1d8080c85801002d0]),0x1441282082b0320bc6,(natLimbs [0x1282080b00a010010,0x10000705102b012064d]),0x6c0940700c8411440bc7,(natLimbs [0x1682c8,0x2204017c2c20880402c9]),0x5602202c0388b1640647,(natLimbs [0x64078,0x8c054068000c1140a09]),(natLimbs [0x14020,0x100082003e021140a09]),0x2142cc038190562286,(natLimbs [0x18022800,0x4ac042281407f00d404a]),(natLimbs [0x4a01601401e,0x20184288488a14a404b]),0x19a1402f0108b03425c7,(natLimbs [0x1201c030,0x512e42845903202068a]),0x2142cc2f82b00e0646,(natLimbs [0x3340452d,0xa08282208e0200d400a]),(natLimbs [0x20811016010018,0x62140bd0401014a400c]),(natLimbs [0x33407010,0x414100ac4bd0a105400a])]
private def triD9Page115 : Array Nat := #[(natLimbs [0x41012018026,0x24100408510312e400b]),(natLimbs [0x2002c048,0x6006008800a2208064a]),(natLimbs [0x5a,0xb21180c80600a010008,0x2417f0140801202cf]),(natLimbs [0x1900a010008,0x15a2084502c00e0a0b]),(natLimbs [0x114064080,0xb00a4041582c214034a]),(natLimbs [0x1580c80700a008000,0x402e2c4402080fe404d]),(natLimbs [0x14a064058,0x42142081602b200048a]),(natLimbs [0x2002804006004000,0x5f8121b20400ba06064d]),(natLimbs [0x46032008000,0x790568248f80d206410b]),(natLimbs [0x14019026014000,0x40020b0450112062b4c]),(natLimbs [0x8a03202c000,0x2b01a47c1606d0fe410b]),(natLimbs [0x5603200c010,0x247d0480d102068b]),(natLimbs [0x64058,0x6d00247c1602b20a1fc9]),(natLimbs [0x3202c018,0x201e8244510520206ca]),(natLimbs [0x2c028,0x4002002818090100649]),(natLimbs [0x1682c846074064028,0x40020000400905802cd]),(natLimbs [0x32014010,0x9721482481901050068a]),0x50080040000b05e0b07,0xc0b8100302b0320a06,0xbc0b8130102810e0ac7,(natLimbs [0x11602c028,0x4002003010870500aca]),0x1b0338085100810e0a07,(natLimbs [0x2c048,0x600b8088090a1160ac9]),0x4102402f0110a0564007,(natLimbs [0x104058,0x900c0130110a2000ac9]),(natLimbs [0x2b210014020,0x100006484828c0480cb]),(natLimbs [0x65,0x10d817c8fc0202e1048]),(natLimbs [0x2b016024036,0x20004208f8b1406410b]),(natLimbs [0x3e82b016024036,0x20024208f887406414c]),0x1901f808438061440ac7,(natLimbs [0xb00a010008,0x50427010871440acb]),(natLimbs [0xd802c048,0x6c040003f91f2080aca])]
private def triD9Page116 : Array Nat := #[(natLimbs [0xd802c048,0x6c040043f91f20a0aca]),(natLimbs [0x22c048,0x800e018809054060649]),0xd817c850b34060506,(natLimbs [0x2b016024030,0x521042845a0315c404b]),(natLimbs [0x900c010208,0x10c044208520315c400b]),(natLimbs [0x32024030,0x512e4285102c2020aca]),(natLimbs [0xa0075,0x440a289018ab0594049]),0x28071012140a05,0x1900a0088500e2020a07,0x134290180e05f4046,(natLimbs [0x95,0x6a0940902a0301d4048]),(natLimbs [0x64048,0x60080b0018972140ac9]),0xad14402c0387f2000a07,(natLimbs [0x15a2880c8,0x40040040407f2000a0a]),(natLimbs [0xe014020,0x10001b20440300c064a]),0x14090180a01c0705,(natLimbs [0x64010,0x21247c45a031620389]),(natLimbs [0x50008008,0x192122c90411f20a80ca]),(natLimbs [0x21c0e0,0xe0100b101a00a0901c9]),(natLimbs [0x32024030,0xfe47c510142080aca]),(natLimbs [0x7203d,0x6a042c50400a4074109]),(natLimbs [0x64010,0x10047c58a082080a09]),(natLimbs [0x32018020,0x10001fc0e01520a0aca]),(natLimbs [0x100064010,0x100047c08a0820a0a0a]),(natLimbs [0x2c80c8,0x900c0088290140606c9]),(natLimbs [0x458,0x8a040190187f14b4048]),(natLimbs [0x28010014010,0x324243f8a520280cb]),(natLimbs [0x203d,0x241081455a03a020488]),(natLimbs [0x42032010011,0xa2120450420314a400b]),(natLimbs [0x5e,0x2208400588131440788]),(natLimbs [0x162064048,0x60044005110440606ca]),(natLimbs [0xc014020,0x10001b204403012064a])]
private def triD9Page117 : Array Nat := #[(natLimbs [0x8387f02e,0x300c41c5100c033810a]),(natLimbs [0xe01600c008,0x43f80803a0410e030b]),(natLimbs [0x2,0x1f0338090200801821c7]),(natLimbs [0xc8,0xec0487c04a0410e0308]),(natLimbs [0x32030818,0x3a43f8080d06c40802ca]),(natLimbs [0x59012020030,0xa060050fe0210e810b]),(natLimbs [0xc8,0x5fc048101d21f01802c8]),(natLimbs [0x17c0480800e003010,0x10b340c5121f408030d]),(natLimbs [0x8202c048,0x600780b00907200810a]),(natLimbs [0x14402c040,0x740800f01087014030a]),(natLimbs [0x59012020038,0x60021f70108720007cb]),(natLimbs [0x510,0x5807507c05e028080ac8]),0x3a83e15b0102880802c7,(natLimbs [0x7901802c01e,0x100042400a1f058810b]),(natLimbs [0xa00e4,0x7c024001610310f8109]),(natLimbs [0x288048,0x60020010f82c40805c9]),(natLimbs [0x18020038,0x2120050fe0240805ca]),(natLimbs [0x1850f8,0x190118081420410e0189]),(natLimbs [0x6101600c002,0x1fc040040610910e810b]),(natLimbs [0x64060,0xbc0487c0d08740805c9]),(natLimbs [0x1a012018008,0x43f80803a0410e05cb]),(natLimbs [0x2f8,0x19c058044121f02e0308]),(natLimbs [0xbe02003e,0x20018044121f206030a]),(natLimbs [0x2f8,0x19c0380815a1f00e0308]),(natLimbs [0xda17c058,0x30020010fa04058030a]),(natLimbs [0x288048,0x60020010fe024080ac9]),(natLimbs [0x40,0x70020010fe024080a08]),(natLimbs [0x2080b01201801e,0x2020421020ad144400c]),(natLimbs [0xb212020038,0x300219b0108703e400b]),(natLimbs [0x24040,0x700c8130108701405c9]),(natLimbs [0x19012018000,0x3a83e1b30140401002cb]),(natLimbs [0x1901001c000,0x3a83e17f0140401202cb])]
private def triD9Page118 : Array Nat := #[(natLimbs [0x1080c8,0xb0120180f82b0580289]),(natLimbs [0x24030,0x5004064590560148109]),(natLimbs [0xb00e00020c,0x1f0d90201440400c064b]),0x7507e0240805002c6,(natLimbs [0x900c00c000,0x6c8101060f817808064b]),(natLimbs [0x3202c018,0x202210833109408028a]),(natLimbs [0x9410018010,0x2b033804589000b440cb]),(natLimbs [0x1d0,0x900c0020fc0405802c8]),(natLimbs [0x6c016018018,0x8101060f80c808064b]),(natLimbs [0x32018000,0x3a83e0be0440401202ca]),(natLimbs [0x24030,0x838060fc0300e0649]),(natLimbs [0x104040,0x700107c034038080649]),(natLimbs [0x104048,0x600107c044038080649]),(natLimbs [0x20038,0x838060fc030180649]),(natLimbs [0x900c010010,0x1620642b08740a404b]),(natLimbs [0x6c01601c00c,0x880a12a0f828024064b]),(natLimbs [0x2301900e00c010,0x183f0160400c15a02cc]),(natLimbs [0x900c00c008,0x6c81012a0f81680a064b]),(natLimbs [0x60,0xb006008450870140488]),(natLimbs [0x2c8438,0x19012018011030140689]),(natLimbs [0x230,0x900c0060fc0505802c8]),(natLimbs [0x9402c018,0x183e0460400980a064a]),(natLimbs [0x8c06400c,0x1f02302017c05016024a]),(natLimbs [0x2c048,0x680b0102f82b00e0649]),0xb18060280b1440ac6,(natLimbs [0x48,0x800e0183605f0140588]),(natLimbs [0x48,0x800e0182c0560140508]),(natLimbs [0x15a17c058,0x900c00e02405010064a]),(natLimbs [0x64048,0x680b0102c02c01002c9]),(natLimbs [0x5e064058,0x700d40c5108a40421ca]),(natLimbs [0x3600800a010008,0xc0be818a2114808c]),0x5e4188088a10e0386]
private def triD9Page119 : Array Nat := #[(natLimbs [0xbc058,0x50064184510a4040389]),(natLimbs [0x6c012020030,0x500940c85056202808b]),(natLimbs [0x1b0179,0xa00e0180ca021444009]),(natLimbs [0xd802c028,0x4006048850a2404400a]),(natLimbs [0x6c012020030,0x500940c85056200808b]),(natLimbs [0x6,0x2640c5888705e01c7]),0xc0a4048190a05e0686,0xc0b8008210301c0bc6,(natLimbs [0x56014020,0x10002c9040872060bca]),0x21c8f80705e4105,(natLimbs [0x10e02c01d,0x10000308491f404038a]),(natLimbs [0x12018000,0x3223e82081887404410a]),0xae8011f05e01c5,(natLimbs [0x2c018,0x10208205911f20a0bc9]),(natLimbs [0x73020024030,0x141047c41103404414b]),(natLimbs [0x1682c84600c014020,0x100004a0440201202cd]),(natLimbs [0x800c014020,0x10002c8410a2206808b]),(natLimbs [0x6c06402c020,0x30004190408023e808b]),(natLimbs [0x158048,0x60020008f8814040689]),(natLimbs [0xb01000c008,0x23e04430880404414b]),(natLimbs [0x12018008,0xac0400411f102054a]),(natLimbs [0xb202002c048,0x800c00c8088a20a060b]),(natLimbs [0x1682303a00e014020,0x10000360140800c02cd]),(natLimbs [0xe014020,0x10008204388a4040a0a]),(natLimbs [0x2c040,0x50062948508a2020bc9]),(natLimbs [0x48,0x600a25c852022060688]),(natLimbs [0x294058,0x400642808a082000bc9]),(natLimbs [0x24030,0x401025c852080560549]),(natLimbs [0xb1016024040,0x600604c51100208060b]),(natLimbs [0xc80800a008850,0x402e1842c207162404c]),(natLimbs [0x10010010,0x1900a4282c02b144400a]),(natLimbs [0x2c028,0x40020028180900e0649])]
private def triD9Page120 : Array Nat := #[(natLimbs [0x3020,0x2c10e40c8501c20101c8]),(natLimbs [0x1,0x5c020b08181223f01c7]),0x8f8060564104,(natLimbs [0x140,0x190040010491f2080ac8]),(natLimbs [0x140,0x190040050491f20a0ac8]),(natLimbs [0x14020,0x20020002b40705e02c9]),(natLimbs [0xc8030040008f8,0x141218440a070b0410c]),(natLimbs [0x610b0064010,0x100047c4082b20a070b]),(natLimbs [0x64068,0xb0060090490520204c9]),(natLimbs [0x14020,0x30020002fc090560649]),(natLimbs [0x25c0c8,0x500442806a092020ac9]),(natLimbs [0xc8,0x400425c8501c2000ac8]),(natLimbs [0x8703202c040,0x300403c8208220004cb]),0x19200410140060262087,0x6702e040560a05,0x50080040002b4040a07,(natLimbs [0x510,0x900c014852022020ac8]),0x900c010852022000ac7,0x164208482b0518086,(natLimbs [0x140,0x5008004001094060b08]),0x7c0160ac8411fc044107,0x900d4040011f4060b07,0x7d0160ac8411fc044147,0x900c0048fa0320a0b07,(natLimbs [0x28,0x4002000511094040ac8]),(natLimbs [0x3f8,0x900c0008fa022080ac8]),(natLimbs [0x3f8,0x900c0048fa0220a0ac8]),(natLimbs [0x48,0x800e018829014060608]),0x7082901c040785,0x900c0145710a4060b07,0x900c0105710a4060b07,(natLimbs [0xc8,0xe00a0090390a2020a08])]
private def triD9Page121 : Array Nat := #[(natLimbs [0x1580c8,0x7008008850872000a09]),(natLimbs [0x58807004004000,0x1901c47c4586d406410c]),(natLimbs [0x36050008008,0x1921247d0388a406414b]),(natLimbs [0x2504100c014020,0x100004a03c03012064c]),(natLimbs [0x2000c8,0x200047c0d2072080a09]),(natLimbs [0xc8,0x20024184020323e0448]),(natLimbs [0x164064048,0x60042b48090540604ca]),(natLimbs [0xd01001c028,0x40020020188700c064b]),(natLimbs [0x2700d00a0080c9,0xa212159038a5406404c]),(natLimbs [0xc8,0x40044248520314a0448]),(natLimbs [0x16221c0c8,0x900c0088010440604ca]),(natLimbs [0xbf02e,0x301841c1661f0fd8109]),(natLimbs [0x2f01600c008,0x1c87c3f1070ca808b]),(natLimbs [0x920e018000,0x2c00340d0f87e0b2808b]),(natLimbs [0x800e418000,0x2f00340d0f87e0b2808b]),(natLimbs [0x2c016024030,0x500800c3788b200808b]),(natLimbs [0x2c040,0x7006400568a240407c9]),(natLimbs [0x59012020038,0x600b40d01100116810b]),(natLimbs [0x1f8058,0x300087c069094080b09]),0x50070806042060b06,(natLimbs [0x3f0,0x900c0010f9034080b08]),0x800e0003f21f2060bc7,(natLimbs [0xe8048,0x600107c0440280802c9]),(natLimbs [0x20038,0x758060fc0201202c9]),(natLimbs [0x1f8058,0x300087c161074080bc9]),(natLimbs [0x6f034024030,0x20e87d011030fc810b]),(natLimbs [0x5e020038,0x20c87c8187e070808a]),(natLimbs [0x24030,0x758060fc0200e02c9]),(natLimbs [0xe8040,0x700107c0340280802c9]),(natLimbs [0x1f8058,0x300087c179064080b09]),(natLimbs [0x3f0,0x900c0010fa024080ac8]),(natLimbs [0x3f0,0x800e0010fa024080a08])]
private def triD9Page122 : Array Nat := #[(natLimbs [0x2b4458,0xb01201801a042000b09]),0xb01001c01a042000bc7,(natLimbs [0x22c048,0x800e018819004080549]),(natLimbs [0x2c84c012018028,0x20320ac800b210e810c]),(natLimbs [0x56012018010,0x80e0ea0fe0102802cb]),0x8280f82b1140345,(natLimbs [0x1900c0001d4,0x1f0ad01c17c0401202cb]),(natLimbs [0xb00c00c000,0x4183f806038a2018064b]),(natLimbs [0x8202c004,0x1f01d01c14404032018a]),(natLimbs [0x74064010,0x83e03a0380680802ca]),(natLimbs [0x208,0x900c0020fc040560648]),(natLimbs [0x1901a02c018,0x221240045087408044b]),(natLimbs [0x588,0x87032024030020140ac8]),(natLimbs [0xb012018000,0x4183e17c04603808064b]),(natLimbs [0x580800e00020c,0x1f8081b30180c144064c]),(natLimbs [0xb012018000,0x41c0307c2b60300e064b]),(natLimbs [0xb01001c000,0x4183e16301c0400c064b]),(natLimbs [0xb4108048,0x60040645882b01407ca]),(natLimbs [0x56012018010,0x180e11a0fe0002a02cb]),(natLimbs [0x1900c004234,0x1f0ad01c17c0501202cb]),(natLimbs [0x9402c030,0x300307e0380980a064a]),(natLimbs [0x16020008,0x4a83e0a203c0500c064a]),(natLimbs [0x6,0x8d07c2b40705002c7]),(natLimbs [0x250,0x900c0060fc050560648]),(natLimbs [0x8402c020,0x30040640686d202814a]),(natLimbs [0x590,0x190120180110140a0ac8]),0x83e028558a021701c6,(natLimbs [0xb0024040,0x700c15a00c0502a02ca]),(natLimbs [0x64048,0x68030142c02c01002c9]),(natLimbs [0x16024030,0x380b0042f8ad010064a]),(natLimbs [0x64040,0x700700445c0505e02c9]),(natLimbs [0x2c040,0x70070060286c0120649])]
private def triD9Page123 : Array Nat := #[(natLimbs [0x2c048,0x6005004454050560649]),(natLimbs [0x64048,0x60050060285800e02c9]),(natLimbs [0x2c040,0x78030143602800c0649]),(natLimbs [0x32020038,0x280b0042b0ad00c02ca]),(natLimbs [0xd8024040,0x700c17e00c0502c064a]),0x1b01601a8181a1160b07,(natLimbs [0x22c048,0x5008004001060560b09]),0x851060584044,(natLimbs [0x58,0x700a00c851062020b08]),0x11602c855032020b06,(natLimbs [0x22c048,0x600a010855032020b09]),(natLimbs [0x1ec058,0x700800c8310a2000b09]),0x1a016400075032140b07,(natLimbs [0x48,0x600a010855032000b08]),0x67010070160a05,0x2088b0560644,(natLimbs [0x250,0x410500382f9030100648]),0x1c40c8010a05901c6,0x1d01c5590323e0b06,(natLimbs [0xd4,0x6c0a0bc8508b2020ac8]),0x78002f9090320ac6,(natLimbs [0x74,0x6c0047c178ad2080ac8]),0xad0560b03,0x4123e0302f8082080647,(natLimbs [0x120058,0x60060008491f2080b09]),0x1048f9040560645,0x8f9040560b04,0xad0be0428004a23e0b07,(natLimbs [0x58,0x60060048f90920a0b08]),0x4111f0580ac4,(natLimbs [0x1682c846074064028,0x40020020382c01202cd]),0x458820560b04]
private def triD9Page124 : Array Nat := #[(natLimbs [0x2c038,0x300047c0088020c0b09]),(natLimbs [0x48,0x60060000088123e0b08]),0x4188f82c1000445,(natLimbs [0x2b4048,0x60060040008123e0b09]),0xd20a4044580815a0647,(natLimbs [0x15a02c048,0x60064048288b03204ca]),(natLimbs [0x2d0,0x460740320382c0160a08]),0x1282081a0320bc5,(natLimbs [0x1040d0,0xe0161280405f1640649]),(natLimbs [0x2d0,0x590440001005805802c8]),0xad00a010008000580a07,0xbe020850b10322cc6,(natLimbs [0x2c030,0x5006010529092140b09]),0x4b90a0580ac4,0x1a01c0640410a0be2c87,0x4248502c14a0445,0x25c8502c2000ac5,(natLimbs [0x58,0x900c00c8010403204c8]),(natLimbs [0x1640ac0400500800c008,0x422c048870502c4e]),(natLimbs [0xb41642303ac0b811018,0x20ac41c2c106c0402ce]),(natLimbs [0x480800a010008,0xb01588390603202cc]),(natLimbs [0xb41641d0,0x1901c1b30105801002ca]),(natLimbs [0xb4164110,0x401588385803202ca]),(natLimbs [0x46012018028,0x32140688388b164404b]),(natLimbs [0x24030,0x50b44048501903402c9]),(natLimbs [0x2f8,0x582141682b10102e02c8]),(natLimbs [0x41012020030,0x402a4284102b162400b]),(natLimbs [0x2480c2c9,0xa0ac41c20e0220002ca]),(natLimbs [0x9010018020,0x592141588381920002cb]),(natLimbs [0x1682c8,0x2204017c2c10803202c9]),(natLimbs [0xbe1600a5,0xac47c85104016064a]),(natLimbs [0x5a,0xb20880380600a010008,0x4017c8490803202cf])]
private def triD9Page125 : Array Nat := #[(natLimbs [0x1010,0x80d980c2f9090ac0648]),(natLimbs [0x1640bc03005008008008,0x6228038820582c4e]),(natLimbs [0x17c2c0,0xc04047c2b10480402c9]),(natLimbs [0x2f85801201c030,0x4047c8410403202cc]),(natLimbs [0x21010,0x4123e1b3018562080649]),(natLimbs [0xac024038,0x600a00c0002c164410a]),(natLimbs [0x2201201c030,0x10000f48f80b210064b]),(natLimbs [0x1201c030,0x123f80c16087114414a]),(natLimbs [0x1840300500800c008,0x10008360821640acd]),(natLimbs [0x5a,0xb20880400600a010008,0x401588390903202cf]),(natLimbs [0x6c012020030,0xc041648f82b0fe410b]),(natLimbs [0x20012020030,0x10001308f80b20e064b]),(natLimbs [0x2f8,0x5804047c2b1048060648]),(natLimbs [0x6c012020030,0x1c041688f82b0fe414b]),(natLimbs [0x22012020030,0x10001088f80b20e064b]),(natLimbs [0x116024040,0x700c2288290103202ca]),(natLimbs [0x5f0b0024040,0x700c4148085603202cb]),(natLimbs [0x1682c8,0x220401588385803202c9]),(natLimbs [0x2d0,0x590440001005805602c8]),(natLimbs [0xb21180c8,0x110200e82c60200e02ca]),(natLimbs [0x2f8,0x580b44042b10a80402c8]),(natLimbs [0x4601201c030,0x502e4284582c15c404b]),(natLimbs [0x2f85801201c030,0x50b44288410103202cc]),(natLimbs [0x2080900e018026,0x22144230188215c400c]),(natLimbs [0x24030,0x40b24000c90a02002c9]),(natLimbs [0x5f0b00700d0,0x100184148205603202cb]),(natLimbs [0x2f85803a068098,0xc0141588010403202cc]),0x4188082b2140385,0x582024182d10a01c02c7,0xb002c2d0b12140ac6,(natLimbs [0x64028,0x4004428090a22000ac9]),(natLimbs [0x101e,0x800e4182c90a15a02c8])]
private def triD9Page126 : Array Nat := #[0x161602c8b22140ac6,0x1b4044111f01c0ac6,0x180a8010923e0ac5,(natLimbs [0xc8,0x60040048f90920a0ac8]),(natLimbs [0x1282080b010014020,0x10000705102b012064d]),(natLimbs [0x64040,0x200047c0088020c0ac9]),(natLimbs [0x2808,0x3a23e160080a200e02c8]),(natLimbs [0x64040,0x200247c0008020c0ac9]),0x8c47c2c00720a02c6,(natLimbs [0x64098,0x900c0090410520202c9]),(natLimbs [0x16014020,0x100016204006056064a]),0x5a0b21181d01005002c7,(natLimbs [0x64030,0x5004010529092140ac9]),(natLimbs [0x64030,0x4004014529092140ac9]),(natLimbs [0x8203204c048,0x6006008820a220002cb]),(natLimbs [0x2c2,0x3c0404c800a220802c8]),(natLimbs [0xb3016014018,0xe0105888720c804b]),(natLimbs [0x2300900c014025,0x30048283601a166804c]),(natLimbs [0x800e014450,0x402940d0505f166804b]),(natLimbs [0x5880b00a00c000,0x2f008228160804022ccc]),(natLimbs [0x360,0x2821017f051030338048]),(natLimbs [0x140,0x1280f8108282c2078048]),(natLimbs [0x12018028,0x40002cc162010fe40ca]),(natLimbs [0x1001c028,0x40002cc17a0110040ca]),(natLimbs [0xb1016024030,0x40062288282c10e804b]),(natLimbs [0x134058,0x800e00c178b101407c9]),(natLimbs [0x4e012020038,0x60098088288240240cb]),(natLimbs [0x17012018028,0x6cc0416a0540101002cb]),(natLimbs [0x1701001c028,0x5fc0416a0540101202cb]),(natLimbs [0x580600a00c010,0x44141b030909166804c]),(natLimbs [0x5601201c030,0x50081b1050b3206804b]),(natLimbs [0x5801001c030,0x500817d050b3206804b])]
private def triD9Page127 : Array Nat := #[(natLimbs [0x8402c048,0x600800c589050d8028a]),(natLimbs [0xb01001c020,0x30002c42f88220a804b]),(natLimbs [0x12020038,0x6c040002288a40207ca]),(natLimbs [0x2c0,0x1001604600e028140ac8]),(natLimbs [0x5a02e020038,0x581415b0100680202cb]),(natLimbs [0x16018028,0x34140102f8ad058804a]),(natLimbs [0x48,0x600a01059a0a0280ac8]),(natLimbs [0x228040,0x700a008020b34140a09]),(natLimbs [0x4e056064048,0x60048208288240240cb]),(natLimbs [0x48,0x600a16a0540105802c8]),(natLimbs [0xb406402c,0xa00d0220082f11602ca]),(natLimbs [0x6c03802c030,0x500702200c0a032034b]),(natLimbs [0x6f032024030,0x20008202304520a804b]),(natLimbs [0xd802c038,0x58100a205006802064a]),(natLimbs [0xb4064038,0x500502a0400680202ca]),(natLimbs [0x3600900c01401c,0x80be02e81c0a802064c]),(natLimbs [0x17c048,0x600b028044038020649]),(natLimbs [0x24020038,0x580300c3640a012064a]),(natLimbs [0x44048,0x600b00601c0a03201c9]),(natLimbs [0x20038,0x500001a018878020649]),(natLimbs [0x24030,0x2400064568a220607c9]),(natLimbs [0x900c0102cc,0xa0210200cd0280002cb]),(natLimbs [0xb2064030,0x48140be0440001202ca]),(natLimbs [0x10016020020,0x3814018048a2800064b]),(natLimbs [0x144040048,0x620800a81882014068a]),(natLimbs [0x16010010,0x181004200028104064a]),0x118101660502880002c7,(natLimbs [0x900c010008,0x1081002e8188b800064b]),(natLimbs [0x5e81d02a,0xa062882e88a20c808a]),(natLimbs [0x20720b812427039,0x323e42894602208404c]),(natLimbs [0x408,0x40b410025004000ac058,0x2fa0c00607207404118f]),(natLimbs [0xb,0x81381482c0405003b039,0x685e42c85128203808f])]
private def triD9Page128 : Array Nat := #[(natLimbs [0x5fc0f81482c,0x40020380390a20c2c4b]),(natLimbs [0x408,0x40f4150250105e0ae832,0x301742847a02457400f]),(natLimbs [0x21602b021,0x460602c1410ac042b4a]),(natLimbs [0xbe034041,0x4202028038a220c2c8a]),(natLimbs [0x820bf013019,0x301d81c8010120d808b]),(natLimbs [0x52858216424834,0x460680c05901c042b8c]),0x860ac0017b060562287,0x1789d0561fc4,(natLimbs [0x56834c19823,0x105ec2a15b00810044b]),0x2f0110561fc4,0x458000e80e2285,(natLimbs [0x2b4,0x1a608c161587f05f0208]),(natLimbs [0xc8088,0xe85622982c0880ec109]),0xc98287f01c2745,(natLimbs [0x178,0x11608c7c3fc08056c148]),0x182b0005e2284,0x2b30305e1fc4,(natLimbs [0x10b,0x1781702104203800802,0x305ec0c0d0ad11501cf]),0x174128082b05e2086,(natLimbs [0x1a03302905208407001,0x14422c81e0220d01ce]),(natLimbs [0x3804e82501402800090,0x1140428841007a06824e]),(natLimbs [0x207007001,0x2518088f90420d01ca]),(natLimbs [0x1620880b212418022,0x38038008011f80e2c4d]),(natLimbs [0x580ad415000,0x80a3e80815807413410b]),(natLimbs [0x2b0,0x2f00c0ac038044042948]),(natLimbs [0xbe828,0x8f02202c15a02a081589]),(natLimbs [0x8b01601200e,0x20003b0391f05e2c4b]),(natLimbs [0x15a0b81081e82a,0x81c02e8f82f457410c]),(natLimbs [0x200e,0x20047f011062080ac8]),(natLimbs [0x48068,0xcc0622c8f906c042b49]),(natLimbs [0xf812016424833,0x320280c8f88ac040f4c]),0x560220190102ba0a2887]
private def triD9Page129 : Array Nat := #[(natLimbs [0x103a820,0xb4040ae8f882a0a1589]),(natLimbs [0x16020039,0x42021f40f88a20a0bca]),0xb81081d0182b05e25c7,(natLimbs [0x410808,0xd0198088190520c0449]),0xc07007011062082b46,(natLimbs [0x7e038424830,0x4216c0f0381ac04428b]),(natLimbs [0x16025044,0x660801015c02002200a]),(natLimbs [0x25044,0x600a0ac004021001609]),(natLimbs [0xfa,0x880d01c04c026022088]),(natLimbs [0x182c,0x600c7e0102b812c108]),(natLimbs [0x2023,0x4802c06013058120ac8]),(natLimbs [0xe00b01482181c,0x7145009828b1812c10c]),(natLimbs [0x4a0860a006003,0x43501d8fc020b0c10c]),0x941101a03c026062007,(natLimbs [0x340660520a41080e,0x2018085108a20c0acd]),(natLimbs [0x4e88b417026179,0x42148ac8f901251808c]),(natLimbs [0x5c08,0x40f416808014000bc15d,0x1fa0c80d15a021054110]),(natLimbs [0xb,0x8130070010005006b039,0x685e42c8f928209808f]),(natLimbs [0x17c05c01203800800,0x1ac0e47e81906c04410d]),(natLimbs [0x28220105602e835,0x5e82d15d1f404044c]),(natLimbs [0x3e02e04e02c02404141,0x685f4008591f250044e]),(natLimbs [0x11647c0e0,0xb01a03281906c042b4a]),(natLimbs [0xe8,0xb80980c836022022b48]),(natLimbs [0x780e00f01641a026,0x22164788290115a04cd]),(natLimbs [0x4,0x560b0018002c05622c7]),(natLimbs [0x8c01d824,0x36060b017b0601c1f8a]),0x1608b0561f84,0x3a05801e018000fc2b47,0x5f0230260302c0561f87,(natLimbs [0x10ae04c,0x68062280fc026002b89]),(natLimbs [0x160160,0x78070003f31f01c22c9]),(natLimbs [0x58058c1201b,0x38021f98fb050220bcb])]
private def triD9Page130 : Array Nat := #[0x1700c050040fc2b46,(natLimbs [0x59058c1601b,0x38001f98fb0480e22cb]),(natLimbs [0x2f82f059026033,0x5800c7c3f402056c10c]),(natLimbs [0x1782c023026033,0x48021f98fc02056c14c]),(natLimbs [0x144,0x46090058082f0562b48]),0x4605900d81c0705e1f87,(natLimbs [0x2f81101582c,0x60028a03c026020a0b]),(natLimbs [0x2f810822023,0x114ac2a03c02050c00b]),(natLimbs [0x17022018,0xa205f01c03402600294a]),0x6060280240215a2886,(natLimbs [0x2f410c16003,0x43501d8fc02050c10b]),(natLimbs [0x17c08410c1200b,0x163f01e06c0260a0a0c]),(natLimbs [0x7d044,0x320701c05c026022089]),(natLimbs [0x5e82003c,0x680602856c02016c10a]),0xa0a02d010820562286,(natLimbs [0x5e,0x42080690188ac042b48]),0x408804042020562086,0x40a8000402b4042886,(natLimbs [0x1602321c00f416800,0x1140542815d01413020d]),(natLimbs [0x17d,0x12f4280582b4041188]),(natLimbs [0xacc0a416021,0x32144a30110120d01cb]),(natLimbs [0x1600690901041a020,0xb40642d81901c042b8d]),(natLimbs [0x158,0xb81080d03a02a022088]),(natLimbs [0x580800f81482c,0x409c428550562020bcc]),(natLimbs [0x3029,0x580842b011062020ac8]),(natLimbs [0x1601d41a023411025,0x140542815a0900f400d]),(natLimbs [0x17a,0x2840d06a855004042b48]),0x140405a020562085,(natLimbs [0x21602b021,0x460602d0190ac042b4a]),(natLimbs [0x40940415d,0xa01682d1582fa00044a]),(natLimbs [0x4501602b021,0x42020bd01900114044b]),(natLimbs [0x70051,0x401b8088010a20c0ac9])]
private def triD9Page131 : Array Nat := #[(natLimbs [0x3a02f019,0x38038088010420c04ca]),(natLimbs [0x740790920d0040f0,0xbc0442c8f10020804cd]),(natLimbs [0x580901001c822,0x203340c031010be21cc]),0x4141410a40e22c5,(natLimbs [0x4b81901202003e,0x32068080306c23e17cc]),0x25c0020623e21c5,(natLimbs [0x5801001901e,0x220421c05b030ac294b]),(natLimbs [0xbe066013,0x280e07c05b01601018a]),(natLimbs [0x32032013,0x280e02805b05609018a]),0xbe08c04b020502006,(natLimbs [0xbe085853,0x46030be064096000a0a]),0x5f0420258130180c2087,(natLimbs [0x2fc10,0x1602302e04406414809,0x1442281608280e0a10]),(natLimbs [0x63,0x28502098240960b0188]),(natLimbs [0x18f8,0xc60a202178286090248]),0x174081408a8102086,0x3380c1608700c22c6,0x338130082c05021c6,(natLimbs [0x5f016025019,0x23f818161041040acb]),(natLimbs [0x49811813416825,0x20170b28fa06056228c]),0x3380c1610401821c6,(natLimbs [0x6401c,0x1c004008f90405617c9]),(natLimbs [0x1641101e,0x12038180900e05621ca]),(natLimbs [0x43c2c813412810,0xb82481a8f82ba0a158c]),0x180c0c82c07a22c5,(natLimbs [0x3f05fc04408039,0xb60606b0381cc0c428c]),(natLimbs [0x2043f2,0x7009415140872148189]),(natLimbs [0x14026,0x3206465810102140309]),(natLimbs [0x438,0x810fc011142072141948]),(natLimbs [0xb41001001c,0x2204064158011161f8b]),(natLimbs [0x3202e01b,0x32040040f80011621ca]),(natLimbs [0x1682c819016414821,0x211620843d021140a0d])]
private def triD9Page132 : Array Nat := #[(natLimbs [0xb41642303a60ac10810,0x2b11740843892050064e]),(natLimbs [0x9c11a038,0x4607408810070181f8a]),(natLimbs [0xac8700c807,0x80ac1582102801004510,0x602022c140874120b12]),(natLimbs [0x3204e02b0560840a00b,0x18002880802810e0b0e]),(natLimbs [0x56,0x8320650480760a40a034,0x63f40815b040fc820f]),(natLimbs [0x65829,0x20030018f82b0fc0a09]),(natLimbs [0x5603240a00c,0x64241f98f82b41021cb]),0xb8060285130415a1f87,(natLimbs [0x505,0x60b41182501a00064039,0x200c22c0800c60621cf]),(natLimbs [0x870b2064815,0x63e4041400760822cb]),(natLimbs [0x2480c80b,0x41282182c02204006004,0x7434c7c145020fcc111]),(natLimbs [0xf41582d04609406800,0xb1160300850205021ce]),(natLimbs [0x118821,0x2002018140070181f89]),(natLimbs [0x4e02c,0x18000ac080a205821c9]),0x460324081580701a1f87,0x19411008814070501f87,(natLimbs [0x3a,0x43404104807808c11808,0xad2050198502b058104f]),(natLimbs [0x2704502e05805b,0x56081282082b050064c]),(natLimbs [0x1640c8,0x1780e0045107e60822c9]),(natLimbs [0x8406803,0x63e03c03d0300c2c4a]),(natLimbs [0x18412813,0x200222c03d0300c204a]),0x80c90311621c5,0x3a20047c05c0705022c7,(natLimbs [0xb20e808504a04c08031,0x110e4141400723e428e]),0x2e40c0101909021c6,(natLimbs [0x17d853,0x56010be03c106020a09]),(natLimbs [0x17e063,0x460301d8542f6000a09]),0x17d8130180c2085,(natLimbs [0x64,0x281050bd8240760b0188]),(natLimbs [0x63,0x5604c7c40407050c108]),(natLimbs [0xb110284005d,0x540c40e8f88ba0881cb]),(natLimbs [0xc8,0xb2040520190410e0308])]
private def triD9Page133 : Array Nat := #[(natLimbs [0x204811,0x11647d0802840e1949]),(natLimbs [0x65,0x500747c41207a080a08]),(natLimbs [0x3202e026,0x32060608290102017ca]),(natLimbs [0x2f819c04408058,0x1e2024148591e02603cc]),0x4019818071622c86,(natLimbs [0x2c814203400438,0xf63e0a003806a04c10c]),(natLimbs [0x3c0580760ac1280b,0x1a0003008087a040a0d]),(natLimbs [0x4660ac00063,0xa14a0a003d0200cc04b]),(natLimbs [0xb2118859,0x46064040590280c21ca]),(natLimbs [0x1b02541080ac14024,0x260102617b0a6020acd]),0x6c083009810000562007,(natLimbs [0x360,0x19804c080fb0180e2088]),(natLimbs [0x640800b01500e010,0x828570bd8240960b01cd]),(natLimbs [0x1b182b,0x2002c7c020800562889]),(natLimbs [0x7e019,0x38040004380b12e2089]),(natLimbs [0xc80a807009810,0x8a80f0184130560802cc]),(natLimbs [0x22d8fb,0x201e02c0802800e1649]),(natLimbs [0x31813,0x14ac28058070501189]),(natLimbs [0x5a018414810,0xb1484298190b80e194b]),0x1920980c8080d05821c7,(natLimbs [0x10b2815,0x174280800d0561189]),(natLimbs [0x17e08008c0a41405a,0x3216c0c1610a01a1bcd]),(natLimbs [0x60520b0100c8,0x142144648a02b2020a0b]),(natLimbs [0x21e165,0x2a0202c0850a0562089]),(natLimbs [0x240460420880c438,0xb0598198190a0b01c0d]),(natLimbs [0x102a,0x405e22c160874040a08]),(natLimbs [0x5d,0x440800e80a0105021c8]),(natLimbs [0xa0b41201d01403401000,0x5a0b341c1620940402ce]),(natLimbs [0x17d05a09406805,0x705802e01a06404160c]),(natLimbs [0x408,0xc0a41702104c02407001,0x85841e01e0220c02cf]),(natLimbs [0x46016026820,0x480680800c2b058200b]),(natLimbs [0x1181780ba0a81601d,0x5942a1580d405404d])]
private def triD9Page134 : Array Nat := #[0x2f05002d04a060561f87,(natLimbs [0x1023029,0x585841c85028c044049]),(natLimbs [0x3691120d81482c,0x30b04070110a20e02cc]),(natLimbs [0xe21041f02c,0x30b44070110a20c02cb]),0x181300e020562085,(natLimbs [0x1416825,0x105f41c162064042089]),(natLimbs [0x178,0x28016825030030561f88]),(natLimbs [0x25023021,0x485841c85100051808a]),(natLimbs [0x528,0x12212418809000578088]),(natLimbs [0x2822,0x4005405008190582088]),0xc004028091f0500b06,(natLimbs [0xac02e82d,0x40180e8fa09a080b0a]),(natLimbs [0x5605e02e82d,0x40180e80d1f01a0b0b]),(natLimbs [0x3f02f050825035,0x540147c0cd04404158c]),0x12c024048f9050580a07,(natLimbs [0x5605e02e825,0x140380e8fa06a0a0b0b]),(natLimbs [0x3f02f050825035,0x440347c05a02a0a158c]),(natLimbs [0x368,0xd21241882904c040ac8]),(natLimbs [0xbc0740660a80d800,0x5a6141620130181002cd]),(natLimbs [0xc20be0300560880d808,0x596141620130081002ce]),(natLimbs [0x2f01c02e030,0x1fc0620a01301810c00b]),0x1602b01c0260a2886,(natLimbs [0x61,0x5e04203304602000233,0x1f4061620130581002cf]),(natLimbs [0x5d,0x440940500a020562088]),(natLimbs [0x87e0520b810826,0x120380083882c040a0c]),(natLimbs [0xb202e82c03a02006802,0x5947e15a09405410e]),(natLimbs [0x3f02f050825035,0x540147c0582b404164c]),(natLimbs [0x423001,0x21c41c8fe022080a09]),(natLimbs [0x1b40d00d21241a01e,0x7447f0110420e02cd]),(natLimbs [0x1a21041e01e,0x7447f0110420c02cb]),0x647c8560205682c6,(natLimbs [0x16805d04807405008,0x5947e15812405414d])]
private def triD9Page135 : Array Nat := #[(natLimbs [0xb40bc05d0480740500d,0x5947e15a06405414e]),(natLimbs [0x3f02f050825035,0x440347c0582b404168c]),(natLimbs [0x21b020846,0x12024148f907c040a0a]),0x1d03603c82907c042287,(natLimbs [0x3a044071,0x820e40482e0220c02ca]),(natLimbs [0x2f822c15800,0x2c80e16185402602158b]),(natLimbs [0x58045823,0x10b2c2a01407600158a]),(natLimbs [0x2034,0x305801c414026002b88]),0x1602b01c026082b46,(natLimbs [0x3a05e0b18fb,0x560104582407804228b]),(natLimbs [0x4605e0b18f8,0x11608c0603c0260a158b]),(natLimbs [0xb015c,0x880e0000fc026022089]),(natLimbs [0xbc1400a81302203c,0x611421d82c02016c10d]),(natLimbs [0x5001c2d0,0x590440803985805802ca]),(natLimbs [0x17c2c0,0x10161598f8200441cc9]),(natLimbs [0x500202d0,0x590440802c02b0161cca]),(natLimbs [0xb40ad850,0x40be160058566021cca]),(natLimbs [0x2b,0xa0b41280a01a008002d0,0x5980742215a0241202cf]),(natLimbs [0x15d05a09406804,0x2b01742201a0240c160c]),(natLimbs [0x5e0520b810826,0x120380080106c040acc]),0x8c02c04e030582006,(natLimbs [0x2f05002d04d,0x840d410158084061f8b]),0xc0a414851010500b06,0x3a01602403e030582007,0x5f41280a060582086,(natLimbs [0x2f05002d04d,0x840d414158084061f8b]),(natLimbs [0x41f021,0x4222420856022000a09]),(natLimbs [0x3203a048,0x34044080582820221ca]),(natLimbs [0x1b02c1,0x62040384b90a40e1189]),(natLimbs [0xd4,0xec0f8088f90a05082c8]),(natLimbs [0x5f,0x584248360580981c2b0,0x5a2024658110a02e02cf]),(natLimbs [0x8b,0xd803702c04807808810,0x560b442b0390121202cf])]
private def triD9Page136 : Array Nat := #[(natLimbs [0x2f85ac0a41201e,0x2c0e03885106202160c]),(natLimbs [0x2982f8,0x1cc044288f9050500449]),(natLimbs [0x2980cc09c0841001a,0x221402c800281041b0d]),(natLimbs [0x2c0,0x1c20c4108501107421c8]),0x41a048081580b0501fc7,(natLimbs [0x5f,0x5842483405c0981c2b0,0x592004658110a02c02cf]),(natLimbs [0x405c08410811,0x2f10e42805900212044b]),(natLimbs [0x2f856c0e417026,0x280616485106200160c]),0x34008f88740e2086,0xa020010391f10421c6,(natLimbs [0x2f81921241801a,0x20020000591f0d825cc]),(natLimbs [0x8b0d802602c,0x4c0440880101022160b]),0x8223e21c4,(natLimbs [0x17c076,0x700f80f0110120c2089]),0x1b1810280221fc5,0x440740360221c5,0xd98207f0222a05,(natLimbs [0xd808c,0x2c01c21d8240380ec149]),(natLimbs [0x363,0x5604c7c3f82880ec108]),(natLimbs [0x6c820c2582b,0x50c2a1630180e038b]),(natLimbs [0x1b02fe,0x2014041611f05101c9]),(natLimbs [0x2e82d02002800405,0x1f0ad80e16209a09020d]),(natLimbs [0x2e82d02a0080045c,0x2c0ad80e8f80740d410d]),0x5601980c0c90405821c7,0xd80241610480e2086,0x8b0d847c8510140e1607,(natLimbs [0x7406205007001,0x1f03380c178822081b0c]),0x1161b0812072082086,0xc024048f81205021c6,(natLimbs [0x87,0xbe04405d04a0540500c,0x2c0ad80e8fa0600f414f]),(natLimbs [0x2f819024424836,0x1c0647c4510505901cc]),(natLimbs [0xa0b412812,0x24021fe8f82b410208a])]
private def triD9Page137 : Array Nat := #[(natLimbs [0x2,0x1002047c851000b081c7]),(natLimbs [0x5f01b00901800064816,0x320a4bc8c91f0b0040e]),0x204088288240e25c6,(natLimbs [0x360,0x5fc04408829040500448]),(natLimbs [0x800fe030849,0x681780c8cb02020428b]),(natLimbs [0x3f06c01380f011,0x2c0e03803905208160c]),0x1f80200b2142b45,(natLimbs [0xbc0ca08,0xf01582c0460840a00b,0x1800c002b40701617d1]),(natLimbs [0x1682202804205001800,0x1941d01c2360360217ce]),(natLimbs [0x1441001e02c,0x6000642b40701622cb]),(natLimbs [0x1d01901682002c,0x220580c004070be1f8c]),(natLimbs [0xbe0550400780cc042c8,0x196141602b40708202ce]),(natLimbs [0xf9,0x200002f0181910e22c8]),(natLimbs [0x66,0x9006605905208408809,0xd94085108280e0a0f]),(natLimbs [0x6601602603b,0x5a044080ce0310e22cb]),(natLimbs [0x2c025,0x203240a0388a0fc22c9]),0x5f016017018820201f87,(natLimbs [0x56,0x3202e04c0660a40800c,0xc0622c0831f0fc0b0f]),(natLimbs [0x6602c,0x41d01c2c60360822c9]),(natLimbs [0x56033026036,0x32050043f31f05821cb]),(natLimbs [0xc80b,0x410019824028020002fb,0x1fa0501f018580fcc150]),(natLimbs [0x2034,0x201602b01b0415a1f88]),(natLimbs [0x4906,0xa08c1280b0115002d829,0x2c060645680710e2090]),(natLimbs [0x17c0c80d20540005e,0x3202c7e8100710ec10d]),(natLimbs [0xcc064815,0x163f80c8008260a21ca]),(natLimbs [0x59,0x3202d0430580440800c,0x63e1f98260380e22cf]),(natLimbs [0x10440660a0641d3,0x1f0b140a0388b406c10c]),(natLimbs [0x2d00b60840a008,0x3380d8f8110bec14c]),(natLimbs [0x5f,0x4110198220308c0658f8,0x580ad01e8141960a02cf]),(natLimbs [0x50560a40a803,0x3202f0180600e22cb]),(natLimbs [0x50164230,0x5a0741b02c00b0580aca]),(natLimbs [0x64059,0x2c06410008071161f89])]
private def triD9Page138 : Array Nat := #[(natLimbs [0x2202c828,0xc06408038820201f8a]),(natLimbs [0x410c1582203,0x602c002d05908c0e8144,0x19a04c242b40745002d2]),0xb4064080c88b0581f87,(natLimbs [0x2f80b612821824,0x20180242360380e1f8c]),(natLimbs [0x7404405c,0x980c40b018100581f8a]),(natLimbs [0xbe02c03005808c04000,0x196120eb01b0a022104e]),(natLimbs [0xd81340c8,0x92094088090280e208a]),(natLimbs [0x1ec2c04401601982e,0x320406603d0210e22cd]),(natLimbs [0x1640cd,0x200301f0188b6081f89]),(natLimbs [0x1980c8,0xb580c56b050fc21c9]),(natLimbs [0x4a,0x1a82182804804c09800,0x5a61415a03a03812c04f]),(natLimbs [0x82203304804c0980c,0x70b2c2a04a0360021cd]),(natLimbs [0xfa0800f01a013,0x201780c43b01812c00c]),(natLimbs [0x66010,0xbc0602a038a26082009]),(natLimbs [0x248350260540005b,0x1fc0640451007104c10d]),(natLimbs [0x21e815,0x1200c158f80900e2089]),(natLimbs [0x82182c02604005800,0x3a63f01d0d203812c10d]),(natLimbs [0x2fd,0x4a024300392f20c2088]),(natLimbs [0x9402e813,0x220980c0080900e200a]),(natLimbs [0x800b013409810,0xc0641443807022200c]),(natLimbs [0xbe128821,0x105e0670188220421ca]),(natLimbs [0x360,0x5f2054044111f80e0a08]),0x3a45802c1581008c2887,(natLimbs [0xe012811,0x1104c008288721425ca]),0xc2124180101908c21c7,0xd84081790480e2086,0x900348080b10e0a06,0x46a3f41405a2c0562087,(natLimbs [0x1288cb,0x22024000c91f80e2089]),(natLimbs [0x45a,0x56c0f8088f90a05082c8]),(natLimbs [0xcc,0x94044081400b20821c8]),(natLimbs [0x361,0x21004188f88240e1648])]
private def triD9Page139 : Array Nat := #[(natLimbs [0x5f057416812,0x24001fe8f82801d410b]),(natLimbs [0x2f8,0xec0e47c8512f05015c8]),(natLimbs [0x14,0x18424834038038001d1,0x1fc0e0688c91420802cf]),(natLimbs [0x1b201e02205007000,0x3a23e03b0390421202cd]),(natLimbs [0x2f83a80780880e,0x23f81c0d106208160c]),(natLimbs [0xca,0x2c024048f8070d82088]),(natLimbs [0x17c158,0x84048043fd1f0222089]),(natLimbs [0xbe0700a90920d804234,0x23e0408a91920a02ce]),(natLimbs [0x1b201e02205806000,0x5608c47f0390521202cd]),(natLimbs [0xbe04b016,0x108d4008311f022160a]),(natLimbs [0x748c81801e424834,0x324608290102002cd]),(natLimbs [0x6c03203f011,0x28004048280b21204cb]),(natLimbs [0x3601d03380f011,0x22024140760720c02cc]),(natLimbs [0x2f01a406800,0x8763e02f01807a04c10b]),0xa400410870042cc6,(natLimbs [0x9a02c048,0x820800c8090280e208a]),(natLimbs [0x60d4118250160202d82b,0xc0601856d0210401ce]),(natLimbs [0x2684805ec14820,0xb61580c03897a04c04c]),(natLimbs [0x2f022c10000,0x1061580c05897a0421cb]),(natLimbs [0x240,0x2f01a4108080710e0a08]),(natLimbs [0x17c2d30a410c15813,0x40615a03c06602160d]),(natLimbs [0xbe1580e208608c0980a,0x30b2c2a03c06600160e]),(natLimbs [0x17c0fa,0x860501d8088780c2089]),(natLimbs [0x50,0x460402f0180c1442b48]),(natLimbs [0x6502604406800,0xb63f80c03882608034c]),(natLimbs [0x138018028,0x720019843b1f022208a]),(natLimbs [0x25119016020831,0x4006c088081980e208c]),(natLimbs [0x1d31f01882182b,0x260086a03c06608160c]),(natLimbs [0x17c09208608c09808,0x4663e15a03c0660a160d]),(natLimbs [0xa0ac16801,0x40160070180600e22ca]),(natLimbs [0x418250260425c05b,0xa20a0000308700e208d]),0x1f033008000978102087]
private def triD9Page140 : Array Nat := #[0x19804028024031441fc7,(natLimbs [0x10e19825048023409815,0x1c0602c4100721447ce]),(natLimbs [0x2f9,0x920c410058190b221c8]),(natLimbs [0x1161b00e01a820414816,0x38164bc8510121301ce]),(natLimbs [0x1261b03305f820038829,0x2c0702c8510120d01ce]),(natLimbs [0x178,0x1020a4088010980e25c8]),0x5902142805a2c0562087,0x6c0b0c180042c0221fc7,0x1b18130180e2085,(natLimbs [0xc7c080,0x86081fd82c2c80e2089]),(natLimbs [0x8b,0x185820a0408760901c8]),(natLimbs [0x41028,0x5908c0ea162090160ac9]),(natLimbs [0xd8161833,0x563e1fe16407608038a]),(natLimbs [0x1181d0,0x1041881805c2c0561609]),(natLimbs [0x1b2083,0x5600c058542c01c1609]),(natLimbs [0x16009,0xc0a41702104c02407001,0xc0e1588cb020160a10]),(natLimbs [0x4a,0x2002e82a0500940a806,0x308d0b285209a03020f]),0x4601b80c0c82c20221c7,(natLimbs [0x22c3641001b814828,0x46c064281610920301cd]),(natLimbs [0xd817e086,0x520a4041610a05101ca]),0x6ca004288f90440e1607,(natLimbs [0x8c0bc0660520b010816,0x321402c511092021b0e]),0x1b08110140e2085,(natLimbs [0x250,0x2b010809018011441fc8]),(natLimbs [0x8810016026812,0x207580c43807810200c]),(natLimbs [0x105c084101d6,0x310e0b08510920101cb]),(natLimbs [0x42c021412815,0x10014290620600e208b]),(natLimbs [0x2f,0x3301a02e042080eb019,0x22124288c92f200044f]),(natLimbs [0x4105602282d,0x2405424141004061fcb]),(natLimbs [0x748c818018424834,0x10324600590020804cd]),(natLimbs [0xc80fc07808814,0x101c4008208721202cc]),0x1d033808831040262087]
private def triD9Page141 : Array Nat := #[(natLimbs [0xbc05d0540a05e83a,0x140482d0ba0a058030d]),(natLimbs [0x40820b800800,0x2801641e16602018118b]),(natLimbs [0x6009a0f41502d,0x305880403a02414160c]),(natLimbs [0x104a,0x6a0625d0520220e1188]),(natLimbs [0x1415028,0x2f01d41d052020508049]),(natLimbs [0xbc0a417001,0xa0611b0160120e030b]),(natLimbs [0x101882e,0x20002e061090581189]),(natLimbs [0x17a0a816020,0xb41482d0b82f4020b0b]),(natLimbs [0x30052,0x502540d00a0a4120b09]),(natLimbs [0x406c0a417004,0xc21382881e0220f804b]),0x12016424831050581187,(natLimbs [0x2b0,0x2fa062c80520240c0388]),0x2f01805c058564022c87,(natLimbs [0x4680d80c81c,0x8184270110520f804b]),0xb80c40c84e021150287,(natLimbs [0xb00b80b41081e020,0xca1282d0ba02015414d]),(natLimbs [0xda0a0849,0x68018088190520f804a]),(natLimbs [0x2f01301582b,0x308d0060140a810030b]),(natLimbs [0x202b,0x540902981c088020bc8]),(natLimbs [0x580ac811818,0xc6122c805408804c14b]),(natLimbs [0xbc064,0x980d00581c02810c149]),(natLimbs [0x202b,0x580300981c0a8100308]),(natLimbs [0x2d0,0x56607008054080182c88]),(natLimbs [0x2f019026032,0x408cc0e01408014c14b]),(natLimbs [0x1901582b,0x308c0a2054088020bca]),(natLimbs [0xda048064,0x880f00a00b03812c14a]),(natLimbs [0xb80c01741502d,0x705882905a174020bcc]),(natLimbs [0x2b,0x81101882e0020002c84c,0xc20f0b30090b257808f]),(natLimbs [0x5801941502d,0x70588050120a41340cb]),(natLimbs [0x2c02821241882e,0xc1425f0110320f804c]),(natLimbs [0x181482e,0xc058288180c20f8049]),(natLimbs [0x5a03803281d,0x70582c805209405414b])]
private def triD9Page142 : Array Nat := #[(natLimbs [0xb40be818,0xea0e2c805206405414a]),(natLimbs [0x5e0b00b8,0xc01741c0285a0142c8a]),(natLimbs [0x1581c213020834,0x2c01641f0110b257028c]),(natLimbs [0x5a,0x840e05d012010182088]),(natLimbs [0x208236,0x320780b0090520e0309]),(natLimbs [0x56022420838,0x2801780885928814030b]),(natLimbs [0x3802c849,0x608d40f0110520f804a]),(natLimbs [0x164,0x560b0060140a0560308]),(natLimbs [0x8a0b00b1818,0xc6122c805407804c14b]),0x2f05803203b058042287,(natLimbs [0x4,0x560b0041640a0560bc7]),(natLimbs [0x178,0xe81101c0540260a0a08]),(natLimbs [0xa0a8140b8,0xb40282d0b82c414030a]),(natLimbs [0x20b800146,0xa01642c9402cc02030a]),(natLimbs [0x282a,0x540203004a0a0581608]),(natLimbs [0x282a,0x54020bd052020500388]),(natLimbs [0x2e0360520b800804,0xc21211a81e0220f804d]),(natLimbs [0x230,0x1ac0640c8300ec0221c8]),(natLimbs [0x70,0xb21241901e0105621c8]),(natLimbs [0x4385f03404501d,0x28588a100807a0a818c]),(natLimbs [0x2f81a032038849,0x6c0622a15905059804c]),(natLimbs [0x1582500b01101881e,0x220581c8481f814118d]),(natLimbs [0x5602d01d,0x240486903d05014160a]),(natLimbs [0x230,0x2f03380c8190502022c8]),(natLimbs [0x17c256,0x220441481906c020449]),0x32808819051160406,0x4a0518088101f0564247,(natLimbs [0x79,0xd21981400a012c1581d,0x280e4080cc0a80217cf]),(natLimbs [0x2f85a0b0c16814,0xa08c1e4158a7802064c]),(natLimbs [0x33026031,0x20560684507905821ca]),(natLimbs [0x1600c806806c0c514,0x7a04c240505f14e87cd]),(natLimbs [0x17e0cc,0x6a04064810ad05687c9])]
private def triD9Page143 : Array Nat := #[(natLimbs [0x1680c8,0x5806c0c8100a02217c9]),(natLimbs [0x2fc19411019805,0x20322b44540105687cc]),(natLimbs [0x1a42c00700cc15818,0x198154083c8ad80217cd]),(natLimbs [0x14e17c140,0x16016c1605401056064a]),(natLimbs [0xf21982d0,0x16a040282f8ad43e104a]),(natLimbs [0x2070,0x980d00a03b038022088]),(natLimbs [0x208230,0x19c0640d010100942009]),0x5f01680815a010222087,(natLimbs [0x12885b,0x3c04408058280222009]),(natLimbs [0x17c0e01902a02c849,0x608d40c8c915021028d]),(natLimbs [0x9402c04e,0x220411a8180103e1b4a]),(natLimbs [0x2f84a03802f011,0x2a061188281101b804c]),0xbe015814010502b46,0x6d0be0208140102e21c7,(natLimbs [0x19830c,0xa012c140b88780217c9]),(natLimbs [0x5f81301e030,0x56a040298288702e02cb]),0xc217c03c0102e21c6,(natLimbs [0x1ec36c,0xa00cc140b88780217c9]),0xf61998281701421c6,(natLimbs [0xd80c812010,0xb10b101c0160b020b]),(natLimbs [0x81,0x820e0560000b81422c8]),(natLimbs [0x4a024418810,0xa20b04b00fc03c02420b]),(natLimbs [0x6d09441c021,0x20ac4bc82c03c02424b]),(natLimbs [0x1b02501c03441b011,0x20b100f0090703e02cd]),(natLimbs [0x70088,0xd21041c8310501622c9]),0x1060501200c070ac2b47,(natLimbs [0x2f8,0x5601cc1458c060141608]),(natLimbs [0x22c2080bc0a80f011,0x280203b039040240e8d]),(natLimbs [0x117022812,0x281c02c15a07014160a]),(natLimbs [0xbc0ce032070041d0,0xec0e4649781f814048d]),(natLimbs [0x2f8,0x41c044088202b20d8008]),0x19018424831040561047]
private def triD9Page144 : Array Nat := #[(natLimbs [0xa004b,0x3a0501c8101980022c9]),(natLimbs [0x5f0b2049825,0x220502815882800064b]),(natLimbs [0xca,0xe80701e0108202422c8]),(natLimbs [0x64094,0x980c409824001160ac9]),(natLimbs [0x2c81941081601b,0x380440a03b0401417cc]),(natLimbs [0xc81241101a013,0x380e20a8108b608028c]),0x1980e01a8108202422c7,(natLimbs [0x5005c090,0xb814c1045c00056064a]),0x5902f01e8100a60822c7,0x804c09824008120ac6,(natLimbs [0x104402604c04008,0x3a60686a03c09800c10c]),(natLimbs [0x3a033027019,0x34050488301f8141b0b]),(natLimbs [0x17c05d06407409010,0x2b02422803207014164d]),(natLimbs [0x10b,0x81241b02805c04408208,0x2882402f0381a251028f]),(natLimbs [0x14,0x1802c849068020e80cd,0x3c0e0688c91403f028f]),(natLimbs [0x2f841017808810,0x1ac0e0ea8181f20d800c]),(natLimbs [0x868090,0xc410c0a03c066082089]),(natLimbs [0x3202c04d0540a40e808,0xec04288438821160ace]),(natLimbs [0x1024036,0x5c0002c4385f0562289]),(natLimbs [0xcd0540a81280d,0x14422b0108705101cc]),(natLimbs [0x2602f02905c0980480e,0xad40c5108705f020e]),(natLimbs [0x1601b029,0x5c004002b50381022ca]),(natLimbs [0xd806404d,0x44094070100e10501ca]),(natLimbs [0x330,0x28032026800080be2288]),(natLimbs [0x2d0,0x3a03200e800080be2288]),(natLimbs [0xb40e8039,0x5208404800020be228a]),0x6c0b80015e0805e22c7,0x8202c010060be2286,0x4205802c0385f20c2287,(natLimbs [0x10404a,0x54088050000311417c9]),0x5806405a021144186,0x10e02c0400611417c6]
private def triD9Page145 : Array Nat := #[(natLimbs [0x6,0x520b8008002805e2287]),0x700c414800020be2287,0x9010815000030be2287,0xc0b8008002805e2286,0x8203201a800080be2287,0x2803202e800080be2287,(natLimbs [0x1a,0x3341502a03a00229140,0xec0412a8540740d404f]),(natLimbs [0x3203904a0640a40e800,0xb12142b0104a056118e]),(natLimbs [0x3e0520a40c451,0x2809580885106203020c]),(natLimbs [0x3406682a05a07402158,0x8ac0412a85209a0301ce]),(natLimbs [0x58,0x3202502d0400940005d,0x1a0c12b0150a01c118f]),(natLimbs [0x4a41702481e,0x280c47c85128209038b]),(natLimbs [0xb,0x81381482c040940a081e,0x220c42885928202038f]),0x14048188b0341f85,(natLimbs [0xda02c046,0x520340c8505605e22ca]),(natLimbs [0x5806c0a416024,0x30ac42a8185f202038c]),0x84587e0ac4045,0x174048188b4101f86,0x3f400850080ac22c6,(natLimbs [0x1d01a,0x320168220440740420e,0x20108a28550040d01d0]),(natLimbs [0x4103281081d,0x101780a85500056208b]),(natLimbs [0x580ad06803e,0x42084001590a05f020b]),(natLimbs [0x20c,0x12c044288fc0820a0ac8]),(natLimbs [0x82,0xad0680960420840c20e,0x200e4a08510020d020f]),0x410258080582b2002287,(natLimbs [0x2b01901942804d,0x1a004a10d106410104c]),(natLimbs [0xc809,0x1101e82a04407404058,0x58a0d40020e020fe0e90]),(natLimbs [0x13c08e,0x800c47c8512805e17c9]),(natLimbs [0x26,0x41c02682805a08812808,0x8201a855064100e8f]),(natLimbs [0x83017021042060a00e6,0x221406456906200158e]),0x5600e40c2f9004101f87,(natLimbs [0x410,0x560320182fd004101f88])]
private def triD9Page146 : Array Nat := #[(natLimbs [0x2b0,0x1920b4048511f41017c8]),0x5f0b000e800564101f87,(natLimbs [0xb011810826,0x102340c8005605e1f8b]),(natLimbs [0x2f10d,0x1602003c05c0841201e,0x200c42a819000ac17d0]),0x2124180107e2001586,0x5f05002e801034101f87,0x5fa0247c850080ac1047,(natLimbs [0x163040,0x8c078080890021222c9]),(natLimbs [0x820ac01a02c,0x4c0640c8090001c17cb]),(natLimbs [0x570a50b1064849,0x60020030101923e158c]),0x8a23e22c4,0x34010411f1162286,0xa020008f88a41022c6,(natLimbs [0x2501901101d03c,0x560ac030107f050c04c]),(natLimbs [0x6606c0740f011823,0x1083809854086000a0d]),(natLimbs [0x4,0x303e21d806021142947]),(natLimbs [0x84806,0xa0ac168030013a066821,0x3c0402c5100811422d0]),(natLimbs [0x6a82b05a06c0c070,0x19c042298500d010c04d]),(natLimbs [0xe884806a06c0e826,0x203241585008144c00d]),(natLimbs [0x2c034,0x36060670100a60a2889]),0xc01600f0101a0502947,(natLimbs [0x1901081d823,0x115ac7f0108a050c14b]),(natLimbs [0x2d0580740a0829,0x83202f0110320c228c]),(natLimbs [0x2c5,0x5a004700412821222c8]),(natLimbs [0x140c808,0x7e63ec100608a01022c9]),(natLimbs [0x1698250360640045b,0x1f00b808030080fc198d]),(natLimbs [0xca,0x780607e046026022088]),(natLimbs [0x1340750520840c0cb,0xa0178098088b010118d]),(natLimbs [0x20b41081e,0x203202d85300010208a]),(natLimbs [0x1600540901081e019,0x30338085130160a02cd]),(natLimbs [0x12820b05608c05801,0x30b017e04207016064d]),(natLimbs [0x13422012016414821,0x120140c5108a8100bcd])]
private def triD9Page147 : Array Nat := #[(natLimbs [0x4d03201a819,0x30b211a0400bc04208b]),0x5860228805e0212e2287,(natLimbs [0x5,0x300102005e0210425c7]),(natLimbs [0x1982b0,0x620a4004150381022c9]),(natLimbs [0x65032027013,0x10b202e81c08116208b]),0x4d008c0445e0203425c7,(natLimbs [0x104058,0x5a07809800978102089]),(natLimbs [0x2c81c,0x263e22c80b040fc2289]),(natLimbs [0x1141982c01200a4000cb,0x1fc0440c0587e010168e]),(natLimbs [0x66251068829,0x31140a0851010bf020b]),(natLimbs [0xd0,0xe0be01c4522b0581f88]),(natLimbs [0xcc1340d00ea06c0e80e,0x20322284580823e428e]),(natLimbs [0x580ac040818,0xa221580a0c909201020b]),(natLimbs [0x10415a0d01001841081e,0x28324a08510020d020e]),(natLimbs [0xb1064849,0x6c0402c08019200228a]),(natLimbs [0xa005808,0x80f41502d0440840e80d,0x94104362080b00651]),(natLimbs [0xc0a41702104c02407001,0xc100ae0110320c064e]),(natLimbs [0x80f41502d04409406800,0x4a0830ad04209a06064e]),(natLimbs [0x28,0xc0a41702104c02407001,0xc100ae01103212064f]),(natLimbs [0x6305642482e,0x220017c450a2206820b]),(natLimbs [0xb082603d0500840c20d,0x1f0161b10405f804164e]),(natLimbs [0x5600d80c81e,0x8247e009040c2064b]),(natLimbs [0x1600600b2138000b8,0x4123f0042f9040ac064d]),(natLimbs [0x16006c07a0b40e800,0x41a3e1b104209a0817cd]),(natLimbs [0x2c05601980c81e,0xa021060111f212038c]),(natLimbs [0x22c0c8,0xb2060070100ea082089]),(natLimbs [0x2c03a,0x3c004008f8080ac22c9]),(natLimbs [0x3382003806c0400b001,0x20647c0402b20817ce]),0x578088f87e2062886,(natLimbs [0x144,0x1c004008f90305e0388]),(natLimbs [0x5a,0x1101e82503407404080,0x4aa3f0410440240d414f]),(natLimbs [0xb082603805a0840c255,0x1f0170410405f804168e])]
private def triD9Page148 : Array Nat := #[(natLimbs [0x2b60320700b008,0x4a23e0430410520c064c]),(natLimbs [0xe00b2138040b0,0x4a23f0002f9050ac064c]),(natLimbs [0x86,0x323e42b0441005f0648]),(natLimbs [0x2551f03901e825,0x3a0304104209a0a17cc]),(natLimbs [0x1602b60320700b008,0x4a23e04304105212064d]),(natLimbs [0x1901701d019,0x300082002e0210425cb]),(natLimbs [0x3202c03c,0x640640c1780820a228a]),(natLimbs [0xc4158849,0x3c0447c2f87e20a820a]),(natLimbs [0x1411025,0x140286701208a0a1609]),(natLimbs [0x6704006c0400b009,0x102247c0410320a17cd]),(natLimbs [0x56424836,0x210447c4e87e41040ca]),(natLimbs [0x51823009,0x10560208f90505e40ca]),(natLimbs [0x1580c806c0640f010,0x2c100440410520817cd]),(natLimbs [0x3842c848,0x720cc0d0180b0341f8a]),0x204020192142885,(natLimbs [0x2c0,0x56c0640c8210505e0388]),(natLimbs [0x41c,0x1701582b0400800d804,0x81000585303812128f]),(natLimbs [0xac02e01b,0x303f0240cb01601020a]),(natLimbs [0x41980ac1400c,0xc0406604b03609020b]),(natLimbs [0x3402e01b,0x30150240cb05609020a]),(natLimbs [0x36019017411021,0x340540500e02056208c]),(natLimbs [0x3e,0x5c0002c438610562288]),(natLimbs [0x6,0x520b8008002805e2287]),(natLimbs [0xe01b029,0x5005800800190be228a]),(natLimbs [0x3304e82a05409406800,0xec0540c438a241301ce]),0x820ee15a8010341022c7,(natLimbs [0x3202c04807c0a414018,0x2c00400040060be228e]),0x1044148020820622c6,(natLimbs [0xa302e,0x1c000ac9c02f11417c9]),(natLimbs [0x6c,0xb00640720940d41481a,0x201780a8f87f056164f]),0x580ac01c0682b05e1fc7,(natLimbs [0x360,0x5801b8088080b0561fc8])]
private def triD9Page149 : Array Nat := #[(natLimbs [0x58,0x3203a82d034074028f8,0x7f0d98084520980f410f]),(natLimbs [0x9d41601101e,0x20024288fa5660622cb]),(natLimbs [0x3202603a03207404008,0x5800980805a080be25ce]),(natLimbs [0x2,0x1a03447c851010be8207]),(natLimbs [0x1415028,0x1a008000205f4101649]),(natLimbs [0x8130070010005002c81e,0x22084a08591f0be068e]),(natLimbs [0x400,0x1a20840c3f11f41022c8]),(natLimbs [0x27c2b8,0xcc064288f90405e0389]),(natLimbs [0x2e00e,0x20015a8191f05e0389]),(natLimbs [0xb00d007001,0xad40c8211f0be068b]),0x41c0447c854080564007,(natLimbs [0xb406682503407404000,0x7fa3e1b30120680f414e]),(natLimbs [0xd81600ca0940d41081a,0x20178083fd1f056168e]),0x580ac01c0302b05e1fc7,(natLimbs [0x2b0,0x6c0640c010190be1fc8]),0x6c0398088000b0561fc7,(natLimbs [0xb40700cd04a074068f8,0x7f0d980a15a09a0b01ce]),(natLimbs [0x3202603805a0881081d,0x82282005e02116168e]),0x820ac47c8510041017c7,(natLimbs [0x1411025,0x14020000285f4101689]),(natLimbs [0x2302481c,0x178081405f20a228a]),(natLimbs [0x208400,0x562061f88fa0820a17c9]),(natLimbs [0x10417d081,0x1f21404301219200158a]),(natLimbs [0xda02c040,0x7c0247e819051140bca]),(natLimbs [0x2f016012030000e0,0x602340c8f85620a17cd]),(natLimbs [0x1,0x920c2070111f0fc1587]),(natLimbs [0x2b00f01780c81e,0x220241409e08212064c]),(natLimbs [0x5603a02f019,0x38004040c90520c038b]),(natLimbs [0x1c01e02c849,0x680007880905032158b]),(natLimbs [0xb80ac14020,0x3800c0204001050128b]),(natLimbs [0x83402d82805808c1001b,0x180c00185303810104e]),(natLimbs [0xac02e01b,0x380c07c0cb01601020a])]
private def triD9Page150 : Array Nat := #[(natLimbs [0x3402c054,0x36070180cb05609020a]),(natLimbs [0xad808c1200b,0x10010670140860a0a0b]),(natLimbs [0xb003a04c,0x603e0660430160002ca]),(natLimbs [0xbe038054,0x980c02e04305608064a]),0x760b0018002c0be2287,0x220008b0561f85,(natLimbs [0xac0b1853,0x46030ae0d30002217ca]),0xbe044040000561f86,0x440730080e2285,(natLimbs [0x34811018,0xad0821291401940c0b0a]),(natLimbs [0x1901c82502a,0x409417c2082b1140b0b]),(natLimbs [0xbe15984b,0x463e1fa15c0860a044a]),(natLimbs [0x88,0xe85622982c0860901c8]),(natLimbs [0x18f8,0x1a60a1f98242b80e22c8]),(natLimbs [0x368,0x11608c7c3f408056c148]),(natLimbs [0x3,0x5800c002fb090562287]),0x5f0acc260042b01c1f87,(natLimbs [0x12820a,0x1c0348240cc2b05817c9]),(natLimbs [0x101e82a05,0xa0881081d01083418178,0x6c41012a0108213a0651]),(natLimbs [0x302905c08413009,0x1c004001401905e158c]),(natLimbs [0x80f41502d0440900a80d,0x9410436208050064e]),(natLimbs [0xb,0xc0a4170210480580480e,0x2001b281856212064f]),(natLimbs [0x1781482e0420980480e,0x20100c2b503032184e]),(natLimbs [0xa004407,0xa0a81682204a03400250,0x418041b2818564120651]),(natLimbs [0x5,0x2124180ca19c042287]),0x3a0500488290005e2287,0x2820a403011090be2287,0x4402401a8000805e2287,(natLimbs [0x101e82a05407400362,0x2841142a0150140c228d]),(natLimbs [0x94,0xb005d04c0740b40005d,0xa0bf00836208032118f]),(natLimbs [0x1602b00720b80c81c,0x221582056901032424d]),(natLimbs [0x60520b010818,0x8a25042a0110120c038b])]
private def triD9Page151 : Array Nat := #[(natLimbs [0x2c02b21241882c,0x4166428821010ac050c]),(natLimbs [0xd8160060,0x980f40d0450110017ca]),0x8480e1141f84,(natLimbs [0x4a,0x3202203a0500880c81d,0x178080087f0b0118f]),(natLimbs [0x1a82a,0x5a0080004a080b01289]),(natLimbs [0x27c0580980d81482a,0x32140208082f116158d]),0x308487e01c2285,0x424030081141f85,(natLimbs [0x146,0x520a4048190a05e0688]),(natLimbs [0x5781482e,0x20944048310a206038a]),(natLimbs [0x3a02501c030,0x5a0680c36208a0022cb]),(natLimbs [0x4074094040b0,0xb41142836500804208b]),(natLimbs [0x414,0x6cc1180c8f90a05f0648]),(natLimbs [0x16008e,0x820b80e0110021222c9]),(natLimbs [0x104158096,0x320701445905200184a]),(natLimbs [0x160159,0x920d0148290002a2289]),(natLimbs [0x1b02c4,0x7a06825045000be2009]),0xac0a0831094101f86,(natLimbs [0x3301c02a0420740405c,0x114101070150a0b1400e]),(natLimbs [0x1a822,0x4a0280404a080b01049]),(natLimbs [0x2202c04c,0x640640c0c82f200228a]),0x660ac40c2f9094101f87,0xb0158848064101f86,0x820ee17c2b1034101f87,(natLimbs [0x28c11810826,0x10220208010305e1f8b]),(natLimbs [0xe60800d810826,0x20564000410321417cc]),0x424831034101f85,(natLimbs [0xac03c05e,0x320641080019212038a]),(natLimbs [0x1580e80bc0640f014,0x10278208010420c064d]),(natLimbs [0x1d,0x1e02c84906c050040f0,0x13c1042c8f100208064f]),(natLimbs [0x25019,0x1081e0340560ac10023,0x6078083fc090acc050]),(natLimbs [0x41,0x3202103c0660b011823,0x10acc0f014090fec00f])]
private def triD9Page152 : Array Nat := #[(natLimbs [0xca,0x780c07e046026022088]),(natLimbs [0x19a08c10818,0x1a01c02f01009010208b]),(natLimbs [0x1a03202681b,0x3c0441045301010200b]),(natLimbs [0x82e,0x2032c00048800102088]),(natLimbs [0x18f8,0x1960a20204e026062888]),(natLimbs [0xac0ca07609004403,0x1f8108af01305812c0cd]),(natLimbs [0xe0,0xa606067013058122888]),0x19012808008041042887,(natLimbs [0x5a074064039,0x5004400058080be228b]),(natLimbs [0x1980ac15800,0x4ac04c0d8501a812c04b]),(natLimbs [0xa1341582d006014100ce,0x211402451303116020e]),(natLimbs [0x1340c3f3,0x1f6084044500e01022ca]),(natLimbs [0x1680e304a06c0c800,0x8b63f8080407e60a048d]),(natLimbs [0xc8,0xec04c041401a1022288]),(natLimbs [0x221,0x56018080c8280102048]),(natLimbs [0x440560a20c8,0x1220a40301019212228b]),(natLimbs [0x3302b832020039,0x5c044000101920c228c]),(natLimbs [0x3,0x1fc044058207e02e2287]),(natLimbs [0x33028024c10800,0x8ac04c7c3f00802cc14c]),(natLimbs [0x1101d00ea06c0d806,0x20322284580821447cd]),0x408a05e1f84,(natLimbs [0x1,0x420202c45b038101f87]),(natLimbs [0x452,0x2b00e1068fd040581288]),0xb0158819098101f86,(natLimbs [0x2b0,0x2803240c8007e8104188]),(natLimbs [0x3842c849,0x62004158180b8101f8a]),0x4a4560641601a0822b47,(natLimbs [0x3202c0360420880b000,0x1120340c5688b1040b0e]),(natLimbs [0x12a0840640a40e800,0xa20168268502c056118d]),(natLimbs [0x360520a808450,0x190578258110a0be1e4c]),(natLimbs [0x17,0x1601c0360520b825810,0x910f40c808560be1fcf]),0x16240800a090ac1fc6]
private def triD9Page153 : Array Nat := #[0xb1a044288fa092081587,(natLimbs [0x9708281081d,0x1a1402c1602b0240e8b]),(natLimbs [0x1900d810821,0x14040ac8008b105020b]),0xc0447c8502b20b0486,0x17808159000242286,(natLimbs [0x4b86cc1001c036,0x32060218105f10447cc]),0x118088105823e1586,0x2cc0020823e2085,(natLimbs [0x2e82d0460ac1081b,0x160022804808105408d]),(natLimbs [0x6a82b0520940d81b,0x61422804d02010c04d]),(natLimbs [0x2c8,0x46016410809028102088]),(natLimbs [0x1415828,0x3a00c0004d020102c49]),(natLimbs [0xa0a01080d,0x60006c048020102c4a]),(natLimbs [0xcc,0x200225c0f8001142088]),(natLimbs [0x2550520840d803,0xa0020b005809010118c]),(natLimbs [0x320280480840e81881c,0x2604289800ad016c10e]),(natLimbs [0x19016414821,0x320221c45882a060b0b]),(natLimbs [0x4a08340c2d0,0x5908c0e88182f05802cb]),0x148120045100b12e2287,(natLimbs [0x320540a3,0x5608c058002f0160b0a]),0x4a81201281b0103425c7,(natLimbs [0x2c818,0x7f63e404163040122289]),(natLimbs [0x8380688c9,0x5206c080c90a0f3024a]),(natLimbs [0x1282300960b40d819,0x104104102c21447cd]),0x561fc3c91f4122286,(natLimbs [0x65811,0x23e8080480c10e2289]),(natLimbs [0x2043f2,0x9009415160822148209]),(natLimbs [0x3f10b00a01181e,0x220402d0181c214068c]),(natLimbs [0x410,0x810fc011162092141e48]),(natLimbs [0x2b01001180c81a,0x2c12064061196041fcc]),(natLimbs [0x1b2083,0x56010218542c6020ac9]),0x1b1810000561fc5]
private def triD9Page154 : Array Nat := #[0x1b18130180e2085,(natLimbs [0x84,0x2b1050b18240860b01c8]),(natLimbs [0x1814829,0x338250102810e2289]),(natLimbs [0xd903405a,0x92061fe8f82c056228a]),0x19c12808060071141fc7,0x1b8270100b0561fc6,(natLimbs [0x3205005e00200033048,0x56a074048a11f0d8068e]),(natLimbs [0x21e166,0x223e42b049008100ac9]),(natLimbs [0x6c80d41081d,0x1f0161fd0482c056168b]),(natLimbs [0xac067048,0x6604808158090be1fca]),0x2f0101c0561fc5,(natLimbs [0xac0640c01001780c818,0xfc124048c91820a06ce]),(natLimbs [0x780c813017826026,0x220403c04905202158d]),0x1f0330260130081025c7,(natLimbs [0xcc,0x900b008053040161fc8]),(natLimbs [0xaf02905032053049,0x12064648a10a050068d]),(natLimbs [0x1c025033,0x46020658188205821ca]),(natLimbs [0x229158,0x1a40cc0c0cc090581f89]),(natLimbs [0x81d824,0x2032c0c160561161f89]),(natLimbs [0x8ad81b,0x1032c280d0120581049]),(natLimbs [0x25034,0x36070080f88260221c9]),(natLimbs [0x282d04206c15823,0x16002280c8091040b0c]),0x34c0c0c8090581f86,(natLimbs [0x408,0x40e81a02b058000b00ca,0x2b8128a182419858c0cf]),(natLimbs [0x4580b81300c810,0xa804066040876081f8c]),(natLimbs [0x65033,0x46028a20482c10ec0c9]),(natLimbs [0x1940cc1581a,0xd812c7c3f02c0d8c10b]),(natLimbs [0x580650330580015981c,0x2608c7e164090fc068e]),(natLimbs [0x206608c0d82b,0x1f0fc06515c0905821cb]),(natLimbs [0x81a02b0005806604a,0x2860306616303614068d]),(natLimbs [0x6e82b05a08c1280b,0x1600064048826060b0d]),(natLimbs [0xa06c0c3fb,0x1f03606445009058c10a])]
private def triD9Page155 : Array Nat := #[(natLimbs [0x250,0x101000c0482c0342048]),0x40c0cb021142085,(natLimbs [0x1,0x10fec7d82009a062287]),0x2080658108a8121fc6,(natLimbs [0xa1,0xb60602c8242c8121fc8]),(natLimbs [0x9406682a,0x5a0180a8502b01b404a]),(natLimbs [0x41b029,0x521c41c8560305e4049]),(natLimbs [0x4a05006682a,0x5a0180a8502b413404b]),(natLimbs [0x33411025,0x14021070150040c0aca]),0xc084108510005e0ac6,0xd21241880900c060b07,(natLimbs [0x28032046048,0x1fc0422e01b0080ec04b]),0x19015808084036082b47,(natLimbs [0x102a,0x4056228140824060b08]),(natLimbs [0xda0a00d209a0a006800,0x41a3e17d01c0240f410e]),(natLimbs [0x2,0x720e8208511fc0622c7]),(natLimbs [0xac1400e413416800,0x41a3e17d01c02411410d]),(natLimbs [0x410560a28fd,0x5a0084a8220940622cb]),(natLimbs [0x18427000,0x5f23f00884603082410a]),(natLimbs [0xda038066,0x8340484e0323e17ca]),(natLimbs [0x282a05003401000,0x8bc0542015a03a08034c]),(natLimbs [0x14019a0a8028f8,0x80a100af01203413410c]),(natLimbs [0x101f001,0x8564228091f05f80c9]),(natLimbs [0x3341102501403400005,0x8c040ac43a0340d414e]),(natLimbs [0x41b009,0x12224208fe0305e4149]),(natLimbs [0x308,0x1221241882904c060b08]),(natLimbs [0x8de0520b810826,0x120240083082c060b0c]),0xdc004008f9040560bc7,(natLimbs [0x6c05006682d,0x40180a8fa09a080acb]),(natLimbs [0xd8066825,0x140380a8fa06a0a0aca]),0xc024048f90505e0ac6,(natLimbs [0x6c050066825,0x140380a8f812a0a0acb])]
private def triD9Page156 : Array Nat := #[(natLimbs [0x26048069,0x920241445e03210064a]),(natLimbs [0x3604c079,0x820e40482e03212064a]),(natLimbs [0x1b4142,0x900e0102fa03a0221c9]),(natLimbs [0x2b01a82282a,0x5a0100843a0340d404b]),(natLimbs [0x81d842,0x2b23e42a01101c064109]),0x348460320221c5,(natLimbs [0x6d224423029,0x5804404856030d8424b]),(natLimbs [0x72,0x90be0ad044024061fc8]),(natLimbs [0x2b42403282d,0xa0282436203a1417cb]),(natLimbs [0x1b01f029,0x58564208510105f80ca]),(natLimbs [0x1416825,0x5142015a0940622c9]),(natLimbs [0x3341402d04409405008,0x41c0542015a0340d400e]),(natLimbs [0x101f021,0x48564208502fc064009]),(natLimbs [0x10414019a0881280e,0x2a100ae85012407400d]),0x3e03a01b0110f0206,0x190560230140360a2887,(natLimbs [0x17c2541001d41502d,0x4074281650140d01cd]),(natLimbs [0x67029,0x5404400056030582889]),(natLimbs [0x144,0x104068241650a80e2888]),(natLimbs [0x3202b029,0x54044001410110e038a]),(natLimbs [0x2f841419411025,0x140701e8502ca00818c]),(natLimbs [0x5f,0x23204a0710920d017021,0x4404064806032140b0f]),(natLimbs [0x80b813011,0x221428803909c06400a]),(natLimbs [0xc80780b810822,0x2215820361001300a0c]),(natLimbs [0x970be424039,0x6c10c088006cc0647cb]),(natLimbs [0x8b0b1017011,0x20238208090021380cb]),(natLimbs [0x4,0x740e07e0440360022c7]),(natLimbs [0xc8,0xa6042c40640360a2888]),(natLimbs [0x3e066036002000bc84c,0x282320388f92f20980ce]),(natLimbs [0x19,0x80d80480c0005e043041,0x98504648f92f20b80cf]),(natLimbs [0x40119018424833,0x28008080c905c061fcc]),0x7ec050030190920a2887]
private def triD9Page157 : Array Nat := #[(natLimbs [0x1f232030849,0x660406501104c061fcb]),(natLimbs [0xe0,0xd00f808096031441fc8]),(natLimbs [0x3600ea0b4003fd,0x1f80e0b101a09011410c]),(natLimbs [0x74032020039,0x520007d010872080a0b]),(natLimbs [0x6c0bf412808,0x7fa3e80c16206a0b01cb]),(natLimbs [0x5f232424833,0x280006501105c061fcb]),(natLimbs [0x38,0x5c0440a00109c061fc8]),(natLimbs [0x6c05141280d,0x1f0fe0b101a09a0b01cb]),(natLimbs [0x82032017009,0x18000430411f0502c8b]),(natLimbs [0x1d,0x320600780b21241a000,0x10c104048c91820b80cf]),(natLimbs [0xc80f017808814,0xc1004c8090920b80cc]),(natLimbs [0x23202b029,0x56040bc0c90ac06288a]),(natLimbs [0x19,0x80d0170210405e047041,0x98504648512f20180cf]),(natLimbs [0x1d,0x320300590920d0140c0,0x13c104108c91820180cf]),(natLimbs [0xc8,0xf80b80884900c062888]),0x500380c82c8061f86,(natLimbs [0x2c80a00d803,0xa03306616028602038b]),0xa00c82c8061f85,0x2c03281e014080501f87,0x7c0040311621c5,(natLimbs [0x101582b018000b00c8,0x2861306616304806038d]),(natLimbs [0x3281d82402802000160,0x286120158f87e8102c8e]),(natLimbs [0x6604c,0x2204288054036081f89]),(natLimbs [0x64073,0x563e1fa0182c6081b09]),(natLimbs [0xcc0840ec16000,0x2c63f0083f028858c10c]),(natLimbs [0xa00cb,0x463e1f8164030d8c149]),(natLimbs [0x160,0x1940f00a0440360a22c8]),(natLimbs [0x1401961281d824,0x205803004c088061f8c]),(natLimbs [0x204207,0x60a016023010580a00cb,0x942306585403858c010]),(natLimbs [0x1f03301a013,0x215b02201b01601024b]),0x100c140091442005,(natLimbs [0x3205c05d0040006a838,0x5fc058050ba1f0b0030e])]
private def triD9Page158 : Array Nat := #[(natLimbs [0x30f8,0x1ac0a1fc95907c080b08]),(natLimbs [0x1642c006c0b80c818,0x12002030f907c080bcd]),(natLimbs [0x1440800f814818,0x2c0387c05887018164c]),0xf40d0fa0a0590306,(natLimbs [0xc2064040,0x7a0087f0120410e0a0a]),(natLimbs [0x140,0xec0b87c3f907c080b08]),(natLimbs [0x5c0820d814800,0x80c3e16483d0305f810c]),(natLimbs [0x1582801c424836,0x52001ff0f903059810c]),(natLimbs [0x1161608d1,0xba0602d0fa0a4021b0a]),0x412021030874081646,(natLimbs [0x184158,0xec0b87c3f907c080b09]),(natLimbs [0x234,0xca068290f9074080b08]),(natLimbs [0x3203004d03803401000,0xec0487c0386c408160e]),(natLimbs [0xb202f02e,0x20140f0f80c059810a]),(natLimbs [0xb,0xc0b00f00801c004002fe,0x20b387e81907019810f]),(natLimbs [0x2b02b05042083e,0x52002030f90305f810c]),(natLimbs [0x3083a03202101d,0x70838091401f40d400c]),(natLimbs [0x190170040d0,0x17a0e1070101f105028b]),(natLimbs [0xb2162046,0x32062888380a05f810a]),(natLimbs [0x1040900b212418818,0x2bc042280c907014164d]),(natLimbs [0x3406405a,0x802f80843c0a0180e8a]),(natLimbs [0x2c8,0x1ac0640c8000c0598108]),(natLimbs [0x2cc05c0640f008,0x10838080610020f810c]),(natLimbs [0xad0ac02c838,0x410518085100a0b2030b]),(natLimbs [0xc2038059,0x920c16681900c080b0a]),(natLimbs [0x44059,0x820e1668180a05f8109]),(natLimbs [0x480590920d804008,0x41c041668190020f810d]),(natLimbs [0x66003,0xbf0130141f0560309]),(natLimbs [0x1d0,0x7806107013008082b48]),(natLimbs [0x32044064,0x980c10701404056c00a]),(natLimbs [0xcc,0x105002f014040562b48]),(natLimbs [0x308,0x198118084381f050c008])]
private def triD9Page159 : Array Nat := #[0x1901605f012040342087,(natLimbs [0x6405c0780c80c81e,0x10024260600405825cd]),(natLimbs [0xd0,0xc4061fd0f82c2121e48]),(natLimbs [0xd6,0x50fe4ac8391cc080b08]),(natLimbs [0x3029,0x5009800801090581648]),(natLimbs [0x10487c0c8,0xc03804b01209a06288a]),(natLimbs [0x1440720d817001,0xc3e42089103c080bcc]),(natLimbs [0x3c,0x620c00484903c0821c8]),(natLimbs [0x2b80d81482e,0x20103084903059810b]),(natLimbs [0x6406401a008000d0,0xb02f8090f86c408160d]),(natLimbs [0x1814828,0x1c004000210705e1649]),(natLimbs [0x59035817019,0x32001ff0f909c080b0b]),(natLimbs [0x81101b02e0105787f010,0xb2064244c92b10f810e]),0x1610fa0a05e2645,(natLimbs [0x2c0,0xc4062010fa040c20bc8]),(natLimbs [0xd6,0x5c0787c909070598108]),0x87d051070582645,(natLimbs [0x2881041b029,0x10187c8390305f810b]),(natLimbs [0x160141,0x920c00405903c0821c9]),(natLimbs [0xac140,0xec0b87c3f9030598109]),0x8188290fd030588106,(natLimbs [0x2c019019401000,0xec0487c36204a06824c]),(natLimbs [0xaf029,0x5c00403021030580309]),(natLimbs [0x302905c02007001,0xbf80881e0420e030c]),(natLimbs [0x2f819017006802,0x2f80900a1f018158c]),(natLimbs [0x6405c,0x72078041402c01825c9]),(natLimbs [0x19403401000,0x2b01687f01204050184b]),(natLimbs [0x2c80bc0a007001,0x20d87c8412b05f810c]),0x19018026010820102887,(natLimbs [0x5c06c0a417001,0x8184242cd03059810c]),(natLimbs [0x1601e0360520a007001,0x8184242cd03c081b0e]),(natLimbs [0x4643301c838,0x460702a0fc2c802830b])]
private def triD9Page160 : Array Nat := #[(natLimbs [0x10ca0c61241c95d,0x883f02b01401808c0cc]),(natLimbs [0x432420839,0x2b80380a0fc0a606830a]),(natLimbs [0x10cc0720f07e164,0xa60683200a2f808558c]),(natLimbs [0x3a018825018,0xad0be8ac0fc02a0081cb]),(natLimbs [0x6107482002a,0x30d88a102402a00818b]),(natLimbs [0x6805a,0x800405c3640103e2089]),(natLimbs [0x1640d0,0x4c0640c804022102889]),(natLimbs [0x590b0044841,0x30042c83600ac08424b]),(natLimbs [0x2c812213014818,0x10be4ac80402c0841cc]),(natLimbs [0x2c00b212420832,0x30d8c0c0508a02b810c]),(natLimbs [0x2b03a02003104d,0x340617e0101f411400c]),0x1201c0302fa094082087,(natLimbs [0x74064035,0x34061070100003e184a]),(natLimbs [0x208,0x1901605f0101a8142088]),(natLimbs [0xb216203e,0x320621c8410005f810a]),(natLimbs [0x2c00b21301c832,0x3c0221c8002c83e164c]),(natLimbs [0x2c03a03203281a,0x30838090200e413400c]),(natLimbs [0x680c80ba12822008,0x170198080488703e0e8d]),(natLimbs [0x59034046036,0x320703084900059810b]),(natLimbs [0x16603603207804008,0x41c050308490020f810d]),(natLimbs [0xac0440590820f01901c,0xc21206701041014164e]),(natLimbs [0xac140,0xe212418801030598109]),(natLimbs [0x140,0x1121041c05103c080bc8]),(natLimbs [0xa00910920d017008,0x10838088190020f810d]),(natLimbs [0x19010806003,0xbf80a0241f0ac030b]),(natLimbs [0x5607406601b,0x308380a0200c810c00b]),0xc010016020000ac21c7,(natLimbs [0x1580cc01403001800,0xc61307f01408607010d]),(natLimbs [0x5f032806003,0xc0500581c1f810030b]),(natLimbs [0x5006404b03405006003,0x83e0300422f808158e]),(natLimbs [0x2b03a03300d818,0xc6121070101f810c00c]),0x3181c0481021c5]
private def triD9Page161 : Array Nat := #[(natLimbs [0x32038064,0x80258084381f600160a]),(natLimbs [0xbe1041d2,0x34500b00fc07a00818a]),0x4101640c162040562087,(natLimbs [0xac064091,0x920c8081588b0140b0a]),(natLimbs [0xb015b014,0x2c00f81015909015020a]),(natLimbs [0x4105602440f010,0x8b8584a005007c08418c]),(natLimbs [0x2160,0x1201780815e040141588]),(natLimbs [0xb00b21201c833,0x2116158055030d9810c]),(natLimbs [0x17017011,0x202340c2b109c08028a]),(natLimbs [0x2f011,0x20ac0328180ac081849]),(natLimbs [0xbe10603a,0x7804c0a0401f6000a0a]),(natLimbs [0x818,0x3a83e2482c00b0581f08]),(natLimbs [0x18020,0x3a83e40c05c080b02c49]),0x5802e02e0f83a0581f07,0x3a83e02405c080b02c47,0x14058b10b42085,(natLimbs [0x8202e03d,0x24050450401f814160a]),(natLimbs [0x15817819c0640c089,0x22138204580a25f810d]),(natLimbs [0x202e,0x22040280200b0ac2948]),(natLimbs [0xa00e019212418158,0x15c104648a80a207810d]),(natLimbs [0xa3011,0x2023820051032138109]),(natLimbs [0x38033011,0x2c100ac0510320d810a]),(natLimbs [0x2,0x2b018c0c0c82c03e1047]),(natLimbs [0x58058064,0x980cc142b30341421ca]),(natLimbs [0x740b00ca0760a01601b,0x3018c2508c08414104e]),(natLimbs [0x640940f018162,0x2b03302181c19858828c]),(natLimbs [0x4101101a013,0x215ac0c2b01f812c00b]),0x4105707c0c8738081b07,0x4183e0180c87380817c7,(natLimbs [0x20c,0x1f010010810191141cc8]),(natLimbs [0x158,0x908307c4500c0e60648]),0x1801439c0410e0586]
private def triD9Page162 : Array Nat := #[(natLimbs [0xb9,0x920c15a81901c0a21c8]),(natLimbs [0x10e17c05e,0x220415a8180a20c038a]),(natLimbs [0x4,0x740e04a0440505022c7]),0x1260411a0f87d01621c7,(natLimbs [0x19810,0x4683f020058870241f49]),0x4683e05805b0210e1f47,(natLimbs [0x234,0x1f02402c43c080b01f48]),0x201a0b22c84,(natLimbs [0x438,0x4a017409010128142288]),(natLimbs [0xac0bc860,0xc20640884901c0a21ca]),(natLimbs [0x438,0xb00b808810120141588]),(natLimbs [0xc8,0x142124188190103421c8]),(natLimbs [0x438,0x5fc044088180a20c0388]),(natLimbs [0x5d03b,0x48040b02b30341422c9]),(natLimbs [0x2c40f00d81c,0x203222a0cc2c024828b]),(natLimbs [0x5f05804a04c,0x6032c0e0cc2c414068b]),(natLimbs [0x10e12804406608012013,0x26070442b405812c04e]),(natLimbs [0x87095019810,0xb281104580c05812c0cb]),(natLimbs [0x5809a0c81081d,0x14020398180610421cc]),(natLimbs [0x2e04e,0x5c010bc8302b1158089]),(natLimbs [0xb012022822,0x400740500a0280e208b]),(natLimbs [0x5,0x44094050082f05021c7]),(natLimbs [0x1601b029,0x5c004002b503c04288a]),0x10e17c2ea0220c2286,0x10e815001064042286,(natLimbs [0x46,0x43806a82a0500940e800,0x88574290150141301cf]),(natLimbs [0x230,0x1aa0680d0300ea0221c8]),(natLimbs [0x70,0xb4128188180108c21c8]),(natLimbs [0xc0a414819,0x2800e4048560220c228a]),(natLimbs [0x82e049,0x323e42b011282090389]),(natLimbs [0x205a0840e802,0x160be8320201c118b]),(natLimbs [0x10270290505002c834,0x2fa0842b0110b250038d])]
private def triD9Page163 : Array Nat := #[(natLimbs [0x17814828,0x56a0640483602214038a]),(natLimbs [0x4,0x1221447f011050570207]),(natLimbs [0xe817d0440880e80a,0x28a140690150040d01cd]),(natLimbs [0x1021,0x3a0280405a0280e2088]),(natLimbs [0x2082b012c08410819,0x2821506880007c04418d]),0x2402c8002bc042286,(natLimbs [0x2203d06a0a81101d,0x105e02c0307f4040e8d]),(natLimbs [0x28017810821,0x323842883602200158b]),(natLimbs [0x1601b021,0x40ad40c85602200184a]),(natLimbs [0x2082b6,0x32078088090020c0389]),0xa50b04248360223e1587,0xbc004008f90405e1587,(natLimbs [0x282a,0x540002d0100ea081608]),(natLimbs [0xbf800806,0x805647c8190420d808a]),(natLimbs [0x5e,0x12030008f90505e1588]),(natLimbs [0x8a0881101a,0x101621d04202a0a160b]),(natLimbs [0x5fc08413009,0x102382081905c04418b]),(natLimbs [0xbe15b019,0x302382082904c04418a]),(natLimbs [0x70849,0x600a42d81e020344289]),(natLimbs [0x2c040,0x700800c458010ac1f89]),(natLimbs [0x56,0x740bc0cb0660a01601b,0x3004000048068101f8f]),(natLimbs [0x2f82f017024040,0x780c014018000ac1f8c]),(natLimbs [0xbc074,0x980c0060101f6002289]),(natLimbs [0x680740560b01200c,0x600288453038100bcd]),(natLimbs [0x2f80e81301982c,0xfcc7d81c02810c10c]),(natLimbs [0x580acc1201b,0x38021f98fb058100bcb]),(natLimbs [0x2f82f813019824,0x163e1f981c02810c14c]),(natLimbs [0xd0,0xb806c0e0100a60a2888]),(natLimbs [0x4,0x560b0018030381022c7]),(natLimbs [0x2c81a60b00d818,0x18001f98fb0481022cc]),(natLimbs [0xb415982403607004003,0x1f0fcc1817c02810c14e]),(natLimbs [0x17c17c09011019824,0x10001f98fc0260a158d])]
private def triD9Page164 : Array Nat := #[(natLimbs [0x2b0,0x4600d00d81c0805e1f88]),(natLimbs [0x2b0,0x3a00d00d81c0805e1f88]),0x5f05f026033038101f87,(natLimbs [0x1081e0340560ac10023,0x6061fe01056812c04e]),(natLimbs [0x60b011824,0x16020002b30381221ca]),(natLimbs [0x2,0x780d0200fc026022087]),(natLimbs [0x20920780cc16003,0x606c7e04402812c10c]),(natLimbs [0x207808c1200b,0x145702201305812c0cb]),(natLimbs [0xe00b01501a01b,0x381021d82402812c14c]),(natLimbs [0x202b05602006003,0xacc0e01304812068c]),(natLimbs [0x101582b,0x606c2a0101a812c049]),(natLimbs [0x2e822,0x420740500a0280e2089]),0x178170002b05e2286,(natLimbs [0x5,0x440940500d0341221c7]),(natLimbs [0x6,0x520b8008060220c2287]),(natLimbs [0x6,0x520b8008060220c2287]),(natLimbs [0x1642c505a0680e800,0xe0ff47d0120980f410d]),(natLimbs [0x1780e41281a829,0x30161fe8fa0280e164c]),0xb00340587f0578086,(natLimbs [0x22c1920b81240c851,0x1f85e95882101251808d]),(natLimbs [0x1602603d06a0a80e80a,0xa3e01904202104164e]),(natLimbs [0xa005c09c00400834,0x2f21647f01501250068d]),(natLimbs [0x56017007001,0xa064070111f20c068b]),0x47c8560205621c5,(natLimbs [0x2d01ca0940d01d,0x10001fe8fd0541221cc]),(natLimbs [0x5a05f41281a,0x3a021fe8fd0540c21cb]),(natLimbs [0x2f41281a821,0x30161fe8fa0280e168b]),0xad80c81e0220c1fc6,0x7005e020561fc5,(natLimbs [0x101c02d04408806804,0x1141002c17d06404168d]),(natLimbs [0x28017027009,0x185f4008311fc04158b]),(natLimbs [0x2f81c017804808,0x11a0647c2b105c04418c])]
private def triD9Page165 : Array Nat := #[(natLimbs [0xac07405e,0x32078088090520c038a]),(natLimbs [0xf0,0x1c01e02c808560042c88]),(natLimbs [0x2f01101d03c,0x560ac003fc02050c04b]),(natLimbs [0x4,0x46090058082f05021c7]),0x1700c0f80014a21c6,(natLimbs [0xb01501e01b,0x381021e0130480cc14b]),(natLimbs [0xbe02b,0x5800c01824020500689]),(natLimbs [0x2f80f011824,0x160221e0440260a0a0b]),(natLimbs [0x103c,0x30010200fc026022088]),(natLimbs [0x2f015026034,0x381021d82402016c14b]),(natLimbs [0xc40c2d0,0x5908c0e839c0805e02ca]),(natLimbs [0x8,0x6c0170218f83a0e61188]),0x6c0170218f8460e60e88,(natLimbs [0x1682c8,0x46074026040730161609]),0x4602c282d0730341647,(natLimbs [0x2b,0xa0161b2040590e61688]),0x2c60ac0017b060562287,0xbc0702b0641fc5,(natLimbs [0x2b02c834c19823,0x105ec2a15c02022c00c]),(natLimbs [0x308,0x11602c2a19402056c008]),0x440730080e2285,0x56608c0d8f87f0220bc7,(natLimbs [0x178,0x116090098f82b0fec148]),0xc158040705e2285,0x15981c0705e1fc5,(natLimbs [0x2203a,0x54074000587f05e1189]),0xbc0a4148510105e1587,(natLimbs [0x3029,0x520241881e022140388]),(natLimbs [0x101d025,0x140202e08a0805e0e89]),(natLimbs [0x5c,0x5c084108510005e1588]),(natLimbs [0x5f039810826,0x80564008190a20d808b]),(natLimbs [0x2b01d03202f019,0x32004130401320d808c])]
private def triD9Page166 : Array Nat := #[(natLimbs [0x1e,0x3a0640780b21241a028,0x13c104108591e201808f]),(natLimbs [0x2c019017810821,0x340580480d0305e21cc]),(natLimbs [0x2c41c033814829,0x44044041410a0d9024c]),0x47c8540905027c5,(natLimbs [0x20b,0x1702103a05207400254,0xea140be0322b12f404f]),(natLimbs [0x6,0x201c02f038282022087]),(natLimbs [0x2c4365,0x21447d049040564049]),(natLimbs [0x5c05e0520b0102f8,0x6214026818582021b0d]),0x4200ac1190a45e1846,(natLimbs [0x1920b810822,0x21040a0851000d80bcb]),(natLimbs [0x20c0c41681181d,0x120602e8502fa00184c]),(natLimbs [0xb00bc084102f8,0x6214026818582001b0c]),0x610562004,0x8f90110e2084,(natLimbs [0x970b1827019,0x300217c0300923e1b0b]),0x1010c22083,(natLimbs [0xa50d802303e,0x22040042b00723e160b]),(natLimbs [0xd8066013,0x203f02405b0160101ca]),(natLimbs [0x32040054,0x260502405b0560901ca]),(natLimbs [0x3026,0x10338241402c20621c8]),0x6c01680c161040562087,(natLimbs [0x1416810,0x9302002c3082ba082289]),(natLimbs [0x6,0x30198240c82c20821c7]),(natLimbs [0x114067001,0x198248f82b2081b0a]),(natLimbs [0x5a,0x3c024048f81205621c8]),(natLimbs [0x10f0b2825,0x201747c15812a0a158a]),0x19c0622c8f8120580f47,(natLimbs [0xca,0x2c024048f8070d82088]),(natLimbs [0xfc1b3011,0x2216c0c0d607038428a]),(natLimbs [0xfe163019,0x3232c0806609020428a]),(natLimbs [0x80,0x42042091590a40e1848]),(natLimbs [0x16004b,0x50320703082b05e22c9])]
private def triD9Page167 : Array Nat := #[(natLimbs [0x22,0x3802504405606c004f8,0x1980e819852286020bcf]),(natLimbs [0xbc0ba,0x86090080582b1161f89]),0x1c6060640486105e1f87,(natLimbs [0x42821033,0x5033008178580561f8a]),(natLimbs [0x25034,0x36070080f88260221c9]),(natLimbs [0xcc,0x560a040810876062888]),(natLimbs [0x2b41960b40a003,0x1f03240815b040fc184c]),(natLimbs [0x17a0680ac16004,0x198128a00cb0485e0acc]),(natLimbs [0x1f82b0,0x192050058f82b02421c9]),(natLimbs [0x10340460900417c,0x198128a00cb0585e0acc]),0x1700c050041441f86,0x60ac0d8001905e2886,(natLimbs [0xb2c14403,0x1f0320ac438076080bca]),0x100c7c0cb0505e21c6,0x32c158002f05622c6,(natLimbs [0xfcc7d82b,0x46060700c82f0c222ca]),(natLimbs [0x17819,0x410819828038010098fa,0x1a80f0bc2c07e13ec110]),(natLimbs [0x5a032c1201b,0x3802c7c3f01105ec14b]),(natLimbs [0xbc0c80b410c12008,0x804c7e1782b0fc070d]),0x582b05e2884,(natLimbs [0x9f04541409b,0xa0320ac0e00705ec04b]),0x1c606000080070fc0bc7,(natLimbs [0x4500840cb,0x5606c001781c41022ca]),(natLimbs [0x4,0x1980b008085020562887]),(natLimbs [0x119031,0x20328360482b4101f89]),(natLimbs [0x2f,0x41081a02c0060006603a,0x1a8128a180c1985ec0cf]),(natLimbs [0xe90d419808c12813,0x10204098502b600184d]),(natLimbs [0x5f01180b,0xa0330661782b600070a]),(natLimbs [0x250,0x4804c08008568121fc8]),0x1f033009813018102087,(natLimbs [0x4,0x28001fd8fb038122287]),(natLimbs [0x8203202c02c,0x380402a163048121fcb])]
private def triD9Page168 : Array Nat := #[(natLimbs [0xa0ac14021,0x1a002080480300e2c4a]),(natLimbs [0x1,0x100c7d82807a062087]),(natLimbs [0x2642550560a41009b,0xa05e04004d0300ec04d]),(natLimbs [0x104080,0x5e00c0481c00e2049]),(natLimbs [0x162128821,0x32020648cb0280e208a]),(natLimbs [0x1b00a1,0xb6064080590480e2009]),(natLimbs [0x2081c020414410,0x2b2020be82007012428c]),(natLimbs [0x1608c8,0x17206c080c90480e2009]),0x41405b0310e2005,(natLimbs [0x1,0x52000644130280e2007]),(natLimbs [0x33810822,0x2c024048cb02056208a]),(natLimbs [0x3014,0x2f11647c854092020a08]),(natLimbs [0xb0019010,0x6103381c8cb02050200a]),(natLimbs [0x17e828,0x80a3e40c0582f0c21649]),0xc0406805e070502006,(natLimbs [0x340640a00b803800801,0x1f01801e818582081b0e]),0x10047d081040b01846,0x1b08f90a05627c5,0x65010820202005,(natLimbs [0x2f8,0xb2068084051f0222088]),0x2f010110502005,(natLimbs [0x5405e012030000c8,0x58a064648a91f020070d]),(natLimbs [0xb006c0c81801780c818,0xfc124148c901230040e]),(natLimbs [0xd80780c8,0xbc0440880905026160a]),(natLimbs [0x5,0x560b40180303a042887]),(natLimbs [0xa0ac14021,0x1a0021c038020122c4a]),(natLimbs [0x2d015608c04800,0x8063e0ac04807a04c14c]),0x17416805020562886,(natLimbs [0x27c2350560a41009b,0xa05607003d02012c04d]),(natLimbs [0xe504609405808,0x101040ae81007012c00c]),(natLimbs [0x2c8,0x460164108090280e2088]),(natLimbs [0x202b,0x50030018040705022c8])]
private def triD9Page169 : Array Nat := #[(natLimbs [0x10a00f8,0x198070084130080e2949]),(natLimbs [0xc80b80f00e013,0x20150a043b0460b018c]),(natLimbs [0x600b60a00e013,0x26002098fc076080a0c]),(natLimbs [0x4,0x380407c0008712e2087]),0x190150098100b60a2887,(natLimbs [0x182b,0x263e02c0482b1041648]),0x100c7c05b050562086,(natLimbs [0x9904541409b,0xa0160bc08009056c04b]),(natLimbs [0x2141280b,0x110e02c178096000aca]),(natLimbs [0x4384a08c411801,0x1040ac17d0100e47cc]),0x5803240c8090481221c7,(natLimbs [0xd816a080,0xb20b0be8210a80e160a]),(natLimbs [0x64,0x281050bd8240960b0188]),(natLimbs [0x18f8,0xc60ac0a10c09050c108]),(natLimbs [0x85808405d,0x5a054001581080c228a]),(natLimbs [0x6,0x301b8240c90105821c7]),(natLimbs [0x1320880840640b40a800,0xb81a8268542c057404e]),(natLimbs [0x6c82002f029,0x54064041610a0b101cb]),(natLimbs [0xd01902981482e,0x90504288c9142020acc]),(natLimbs [0x10f0b2815,0x10160428502ba00184a]),(natLimbs [0x17810822,0x305821c851000b101ca]),(natLimbs [0x2b810820,0x192144648a82b200070a]),(natLimbs [0x58,0x360640c00bc0640e008,0xcc124648c10020804cf]),(natLimbs [0x6c03202f011,0x280207880104026160b]),(natLimbs [0xa282a,0x5a00801015014120ac9]),(natLimbs [0xbe82a,0x5a0080280a0201a0ac9]),(natLimbs [0xbe822,0x4a028068020240c0ac9]),(natLimbs [0x1450540b406802,0xa100ad01209407410c]),(natLimbs [0x2fa0a816802,0xa100ad01a0201b410b]),(natLimbs [0x17d0440940500d,0xa100ad01a0240d414c]),(natLimbs [0x5e07c074,0x980d00e01301810c00a]),(natLimbs [0x50038054,0x980d00a01b05810c10a])]
private def triD9Page170 : Array Nat := #[(natLimbs [0xa282a,0x5a00801015044120ac9]),(natLimbs [0xa2822,0x4a02805015050240ac9]),(natLimbs [0xbe822,0x4a0280682a0240c0ac9]),(natLimbs [0x5007c08c,0x980d00a01b0180ec00a]),(natLimbs [0x5e044054,0x980d00e0130580ec10a]),(natLimbs [0x1450540b412802,0xa100ad01209407404c]),(natLimbs [0x28a0881280a,0x1a100ad01012407400b]),(natLimbs [0x17d05a0881280a,0x1a100ad01a0240d400c]),(natLimbs [0x67029,0x5808808851010501b09]),(natLimbs [0xce,0x4208808851000501b08]),0xbe4248360323e1b06,(natLimbs [0x22c366,0x220580c801012120449]),(natLimbs [0x28a0b409012,0x10147e82007412228b]),(natLimbs [0x282d02404006802,0x1174128f81040c228c]),0x3203016104c0621c6,(natLimbs [0xd8400411,0x1f0100b30190920901ca]),(natLimbs [0x2f03301b001,0x85047c849040d980cb]),(natLimbs [0xbe83282502405405008,0x1140621e8f80740d414e]),(natLimbs [0x5f032048849,0x6c022288f90505980cb]),(natLimbs [0x66036012020bc84c,0x2823247f01d0025e040d]),(natLimbs [0x100030849,0x600846581603020428a]),(natLimbs [0x7e0d8163011,0x201d81c82904c06424b]),(natLimbs [0x411014814,0x60006507407050128a]),0x19411008814070501f87,0x300c0f80011621c6,(natLimbs [0x12c15823,0x160015a038190501cca]),0x7008408458170fc1cc7,0xa00287e0e60405,(natLimbs [0xa20c81981301982d,0x263e408083040fc158d]),(natLimbs [0xe60650440560b000143,0x941d01e8107e806c10e]),(natLimbs [0xa00cc0980cc12814,0x1022c7c8107e60a158d]),(natLimbs [0x39c19,0x3282182402205004143,0x963f01e814030fcc150])]
private def triD9Page171 : Array Nat := #[(natLimbs [0x22a04c,0x780d008053048061f89]),(natLimbs [0x7e410c16014,0x63e06603c0360817cb]),(natLimbs [0x2023,0x48020660181160a17c8]),0x1920500c0388b8041f87,(natLimbs [0x50c25043,0x480403004c078061f8a]),(natLimbs [0x44084,0x980d00c8140200e1f89]),(natLimbs [0x60b01200b,0x10320a184c03022104a]),0xc15a038190e617c6,(natLimbs [0x2b4,0x70020658f8410e61288]),(natLimbs [0x2b4,0x70000658f84a0e61048]),(natLimbs [0x1f41001e034,0x260421e01b01812c00b]),(natLimbs [0x66034,0x211402a03b048062009]),(natLimbs [0xcc,0x1c004008f9040501b08]),0x19c024048f9050501b07,(natLimbs [0x748c80f21241a020,0x1820a06701918202040d]),(natLimbs [0xd806407e,0x220440482e0321204ca]),(natLimbs [0x6c095016013,0x260025d8502880ec04b]),0x7808c1200b0105021c7,(natLimbs [0x1b00cc,0x26040000fb0180e2089]),(natLimbs [0x458,0x6c804c0800c076082088]),(natLimbs [0x40044,0x26040000289780e2089]),(natLimbs [0x6408810015026013,0x214420a01b0580ec10d]),(natLimbs [0x6c0bec16013,0x28002098fb0480e0a0b]),(natLimbs [0x360,0x4a009009814076022088]),(natLimbs [0x2fc0841001e013,0x203f00c43b0180cc00c]),(natLimbs [0xc80c015022013,0x211501e01b05609018c]),0x1b001b020501fc5,0x440730181021c5,0x6c60ac098f87f01c0a07,(natLimbs [0x6c820c2582b,0x50c2a16301806038b]),(natLimbs [0x1281450540b40a804,0x2ca1404101a0900f404d]),0x320348082cc0621c6]
private def triD9Page172 : Array Nat := #[(natLimbs [0x4586c820037029,0x5c060b08510920301cc]),(natLimbs [0x2fc0a414810,0xc21443084e032021b0b]),(natLimbs [0x8204004d,0x240400101807022200a]),(natLimbs [0x1810820,0x8705980c8510920101c9]),(natLimbs [0x8204106005a08812815,0x14070b28500740d400e]),(natLimbs [0xbc0cc06c0841084c,0x282324280892f20180cd]),(natLimbs [0xe818018424830,0x192004108c918c0604cc]),(natLimbs [0x1901e02f011,0x201c21c8210920180cb]),(natLimbs [0xc0a414020,0x1c0040083e0220c164a]),0xfc21f0fa0220e22c6,0xfc21d0f86520e22c6,(natLimbs [0x2d81a,0x43e40c0381a10422c9]),(natLimbs [0x409,0x81041b029000510bc05e,0x1f20f0b085e04251808f]),(natLimbs [0x9a0f40e802,0x1c01f00a0243e160b]),(natLimbs [0x22c3f2,0x940c87c439074041649]),(natLimbs [0x2fa0f416802,0x5801d0220205025cb]),(natLimbs [0x2e0460520b800804,0x2c20e16681e0220d810d]),0x20214425c3,(natLimbs [0x2e04e0520b800804,0x2f20c16681e0220f810d]),(natLimbs [0x740be81a,0x305941c0fa06405400a]),(natLimbs [0x5d,0x520606803a024082088]),(natLimbs [0x41059025023019,0x385841c8060420d808c]),(natLimbs [0x12016426041,0x68580ac83900c04164b]),(natLimbs [0x3402d042,0x7a0c0bc0320203e0e8a]),(natLimbs [0xb3027019,0x385e4188060420f808a]),(natLimbs [0xac02c839,0x315a0a051602200164a]),(natLimbs [0x2402c849,0x60b340f0110020f810a]),(natLimbs [0x6101a02c841,0x70b340f0110020d810b]),(natLimbs [0x6,0x520a4000582f0581647]),(natLimbs [0x5c,0x1a008010fa0405e1588]),(natLimbs [0x3029,0x5c0040081e0420c0b08]),(natLimbs [0x4a00a,0x3940d0120943e0389])]
private def triD9Page173 : Array Nat := #[0x390305e2b84,(natLimbs [0x860cc0e003,0x5e01a0fc02808158b]),(natLimbs [0xac0ea01b,0x360c0bc0fc02810c00a]),(natLimbs [0xc20be048,0x880c01602402600158a]),(natLimbs [0x100c,0x60107d81c088080bc8]),(natLimbs [0xad001803,0x605f07e01404810c0ca]),(natLimbs [0x4,0x6000a20fc0405e1587]),(natLimbs [0x2b0,0x3a806c0e0202f810c008]),(natLimbs [0xc20be04c,0x6402c0e01404810c00a]),(natLimbs [0x74,0x880e04a0101f6001608]),(natLimbs [0x11602e802,0x3541d0f82f408160a]),(natLimbs [0x2c9,0x320021f0fe0220e22c8]),(natLimbs [0x15c08c0a414801,0xb20f0b005e042560bcc]),(natLimbs [0xb1401000,0xea0f8050121fa06824a]),(natLimbs [0x2c02821241b029,0x10f87f0110320f810c]),(natLimbs [0x408c0a417001,0x85841c81e0420d808b]),(natLimbs [0x88c09211817001,0xc0587c8310320f810c]),0x5601a42083e0220c25c7,(natLimbs [0x162,0x1800c020fc020560348]),(natLimbs [0x1d0,0x2c00f00e0240201a2b48]),(natLimbs [0xb0088,0xd81301a024026000ac9]),0x28800c020fc040560bc7,(natLimbs [0x178,0x2c81101c0fc02050c008]),(natLimbs [0x178,0x707507c4581a0e602c8]),(natLimbs [0x1d4,0x1f00c0110080b0e622c8]),0x3a83e020058738081587,0x907507c058738081607,0xa02c3985a8082086,0xba008010f8060ac22c7,(natLimbs [0x1440920d814829,0x2170bc05e042500b0c]),(natLimbs [0x200d,0x4000ad0121f01c1608]),0x2ba0080300a1f0500b07]
private def triD9Page174 : Array Nat := #[(natLimbs [0x16405907c0a40f001,0xc3f8089590820d810d]),(natLimbs [0x16405906c0a40f001,0xc3f8089410920f810d]),(natLimbs [0xb00e803d,0x340680902500412038a]),0x3a05f40d0181f0588187,0x2d012041040685,(natLimbs [0x820b241f019,0x32224230110020d810b]),0x58016424831000581647,0x1a01682103a0405e0e87,0x59c0640c8002f20f8107,(natLimbs [0x2b0,0x110164208390005e1648]),(natLimbs [0xa0091,0x920c4030110320f8109]),(natLimbs [0xc2070069,0x820e40c8060220d810a]),(natLimbs [0xbe02c849,0x60b2012818160141b0a]),(natLimbs [0x2f011,0x20b340c439090140449]),(natLimbs [0x2c816019026030,0x3000c0c0584103e1fcc]),(natLimbs [0x25818,0x4183f01c0c88a01a1d09]),0xc0061060f8740322287,0x300c81f1620405,(natLimbs [0x64,0x980c408000410202288]),(natLimbs [0x4503a032c1601b,0x340203184c04022104c]),0x19019026034040561047,(natLimbs [0x20c,0x1f01a064264070be1d08]),0x4183e02c0cb031141d07,(natLimbs [0x208,0xd013009810000b01fc8]),(natLimbs [0x5f08302002c,0x260503a03c046000a0b]),(natLimbs [0x82040068,0x9a0480803a04810208a]),(natLimbs [0x2c85801d80c818,0x810e0b08060421301cc]),0x214080582b4082086,(natLimbs [0x2c849,0x640621c16100c082289]),(natLimbs [0x2c82f23301b019,0x381a4240c80a25e044c]),(natLimbs [0x2e81202802104158,0xda1282d1581f814044d]),(natLimbs [0x1b005a,0x3205034849000222289])]
private def triD9Page175 : Array Nat := #[(natLimbs [0x500708c8,0x152124180c9150140aca]),(natLimbs [0x360,0x28c04408051032120448]),(natLimbs [0xbe05c059,0x920c16a81e050141b0a]),(natLimbs [0x8b0d802c04e,0x220416a81e050141b4b]),(natLimbs [0x3605f017808810,0x5aa0603b0380a20d814c]),0x1700222c0180b03e1fc7,(natLimbs [0x12015823,0x140010a038190be2c8a]),(natLimbs [0x2d0,0x4209507c2f8190561d48]),0xe010810b21160646,(natLimbs [0xbe11984c,0x36060300481f0941fca]),(natLimbs [0xca,0x880440a03b031168288]),(natLimbs [0x30,0x1908501e0f84a0be1d48]),0xb09507c2f8190561d47,(natLimbs [0x250,0x9009009810010b01fc8]),(natLimbs [0x4a411009812,0x43501d81c05812c04b]),0x5f095009810010501fc7,(natLimbs [0x5a05e433019,0x32040308480ac0a1b0b]),(natLimbs [0x12815a,0xba0480805b030381fc9]),(natLimbs [0x1421b00580880c40f011,0x221215b03c1f014168e]),(natLimbs [0xa00c90920d0100d0,0x14c0e4648a103015814d]),(natLimbs [0x8b0d80a3011,0x203581c8180a213814b]),(natLimbs [0x6c0bf013011,0x201d81c8180a20d814b]),0x302e0005622c4,0x81c0308aa0622c5,0x2c40a80281a070ac22c7,0x7a0440400605622c6,0x3d05804502a0005622c7,(natLimbs [0x6,0x5c004002b60705e22c7]),(natLimbs [0x4d0540b41000d,0x4001628304a40e118c]),(natLimbs [0x105c0921247c941,0xac050388090445717cc]),(natLimbs [0x6404c08,0x40b4128020005602d03d,0x681c12b010584574051]),(natLimbs [0x204e05,0x20b8008182801d81c058,0x5f05842f011012501f90])]
private def triD9Page176 : Array Nat := #[(natLimbs [0x23802f029,0x105801e8190a0da22ca]),(natLimbs [0xb005807c0a41601e,0x22020180742b21417cd]),(natLimbs [0x58013411025,0x100141a850410220e8b]),0x4fc0647c8510005e0447,(natLimbs [0x6404a07,0xa0a81280a0105602d01d,0x6458808208584574011]),(natLimbs [0xc0841181e,0x10ac0a005e020fc2b4a]),(natLimbs [0xb005e,0x42084028190a05e0449]),(natLimbs [0xc202c82c,0x3c0401c1642b20022ca]),0x5805980c8010902222c7,(natLimbs [0x82c0640f010,0x2cc0e0380390120017cb]),(natLimbs [0xa50b0424160,0x760622f01056c0e47cb]),(natLimbs [0x202b,0x5003001804070501288]),0x1f01701e01b000322947,(natLimbs [0x5c,0x700b00c0530480c1f88]),(natLimbs [0xb80ac1401c,0x6010670102860901cb]),(natLimbs [0xbe04604c,0x603e02e03b01600064a]),(natLimbs [0xb0044054,0x980c06603b0560802ca]),(natLimbs [0x42c801,0x460640456c071140b09]),(natLimbs [0x1660520b810826,0x12038008001920c0acc]),(natLimbs [0x50540b411025,0x1403401000194120acb]),(natLimbs [0x1460520b810826,0x1203800800192120acc]),0x20a40c8000705822c6,0x208038039030582b46,(natLimbs [0x1660320780303c,0x2c8041048f90420c064c]),(natLimbs [0x2c017,0x1842601401c0017c209,0x1fc0e0688b90b2080650]),(natLimbs [0x590b141681a,0x3a001068fa09059410b]),(natLimbs [0x2c02b41281a828,0xba3e10505b03059410c]),(natLimbs [0x2c00ec0f80f000,0xc8041068090923e17cc]),(natLimbs [0x941,0x320047e039040584188]),(natLimbs [0x82242c849,0x62002c68091f05901ca]),0x40c0382c2082b45,(natLimbs [0x2,0x50028000205840e22c7])]
private def triD9Page177 : Array Nat := #[(natLimbs [0x3805e0740780b001,0x5801c85b0323e22cd]),(natLimbs [0x3202e042,0x305622f01207a08208a]),(natLimbs [0x6,0x20047c1610405617c7]),0x28c004008f90405e0ac7,(natLimbs [0x128096,0x10204a08f9068042b49]),(natLimbs [0x700b109c030002f8,0x4aa0042c8b11f804040d]),(natLimbs [0x2d01ca0940d01d,0x109547c08402413414c]),(natLimbs [0x16809007a0940d01d,0x100012a8fa06059414d]),(natLimbs [0x16015a0940d410255,0x1f01682d15c02a0a040d]),0x5980c8f90a05f0406,(natLimbs [0xb0128166,0x3c0247c0810920a17ca]),0x382c1162b44,(natLimbs [0x424833,0x320247c8182c1140f49]),(natLimbs [0xa0881280a,0x100086701207a0a160a]),(natLimbs [0x33019019012060bc8f8,0x7058228059050da2c8e]),(natLimbs [0x4a019a08804158,0xb40747e82a07458208c]),(natLimbs [0x1810826,0x12020b08190502217c9]),0x28c024048f90505e0ac7,0x2c00f80c820060be2b47,(natLimbs [0x1c21241b010,0x2c216c0c03e070341f8b]),(natLimbs [0x5883203b019,0x3c040b00c9052081b4b]),(natLimbs [0x4a,0x83806405c0560ac10023,0x80d0b18502b812c04f]),(natLimbs [0x20819013011823,0x180cc2a03c2c600160c]),(natLimbs [0x2c01f03202e01b,0x380d01e16301601024c]),(natLimbs [0x1,0xb20ac0c8000705822c7]),(natLimbs [0x6582c,0x100c7f0102b812c109]),(natLimbs [0x65824,0x1100c7f0102b812c149]),(natLimbs [0xe01901700d818,0xa80d01e16305609024c]),(natLimbs [0x3406404a0860a006000,0x8063f01d0d602608160e]),(natLimbs [0x650440560b001802,0x1a80e12b01303812c04d]),0x20a40c8000705822c6,0x2084040382c2062b46]
private def triD9Page178 : Array Nat := #[0x418818070581f85,(natLimbs [0x1,0xb212419818070581f87]),0x18819090581f85,0x38ad0581f84,(natLimbs [0x1,0xb212419818070581f87]),0x18170010905622c5,(natLimbs [0x192,0xb4078088511f45622c8]),(natLimbs [0x282a,0x50094010005f40e1648]),(natLimbs [0x3202682a05a0280015a,0x30b002c2fa07458164e]),(natLimbs [0x8138170010000e40c858,0x2c2518085701a0be410e]),0x3b02e0005e2a85,0x2c01601e8190405e2b47,(natLimbs [0x5c03c05800800,0x705847c0d42b20817cc]),(natLimbs [0x1601581901341100d,0x1780a8f85f022168d]),(natLimbs [0x1400b81240481e,0x223e17c45105250044c]),(natLimbs [0x2c01601f009,0x120047e8190505e1b4b]),0x1700c0e0061162b46,0xf01780c8490502622c7,0x1d01780c831010322b47,(natLimbs [0xe00f0164180f1,0x520242c8f01915a04cc]),(natLimbs [0x2501981101582c,0x2600c2a164076020a0c]),(natLimbs [0x6604005808c12014,0x1602106164076000a0d]),(natLimbs [0x1702201c,0x203207e1630080e294a]),(natLimbs [0x580a81100d81c,0x20330b203b05609018c]),(natLimbs [0xd20880ac16003,0x11701f0121a050c10c]),0x19404000028a50502b47,0x208404451030582b46,0x1903f00e03c2c6022087,(natLimbs [0x5803202a04c,0x680701e1630560802cb]),(natLimbs [0x1,0x1c00c4241610a85622c7]),(natLimbs [0x829,0x315842a039010584188]),(natLimbs [0x1,0xb212419819030582b87])]
private def triD9Page179 : Array Nat := #[0x18819090582b85,(natLimbs [0xac212418821,0x3216c0c160ab2141c0b]),(natLimbs [0x2b,0xa0a81682204a02806802,0x85f41905b03058064f]),0x2084048188a0582b46,(natLimbs [0x1450540b411025,0x140340100019058160c]),(natLimbs [0xb08e00bc0b00f004,0x2c20700820c2b21222cd]),(natLimbs [0x50540b411025,0x1403401000280320b0b]),(natLimbs [0x16416016,0x8240c160b285622ca]),(natLimbs [0x2c0,0x4601940d018010582008]),(natLimbs [0x2c0,0xdc0641080c040be2b48]),(natLimbs [0x8c81681a,0x3a002968502ca02818a]),(natLimbs [0x2c017412816805,0xa016c0c2f894059404c]),(natLimbs [0x16105c0640c599,0xac0e03a01106032404c]),(natLimbs [0x1601610920c41703c,0x2c216c0c5990a032050d]),(natLimbs [0x1,0x1c00c4241610a85622c7]),(natLimbs [0x829,0x315842a039010584188]),(natLimbs [0x1,0xb212419819030582b87]),(natLimbs [0x608440350540b410025,0x211a8550940e128e]),(natLimbs [0x2502b032816800,0xb40742916207a02160c]),(natLimbs [0x80d81482e0009c01c160,0x560da1f88082f15422ce]),0x28c0a4148090a05e0ac7,(natLimbs [0x5803b029,0x50958088510120c0aca]),(natLimbs [0x208166,0x323e42b03c2c05f0649]),0x5807540d018000582007,0x5805980c8010902222c7,0x3a00b40d0182ca0022c7,(natLimbs [0x5,0x44094050082b0582087]),(natLimbs [0x1050b081c,0x200f81c1612820022ca]),(natLimbs [0xb10b084e04209807038,0x2c216c0c8008b02a064e]),(natLimbs [0xd1,0x480f0ac851092000b08]),(natLimbs [0xac01c42c849,0x6208c0c8182c2141c0b]),(natLimbs [0x41056065025,0x101780a850110b1400b])]
private def triD9Page180 : Array Nat := #[(natLimbs [0x1160360420840c808,0x4105822817b03200044d]),(natLimbs [0x146,0x42084008510305e0448]),(natLimbs [0xe0,0x6c084108010a05617c8]),(natLimbs [0x3c05e,0x3206400821090320449]),(natLimbs [0x7405e,0x32064008201920c04c9]),(natLimbs [0xe80f212418058,0x1e2004108591e03204cc]),0x18130082f0502085,0x2c0320311621c5,0x58c060080190610e1cc7,0x588b05021c4,0xc098048002f0502086,0xb211b0200305021c6,0xb20890220105021c6,(natLimbs [0x4801882c826,0x3c044040180220c21cb]),(natLimbs [0xcd05,0x40b4110240380540500d,0x40015b0106c41202d0]),(natLimbs [0x81181482e0420900f009,0x1c004002b10705e02ce]),(natLimbs [0x2d03a,0x3283282d04807406800,0x5601741f0104640c1610]),(natLimbs [0x1681d02f,0x21902302e04c03802018,0x5601641f0104620c1611]),0xda0348f90a0581406,(natLimbs [0x6405809a0a816802,0x8d80c25602a021b4d]),(natLimbs [0x1641b029,0x521c41c8502f202160a]),0x2b1070fc1cc4,(natLimbs [0x61,0x3202c0450540b00e800,0x4609580a8542b01b404f]),(natLimbs [0xb810423029,0x520241c8502810e17cb]),(natLimbs [0x1,0x920c168851080162c47]),(natLimbs [0x30841,0x7202168851090162c49]),(natLimbs [0xb0889,0x620a02c2c10a20e2c49]),(natLimbs [0x179,0x820e168851060162c48]),(natLimbs [0x2,0xb21447f01e0220e4487]),(natLimbs [0x40820d810820,0x203241c8510005e160b]),0x8361000e61f85,0x548f90a0562085]
private def triD9Page181 : Array Nat := #[(natLimbs [0xcd0500b41280d,0x700018420e0240c208c]),(natLimbs [0x4,0x82100488390005022c7]),0x3e21c80d000322086,(natLimbs [0x41901a424041,0x6c078080c901200158b]),0x1011041cc3,(natLimbs [0x52812816424039,0x6c0580c059012001b0c]),(natLimbs [0x61,0xa0ac1682304a02c06803,0xb017c8380b210064f]),(natLimbs [0x50560b411825,0x16034018006d032160b]),0x14168000b0de22c5,(natLimbs [0xcc0880e5,0x163ec140c80b020080a]),(natLimbs [0x220,0x1c00c1588390901622c8]),(natLimbs [0x1ce82b05a08c1280b,0x1a00c002b507032160d]),(natLimbs [0x7309a122828,0x5a602c282b507032164b]),0x14128083d0322085,(natLimbs [0x184240,0xc012158839060322089]),0xcc07182d0110e02c6,0x20038870162c45,(natLimbs [0x841,0x700c168851090162c48]),(natLimbs [0x444041,0x620a02c2c0b121441c9]),(natLimbs [0x49,0x820e168851060162c48]),0x64042021142085,0xb2089022010582086,(natLimbs [0x4c034864826,0x3c0440401802210208b]),0x1813009000582085,0x108a0582084,0x3c04208011080ac1cc7,0x588a0582084,(natLimbs [0xda03084e,0x8247c8205f056064a]),(natLimbs [0x184846,0x8247c8206c0500649]),(natLimbs [0xc203805a0940d416800,0x41a3e16701c02411410e]),(natLimbs [0x6d0b202e82d,0xa0947c20e0341222cb]),(natLimbs [0x6d,0x1682503505806006800,0x41a3e16701c0240f410f])]
private def triD9Page182 : Array Nat := #[0x5c8f90a05822c5,(natLimbs [0x2b01842600e,0x8247c2f9040ac064b]),(natLimbs [0xda03a80e,0x820320085823e17ca]),(natLimbs [0x40720e00f001,0x1647c8410405017cb]),(natLimbs [0x800f41400a,0xa3e2000206d4122c4b]),(natLimbs [0x35,0x540b401000040c22c48]),(natLimbs [0xb80e41b001,0x23e4208902f208160b]),0x7e23e00f010562081cc7,0xc024048f81205021c6,(natLimbs [0x6405806a09405008,0x56c0621f0151fa0a184d]),(natLimbs [0x1641b009,0x12224208f82f20a160a]),0xfc47f0105620a1cc6,(natLimbs [0x3680d816424039,0x6c0580c059052081b0c]),(natLimbs [0x30c19024424041,0x6c078080c905208158c]),(natLimbs [0x830,0x411421c058822141cc8]),(natLimbs [0x4,0x980c169853018102c47]),(natLimbs [0x4204c,0x600a165853008102c89]),(natLimbs [0x1f01d026030,0xbc0606701301601020b]),0x9a1202d30a0982c46,0x440201658505f0842c87,(natLimbs [0x4801902c826,0x3c044040180b20c21cb]),(natLimbs [0x3080e813018058,0xac0606701305810c10c]),(natLimbs [0x20d41582b,0x13420360081042c4a]),(natLimbs [0xa0b808808,0x7e00980c0400b10e288a]),(natLimbs [0xcc070040,0x7e63e40005e0360a21ca]),(natLimbs [0x61813019823,0x10000142331f8102c8b]),0xb11421c3,(natLimbs [0x50560ac00058,0x8c0601b01019104288b]),(natLimbs [0x9a120820,0x101780c076020321fca]),(natLimbs [0x308,0xb20b80c0000810e1fc8]),(natLimbs [0x1cc83305608c05800,0x5a0b208810309032158d]),(natLimbs [0xc20700d8,0x2263e0698285f0ac064a])]
private def triD9Page183 : Array Nat := #[(natLimbs [0x510,0x4d00c410808090d82088]),(natLimbs [0xda036059,0x920d80b0180b20e1f8a]),0x404059061141f85,(natLimbs [0x228438,0x420220882b0012e1f89]),0xc0402f0188b2101f86,(natLimbs [0x6d01d02c841,0x7c0440405e032121f8b]),0x2b1070e62084,0x582f0c22084,0x590448110082f0562087,0x18130082f0502085,(natLimbs [0x1bc119,0x4c064050ce0220e2089]),(natLimbs [0x6405809a0b401000,0x59c061b30151fa081b4d]),(natLimbs [0x4,0x820c0348382f2082087]),0xfc47c2b1070e61646,(natLimbs [0x16423001,0x21c41c8f82820817ca]),(natLimbs [0x4,0x1921447f01e0220e4347]),(natLimbs [0xc2424834,0x3c000e88f90405802ca]),(natLimbs [0xda038841,0x7c000e88f90405e02ca]),(natLimbs [0x3681a01a424834,0x1c000e88f9040161b0c]),(natLimbs [0x2f03442083c,0x1c000e88f9040be02cb]),0x47c8520b0562c85,(natLimbs [0x4d,0x4409405008050da2c88]),(natLimbs [0x17020836,0x120247c8382f20a160a]),0xfc47c2b1070e61686,(natLimbs [0x450440940500d,0x1430d0740c2c8c]),(natLimbs [0x10d017020846,0x12024148382823e17cb]),0xc00488f90a0581546,(natLimbs [0x26048069,0x92024144580b210064a]),(natLimbs [0x3604c079,0x820e4048281921202ca]),0x1d03603c839050322287,(natLimbs [0x3a044071,0x820e4048281920c02ca]),(natLimbs [0x6a08c,0x680ac058505880e2c49])]
private def triD9Page184 : Array Nat := #[(natLimbs [0x4,0x980c1658530080e2c87]),(natLimbs [0x1026030,0x1f01780c0ce026002b89]),0x682d30a0ac2c45,0x2cb0a0ac2c84,(natLimbs [0x36811813018058,0xac060670130580ec10c]),(natLimbs [0x18fe,0x22020100386f0fc2288]),(natLimbs [0xcc070038,0x7e63e40005e0360a21ca]),(natLimbs [0x6,0x3c04024010191042287]),(natLimbs [0xda0e98fb,0x5804c0101411162228a]),(natLimbs [0x36811609009808,0x4663e21f0140760a158c]),(natLimbs [0x141582b,0xa0e158030071042c49]),(natLimbs [0xdac148204d61580c0c8,0x7c0425e83856116c04e]),(natLimbs [0x2210560802c003,0xac060470101912e0f4c]),(natLimbs [0x198049,0x5c064020ce0220c2289]),(natLimbs [0x1b42c82060ac1180b,0x222438838190b0158d]),(natLimbs [0x3,0x5608c05800190da1587]),(natLimbs [0xda030098,0x2063e04182058032158a]),(natLimbs [0x1a42701e,0x20320088088b21025ca]),(natLimbs [0x6d832024841,0x7c078080c904202208b]),0x6d212020830070b221c7,(natLimbs [0x12a19a0c80e20e414826,0x30338084510a20c164e]),(natLimbs [0x268,0x482080042cb050322288]),(natLimbs [0x15819,0xa0b41280d000b4164230,0x3a8070ae8460241202d0]),(natLimbs [0x60520b810826,0x12038008002b0160bcb]),(natLimbs [0x1681d02b,0x3283282d04a0340201c,0x2b0174230104640c1611]),(natLimbs [0x2f,0x3243302e04209807000,0x5a07411815e0220c02cf]),0x23e428014190582c46,0x4128190187f4102c46,(natLimbs [0x848062,0x840b4068506c4122c49]),0xae0210410e2c45,(natLimbs [0xa0891,0x820a0643610a2122c49]),(natLimbs [0xd2,0x940c0120180116221c8])]
private def triD9Page185 : Array Nat := #[0x4108150350110e2c46,(natLimbs [0xd1,0x920d0108090416221c8]),0x210414830870322c46,(natLimbs [0x5d05a08012805,0x80021b42360341222cc]),(natLimbs [0x4,0x720c0348402f2022087]),0x840730fc1584,(natLimbs [0x1701c83e,0x520a4048410a05017ca]),(natLimbs [0x6d,0x3202c03d0440900a808,0x4107580e8542c025400f]),(natLimbs [0x1701f021,0x410e4208510005e160a]),0x840730fc1584,(natLimbs [0x1800ca0d,0x1601e82d0440900a808,0x3ac061068542c40d4011]),(natLimbs [0x1641f021,0x42224208002821417ca]),0x14168001a01622c5,(natLimbs [0x1cc3301ca0208982b,0x1f0be16284019016080d]),(natLimbs [0xda168220,0x1c00c4208910901622ca]),(natLimbs [0xb4134240,0xea0ac282c01909802ca]),0x1412808420322085,(natLimbs [0x120110,0xc012420869060322089]),(natLimbs [0x42018424038,0x20a0247c2f80b210064b]),(natLimbs [0xda110070,0x6a020808f90901617ca]),(natLimbs [0xda0f4060,0x8a020808f907032158a]),0x34024821060322086,0x4148002c0562885,(natLimbs [0x81,0x58110b0851062020ac8]),(natLimbs [0x204e0520a408800,0x4605621d81028202038c]),(natLimbs [0x6,0x205647c851040510387]),(natLimbs [0xbe0ac84906c0a168809,0x19c110ad8110a02e02ce]),(natLimbs [0x22c15e05c0440b044,0x2b8061688510121202cd]),(natLimbs [0xbe16815e,0x5c044048310a01c160a]),(natLimbs [0x1,0x1920c4108502b1040b07]),(natLimbs [0x1,0x214442a041090564007]),(natLimbs [0x1,0xc0100ac851068582087])]
private def triD9Page186 : Array Nat := #[0x22027026010502606,(natLimbs [0x81202302104405804360,0x2b2002600c8820501fce]),(natLimbs [0xbe0ac84906c08164801,0x19c110ad8110a02c02ce]),(natLimbs [0x15e04c044082c9,0xa8078200890021202cc]),(natLimbs [0x17e15812c10417026,0x280616485106200160d]),(natLimbs [0xbf820836,0x36040ac040820d825ca]),(natLimbs [0x8bc07808810,0x2bc1004404100202160b]),0x5f0578088090601c2087,(natLimbs [0x406c078008f9,0x20561b097904104038b]),(natLimbs [0x406,0xc024048f9020b0020159,0x1902182301d0025e25cf]),(natLimbs [0x5f02302f01e,0x22040ac0590420a184b]),(natLimbs [0x4000c212418158,0xb232c08086038161fcc]),0x7ec040ac041050b02887,(natLimbs [0x2302c01701501b,0x32c2b0180e0bec04c]),(natLimbs [0x50044,0x560a0060030005622c9]),(natLimbs [0x1d02c017011808,0x19804c2a15c0860017cc]),(natLimbs [0x17c0a80880cc11808,0x5961506681058056c00d]),0xb03f00a0442b60022c7,(natLimbs [0xb00580660b0000cb,0x10b180d8fc2c0be038d]),(natLimbs [0x2c,0x1601a02304802c000cc,0x88050ac2c05f858c14f]),(natLimbs [0x2e04c,0x601500a0442b6081f89]),(natLimbs [0x2c82c016c16000,0x19804c7e15b0481022cc]),(natLimbs [0x17c1640980cc140cb,0x1f0750668130405602cd]),(natLimbs [0x1600b808c12008,0x1980416a15c0860a17cc]),(natLimbs [0x2f82c813019820,0x1963e11a0cd02056c14c]),(natLimbs [0x228,0x80ac1602304802c06003,0x6120a20cd0205602cf]),(natLimbs [0x1600b,0x80ac158240060003184c,0x880417c2342b858c050]),(natLimbs [0x2c,0x1601a0240160206584c,0x88050ac1d05f858c00f]),(natLimbs [0x4a60a012013,0x260016985409056c04b]),(natLimbs [0x82c12013,0x260216585409056c00a]),(natLimbs [0x19017009810,0x1f80d02215b01601024b]),(natLimbs [0x3202e034,0x201500e15b04810200a])]
private def triD9Page187 : Array Nat := #[(natLimbs [0x3a63e035828,0x160001217c09406288b]),(natLimbs [0x1,0x52044008cb020562887]),(natLimbs [0x1,0x19212419811020561fc7]),0x40a20561fc4,0x408059060561fc5,(natLimbs [0x1,0x19212419811020561fc7]),0x18811090561fc5,(natLimbs [0x1,0x19212419811020561fc7]),0x40a20561fc4,(natLimbs [0x22c15e,0x223e42b0422b05082c9]),(natLimbs [0x1d20490220002c159,0x1f050c0849087208184d]),0x5fc0447c8510101c0a07,(natLimbs [0x28030849068038001d5,0x123e4648a01a80602ce]),(natLimbs [0xe8068,0x3c0047c979090162889]),(natLimbs [0x5f0740af011,0x1c0047c0d10420c160b]),(natLimbs [0x1,0x19212419811020561fc7]),0x18811090561fc5,0x4080582b0501fc5,(natLimbs [0x603c02404158,0x8232c080860823e208b]),(natLimbs [0x2f81c,0x2a42483403c03000231,0x1fc100408a91920a02d0]),(natLimbs [0x15e02205807044,0x2b8061188f90521202cc]),(natLimbs [0x17c0e011c1180b009,0x80611a8011f20c160d]),(natLimbs [0x3a0640c00f21241b018,0x10c104648c10120a02ce]),(natLimbs [0x1901f80f011,0x20278208090521202cb]),(natLimbs [0x740ce,0x2204404829060160389]),0x208404810080562086,0x20a4000402b2042886,(natLimbs [0x5f094c16013,0x260016985406056c04b]),(natLimbs [0x2f841024c12013,0x260216585406056c00c]),(natLimbs [0x17c0f81901701e01c,0x26050ae04301601018d]),(natLimbs [0x640600b80f00e013,0x20150ae04305609018d]),(natLimbs [0x1,0x19208c08808080562087])]
private def triD9Page188 : Array Nat := #[(natLimbs [0x3a63e03182b,0x260002c0d406608160b]),(natLimbs [0x5f016c11813,0x18180ad8f84660a160b]),(natLimbs [0x1,0x192124198110205625c7]),(natLimbs [0x4b1,0x52150b0159062030208]),(natLimbs [0x96233038849,0x6208c088110a0560d8b]),(natLimbs [0x479,0x42150b0159092010208]),(natLimbs [0x1,0xc0100ac851068582087]),(natLimbs [0x8d81482e03c00408848,0xb0564308086c25e1fce]),(natLimbs [0x80d810826010104088c8,0x2b0b00470190025e1fce]),(natLimbs [0x3a0640c00c21241b018,0x13c104008211923002ce]),0x1901f808801090162887,(natLimbs [0x6409e,0x8c078080e9062082089]),(natLimbs [0x19,0x22181482e0400800b001,0x20c0070560220e118f]),0xac08f0182c20e1fc6,(natLimbs [0xb008f056,0x5c004a08e106c020bca]),(natLimbs [0x22895d,0x343e82a8320120e0b09]),0xb1c068290f90740817c7,0x2c50180109021c5,(natLimbs [0x1608e6,0x5c0041b05128c020bc9]),(natLimbs [0x4e,0x3202c04808a0a814818,0x56c0401981a0110e208f]),(natLimbs [0x1602311c20f814828,0x42078030512bc020bcd]),(natLimbs [0x2b0,0x46c0640c009060581fc8]),(natLimbs [0x4a40920b81081e,0xc1402c146020be228c]),0xad80c8002c20c1fc6,0x1b40702c20e1fc5,0x46a0687d051070588047,(natLimbs [0xc809a0a816020,0x6cc0401d050584021b4c]),(natLimbs [0x44805c0820d81482e,0x8d40f05107c020bcd]),0x58c0001d0fa0a0d81187,0x8250300108c21c5,(natLimbs [0x3201e82a,0x5a0003b0120110e0a0a]),(natLimbs [0x11805c0821001c036,0x520b80281887c0217cd])]
private def triD9Page189 : Array Nat := #[(natLimbs [0x2c0,0xe2124181582c2061fc8]),0xb00388002c20e1fc6,0xaf021061342005,(natLimbs [0x11805c,0x920e006819060581fc9]),0x1f41401b002010be2287,0x2cd02a0a0be2285,(natLimbs [0x8c02e049,0x800e0108350310f804a]),0x1402f1142004,0x8002f1142004,(natLimbs [0x12406603105c08011019,0x3c0002c4000105e228e]),(natLimbs [0x15b056,0x5c004ac8391cc020b09]),(natLimbs [0x6405a,0x4207808040564022089]),(natLimbs [0x3029,0x5003800801090581188]),(natLimbs [0x15b056,0x5c004a08e6010584189]),0x44502c2121fc5,(natLimbs [0x20390700d814828,0x4c004208187fc0217cc]),(natLimbs [0xb004803a,0x5400028040ad4122c4a]),(natLimbs [0x2880e41b029,0x5c004203f90305f804b]),(natLimbs [0x19,0x22244203106c0a417020,0x4c0040f0502f20f804f]),(natLimbs [0x4,0x620c0ac8482c2061fc7]),(natLimbs [0x134864023,0x300302a0fa5fc04228a]),(natLimbs [0x4d21920e80a0fc,0xa25701200a2f114c0cc]),(natLimbs [0x1c21920f012009,0x2bc0497e0541f114c0cc]),(natLimbs [0x1c2,0x1960680a0541f45e2288]),0x4602580c81906c0221c7,(natLimbs [0x48059,0x920c0110180108c21c9]),(natLimbs [0x1580cd,0x340621f0100a40c0389]),(natLimbs [0x5803202d04a,0x620621f01005014158b]),(natLimbs [0x5808c418026,0x320644484105c020bcb]),(natLimbs [0x8c01e031,0x62064ac0090903e1b0a]),(natLimbs [0x6405c,0x640640c1781f1150289]),(natLimbs [0x15805a,0x840e40c000051661609])]
private def triD9Page190 : Array Nat := #[(natLimbs [0x4,0x620c004849050582287]),(natLimbs [0xda0a0848,0x720c01082903c021b0a]),(natLimbs [0x89,0x820e0348181fc0217c8]),(natLimbs [0xac090,0xe21241882903c020b09]),(natLimbs [0x158,0x2821041c0f90305f8048]),(natLimbs [0x1901101582a,0x40bf80a05056802034b]),(natLimbs [0x5661301582a,0x400203404c0a8102c4b]),(natLimbs [0xb015a01b,0x301a0158480a8102cca]),0x1b0260340860a2c46,(natLimbs [0x33015828,0x5fc0500604303814034a]),(natLimbs [0xb41580cc,0x360617f0100a810034a]),(natLimbs [0x1b026033,0x11802b038102cca]),(natLimbs [0x5006404c0560b01181a,0x28030280422f01a158e]),0x480315a2c44,(natLimbs [0x648860520b810026,0x2120070560220e118d]),(natLimbs [0x2819,0x2b11487d051074020b08]),(natLimbs [0x2b0,0x46c0640c0082c2121fc8]),(natLimbs [0x162161056,0x43e4ad0202f40241ca]),0x2380bc11a0a2561846,(natLimbs [0x6405808a0a816020,0x56c0401d0506c402160d]),0x4600980c81906c0221c7,(natLimbs [0x8080c417021,0x3c000ac0588705e228b]),0x87d055030582285,(natLimbs [0x3202682a,0x50d9809055034021b4a]),(natLimbs [0x6,0x520b8008002805e2287]),(natLimbs [0x160141,0x900e41802103c0221c9]),(natLimbs [0x36,0x520b800800010be2288]),(natLimbs [0x368,0xec018289b1030598048]),(natLimbs [0x4,0x920e0ac8302c2061fc7]),(natLimbs [0x2049,0x800e01083103c0221c8]),(natLimbs [0x1b029,0x5009800800010be2289]),0xac0682f0702005]
private def triD9Page191 : Array Nat := #[(natLimbs [0xb406681a,0x30d80730100aa0a1b4a]),0x5808d80c8180105e1fc7,(natLimbs [0x5a03301281a,0x301d80836206015414b]),(natLimbs [0x1602b019016824042,0x62078080286c014168d]),0x4600d80c818010be1fc7,(natLimbs [0x1c21241b020,0xb0561b30110b6061fcb]),0x5608d80c818110582007,(natLimbs [0x2d042,0x720617f01201a0a2089]),(natLimbs [0x10411884006c08013019,0x3c044482f90520f804e]),(natLimbs [0x2b01121041c058,0x280bf80885b0303e200c]),(natLimbs [0x24038059,0x920c11a81905059804a]),(natLimbs [0x1b4059,0x820e11a8181f05f8049]),(natLimbs [0x1c016424039,0x600811a81905c021b0b]),(natLimbs [0x1c02202c841,0x708c0368181fc0217cb]),(natLimbs [0xda064033,0x580380a0505f056228a]),(natLimbs [0x2282c0,0x7806c0e008051661b49]),(natLimbs [0xda044058,0x380221f01305056228a]),(natLimbs [0x2803304004b,0x580380803c0a0da228b]),0xe015022038050502cc7,0x70b50282c0560281387,(natLimbs [0x158031,0x300216a050580281389]),0xc14050141041385,0x1016a050140ac1386,0x1216a050140b01386,(natLimbs [0x1814828,0x4c00400009060581189]),0x82c0da1fc4,(natLimbs [0xc80b013415028,0x58c040190085f414158c]),(natLimbs [0x28,0x4702603905c098004a1,0x30161fc2f82c251804f]),(natLimbs [0xda065025,0x380402015c2c402208a]),(natLimbs [0x5e0520a013001,0x20c1188412b05f804c]),(natLimbs [0xac0cd,0x540a8070120a0500389]),(natLimbs [0x1180590700d814829,0x3c0182895908c0217cd])]
private def triD9Page192 : Array Nat := #[(natLimbs [0x2300b20d814829,0x3c0182894109c020b0c]),(natLimbs [0x1180c910,0x1641b02905c0801081e,0x25182884e0220f8051]),0x19c080400410320a22c7,(natLimbs [0x940a3011,0x20578200f909207804a]),(natLimbs [0xb20c80d81281e032,0x2b81006582c01858c0cd]),(natLimbs [0xb406406c,0x980cc0d1580a058c14a]),(natLimbs [0xb00c80d813018233,0x38050204380a858c14d]),(natLimbs [0x68,0x98048ae044016062088]),(natLimbs [0x4586c0b403682d,0x31050ac1620901501cc]),0x460328081580108422c7,(natLimbs [0x160250,0x46c050b01581f2138049]),(natLimbs [0xd817c2d2,0x34514141600a80e818a]),(natLimbs [0x6c01a02d04a,0x62062081620180e168b]),(natLimbs [0x44070059,0x920d80a1601f057804a]),(natLimbs [0x17c0e015,0x1642483604009000230,0x19a07820081152330291]),(natLimbs [0x3684a01601c816,0x808d40c9781f213804c]),(natLimbs [0x15817e03a,0x7804c0a0400a60a0a0a]),(natLimbs [0x160068,0xb0de12a0505a0581389]),(natLimbs [0x1036040042d4,0xa6130203780d016138b]),0xdf0200280a09c2086,(natLimbs [0xc8,0xd0b50282c00b0581388]),(natLimbs [0x48,0xb0df0220505a0b01388]),(natLimbs [0xbe107011,0x2c100ac0f90320d800a]),(natLimbs [0x15819018427041,0x64040400410303e104c]),(natLimbs [0x208,0x280124088210301c2b48]),(natLimbs [0x15a17e04c060590080cc,0x860706608400858c10e]),(natLimbs [0xad,0xbe0b00840980c0e981c,0x28110660842c014c10f]),0xc0a04c006062885,(natLimbs [0x1d2,0x560601217c090142888]),(natLimbs [0xa01001802c849,0x607540c8c914035028c]),(natLimbs [0x104048,0x72040ea8190401c2b49]),(natLimbs [0x5f08202f011,0x207540c8201a20d800b])]
private def triD9Page193 : Array Nat := #[(natLimbs [0x30058,0x36050460430480c2089]),(natLimbs [0x1e02c0,0xb0e0106050590581149]),(natLimbs [0x7800cc08050,0x708101660500b0b0114b]),(natLimbs [0x20,0xa1401603840808c1148]),0x190b30282c00b0581147,(natLimbs [0x1e0048,0xb0e1022050590b01149]),(natLimbs [0x204e05,0xa0ac1502104c01401805,0x605e0ac83301c0442d0]),(natLimbs [0x409,0x80c41a82304a02c042ca,0xa05e0ac82b00c0442cf]),(natLimbs [0x40980c41a819,0x185e87c8fe02600228b]),(natLimbs [0x85e815051,0xa21641681b00c04288a]),(natLimbs [0x2f842,0x3403b02b04603801800,0xad01a033012080564190]),(natLimbs [0x8fe,0x520380083304c042288]),(natLimbs [0x8f80c40ac12018,0x3a01ac004560220c2b4c]),(natLimbs [0x204906,0xc0b41582a01c01401800,0x2f05741880b04c0442d0]),(natLimbs [0x204c06,0x20d41182003a02c04232,0x1f05e0ac80305c0442d0]),(natLimbs [0x419021,0xc0442d82b0142643c9]),(natLimbs [0x2fc2f,0x1c42b02b052098002b0,0xdc0f40c85b01c044190]),(natLimbs [0x2f842,0x23842882b040b415806a,0xac0f40c85e026004190]),(natLimbs [0x419009,0x1c04c0085b0442643c9]),(natLimbs [0x81d02484c0620d412021,0x440680301305a028ace]),(natLimbs [0x85c09,0x213022031062002043f0,0x4681d81d81e0223f4050]),(natLimbs [0x1168bc142,0x1c1020ac8fd012162c4a]),(natLimbs [0x813018832,0x115b8088f887a008aca]),(natLimbs [0x41642e04a0880e2043f2,0x1a15b41981d00c0447ce]),(natLimbs [0x45a0b,0x21781682b05608813005,0x6002c581c076030bd0]),(natLimbs [0x20b21702484c07,0x80c41982e04a08c1280b,0x116482981c08c04c013]),(natLimbs [0x23f026039,0x643e42445b00c04228a]),(natLimbs [0x2825,0x113282b01300a062b48]),(natLimbs [0x22c4142f850044072,0x1f23f01d80d03c04c00d]),(natLimbs [0x42702e,0x15642a81e026022889]),(natLimbs [0x8070090f9,0x1f10e20980c2f6010aca]),(natLimbs [0x3104a06,0x20d81682b05802407005,0x6000bc15d04c041591])]
private def triD9Page194 : Array Nat := #[(natLimbs [0x23c066,0x3a0700701300a082b49]),(natLimbs [0x52880,0xfc1861781141642d82c,0x1164c0e03d04c04c010]),(natLimbs [0x302d0560a80d014,0x1c01401805040ac8bcc]),(natLimbs [0x2c83f20b,0x21702484c0880f018833,0x581d81d81e022154111]),(natLimbs [0x83e425031,0x66064481ed05c04228a]),(natLimbs [0x1161f81ec12225045059,0xb144c0f0130123f01ce]),(natLimbs [0x3f20b,0x21702484a0880e81e031,0x64061fc5891fc044290]),(natLimbs [0x8a23e418414,0x2f43f019806026030acb]),(natLimbs [0x5907e,0x41642c84a0880c419828,0x800ff81d81d04c044290]),(natLimbs [0x2884085885e8bc141,0x1a084141590ac0442cd]),(natLimbs [0x2c50590b212c11020,0x80a0d01981e02215044d]),(natLimbs [0x41642e04e05,0xa0ac1582204c01401800,0x6da0cc0f0140880ec052]),(natLimbs [0x20b21702603106,0x60a41702504609405808,0x11414c0f0140880ec013]),(natLimbs [0x81301882a,0x1f02241b0130080e228a]),(natLimbs [0x81741201d,0x113282b013008102b4a]),(natLimbs [0x208088,0xa243f02180e026010ac9]),(natLimbs [0x2b81642d04909,0x40c41a82304c0340580a,0x43f80a81c08022c153]),(natLimbs [0x102b,0x1c04828043008562888]),(natLimbs [0x20940d81582a,0x1c00c030100e6090acb]),(natLimbs [0x15c0b01181682c,0x3c014030130114501cc]),(natLimbs [0x409c0b415026,0xa000a18082b2162c4b]),(natLimbs [0x813412808,0x594140a08002b16442ca]),(natLimbs [0x1,0x1f8070090fb0085e2287]),(natLimbs [0x204909,0xc0b41582a01c01401801,0x282020a30130405642d0]),(natLimbs [0x20490920d40e01a,0x121f8098030421684cc]),(natLimbs [0x605a0ac17005,0x6001bf01501056434b]),(natLimbs [0x1bd1410b41381682b05,0x80880f005006004a2040,0x46c0442486b03a0301d5]),(natLimbs [0x4124248350460940580c,0xa13204701500056158e]),(natLimbs [0x43c0921241a82a,0x114ac0f01500609044c]),(natLimbs [0x81,0x41642e0490920d414829,0x114ac0f01411608428f]),0x7a0a182a0721422c6,(natLimbs [0x11621c3f104c05409810,0x812000ad82d0105042ce])]
private def triD9Page195 : Array Nat := #[(natLimbs [0x4682c85e05,0xa0ac1582104403802803,0x60701a04c0781022d2]),(natLimbs [0x4287c8f8,0x900e02180c0610e208a]),(natLimbs [0x43e826044,0x623e81841301a0621ca]),(natLimbs [0x10590b412c1482a,0x6100c0e0410aa0821cc]),(natLimbs [0x1161f83603d,0x41642d04b04c05409810,0x8060781a04407a0ac052]),0x14084590205021c5,(natLimbs [0x3f1,0xa60b00a1440660821c8]),(natLimbs [0x3f30580440880d,0x600c7c1440760822cc]),0x1601a81b0014a21c6,(natLimbs [0x5888101642a813,0x210f01a81b0580ec10c]),(natLimbs [0x588,0x1960ac0e0350260821c8]),0x182c603d0214a0a06,0x12f00d800a585021c6,(natLimbs [0x42a01d,0x260421e03b05850c109]),(natLimbs [0x2,0x1f41281a0430185621c7]),(natLimbs [0x10808206c08c13013,0x2c02c0582c08856208d]),(natLimbs [0x181682b05409802803,0x1620af0130105082cd]),0x87c8f8876022085,(natLimbs [0x8130208342f85882e032,0xac0642843b05c04c10e]),(natLimbs [0x47f029,0x1c000a083b04c0422c9]),(natLimbs [0x181682b05006807005,0x6000ad8260205082cd]),(natLimbs [0xb102905408411019,0x760043f0130122682cd]),(natLimbs [0x10ac0ac14826,0x60019483e026020a0b]),(natLimbs [0x1fa05a09,0x2130208440720e818832,0x320011b01e0223e4291]),(natLimbs [0xfc82c510,0x8020c20b01e02214444a]),(natLimbs [0x3f40b,0x4164260410880e41d031,0x620a20301e0223e4290]),(natLimbs [0xb20b00c512,0xa21500856b04858208b]),(natLimbs [0x7e22282d04909,0x8104208390660a416018,0x3a14a04701e02a084293]),(natLimbs [0x21441d028,0xa285901d05602608208a]),(natLimbs [0x8d81b,0x81241902905608811019,0xf6001630130122682d0]),(natLimbs [0x3f10d,0x81682484c0720e419828,0x7fc0622852e02a084290]),(natLimbs [0x3f40b,0x4168248490880e41c831,0x14a1ff01e0223e4290])]
private def triD9Page196 : Array Nat := #[(natLimbs [0x87,0xbf02103906c0780a813,0x201d03b03b05214160f]),(natLimbs [0x1b02c82f,0x3903982d0260540005d,0xac0682e8090940e4191]),0xb30d94098288240e4287,0x410230872142085,0xf020408ad21421c6,(natLimbs [0x107505,0x60ac10821026001b1853,0x6c074082c0a880ec050]),(natLimbs [0x5f094045825,0x26021608108780e2a0b]),(natLimbs [0x1,0x4a044098088708c2a07]),(natLimbs [0x4587e0d4c16803,0xd8c7e8130480e160c]),(natLimbs [0x1fa3606a609405809,0x63e04281305022160d]),0x7e21500805b0410e2b47,(natLimbs [0x3f305,0x60840980901a00c00360,0x5863ec1a810a880e1650]),0xd41b180d0280e2086,(natLimbs [0xbe128833,0x4a04c04360822041a8a]),(natLimbs [0x2504163ec15825,0x2202c008106c150164c]),(natLimbs [0x2c4360,0x4d022c1180c076042089]),(natLimbs [0x360,0x48208c0497c071041188]),(natLimbs [0x17c269,0x660840980c0725e2089]),(natLimbs [0x2c4360,0x4d01a40497c076082089]),(natLimbs [0x3604d,0x8c0bc0e012a0ac16813,0x2a00c0014109a0881d0]),(natLimbs [0x870be137015,0x26041998002823e844b]),(natLimbs [0x5986c,0x940bd0750560ac11803,0xa60d80c2c50280ec050]),0x1161b18250280e2086,0x1060a4001640725e25c7,0x3242805d026082b46,(natLimbs [0xd817c17b,0x4602c182c50280e25ca]),0xd812980d0280e2086,(natLimbs [0xb0839,0x340082b0112b818c149]),(natLimbs [0x11c,0x41702203204600204235,0x785980981e0160b030f]),(natLimbs [0x16209,0x2130220390740c419025,0x340082882c2cc0425d0]),(natLimbs [0x10b085a0920cc15026,0xc1540c05e0120e8bcd]),(natLimbs [0x9c858445060,0x5802140f0130520e828b])]
private def triD9Page197 : Array Nat := #[(natLimbs [0x85842d030,0x8210041a81e02222828a]),(natLimbs [0x9c,0xb10b08590940cc17006,0xaa0602f00e0220e830f]),(natLimbs [0x12b056426044,0x68190044121f6070b0b]),(natLimbs [0x10b2034,0xc21220b00b052578089]),(natLimbs [0x211c0c,0x41642e0410880e81101b,0x10341f01305c024710]),(natLimbs [0x45e82c85c0880e41d034,0xfec0f0140aa0a830e]),(natLimbs [0x4a085a09,0x81101c83a038001fd142,0xc0b442581e02a0b0291]),(natLimbs [0x56c,0x6400c0f00c0c60b0b08]),(natLimbs [0x825031,0x640880084a0a85825c9]),(natLimbs [0x85642e0420620c200959,0x1110442281e02414c14e]),(natLimbs [0x2c056,0x8581282304c0740d81e,0x1a02c05829068100bd0]),(natLimbs [0x83302484c06,0x20d8128230420780680b,0x14000430130580e1592]),(natLimbs [0x5082f02d05,0x60b81282304c0340580e,0xa00c01819068100bd2]),(natLimbs [0x10660590b41242503106,0xc094118210340580680b,0x12011b059408022c155]),(natLimbs [0x6485105206809050,0xb12168140830080e288d]),(natLimbs [0x10650cc0b41242503106,0xc0b41582903404807005,0x60115858c0701cc115]),(natLimbs [0x64082,0x5804209800080be2289]),(natLimbs [0x21702104407,0x40e01b0250460840f00d,0x160300d8285805e17d2]),0x640b00d800820be2287,(natLimbs [0x84070031,0x580621d8005a0be228a]),(natLimbs [0x4121682103e04,0xa08c1081e01a02c04330,0x118060be0403a60017d3]),(natLimbs [0x198041,0x5804c002d0870be2289]),(natLimbs [0x598900ad06a0c810,0x1c82484a0620d80e81b,0x320180a0390a810c154]),(natLimbs [0x8a0b1020036,0x3a06c0c8f90a05f038b]),(natLimbs [0x4560ae0ca19,0x8124260440620d412021,0x4804c170140e6074052]),(natLimbs [0x3a83242404106,0xc0941182402c03405808,0x124040ad03041a001593]),(natLimbs [0x2cc41219,0x21281883105c0740d818,0x8a80e2030110a81047d1]),(natLimbs [0x419,0x43202203e04a08c1081e,0x1a02c0701500224158f]),(natLimbs [0x1dc0cc,0x21041598185f4101f89]),(natLimbs [0x1581d0,0x1920700a802082501f89]),(natLimbs [0x144,0x9212419800080ac1f88]),(natLimbs [0x22b812419821,0x63f8083f40860a4a0b])]
private def triD9Page198 : Array Nat := #[(natLimbs [0x2c83322b,0x83406a0700d018c15804,0x1901d808451066070211]),(natLimbs [0x59056025038068,0xc21e4a03f40860a17cc]),(natLimbs [0x20c9,0x920d8080c8ad60a2288]),0x660b0424819280be2287,(natLimbs [0x1982b0,0x44600c14941068101f89]),0x81241882c082501f86,(natLimbs [0x1,0xa80640c5101960a2287]),(natLimbs [0x5a,0xb21602303a60b40d800,0x5f0340382b103810274f]),(natLimbs [0x2331f60940c800,0x1981040c1d3050ac274c]),(natLimbs [0x5a,0xb21602303a212c15825,0x3602c002b05f2061dcf]),(natLimbs [0x59614415825,0x36021698005613a104b]),(natLimbs [0x42504207,0x20d81682b05805802804,0x9050c101588a6070651]),(natLimbs [0x41,0x642e0490941081e03106,0xc0b41582a01203802803,0x60701e014086081296]),(natLimbs [0x102104407,0x40e41b0250460980680b,0x250c260150360b0651]),(natLimbs [0x42b0570650ca08,0xd81682b0540880b005,0x60180884b01a068393]),(natLimbs [0x1b026,0x113e429005030be2b49]),(natLimbs [0x10ae0490980c419009,0x1f4338090fb00a06228d]),(natLimbs [0x660ad0ac0c80d,0x1941582b04603401800,0x1a01c42701106a068213]),(natLimbs [0x15a15a1a,0x1a82a82b054094002f8,0xea138090cb01a068211]),(natLimbs [0x56,0x4208290290560817c071,0xaa138090cd03600820f]),(natLimbs [0x856415051,0xa43281701300a06288a]),(natLimbs [0x6a04208,0x80f81682b05c04407005,0x6010ac26b04a0617d1]),(natLimbs [0x23f021042,0x7c048442250360a22ca]),(natLimbs [0x85c09,0x21302104106209809000,0x2b42643d82b01a068650]),(natLimbs [0x85c09,0x2130210420720d809009,0x142643d80304a068650]),(natLimbs [0x10ad0f819019425045,0x540340301304a06228d]),(natLimbs [0x66,0x85687c0d304400104075,0x9c042282fb05a06820f]),(natLimbs [0x204207,0xc0b41582901c01401800,0x2b05f82200d046070650]),(natLimbs [0x11410c41,0x642d0490980e81f02d05,0x60b007005006004a3040,0xc80502181b09a090658]),(natLimbs [0x8590980cc1502a,0x340022d8185881c1f8c]),(natLimbs [0x4ba2b832426044,0x611780841303215038c]),(natLimbs [0x2,0x100118084530023e2887])]
private def triD9Page199 : Array Nat := #[(natLimbs [0x408,0x41081f02504c03404251,0x1f0560be00505607064f]),(natLimbs [0x82c85c08,0x41101d03e04a08c1300d,0x1602c0e0050505e17d1]),(natLimbs [0x42c84a0880c418821,0x340280c3f85823e1f8d]),(natLimbs [0x2b041,0x5003406505a08c1281b,0x3a02c06801064100bd0]),(natLimbs [0x1410819000ad425818,0x5fa3f8083f09d411414d]),(natLimbs [0x2042b21a01a41a81b,0x320003a84a0823e1f8d]),(natLimbs [0x4570650cc09213018831,0x12f80885303a0a868e]),(natLimbs [0x1021602b22b0514128fd,0x9c041f82fb03411414e]),(natLimbs [0x808564a1070,0x790bf80a81b0141047cb]),(natLimbs [0x46183,0x28648590980d81682b05,0x60881082203c01401806,0x20b003981c07810c057]),(natLimbs [0x10640820b21702484c06,0xc0941182601a02c05802,0xc380981c07810c155]),(natLimbs [0xad06504909,0x40c41b0250460980680b,0x18d980a81c08022c152]),(natLimbs [0x82,0xa4044058288a80e2888]),(natLimbs [0xd41943282484a06,0x20d81682b05402407005,0x60180a8180e80ec114]),0x8240a41681b0041022c7,(natLimbs [0x58,0x41101f0250460980b00d,0x16030ae0450360a17cf]),(natLimbs [0x104407,0x40f81282304c03405808,0x668100bc2c50360017d0]),0x40010582d0341022c6,(natLimbs [0x85909411018831,0x30b280c3f08023e1fcc]),(natLimbs [0x820ef41481d,0x1f0341fa8230341022cb]),(natLimbs [0x82,0x1020650810920b40d818,0x8aa0d8084011f410428f]),(natLimbs [0xb102103e03a06c0f010,0x8a0cc84426d0421417ce]),(natLimbs [0x97,0x21302103c0620c417011,0x145620104303a081f8f]),(natLimbs [0x1021640d5,0x5a3e1fa8230341022ca]),(natLimbs [0x5a83282484906,0xc0941182402c0340580a,0x20840ad0306ca0a1593]),(natLimbs [0x10650ca09,0x21281883604a08c1300d,0x16038082102ba0a1591]),(natLimbs [0x410,0x7720615981d0541022c8]),(natLimbs [0x4085a0ad046821,0x3a3f8083f5054104a0c]),(natLimbs [0x15904a06c08c1301b,0x3c0300a0c81160b0b0d]),(natLimbs [0x20bc08c1300b,0x400c0e0141915b0b0b]),(natLimbs [0x302d05,0x60b81282304c0340580e,0xa00c001602b05f0650]),(natLimbs [0x102504207,0x20d81282304c03404158,0x2f60b022014066070651])]
private def triD9Page200 : Array Nat := #[(natLimbs [0x82c85c0841101d03906,0xc0941182601a02c05000,0x2f6060720140660a1055]),(natLimbs [0x41081f023,0x40058042c02f165064a]),0xc098050012815a17c6,(natLimbs [0x6601a030833,0x5608c058002f4104a0b]),(natLimbs [0x210212021029,0x5a078082205f600228b]),(natLimbs [0x10ca,0xa214413010191142b48]),(natLimbs [0x40b811826,0x16024001d02f0ac4a0a]),(natLimbs [0x20840f81582a,0x4c00c001784d25017cb]),(natLimbs [0x8450420740b811826,0x2c02c042210925017cd]),(natLimbs [0x20b811826,0x16028000902f0ac4a0a]),(natLimbs [0x87c09,0x2130210420720d40f012,0x142603d803042168650]),(natLimbs [0x2,0x1920b009800411142b47]),(natLimbs [0x103e05,0xa0ac1602104c01401806,0x80560be045016070650]),(natLimbs [0x9441281d031,0x5c06c0c4510a167064b]),(natLimbs [0x56880,0xbe0bd1412881081e010,0x2bc1101182d016070650]),(natLimbs [0x10981081f012,0x2b14447c410a56061f8b]),(natLimbs [0x204208,0x40f81282304005806809,0xa0560be02d006070650]),(natLimbs [0x82103c,0x280022815b0311647c9]),(natLimbs [0x105a,0x840e410808811162cc8]),(natLimbs [0x82c85c08,0x41101d03e04a08c1300d,0x1602c0e02d0005e17d1]),(natLimbs [0x1982b028,0x43304406304a06c0e80d,0xac0406484906a008211]),(natLimbs [0x109a0a414818,0x5f0acc0c2c09d4101f8b]),(natLimbs [0x84a0880e41a82e,0x28122960888a6061f8c]),(natLimbs [0x10650cc11,0x41642e0490920c414819,0x114a2070111f2148691]),(natLimbs [0xac0e8145,0x5a014242fb034101f8a]),(natLimbs [0x2c1,0x90110198005f0ac1f88]),(natLimbs [0x2084022b212c102fb,0x1fc044a03f305810c0cd]),(natLimbs [0xab,0x1042002fc19213019823,0x1f81d8080cb05238158f]),(natLimbs [0x410,0x5f21301981c082381f88]),0x8101740c0cb051142887,(natLimbs [0x3605f,0x9b81682b05c05409816,0xa00c018240880e0a10]),0xb1094c06810568121fc7]
private def triD9Page201 : Array Nat := #[0xb323e066814086022087,0xa00c7d82409a042286,(natLimbs [0x2c4410,0x1960b40e04d026081fc9]),0x60b00e160826081fc6,0x140c451030582085,(natLimbs [0x10e1fa813,0x20f682681b0041047ca]),0x804c06048568581fc6,0x47e013018582085,0x7ea00c7e814096062287,(natLimbs [0x2083f3,0x5a0700a163048121fc9]),(natLimbs [0x588,0x81016c168187f104c108]),(natLimbs [0x1920b008512,0xa21500c56b0485021cb]),(natLimbs [0x82484c0821101c83a,0x620c40301c0123e1f8d]),(natLimbs [0x4124248440720e81a82c,0x521c22e006036081f8e]),(natLimbs [0x112,0x2130208440720e818835,0x580a417018806081f8f]),(natLimbs [0x21421f23f02203c,0x2b43380884301c06208c]),(natLimbs [0x10ac0ac14826,0x6001e484e036020b0b]),(natLimbs [0x21101e0342b850866042,0xac0442841305c06c10e]),(natLimbs [0x2270248320520a810821,0xf212c0301b0143246ce]),(natLimbs [0x11fc0a407003,0x23606884b04c060b0b]),(natLimbs [0x22b,0x41242483605a0ac1600e,0xa00c0086603059410f]),(natLimbs [0x84c0821101c839,0x620a29504e0323e1f8c]),(natLimbs [0x4,0x714421c846032241f87]),(natLimbs [0x102905850428512,0x19415027010826090acc]),(natLimbs [0x11b,0x21f0248320520ac11021,0x960003f01b01226864f]),(natLimbs [0x10490921101c839,0x62002943fe0323e1f8c]),(natLimbs [0x58a2b,0x41242503605a0ac16026,0xa00c011450105980d0]),(natLimbs [0x2,0x940d0045888716780c7]),(natLimbs [0x12e1f8086,0x260442b01c0760a288a]),(natLimbs [0x4b87e,0xd84250310680a417015,0x260420203e036084290]),(natLimbs [0x4020940d817024,0x360187d0600b0d8164c]),(natLimbs [0x22c84a,0x6c0900c2c0874181649])]
private def triD9Page202 : Array Nat := #[(natLimbs [0x10650c912,0x2170208440720f01501c,0x1c040e981c1f8148311]),(natLimbs [0x419,0x4330208440720f416029,0x580380981e04225028f]),(natLimbs [0x20a0ca19,0x2250208440720f416029,0x580380b023038148311]),(natLimbs [0x10650ca0c,0x4170208440720f01481c,0x1c0416581c0a83e4491]),(natLimbs [0x83,0x286485c0921301883605,0xa0ac1481e01403802803,0x3480f0110820f8116]),(natLimbs [0x25e0ca19,0x81301902e03a06c0d00a,0x14b8084510721087d1]),(natLimbs [0x20ca1941642c842,0x16078088008043e1fcc]),(natLimbs [0x60540640d00e,0x60187c16109c08228b]),(natLimbs [0x8123806882e,0x36061ec16300c08424b]),(natLimbs [0xd41943302484907,0x80c41b02d0560b80500e,0xa00c03011086078114]),(natLimbs [0x8328660610740b8044b9,0x2ba1180981b00c08470e]),(natLimbs [0x810b206b02e,0x60187c84b03059810b]),(natLimbs [0x4bc1943281482c,0x4c0280701503600288c]),(natLimbs [0x20ca19412425032,0x114b8088050343e1fcc]),(natLimbs [0x83,0x28648590980c41b02d05,0x60a40f00a01c01401800,0x6d03480f0110820f8116]),(natLimbs [0x25e0ca19,0x21301902e03a06c0d00a,0xdb8084510820e87d1]),(natLimbs [0x41943282c85a,0x1200c0f0121f8181fcb]),(natLimbs [0xd41943242603106,0xc0b41582e01403802803,0xdb8098190820f8114]),(natLimbs [0x4b921,0x2390650c90740b80415d,0x8c0502181e046010310]),(natLimbs [0x570650cc0b01081700a,0x1c0540d8021f20e288e]),(natLimbs [0x42b8328660590b,0x41242604206c02804958,0xa5c0444681d0860087d3]),(natLimbs [0x432c2083e0560b807003,0xdb80904109251810e]),(natLimbs [0x156,0x43242103e0560b80500e,0x6018082b109251810f]),(natLimbs [0x2cc4908a10501701d,0x360700417d00c080b0d]),(natLimbs [0x2cc410,0x2f4508328002c83e2c89]),(natLimbs [0x5102c4564ae028,0xb30d900417e04814c0cc]),(natLimbs [0x2cc17c0c41842e02b,0x31050068002c83e1b0d]),(natLimbs [0x2cc5686c05883105c,0x5114c0e00c0a05f810d]),(natLimbs [0xae833021008,0xad21180843b0383e200b]),(natLimbs [0x94419,0x43282c85e0115c8a2846,0x215a83084b03a0107d0]),(natLimbs [0xb10d882c85c09,0x21302302d0560ac13005,0x60141981c07c04c053]),(natLimbs [0x2102484808,0x80c41b0250460840f00d,0x16028030130580e1592])]
private def triD9Page203 : Array Nat := #[(natLimbs [0x840b21682484a06,0x20d81282304c0340580a,0x20140f01011810c154]),(natLimbs [0x859,0xa40a40d0000810e2888]),(natLimbs [0x1b205a09,0x21381682b05c01401804,0x5660d40f0130480e0391]),0x2000eb0130520c2286,0x8720a1698060220c2287,(natLimbs [0x2b41a01c424835,0x36064008540860a21cc]),(natLimbs [0x409213018835,0x4208c0f0140e60b404b]),(natLimbs [0x6c,0x41242483604a08c1300d,0x160340103602056158f]),(natLimbs [0x1b084905c0740d818,0x8a104c188560280e47cd]),(natLimbs [0x230250460840f00d,0x16021b280602224158d]),0x43e21c8fb0085e2286,(natLimbs [0xb2,0x10e82c85909811018833,0x540b02581e02215038f]),(natLimbs [0x10590b812426031,0x640642858e0223e1fcc]),(natLimbs [0x22c3600e,0x41642f02d0560ac10826,0xa00c0181c076030bd1]),(natLimbs [0x820b21702484c06,0xc0941182601a02c05802,0xc2c0f01407810c154]),(natLimbs [0x43e47c84c,0x620c20b01300a06228a]),(natLimbs [0x2c83f432,0x41642c84c0841101d03c,0x620c2018190ac0447d1]),(natLimbs [0x21209,0x21241b0250460980680b,0x105681836602a0a1590]),(natLimbs [0x604a08c1300d,0x16021b0215050568bcb]),(natLimbs [0x5887e,0x41642c84c0841101d820,0x8082341981d05c044290]),(natLimbs [0x1025029,0x521482a0130485e2289]),(natLimbs [0x43a19,0x8124260420840e41902d,0x321e84d82300c0442d0]),(natLimbs [0x3f10981081c528,0x8245628981d01c0447cc]),(natLimbs [0x87,0xfd02484a0880e41a828,0x8a14b04581e02609400f]),(natLimbs [0x40c11,0x41642e0490920d414829,0x114ac0d826024344290]),(natLimbs [0x409413019021,0x1f01d40c03b0181021cb]),(natLimbs [0x82c85c09413019829,0x560618403d0481021cd]),(natLimbs [0x22c3f06c,0x7a82c85b0440980a813,0x201cc0e82c076030491]),0x2f232186813010562007,0x6c0942c580d020562007,(natLimbs [0x10f9,0x1f80d0af013016010a08]),(natLimbs [0x1054,0x62150af013056090a08])]
private def triD9Page204 : Array Nat := #[(natLimbs [0xb00ca0520ac10821,0x760180c89b01c0443cd]),(natLimbs [0x82484c0821101c83a,0x620c40301e0223e428d]),(natLimbs [0x848,0xa210041b01e022144448]),(natLimbs [0x209,0x2124220390740c41a82c,0x520243b01e02608428f]),(natLimbs [0x40109,0x8104220390740c41a82c,0x520b80c89304c044290]),(natLimbs [0x42b43e47c84c,0x685102580e036010b0b]),(natLimbs [0x42b414426034,0x2881242982e036090b0b]),(natLimbs [0x113,0x170248320520ac10821,0xf212c0301301c0646cf]),(natLimbs [0x4124260410820e419829,0x522229701e02a08428e]),(natLimbs [0x2039,0x714442301e022144488]),(natLimbs [0x42c43e426034,0x2823f027013016010acb]),(natLimbs [0x8588288510940a415808,0xa2851025806026090ace]),(natLimbs [0x46e0490640a415821,0xf212c0301b01c0444cd]),(natLimbs [0x5111b812404141,0x960180887b04c0644cc]),(natLimbs [0x209,0x2124220390720cc14808,0x7f14b80c86e02a08428f]),(natLimbs [0x8248490880e41c831,0x14a1ff01e0223e428d]),0xe15a8260315a21c6,(natLimbs [0x10b10590b813019828,0xb20fd0bd8188bc0821cd]),(natLimbs [0x2042cb,0xc3f8130110760622c9]),0xc0f011071162945,0x970fc4af0108b43e4a07,(natLimbs [0x3f42c81642c849,0x740c2b68190643e21cc]),(natLimbs [0x1010b085a0920d81500b,0xc3f40c05e0420e8bce]),0x8b40c16117e0220e25c7,(natLimbs [0x7e,0x85902c85a0921281982a,0x5a0629702300c04444f]),(natLimbs [0x1f884c0821101c83b,0x311644903602a0025cd]),(natLimbs [0x20440720f414828,0x7e058c0f02602a00448c]),(natLimbs [0x7e,0x2130208440720e818828,0x9711644b01604607400f]),(natLimbs [0x1020844,0x720641f0107e22425c9]),(natLimbs [0x2c9059,0xb0fd0bd81a1f4150b09]),(natLimbs [0x25c3f12881041d009,0x2b21180905303c08470d]),(natLimbs [0x88a0921281982a,0x50fc29681e046010b0c])]
private def triD9Page205 : Array Nat := #[(natLimbs [0x289059,0xb60ac0c3f60485e21c9]),(natLimbs [0x12e1f89412181042203a,0x120f80981b00c08470e]),(natLimbs [0x84a,0x615a41a8187e43e21c8]),(natLimbs [0x3f20921281982a,0x514b40f01604600444c]),(natLimbs [0x16421c3f12141642e049,0x911701981a1f6010b0e]),(natLimbs [0x25c3f121239020844,0x720e22f01300c084a0d]),(natLimbs [0xfd0ae0590b,0x4124250330540a294959,0x1181042281e02c08c012]),(natLimbs [0x1020840,0xae15a1f981c1fa008bc9]),0x15a1f85750045e2286,(natLimbs [0x83286604909,0x80c41b0250460800f00d,0x160380882b000561592]),(natLimbs [0x102c85c08,0x41101d03e04a08c1300d,0x160340c0302f60a17d1]),(natLimbs [0x85a,0xa2148128180b1162b48]),(natLimbs [0x20b411825,0x16028001e82b0be8b0a]),(natLimbs [0x42034039043,0x4602c005682b20c8b0b]),(natLimbs [0x1,0xb40b00d8003a1162b47]),(natLimbs [0x21a0350650cc09,0x21381682b05203802803,0xa0d8088330405642d3]),(natLimbs [0x10650cc09,0x21301883604a08c1300d,0x1603808803050561591]),(natLimbs [0x40b411825,0x16024000882b0be8b0a]),(natLimbs [0x4223881c82e,0x20b540c1e85660022cb]),(natLimbs [0x302d05c0941300d,0x1c01400179282160acc]),(natLimbs [0x81642f0250460980680b,0x10cd40c17b0020c844e]),(natLimbs [0x3681c831,0x160086485b0442643ca]),(natLimbs [0x11416116419,0x43301d03e03a06c0e161,0xa81c4270160720c47d2]),(natLimbs [0x8328660740921281e031,0x6a0841301305a028ace]),(natLimbs [0x46a0ac14821,0x3a00c0103a2ca024a0b]),(natLimbs [0x11641943282c85c09,0x21301e0310660040040c,0x2c81cc0f0160723f4054]),(natLimbs [0x103903d,0x5a0880e8022c4574049]),(natLimbs [0xa10e11c83241040e,0x21164028082b23e158d]),(natLimbs [0x2049,0x64042b60311f4561f88]),0x3a00ec11808ada008b07,(natLimbs [0x20616419,0x43282c85c096028b2832,0x1a80ec0f010ad23f4011]),0x760880d808ada008b07]
private def triD9Page206 : Array Nat := #[(natLimbs [0x5886702d05,0x60b81282304c0340580e,0xa00c030140820c0ad2]),(natLimbs [0x1620b,0x21601f02d0560ac10826,0xa00c0181a0181022d0]),(natLimbs [0x5,0x90650ca0b21702484c06,0x20cc1482e04a08c1300d,0x1602c0f0140880ec016]),(natLimbs [0x1,0x1f21241a03b008582287]),(natLimbs [0x1aa0ac15825,0x3607401804071170b0b]),(natLimbs [0x41242604407,0x40e41b0250460980680b,0x584a20150360b0652]),(natLimbs [0x1641900f812824,0x2c0340681b0015b020c]),(natLimbs [0x22c070,0xad23f01e81b016010b09]),(natLimbs [0x10920d411825,0x16024028181160b0b0b]),0xe42a81b058582886,(natLimbs [0x2c83286504909,0x40c41b02b05203802803,0x23f40f0140701cc113]),(natLimbs [0xb10ca09,0x21281b02b05c00c00850,0x8bc042ae81c0701cc051]),(natLimbs [0x10ca0e,0xc0b4158290480700b005,0x601808251066030ad0]),(natLimbs [0x2,0x1f8070088fb0085622c7]),(natLimbs [0x302d0560b00880e,0xa00c0026b040bf0acc]),(natLimbs [0x42e0490940e41a011,0x121ec0109b04a06864d]),(natLimbs [0x181682b05802407005,0x6000b20c82fa088acd]),(natLimbs [0x5,0x88a10590b80e81f02d05,0x60b8028030025043084c,0x185882581c02a090656]),(natLimbs [0x10920d415829,0x4a00c008082b858158b]),0x1e818ad6010b05,(natLimbs [0x309,0xb20ac0c56c072150b08]),(natLimbs [0x21241a82b,0x5a00c028202b858158a]),(natLimbs [0x22c8330390590b,0x81242603a0780cc16163,0x301c22f01607a084293]),0x5800ec15805041168b07,0x760a80d805041168b07,(natLimbs [0x9783303a049,0x980d8084590a457410b]),(natLimbs [0x4488490620b411823,0x3a02c041ec07858158d]),(natLimbs [0x8b07a44a088,0xe21640c8fc072150b0b]),(natLimbs [0x10590b,0x8124250440740f018831,0x4c041fd81a0123e1f90]),(natLimbs [0x2c10920d411825,0x160240181811a0a8b0c]),(natLimbs [0x8590920d411822,0x3a02c0415811a0a8b0c]),(natLimbs [0x86a0ca19812426031,0x620025f0110aa0a8acd])]
private def triD9Page207 : Array Nat := #[(natLimbs [0x21301a823,0x4a02c042f82b6010b0a]),(natLimbs [0x22f90980d415829,0x1a00c002f82b6090b0c]),(natLimbs [0x1,0x1f01601e81b0085822c7]),0xb21401e81c2c6082b47,(natLimbs [0x604a08c1300d,0x160216201b0505f0acb]),(natLimbs [0x101d029,0x541442a01b0485622c9]),(natLimbs [0x2c604a08c1300d,0x16021998002fa06844c]),(natLimbs [0x209039,0x5432c118050342643c9]),(natLimbs [0x21920b,0x2164260420880c41982e,0x2c0ec0c40207a081f90]),(natLimbs [0xb3415829,0x1a00c0103a2ca084a0a]),(natLimbs [0x81e82a,0x3a03401160304574109]),(natLimbs [0xb013701d,0x36061988502f23e844a]),(natLimbs [0x213018831,0x520225c4022ba081f8a]),(natLimbs [0xad,0xb00a20d01a832414458,0x81c044068210a05642cf]),(natLimbs [0x40920c416823,0x4a02c040882b6010b0b]),(natLimbs [0x81341582d,0x6001b68302b6090b0a]),0x5f02300c0cc2c6010ac7,0x6d02300c0cc2c6090ac7,(natLimbs [0x102604207,0x20d81682b05c01400178,0x2c60701e014066090651]),(natLimbs [0x10590b81281f02d05,0x60ac070050005e0b00d5,0x660701e014066090654]),(natLimbs [0x5,0x90650ca0b21702603106,0x60a4170250460980680b,0x1022c0f0140880ec016]),(natLimbs [0x81f023,0x4c021601602f1650649]),(natLimbs [0x407,0x40f81682b05804407005,0x6000680182c11642cf]),(natLimbs [0xbe0bc1421c20b811826,0x120181c8582c165064e]),(natLimbs [0x10490981,0x82203a0720d81682b05,0xc0941182601a02c07005,0x6000a20110383242d8]),(natLimbs [0xb20cc0b00f812824,0x380580680b008102b4d]),0x2203980c2c6010ac6,(natLimbs [0x5910b21241a823,0x4a02c041581160b0b0c]),(natLimbs [0x588,0x1101cc058042c856c108]),(natLimbs [0x58a1941281b02b,0x5c00c001600e6090acc]),(natLimbs [0xb015c1943302c85a09,0x21281883605a0ac17005,0x60140f0140701cc055]),(natLimbs [0x10ca0ec0ac17016,0x6008b103b012124a0c])]
private def triD9Page208 : Array Nat := #[(natLimbs [0xa20ca19,0x81242702d0560b802803,0xc04410943010561591]),(natLimbs [0x10650cc09,0x21241b0250460980680b,0x105180882b000561591]),0x87c8f88b6002285,(natLimbs [0x2fd0560a412803,0x6024249404a0568b0c]),(natLimbs [0x2b60560a813003,0x60281d1604605e4a0c]),(natLimbs [0x20840f81582a,0x4c00c001784d25017cb]),(natLimbs [0x4350650cc09,0x21381682b05c01401801,0x28c044041430405642d2]),(natLimbs [0x2f832a0ac15025,0x6004a084b010568b0c]),(natLimbs [0x2b038c0ac14826,0x6008b103b0105e4a0c]),(natLimbs [0x40921281c835,0x3600c1087a1942642cb]),(natLimbs [0x207c0ac14826,0x6000b28082f8322c4b]),(natLimbs [0x4a08a41281d031,0x5c06c0c8502c8322ccc]),(natLimbs [0x10017c17a,0x2840e0b2808b123f064a]),(natLimbs [0x14a17c17a1c416415801,0x5981d81d01167064e]),(natLimbs [0xb10590b,0x80e81f02d0560b802803,0x6070121650105e17d1]),(natLimbs [0x1bc8690ba0ac1581d,0x6004a084d0180f0b0d]),(natLimbs [0x1189410920d41582d,0x4a00c0103a2ca02c0cd]),(natLimbs [0x600ac8590920d41582d,0x4a00c0181a07459404e]),(natLimbs [0x40f811826,0x12140b20002f165064a]),0x40e40c1640016422c6,(natLimbs [0x10590b80e81c80c,0x58c0c0d40211647cc]),(natLimbs [0x82c85c08,0x80e81f0250460980680b,0x1058c0e02d0005e17d1]),(natLimbs [0x10920d411825,0x160240015811858158b]),(natLimbs [0x424835,0x540429604c116061f89]),(natLimbs [0x2050d419,0x43282c85c09212418829,0x114b8098190a23f0451]),(natLimbs [0x4006c0b41582e04,0xa08c1201a02c0340580e,0xa00c00849070be1594]),(natLimbs [0x204909,0x80d81682b05405802803,0x16217d8202c20e1590]),(natLimbs [0x2290540980c41882e,0x32142085880b60821cd]),(natLimbs [0x419,0xc0b41582e00a00c002fa,0x21620ad00b0405082cf]),(natLimbs [0x5920b,0x4130208410740c41b012,0x220016301c0723e1f90]),(natLimbs [0x105909,0x8104220390740c41882e,0x21621670188023e1f90]),(natLimbs [0x43282882e,0x22142c40c882608228a])]
private def triD9Page209 : Array Nat := #[(natLimbs [0x42,0x81242603106c09411826,0x1a02c04593050ac1b0f]),(natLimbs [0x20b,0xc0b41582e00a00c002b4,0x31620be00d04059064f]),(natLimbs [0x1850911220f80e010,0xb111610701504214158d]),(natLimbs [0x40b,0x2130220390720c417014,0x214a8270185623e1f8f]),(natLimbs [0x83286404908,0x20f81682b05407802803,0xc0418603b010501612]),(natLimbs [0x21381682b05405802803,0x11618604b040d8158e]),(natLimbs [0x2,0xa21428a038876082087]),(natLimbs [0x1ac06804398,0x56a0e0882fe02608208b]),0x23202184179076082087,(natLimbs [0x1360ca19,0x20f81682b05c01401800,0x8ac04186038286081611]),(natLimbs [0x5911b812419001,0xf0b0c0582a1941644cc]),(natLimbs [0x4c40980c398,0x56a0e1642fe02602208b]),0x6f20818417b010562087,(natLimbs [0x83,0x286702d0560b81282304,0xc0780680b01c01401800,0x610db808839060b01596]),(natLimbs [0x409,0x20d81682b05c01401800,0x610b0c043782c20e158f]),(natLimbs [0x40b,0x4168248490880e41c836,0x22002970187f23e1f8f]),(natLimbs [0x58a0b412818834,0x38021620160323e21cc]),(natLimbs [0x20836842832866069,0xdc061bf0150123e158d]),0x20429810a260b0ac6,(natLimbs [0x5f01300f015,0x2604418853050b1038b]),(natLimbs [0xd8424831,0x5a04c088540823f0aca]),(natLimbs [0x580988c90920cc16825,0x160202e81408856c00e]),0x5801d00805c2b6010b07,(natLimbs [0x1021824,0x2602c0215826858c149]),0x6101d00805c2b6090b07,(natLimbs [0x1611921241a82b,0x5a00c028100e6090acc]),(natLimbs [0x584650890920d411825,0x1602c0281408856c14e]),(natLimbs [0x1611921241a82b,0x5a00c028100e6030acc]),(natLimbs [0x846043,0x560900980c2b858c009]),(natLimbs [0x87,0xbf02104207c0780a813,0x209a8443330023e160f]),(natLimbs [0x1041310920cc16825,0x160202e81408856c00d]),(natLimbs [0x1,0x1f032022813018562087])]
private def triD9Page210 : Array Nat := #[(natLimbs [0x9884906a08c1280b,0x160040281408856c14d]),0x192140228142b60a2887,(natLimbs [0x2f90920d415829,0x1a00c028100e6090acc]),0x5f01141280b051050ac7,0x4a011416800a26030ac7,(natLimbs [0x828448490660a416823,0x4a02c0604502856c00e]),(natLimbs [0x470650ce05,0xa0ac1702404403802803,0xc044208390920c2292]),(natLimbs [0x41981242484406,0xc0b41582e04405802800,0xb141417f011076078053]),(natLimbs [0x45419,0x43381682b05c08813005,0x6002c701109c024ad0]),(natLimbs [0x2cc4a08a,0xb10650cc0880f80e81b,0x30ff8090f90920c8291]),(natLimbs [0x10650ca,0x220e2c49421f4144ac9]),0x16211981906c0221c6,(natLimbs [0x2cc3fa0b21241901a,0x8c4720308143e21cd]),0x81e0125021c4,(natLimbs [0x5,0x70650ca0b21702484c06,0x20d81682b05c09013005,0x601809819072118056]),(natLimbs [0x14419,0x43202702d0560b812026,0xa00c030120120c2290]),(natLimbs [0x3fc0b412425031,0x616622a81a0a43e21cc]),(natLimbs [0x2,0x900e81883046c0221c7]),(natLimbs [0xff0650c90b40c41b026,0x2104202818b3414444e]),0x21281b0085808c21c6,(natLimbs [0xb3,0x1142043f86d432036059,0x910f80a81a1f20c828f]),0x1668281d05f43e2286,(natLimbs [0x2c495c19432424836,0x48024a3010826061fcd]),(natLimbs [0xb10b10650cc07,0x20e41b02d0560b813005,0x601423011096078053]),(natLimbs [0x1630650ca09212818836,0x416682b0150360a1fce]),(natLimbs [0x58a1941281b020,0xb310017f0150360a1fcc]),(natLimbs [0xb183301f020,0x87a102cf01303814448b]),(natLimbs [0x1662c60ca09212818836,0x480221f01505606228e]),(natLimbs [0x16183,0x28650590b21101c83e05,0xa0ac1702404409802803,0x6078080690920d8057]),(natLimbs [0x84906,0xc0b41582c04405802800,0xe41502581e012101b10]),(natLimbs [0x5887f832864830,0x822504270121fc024acc]),(natLimbs [0x2c0,0x4616380483b031000bc8])]
private def triD9Page211 : Array Nat := #[(natLimbs [0x2282c419,0x43203702d0560b812026,0xa00c0301106c024ad1]),(natLimbs [0x2cd059,0xb4068004091c43e21c9]),(natLimbs [0x15a,0xb05e18581e0120e2008]),(natLimbs [0x5,0x70650ca0b21702484906,0xc0b41582e04809802803,0x1d809819072118056]),(natLimbs [0xb3162229049,0x940c41a00d0343e21cb]),(natLimbs [0x2c60ca19412818836,0x410180859d03414444d]),(natLimbs [0xb1,0x1141fc2c42b256864068,0x8743e41b01503212828f]),(natLimbs [0x2ce0ca1941241a023,0x31001ff0120683e228d]),(natLimbs [0x419433022039,0x71662c43fb0383e200b]),(natLimbs [0x45419,0x4328260440720e818830,0xb31002c43fc1f6070290]),(natLimbs [0x10650cc,0x48042cc3f88a83e2009]),(natLimbs [0x83286483e05,0xa0ac1702204c01401800,0x6da11809819062138052]),(natLimbs [0x94,0x11416302603a06c0c36d,0x8c0421d82906212828f]),(natLimbs [0x20ca,0x19c0840c56e022501fc8]),(natLimbs [0x81642d0490940c41b020,0xb380221e81e0260a1fce]),(natLimbs [0x4328248360560b811026,0x60003b01108257804e]),(natLimbs [0x10ae0ca19,0x21681883604256203010,0x822222ce81d0860a8291]),(natLimbs [0x86484a06c0ac17026,0x60016301108257804d])]
def triD9 : Array (Array Nat) := #[triD9Page0,triD9Page1,triD9Page2,triD9Page3,triD9Page4,triD9Page5,triD9Page6,triD9Page7,triD9Page8,triD9Page9,triD9Page10,triD9Page11,triD9Page12,triD9Page13,triD9Page14,triD9Page15,triD9Page16,triD9Page17,triD9Page18,triD9Page19,triD9Page20,triD9Page21,triD9Page22,triD9Page23,triD9Page24,triD9Page25,triD9Page26,triD9Page27,triD9Page28,triD9Page29,triD9Page30,triD9Page31,triD9Page32,triD9Page33,triD9Page34,triD9Page35,triD9Page36,triD9Page37,triD9Page38,triD9Page39,triD9Page40,triD9Page41,triD9Page42,triD9Page43,triD9Page44,triD9Page45,triD9Page46,triD9Page47,triD9Page48,triD9Page49,triD9Page50,triD9Page51,triD9Page52,triD9Page53,triD9Page54,triD9Page55,triD9Page56,triD9Page57,triD9Page58,triD9Page59,triD9Page60,triD9Page61,triD9Page62,triD9Page63,triD9Page64,triD9Page65,triD9Page66,triD9Page67,triD9Page68,triD9Page69,triD9Page70,triD9Page71,triD9Page72,triD9Page73,triD9Page74,triD9Page75,triD9Page76,triD9Page77,triD9Page78,triD9Page79,triD9Page80,triD9Page81,triD9Page82,triD9Page83,triD9Page84,triD9Page85,triD9Page86,triD9Page87,triD9Page88,triD9Page89,triD9Page90,triD9Page91,triD9Page92,triD9Page93,triD9Page94,triD9Page95,triD9Page96,triD9Page97,triD9Page98,triD9Page99,triD9Page100,triD9Page101,triD9Page102,triD9Page103,triD9Page104,triD9Page105,triD9Page106,triD9Page107,triD9Page108,triD9Page109,triD9Page110,triD9Page111,triD9Page112,triD9Page113,triD9Page114,triD9Page115,triD9Page116,triD9Page117,triD9Page118,triD9Page119,triD9Page120,triD9Page121,triD9Page122,triD9Page123,triD9Page124,triD9Page125,triD9Page126,triD9Page127,triD9Page128,triD9Page129,triD9Page130,triD9Page131,triD9Page132,triD9Page133,triD9Page134,triD9Page135,triD9Page136,triD9Page137,triD9Page138,triD9Page139,triD9Page140,triD9Page141,triD9Page142,triD9Page143,triD9Page144,triD9Page145,triD9Page146,triD9Page147,triD9Page148,triD9Page149,triD9Page150,triD9Page151,triD9Page152,triD9Page153,triD9Page154,triD9Page155,triD9Page156,triD9Page157,triD9Page158,triD9Page159,triD9Page160,triD9Page161,triD9Page162,triD9Page163,triD9Page164,triD9Page165,triD9Page166,triD9Page167,triD9Page168,triD9Page169,triD9Page170,triD9Page171,triD9Page172,triD9Page173,triD9Page174,triD9Page175,triD9Page176,triD9Page177,triD9Page178,triD9Page179,triD9Page180,triD9Page181,triD9Page182,triD9Page183,triD9Page184,triD9Page185,triD9Page186,triD9Page187,triD9Page188,triD9Page189,triD9Page190,triD9Page191,triD9Page192,triD9Page193,triD9Page194,triD9Page195,triD9Page196,triD9Page197,triD9Page198,triD9Page199,triD9Page200,triD9Page201,triD9Page202,triD9Page203,triD9Page204,triD9Page205,triD9Page206,triD9Page207,triD9Page208,triD9Page209,triD9Page210,triD9Page211]
private def triH9Page0 : Array Nat := #[0x4120000100003110200,0x13100000410010100112,0x31000030703002100021,0x1020001102000000110,0x60010031311100000100,0x121220100000003010,0x20000210000103210001,0x4010100120000020101,0x210006000300200003,0x1103100020020101121,0x10000110007112112110,0x1010000000112000000,0x620000101000100300,0x30111000400034020,0x504002010020010002,0x10103000020020005401,0x130210030600200040,0x41000042001015411212,0x2000000803010000200,0x10060040000201005013,0x1033000001221206120,0x2040000000000020,0x200023120012100000,0x70005100100000100104,0x2220003005000301030,0x100000120718000701,0x1110036001020102706,0x24100421201041010221,0x1061006050012600000,0x1021200000300110100,0x1000000601000060002,0x4300115100501]
private def triH9Page1 : Array Nat := #[0x2201050400020011000,0x21024030002050110024,0x24010202020007502041,0x38230000000005523,0x0,0xa04d000079018000000,0x0,0x0,0x2507f0190b46b00,0x3708000000000000000,0x519a800000000,0x0,0x0,0x80a800000000,0x28488000000000,0xa01f800000000000000,0x1090,0x4618822880003ab46,0x20000000009167800000,0x396ec000000000000657,0xc2880000000000000000,0x0,0x600000000000028e0200,0xa2bfd31e00000400,0xf040000000013c400000,0xf0000000000000000031,0x72a,0x5750000000010ede0000,0xe,0x0,0x4408000,0xf1818]
private def triH9Page2 : Array Nat := #[0x0,0x0,0xbe4c2d0,0x3bdc8b800,0x0,0x0,0x71e1c000000000,0x716fa1178000000,0x0,0x4176c,0x0,0x4983000,0x8b9c0000,0x38a1000070eec00000,0xc0000000000002084000,0x3079,0x32bb0,0xe21c0000000000,0x66a40000000000000000,0x899c0000,0x0,0x49e8b910dc58a0000000,0x0,0x12e0000000000,0x0,0x1e4aa5aad80000000,0x8fcc,0x0,0x0,0x0,0x6d23000000,0x0]
private def triH9Page3 : Array Nat := #[0x0,0x1c34b00000,0x7223915700000000000,0x935a80000b23e000,0x20e6800000000,0x0,0x23e5800,0x0,0x5290,0x1403400,0x0,0x0,0x6806c00000000827580,0x34b340000000,0x81923b700000411a0000,0x12,0xb07bed84000,0x1ff40000000000000000,0xf4000000000000000003,0x78d180000000081,0xa6a6e1aa0a4d80000000,0x8137800000001,0x9019800000,0x800000000a7900000000,0x10b5400000000a102,0x0,0x0,0x52448000,0x2f0f782ef000000000,0x6800014a784275000000,0x22a,0x3500a0000]
private def triH9Page4 : Array Nat := #[0x6170000000,0x1877a00000000000,0x3ece8000000000000,0x26000000000000000000,0x1db5f112e2772e2,0x309d00000000,0x287482124a2300000,0xf80000479892ab800000,0x50cd4ceb4c95d00004a5,0xa327,0x290d0,0x0,0x85080000402b8000,0x0,0x3651f7091e0000a25080,0x28e2a0000118,0xd2000000000000000,0xab41a7e45850df000000,0x71dc592,0x79b4,0x0,0x964000000,0xac91cc00000000,0xef2c78d0000000000000,0x3d1b3e648000000002c,0x41bf7cda600000000000,0x16a00000000000001290,0x436f8000000000000c,0x60000000000000000000,0xc3860000742b8000000d,0x437b249d000000002,0x6071400000000000000]
private def triH9Page5 : Array Nat := #[0x0,0xc464f97300000e7c9,0x425fc4154c5660,0x407f6000000000000000,0x1e69240b5213c,0x0,0x269e8ca248cc000000,0x11d4c0000000,0x644,0x0,0x1400800000000000,0x0,0x18e7800000,0x0,0x31b980001077,0x18c0963e140d200000,0x6b80d800000000000000,0x1410a610,0x3c8060000,0x0,0x400000000c47e0000000,0xd380000000000006116,0x5,0x693640000000000,0x0,0x5a02000000000,0x0,0x26bbec0daa3e2000,0x58360000,0x0,0x0,0x8a3b2385000000000000]
private def triH9Page6 : Array Nat := #[0xf4c000085c7000000002,0x4b4600005306c0,0x8ce40000000,0x9253b96600001c389,0x694e00004068ecfd40,0xc0000000000003061800,0x1d1d80000000039b3,0x0,0xe00000000245e520df00,0xf47e000051ed40000e1d,0x1356b0000000000000,0x1893721da800000,0x118000,0x0,0x128800,0x0,0x0,0xf414a006685000000000,0x1c2ac000021,0x0,0x15780003ca1d2736,0x78f9000000,0x39336000000000000000,0x1470178000000000000,0x11ba0,0xc51e000000,0x21f58000089da000,0xa42081270813f4f1e,0x94000000000000000000,0x19b,0x3ad80000000000000000,0xf]
private def triH9Page7 : Array Nat := #[0xc00000000000014dbc00,0x80d80000000000001ed5,0x1c2b4d45c00000,0xf4c580,0x2b670000000000000000,0x86580000,0x0,0x2c9fa000000000000000,0x0,0x0,0x2a1cc0000000000,0x57ff0000000000000000,0x1a6fc6cb93a66742a1,0xec0000e60e022d80f180,0x30514000197450000224,0x18b680000f4ad,0xaea600000,0xa00000000725b0000000,0x995e812,0xc5920000000000000,0x50000000000000000000,0x3420e0000502,0x3ab4580400000c0a3,0xdc000000000000000000,0x40000b550000000000cd,0x9f0880f4671823f6a582,0x1c510000000007,0x244bbc97400,0xc85320c280000000147a,0x141970000000000001,0x308e0443530000000000,0x865c0000086]
private def triH9Page8 : Array Nat := #[0x0,0x60d50,0x1a4e4000000,0x0,0x89000000000000000000,0x78,0x51e7800000001a6a2000,0x2c6b00000,0xc3a7000014bec0,0xc0000000000000000000,0x347500000037260db,0x707600000,0x41ff800000000000000,0x605e000061a780000000,0x388740001,0x30000000000000000000,0x9638000000000000588,0x0,0x50fd00000000000000,0x0,0x0,0x50a180000,0x4f255109b02154ab2200,0x7227800000000000070a,0x248c00000000,0x93e800000,0xb0d18418172b0e9c3c00,0x2c440000000006555,0x794252c8a000000000,0x0,0x0,0xc180]
private def triH9Page9 : Array Nat := #[0x0,0x1c8be0000000,0x4580000451c00000000,0x3e01bf00000000000004,0x1e8cc000000000a87623,0x0,0x2cfe60000804439020,0x1a66260c680,0x0,0x5a935680000000066ec,0xf7f5000000000c108e,0x6487c110000,0x94850000,0x0,0x140d0000000,0x0,0x0,0x26fb000000000000000,0x25216049a00000000000,0x8878d595061220e26b25,0x105880000000000008,0x80000000000000000000,0x18200000000000014b2,0x5c00000000000000001,0x2,0x0,0x1f8da,0xaccb8000000000,0xc00000000000055df400,0x3083,0x0,0x0]
private def triH9Page10 : Array Nat := #[0xa3b80000000,0x1621f20f0800000000,0x0,0x2c799420b0000000,0x38680000000000000000,0xe,0x247ca00,0xe6a1000000000000,0xbf80000000000000,0x0,0x1c984000,0xeb00000000000000000,0x18fc2a,0x0,0x0,0xbfd866983b4000010150,0x900000a40c0000000042,0x87ca12f78000384ff835,0xb1f03cb5180000000001,0xf38b36000070ae000010,0x1e2c50000521,0x808fa64722d7,0xcbe800000,0x74c659ff0000000,0x127b7000060c6c000,0x94203b2585b000000000,0xf8000000008365000049,0xd48,0x8020000000000001c987,0x7ca68000000010,0x1c67500000000000,0x0]
private def triH9Page11 : Array Nat := #[0x0,0x0,0x0,0xbf442f80000712700000,0xb8000000000000109f90,0x66b7000050f,0x0,0xf20000318b00001e3a60,0x522e40001a1,0x0,0x57fe000000000,0x0,0x0,0x1025e0000,0x0,0x60fb0000000000000000,0xcf3,0x0,0x0,0xb152000000000000,0x3a800000000000020a80,0x800000000000000000c,0xb0bc911,0x60080000000000000,0x19ad0000000000,0x0,0x1c6d4000000000000,0x1c5844049000000000,0x1c21c618a80,0x53f580000000038e6000,0x908b000000000a7e8,0x0]
private def triH9Page12 : Array Nat := #[0x0,0xdc2d0000,0x0,0x160fa00,0x8c1c68bc00000000,0x29580000000000000,0x148db0000108ac0,0x800030b5600000000000,0x1c1a000003412,0x30fc000000,0x81fb000000000000000,0x0,0x16112000000000,0x0,0x0,0x0,0x7940,0x804600000000762b800,0x97900000000000000000,0xcb20c00e00001,0x0,0x2614b0562000,0x88fd0000000000000,0x0,0x342f800,0x2cc800000001613e0000,0x308f0000008ae00006,0x469a000000000000000,0x0,0x0,0x715680,0x0]
private def triH9Page13 : Array Nat := #[0x0,0x60000063df0000000000,0x8000002960000000004b,0x2e61,0x157df00000,0x837cf0f9b8c80000000,0x106ebd0a0000,0x1a926e308800000000,0x88bfa00000000000000,0x70ab900e600000000088,0xa4e000014823c438d19e,0xa,0x1c73e848d00000000000,0xc2be0000000000000000,0x0,0x6d11540000000092c980,0x812a0977400018879c2f,0x0,0x0,0x0,0x151d2000000000000,0x14800000000000041130,0x96215715440000000072,0x873,0xb103000000000,0xe437000000,0x39f3800,0x6e00000000167dd0000,0x8000000000002bc0000b,0xa1cfb8c680001c7,0xd1140000000000000000,0xd29800000]
private def triH9Page14 : Array Nat := #[0x0,0x89b5e264000,0x1f700000000000000000,0x8be519f0a20000000014,0xc621007480002cd,0x1cda2000000003216,0x37a11ebc736000000000,0x78061000000000000083,0xf82,0x43be000000000,0x9b054c00000000000000,0x20c,0x2a0a4000000000000,0x0,0x60000000000000000000,0x1812e000000002886,0x3029c0000abdc80000,0x0,0x489ae8ed00000000,0x3492780000089ce0000,0xf3a08000000010,0x34f1200000000091e400,0x1a09862eb8000,0xb10000000000000e0228,0x312b26c14000091,0xf126724600000000,0x66707780000000000000,0x28,0x40184000000000000000,0x7217,0x10778e29f0,0x19cc4000000]
private def triH9Page15 : Array Nat := #[0x12e60000524900000000,0x3,0x8000000000000000000,0xcccb00000000069a690a,0x0,0x6456842a0000000000,0x2f2ed604494135919c00,0x0,0x0,0x0,0x28eb31c3000000000000,0x0,0xcbb3800000,0x21e460e4c00000000000,0xd499,0x4fc33600000000000000,0x478c0000000000001c3,0x0,0x0,0x4bdc0000000000,0xa053000,0xa787914000000000,0x412709000000002c7e20,0xe88dc000000000000146,0x435e1038,0x10b8,0x0,0xa197800000000000,0xb0c00000000000000000,0x38a160000415d00001c,0x0,0x24b00000000000000000]
private def triH9Page16 : Array Nat := #[0x6,0xc2e2547c81008000000,0x0,0x91800008188000000000,0x20000000000000000028,0xfc000000000c31,0x88e000009134000140f1,0xe738320ec1cfc0001c,0xb1b00000000,0x83d441cd0000,0x2c4340000000000000,0x585970654c17e00,0x492be5082000,0x0,0x0,0x3e0f200000000000,0x0,0x0,0x20aa945480000000000,0xc766000024d280000000,0x347270549000000003,0x0,0x0,0x43c00000000000000000,0xa,0x0,0x87736b4e000000000000,0x2,0x9110d000000000000000,0x38e75416,0x3d040,0x1c14f0000000000]
private def triH9Page17 : Array Nat := #[0x1405c0000d2c0000,0x30a3e00000000,0x9a000000003104800000,0x136,0x43940000000000000000,0x24800000000000000002,0xb0a29c00000000d45440,0x2077c458000000000f1d,0x2bc000001c9200000,0x12042000000003ed6a0,0x355b400,0x117f8000,0x3249c0000a01500000,0x427469694843c000000,0x318b40000000,0xf6a00000000000000000,0x95666,0x80000000000000000000,0x138acc178,0xb31f11238000000000,0x1e707000000003029600,0xe4100000000000000000,0x28000102bc000008b23,0x492100000000038b181,0x75cf40000c6c7000,0x6a04c00000000,0x0,0x80000000000000000000,0xb6800000000d0e0b16a,0x4,0xf0000000000000000000,0x64d2329800000000424]
private def triH9Page18 : Array Nat := #[0xfe400000000000000000,0x2e,0x1784000000000000000,0x10f580001c7c60000,0x1d32e00000,0x0,0x0,0x0,0x61a5881cc00008c3000,0x211d000,0x0,0x0,0x80000000000007600000,0x95b00006176,0x0,0x1c2ee00,0x0,0x31ae81502d9000000000,0x1a19600002880ff,0x0,0xb42b,0xd2f590f1c000000000,0x0,0xf0940000000078e30000,0x13754000000000,0x100ca0000000000,0x1800e00a9000,0xc84f0000000010313,0x202260,0xc00000000000061f6400,0x8dc0001e4fb30ab98ae,0x6]
private def triH9Page19 : Array Nat := #[0xf0000000000000000000,0xe33f329080000000184e,0x35600000000000014e6e,0xe000000000714679efe0,0x68efc000168350000020,0x0,0x0,0x4000000000066c000000,0x1125,0x801d50d0d1f5c,0x50000000000000000000,0x534868547c3c000009a2,0x0,0x1a74ad3c98000000000,0x0,0x318c8000,0xcc93217b00000,0x10000502d1818c000000,0xf1ee80002113f059,0x0,0x7000000000e497d0e9c0,0xd079fda,0x0,0x290b800000,0x53f7000000002823600,0x0,0x0,0x0,0x0,0x0,0xfa0000c03c4030c00000,0x93d58e]
private def triH9Page20 : Array Nat := #[0x0,0x3c0000000000000203e0,0xb00000000000000000f1,0xe38b0000000000001085,0x1b23800000001,0x169426353800000,0xd7e293f3000,0x40e00000000000000,0x0,0xb9300000015ac000000,0x92d00000000000000000,0x8400000000000020cb8,0x6d92000000000000028,0x7060000000,0x93230000382620000,0xe97f00000000346e40,0x22a80000000,0x0,0x50488888a94f00000,0x0,0xd4a8800000000000,0xa7e264102d4000000000,0x5145595624,0x61d1c000000000000000,0x127f20000,0x890000000000001666b0,0xcc666,0x877400004a0700000000,0xf0efe1057,0x184ec00000000000000,0x102d800000000000,0x0]
private def triH9Page21 : Array Nat := #[0x60fb0000000000,0x20b920000000068bd800,0x0,0xa6b22d40000000000000,0x7d345999f40000000040,0x606b5023f08b,0x6f768a44294788a80000,0x38b7200000000000020,0x380e9a99af123800,0x683b0000,0x3002c00000,0xa67800,0x80620000000000000000,0x1a4b8,0x1a55f80c980,0x59ba000000000000,0x48d8000000000000,0x4ca8000000000,0x4195800,0xf0580000,0x694d80000000000000,0x80000000000000000000,0x711b291d4642,0x1792749f03eb20500000,0xc366da4231,0x213a0000000,0x26e110e4000000000000,0x2,0x0,0x11680000000040fd4000,0x1fc8db00000000000002,0x6ae000032]
private def triH9Page22 : Array Nat := #[0x0,0x6e900000000000004463,0xe005f3cb000016aa29,0x0,0x0,0x3d80000000000000,0x491500000000000,0x48ad000000003c934000,0xe4800000000000000000,0x1800000000000000004,0x1e4a60000000,0x0,0xe48ba300000000000000,0x304d800000001a2,0xeec905e7000000000000,0x716b0,0x65d12403c0000000000,0xe021a444800000000000,0x6bbd8000306700000,0xfa0000000000000cf360,0xca1a2000000000000188,0x7a12,0xe53a5100000000000000,0x38a0c0000000092,0x725cac8ee000,0xd22d000000000,0x1a5240,0x0,0x0,0x0,0x42fa00,0x165ea00004dfec000]
private def triH9Page23 : Array Nat := #[0x9bc00000000000000000,0xac243d,0x41b43097800000000000,0x5c8b8000000000000,0x1237000000,0x0,0x1e07e00000000,0x127e0,0xfc22800000000000000,0x396dc0000000,0x2cc86,0x8e0c00000000000000,0x104be00000000000,0x365f95e800000000a49e,0x8816c,0x1e630000000002027800,0xc9e60000000000000000,0x403b80001,0x80ed000000,0x20b9400000000000,0x0,0xf4250000000000,0x0,0x2633,0x0,0x4006000000000000000,0x93c446800038d32000,0x550180000,0x80000000000000000000,0x80000000000000000781,0x591f8000000000c37,0xa1684d31493f0]
private def triH9Page24 : Array Nat := #[0x60000000000000000000,0xa47080000917,0x0,0x12ad80,0x2b0e00000000,0x0,0x4a43fc404f8000000000,0x1e89400000000187,0x0,0x3600000c4b9e69b00000,0x1c517bb,0x0,0x8fe00000000000000aac,0x0,0x281d800000000000,0x0,0x0,0x0,0x0,0xba80000,0x519b886c920e8e29a80,0x0,0x0,0x108d8000061a4c00000,0x0,0x0,0x3b000000000000000000,0x800000000000000000cc,0x84ab74bd212c8f7f,0x27aa0000500dc0000,0x0,0x0]
private def triH9Page25 : Array Nat := #[0xa15d0000,0xe4b40001a7000,0x0,0x0,0x3cd1186c1000000000,0x43178c00016959000000,0xa48f722f40001c29112a,0x2c5340000,0xaa000000000000000000,0x40000000031360000302,0x8e7328d6000000007112,0x2,0x60bf51146446a00,0x0,0xa12100000ca8e,0x0,0x0,0x0,0x26600,0x18bb0000000,0x0,0x0,0x6800020eda4538000000,0x82680000000000000c43,0x0,0x0,0x0,0x0,0x1133e000091df0,0x135ca00,0x30284000,0x78a00003b14800000000]
private def triH9Page26 : Array Nat := #[0x20,0x0,0x168120000,0xc36c0,0xa48b00000000000,0x1b98e33fbd11a0000,0x1f000000000000000000,0x680000000160de340f39,0x12450000303040000f06,0x0,0x36000000000000000000,0xc00000000b40ff9bebf1,0x1a4d6d49d212c,0x695d00000293800000,0x8f057800000001e72100,0x338980000000001c,0xed208d7b2e9000000000,0x2c0f600000000213d18,0x3cd5402160000000,0x1f625cc8000000009370,0xb,0x70344000000,0xa0f2000000000000,0x350660000000000000,0xe800000000670b000000,0xf06,0xbb925ba57d40000c7b0,0x10,0x78a00000000000,0x392d20000c1730000,0x2cf48000000000,0x0]
private def triH9Page27 : Array Nat := #[0x6357b98405140000,0xe81460aa013399dc0000,0xb121b02d44,0x0,0x0,0xf30c80001cc6400000,0xa00000000213b9805600,0x60905499,0x0,0x0,0x0,0x22b50137c00000767,0x2cec40,0x9329803000006971400,0x0,0xb700003ac6a000000000,0x8474b4,0x497b00005a1840000000,0x1,0x0,0x38c7200000000000,0xc21a,0x0,0x0,0x687800002138c000,0x58c00000000000000000,0x12,0x3908c826cc5bd000,0x0,0x315a56e4c0,0x0,0x90860000]
private def triH9Page28 : Array Nat := #[0x0,0x0,0x3a1c00000000,0x0,0x0,0x80000000000000000000,0x4960000000000000902c,0x16211a000000000c4de2,0x10e904359c6,0x82fe0000822f80000000,0xe218b06c80003,0x0,0x144a2000,0x0,0x10000000000000000000,0x7e1f082,0x0,0x1134e00000,0xc0000000004698000000,0x1a57,0x0,0x0,0x101910000000,0x1a5060000,0x24638200000000000000,0x2375b02e80000c9,0x84c880000000,0x0,0x230120000000000,0x0,0x50010000000000000,0x46000000000000000000]
private def triH9Page29 : Array Nat := #[0x14aa4000040dc00003a9,0x0,0x28f56000000000,0x0,0x0,0x0,0x756ac0,0x84800000000084a3800,0x2de00001533ca20e0000,0x1a0135,0xc0cf80000000000,0x1a23b50d500000000,0xf7000000000000051384,0x29,0x0,0x2d2ea0000,0x0,0xad1974555b4ce308f800,0x182ce0000b2e6f105,0x1623600000,0x20000000034fcb86dd00,0x90db4c4a4000188a,0x7fa,0x3a8f600000000000000,0x80000000181170000000,0x5be724f,0xba000066290000002040,0x1a51e000000000d2cdc8,0x70ee9639c000,0x0,0x558b35341c4e5000000,0x2b05a0000000]
private def triH9Page30 : Array Nat := #[0x6c9000011aac420425d6,0xa31cd2500000000008,0xc56c000000000000000,0x0,0x0,0x0,0xcb04000,0x164bb000040a5c0000,0x50de00000000000000,0x3b6b000,0x0,0x1c78800000,0x20000000000000000000,0x1e493d09e8000002e,0x16aa80000000000000,0x187e400000000000000,0x14dcf4fbe0000000,0x7244000000000022f,0x0,0x0,0x24f66426800000000,0x0,0x0,0x7820c0000000,0x36d50000000000000,0x190380,0x0,0x45240000,0x6b6200000,0x0,0x0,0xc46200000]
private def triH9Page31 : Array Nat := #[0x2c6482708000000,0x10bbf63f4000,0x2e700000000000000000,0x112b045876a28e,0x332400000000018f2000,0x0,0x61fc7c963917010270,0x7376800000000000000,0x1890e000,0x1041b00007894a4b3c,0x94000000000000000000,0x106cc0000a17d69a,0x2b100000000000000000,0x45a332800021034e4cf1,0x4a1200001e6,0xcbcc000084c700000000,0x3080001e941000025a56,0x126400000000000042,0x2e3bf6979000,0xf49f024b6c3cc0000,0xfa0dc19cc00000,0x0,0xdce000000000000,0x158000000000000b2060,0xb8013d61600000c6d9a4,0x20192397,0xc067000000000,0x1343000000,0xd91ad911600000000000,0x9056,0x50ff6d797041424370,0xa079bb4a51d5c000000]
private def triH9Page32 : Array Nat := #[0x0,0xf6888da0000000000000,0xcc500000000061,0x41191904000000000000,0x5f300000000000000000,0x749b00000000000015,0x51d6000,0x647100000000,0xed000000000000000000,0x4b6e8000286b4000031,0x24270000000000000000,0x1,0x71e1800000,0xa5718808d6664920a000,0x2122725411230,0x72000000000000000000,0x184ba0000000000001a8,0x40350000,0x0,0x24217b52ca0000000000,0x90e490c2000000000e09,0xf36169409ef5262dd,0x2400000000590bc00000,0x34a9c000000000000033,0x0,0x661d447bf665e00000,0x0,0x787880000000,0x0,0x2088200000000000000,0x60998bb200000000000,0xaab80000000000000000]
private def triH9Page33 : Array Nat := #[0x11d0000000000000d,0x8de200,0x42c280000000,0x1640000074b000000000,0x6a,0x0,0x23730000000000000,0x4142800000,0x1088300000000000,0x8ec00000000000000000,0x498980000000000006,0x1c00600,0xa54a0000000000000000,0x0,0x733f000000,0x287a8000000000000000,0xc8ce8eac000065a60000,0x428d000000000e2385,0x0,0x0,0xcc4000000009322750f8,0xa3fd18,0x20f28000390ca0000000,0x239000000000d2900000,0xe6f3000000002c8420,0x0,0x807c0001606400000000,0x15600004,0x731ae00002842588b300,0x156bc0001497,0x0,0x0]
private def triH9Page34 : Array Nat := #[0x800000000464c0000000,0x191ba0000e4a9,0x21014659c0,0x1684f000000000000000,0x2251000000000000,0x92400000000000000000,0x8d5c014e000000005c,0x31a2000000000438e000,0x385a0a287,0x421ab9e7000000,0x28bf20000a3518000000,0x188c0001d341e3ba8000,0x74adf940000000000000,0x7945b30424439688af71,0x43f100003c34b696,0x0,0x1c4f200005132c0,0x80000000000000000000,0x1471eb2fb,0xb3b08000180ba00000,0xc0cc000000000000000,0x47420000000029bc8000,0xe07f000000002,0x0,0x0,0x7730000000004c120000,0x7a4700000129b6,0x0,0x0,0x7db00000,0x0,0x286480000000]
private def triH9Page35 : Array Nat := #[0x1f883000038a00c80e,0x20a4e00000000306e40,0x0,0x79d74000040d601c1,0x3d30c00000,0x1a26a000000000000000,0x117e00000000014ae,0x43880000d21280000,0x140bf45e9000000,0x0,0x3004800000000,0xe2000000007009400000,0x20d8cf873000000002f0,0x0,0x94403840000000000000,0xd00000000000000000fb,0x423,0x149980000604c290d6,0xf0000163490000423940,0x31e,0x2ca97c3c0528c,0x2252e00000,0x0,0x1235d000000000000,0x1400b022e00000,0x1802000000000000000,0x103dc0000000,0x96b400000000,0x84900000000000000,0xc0000000000000000000,0x1692500001972,0xf6000000000000000000]
private def triH9Page36 : Array Nat := #[0x223d3000000000000033,0x20b,0x0,0x0,0x0,0xa50c000000000000,0xfc000025eb0000000000,0x4dd000000002c728c0,0x0,0x22aa502ab000000000,0xe15c00,0x0,0x3290568df,0x227320f58000000000,0x46a000000005941400,0x74bb0000,0x309a2000000000,0x0,0x25044000,0x36978281800000000,0x8e040,0x0,0x20f00000000000000000,0x2,0xe0000516bd98b8000000,0x68b4791f,0x5eec2c6c8aed3e9e5e3c,0x533b19,0x725ac00000000000,0x29bd39d8000000000000,0x4cb20000000000,0x0]
private def triH9Page37 : Array Nat := #[0x141d100000000,0x1980000000028aa631e8,0xc3188000387c7c60331,0x0,0xc3ba000000000,0x0,0x56158000128e75317800,0x0,0x0,0x20000000000000000000,0x61fe821000000002efc,0x32f131856,0x0,0x3100400000000000,0x20000000000000000000,0xa9a300000000000018,0x4663000,0x5b40000000000000000,0x10913,0x410d800000000000000,0x141d389b40000000,0x4434101ba10cc,0x48000000000000000000,0x555a80001c0ea0000196,0x142a20000,0xe4af79443b01a00000,0x0,0x1a3170000000010c1,0x3aa25e370000000000,0x3ce5c0000000000,0xa4c7800025261043e000,0x0]
private def triH9Page38 : Array Nat := #[0xa33a00000000000000,0x684e00000000000,0x0,0x8a1d1200000c5a2c1f38,0xb00005960c0000000023,0x268490f7800000000618,0x1,0x10c744962000020e3c0,0x0,0x0,0x0,0x0,0x0,0x3d20e0000000000000,0x80000000000000000000,0x1ecb47aae2fc348,0xe160000000001e82f,0x0,0x14a8c000000000000000,0x1d0fa2352b27b8000,0x0,0xd20200000406a000000,0x8ad1000000000000,0xca400000000000000000,0x16,0x80d28000000000000000,0x13bb,0x0,0x684e4000000,0x4a080000e01d80000000,0x451c9b6000052f880000,0x1ed14a2b074bef0]
private def triH9Page39 : Array Nat := #[0x15f8c0001675e000,0x8f6612b80000000169a1,0xf40000e1d600001ece72,0x3e2ef0c,0x2250,0x0,0xc0000000036fd4000000,0x290580002c67a661,0x3d80580000000000000,0x16,0x0,0x843d,0x0,0xc000000004a438000000,0x24d1,0x84ca0000000000000,0x58fe800000000000000,0xd672000,0x249560000,0x682cc00000,0x0,0x24e6a6748b3148000,0x1030400000,0x0,0x1c740000,0x0,0x6c0000643bf25e800000,0x24a540000000011c,0x4ba600000000,0xa02d800000000070c0,0xa0000340c00000000000,0x63d50a]
private def triH9Page40 : Array Nat := #[0x0,0xf44b00,0x707d400000000000,0x0,0x0,0xc11dd8cb04155834800,0x0,0x620f240000000013e18,0x71d5ac860611133,0x0,0x0,0x0,0x0,0x0,0x43749980000000045c10,0x158930000000000013e3,0x167f9000000000000,0xcb860000000000000,0x18da800000000000000,0xb3b,0xe2760000000000000,0x1254fa2c680002af700,0x0,0x1090100000000,0x6928c440000000000000,0x41e838ddc000185a9b1,0x47d800000000000,0x7187708d2,0x10b9e00000000000000,0x80000000000000000000,0x36500003cd88000060d7,0x3f00000000282d602f7c]
private def triH9Page41 : Array Nat := #[0x191ba25b016d8000006,0x13fa68940000,0x52f00000000079fd8,0x0,0x43278000000000000000,0x106c8,0xdac35e0000000020cb00,0x52,0x1d8c0001a57e00000000,0x4049800000000c0837,0x16e000000,0x0,0x1878b40cea10c40000,0x20d580,0x501e00000000000,0x28e00000000000000000,0x4,0x4b080000000000,0x0,0x60bc1c1c4a4113300000,0x781000000268000000a,0x2066000000000000,0x51c90000000005569,0x2c27e0,0x0,0x13800001689e00000000,0x2568fa68300000000000,0x2235f49e189180000021,0x8af80001e86,0x92a00000000000000000,0x1e2eb5b3080003c,0x0]
private def triH9Page42 : Array Nat := #[0x300fdc88000000000000,0xf1fb09d540000c00d9,0x295f000058a86b07a00,0xe573f245c183c000,0x1ed0cf20000000000000,0x60f5d890d799ea3a909,0x0,0x1e0e4,0xcf9e0,0x1148800,0x21c40000000000000000,0x4a00c00000000f0a9d,0x953ac800000000000000,0x21d94096d4fbd829,0x0,0x0,0x44a4e2ae8c2d90000000,0x3e4419c0000000000000,0x22930b58000000001,0x48de6456400,0x4e5a0000bcc980000000,0x1c3d00000e3dd80001,0x5def000000000032900,0x4c31a8c7400000000000,0xabc10000000000000,0x2d3140,0x31080000000000000000,0xc1a6000000000000,0x0,0x0,0x3433c000,0x38624]
private def triH9Page43 : Array Nat := #[0xc61600007050904540,0x0,0x6006000000000f0a9,0x0,0x1e8ef000014f78000000,0x0,0x98800000000000000000,0x68,0x0,0x94b6104d96cfcf280000,0x1a200000035df07ec,0x0,0x18e0a000000000000,0xb3978,0x20f6800000000910a00,0x86b00000000000000000,0x0,0x183d200007032c0,0x504e0000000000000000,0x30300000000067d50000,0x122b56,0x2000033ae0000011c400,0x4a6e0000000041ddac57,0xd334e148e,0xb8000000000000fbef00,0x35f8000000000000238,0xc3368000091e00000,0x1a09030a60000000000,0x12f9b9d1800,0x13480000000000000000,0x21f580000a50700001,0xb0ec000000000a52b00]
private def triH9Page44 : Array Nat := #[0x88f10000000000000000,0xe53bc338800000001,0xb0000000000000000000,0x18b34000000000000002,0x0,0xd40e00000000000000,0x1b988000000001866800,0x427f80000000,0x0,0x123ea000000,0x80e77e24800000000000,0x5a3a00001b477,0x0,0x1c38d00000000000,0x1c838000000000000,0x0,0x0,0xc1bb0000000000000000,0xe680000000040c080000,0x40e5e8,0x0,0x0,0x140ec000000000,0x0,0x125af000000000000,0xf70d0ce628dd416c0af4,0x6a21c00000000000058,0x383ec00000000000,0x30f8ad12400000000,0x480000000029e5400000,0x43de0000689e801,0xf33a0000]
private def triH9Page45 : Array Nat := #[0xb6000000001041a64008,0x14f980000d0,0xe3c0800000000000,0x28f800000,0xf0000000000000000000,0x425,0x44e0000030a716a10000,0x9,0x200000000615e0000000,0x2f00000000000001c08,0xc8c0001c79d823a80002,0xa516d400007850c0e309,0x1c18e430,0x0,0x53636d94940000000000,0x9805a0000411f8000142,0x2520c000000003145,0xa2000000000000000000,0x1c6a043,0x0,0xcd1089b4267000000000,0x35000000000000038,0x44020000907f000,0x272456d40000a79e0000,0xd7541628c7d4a4c848da,0xd429592b180000000101,0xe49173129d3c900c,0x3acfa0000129600000,0x0,0x0,0x0,0x5e000000000000000000]
private def triH9Page46 : Array Nat := #[0x154e000000003a5,0x0,0x0,0x10c8000000,0x0,0x0,0x128280000000000,0xf130800,0x0,0xcfc2f840088000000000,0x3cd5001,0x0,0x9edc61a00000000082ac,0x244d20000000038,0x0,0x5d000000000169020000,0x1273d00000000000008,0x3841000,0x2a82000000000000,0x60cc00000000044038,0x389008df6000000,0x516800000000,0x420740000,0x0,0x1ca54000000000000000,0x2015e1344078e0000,0x0,0x0,0x0,0x724b80000,0x0,0x17555000]
private def triH9Page47 : Array Nat := #[0x0,0x0,0x200c4000030c48000000,0xa5bc4c6635b300000000,0x1,0xe0000389c40000000000,0x77,0x9c3c800000000,0x18fc800000000195740,0x61320000000,0xd1c6a22d0000,0x0,0x22114000000,0x71540000000000000000,0x24ae20000102e184b0,0x39ed800010314000000,0x81fc800000001d80c000,0x0,0x3e8e600000000000000,0x8989000060f6c41,0x1268100000000,0x34f3e000061380,0x0,0xe82e0000000020366000,0x305db,0xc5b000000000000000,0x0,0x2a80000000000000000,0x0,0x71eb4000000,0x4f47e7a5000000000000,0x3]
private def triH9Page48 : Array Nat := #[0x1889d041e80,0x0,0xf2dd00002900d6417,0x0,0x492e200001bc48000000,0x21046e1a0000005e7,0x382640000000000000,0x109dc0000000000,0x0,0xbb188300000000000000,0x83760000000034,0x80000000000000000000,0xe244,0x21a080000000000000,0xe3880000492e4000000,0x625680000000,0x27800000000000021b5c,0x306900000e086b8,0x587fc0001a259000,0x3298f8e608a66b85d,0x0,0x800000000a13b0000000,0x3c5bd065b00002911,0x248c1c22c41990,0x4a0fa000000598c27c00,0x126ff854,0x53f7800000000,0x9a340,0x0,0x2121408a600000000,0xac000000000000000000,0xb32148854000126]
private def triH9Page49 : Array Nat := #[0x0,0xc2a7000058518,0x960c4000000000000000,0x33bfc17440000000072f,0x3cd72065a,0xf208fe8c0780001ccce0,0xd472a000000007192c44,0x144f43c6000000000242,0x95800018432000000004,0x347a800000000000093,0x5959dcdea000,0x0,0x0,0x585c0000000000000000,0x142aa0467,0x1063b0,0x0,0x0,0x0,0x62a24000000000221900,0x84a83a38000000000148,0xe0078984a334ce6da,0x0,0x1cd71011000000000000,0x0,0x724500001680b00000,0x70b0000000000000000,0x0,0x1884d000000003cac8,0x3807a0000424c000000,0x44c20000000,0x6b600000000]
private def triH9Page50 : Array Nat := #[0x0,0x6d030000000,0x728a00000000,0x1b3300000000000000,0x0,0x0,0x68e2842680000,0xd4000000000000000000,0x110,0xa4440001a23100000000,0x720dbb036000000000,0x7104c0000000000,0x0,0x638b30fdc0000,0xf8000000000000000000,0xc00b8cc,0x0,0x0,0xf3713a0c9d20a00,0x0,0x87c0c21600000,0xb42100,0xf38c8000000000000000,0x91e118d7c00000000,0x0,0x69500000000000,0x2c65a000004a28000,0x30bccd08e000000000,0x28968000000,0x0,0xc081800000000,0x84000000000000000000]
private def triH9Page51 : Array Nat := #[0x80000000000007444e84,0x2a942ca,0x84000000000000000000,0x81d283fa800000000a2,0x8762000000003c33c000,0x1,0x0,0x2846000,0x83100000000000000000,0x920000c1040000000002,0x40000000000004e5ea09,0x11bc00000000448cc17d,0x326340000000000001,0x535b118800000000000,0x3664c000,0x0,0x56417f634200c188ca40,0x1e7100000017,0x399,0x6b9380000000120540,0x0,0x10fc0000904000000000,0x185c8,0x300002c3800000000000,0x34d220000814,0x7c700000000000000000,0xe,0x3a13a000000000000000,0x2c21cc33b63a10000,0x0,0x52ff6db4c0000a93500,0x3370000606fc90c6000]
private def triH9Page52 : Array Nat := #[0x48629ce8b,0x3c51600006082982740,0xe7aee028000,0x104b4d0d262920000,0xe30000017e1e6a6c7fb0,0xb659fe24080000000086,0x2b32,0xc4b000005985c,0x0,0x723e3c195a12b000,0x3a2b000000000,0xa8000000000000000000,0x40001b73e0000503978b,0xa0b952f66943,0x0,0x647a000004f8a000000,0x0,0x7820000c191800000000,0xf0e980002c,0x0,0x8f4200000000,0x614a00000000000000,0x736661888000000,0xd1320000000060980000,0x915b80002,0x0,0x195de410ae375000,0xea9e0000,0x0,0xc8e400000000251b800,0x0,0x387f00000000000000]
private def triH9Page53 : Array Nat := #[0xa2a9a15140000437800,0x199534b18000,0x0,0x9c0000874d0000000000,0x29e,0x0,0x481c8000000000,0x0,0xc305a21580000000,0x201e00000,0x1015800000000000000,0x0,0x0,0x0,0x0,0xcce800000000d4088000,0x2,0x434646a3780000000000,0xe385000024f5e409,0x0,0x3a1740,0x41b70000000000000000,0xb9080000000000000000,0x6f0000000000000252d1,0x29710000000,0x86fe000010f200000000,0x24c000000001bf200001,0x94025b50c0000000006a,0x334b800000000634584a,0x2cfce0000,0xf80000503b0000000000,0xef0f5a3ce00005a55df2]
private def triH9Page54 : Array Nat := #[0x5527,0x1c1f2000000000,0x0,0x44c4393a80000000,0x0,0x74000000000000000000,0x1030a0000796,0x402000000001e7ff0000,0x5,0x60000236000000000000,0x52980000f20c80001809,0x2,0x0,0x84630000000000000000,0x0,0x101d5e3dc80002d1220,0x0,0x18a98000000000000,0x69000000001a8a100000,0x7e1108000111aaf5a514,0x48c,0xb7ee2e1e125800000000,0xa40000403e0000000000,0x49c,0x3ff25734000000000000,0x417106bb3,0xe0000cb593d7e8438400,0x3c9a,0x0,0x284260000000000,0x44060000000000000000,0x17c00000000251100000]
private def triH9Page55 : Array Nat := #[0x64000000002089400014,0x4651000000003c3,0x478d0918000,0x90df0,0x0,0xa09a8000382b6000,0xa2a80000000010b70,0xf17ab301186f00,0x9581858e0000fbc5000,0x178000348bb28f30000,0x87000000000000146359,0x65,0xa1760000488f0000,0x0,0x40000000014391d20780,0x1434de2b,0x0,0x7407000000,0x6897d79020000607c182,0x10884d241915e,0xad000000000000000000,0x92,0x0,0x31c380000,0xf4d2000000,0xa5120000000,0x7a00000000000000000,0x8ad80000b,0x6258e0f980000000000,0x837c00000000,0x2fae0000000000000,0xcd060000000000]
private def triH9Page56 : Array Nat := #[0xb142f97a3498a0000000,0x14b51116000000000,0xa89800000000000000,0x424e000000000000000,0x0,0x0,0x0,0x80e00000000,0xcf6d74a00005c1180000,0x5c000000000000000030,0xf5dc000011e,0xe80000610b0000,0x217a48740000000000,0x23f700000000000,0x0,0x3cfa40000700080000,0x21f4400000000a39400,0x495c0000000,0xd9a8e907e8d0e0000,0x29e8000068e00,0x80000000000000000000,0x1816100001540,0xd7800000000000000000,0x300000000000000000c1,0x7114000008980229,0x8800000000000000000,0xa68c3749700000000031,0x106,0x1038000090a200000000,0x6,0x6b9e00000000000,0xc2c40000000000000000]
private def triH9Page57 : Array Nat := #[0x3,0x11735000000,0xf1ce8000000000000000,0x80db8000149f00000,0x55e2d19c8000000000,0x0,0x0,0x0,0x0,0x261cb080a000,0x1a783000000002473c,0x92ce9e00000000000000,0x8e3b80c4d195d05,0x4eca61400000,0x55000011e138c57436e0,0x20000000079c7c000142,0x146e,0x5c40000b92f000020b8c,0xa68000054ae16,0x0,0x4a800000000000000000,0x8299217808e4e2,0x81d18000000,0x1cce4f0a000000000000,0x723dc0000000000006,0x5a6480000000000,0x493f80000000,0x0,0x28bf80,0x0,0x34db600000000,0xd37e0]
private def triH9Page58 : Array Nat := #[0x0,0x0,0xac400000000000000000,0x29,0x70fe00000e904000,0x40415c44000000000,0x4aa20000000000,0x0,0x0,0x8c000000000000000000,0x780a0000000005c,0x110d80000000,0x7e5e40000,0x20190a94a0000315080,0xa4c0000,0x0,0x0,0x14075000000000000000,0xc47d09b0c000,0x6d000000000000000000,0x38,0x6a26b864a6588000,0x5200000000000,0x0,0x0,0x825c0000000040638000,0xc838c840000000000002,0xf0000397180001898581,0xe063b377ba3ca83b7c8b,0x81684730000000000001,0x1979b0000593328,0x40a04000000000000000]
private def triH9Page59 : Array Nat := #[0xf34e,0xb8110,0x16843e40400000000000,0x0,0x42f5000052488,0x3c058782c106d80,0xa19b0000000004703000,0x0,0x0,0x340d8000000,0x0,0x0,0x1c700000000000,0x306d40000000,0xc4640000000000000,0x591380,0x2b30a00000000000,0x60045102000000000,0x25000000,0x7972087c400,0x41d7c000,0x0,0x11b5800000000647680,0x5043c4d640000000,0x898e0000,0x0,0x0,0x0,0xf60000186c6000000000,0x80,0x0,0x71e8800000000]
private def triH9Page60 : Array Nat := #[0x1425400000000000000,0x430c0000000,0x9980000098200000000,0xd12d00000000000004,0x0,0x20850000,0x0,0x794e4000142db000000,0xc2b7f84624d3a0000000,0x792000040227107d4600,0xd036a0da400010,0x0,0x4c800000000,0x43d00000,0xc0e3800000001062a00,0x79310000000000000000,0x7117617d80003c63c,0x1c708243fc139712300,0x1e8e4838d000,0x1b380000000000000000,0xb000000000000000008,0x26,0x195ad948ee9d44000,0xd33f80000,0xe8000000000000000000,0x38ad435,0x0,0x0,0x189290000590b400,0x28602000051cc81f5,0x4d00000522e000000000,0xc0]
private def triH9Page61 : Array Nat := #[0xa597000001c440000000,0xb1de800000001,0x140000000099f7800000,0x1dfb4000000000000711,0x0,0xea000000000000024c60,0x86,0x0,0xd7dc000000000,0x1a6400000000000,0x30ded0125000,0xac37bf0fb7c887124b,0xd42900001084c2,0x0,0x30bbc000000000000,0x411a00000,0xb374800000000000000,0x0,0x5297800000000,0x0,0x1c8a50000000,0x38b9598000000000000,0x124d5a,0x4c2a80000000000,0x0,0xc636000000000,0x0,0x73aa0000000000000000,0x8ca92aa7861c6dfa0000,0xa770a43d80002ed312,0x2d0eae07000000000000,0x0]
private def triH9Page62 : Array Nat := #[0x6c51a3c0000000000000,0x10,0x1c994000,0x0,0x0,0x3818a0000a0d7000,0x5eb888f107340f00000,0xf5000000000000000009,0x98834000000000000100,0x400cc162dc2e,0x612f6e0000000000000,0x3e,0xc3780000332000000000,0x78733b2980000,0xa4000000004904800000,0x1a6050d,0x1ea40001e4e200005935,0x3b00000000124a5b160c,0x2ca86000024,0xd46280001cd74000,0x0,0x68000000000000000000,0x29e,0x0,0x4d3e00000,0x0,0x2289000000000000,0x1a4832a0000000000000,0x1c9000000000058,0x285d40000000,0x9150000204640001219c,0x8]
private def triH9Page63 : Array Nat := #[0x0,0x83a200000000,0x1829800000,0x0,0x11c00000000,0x0,0x287fc00000000000000,0x0,0xc3da,0x3149706a000000,0xa11700000000000,0x51a299330000505b8000,0x0,0x6827000000,0x0,0x2476e0000,0x161800004a5c0,0xc467f891400,0x0,0xd24087e300000,0x0,0x0,0x24772,0x111b40000e1d7199640,0x482f80001276ba254800,0x0,0x0,0xe0000000000000858c00,0x328d8000190e,0x0,0x0,0x205040000000]
private def triH9Page64 : Array Nat := #[0x9c0000483f686c20000,0x1e,0x1061c000000000000000,0x10ad0000,0x4061000000000d36a8,0x2cce800028e87e22200,0x60b3000000000000,0xd302800000000,0x0,0xfbd5000,0x1ec20218000060ff0000,0x930980000000000008,0x83a800000000000,0x207f4000,0xea81012e29e028880000,0x38,0x0,0x3cd84ce8000341ce0000,0x1b0a98,0x8aeb8000000,0x0,0x9b81ef40000000000000,0x20000000000001e0a530,0xc49a794300000e57,0x82980000,0x38a2a00000000000000,0x80000000000000000000,0x4bfe0000e113,0x0,0x1e048e1f9000014dfe00,0x679900003822803f,0x0]
private def triH9Page65 : Array Nat := #[0x252040000000000,0x0,0xd0511225400000000,0x87e84cb204800030bb80,0xcfe0000034848000351,0x6251862ce61a00000000,0xd680d1c0000000000002,0x4961000000000e1,0x0,0xd273000000000,0x1c0a400000000000000,0x107ba0000000,0x1c9930000,0x0,0x61b0000000001c2e600,0x1517c000,0x8ed80000000000000,0x212534a1e0000000000,0x0,0x3960000000000000e462,0x2ad77e,0x183ad257d53b550b2800,0x3c5388782c3dc0000,0x2291a000000000,0x50000000000000000000,0x2630a40000000001a4b,0xb63e44ab2c0800000001,0x3d24285890000000018,0x28c95e8d03466800,0x0,0x51878000163070,0x0]
private def triH9Page66 : Array Nat := #[0x27f8f40700000000,0xf449185bc,0x3a9eb000000000c32f80,0x68fbc000000001af,0x624c400018666,0x3200000000619f0510a0,0x3e23cc3,0x265ac989c59600000000,0x6989c0001e1a6a46a0,0xd0000000000000000000,0x56,0x227d9251b05600000,0x50de80,0x18c6981010000000,0x1c80000000000000000,0x60c60c54b81481,0x14327000000000000000,0xe30f80000000,0x1373f000000000,0x0,0xe5d400017846000,0x72a0000000000000e5a7,0x10,0xf2258000000,0x80a641dc291c0000398e,0x20b4c0000000000007,0xb345000000000867800,0x22530000000028d66000,0x1,0x40000000000000000000,0x85460000734a626,0x3926c000000000000]
private def triH9Page67 : Array Nat := #[0x70000000000000217a0,0xa0000c21100003901a37,0x8d04000000000000006a,0x2ce000000002,0x0,0x1821c00000000000,0x0,0x0,0x0,0x82440000748900000000,0x6,0x1dbba00001c540000000,0x9124000000000c66,0x17991099180000cecc,0x0,0x69ea0000000000c48000,0x291a600000000,0x0,0x14725000000000000000,0xa4c3429f01954000,0x23e680000,0x0,0x0,0x10b2c00000000,0x60a4000000,0xbb8000000,0x819c0001206a00000000,0x4,0x80000000014680000000,0x140f,0xcba00000000000000000,0x332880000437f00002c]
private def triH9Page68 : Array Nat := #[0x908e000,0x47da51b4a03214a0000,0xc4537a2ae48cb07e9d,0x12418000040092f25200,0xb68d000008e1c000,0x1e0cf000020a74,0x1e36b000000,0x18f9c0000000,0x0,0x98000000006828000000,0x109d20000d17400002c0,0x0,0xe100000000166f400000,0xb04588000000000000a2,0x23b59c88490517a,0x3851c0000,0x102290000000000,0x31034000059140000000,0x0,0x1697a0,0x6019706c44bca00,0x1d776000000000000,0x12000000000000000000,0x1777000009,0x81248000000000000000,0x9a2e2d200002d27a0000,0x927c8000000015,0xa0000000,0x5fb54410000,0xbee1d3186a307b100000,0x492f08ec8000011,0x91ec800000000000]
private def triH9Page69 : Array Nat := #[0x0,0x0,0x2e490000000000000000,0x71110000,0x0,0x1c72c000000000000000,0x8ed0000,0x303d20000000000000,0xe2a0de44dc0000000000,0xf41,0x0,0x3c6720f1d4c959400000,0x80000000000000000009,0x5144000000000000094e,0x298dc27c6000000003,0x66460d8b7190d8000000,0xe6ce000000000000184f,0x1,0x0,0x2e8c200000000000,0x0,0x5a580000000000,0x1a5a1000000000000000,0x0,0xe800001816000000000,0x39,0x0,0x0,0x29c4800000,0x39256000000000000000,0x14328000000000000,0x8800000000000000000]
private def triH9Page70 : Array Nat := #[0x1581e71,0x0,0x0,0x7459000000,0x0,0x44780000000000000000,0x2000005a7c00000000b,0x4162000000001f8,0xadc0000000000000000,0x4c0ee01c035480002,0x1c6700]
def triH9 : Array (Array Nat) := #[triH9Page0,triH9Page1,triH9Page2,triH9Page3,triH9Page4,triH9Page5,triH9Page6,triH9Page7,triH9Page8,triH9Page9,triH9Page10,triH9Page11,triH9Page12,triH9Page13,triH9Page14,triH9Page15,triH9Page16,triH9Page17,triH9Page18,triH9Page19,triH9Page20,triH9Page21,triH9Page22,triH9Page23,triH9Page24,triH9Page25,triH9Page26,triH9Page27,triH9Page28,triH9Page29,triH9Page30,triH9Page31,triH9Page32,triH9Page33,triH9Page34,triH9Page35,triH9Page36,triH9Page37,triH9Page38,triH9Page39,triH9Page40,triH9Page41,triH9Page42,triH9Page43,triH9Page44,triH9Page45,triH9Page46,triH9Page47,triH9Page48,triH9Page49,triH9Page50,triH9Page51,triH9Page52,triH9Page53,triH9Page54,triH9Page55,triH9Page56,triH9Page57,triH9Page58,triH9Page59,triH9Page60,triH9Page61,triH9Page62,triH9Page63,triH9Page64,triH9Page65,triH9Page66,triH9Page67,triH9Page68,triH9Page69,triH9Page70]
private def triD10Page0 : Array Nat := #[0xaf59010,0xaf99010,0x9f19531,0x9fd9531,0xfe44010,0xbf58810,0xbf98410,0xbf98810,0xbf98c10,0xbf18c21,0xfd48421,0xbf58021,0xfd88421,0xbf98421,0xbf98c21,0xbf58430,0xbf98430,0xbf98c30,0xf74c431,0xbf58031,0xbf58831,0xbf98831,0xbf98c31,0xf7cc431,0xbf58440,0xbf58840,0xbf98440,0xbf98840,0xbf98c40,0xef50441,0xbf58041,0xbf58841]
private def triD10Page1 : Array Nat := #[0xbf98841,0xbf98c41,0xbf58043,0xbf58443,0xbf58843,0xbf98443,0xbf98843,0xdf54451,0xbf58051,0xbf58851,0xdf94c51,0xbf98851,0xbf98c51,0xbf58054,0xbf58454,0xbf98454,0xbf98c54,0xbf18910,0xbf18d10,0xbf58910,0xbf98910,0xbf98d10,0xfec4110,0xbfd8910,0xbf18d21,0xfb88521,0xbf98d21,0xbfd8121,0xbf18530,0xbfd8530,0xbf18931,0xbfd8131]
private def triD10Page2 : Array Nat := #[0xbfd8931,0xbf18540,0xbf18940,0xbf18d40,0xefd0540,0xbfd8540,0xbfd8940,0xbf18941,0xbf18d41,0xbfd8141,0xbfd8941,0xbf18543,0xbf18943,0xbfd8143,0xbfd8543,0xbfd8943,0xbf18951,0xbf18d51,0xbfd8151,0xbfd8951,0xbf18554,0xbf18d54,0xbfd8154,0xbfd8554,0xbf58610,0xbf58a10,0xbf98a10,0xbf98e10,0xfec4210,0xbf18e21,0xbf58221,0xbf58a21]
private def triD10Page3 : Array Nat := #[0xbf98621,0xbf98e21,0xfdc8621,0xbf58630,0xbf98630,0xbf58231,0xbf58a31,0xbf98631,0xbf98a31,0xf7cc631,0xbf58640,0xbf58a40,0xbf98640,0xbf98a40,0xbf98e40,0xbf58241,0xbf58a41,0xbf98a41,0xbf98e41,0xefd0641,0xbf58243,0xbf58643,0xbf58a43,0xbf98643,0xbf98a43,0xdf14e51,0xbf58251,0xbf58a51,0xbf98a51,0xbf98e51,0xdfd4651,0xbf58254]
private def triD10Page4 : Array Nat := #[0xbf58654,0xbf58a54,0xbf98654,0xbf98a54,0xbf98e54,0xbf18b10,0xbf18f10,0xbf58b10,0xbf98b10,0xbf98f10,0xbf58730,0xbf98730,0xbf58331,0xbf58b31,0xbf98b31,0xef50740,0xbf58740,0xbf58b40,0xbf98740,0xbf98b40,0xbf98f40,0xbf58341,0xbf58b41,0xbf98b41,0xbf98f41,0xbf58343,0xbf58743,0xbf58b43,0xbf98743,0xbf98b43,0xbf58351,0xbf58b51]
private def triD10Page5 : Array Nat := #[0xbf98b51,0xbf98f51,0xff0c810,0xff10810,0xff10c10,0xff14810,0xff14c10,0xff15010,0xff48410,0xff4c410,0xff4c810,0xff50410,0xff50810,0xff50c10,0xff54410,0xff54810,0xff54c10,0xff55010,0xff8c810,0xff90810,0xff90c10,0xff94810,0xff94c10,0xff95010,0xffc8410,0xffcc410,0xffcc810,0xffd0410,0xffd0810,0xffd0c10,0xffd4410,0xffd4810]
private def triD10Page6 : Array Nat := #[0xffd4c10,0xffd5010,0xff10c21,0xff15021,0xff48421,0xff4c421,0xff50421,0xff50c21,0xff54421,0xff55021,0xff58021,0xff58c21,0xff59021,0xff90c21,0xff95021,0xff98021,0xff98c21,0xff99021,0xffcc421,0xffd0421,0xffd0c21,0xffd4421,0xff08430,0xff0c430,0xff10430,0xff10c30,0xff14430,0xff15030,0xff48430,0xff50430,0xff54430,0xff55030]
private def triD10Page7 : Array Nat := #[0xff88430,0xff90430,0xff90c30,0xff94430,0xff95030,0xffcc430,0xffd0430,0xffd4430,0xff0c831,0xff10831,0xff10c31,0xff14831,0xff14c31,0xff15031,0xff50431,0xff50831,0xff54431,0xff54831,0xff55031,0xff58031,0xff58831,0xff59031,0xff59431,0xff90831,0xff90c31,0xff94831,0xff94c31,0xff95031,0xff98031,0xff98831,0xff99031,0xff99431]
private def triD10Page8 : Array Nat := #[0xffcc431,0xffcc831,0xffd0431,0xffd0831,0xffd4431,0xffd4831,0xffd5031,0xff08440,0xff0c440,0xff0c840,0xff48440,0xff4c440,0xff4c840,0xff54440,0xff54840,0xff54c40,0xff88440,0xff8c440,0xff8c840,0xff94440,0xff94840,0xff94c40,0xffc8440,0xffcc440,0xffcc840,0xff54441,0xff54841,0xff54c41,0xff94841,0xff94c41,0xff94c43,0xff50851]
private def triD10Page9 : Array Nat := #[0xff50c51,0xff90851,0xff90c51,0xff08510,0xff0c510,0xff0c910,0xff10510,0xff10910,0xff10d10,0xff14510,0xff14910,0xff14d10,0xff15110,0xff18910,0xff18d10,0xff19110,0xff19510,0xff48110,0xff4c110,0xff4c910,0xff50110,0xff50910,0xff50d10,0xff54110,0xff54910,0xff54d10,0xff55110,0xff88510,0xff8c510,0xff8c910,0xff90510,0xff90910]
private def triD10Page10 : Array Nat := #[0xff90d10,0xff94510,0xff94910,0xff94d10,0xff95110,0xffc4110,0xffc8110,0xffcc110,0xffcc910,0xffd0110,0xffd0910,0xffd0d10,0xffd4110,0xffd4910,0xffd4d10,0xffd5110,0xffd8910,0xffd8d10,0xffd9110,0xffd9510,0xff0c521,0xff10521,0xff10d21,0xff14521,0xff15121,0xff18121,0xff18d21,0xff19121,0xff50d21,0xff55121,0xff8c521,0xff90521]
private def triD10Page11 : Array Nat := #[0xff90d21,0xff94521,0xff95121,0xffd0d21,0xffd8121,0xffd8d21,0xffd9121,0xff08530,0xff10530,0xff14530,0xff15130,0xff48530,0xff50130,0xff50530,0xff54530,0xff55130,0xff88530,0xff90530,0xff94530,0xff95130,0xffd0130,0xffd0530,0xffd4530,0xff10531,0xff10931,0xff14531,0xff14931,0xff15131,0xff50931,0xff54931,0xff55131,0xff90531]
private def triD10Page12 : Array Nat := #[0xff90931,0xff94531,0xff94931,0xff95131,0xffd0931,0xffd4931,0xffd5131,0xff08540,0xff0c540,0xff0c940,0xff14540,0xff14940,0xff14d40,0xff48540,0xff4c540,0xff4c940,0xff88540,0xff8c540,0xff8c940,0xffc8540,0xffcc540,0xffcc940,0xffd4140,0xffd4540,0xffd4940,0xffd4d40,0xff14541,0xff14d41,0xffd4941,0xffd4d41,0xff10d51,0xffd0951]
private def triD10Page13 : Array Nat := #[0xffd0d51,0xff08610,0xff0c610,0xff0ca10,0xff10610,0xff10a10,0xff10e10,0xff14610,0xff14a10,0xff14e10,0xff15210,0xff4ca10,0xff50a10,0xff50e10,0xff54a10,0xff54e10,0xff55210,0xff88610,0xff8c610,0xff8ca10,0xff90610,0xff90a10,0xff90e10,0xff94610,0xff94a10,0xff94e10,0xff95210,0xffcca10,0xffd0a10,0xffd0e10,0xffd4a10,0xffd4e10]
private def triD10Page14 : Array Nat := #[0xffd5210,0xff0ca21,0xff10a21,0xff10e21,0xff14a21,0xff14e21,0xff15221,0xff4c621,0xff50621,0xff50e21,0xff54621,0xff54e21,0xff55221,0xff58221,0xff58e21,0xff59221,0xff59621,0xff8ca21,0xff90a21,0xff90e21,0xff94a21,0xff94e21,0xff95221,0xff98221,0xff98e21,0xff99221,0xff99621,0xffc8621,0xffcc621,0xffd0621,0xffd0e21,0xffd4621]
private def triD10Page15 : Array Nat := #[0xffd4e21,0xffd5221,0xff08630,0xff10630,0xff14630,0xff15230,0xff48630,0xff50630,0xff54630,0xff55230,0xff88630,0xff90630,0xff94630,0xff95230,0xffd0630,0xffd4630,0xff10a31,0xff14a31,0xff15231,0xff50631,0xff50a31,0xff54631,0xff54a31,0xff55231,0xff90a31,0xff94a31,0xff95231,0xffd0631,0xffd0a31,0xffd4631,0xffd4a31,0xffd5231]
private def triD10Page16 : Array Nat := #[0xff08640,0xff0c640,0xff0ca40,0xff14640,0xff14a40,0xff14e40,0xff48640,0xff4c640,0xff4ca40,0xff88640,0xff8c640,0xff8ca40,0xffc8640,0xffcc640,0xffcca40,0xffd4640,0xffd4a40,0xffd4e40,0xff14e41,0xffd4641,0xffd4a41,0xffd4e41,0xff10e51,0xffd0a51,0xffd0e51,0xff0cb10,0xff10b10,0xff10f10,0xff14b10,0xff14f10,0xff15310,0xff48710]
private def triD10Page17 : Array Nat := #[0xff4c310,0xff4c710,0xff4cb10,0xff50310,0xff50710,0xff50b10,0xff50f10,0xff54310,0xff54710,0xff54b10,0xff54f10,0xff55310,0xff58b10,0xff58f10,0xff59310,0xff59710,0xff8cb10,0xff90b10,0xff90f10,0xff94b10,0xff94f10,0xff95310,0xff98b10,0xff98f10,0xff99310,0xff99710,0xffc8310,0xffc8710,0xffcc310,0xffcc710,0xffccb10,0xffd0310]
private def triD10Page18 : Array Nat := #[0xffd0710,0xffd0b10,0xffd0f10,0xffd4310,0xffd4710,0xffd4b10,0xffd4f10,0xffd5310,0xff08730,0xff0c730,0xff10730,0xff10f30,0xff14730,0xff15330,0xff18730,0xff19330,0xff48730,0xff50330,0xff50730,0xff54730,0xff55330,0xff58730,0xff59330,0xff88730,0xff90730,0xff90f30,0xff94730,0xff95330,0xff98730,0xff99330,0xffcc730,0xffd0330]
private def triD10Page19 : Array Nat := #[0xffd0730,0xffd4730,0xffd8730,0xffd9330,0xff10731,0xff10b31,0xff10f31,0xff14731,0xff14b31,0xff14f31,0xff15331,0xff50b31,0xff54b31,0xff55331,0xff58331,0xff58b31,0xff59331,0xff59731,0xff90731,0xff90b31,0xff90f31,0xff94731,0xff94b31,0xff94f31,0xff95331,0xff98331,0xff98b31,0xff99331,0xff99731,0xffccb31,0xffd0b31,0xffd4b31]
private def triD10Page20 : Array Nat := #[0xffd5331,0xff08740,0xff0c740,0xff0cb40,0xff48740,0xff4c740,0xff4cb40,0xff54740,0xff54b40,0xff54f40,0xff88740,0xff8c740,0xff8cb40,0xff94740,0xff94b40,0xff94f40,0xffc8740,0xffcc740,0xffccb40,0xff54f41,0xff94741,0xff94f41,0xff50f51,0xff90f51,0x1f01c020104,0xa01c020044,0xa020030004,0x1f020030144,0x68130440e0082b0207,(natLimbs [0x1d070120180,0x5010030040001c02024c]),(natLimbs [0x2b04c110240,0x60140400c010000201cc]),(natLimbs [0x2803c0d0200,0x5010030040000807018c])]
private def triD10Page21 : Array Nat := #[(natLimbs [0x2c0901c0,0x6014040040000c020acb]),(natLimbs [0x400c02c0,0x5011030080100007018b]),0xbc1c03c0c0a0090187,(natLimbs [0x190140,0x400c020040001d02018a]),(natLimbs [0x701,0x3c0c000070a02f0189]),(natLimbs [0xbc1c04c050100,0x300801000100ac0901cd]),(natLimbs [0xb0180,0x5010020040000c070a0a]),(natLimbs [0x1b0680e0240,0x6014040040000a03020c]),(natLimbs [0x4c110240,0x6014040040080c0201cb]),(natLimbs [0x2c090200,0x701805010020040000cb]),0x4c110400e00c2c01c7,(natLimbs [0x64090180,0x501102004000200780cb]),(natLimbs [0xbc1d070120180,0x5010020040001e03024d]),(natLimbs [0xf0340c0200,0x5010020040080c07018c]),(natLimbs [0x2c0380b0240,0x6014040080100003020c]),(natLimbs [0x2,0xc0440e02c000400801c8]),0x90180500c020040a0208,(natLimbs [0x1c0480,0x801c0500c020040a024a]),(natLimbs [0x2b0440,0x90180500c020040a01ca]),(natLimbs [0xa00,0x801c0500c020040a0189]),(natLimbs [0xb0240,0x801c060141702802004a]),0xa07c2c0ac0401c6,(natLimbs [0x190240,0x6014034080202807004a]),(natLimbs [0x70060140,0x30080e01c2f0040a024b]),(natLimbs [0xa00,0x8014030080a01c010189]),(natLimbs [0x68090180,0x50080700c0b02a040acb]),(natLimbs [0x190240801c0,0x6015020100a00817004c]),(natLimbs [0x2c0240,0x6014040080a80c01020a]),(natLimbs [0x2f070120200,0x70140400a030040a024c]),(natLimbs [0x44100240,0x60140400a030040a01cb]),(natLimbs [0x200,0x7014040080a80c010189]),0xa07c2c0ac1201c6]
private def triD10Page22 : Array Nat := #[(natLimbs [0x190240,0x6010034080202807000a]),(natLimbs [0xbc0,0x6010030080a01c000249]),0x7c0a020030ac050007,(natLimbs [0x280300,0x801003008070000a018a]),(natLimbs [0xb0240,0x60100200c07028000aca]),(natLimbs [0x640,0x902007018034080007c9]),(natLimbs [0x2,0xc0240600c02004000208]),(natLimbs [0x2,0xb0240600c020040001c8]),(natLimbs [0x2c0,0x902007019030080007c9]),(natLimbs [0xa00f0340c01c0,0x5010030040002202018d]),(natLimbs [0x2c090180,0x5011030040001c08808b]),(natLimbs [0x701a0640,0x5010038080100009020b]),(natLimbs [0x68050100,0x3004008081901828020b]),(natLimbs [0xe02c090180,0x5011030040006602020c]),(natLimbs [0x2,0xb04c1103800068070208]),(natLimbs [0x1d070120180,0x5010030040080808024c]),(natLimbs [0xb0140,0x440c020040000c09020a]),(natLimbs [0x701,0xa04c10000070b02b0209]),(natLimbs [0xb0140,0x440c02004000b009020a]),(natLimbs [0x190140,0x400c0100008008090b0a]),(natLimbs [0x13044100240,0x6014040040000e0201cc]),(natLimbs [0x6c0e0240,0x6014040040000e02020b]),(natLimbs [0xf0340c01c0,0x5010030080100008018c]),(natLimbs [0x64090200,0x60140400400008030b0b]),(natLimbs [0x2f074120180,0x5010020040002003024c]),(natLimbs [0xac110240,0x600c01002020101f01cb]),(natLimbs [0x280200,0x700c010001f80804018a]),(natLimbs [0x240801c0,0x60001702c0107e02010b]),0x7c0a01c020b0040047,(natLimbs [0x240,0x600c010001f808040209]),(natLimbs [0x70120200,0x700c01002028041f024b]),(natLimbs [0xa00,0x700c020001f020040189])]
private def triD10Page23 : Array Nat := #[(natLimbs [0xb0240,0x640c020000307c08010a]),(natLimbs [0x190240,0x600c000080807c040b0a]),(natLimbs [0xbc1c0480,0x600c02000088041f024b]),(natLimbs [0x110400,0x901802000038041f01ca]),0x801c020001f00c040188,(natLimbs [0x190240,0x801c064080007c03010a]),(natLimbs [0xb00,0x9018020001f00c040209]),(natLimbs [0x2f0480,0x801c02000038041f024a]),(natLimbs [0x280300,0x700c02006000201f018a]),(natLimbs [0xb0240,0x640c020040307c08014a]),(natLimbs [0x190240,0x600c010080807c050b0a]),(natLimbs [0x600c0,0x2004110202f07c05024a]),(natLimbs [0x2,0xb0240600c020140401c8]),(natLimbs [0x2c0,0x90200701903008040289]),(natLimbs [0x640,0x90200701803408040289]),(natLimbs [0x2,0xc0240600c02014040208]),(natLimbs [0x1a0640e0240,0x60140400c0100002020c]),(natLimbs [0x1d070120180,0x5010030040002002024c]),(natLimbs [0x2803c0d01c0,0x5010030040000808018c]),(natLimbs [0x2c090180,0x5010030040002103008b]),0x4c110382b0083201c7,(natLimbs [0x400b0140,0x440c02004000242f01cb]),(natLimbs [0x190140,0x400c0100009008070bca]),(natLimbs [0x2c0701b0680,0x5010030080100008024c]),(natLimbs [0x280400f0300,0x501003008010000601cc]),(natLimbs [0xb0140,0x4008010000700c090aca]),(natLimbs [0x2,0xf0700c0a023084090188]),(natLimbs [0x6c0e0240,0x60140400c0100002020b]),(natLimbs [0x4c110240,0x60140400c010000201cb]),(natLimbs [0x64090180,0x5010020040001d0200cb]),(natLimbs [0x2f074120180,0x5010020040001c03024c]),(natLimbs [0x110400b0240,0x601404008010000301cc])]
private def triD10Page24 : Array Nat := #[(natLimbs [0xf0340c0200,0x5010030080100007018c]),0x4c110382c0203601c7,0x9018030001f008040208,(natLimbs [0x1c0480,0x801c03000028041f024a]),(natLimbs [0x2b0440,0x901803000028041f01ca]),(natLimbs [0xa00,0x801c030001f008040189]),(natLimbs [0xb0240,0x801c0640c0007c02010a]),(natLimbs [0x190240,0x600d020000207c07010a]),(natLimbs [0x2f0700,0x600c02000078041f024a]),(natLimbs [0x800c0,0x20000e01c2807c04018a]),(natLimbs [0xb0240,0x60080000c0707c040aca]),0xa07c2c0ac0d01c6,(natLimbs [0x240801c0,0x6000190500107e03010b]),(natLimbs [0x2c0240,0x6008010001f80c04020a]),(natLimbs [0xbc120200,0x700801002030101f024b]),(natLimbs [0x44100240,0x600801002038041f01cb]),(natLimbs [0x200,0x7008010001f80c040189]),0x7c0a020030ac000147,(natLimbs [0x190240,0x600d020040207c07014a]),(natLimbs [0xbc0,0x600c020041f01c050249]),(natLimbs [0xa00d0300,0x800c020060001c1f018b]),(natLimbs [0xb0240,0x60080100c0707c050aca]),0xa07c2c0ac0001c6,(natLimbs [0x640,0x90200701803014010609]),(natLimbs [0x2,0xc0240600c02014010208]),(natLimbs [0x2,0xf0200700c02014010248]),(natLimbs [0x2,0xb0240600c020140101c8]),(natLimbs [0x2,0x80200700c02014010188]),(natLimbs [0x2c0,0x90200701802014010789]),(natLimbs [0x50100,0x300400808190a007018a]),(natLimbs [0x1102c090180,0x501103004000660201cc]),(natLimbs [0x741c0140,0x400c01000060b007024b])]
private def triD10Page25 : Array Nat := #[(natLimbs [0xa00f030080140,0x400c020040001c2c018d]),(natLimbs [0x9018050100,0x10000b0202b808070b0c]),(natLimbs [0x1b0680e024060140,0x400e020040000a03020e]),(natLimbs [0x1304410024060140,0x480c020040000e0201ce]),(natLimbs [0x9018050100,0x10001901c2c80c080acc]),(natLimbs [0x2f0741c0140,0x400801000060202b024c]),(natLimbs [0xf030070140,0x400c02004000ac08018c]),0x7c0a01c020b0010107,(natLimbs [0x240,0x60140400c0a808010209]),(natLimbs [0x70120200,0x70140400e020040a024b]),(natLimbs [0x2b044100240,0x60140400e020040a01cc]),(natLimbs [0x280200,0x70140400c0a80801018a]),(natLimbs [0xb0240801c0,0x6014040080a40c14004c]),(natLimbs [0x190240,0x60140300808028010b0a]),(natLimbs [0x2f0700,0x601403008080040a024a]),(natLimbs [0xa00,0x7014030080a020010189]),(natLimbs [0xb0240,0x6015030080302808004a]),(natLimbs [0x190240,0x801c060141402803004a]),(natLimbs [0xb00,0x901805008030040a0209]),(natLimbs [0x2f0480,0x801c05008030040a024a]),(natLimbs [0x110400,0x90180500c020040a01ca]),0x801c0500c020040a0188,(natLimbs [0x64090180,0x400c080081002a050b0b]),(natLimbs [0xbc0,0x6010030080a020000249]),(natLimbs [0x30070100,0x300811020280000a018b]),(natLimbs [0xb0240,0x6011030080302808000a]),(natLimbs [0xbc0,0xb02408815058110400e0,0x140600400060ad068091]),(natLimbs [0x902205415040120340d0,0x3a070bd0642a024050]),(natLimbs [0xbc0b022054150,0x4010034010a0ae02404d]),(natLimbs [0xbc0a02408416044120,0x340d0141a0742a02400f]),(natLimbs [0xbc0b021058110,0x400d010282b42a02400d]),(natLimbs [0xbc0,0x880d0307e07406024009])]
private def triD10Page26 : Array Nat := #[(natLimbs [0x2b41a815058110480e0,0x140600400130ac070bcf]),(natLimbs [0xbc2,0x80440e81505811048050,0x1801002c8b18090301d1]),(natLimbs [0xb,0x10240781505811048050,0x1801002b4030082f0ad0]),(natLimbs [0x2f0450580c0,0x1801000ae0247d0401cc]),(natLimbs [0xe022074160340c0,0x18010001cb147d040bce]),(natLimbs [0x2f0a10,0x5006004011f809040aca]),(natLimbs [0x1f048110390480e0,0x14042b2b60247d0501ce]),(natLimbs [0xb2024084120340e0,0x14040007c072b9050bce]),(natLimbs [0x2b42f0a01f4100,0x3805010011f809050acd]),(natLimbs [0x2c42f0200,0x780d03028ad41202414b]),(natLimbs [0xb,0x20260541604412014060,0x400062c42f41a020ad0]),(natLimbs [0x240,0x801e054160340d010060,0x4002f418b12ba024111]),(natLimbs [0x2f0680b021054040,0x18010081d1f40e02410e]),(natLimbs [0xb,0x207c090190480d038050,0x14002f4191f809050450]),(natLimbs [0xa,0xd0bc1f0700b021048050,0x14000347c2b2ba024150]),(natLimbs [0x2c82f0740f02c0,0x480d032b5054060204cd]),(natLimbs [0x1a04c0,0x9815058110480e014060,0x401068082b2b40801d2]),(natLimbs [0x1303a0,0x58120280600044080aca]),(natLimbs [0xa,0xd02c0902205416044120,0x140600400030082b0bd0]),(natLimbs [0x2f03408815050120,0x3400ae0ad0a80807404e]),(natLimbs [0x8815050120,0x340d002b407429010bcc]),(natLimbs [0x2c82f0a20,0x5414044010a809010acb]),(natLimbs [0x2b42f0440a022044120,0x3404ae0ad0a80807400f]),(natLimbs [0x58110480d0,0x30090102811429000bcc]),(natLimbs [0x2c42f0a01c4280,0x5811044040a809000acd]),(natLimbs [0xb10bc1d03c0,0xb80d03005004120204cc]),(natLimbs [0x22c0b0240801a054140,0x3809024010a0ac28404f]),(natLimbs [0x7c090220340e0,0x240a074040622c87400d]),(natLimbs [0x1c0400f8150,0x58110480d02805018010,0x24a201c2c0a0080194]),(natLimbs [0x28810815058110440a0,0x140600400130b0080a0f]),(natLimbs [0x11024084160340a0,0x4002b0b20647c07410e]),(natLimbs [0x10500e024080,0x18010047c060ad040a0c])]
private def triD10Page27 : Array Nat := #[(natLimbs [0x870250480d028050,0x10b0128182b47c07414e]),(natLimbs [0x240801e0340e0,0x2409058180a2b4a2410d]),(natLimbs [0x7415044050,0xa00c0410222c0621cc]),(natLimbs [0x400f0310,0x5411024050001c0640cb]),(natLimbs [0x41020050,0x3c2822d1f01807410b]),(natLimbs [0x1,0xa02c09022074160240a0,0x4000347c070a0a54110]),(natLimbs [0x22c1902c0480d0,0x38090201d0504d0103cd]),(natLimbs [0x1014001,0x308b21c2801807408a]),(natLimbs [0x400f0310,0x54100340901400070a0b]),(natLimbs [0xa5031050110,0x24010a22c2801d01018c]),(natLimbs [0x4c118160,0x480600020100b0a20acb]),(natLimbs [0x8b8150580d024002,0xc0202b40407428ae034e]),(natLimbs [0x8b01a054140,0x4809024010a0ad010a0c]),(natLimbs [0x21c1,0xa0400902204412034090,0x12b6060b02b428074011]),(natLimbs [0x2f02c0,0x902006815058110400e0,0x1406004002c0ac288092]),(natLimbs [0x168591183a0bc0,0x801e0541604410038050,0x1801001602c41e0202d5]),(natLimbs [0x460bc2c02c088150,0x5410034010a0ae02404e]),(natLimbs [0x5a0bc2c815050100,0x3400581590a8090102ce]),(natLimbs [0xbc2c0480b021058110,0x400d012090a0ae02400f]),(natLimbs [0x2f0b01,0xf02e032288280901400a]),(natLimbs [0x8a02c0,0x9815058110400c028050,0x1801002080880c2c0bd2]),(natLimbs [0x560bc0b0210580c0,0x2006004000347d040b0e]),(natLimbs [0xbc1202c084120300a0,0x14040047c03229050b0f]),(natLimbs [0x2,0xf0b00b80c0a416024108]),(natLimbs [0xb00,0xb02205416044100300a0,0x1406004008201c2b0bd1]),(natLimbs [0x5,0x90bc2c0340b020074140,0x3406004011f0ae024110]),(natLimbs [0x1602f0b01a414030060,0x400560e91f8090402cf]),(natLimbs [0x1682f0b00b020074100,0x3805014011f0ae02414f]),(natLimbs [0x2282f0b01d06c1,0x303c0400d058090102cd]),(natLimbs [0x5a164460e82,0xf0220541604410038050,0x1801001602b4220202d4]),(natLimbs [0x1182f0340b8150,0x50100240203429010b0d]),(natLimbs [0x2f02c058110,0x40090120a03429000b0c])]
private def triD10Page28 : Array Nat := #[(natLimbs [0x5,0xa164460e809022054160,0x44100380902805018010,0x1c061605681d0602d8]),(natLimbs [0x4,0x602c09020078150500e0,0x2409000390a0a2074050]),(natLimbs [0x5,0xa020078150500e024090,0x160041590a81d0102d0]),(natLimbs [0x21c0,0xb0240801d058110400e0,0x240901428820a2074011]),(natLimbs [0x1640,0x881c058110400e024090,0x11605601d0a4008702d1]),(natLimbs [0xb0220240a0,0x307c8701c824048a400c]),(natLimbs [0x560440b4150,0x28010080c2c47c07410c]),(natLimbs [0x2c0,0x90200701905809020060,0x4011f80c0e81c824111]),(natLimbs [0x870481102d0440a0,0x14042c47e0322807414e]),(natLimbs [0xae02c0,0x90200681104809028050,0x14000080c0725c6d4152]),(natLimbs [0xb0280,0x88090280c072b504414a]),(natLimbs [0x114110,0x102d0580d004088701ca]),(natLimbs [0x2f019044090,0x102d0580d002b48201cc]),(natLimbs [0x110420,0x34090002d0147c07410a]),(natLimbs [0x21c114090,0x10000b47e0320807414b]),(natLimbs [0x2c0902205414038090,0x2801002b8070a097410f]),(natLimbs [0x5,0x80200741403809028010,0xe80147e070690402d0]),(natLimbs [0xb02407410038090,0x2805010a11f20905044e]),(natLimbs [0x1601,0xc0200741003809028050,0x1158001191f81d0502d1]),(natLimbs [0xad0741903c0,0x7809020010102d0504cc]),(natLimbs [0x2f0b01102d0,0x5411014020321c07408c]),(natLimbs [0x9419044090,0x12b50580d0002c8201cc]),(natLimbs [0x1a4140,0x440a034280b25c07404a]),(natLimbs [0x4410015044080,0xb42a0321c9720807400d]),(natLimbs [0x164110420,0x11180302c580b03a0acb]),(natLimbs [0x168591183a815058110,0x400e0240a01406004000,0x801c0915a070a10902d7]),(natLimbs [0x340b815054090,0x2b90a11a030b007404d]),(natLimbs [0x2c0,0x902006815050120240a0,0x400ad80c07228824051]),(natLimbs [0xa,0xe0441002c08811044090,0x121d0a0b203208074010]),(natLimbs [0xb01c0601604412024090,0x10ea0321d0a425000450]),(natLimbs [0x21c1d0640f01e0,0x240801209004100b04cd]),(natLimbs [0x2f0b00841e054160,0x340e0001e0182a02030e])]
private def triD10Page29 : Array Nat := #[(natLimbs [0x1182f0300b020078150,0x5801030b20a41e01808f]),(natLimbs [0xbc2c02c068150,0x58060040e0a22a02030d]),(natLimbs [0x8a815050120,0x340e000220a0be010b0c]),(natLimbs [0x2c82f0a00c828088150,0x5010028000a40e010b0f]),(natLimbs [0xb20b02b0260,0x5414048020a40e010bcc]),(natLimbs [0x2c88a0bc1,0x2030050120340c0a0b0b]),(natLimbs [0x2c0180480d0,0x30000c424b280905028c]),(natLimbs [0x2f0b02,0xb0a00c0020140d05808a]),(natLimbs [0x300841e054160,0x340e000b00782a010bcd]),(natLimbs [0x2c82f0a00c020078150,0x58020a0b10780503808f]),(natLimbs [0xb20b02b01a0,0x54160082a0180903030c]),(natLimbs [0x2f0300880d0,0x30002c41cb202905808c]),(natLimbs [0x2c82,0xc0440580d038080a0309]),(natLimbs [0xbc2c0700,0xc02c042290380905028b]),(natLimbs [0x228068150,0x580d038020a032010b0b]),(natLimbs [0x460bc0c02c0,0x8815058010382a010b0c]),(natLimbs [0xb00c02c098150,0x500e0022a0a40e010bcd]),(natLimbs [0x8a0681103a0,0x34082b21c2c01d05804c]),(natLimbs [0x90200701a0,0x340e02408001b40a07cc]),0x2b428809020041f0ac7,(natLimbs [0x800260,0x340e024080622c0a044a]),(natLimbs [0xad0700b0200,0x3809024008a0ae0107cc]),(natLimbs [0x1601c0100,0x3809021580007c0a02cb]),(natLimbs [0x880d038090,0x20040e802072081f048c]),(natLimbs [0x2,0x804805809020001f0ac8]),(natLimbs [0x12024080160,0x340e024090681c1f028c]),(natLimbs [0x1a0480b0220,0x24080181d032080a07cc]),(natLimbs [0x640901a0,0x54160441103805018010,0x28a020ac8722c0801d3]),(natLimbs [0x190440,0xe02e0541604412014060,0x40103808872280801d2]),(natLimbs [0x640b024078150,0x58110440c02805018010,0x28803022020188b2295]),(natLimbs [0x68190440e8150540d0,0x12a022282b42808404f]),(natLimbs [0x8a0640,0x902006815050120340c0,0x24004a8090a419010392])]
private def triD10Page30 : Array Nat := #[(natLimbs [0x1581,0x902c07815054100400e0,0x400088088b40c7f4051]),(natLimbs [0x1041a0641203a044110,0x34060201c2b42808400f]),(natLimbs [0x190240,0x7016044120340e028050,0x1288060080821c8b4012]),(natLimbs [0x1,0x902c0701604411038050,0x121c03022021f8564010]),(natLimbs [0x1901e0340e0,0x207c8a0208b40087404c]),(natLimbs [0xa0094150440d0,0x1400a2808190388b020d]),(natLimbs [0x39054110,0x1400198081a40c08228b]),(natLimbs [0x8a0680e4140,0x440c1942a0222c08404c]),(natLimbs [0x68100380,0x5411038081942808400b]),(natLimbs [0x4a1040901a054160,0x44120340c02805018010,0x1c6c0205f426080656]),(natLimbs [0x410a00,0x801e0541604410028050,0x18010022c2b821030652]),(natLimbs [0xac1,0x901c06815058110400a0,0x140600400080be0840d1]),(natLimbs [0x1b00,0xc020074160340c028010,0x17c011051f821040651]),(natLimbs [0x8b064080190580d0,0x300a004011f0bd04038e]),(natLimbs [0xac28064074160,0x4011f0220228903410d]),(natLimbs [0x5,0xf020074120340c028050,0x11280047e08041050650]),(natLimbs [0x19020070190480d0,0x300a014051f0be08414e]),(natLimbs [0xac280640801d0,0x48050147e028210540cd]),(natLimbs [0x190280,0x780d038080828905410a]),(natLimbs [0x641301a0,0x5416044110300a014060,0x4002b0bc872880801d3]),(natLimbs [0x280641,0x103a0541604412014060,0x4000722a0221d030212]),(natLimbs [0x2b0640,0x901c0681505811048050,0x180100288088088b40d2]),(natLimbs [0x8,0xa0640e03407415038010,0x1b07f0ad1f808084110]),(natLimbs [0x17c1,0x9024070190580d034040,0x18010047c08808614111]),(natLimbs [0x1902c08414018010,0x159032891f80904068e]),(natLimbs [0x1b01901d0440e0,0x14047f8091f0ac08414d]),(natLimbs [0x640,0x9020070190480d038050,0x10011f808118208b4151]),(natLimbs [0x1c0640b01d048050,0x10011f40c088088a414e]),(natLimbs [0x22c1d03c0b01e0340e0,0x20000804c8a41501064f]),(natLimbs [0x1a03a0,0x104020645f0ac4a0b0a]),(natLimbs [0x6c128078150,0x58110480d0300a014060,0x400081042f018a20654]),(natLimbs [0x1b00b01e0,0x5416044100300a014060,0x400081048b159030653])]
private def triD10Page31 : Array Nat := #[(natLimbs [0x1902c0,0x901e0541604410028050,0x1801000a08a40c080bd2]),(natLimbs [0x6,0xc82007815050120340c0,0x24005f0210a229010650]),(natLimbs [0x8a0640,0x901c06815054120340c0,0x2801000208b1fc2f4052]),(natLimbs [0xac28064088150,0x5405008090a22d03068d]),(natLimbs [0x1b007016044120340c0,0x2805010208b82100064f]),(natLimbs [0x641,0x10240701a044120340c0,0x2805010207e8202f4011]),(natLimbs [0xac2807019020078110,0x480501809008207e40cf]),(natLimbs [0x1d04c0f02c0780d0,0x380801020a240104064e]),(natLimbs [0x424064150440d0,0x140019808a20388b020d]),(natLimbs [0x2b0a0190390,0x541101402022280840cc]),(natLimbs [0xe40c014001,0x947e022288b1f808410c]),(natLimbs [0x40e0,0x24041947d001f8084149]),(natLimbs [0x2c0901a0,0x54160441202805018010,0x2b5030b08a208070213]),(natLimbs [0x2281,0xa0400701a05415038090,0x28a090ac2c428084051]),(natLimbs [0x7f02c0,0x901c0681505410048090,0x28010040c08158804052]),(natLimbs [0x204411038090,0x1208074002c0ad0a048c]),(natLimbs [0x7c0701a0340e0,0x240a094040822882400d]),(natLimbs [0x701b0690,0x5411034050002408408b]),(natLimbs [0x2c4150,0x44050040c8a02482020a]),(natLimbs [0x69050110,0x34008a0b10a02501020b]),(natLimbs [0x200701905809028010,0xa2090ad1f8210440cf]),(natLimbs [0x240701a0340e0,0x2409058200a2b4a2410d]),(natLimbs [0x2280901a0,0x54160441202805018010,0x1c2c04c282b40840d3]),(natLimbs [0x8,0xa01c064150380a004007,0xf0b11f036090ac084110]),(natLimbs [0x2880b01905809020060,0x4011f0250341082068f]),(natLimbs [0x70190440e028050,0x11fc2c47e090ac08414e]),(natLimbs [0x1,0x904c0b020060120340e0,0x24080f8248a4150106d0]),(natLimbs [0x2b0a20901a054160,0x2409000250142903068e]),(natLimbs [0x701b0690,0x54110300901400090b0b]),(natLimbs [0x1054110,0x14008a2082c0240840ca]),(natLimbs [0x40c014001,0xb1fd1f2282c02504020b]),(natLimbs [0x8b0640,0x7815058110400c028050,0x18010021c06808280ad2])]
private def triD10Page32 : Array Nat := #[(natLimbs [0x28066054140,0x400d0022e02429010acc]),(natLimbs [0x10428064120160,0x44100340602429000acd]),(natLimbs [0x2b0a01,0xf0660222c8780d01400a]),(natLimbs [0x190200,0x701a0541604410028050,0x1801000a1090ac2c80d2]),(natLimbs [0x2b0a00c414018010,0x1051f1b05f00a03410e]),(natLimbs [0xac28064074150,0x1801004211f80a03410d]),(natLimbs [0xac280641201d048050,0x1401088091f21e03414f]),(natLimbs [0x2,0xb0a0198080a416034108]),(natLimbs [0xa01,0x942406815058110400e0,0x14060040009808870ad1]),(natLimbs [0xa0190350500c0,0x18010047e0221d040acd]),(natLimbs [0x6c0a0194100,0x3805010020247d050acc]),(natLimbs [0x8b0ac280741,0xb04c0f0110540603064c]),(natLimbs [0x5f0ac288150,0x5012004000221e03404c]),(natLimbs [0xac280640d01e054150,0x44010842a0222e03404f]),(natLimbs [0x2806407416044110,0x10ad081060242a03400e]),(natLimbs [0x280400e02a054160,0x2400a20b10a01e03404e]),(natLimbs [0x42806815050120,0x24090000c0a039010a0d]),(natLimbs [0xa012038058110,0x4809010b10a01e03400d]),(natLimbs [0xa202007016044120,0x240a01404031fd000a0e]),(natLimbs [0xa00,0x78090207e08406034009]),(natLimbs [0x7c0641602409018010,0xa1092c51f80d04038f]),(natLimbs [0x70190480902805014000,0xa1092c91f822034150]),(natLimbs [0x2c4280200,0x780902028a241603410b]),(natLimbs [0x2881f0380d01d0580a0,0x4007f0b11f80c08410f]),(natLimbs [0xb107c07414038090,0x2006004020847d040a0e]),(natLimbs [0xa007412028050,0x10007f0b11f80c08414d]),(natLimbs [0x741003809028050,0x100011820b247d050a0e]),(natLimbs [0x2c8280741903c0b01e0,0x240800820134050580cf]),(natLimbs [0x2,0x84240801c06815054120,0x240900028091fe034050]),(natLimbs [0x2,0x801c0641405811048090,0x2405090460842a034010]),(natLimbs [0xb,0x10a01d0640f02c0801c0,0x58090228813402034110]),(natLimbs [0x2881,0x9020068160340e020060,0x4021f00807810870311])]
private def triD10Page33 : Array Nat := #[(natLimbs [0x1,0x90300b02205006004000,0x387e0201c5940c878110]),(natLimbs [0x1,0x902c0681403006004005,0xf808a21650387e040310]),(natLimbs [0x104190480c0200,0x580d030060241c1f028d]),(natLimbs [0xa20640,0x580d038120221c0a030a]),(natLimbs [0x590640,0xc02c0140e0221c1f028a]),(natLimbs [0x640c4240701a0580d0,0x300a004000987c2c810f]),(natLimbs [0x2882807c19030078140,0x2806004002c87d03810f]),(natLimbs [0x2b0640c01a058040,0x1801004261f80903810e]),(natLimbs [0x190240,0x801a0580d03008018010,0x87c0c01c872882f8112]),(natLimbs [0xa0190300801e058040,0x18010087e0221d03810f]),(natLimbs [0xac19816018010,0x17e0228a1f40e04030d]),(natLimbs [0x5f064078160340c0,0x2801000221f8102c030e]),(natLimbs [0x288190300b022054140,0x2801000ac9740c2c810f]),(natLimbs [0x190300b026054140,0x2801000a09740c2f810e]),(natLimbs [0x6c0300,0x580d0317c010081f028a]),(natLimbs [0xa20640c01e0,0x340c02804870b10007cc]),(natLimbs [0x190440c01a0,0x340c014260221c0a07cc]),(natLimbs [0xac280701,0x90300521e0240e04028b]),(natLimbs [0x490,0x38082c01c2b07c0a0209]),(natLimbs [0xb01c0,0x580902821031580a07ca]),(natLimbs [0x294070180580d0,0x380902424118201f028d]),(natLimbs [0x28070078090,0x20042b820b102a0440cc]),(natLimbs [0x1202c0,0x780902821031580a07ca]),(natLimbs [0xad01e0,0x340e02408082280a048a]),(natLimbs [0x2c82,0x8048058090240c0a0689]),(natLimbs [0x4c0901a0,0x54160441103805018010,0x202b21c2f288078093]),(natLimbs [0x2f0440,0xe02e0541604412014060,0x4000821d0322a0201d2]),(natLimbs [0x2f02c0,0x90200781505811048050,0x1801002880640c8a8092]),(natLimbs [0x8a06811038078150,0x540d000ad0a80808404e]),(natLimbs [0x9815054120340d0,0xbd062290a40602038e]),(natLimbs [0x560bc0b020078150,0x541200401031fe02404e]),(natLimbs [0x2f06812038078110,0x440d010ad0a80900020e])]
private def triD10Page34 : Array Nat := #[(natLimbs [0x8,0x70bc0902007019058110,0x480d034050a28a024010]),(natLimbs [0x8,0x70bc0b02007414058110,0x48050140c561fe024010]),(natLimbs [0x21c2f07c0,0x801e0340c8a40202404b]),(natLimbs [0xb,0x201e0541604412014060,0x400082c42b821030bd0]),(natLimbs [0x2c50580d0,0x3801000211f039040bcb]),(natLimbs [0xbc2b0a00801d0,0x5801002891f4120240cd]),(natLimbs [0x2c8074120340e0,0x1404000211f821050bcd]),(natLimbs [0x2f0ac2801d0,0x4805018211f4160240cc]),(natLimbs [0xb10c82f0200,0x780d03028a241602410c]),(natLimbs [0x21e0541604411038050,0x18010001c2b04ca20bcf]),(natLimbs [0x2f0a20,0x54160441201406004000,0xe2c8872c48a01e0240d2]),(natLimbs [0x2f0ac0,0x90200701a05416044120,0x140600400b2289038092]),(natLimbs [0x8a0bc0e0350540e0,0x4002b1fd1f01e02410e]),(natLimbs [0x3,0x2024074160340d018010,0xbd062c51f822024110]),(natLimbs [0xbc0b415018010,0x159032891f80904068d]),(natLimbs [0xbd0440e0,0x14047f47c2b01e02414b]),(natLimbs [0x901d0480d03805014001,0x18202f418b247e024150]),(natLimbs [0xbc1c02c0801d048050,0x14000047d0322a02414f]),(natLimbs [0x2c82f0741903c0b0200,0x780d0304c8a41501808f]),(natLimbs [0x2c0901e05416044120,0x140600401030208a0bcf]),(natLimbs [0x8a01e054160,0x340e00400081fd010bcc]),(natLimbs [0x2c82f0a20,0x5415004290140e02068b]),(natLimbs [0x460801c058110,0x480d0340408429000bcd]),(natLimbs [0xb10bc28070078110,0x44050a0ae084020240ce]),(natLimbs [0xb,0x10bc1d0640f02c0801c0,0x580d0328813402024110]),(natLimbs [0x3c0b0220,0x5416044100380a014060,0x4002f0ac82288060253]),(natLimbs [0x700e02205415038090,0x81c060bd0a0a009404f]),(natLimbs [0x1602,0x302c0801a054140400e0,0x240a00400092002b4051]),(natLimbs [0x2081,0xc0300801a04411038090,0x1186070a02f428094011]),(natLimbs [0x870840,0xb0200641604410038090,0x280501024582002b4012]),(natLimbs [0x210240801a0340e0,0x24081f21c0740482400e]),(natLimbs [0x130400,0x6815058110440a014060,0x40008824a20b10301d2])]
private def triD10Page35 : Array Nat := #[(natLimbs [0x61020064160340a0,0x4002b8251f0b007410e]),(natLimbs [0x28824064160,0x240a004000947d040acc]),(natLimbs [0x10480d028050,0x14002c0ad1f01c87048c]),(natLimbs [0x28824064120,0x240a014040947d050acc]),(natLimbs [0xa20200680d0,0x38090202a0981d05410c]),(natLimbs [0xa2071054100,0x24050004c2b21c070bcc]),(natLimbs [0x10415044050,0x4c092882f2090301cc]),(natLimbs [0x804140,0x14011f0bc2b01d04024a]),(natLimbs [0x209044040,0xac8047c2f01d05024b]),(natLimbs [0x20a0541604412028050,0x1801002882f03c060acf]),(natLimbs [0x200080190540e028010,0x186070bd1f0a009410f]),(natLimbs [0x2c0,0x80190500e02408018010,0x47c09068822882b4111]),(natLimbs [0x820190440e028050,0x10002f0a08047c09044e]),(natLimbs [0x1600b02007410038090,0x28050147d050acae070f]),(natLimbs [0x1b0640f02e0901a0,0x340e02408094050504ce]),(natLimbs [0x1c04c074150,0x4405002882b21d02024c]),(natLimbs [0xa2041054100,0x34050004c2f208090acc]),(natLimbs [0x70104140,0x404c2f0ad0a0250101cb]),(natLimbs [0x21c1c040054110,0x10bc820ad0a02407400d]),(natLimbs [0x7010815058110,0x440d028050180100020a,0x208c090a02c0840601d5]),(natLimbs [0x42058120,0x1800a2020130b0820acb]),(natLimbs [0x68150580d02400a,0xe4280d8242b0b007404e]),(natLimbs [0x6a0901a054160,0x2409000a009429010acd]),(natLimbs [0x400,0x9020068110480d024046,0x10ac870b10a208074011]),(natLimbs [0x21c078110,0x4809024050a071000acb]),(natLimbs [0x8,0x706c1902c0680d038090,0x20040903c824110004d0]),(natLimbs [0x6815058110,0x480501801000ae020a0c]),(natLimbs [0xbc2,0x8815054010a406020ac9]),(natLimbs [0xbc280480,0x5811044050a809000acb]),(natLimbs [0xbc2,0xc0ac2807e03406024009]),(natLimbs [0xac2842406815058110,0x48050180100026030b0f]),(natLimbs [0x2f0ac2801d054040,0x1801004211f80a03410e])]
private def triD10Page36 : Array Nat := #[(natLimbs [0x2f0ac28048074120,0x1405004211f80a03414e]),(natLimbs [0xbc2,0xc0ac2802a03416024109]),(natLimbs [0xb02842406815058110,0x48050180100026020acf]),(natLimbs [0x2f0a00,0xd416004011f412020aca]),(natLimbs [0x2f0a10,0x4805010011f809050aca]),(natLimbs [0x2f0b02b0a01,0xd06c1303d0180a03414c]),(natLimbs [0xbc2b0a00d01e054150,0x4011004210a80a03404f]),(natLimbs [0xbc2b0a0074160,0x4411014210a80a03400d]),(natLimbs [0x380881e054140,0x48090240007429010a0d]),(natLimbs [0x22044120,0x24090121c07429000a0b]),(natLimbs [0x2282807c0,0x801e024088740603400b]),(natLimbs [0x28044084150,0x2801000b11f80d0401cc]),(natLimbs [0x80190580902406004002,0x84240e81cb147e034110]),(natLimbs [0x21c28048110210440a0,0x14042c2291f80c07414f]),(natLimbs [0xd80,0x801c0681104809028050,0x140028424b22ba034151]),(natLimbs [0xb10d8280200,0x780902028ad41203414c]),(natLimbs [0x2c408815058090,0x200600400072b9040a0d]),(natLimbs [0x2c90400e0,0x240a014051f045050a0b]),(natLimbs [0x2c8280741903c0,0x4809022b5054060304cd]),(natLimbs [0x28036054150,0x2400ae4282c80c07404c]),(natLimbs [0x8,0xa0a0090200701a054150,0x4809024010a2b6034050]),(natLimbs [0x21c11042044110,0x24042c2b90a80c07400d]),(natLimbs [0x641604412024090,0x10a10921d0a40203044e]),(natLimbs [0xb121c280741,0x903e02409004120304cc]),(natLimbs [0xbc09022054160340e0,0x400060b10729604808f]),(natLimbs [0x2f0b00b022054160,0x4000740c9741e04808e]),(natLimbs [0x2f0b00b026054160,0x400a20190325e04808e]),(natLimbs [0x2f0b01,0x20220340d0707d00808a]),(natLimbs [0x2f0b00,0x901a0340ca207d00808a]),(natLimbs [0x5,0x90bc2c02d0307d008088]),(natLimbs [0x220580d0,0x3006004021f0be040b0b]),(natLimbs [0xa20bc2807e0,0x5006004021f40e040b0c])]
private def triD10Page37 : Array Nat := #[(natLimbs [0x2c0ae0,0x5006004021f40e040bca]),(natLimbs [0x2c021078160,0x340e004000787e040bcc]),(natLimbs [0x2f0b0280220,0x58010041e1f81103808c]),(natLimbs [0xbc2c0ac0901a0,0x58010028a1f81103808d]),(natLimbs [0x2f025068160,0x340e004000687e040b0c]),(natLimbs [0x2f02c088160,0x4005940ca287e040b0c]),(natLimbs [0x1642c02c0,0x9816004010387e040bcb]),0x2882f80d030001f0b07,(natLimbs [0x2,0xc0440580d030001f0bc8]),(natLimbs [0x2f0b02,0xb0a01c0050080a0440ca]),(natLimbs [0x1fc590340b0210,0x500e02408870ae04028d]),(natLimbs [0x228100380d0220,0x34082b21c2c81007400d]),(natLimbs [0x680d038090,0x20040d4010921c1f044c]),(natLimbs [0x2c4870a01,0xc03405012024080a0acb]),(natLimbs [0x7f1680,0xb02003809020ac1f028a]),(natLimbs [0xa51fc090200701a0,0x340e02408001b40a07ce]),(natLimbs [0x28020048090,0x20001a81cb240e05028c]),(natLimbs [0x1902c0,0x901e0541604410038050,0x1801000b08b808060ad2]),(natLimbs [0x640,0xe0240701a054160340d0,0xb10a17e078087e4051]),(natLimbs [0x8b0640b01e054140,0x3801000b07e8082b404e]),(natLimbs [0x2b41,0x902407019058110480d0,0x380a014042c22e074011]),(natLimbs [0x640b01e044100,0x3805010b07e8082b400d]),(natLimbs [0x8b80d0,0x30b01f0660281d00404a]),(natLimbs [0x68134150,0x44050001c0e0acad0b0b]),(natLimbs [0x1042801e05416044120,0x1406004000322c2b064f]),(natLimbs [0x130440,0xe4150440d01400070b0a]),(natLimbs [0xa,0xd0640701a05416044120,0x1406004000200c2f0ad0]),(natLimbs [0x5,0xf030074160340c028010,0x1040147c2c81d040650]),(natLimbs [0x1,0x1415000ac0747d040b08]),(natLimbs [0x22c1901a054160340e0,0x4002c038070bcad410f]),(natLimbs [0xa01901d0,0x500a004011f809040acb]),(natLimbs [0xad17c074120340e0,0x1404001291f00905040e])]
private def triD10Page38 : Array Nat := #[(natLimbs [0xad0450,0x4404070382b47d050b0a]),(natLimbs [0x6,0xd064070190480d038050,0x14011f0b02f81cae4150]),(natLimbs [0x2b4280640,0x7412014051f809050acb]),(natLimbs [0xc80a80d0,0x30b0ad01e0206505410b]),(natLimbs [0x4c064150,0x44050001c2b2b48b0b0b]),(natLimbs [0x4c1,0x14150440d01400070b09]),(natLimbs [0x1050050,0x1f91f22c070ad040b0a]),(natLimbs [0x2b41101d0,0x4404001f91f0ad050b0b]),(natLimbs [0x640901e05416044120,0x140600402020188b0acf]),(natLimbs [0x3,0x2064098150580d038010,0xb10601cae8085f4110]),(natLimbs [0x1a0640b01e054140,0x3801000b0ae8082b410e]),(natLimbs [0x2b419024070190480d0,0x38050147e0222d05044f]),(natLimbs [0x2b41c0640b01d0400e0,0x14042c47e022b82b414f]),(natLimbs [0xad0740f02c0,0x780d034041922d0504cc]),(natLimbs [0x4c094150,0x4405000ac072b48b0b0b]),0x13044030b0070ac6,(natLimbs [0xae01d0,0x5011004288b0ad010b0a]),(natLimbs [0x2b81101c0,0x5411012b50a0ac2c400b]),(natLimbs [0x4a106054160,0x44120340c02805018010,0x1c060bd060b2070654]),(natLimbs [0x68134150,0x44050001cad0ac8b0b0b]),(natLimbs [0x4102c0,0x801e0541604410028050,0x18010000c8b0b02b0652]),0x4c0e0442c0ac5,(natLimbs [0x640,0xb0260541604412014060,0x400ad0b02801c2f0ad1]),(natLimbs [0x5f815050120340c0,0x2400070b20742901064e]),(natLimbs [0x2b90,0x54010a01c8b0ad010b09]),(natLimbs [0x1901a054160340d0,0x22c2c428070bcad404e]),(natLimbs [0x280681901e0,0x54150022e02429010acc]),(natLimbs [0x58110480d0300a0,0x14048b01c2c81d00064e]),(natLimbs [0xad0450,0x4404072b90a0ac2c400a]),(natLimbs [0x410640701a044120,0x340c024050a0bd00044e]),(natLimbs [0x410a01c0640,0x78110440602429000acc]),(natLimbs [0x1d03c0,0xb01e0340d000650404ca])]
private def triD10Page39 : Array Nat := #[(natLimbs [0x64090220,0x54160441201406004000,0x700e020a00b21c8b0ad3]),(natLimbs [0x5a164460e8190220,0x5416044100300a014060,0x40007160561b20202d6]),(natLimbs [0x8b064088150500e0,0x4000b22a020ac87404e]),(natLimbs [0x198150500c024005,0xa1600442a024048b02ce]),(natLimbs [0x641202204412014048,0x200c0b8087e0ac6c400f]),(natLimbs [0x1907e0,0x302e0221d012088a400a]),(natLimbs [0x168590880801d054110,0x1400201605641c1902cf]),(natLimbs [0x17c584140,0x44005a428564041902cb]),(natLimbs [0x640701a0,0x54160441201406004000,0x900a030b00b2088a0bd3]),(natLimbs [0x6,0xc0300b4140300a004005,0xf0044147c5980d040650]),(natLimbs [0x6407416004020,0x30091f0b00b158b1410d]),(natLimbs [0x641201d0400a014051,0xf80c2c02c872c88a414f]),(natLimbs [0x1,0x902a038080b414b14108]),(natLimbs [0xb,0x20680741504405000081,0x92280880a0321c0b2c50]),(natLimbs [0x203809001f80,0xb47c8b4041922873410c]),(natLimbs [0x190200,0x6815058110400e014060,0x400098080b2082b21d2]),(natLimbs [0x640d0210500e004011,0xf8082b02c8a2c487410f]),(natLimbs [0x1601a0650500c028010,0x158010e91f8090402cf]),(natLimbs [0x6c064088110400e0,0x14060202c2b25cb2414e]),(natLimbs [0x22c1d06c1,0x303c00229014141902cb]),(natLimbs [0x1,0x9040084150480d014008,0xa808072c80302c872c50]),(natLimbs [0x97416030081,0x4428194108a22c73404c]),(natLimbs [0x5a164460e8190200,0x7815058110400c028050,0x180100161080ae0202d6]),(natLimbs [0x5f02e054140300a0,0x4000421c8a80d01064e]),(natLimbs [0x22c19034078150500a0,0x4000b15a031f82c404f]),(natLimbs [0x1901e04410028050,0x121c0b20a030b07e400e]),(natLimbs [0x168590880801d054110,0x14002017c584201902cf]),(natLimbs [0x5f1601a0500c4140,0x14002047c564100b064e]),(natLimbs [0x100390,0x5400a20202c429010aca]),(natLimbs [0x4602c09022054160,0x24090000d0a0a101038e]),(natLimbs [0x168088150500e024090,0x160044282b8210102cf]),(natLimbs [0x10,0x4404820b10a021000ac8])]
private def triD10Page40 : Array Nat := #[(natLimbs [0x2c098110400e024090,0x12082b428080a0a2400f]),(natLimbs [0x164088110400e024090,0x1160054282b8210002cf]),(natLimbs [0x828090,0x20ac1f02e0382101400a]),(natLimbs [0x2880b02408019058090,0x28010047e0320904038f]),(natLimbs [0xd80,0xb0240801904809028050,0x10ad1f1609780e084151]),(natLimbs [0xd80a8090,0x20aca20220302d04414b]),0xe020020ac0b0b06,(natLimbs [0x2c064150,0x4405000202c288820acb]),(natLimbs [0x2880e0210,0x5005001fd1f0b02b410b]),(natLimbs [0x84110,0x10007f47c820b1050aca]),(natLimbs [0xa20390,0x5400081fd1f0b02b410a]),(natLimbs [0x2c0981505809024060,0x400610ac080a097410f]),(natLimbs [0x2885802105809028010,0x4030e91f4101a02cf]),(natLimbs [0x1fd1,0xf411010200e0b1050ac9]),(natLimbs [0x1,0x102c0902104809028050,0x10ad1f20828820974150]),(natLimbs [0x5,0x80700841003809028050,0x11180047c2b8210502d0]),(natLimbs [0x741904c0f8200,0x780e02408084050502cd]),(natLimbs [0x380,0xb4150440500408080ac9]),(natLimbs [0x2c094150,0x4405000202c288820acb]),(natLimbs [0x2880e0210,0x50110025d0a0b1010acb]),(natLimbs [0x970150,0x44050a020820b1000aca]),(natLimbs [0x5a164460ea054160,0x44100380902805018010,0x24080ae080a10902d6]),(natLimbs [0xa21fc0,0xb0240801a054150480e0,0x240a004002b820824052]),(natLimbs [0x1,0x102c0901a044120240a0,0x14042b0207f162034010]),(natLimbs [0x2081d0641303c0780c0,0x38090202104400a202cf]),(natLimbs [0x640,0x902007815058100480d0,0x3801008080621d068051]),(natLimbs [0x1902c08815050120,0x4008a01d0380887804e]),(natLimbs [0x640b02605416040120,0x8280640e022285f804f]),(natLimbs [0x2282,0xf0640701a054160340c0,0x2801001fc092002c8051]),(natLimbs [0xa01901e054160,0x48007f028020b103804d]),(natLimbs [0x2b06406815058100,0x400a008282f20103804e]),(natLimbs [0x8a0641201e0,0x480d03008870b105028c])]
private def triD10Page41 : Array Nat := #[(natLimbs [0x1,0x901a0340c020bc0a07c8]),0xac280660207d038047,(natLimbs [0x8c1,0x902006815050120340c0,0x28010001c872002f8051]),(natLimbs [0x228280640801e054160,0x4012004020221d03804f]),(natLimbs [0xac19024068150,0x58120082a0217d03804d]),(natLimbs [0x1fc190200,0x70120340e021b00a07cb]),(natLimbs [0x200190440,0x901a0340e0217c0a07cb]),(natLimbs [0x701,0x902c00229038081f0289]),(natLimbs [0x8a08c1,0x902407815058120340c0,0x2800068285f0b07f8052]),(natLimbs [0x460640b022054150,0x300a008282b1fc2c804e]),(natLimbs [0x1902c098150500a0,0x22828829032002f804e]),(natLimbs [0x2b0a00,0xd01e0240a0807e0140ca]),0x35038082c0ac0a07c7,(natLimbs [0xae0700d02c070120,0x2408008204640c1f028e]),(natLimbs [0x2b0a00,0x801e02408a207e0040ca]),(natLimbs [0xa202c0,0x580902411032080a068a])]
def triD10 : Array (Array Nat) := #[triD10Page0,triD10Page1,triD10Page2,triD10Page3,triD10Page4,triD10Page5,triD10Page6,triD10Page7,triD10Page8,triD10Page9,triD10Page10,triD10Page11,triD10Page12,triD10Page13,triD10Page14,triD10Page15,triD10Page16,triD10Page17,triD10Page18,triD10Page19,triD10Page20,triD10Page21,triD10Page22,triD10Page23,triD10Page24,triD10Page25,triD10Page26,triD10Page27,triD10Page28,triD10Page29,triD10Page30,triD10Page31,triD10Page32,triD10Page33,triD10Page34,triD10Page35,triD10Page36,triD10Page37,triD10Page38,triD10Page39,triD10Page40,triD10Page41]
private def triH10Page0 : Array Nat := #[0x13702000100140000100,0x20000010010000010011,0x21101000002000000000,0x90002101182152000000,0x12200010240001010023,0x1020030100010101310,0x3520010100010101020,0x200000100040,0x1301100001000007,0x1011100601000001000,0x20070012004a11200,0x313010015211100000,0x1300300102022111111,0x10010002500000010100,0x43801001000002002000,0x21500230000004100010,0x11020120000110001,0x70000031222011000,0x62321300204101000,0x4000101210000000003,0x110100002103410013,0x10004001400100201204,0x15200000020100033010,0x120030230101010002,0x100001030200000210,0x1004300103011020000,0x10202000000010402000,0x360102100020000101,0x1003101100002103143,0x12000100000031011020,0x10312000111001,0x811431100000341200]
private def triH10Page1 : Array Nat := #[0x2008331210110021101,0x20001021000033002220,0x301000201200030154,0x23000000131003124001,0x30014101100013000502,0x10600220000051600011,0x11242110030122100211,0x21330301201062060620,0x510100000203100011,0x2211000002252602010,0x12400000083110001022,0x52121300122313102011,0x10100000200052002001,0x2000100313120110001,0x22500011001010070032,0x42021111000105012030,0x10110000031000030a00,0x10b11032120052221201,0x110001064120260100,0x3100001020001230021,0x51004014015000001220,0x150011001001110,0x14b72010300010000002,0x0,0x18905,0x0,0x50470000000000000000,0x358a4000072ae9b48,0x0,0x10231a09200,0xc9eb0000000000000000,0x4a5c285be1f988ad8ba0]
private def triH10Page2 : Array Nat := #[0x8b812047000017,0x0,0x18131556400000000,0x2c8319bcf0,0x0,0x0,0x0,0x3a0f400000000000000,0x0,0x44d50b4cc00000000,0x8a50c2f2855120,0xf39b8000000,0x9d400000000000038ca,0x19738000000002,0x0,0x0,0x765c80000,0x0,0x2d900000000000000000,0x17600000000078cd0000,0x5,0xe52300000000000,0x0,0x423c0000000000000,0x109280000000000,0x17894000,0x6b674a48000000000000,0x2600000000000015713d,0x40000000000000000317,0xa768000000007d287335,0x1,0x6820000151f200]
private def triH10Page3 : Array Nat := #[0x71d464fc00002ea9e000,0xb2e00000000000000000,0x30,0x6ae96838800,0x0,0xe3750,0x0,0x4e8ba0e6000038a24000,0x2,0x5946c00000000000000,0x0,0x4e1000000000d1480000,0xbc000000000000000015,0x1d38800004e00db350c9,0x0,0x1a4a800000,0xc0000000019420000000,0x1420,0x6e8af83ce58,0x0,0x0,0x6818518f363630000,0x829000000000064040,0x214300003c24000,0x0,0x0,0x0,0x3d45c0000000,0x0,0x189e40,0x0,0x54d98000]
private def triH10Page4 : Array Nat := #[0x0,0xe92300,0x0,0x46320000000022cca,0x0,0x1acf4741a000,0x0,0x8ba10,0x145a00000000000,0x1b8c3000000000000,0x3065c0000000000000,0x0,0x0,0x3d1fa0000,0x415c640d80,0x0,0x1fac812d90000,0xac688,0x0,0x0,0xa9800000000000000000,0x260680002c,0xd353000,0x6f270000000000000,0xca9cada541414e3d50,0x60000000000000000000,0x1266a000000003454,0x18f616aee000000000,0x0,0x72ecb0873a4df000,0xc5aa000033414c95a,0x141a900000000000000]
private def triH10Page5 : Array Nat := #[0x28bd400008e3c8000000,0xc348d88800000000,0x524c8,0x0,0x34bc4000,0xbd80000000000,0x34895c2590116800000,0x188810000000,0x231ba8dc0001e2de0000,0x38c9c0001969d8,0x0,0x0,0x297b60000000058cb0,0xd000018ff60000000000,0xa2738000000000000925,0x22140000000000000,0x32400000000000,0x3d147ab1300000000000,0x0,0x50b02ce4a700000b59a8,0x9000000000000000001b,0x1805,0x0,0x11559117c000000,0x0,0xcd2d0000,0x2078000000,0x7e896000000000000000,0x11f80000000000003d0d,0x529d9,0x73a300,0x4a28000]
private def triH10Page6 : Array Nat := #[0x0,0x20dcf44c8000000000,0xd78c000000002845000,0x2f040000000000000000,0x2685cbc0000000000006,0xf33e4d8b80000000040,0x635a0000253080000000,0x7dac8810d,0x8ec200004309800000,0x37220e5120000000,0x50d200000000,0xb2e4af800020af20aed0,0x181dc4261ed70800019a,0x0,0x12b32000000000,0x300ec0000000000,0x0,0xd02e80000025e0000,0xe7f300000000000000,0xaa1800000000000,0x26eaed9cbb6900000000,0x7,0xc7170119500000062b00,0xe92,0x2c057ce480000,0x3d9d543400000000000,0x0,0x14f391518c8f30000,0x0,0x82272000050954000000,0x1bd2e000000003d05,0x218bf6cedad6380000]
private def triH10Page7 : Array Nat := #[0x23083403a8195000000,0x25890000000000000000,0x0,0x0,0x3986c00,0x1b040000000000000000,0x2825c0000000000004,0x3193d8a8a00,0x0,0x4df6,0xe70b8b3ab5fcc0,0x0,0x0,0x64240cb8e00000,0xd14e6000000000000000,0x1329000001a0,0x94d080000,0x16c31000000,0x418f1af7000,0x0,0x51e1000000,0x0,0x807909cc000000000000,0x687900000000000000,0xe00001a637d0ccc53900,0xcaa432f900003909a240,0x164c50000000000000,0x0,0xfd0f0000000,0xf680003cad20000e3e4,0x7c0000000000001a35e6,0xa8509000069d900000bc]
private def triH10Page8 : Array Nat := #[0x1501,0x541b20cb354f58b58,0x13c2a60d600,0x58fab19af86ae000,0x4b29a8c008bf4,0x4bb400000000000000,0x0,0x0,0x18b4800000,0xa800000000000000,0x57390000000000000000,0x52ad00000,0x20ecc00005b8d000000,0x0,0x0,0x0,0xe0000e21f595d0000000,0xe900000000040b554a6,0x9e7580003,0xa90000000000f69180,0xd20a8000000000000000,0x0,0xc30400000000000000,0x0,0x3eb380000c5338000,0x28df86a6b00000,0xee2b000000000000000,0x75a240000000,0x33f06260000000000000,0xba8b7d7b7f0000429394,0x29b54000000004e86bb3,0x2000000000000000000]
private def triH10Page9 : Array Nat := #[0x2d9260000f,0x315f4000000,0x8560000000000000,0x0,0x0,0x0,0x358e80000,0x0,0x3948e000031c70000000,0x0,0x880000000135acf9f60,0x8369800000000a9abd0,0x7554800000000000,0x667f000000001550a,0x323c339ab24000,0x108300000000,0x55380000000000000000,0xc8eccb223,0x0,0x603700000000,0x617a00000,0xf68d8400000000000000,0x6bd1b843f4a5e0000351,0x0,0x0,0x22d0400,0x0,0x19ae00000881b6ab08,0xa000030f97b3488b4c00,0x418900001a49c037,0xfda000083e3000000000,0x5afcf0]
private def triH10Page10 : Array Nat := #[0x41ed8e74c00000000000,0x0,0x113e8000000000,0x0,0x32b45af4a44e80000000,0x2d0aa0bda000000003,0x408689715015e000000,0x1739d000,0x51ff6c39400000000,0xa2f2f1f9400000,0x27cd00000000000,0xe3990000,0x0,0xc5b4614f175f6000000,0x700b00000000,0xde17000012afe,0x28000000000000000000,0x1d5f400a4000038b,0x0,0x0,0x0,0x0,0xa9c000000005c7c00000,0x2133e8ccf7e5dd9,0x95b5bd61800019398000,0x0,0xce0000000000003466e0,0x45,0x32c6,0x1e3f700000,0xb1a0b701c4294000000,0x2720525ab5d940000000]
private def triH10Page11 : Array Nat := #[0x2d520,0x0,0x80000000068840000000,0x987a,0x0,0x1535b000010d80000000,0x1b43c000,0x341c00000,0x70000000000000000000,0x16534528,0xa8900005b101346221b2,0xf,0x4b45ebdc00000000000,0x84d8000127b701ae0000,0x3c8000225ec4b9641adb,0x81,0x0,0x0,0x5202de00000000000000,0x6b4e00000000000001f4,0x1655b0000,0xe4f70,0x36e7000,0x8f30000,0x8564c64662f20,0x1d7400000000951380,0x457cc00000000000,0xf057000006965ec61,0x1e9f800000,0xa84ce0000b9dc8000000,0x5e43,0x0]
private def triH10Page12 : Array Nat := #[0x806400,0x0,0x4de2,0x0,0x5518ab8b400000000000,0x0,0x70a780000000000000,0x0,0xa27c000000000000,0x0,0x580002b3a00000000000,0x732580002afb60000e1a,0xf9f550aa800000000,0x40ec4cbcc0,0x80000000000000000000,0x1e45e000078a8,0x0,0x2b4e8b45600,0x0,0x1c6ec,0x2fdc0,0x5262e47de8c330000000,0x1a3bbf1d0,0x1f64000000,0x6ae459a4e00,0x1f589000000000000,0x48400000000000000000,0x20,0x0,0x72c08000000000000,0x10000000003873800000,0x803e8000000000000094]
private def triH10Page13 : Array Nat := #[0x98a00000000044f0,0x173d85c000000007ddc8,0x96,0x41d400005152bc13a000,0xf3400004c5e8000392b6,0x3c,0x4e0f800,0x3c1800028bd600000000,0x7e0000000028d2600000,0x2046b06,0x428e80000000,0x2de60,0x280f00000103000,0x39cc6819f8d04000,0x69600000000000000000,0xed2e3aabdb038c,0x0,0x8c660000a12a0000,0x2e00003979c0000f9d88,0xbda10000000000000ca,0x6ad771a6a000,0x157893596000000000,0x0,0x4017000,0x0,0x4cae5600003065e0ab90,0x88,0xea1c0000000000000000,0xb3df80001,0x0,0x339ec0000000,0x70d04290000000000000]
private def triH10Page14 : Array Nat := #[0x4,0x4384eef3800,0x1160,0x21a6ded3200000,0x0,0xc1c4000028bd80000000,0x0,0x0,0x0,0x0,0x49bc8000000000,0x0,0x0,0x46800000000000000000,0x6ad87ca106101361b92,0x65bd000,0x21e0000000000000,0x1b1b60,0x0,0x0,0x185fe000000000,0x7590c0000000000,0xa9e90000000000000000,0xcc600000000000000000,0xd800000000000000003c,0x159800001e614000056b,0x2502000,0x14f280000000042a40,0x40000000000000000000,0x8f6,0x7c0000000000000,0x42784bd5000000]
private def triH10Page15 : Array Nat := #[0x0,0x31778000000000000,0x0,0xc0000000000000000000,0x8337751400000000396c,0x6,0xedcb800031558000000,0x1a12000051d8c0000000,0x27e46d10000000000000,0x8000189b60000000019,0x41058000000000000021,0xeb12200000000000000,0x317a5019c6,0x0,0x0,0x0,0x7714d800000000000000,0x16100a66,0x9f600000000000000000,0x18,0x0,0x0,0xe26e00000,0xce8e000000,0x8c70000,0x38a9c,0x0,0x206b8000000000000000,0x0,0x427a00000000000000,0x157c3000000000000000,0xd400000000000000000]
private def triH10Page16 : Array Nat := #[0x521d80000,0xd9326934f40000000000,0x7b27c0000aa1b727,0xd6562c0800000000,0x7ca50000000000,0x2798c0000bcf3ee9c000,0x2c058000,0x9400000000000007e780,0x5cc6000000000000034,0x1c260000248d6000,0x0,0x18f1800000000000000,0x0,0x3016400000000,0x22e780000000000000,0x40000000000002069a00,0x58c4dc1f,0x324080000,0xe1018b855c7c3b000000,0xe61f101,0xc009c018000000000000,0x17784,0xa35600000000000,0x1563f5ac24c318000,0x0,0x0,0x0,0x1c1970000197340000,0x7000000d08f26402f500,0x1c42d6501c441fdb,0x66c00ffc000000000000,0xf]
private def triH10Page17 : Array Nat := #[0xa0000000001ee8000000,0xc47d6454000062b1dd0d,0x4c000000004b1200001,0x60,0x7e03c00000000000,0x10222,0x80cb88eb100000000000,0xee2380000b1,0x93a2000000000000,0x724187108ab7930950,0x1446800,0x0,0x1357e0000000000000,0x693440,0x208c1e7c30000000,0x6aac0000000000000,0x59d94000000000,0xbc0200005d38893fc00,0x599e0000,0x208900000,0xdb0f71cb6a0000000000,0x1ab69205,0x2b90000000000000,0x92784842672738d76960,0x338de0000533400001c4,0x1b000000ebb100000000,0x180001f61a000000007,0x75,0x276b000000001d4ac000,0x562c1500000000000001,0x15,0x229795bbf008e800]
private def triH10Page18 : Array Nat := #[0x28e40000,0x57bc00000,0x1e326000000000000000,0x4ce00000000000000000,0x38295d8c307000000002,0x3184556c6b258d2,0x82148000245584658000,0x0,0x1abd800000,0x68dd000,0x416b8000,0x14e0,0x0,0xf33cb927c0000000,0x1ec690000000000000,0xd28800000,0x4e4b0000000000000000,0x2053,0x2981000000,0x0,0x0,0x1f873640000000000000,0x800000000abd600002f,0x16c5e827,0x4b100000000000000000,0xd,0x90c2000050250000000,0x0,0x0,0xc57c00003d17128df00,0x309ae000,0x265440000]
private def triH10Page19 : Array Nat := #[0x3e70a87a90000000000,0x5020bb617b96c0c48800,0xf27429670000,0xb5000000000000000000,0x14adbe2,0x24c612000000000000,0x16461000000003,0x8800000001e5e4000000,0xe1fc0000000000000e34,0x0,0x84000000000000000000,0x247,0x188b900000000,0x0,0x0,0x0,0x331c78c4a,0x19bc0d04e6fc0,0x39ccc000048ccbb07800,0x25fe00007086,0x461a00000000000000,0x0,0x0,0x8158000000000,0x1e798414a80,0x0,0x0,0x34908000000000,0x328900000000000,0x3b645b80924e10000,0x189161b288,0xdf079800000000000000]
private def triH10Page20 : Array Nat := #[0x47f20000183240000eb9,0x1,0x2d5b5ac5b0000000000,0x4a1b854f600000000000,0x66300003c53307d40000,0xf03c0000802f3,0xe0000847b80000000000,0x3d61fb22,0x79370,0x0,0xa53d0000000000000000,0x21c8c38c,0x740000000048cac00000,0x28f1295,0xa8d00000e78000000000,0x853030c000000006b559,0x93,0x0,0x0,0x331a5400000000000000,0x7a2,0x25a5c00000640,0x761c00000000000000,0xee0700000000000,0xc4ef000000000000,0x28d7a0000536900000,0x0,0xb3ba0000000,0x0,0x5273c00000,0x0,0x4f8a000060418000]
private def triH10Page21 : Array Nat := #[0x0,0x0,0x64f60000000000000000,0x1,0x1168000000000000000,0x429d000,0x0,0x0,0xec53102b80000000000,0x0,0x46000024e58,0x1e9a0a3ba80,0x212da0000000,0x0,0x0,0x0,0x0,0x42b8,0x80c06a2c00000289700,0xcc7f0000000000000000,0x1,0x4e8b5c00000000000000,0x840e000034ebd6e,0x65c1,0x0,0x1c437000000000000000,0x76f6e1d500007a4d8000,0x24800000000000000003,0x338afc89f00001b,0x1b72e000,0x0,0xae000000000000000000]
private def triH10Page22 : Array Nat := #[0x6a5f0000000000c,0xa85f01a2000000000000,0x616200003,0x928e0000385cb21d800,0x10d140000000,0x385500000,0x24efc0,0x1f58a0000000,0x0,0x107500000000083b40,0xb6d1600006055c000000,0x9550c5098000196d,0x2ac0000009a000035a78,0x20,0x5c18400000000000,0x1d998,0x0,0x1f478000000000000000,0x29793361900000000,0xe8800000000000000000,0x50000000000000000039,0xc2be0000000006ae,0x0,0xd338c800000000000000,0x80000000000000000451,0x8d680000795e00005bcc,0x130000000028491816b9,0xc000052e30000000010d,0x3309a150,0x0,0x0,0x76318000258d80000000]
private def triH10Page23 : Array Nat := #[0x0,0xa20000e2cd80001a7160,0x28b9445ed00002f4430e,0x3462a000000000000,0x0,0x70000000000000000000,0x713e4126f928,0x7d0c2050000206f80000,0x24,0x685956f2a837e0000000,0xe6690000,0x1439e00000,0xe0000000000968000000,0xb614a64e000040fe8134,0x1829,0x0,0x1d89800000000000,0x77c00006285400000000,0x3aa410000000002074b6,0x18eec000000000000348,0xb2ac0000a4b41c678000,0x6,0x72b7a95cc00012b6600,0x349f000000000d4a4000,0x1c200000000000000000,0x7e660a3711,0x0,0x140a800000000,0x1e0e10,0x0,0x4cf500000000,0xfdc000129b9000000000]
private def triH10Page24 : Array Nat := #[0x59,0xe5c4000,0x1c619,0x4297800000,0xe8036000000000000000,0x253f579f4000040c0,0x980838c000146b4b63b0,0x3cc2b4963f3,0x808500000000214fa000,0xd503f09bc0000,0x1d1530000295500,0x5171400019c21826c800,0xc2320000,0x0,0xe00005578812c8000000,0xc79a1c9975f500002c96,0x1004e0000000018bc8,0x59e8540e9fbda000000,0x144980000000,0x0,0x0,0xa4e08e008edcd9313000,0x1f00000469f000000e9,0x4,0x299bc0000000000,0x0,0x34c00000,0x0,0x14c2200000000000,0x0,0x44000000000000000000,0x429358e4a5920fb64964]
private def triH10Page25 : Array Nat := #[0x5409e55272720000200f,0x32ebd,0x0,0xa1548000000000000000,0x0,0x180de0,0x1e8d8000000000000000,0xc291000049a0,0xcc988d1f665e4e200000,0x159de000082,0x0,0xbea00000000000000000,0x1fbf7464a000024,0xaf000000000000,0x1980c00000000,0x69470,0x0,0x59270000,0x6000aac4c58000069a84,0x5f05800000000000002,0x68c0400012853000,0x0,0xfd1d00000000000000,0xc3da00000000000,0x302f0000,0x0,0x343f8000000,0x3aa394faeecfc0000000,0x2a28ad4d4,0x0,0x56834000163140000000,0x39a00000000000000000]
private def triH10Page26 : Array Nat := #[0x8f000000000000000009,0x13e79a3c57914c7,0x0,0x0,0x0,0x0,0x0,0x13584dcd28a45c03200,0x40000000000004975000,0xfaa598cf,0x50c98,0x0,0x5678b1e498840000,0x7a1380000,0x66400000000485080,0xb243000,0x6336,0x4a0000000000001e8930,0x9c,0x0,0x0,0xe9c0000000,0x84028000095320000000,0xc9c0000000000001e9bf,0xac088000016ef0,0xe427bb2cc00,0x0,0x0,0xc00000302fd01c000000,0x59a2c00008ba,0x57c82ab000021a064acc,0x3970c8]
private def triH10Page27 : Array Nat := #[0x0,0x0,0x66b60,0x0,0x116543c8b45674000,0x0,0x7ccc800000000000000,0x572d0000146e2000,0x3573e0000,0x623d400000,0x24ed8000000000000000,0x9bb40000000000000000,0xb6000000000000000005,0x213c5896a12,0x5104c0000000,0x127140000,0x80534843ed0000000000,0x198404994250293dc24e,0x0,0xdd0000400980c3c00000,0x3a18600000000000009b,0x186e00000000008a2,0x614cbd00000000000000,0x75,0x20f4800000000000,0x10a2000000000,0x1074aee640,0x0,0x185cb00000000,0x0,0x70000000000000000000,0xeb5c3e2d80003d67083a]
private def triH10Page28 : Array Nat := #[0x1,0x41ef00,0x62920000000000000000,0x0,0x3b00002ab80cfce00000,0x214722d18000000006c,0x399b8589747380000000,0xe09300000,0x0,0x0,0x0,0x69811964554042800000,0xc33a0000008,0x0,0x0,0xf550731ac0000000000,0x5caed0a2e4e98000,0x0,0x1cb728f5e30140000000,0xd24429c,0x1645c0000,0xd300000a9dc000000000,0x1cb,0x0,0x138000000000,0x0,0x0,0x371820000,0x1380000000000000000,0xd416000000000000000,0x331b0000,0x0]
private def triH10Page29 : Array Nat := #[0x0,0x29e,0xc93ba5000010fcc0000,0x45954272ca000000001a,0xa1d540000000014e6a1e,0x3ca00001797e00005e3b,0x79e6480ac00003,0xa4a000000000000,0x0,0xa3400000,0x0,0x0,0x22f026cc79607,0x146ab10c800000,0x99fc000000000000000,0xcd1d8000,0x0,0x0,0x0,0x0,0x0,0x6c0a8000129130000000,0x60c800000000a6b220b4,0xfe0000133e49814b3b84,0x4ae3000000000000142,0x19c3d0000004b8000,0x60d6000000000,0x542a6800018aad000000,0xc3c0aa5e785ea0000027,0x725ac00000000,0x1fbf300000000000000,0x1a93000]
private def triH10Page30 : Array Nat := #[0x161cc00000000,0x2800c0000000000000,0x0,0x0,0xdb1d447a000000000,0x4dfa800000,0x80000000000000000000,0xf60000352d2e7b921ce,0x22000000000000000008,0x104,0x824500000000,0xb7ca0000000000000,0x0,0x3a22c00000000000,0x1b980000105660000,0xdc466500000b20400000,0x1aca300000000145,0x0,0x0,0x0,0x0,0x0,0x196e40,0x1a2bb0000000,0x72394000000000000,0x5b888000179ac00000,0xe1a400000000000,0x0,0x6dc0000ebb5167d00000,0x72,0x2c1de0000000,0x0]
private def triH10Page31 : Array Nat := #[0x0,0x3e6e41394000066bcc00,0x3d79e000000000000,0x0,0xe0000000000000000000,0xa5c8e7a979e,0xb033ac2640000,0x0,0x2344000000000000000,0x97652c1fb8c60000f14f,0x241d0000132d200005,0x1c1ef000000000000000,0x0,0x0,0x1178e26cf637c80,0xf3020000000000000000,0x36616277800000000,0x764a400000,0xc869ccbe100000000000,0x69ec0000000000003f1e,0x3,0x13bf900,0x0,0x0,0x6247000000,0x80000000000000000000,0x24ec40000b555,0x0,0x60000000000000000000,0x1a467667188f,0x0,0x50bb400014109000000]
private def triH10Page32 : Array Nat := #[0x0,0xd9db0000000000000,0xac00000000094b7c7fa0,0x3b1ee000000006a2bbe6,0xda1c0000000000000000,0x853a0980000000000003,0xdc57bb9a0c0000000072,0xeb7f76356c4a80001e4a,0x322873a60,0xc657920f80,0x0,0x496bd422686890000,0x0,0x34d4000022404000000,0x0,0x0,0x0,0x76b5800000000000,0x3283ad22c203a0000,0x24b88a8c000000,0x8deb00f743b38000000,0x340000000000a4cc8000,0x51e4b,0xa97d00,0x3a7dc000,0x79dd800000000,0x147220000497440,0x3142f4fac00000000000,0x88c000000001a2760000,0xcad580000000000004,0xe0000000000000000000,0x317000000001cb1]
private def triH10Page33 : Array Nat := #[0x32df4,0x180720000000000,0xa6008000000000000000,0x10526,0xb63694242280000c3040,0x3d6,0x72b894da000000000000,0x5a800000000000000002,0x48b740000000085,0xe6350000000000000000,0x1,0x47da2ec7f1d846000000,0x2ced40000e60fb04,0x61d000000001ac278487,0xe08431000000000441c9,0x25494cc,0x8fc60000000000000000,0x3,0x64af000000,0x0,0x0,0x1acb400000000000000,0x1a23c44b00000000,0x83d2eb6c000000000000,0x3af340000000000001,0x423d000000000000000,0x0,0x6d40000000000002b33e,0x6800000000000028977c,0x52582b3,0x132fb0000,0x9392d06e78f1200000]
private def triH10Page34 : Array Nat := #[0x1291f72b180000000000,0x0,0xdc400000000000000000,0x2adf800000000262696,0x0,0x849f3969107d2aac6,0x6dc9000000,0x0,0x144373cdc0db10000,0xd4000000001c706f1ed8,0x49,0x0,0x6b40000000000000368a,0xdc000000003597919cc6,0x30534a1e2000063658b4,0xcd14c94fb60f,0x4d000000000000000000,0x79c00000b,0x0,0x0,0x58000014180000000000,0x40a4d8ad000000000097,0x0,0x46000000000000000000,0xdd988000075e18000040,0x142c9b19de8f8,0x0,0xc068000000000076900,0x236500007cf100000000,0xa340001,0x0,0x10fb8000000000000000]
private def triH10Page35 : Array Nat := #[0x0,0xa3c500000000000000,0x40000c01e90412c86a00,0x3e9a,0x150320000000000000,0xc8000000000000000,0x960b8000000000000fd1,0x100ed,0xcd37800020cdc0,0x19496404700000000000,0x0,0x74000004c1e891500000,0x1c4afab2ec5,0xf787b414311400000000,0x2ea0000000000000,0xfce86943000000,0x0,0xc178,0x50a8800000000378a0,0x482d4000000,0xa9ca0000000000000000,0x978850f080001,0x385ec00000000000000,0x6ad468160d38c000,0x304a546780000,0x7567790000000018f960,0x129c60000000000003c0,0x295a,0x3580cd00000000000000,0x215f6000081,0x0,0xa773de1e00002d71c]
private def triH10Page36 : Array Nat := #[0x0,0x386a0000138f10000000,0x147ca0000,0x0,0xd08060000726b8000000,0x1006,0xf200000bc09000000000,0xe23900003c,0x0,0x0,0x0,0x366bc000000000000000,0x0,0x0,0x0,0x40b4992340000000,0x0,0x1f8338cc90000000000,0xe5c5800,0x29f,0x43819102b13e66800000,0x16148000042e9a9,0xd36300000000,0x1c400000000000000000,0x61b601,0x1840177fe000,0x0,0xc8000000002ed1c00000,0x592e000000003c2,0x722000000005105,0x4c6c0,0x1209100]
private def triH10Page37 : Array Nat := #[0x515000000000,0x1008adb7d0000167d0,0x1000000000718d800000,0x32c15c05cc4bf5ac,0x2590000000000000,0x14f380000000000000,0x0,0x0,0x0,0x926a80,0x51fa8000000000000000,0x0,0x3b9bc0,0x184f1c395f59c8000000,0x3867263d000007032,0x95000000000e020c0e88,0x4cc000144a41c,0xd687000000000000,0xfd00000a1e3800000000,0x24d10c,0x61628000127da0000000,0x6a2f00000000000a3,0x203ba00000,0x126600,0x3ebc8000,0x0,0x11164000000,0x0,0xa2d50000312600000,0xa0a3299e278000000000,0x49d3e78,0x0]
private def triH10Page38 : Array Nat := #[0xe780000eca900000,0x0,0x0,0x115f5000046bf40000,0x84c53507ef0000000000,0x36960000071de48e,0x109b1460000000000000,0x208900000b,0x316fc000000,0x0,0xa1b39180000000000000,0x243600000000031,0x8dc80000000,0x157a20000,0x818e718d2421a0,0x3c26e0000000070f0400,0xff00000c2a1935e0000,0x78c9e33d9,0x0,0x298a69a1a000,0x0,0x3d2d160520000000000,0x5880f858437a2a229800,0x1ae80000973200000000,0x3,0x85b2a9f38000000,0xe263e5820000,0x7ca0000000000,0x5f19400000e20f000000,0x585c40000000072c,0x90300000000000000726,0xd7350000000000000e]
private def triH10Page39 : Array Nat := #[0x0,0x8b684ca2426033218000,0x48d100000000000004,0x90000000000000000000,0x1201,0x0,0x98000040090000000000,0xbcef833,0x44a00000000000000000,0x392f80001c82a1,0x0,0x0,0xa0bc7080000000000000,0xf00001732fe253357a71,0x6d2,0x3ead00000,0xc2000000000af9c00000,0x2c01800000000000020c,0x27cc0000000000007708,0x4,0x2ad140000000000,0x0,0x0,0x84e8000000,0x1e5c00000000,0x12505c5be00000000,0x115c80000000089880,0x195a200,0x87100000000020104000,0x1,0x311ec0000000000,0xf5f236c1c00000000000]
private def triH10Page40 : Array Nat := #[0x3a77c636b,0x687e800000,0x1e35400000000000,0x0,0x0,0x3f9e6000000000000000,0x6215000000001199,0x2c714,0x0,0x3201c000000000000000,0x5ed0d101800000000,0x9dd680002027600000,0x20000000000000000000,0x5a777530,0x1831e0000000000000,0x7cdcc000100fe000000,0x1d078000000000000000,0x0,0x422500000000000000,0xbbc9be0f62de800,0x18b0500000000,0xd1db0,0x14528000000,0x2c64a000,0x0,0x4a9600,0xde4800000000c206800,0x0,0x10d9000000,0x9141e9908000000,0x35fd4000,0x0]
private def triH10Page41 : Array Nat := #[0x41a3000000,0x23800000000000892000,0x0,0x0,0x0,0x0,0xa204cc0d0,0x968a18e240000000000,0x8d7e000,0x2574c,0x0,0x0,0x0,0x0,0xa0000000000000000000,0x917e000010dc,0x0,0xd4f600,0x0,0x120c5,0x0,0x0,0xcdb800000000bcee133f,0x26e080000000000002,0x0,0x0,0x2b508,0x1886dc68f0000000000,0x80000000000005590000,0x12aa8000000002198,0x6eb62080000022000000,0xb090000000000001e3]
private def triH10Page42 : Array Nat := #[0x0,0x0,0x1e3ec846800,0x0,0x0,0x0,0x14e2000000000000000,0x3987c000000000000,0x72f8d5c0000000000000,0x90,0x0,0x0,0x2400014446db93000000,0xf394e593524ba23,0x1838d0000,0x318f400000,0x1446600,0x82e8000000000000,0x2640000069c000000000,0xe58d30000169ee000010,0xd1b,0x0,0x3a12800000,0x0,0x182d4000000000000,0x2de140000000004e70,0x0,0x38504000,0x184126e131009614c6,0x0,0x4b1dc00019c890000000,0x9700000]
private def triH10Page43 : Array Nat := #[0x824380000000000000,0x1f9d400,0xb66f000000000000,0x0,0xd8000000000000000000,0x452,0x243c00000000,0x0,0xdb6d0000000,0x270e00001e118000,0x0,0x20000000024066000000,0xe3309b64000000000a5d,0x3b37bcba000000000,0x8588cc00000000000000,0x8000180920000b04b78b,0xa56800000000b943e005,0x325c80003986523797,0xb7e6000000000000000,0x0,0x3cb39aaae000000000,0x6015400000000000000,0x0,0xbfc00000000000000000,0x80378c0000000000000e,0xd9,0x23a40000000000000000,0x4e566b3000001,0x3276a000000,0x22e600000000288b0000,0xd560000b3a59aff80000,0x7df170]
private def triH10Page44 : Array Nat := #[0x69fe4000000000000000,0x1e4,0x48c1608000000011b9f0,0x298bc0001b3,0x1556e000034cc4000,0x5bc200000,0x2ca440000000000,0x28d9000000000000,0x4edc5a7407a1181c0000,0xf600000000797e274db0,0x112,0x0,0xd38000048236a8f00000,0x3a0780001a2b0bd,0x0,0xd7589270000000000000,0x83f20000000034,0x80000000000000000000,0x8407,0x0,0x75b6c000000,0x82ee80000000,0x86cc7a0000000000000,0x0,0x225f0000097bd000,0x14e21123147800000000,0xe80000730b8eca40001d,0x4000000000c2c800014d,0x4b2,0x996f1845f20000659b8,0x800007a64b0f58000046,0x2da3ce7d]
private def triH10Page45 : Array Nat := #[0x0,0x0,0x800028fcc000015d6800,0x326e,0x0,0x0,0x0,0x124a9fb5700000,0x42d880000a474000000,0x81e3000,0x20a00003a62400000000,0x6000007c2f800028e710,0x72290000122,0x1a22100000000,0x1312c0000000000000,0xb0000000000000074a00,0x618,0x636e2190000000000000,0xfa48de00000000731ee3,0x88f200000000762,0x39e80003c34200000000,0x600006618400000000e,0xea17d0000000000000a1,0x94f00000441b80000f52,0x320300000000000002,0xab0d14f300,0xd4e00000000,0x2528bdba9,0x5274c00000,0x6b9500000000000,0x0,0x4b800000000000016060]
private def triH10Page46 : Array Nat := #[0x123f0c3,0x46a200005a2c40000000,0x496400000,0x0,0x19a4a0000a3c6800,0xd9b00000000000004678,0x1889200005,0xf8f4000000000000000,0x236e80000000,0x20c000000007b784aa38,0xec0d08ffc5f2fb,0x134ea000,0xf07482a7000000000,0x1c75300007db66cbb80,0x0,0x0,0x66000004efc000000000,0x737f00002d510000081,0xa1c6b22d800000000000,0x64a00000000000000001,0x1400f0000000023,0x3c6ee00000000000,0x26188000061fd0000,0xa2000000000000000000,0xe039880ba800000001a3,0xa21188da6d62,0xd6400000000000000000,0x532dc0000000000007a,0x0,0x12dba0000,0x0,0x0]
private def triH10Page47 : Array Nat := #[0x34cebc77df2028000,0x37638000000000,0x511fb66edc0000000000,0x3b1740001411,0x27f40000000000000,0x0,0x0,0x0,0x4e000000000000000000,0x909a800000001a2,0x0,0x64400014790000000000,0x19e200000000000000a,0x4924f786000,0x3b2a800000000,0x50000000000000000000,0x70874c4,0x266c00008b0f00000000,0x29884000000006,0xf329980003020e2c7c00,0xece100000000010f2e45,0x6227000000000,0x12fb00,0x2a4e800003ab10000000,0x10a310000,0x8100000000000006a490,0x1aa,0x0,0x0,0xb00001382a0000000000,0x82523e3,0x69b88000000000000]
private def triH10Page48 : Array Nat := #[0x0,0x80000dd1c00000000000,0xda58000000000000585e,0x4d1980000000000000,0xa0000000000000000000,0xeae7000069e080000622,0x68706e4022db80000,0x1f8d5f168800000,0x41450000000,0x0,0x0,0x2d2e80000000000,0x722c0000009b0000,0x19347258e000000000,0xa20000000000,0x840d0000000000000000,0x64ce800000000,0xb081b4000000001c3c40,0xc6,0x66ef,0x2664000000000b26d8,0x4000000001879c000000,0x3e80868800008b9,0x0,0x8b1041ca30e0c11b80,0x0,0x0,0x30ed8000000007a3a0,0x0,0x56200000000000000000,0x7c57d2000060dc61ac5,0x104a580794474d9c29a8]
private def triH10Page49 : Array Nat := #[0xba320000230080000833,0x0,0x4110800000,0x93c900000000000,0x0,0x0,0x3c81720a800,0x4e4340000000,0xa200000000000000000,0xd,0xdb25000,0x0,0x42694000000000,0x0,0xec760000000000000000,0x1,0x78000133e20000000000,0xfa5354f,0x6f8b1878000000000000,0x0,0x0,0x5596000000000000,0x6dff742eeacad00000,0x695400,0x6bc8000000000000,0x0,0xc275de00000000000000,0x197,0x1180e0000,0x38b18e0280,0x56ca8000000,0x0]
private def triH10Page50 : Array Nat := #[0x3d400013bd8000000000,0x68000000000000f58cbb,0xb0d68000000000000631,0x1f29bb09f43a8,0x27e8000000000,0x400000000be248000000,0x3b40,0x0,0xd27700000408a000000,0x0,0x0,0x608edf81880000000000,0x1c733f1,0x2f780000000000000000,0x21a380000000000000,0xd48c80000000000,0x0,0x0,0x7587819caa214000000,0xa06160bed168ea872000,0xb570000111054bfe0000,0x722140000c,0x1a32d00000000000,0x2222,0xe400000000169fc00000,0x50000374580001d2e1b2,0x3da83eb35471,0xb9800000000000000000,0x9c00513a000028,0x970740001218c0000000,0xd580000000000000032e,0x10c8c0b363]
private def triH10Page51 : Array Nat := #[0x3c6034e480000000000,0x13cd000000000000,0x0,0x0,0x0,0x3d3b80000,0x880000000000002070a0,0x800000000000062fbbc0,0x514c,0x14000000000000000000,0x23,0xa2c1800000000000,0x521400000,0xa5020880000613c40,0xeee90000000000000000,0xb000000000000054ec,0x155d40000f,0x20000000000000000000,0x1f6f80000168c38ac,0x827a000000000,0x280001f55fd378000000,0xb4c,0x0,0x5c8cb500000000000000,0x2046ca08b515d1991219,0xce87991c8b1d133b0000,0x2888e00009326a,0xc00000a9800000000000,0x206f0a7c,0xbad50000000000000,0x29435c20d0000000000,0x73320000000000000000]
private def triH10Page52 : Array Nat := #[0x0,0xe2c880000000000000,0x5f060000000,0xbc36659f78eb8000,0x3d8214505000000000,0x46280681ec0000000000,0xe2da0000311978ade808,0x8080000000000000c1c2,0x12b750000000016e62e,0x6b11400,0x10848000000000000,0x3ae000000000,0x18bce000000,0x0,0x2cc000095c6000000000,0x4ac40000000000000b,0xaa830000000,0x0,0x0,0xa0000000000000000000,0xd71e00000000716de897,0x123e700001850d,0x0,0xd4ea0000000017644000,0xf8560000,0xe0000b6450000000000,0xbd0f0e920ae97b89855a,0x1c8896d78ab19,0x0,0x620a40000000000,0xc25c0000000001028000,0x89bb63d2aef780cef]
private def triH10Page53 : Array Nat := #[0xd0255ccf0000000000,0x0,0x5732c000000000000,0x56c98000000000,0x501580000000000,0x2c2680000000,0x20624,0x5e04000001629000000,0x0,0x1d2ba0000,0x325d1100000000000000,0x18139c8,0x1ba,0xe382612596000000000,0xde,0xd98e000,0xa7a70000631380000,0xc9ad0000000000,0x0,0xbcb80000000000000000,0xe36c997b800000a3b9,0x0,0xe6ca000000006a23c000,0xc0c100000c4f1,0x1892d12a880,0x85af8000000000a79000,0x13014b92c0000,0x0,0x40000000000005212000,0x43bc000000002644,0x0,0x1904000000]
private def triH10Page54 : Array Nat := #[0x0,0x60d175c838c800000000,0x2c,0x0,0x166800011a3200000000,0xbd970000000000000f,0x116e200,0xdd1c80000000,0x125d8,0x0,0x4f440000000,0x0,0xc7a20,0x50c28000000,0x2b240000000000000000,0xe6800000000000000004,0x6000000000000000ec60,0x1838,0x923e8b25c0000,0x0,0x1894e0000000,0x632e40000a8360000,0x203680000000000000,0x0,0x0,0x69b50,0x202366196000000,0x0,0x19f4400012269,0xac0000403f0000000000,0x80001e40600000000088,0x59d29ef9]
private def triH10Page55 : Array Nat := #[0x0,0x0,0x50085fec24bb8e84000,0x1,0x1c00a0000000000,0x0,0x278a367fe0000,0xcbb7ca1c0,0x0,0x1e527000000000000,0x0,0xb8000000000000510b80,0xa45,0x7d500000000000000000,0x14d03000049e8c00019,0x0,0x0,0x52000000000000000000,0x5000059d264e38ea9f43,0x4728c0000e48,0x23d631bd800000000,0x49960000402c000000,0x14e8600000000000,0x588c000000000000,0x670e400004c2f0,0x581a0000000,0x0,0x6984a7a0000000000000,0x9940000000005c,0x2995000,0x69418a8b00001e771,0x80da956c80002766a0]
private def triH10Page56 : Array Nat := #[0x3d2fe000000000000000,0x78c2bc6b0000,0x12d0900000,0xe8ba00,0x0,0xa4c00000000000000000,0x9,0x4252b746400000000000,0xc5b80000000000000000,0xb8a56500000000000005,0x14c,0x0,0x1868700003303c,0x72de00001c7f02de680,0x31a30000217cc0000000,0x14504,0xe13d00000000000000,0x374c800,0x0,0x3d43a000000000,0xe68d00,0x0,0x994e,0xf463800000,0x80000000128c6a895800,0x1f0200001477fa23f,0xa100001087000012b3c0,0x2857e5d3ed191db95bfc,0x158b,0x0,0x10654ebe2000000,0x0]
private def triH10Page57 : Array Nat := #[0x0,0x6655fe8d8000000000,0x113bc00003a6f400,0x2061b874000000001133,0xda04b12aa14487b00005,0xd2350000000000000ca,0xc8d70988988ea055,0x0,0xe47e0000000000,0x80000000000000000000,0x3c611e89a0165,0x0,0xa0000813100000000000,0x6973a284,0x760af9b14,0x0,0x149d60000000,0x0,0x0,0x3da7000,0x1c900000000000000000,0xe0f283fc5a6cae100002,0x31170000000000000f4,0xabc5fe6eb4d880000000,0x2d0c1,0x9c000028210000000000,0x5174c000075fb2388962,0x0,0xec000000000000000000,0x3b,0x970a0000000000001102,0x826d15c6a054b]
private def triH10Page58 : Array Nat := #[0x18000000000000000000,0xf9c,0xabe98000000000000,0x1d51a0,0x80000000000000000000,0x31d7,0xe98000000000000944f0,0x9f4168000297882af5fc,0xd2,0x0,0xfdb96400000000000000,0x13,0xa994,0x0,0x0,0x0,0x50bc4,0xb29f5400000000000000,0xf3f,0x734ac00000000,0x0,0x40000000000000000000,0x24ac06120000e0157715,0xb643d,0x0,0x804a80003568c000,0x0,0x0,0x80000000009310000000,0x60e480001d976f25f,0xe800000000000017c170,0x2000084c180000363fac]
private def triH10Page59 : Array Nat := #[0xd62a000000000860f548,0x58c42,0x1800000000e99d3dbc80,0xa1a139ab34bc20000a17,0x294dc0000,0x1d6cf0000717c400000,0xc0000000000000000000,0x103ee000000004a54,0x4ebc00000000000000,0x485740000000000,0xcaaa00002ad9a000,0x0,0xfa6c800000,0x0,0x0,0xad000000000000000000,0x62,0x0,0x88400000000060a00000,0xa175eaac0000000029,0x0,0x0,0x0,0x40000000000000000000,0x1018194ba4079,0x7211dc2c1e200003e6d0,0xa0000000000000000040,0x396,0x347512b3e89000000,0xaa3c00005a1fc0,0x10284000000000000000,0xd398000297d000000000]
private def triH10Page60 : Array Nat := #[0xa,0x337b29758000000,0x0,0xeb5d212000000003b378,0x392aa0000000051,0x0,0x90d9d1b3800000000,0x789f400000,0x0,0x0,0x554dc0001013a00000,0x100ad00,0x0,0x836d000000000,0xb4a0000000000,0x0,0x5ea98000000000000,0x15998000000000,0x55db00002922200,0x12929000000000000,0xfc000000000000000000,0x228bc0000b3b7fe8262,0xa45000000000000,0x0,0x10000000000000000000,0x6b,0x7878,0x2c48c54be00000,0xc0000000000000000000,0x1e7f,0x0,0xc4000000000000000000]
private def triH10Page61 : Array Nat := #[0x4229c0001698c000050a,0x4cc00002147a00000000,0x39e00000000000006,0x14fe88c8c000000,0x0,0x24000000000000000000,0x172f800000000000073,0xfc9d000,0x209160000,0x44000000000000000000,0xf06a00001fa,0x93eb00000000,0x1d93a000000000,0xf00000000356de000000,0xc64,0x69c305be3ee000000,0x0,0xfe0cf8c3a0000f1d7800,0x10094757e,0x0,0x0,0x0,0x6800000000000000000,0x1ac467b1628,0x0,0x51600000000000000000,0x10359edcc00000,0x2e900000196400,0x0,0xf1800000000000000000,0x9974000000000000092,0x157b000000001ce02000]
private def triH10Page62 : Array Nat := #[0x0,0x849da432b5e900,0x6a9c8000000000000000,0x114a800002cf80000,0x39b30e00000000000000,0x1a8,0xb55400000000,0x29928,0x7260000000000,0x0,0x1431b8b97,0x2a2b400000,0xc0000000000000000000,0x596e,0x0,0x600000e1800000000000,0x4078000068e,0x0,0x55f0539d000000,0x383e400000000043e800,0x1e871f067,0x530000000005a0400000,0x523a80000f5,0x883ffe6f80000000,0xab1c00000,0x0,0x7066389540000000,0x44504abe4000089a8,0x0,0x2abd00000000000,0x952c0000000000000000,0x6a000000001a48900005]
private def triH10Page63 : Array Nat := #[0x6cb380003463c000012,0x0,0x457a00000,0x0,0x80002d0d000000000000,0x92bf,0xd1f200000,0x40000000000003493600,0x723b19a4,0x0,0xfea8d400000000000000,0x6d2bc00000000d5f,0x3973043ed9ccd2700000,0xb60000000000002b003f,0x9d7f11eed99,0x4ac200000000,0x680100000,0x0,0x0,0xa376c14a,0x29e2c0,0x45a000000000000,0x46c000000000bc87c448,0x1ebbda,0x0,0xed8c000,0x3925fa8eb000000000,0x0,0x643bc18680001a139000,0x94218000000000000,0x1b1560aca0,0xc0000000000004254400]
private def triH10Page64 : Array Nat := #[0x61bb00003db1,0x0,0x0,0x0,0x381cc0000,0x0,0x0,0x3d7d285aecb4854d0000,0x4,0x128ab000000003e78000,0xc630172ca6200000000,0xc04000000001,0x1404f000000,0x1c07f000,0x0,0x280000c05031a784f800,0x24430c824000000003b6,0x1ac02000000000000,0x32800000000000000000,0x4a,0x4f14a0146000,0x3448c03d2,0x4074000000,0x32c3000000000000,0x66280001884200000000,0x9e000000000000000002,0x7d9c8000040,0x2380000000000000,0x0,0x40000000000000000000,0xad5fe4db000000000253,0x157200000]
private def triH10Page65 : Array Nat := #[0x0,0x400000000d1870000000,0x8f62d10c000000002b41,0x20bdc0001a2f323068,0x2a643ca8243d300,0x31969859c000,0x0,0x2010000000000,0x2eb75c48cdabd000,0x8d98000186ff7aed0000,0x184453,0x258c00,0xc82b000000000000,0x0,0xc67b80,0x2f1ae6014000,0xae6000051756f0360000,0x20e3c0001a,0x1897a00000000000,0x1334c00000000,0x38000000000000075dc0,0x143501a,0x0,0x5fa00000000000025930,0x2264c00000000000014,0x1c59f0000000,0x18d8,0x0,0x6b150000000,0x0,0x0,0x8946000000]
private def triH10Page66 : Array Nat := #[0x192780000000,0x0,0x0,0xc00000000e3758000000,0x1053b9cf,0x49c6c0000000000000,0x815b00,0x0,0x0,0x0,0x16302c138800,0x185331314c7d7c34d,0xa1cb00000000000000,0xe1680000000000,0x0,0x395460000000000000,0xb10c3404820000332b00,0x214b11654,0x57000000000000000000,0x2,0x0,0xedf68000,0xfb1035400000000ebfa0,0xdcc2800000000000085,0x1aee000019dc80000000,0xf4e9000000000,0x2d9c40000ebc0800000,0xa4c7800,0x226c1439200000000,0x4c6700001b27e00000,0x0,0x4fa440bc912c36554000]
private def triH10Page67 : Array Nat := #[0xc8e600003272b2c0e,0x8da16c0000a5c1000000,0xe54,0x0,0x89928000000000,0xd3630000421bc00,0x0,0x0,0xb445000000000cb1c00,0xfaf5121b3d5d6000,0xc492f20700000,0x2eeac00000000000000,0x296ac00000000000,0x28002f9700000,0x793340000aba90,0xf34b000000000000000,0x631e319000059094000,0xeb40000e545b41100002,0x1bbcc000008,0x0,0x69bb0000079b0,0x3a000000000000000000,0x228e737,0x1f800000000000000000,0x220a7580000000000002,0xe610a800000000000035,0xa5c0294840000260,0x0,0x7a93e400006221800000,0x676d7e64fa1,0x411d,0x2160000137660]
private def triH10Page68 : Array Nat := #[0x0,0x35809ae9c000,0x42800000000cdbc00000,0xb113d2,0x35f68000000000000000,0xb1af800000001bd1e,0x4144000000,0x35912000000000000000,0x3d3b6000000000000,0x8800000000000000000,0x20000000000000000051,0x48e,0x96600000000000000000,0xf800000000f456212ef4,0x31669073e0000d3495da,0x52db257f400000000,0x144bc0,0x0,0x0,0x56fd0,0xa8000000000000000000,0x294780002e8600000522,0x4c100000000000000000,0x1784ec6345ac6c27364,0x147bc000000000000000,0x588881afce088000,0x378ea0000b4ac0,0x80000000000000000000,0xe34f000000000000005b,0x358f0,0x3986c00000000000000,0x1c63400000000000]
private def triH10Page69 : Array Nat := #[0x3ca80000000000000000,0xac000000000000000008,0xd8fa0000000000000c3,0x633262964000,0x12846b63000000,0x0,0x45dc8000000000000000,0xa0b000042bf000000000,0x38b000000003d527b,0x800000000b8110000000,0x82a6495e0000499e,0x0,0x2947438fb00,0x2bbb00002a8d80000000,0x2652b4bf333800000001,0x424ca4,0x0,0x1a2a1c1f800000000,0x0,0x0,0xe962000000000000,0x0,0x8000000000000000000,0xc5495130099100000819,0x1f9da0000,0x0,0x0,0x0,0xcd800000000000000000,0xe3d5f1554038e000091,0x0,0x0]
private def triH10Page70 : Array Nat := #[0x3b355e5300000595d80,0x18c4121590000000,0xc6c80000000000000000,0x1eb584,0x722580000000000,0x0,0x7e400000000000000000,0x1e1bca3ce0d,0xb49a728940000a390000,0x1c070,0x455f00000000000000,0x323b00000000000,0x9b6c07e80000a9938000,0x135b3142a3,0x0,0x6182c0000000,0x19338,0x1e71fce1b800000,0x80000000000000000000,0x9a98000000000000f66c,0x95b189afa5598a0ff9,0x14f200003d2c200,0x0,0x108b3000000000,0x156000000000000000,0xfce40000000000000000,0xd5ec0000000000000,0xfe635373368000000000,0x304,0x0,0x8e000000000000000000,0x56]
private def triH10Page71 : Array Nat := #[0x1b0a80000000,0x0,0x0,0x0,0x68d00000000000000000,0x57b5948000000002809a,0x2c91e6a,0x0,0x90e181468,0x80000004240000000000,0x3aa1c00000000b52,0x60900000000000008a7c,0xce000000000000000018,0xa170e0000000022b17a2,0x1f240001444c2075f03c,0xf8d9361d674000000002,0xd561a800000000ed28d0,0x8ab1886a98c47348,0x734702b0f5078,0x96a000000000000000,0x0,0x2a0bc00017a540000,0x134e99800000000abef0,0xac8a8000000015a,0x1ec3f5085e2e6c000,0x18898000000000,0x8aee0000000000,0x1c38a0000000,0xd2f0000000000000a173,0x7c0000e20f00003c78b8,0xe9d652900006425911,0x3f72a0000e53f8000]
private def triH10Page72 : Array Nat := #[0x22c600000,0x2000000000000045f900,0x49d7000000001b80,0x74f4ab67c,0x0,0xc1a8800,0x4420,0x2165000000,0x669b8000000000000000,0xd1d1fb400000000030af,0x2900000e017000000002,0x26,0x3117400000000000,0x99efdfdd149614d28ad8,0x1c7c80000d87a4,0x43a0000000004668000,0x0,0x1288000000000,0x0,0x0,0x4d400000000000000000,0x3556da86a955d800017,0x8515800,0x1f0c48009ea1e0000,0x186ee0,0x0,0x3280000000000000000,0xcfc00018c99000000000,0x2000000000000000005a,0x89980001508200007a8,0x1c2a6,0xf0000000000000000000]
private def triH10Page73 : Array Nat := #[0x78ce3e1,0x10e1420a000000000000,0x65e85,0x616000,0xd110000031328000,0x0,0x5a4e40,0xe698000048f00000000,0x98c40000e5ad,0x36210,0x1da9b000010a38000000,0x5424642f000000000000,0x0,0xd59300,0x936e5c51000000000000,0x29a080000000156c5,0xc2a30000000000,0x11fb800,0x14b6c0000a6850000,0x30000000000000012a78,0x13,0x0,0x0,0x4e0400000000000000,0x0,0x0,0xf7000000000000070fd0,0xd65f0000000000000a5,0x0,0xb872e514bb328,0x3d4cc0000000000,0xd64a800034e3a0000000]
private def triH10Page74 : Array Nat := #[0x0,0x4000000003a1f800000,0xd1590000111,0x59000000000418c,0x33328000000000,0x0,0x2c670000000000000000,0x7296000000000,0x0,0x583636c3a00000000000,0x0,0x21e80000000000,0xe59880000000000,0xabb071fd80000000,0x7bc7000000000,0x10672000000,0x806f800010e460000000,0x49bd80001749f614b,0x1925500007675b58940,0x1c35500000000000,0x16980000000000000000,0x948000142ec000000004,0x3000000002b0a1b361a3,0x20d30000000000000204,0x42200000000000000001,0x9d0b4a0000000000002b,0x49c,0x5a9000000000e1fe0000,0x759980003c686b3776,0x479f051000001421c00,0xa4f5626c8000,0x0]
private def triH10Page75 : Array Nat := #[0x68000000000000000000,0x5c7800000000256,0x8d870000000000000,0x0,0x50126a76000,0x0,0x44b300001609c00000,0x311680000000000,0x7160000000000000000,0xcce3,0x38080000000000,0x8000346d00000f591800,0x2552e79ffadec,0x6a87c000000000,0x17b09461800dbc000000,0x10bbfd46200000000,0x1fc38000000000,0x582d000000000000000,0xa17ba2ec00000000000,0x1227e,0x0,0x0,0x0,0x62838000000006d7c0,0x5033000000000000000,0x0,0xf4c0c850000000000000,0x1980e0000e303cce0b8,0x9e41800,0x8bae0000,0x1f6220,0x800007d27302b16d8800]
private def triH10Page76 : Array Nat := #[0x314c,0x0,0x19c4d8bb4e5a9000000,0x3c49a0000000,0x0,0x129b58c9c42fe000000,0x31326000000000000000,0x5c090000,0x31000000000461600000,0x3592eb084090800000e,0x0,0x0,0x3233800000,0x8c480000000,0x50cd5b67a00000000,0x97000030f3d80f600000,0x4305bc6b309,0x93c0000000001ef4000,0x0,0x1e07d000000,0x7ac28b8d80000000,0xb6df52680000870e0000,0x2cf40000f,0x30c73202da0c90000000,0x0,0x73800000000caf221b90,0x52b5800034258000090,0x0,0x2a0a8c30000000000000,0x39,0x0,0x0]
private def triH10Page77 : Array Nat := #[0x1185dcbe00000cca10,0x8287000000000000000,0x0,0xa9dd66580000,0xf2a29400000000000000,0x301a40000000002c,0xa45a5b9f55adc9d20000,0xa52400000000000006,0x1145400,0x0,0x70f80,0x152780003016c000000,0x9bd011f0800000000000,0x345a2470000000000000,0xf0000000000000000003,0xe519420b9e9,0x70c2800010bb30000,0x30c5c00000,0x10297000000000000000,0x0,0xdc800000000000000000,0x590000001098eae5cba,0x0,0x0,0xa78700000000000000,0x338d00003f26800,0x71c40000000000000000,0x16349818e00003,0x1c77a000000,0x0,0x0,0x8a5677a99600001ae680]
private def triH10Page78 : Array Nat := #[0x80000000000000000128,0xce720000852e,0x18e3400000,0x0,0x6d3e0000d3f480000000,0x4e73,0x1b4bf000000,0x0,0x0,0x0,0x1662cc2c90000000,0x16d1d506c8000,0x18c116679ce000000910,0x3098c00014256f1,0xb175b9f840000000,0x0,0x67500000000000,0x465e0000000,0x187a8000000000000,0x0,0x1c05200,0x738700000000,0xa2c0000000000001ebe4,0x7a,0xe514000,0x933e8000045300000,0xb541000070573cffe0,0xd6860000000,0x0,0x420740000000000000,0x800001ea17d040000000,0xd38f19924000042d]
private def triH10Page79 : Array Nat := #[0xa1e,0x0,0xc200800,0x0,0xa45f80000000000000,0x42efad75000,0x1a3e0000d52980000000,0xa6c00000000000000003,0x0,0x7924c000168c0000,0x6a36d66940000,0xc9239ce3d8800020d080,0xa04f29,0x5c000000000f4e41b4b,0x97d00000000000000,0x0,0x230940000000,0x0,0xb80000000000005a3340,0x1204400000000000025b,0x410c377380000ee89,0x0,0xa0000000000000000000,0xe5130000195b,0xa5800000000000000000,0x680a6483f0,0x0,0x6c4b3e159b3000000000,0x812f000026e6ee,0x188ae000000000000000,0x3624e70500000000,0xfea9ed75813fbfc00000]
private def triH10Page80 : Array Nat := #[0x52c6800000000fd,0x613bf1fa80000000,0x62200000000000000000,0x188d90000000027,0x1a9be0000000,0xe2c80000f27a00000000,0x2ad7c07c000000005,0x60000000000000000000,0x3f39,0x3d40000000070d580000,0x602a800000000000040,0x215040000000,0x0,0x0,0x40000e36d00000000000,0x6345,0x0,0x0,0x0,0x0,0x0,0x1c97373ac800,0x9fb1c600000a7860000,0xa9000000000000000004,0x1a226a2a1000000000c6,0x6deb590c4000,0x0,0x0,0x2e67c0000000,0x0,0x40000000000000000000,0x39d5e85]
private def triH10Page81 : Array Nat := #[0x191b,0x0,0x1026500,0x0,0x6c8ec47000018b03ceb8,0x1,0x0,0x51bcc000045fc0000,0xe18f80000000000000,0x1a2bd000016430000000,0x0,0x0,0x949500,0x0,0x5d43f88e4bb13,0x0,0x24ebc00,0x4ce4e2048000,0x9b400b2943b700000,0xc28400,0xc26a0000000000000000,0x1,0x7447000000,0x4f24dd9b800000000000,0x1737e0000,0x0,0x358f8000000,0xa5c900000000,0x80dd00000,0xbd21000000,0x0,0x8de0000002e000000000]
private def triH10Page82 : Array Nat := #[0x6,0x0,0x1e96500000000,0x0,0x3e9800000000000000,0x4b700000000000000000,0x506c6f39a,0x853a800000,0x3cc7400000000000,0x41d800000000042d4,0x1dd2d0,0x45b00000000000,0x7326c000,0x0,0xd8000000000000000000,0x1bc2265b,0x71f7b14fd43aa,0x0,0x0,0x8beac0b6000000000000,0x2,0x660c00003b4d638cc00,0x6b29000000000000,0x180c80000,0x0,0x2495c00000000000,0x0,0x4b3e8980000000000000,0xc8bcc00006233c000028,0xcb7e00003f6d,0xfa000000000000000000,0x46]
private def triH10Page83 : Array Nat := #[0x0,0xd3100000000000000000,0x7200000000010ac00008,0x9bfa00005b15898,0x9abdc666000000000000,0x14f2754000046b700002,0x18018b1,0xa3482a90c0000000,0x0,0x28000000000000000000,0xc623c000138920000603,0x44e6329338dc6cbc9e63,0xca38c,0x0,0x8f3b8523000000000000,0xd28980002,0x558000,0x2b6a0000000,0x53780000145bb23a,0x0,0x0,0x0,0x26c0000000000000,0xa05c80001cf274c6e00,0x0,0x0,0x0,0x0,0x0,0xe4f0a9578000000000,0x0,0x0]
private def triH10Page84 : Array Nat := #[0x0,0x12234f8a80000000000,0x0,0x26400000000000000000,0x2d335e,0xfd59c0000151f8000000,0x28f7,0x1acba00000,0xb0000000000000000000,0x96f90000000000001252,0xfffa774931fca865d669,0x36,0xe6ed872800000000000,0x2c67e000043cf,0x0,0xc6df000000000000000,0x72460000,0x0,0x0,0x1e875000,0x4199,0x3a0000d2d60000000000,0x27120000000000000103,0x290800007a7900000000,0x2d454000000005,0x184c900,0x40eeee640000390ac000,0x355f71a300001,0x0,0x0,0x0,0x52bfc000000000]
private def triH10Page85 : Array Nat := #[0x1da0c0000292ac000000,0xfb5780000000,0xd9c82380000000000000,0xf152f400000000000008,0x8b540000000009cdb9e1,0x7a790000159980000,0x12a21643b0000000000,0x0,0xb0740c78000090328000,0x33803180001c60800002,0x70000000034d940000ac,0x639a0000000000001f95,0xb88000000f55,0x0,0x0,0x1a17c000000000000,0xd411f1bbc000000000,0x0,0x0,0x0,0x0,0x1018a000,0x6c02a3b8000000000000,0x5123ce684748b,0x209a6000000000000000,0x0,0x250352ec0,0x20000000000000000000,0xa72f00000000000004b4,0x1612b0000000000000,0x180001882e5616800000,0x1ae]
private def triH10Page86 : Array Nat := #[0x0,0x6cf31da342c000000000,0x1a79b000072d0c83e7e1,0x0,0x0,0x302460000000000,0x6349038480000000,0x31b80000aaae0000,0x10dcc00000,0xc65b0000000,0x849c0000000000000000,0x4,0xd4fa000000000000000,0x50c146b88000,0x1a6530000000000000,0xfc000000000000000000,0xfa81585,0xb7d80000d004cccd0000,0xc269000010f1d2cd32,0xdabb70e09515d4000000,0xb3e1000001fd6c94,0x2c1c7e20000d1dc00000,0x76a317927aa77b000003,0x230b00000000013b,0x0,0x0,0x40000000000000000000,0xa6f392f00000000000e6,0x14f50000000006,0x0,0x0,0xa92a6b000003ef440000]
private def triH10Page87 : Array Nat := #[0x16,0x1072c000000000000000,0x797f4000000000000,0x0,0x1bb7e000000000000000,0x0,0x88c00000000000000000,0x2a,0x0,0x0,0xa18600002b7500,0x0,0x0,0x390b00000000052c10,0xe0000000000000000000,0x96d,0x85fa800000000,0x0,0xc0c600000000000,0x5d37,0x0,0x15b27e30100000000000,0xcaaeeaa6000000000000,0xf9800000000119b00001,0xd9c7000078,0x0,0x0,0x167be637e9b06800000,0x15d50000000,0x1b1d91a78666d0fc0000,0xb55b032400000,0x2000000002197a000000]
private def triH10Page88 : Array Nat := #[0xc11a0000000000001aca,0x281f7,0x1093000000000000000,0x1160c0000201a000,0x0,0x84e5ba2049243e5ead60,0xe0000967b0000000008b,0x78a95957,0x990cb78000003863b2c8,0x45,0x0,0xbeb00000000000000000,0x8,0x0,0x24b0cecd200000000,0xc1b600000,0x780ffc9294cdcd049500,0x2000000039,0x7e39c0000,0xc00,0x838b4dc6a2a80875000,0xdcf31a50000000000000,0xaa4f0000000000000e,0xe0000000000000000000,0x313b,0x8342810fc,0x77c098c0000000000,0x631d7477de9cb000,0x12fb000000001b485,0x0,0x80bc8000000,0x0]
private def triH10Page89 : Array Nat := #[0x219ac0000b9d68,0x0,0x41f0000000000000000,0x7979cf7000029d040001,0x690bad,0x802f7d64ea8310000000,0x72508000000008002,0x340580000000000000,0x0,0x4859000000000000,0x0,0xaba38c00000000c0c200,0x14591ebe8000000007e4,0x0,0x0,0x0,0xe3f58000,0x0,0xceb4000000,0x866f800000000000,0x57800000000000000000,0x8014e6e82500000b3af0,0x4296a438000000000252,0x6ad78000000000000,0x0,0x663c00,0x0,0xa8f2000000000,0x0,0xc5288000000000000000,0x0,0xaa68000000000]
private def triH10Page90 : Array Nat := #[0x414988ee400,0x167c100000000,0xeb800000000000000000,0xfd,0x94fc800000000000,0xc7c2aa20000000000000,0x24,0x1510e69840000000,0x0,0xf45e80000000000000,0xe97a800008c1800,0x8bae000000004afc4000,0x80947c0e7ae000070330,0x780001391788b500001a,0x5611ecd5140396adce11,0x582116dde0000,0x24dd20,0x71460000000,0x30b1a000000000000,0xa1800014cb97ab300000,0xfc7452,0x0,0x0,0x1458800000000000000,0x69b58000000000000000,0x3302f69cc0000,0x0,0x280dc000000,0x22a9,0xbf000000000000000000,0x880002a6a200001038e4,0x19d0000000000c4f]
private def triH10Page91 : Array Nat := #[0x340e46427,0x24a19e12fdf119000000,0x215fc000000000000165,0x0,0x3a9940000000000000,0x65cf00000381a000000,0x5c68000000000000,0xab34ca80000000000000,0x30ff0000000005989e4,0x51ae4d4c206060000000,0x10f8000000000000f4b7,0xda4e00000000000000,0x0,0x107540000000004d3,0x12dd8,0x100000000080bf000000,0x95d,0x0,0x0,0xd3018000000,0x45e900000000,0x0,0x0,0xd439058c000136d,0x0,0x4000000000000000000,0x85,0x0,0x2000000000000000000,0x12002000000000000082,0xf1a9000000000000,0xb3a0000105780000]
private def triH10Page92 : Array Nat := #[0x20000000000000204680,0xf48,0x40afc00000000,0x60000000000000018e40,0x400000000361e3d4d804,0x44d6,0xda71a74000023bf00000,0x1e585a0dc7d94a0000b9,0x29a6c0001428,0x10a9c0000,0x417240,0x0,0x0,0x0,0x209d000,0x6426000000000000,0x1c045c91d000000000,0x0,0x633f400000000000,0x77700000000000000000,0x996e510422b040000a,0xc0000000000001232000,0x8d980000000000007069,0x520cc0000000000006,0x5302800000000000000,0x0,0xe0000556052e940000,0xb,0x2315000,0x41d7c000145ad0000,0xa0000028584000000000,0x15b000000000064]
private def triH10Page93 : Array Nat := #[0xf68c0000000030768000,0x3,0x0,0x107d748af000,0x0,0x5c200000000000000,0x18144000000000000000,0x80be000000000000,0x1812c0000000000000,0x60000565080001c8d600,0x17bb,0x0,0xcc000000007a79a57f80,0x299e4000000007c8,0x0,0xd3c280000000000000,0xa0000d3ef80003f61e00,0x7683be6a,0x82d2000000000,0x211b6ca620000000000,0x1c9ea0000000,0x41a84530000000000000,0x24f30000000030d770,0x6053000048dc000,0x0,0x95780710fae00,0x0,0x135065d580003d40a000,0x92f427364ba917e80000,0x884475b506dcb2,0x0,0x0]
private def triH10Page94 : Array Nat := #[0x837080003cc8a00000,0x80000000000001102a00,0x254d,0x0,0x49220000000000,0xf6738920800017368000,0x143b2,0xe744000000003c5c40,0x728c800,0x0,0x611de9856013e00000,0xc57a00,0x0,0x0,0x0,0x0,0x38900000000000000000,0xd90000625dc00000000d,0x181,0x0,0x1c490000002a54,0x1efbc0001acc1111180,0x4315c00000000000,0x0,0x0,0xd4942000000000000000,0x1c0,0x3265af40000000000000,0x40b38a71d47864c6f44,0x9182000,0x85c00001c62000000000,0x4b600001e]
private def triH10Page95 : Array Nat := #[0x0,0x0,0x96550,0xc1220254bc63a00,0x0,0x80000000000007d6ec,0x1db06000061,0x10908000,0xbfc0000,0x3e000080498000392240,0x407f0ab1300c50,0x392b,0x5847c00000000e5030,0x708240000000000,0x64400000000000fba000,0x1e3d4a2761b2c40001,0x0,0x80000000000000000000,0x226d2cfc4000025fc,0xc64272530000000000,0x137dc043a1aae0000000,0x12368000,0xcd8000000006d8280000,0x9e98b9,0x118da0000000,0x0,0x0,0x80000763200006d7f000,0xafec000000000000623e,0x602319122000000002,0x0,0x0]
private def triH10Page96 : Array Nat := #[0x41c000000000000204b6,0xd3520000d34a800030,0x0,0x0,0x156e00000,0x5e530000000,0x529a0000000000000000,0x2b0000000000000458bf,0x84e3280000000066763b,0x1265be13,0xaaa38000000000000,0xe000064e30881800000,0x2b6d8000000005934140,0x7c02c712,0x0,0x113100000000000,0x0,0x0,0x0,0x8c5b78960000647c000,0x0,0x20dacaf08000000000,0x0,0x79a0000000001ec04000,0x8c40000000000007e3c0,0x7d9dcd,0x816a0000000000000000,0xd0485c8b800001088,0xfa000000003a847b8c20,0x400000000000000001f8,0x177e900006653,0x8a76975a00000]
private def triH10Page97 : Array Nat := #[0x7af740000000000,0x701f800000000000,0x9f94a9454f4571c908c4,0xe800000000364780300c,0x3a3ec00000000000052e,0x0,0x4b1245566e9560,0x0,0xb4000000000000000000,0x2,0x7a78c00000000000000,0x3235000012c5a000,0x1a408,0xb5bf00000000000000,0xb9500939300000000000,0x15b8000021340000623f,0x800000000000000001,0x53,0x0,0x6366800000000,0x520f6600006584000000,0x1a8494089000061c,0x35180000000000000000,0x3a000000002500000007,0x228f80000000044,0x91ee80000000,0x0,0x0,0x92c38000288060381000,0x894636210aef,0x0,0x0]
private def triH10Page98 : Array Nat := #[0x380ee000000000000,0x0,0x0,0x5c061713b8c30000,0x263804e3c0000,0x0,0x2a3b8000000000000000,0x0,0xe5d000000000000000,0x0,0x7ae90000,0x8be900000,0x1f8ad8000144f0000000,0x409859920000000001ae,0x375160000,0x0,0x0,0x1c94b00000000,0x27d2c5005b7cadf00000,0x2227f1539c00005a0702,0xe454800004586a83,0x0,0xac43c4b3000000,0xb50a000,0x253f7012d0000,0x232ec0001221e0,0x464b00000000000,0x0,0x0,0x1db1e005d00,0x79434000141f9000,0x91062f059d6fc3220000]
private def triH10Page99 : Array Nat := #[0x6e358000000010,0x0,0x20d92000000000000,0xbf000021194000000000,0x9c,0xb77a000,0x0,0xc4815200000000000000,0x278600000db0d344,0x2a1ebac1c00000e7d,0x0,0x41030000682070f2e00,0x700000000000000000,0x1a10000000003,0x2cd840000000000,0x9b40000000,0x6249000000000,0xcd187cd8d9b9cc2500,0x146220000b0b6f33cc00,0x125ba00000000,0x454400000,0x6ecebd730000000,0x0,0xac7a80000b814,0x0,0x0,0xd7a80000000000000000,0x1a69b3cd93,0x80000000000000000000,0xd0b,0x302d00000,0x2d20000000]
private def triH10Page100 : Array Nat := #[0x44ac80003c7960000000,0x12d00000000000000000,0x202aa1,0xc0001a1a600000000000,0x13bc800005954,0x31522cb30000000000,0xf000000000000167fa00,0x3401a065,0x823b5668800028bb2,0x1d6740000000000,0xf65e0000000,0x4269b97b338931a16,0x910000000000001e5df0,0x1177880a0ec,0x0,0x354120000000079030,0x600c400014987000000,0x78ae00000c5a0000,0x882c00000000,0x0,0x2c760000000,0x99d2000000000000,0xd380003c984000000000,0x69ab800000000000089,0x14a8e000,0x1939e835a800000000,0x183000000000000,0xcd34800,0x0,0x0,0xc6288000058ca00,0x0]
private def triH10Page101 : Array Nat := #[0xf640000c3d7000000000,0x85200000000000001d,0xa2d9000,0x0,0x0,0xf83cc000000000000000,0x957000000000000009c3,0x2b90a000000007,0x34bd8000000,0xcad40000000008b2c000,0x2166152a800000000,0x8a84800000,0x2322c0000a29d0000000,0x3f67800000000,0x3a308000000000,0x121bd000000000000000,0x3d9080000000,0x6e7200000,0x20000000000000123800,0x340906adbd61,0x6ac5a48000000000000,0x80e000000000000000,0x3d8b8000000000000000,0x2f9ca000000000000,0x0,0xf2ca80003963c000000,0x5aca80000000,0x120b70000000000000,0x9000000000000010ce80,0xd84c556cfa1bf3be898f,0x18bdf3431,0x55690f4d00001c91e0]
private def triH10Page102 : Array Nat := #[0xc6c30000633fc000000,0x1eb0e000000000000,0xef0fb20000000002950,0x123b0625150,0x0,0x935800000000,0x180f0000039de800000,0x0,0x1d64f00000000,0x0,0x2d4c4000000,0x8c0200000d0a00000000,0x0,0x2893400000000458f00,0x131cc000000000000000,0x11bfc10e6000080ad,0x45000000003d83689ca0,0x15a0900000000143ea82,0x73340000000000000000,0x0,0xf3892800000817000000,0x2ba3136,0x73a90000000000000,0x14362f3847235c00000,0x40000000000000738400,0x9cf80000000000006b37,0x64ba80000075800000,0x20280000000,0x711e00000000,0x0,0xe2d8000000,0x80000000000000000000]
private def triH10Page103 : Array Nat := #[0x267df2e800008a9b4147,0xc1d1b92d8000000003,0x40000a38baf2ac000000,0x1924,0x38c600af9ab20,0x327dc000068edf0a200,0x0,0xfa880000000000000,0x2ac30ce760,0x25968000000,0x0,0x690000195a67c3311450,0x8c,0x7db0000000000000000,0x19ac90000000000000,0x0,0x582c4000000000000000,0x6036c000139490000,0x0,0x0,0xd08e0000229ae1de0000,0xa1d980001,0x6c45c82f80000000000,0x0,0xbf26a81b94bb76f5c8ce,0xd4000023ee731f800006,0xca,0x1ca00000000000000000,0x2d000000001a37d00007,0xbb2c28000000012ad5f4,0x49d800010866e66,0xc4f6243912f8ad3d15a0]
private def triH10Page104 : Array Nat := #[0x292160000000000002a,0x22a60000062370000000,0x0,0xd661a2bcc000000000,0x0,0x0,0xb5c00000000000000000,0x31,0xa1ecea9d016420000000,0x1c800000000000000000,0x6,0x40000000000000000000,0x1c89b000022d5,0x0,0x0,0x18349a5d80003d90c000,0x4b2b000000001,0xc0000000000000000000,0xf1,0x16e00000000000000000,0xf11f8000000000000f,0x6a4b780000000000,0x0,0x9c00000000000000000,0xa,0x9a88000,0x389a2053e0000,0x482b53c07ec6e4853e00,0x70c3ea34816,0x8adc0001394700000000,0x6,0x614300000000000]
private def triH10Page105 : Array Nat := #[0x66aa0000000000000000,0x484c178524b000000001,0x3c714c0000203a955b0a,0x800000001e69940d2a82,0x41da14defa2e47567,0x20a2e00000,0x0,0x0,0x28a7e0000e55280000,0x6603400007633c3ab00,0x0,0x827c00000000,0x0,0x2c20000000,0xa00c00000000000028a4,0x10b4400006,0x0,0x0,0x76b546d00003f1e80000,0xe4864c16d8,0x80000000000000000000,0x3e3800032c8de34a4125,0x19ff70be78c7da,0xa1d480000000000,0xcdd40000000000000000,0x3e018,0x0,0x82cf000,0xe00000000000000000,0x3542000000000e,0xa5c00000000000,0x1d850cd11000079a2]
private def triH10Page106 : Array Nat := #[0x520d400000000c19f0,0xe0000000034db0000000,0x20f2d80b,0xcb8300000000131d6,0x0,0x507b8000000007a4a000,0x5dcb,0x7b000000000000000000,0xe00001cf1a8668000162,0x2597,0x0,0xb8000000000000000000,0xe0800000000e56,0x1798b,0x3319000000,0x1222c0000093e000,0x90a70000,0xa3ab00000,0x2d7c6000000,0x26c40000000,0x19f900000,0x0,0xfdff000,0xde000000000183490000,0xbe515780000000000006,0x5ab9bfe30fe4f6b6cc,0x0,0x49800000000587480000,0x1000000000000000001a,0x68841ad920000c48,0x0,0x45198000000000]
private def triH10Page107 : Array Nat := #[0x148f80000b062596c400,0xa2700000,0x0,0x3395000000000000000,0x0,0x291240f0000000000000,0x8c000065a7b2d080003f,0x34c8200000000392,0x67df835ec1a400000000,0xa6faf,0x7c5446a94d3da00,0x215e,0x0,0x600003121b09a2567180,0x14b2bd4d,0x120ec00000000,0x75eb8000000000,0x0,0x1c24ae41bd21e8000,0x26000000000000000000,0x296c000000000000093,0x8c110000000018814000,0x8380000000060f880001,0x35,0xc1fb24f4844b80000000,0x20db,0xa0b700000000000000,0x0,0xf0f08d10000000000000,0xa16380003,0xe00001b569faa4000000,0xe72d048]
private def triH10Page108 : Array Nat := #[0x451,0x3093c00000,0x953fe000000000000000,0x26bc00019b23000020ee,0x7,0x5e52c0000000000,0xd0ff0000000000000000,0xf98b646b00000,0x591a40,0x0,0xa08b,0xb000059ed0000000000,0x4042000000000000193,0xd35280000000,0x0,0x7a55c00000000000000,0x361dd085a0000000,0xa6ad,0x0,0x4458a0000c4c30000000,0x38d50000000004113,0xfb8000000000000bb350,0xec,0x0,0x15c4,0xd477800000,0x0,0xe32e138c000000000000,0xe4200007,0xc292ce59800009a6800,0x1a0de00004c40c000,0xa07c170c8]
private def triH10Page109 : Array Nat := #[0x1cf880000000000,0x0,0x0,0x3c3a60,0x1890800,0x115c801f615000257,0x59f099a8a0d807900000,0xb3,0x487ed847a000,0x484900002344b894e,0x0,0x2c6a46c8d0000000,0x0,0x16000000000000000000,0x548d80002aaa488,0x585f8000,0x0,0x0,0x0,0xe804,0x0,0x1f9bc00007919400,0x1270c000013780000,0x10706000000000,0x0,0x0,0x1a9480000000000000,0x9c00000000f4c1000000,0xd12a00000000021,0x1562c00009081,0xf97800000,0x80000c66800000000000]
private def triH10Page110 : Array Nat := #[0x2d0f,0x0,0x1022e0000432000,0xcc12000,0x30f180001cd1b,0x9e0000a2a48000383d60,0x24c4938b98397300d418]
def triH10 : Array (Array Nat) := #[triH10Page0,triH10Page1,triH10Page2,triH10Page3,triH10Page4,triH10Page5,triH10Page6,triH10Page7,triH10Page8,triH10Page9,triH10Page10,triH10Page11,triH10Page12,triH10Page13,triH10Page14,triH10Page15,triH10Page16,triH10Page17,triH10Page18,triH10Page19,triH10Page20,triH10Page21,triH10Page22,triH10Page23,triH10Page24,triH10Page25,triH10Page26,triH10Page27,triH10Page28,triH10Page29,triH10Page30,triH10Page31,triH10Page32,triH10Page33,triH10Page34,triH10Page35,triH10Page36,triH10Page37,triH10Page38,triH10Page39,triH10Page40,triH10Page41,triH10Page42,triH10Page43,triH10Page44,triH10Page45,triH10Page46,triH10Page47,triH10Page48,triH10Page49,triH10Page50,triH10Page51,triH10Page52,triH10Page53,triH10Page54,triH10Page55,triH10Page56,triH10Page57,triH10Page58,triH10Page59,triH10Page60,triH10Page61,triH10Page62,triH10Page63,triH10Page64,triH10Page65,triH10Page66,triH10Page67,triH10Page68,triH10Page69,triH10Page70,triH10Page71,triH10Page72,triH10Page73,triH10Page74,triH10Page75,triH10Page76,triH10Page77,triH10Page78,triH10Page79,triH10Page80,triH10Page81,triH10Page82,triH10Page83,triH10Page84,triH10Page85,triH10Page86,triH10Page87,triH10Page88,triH10Page89,triH10Page90,triH10Page91,triH10Page92,triH10Page93,triH10Page94,triH10Page95,triH10Page96,triH10Page97,triH10Page98,triH10Page99,triH10Page100,triH10Page101,triH10Page102,triH10Page103,triH10Page104,triH10Page105,triH10Page106,triH10Page107,triH10Page108,triH10Page109,triH10Page110]
def triD11 : Array (Array Nat) := #[#[0x1fc10,0x1fc21,0x1fc30,0x1fc31,0x1fc40,0x1fc41,0x1fc43,0x1fc51,0x1fc54,0x1fd10,0x1fd21,0x1fd30,0x1fd31,0x1fd40,0x1fd41,0x1fd43,0x1fd51,0x1fd54,0x1fe10,0x1fe21,0x1fe30,0x1fe31,0x1fe40,0x1fe41,0x1fe43,0x1fe51,0x1fe54,0x1ff10,0x1ff30,0x1ff31,0x1ff40,0x1ff41],#[0x1ff43,0x1ff51,0x7028100601000087,0xe050200c0401000188,0x28100601000086,0x70281004010000c7,0x50140600010046,0x14050200c0400038048,0xa028100400018047,0x14050200c0401038008,0x602008004,0x8028100601000087,0x12050200c0401000208,0x281004010000c6,0x80281004010000c7,0x1f0280c0200010107,0x3e05018080200040108,0xf8140400018106,0x3e04018080200040148,0x602028104,0x8028100601000087,0x12050200c04010001c8,0x28100601000086,0x70281004010000c7,0xf8140600010106,0x3e05018080200038108,0x1f028080200018107,0x3e04018080200038148,0x602028044,0x7028100601000087,0x28100601000086,0x80281004010000c7],#[0xa028100600010047,0x14050200c0400040048,0x50140400018046,0x14050200c0401040008]]
def triH11 : Array (Array Nat) := #[#[0xc1087088001141000002,0x70830c308008b0410010,0x1002c100258104201404,0x4008934210b109000002,0x40080400000c00072c00,0x430030c724404200700,0x4100e0923061c40c2140,0x20030020020210040450,0xc018640908200004200,0x440002c00452890d7040,0x11d360910100d0410940,0x1441d90031800860c210,0x531470cb781172061285,0xb0402531c50406801,0x6470412461c204114,0xd0020c208430d2c2001,0x14c41811c000b0050079,0xd08000090450430c524,0x5b7ce6b80081680008,0x25180000000463800000,0x95fa430690a00016828,0x8ff4e32528d242e53000,0xe7503163cfc52649c71,0x2b151cde54e300000003,0x45246d690c00000005be,0x558f000027cc00e9e,0x19a0000034e521460000,0x4b31e400000000000000,0x8aee988000000022951a,0x97d1,0xa1b60634cb99099000,0x0],#[0x6000107080003453a994,0xb00000e6f611fbd35929,0x5a12ab6000000003c,0x4000000054864c9c0000,0xc96600000000000c01,0x4b12496c92080,0x2000203c000021fb2798,0x7b1a809e6661e4bc07,0x413e2bf0b2e6fe4a700,0xaf9fc0000000705a0002,0x1c4f2a20c644d5b90c,0x51b80000047e0d985f00,0x6000342e0000749e22d8,0xab0001d2980000000e26,0x921215e000000004e261,0x116cc,0x48a2000,0x8bae277fd10f448ccf00,0xc2720003,0x18d4c1a490000589a000,0x7431d9da35fa3618a911,0x200038a05085d4e16689,0xf11a4918290ae304a0,0x9120000d983888500180,0x30db00000000a751,0xbcdb83797070000000,0xc146e5c3916e06400000,0x182014caa43474440000,0x173a74be8000000,0x7c2a000045bc00000,0x385b0000000033b80000,0x4a00000000af6128583c],#[0xf41bdfc128c000342a55,0x8ed8000c3080003,0x8f00005a100002a2a000,0x41e8000000000034fc06,0xe8c80000000d50c0002,0x85f287e25f8000000,0xd28800023ca2953d4b00,0x27400001d6c00000002,0x2054000000038f1000,0xf5c9d1b9b56a2400000,0xf167f4f9628200000847,0x260000000243ad8f4a40,0x88180000000f3dc666a0,0xdea100003015927ec355,0x9d00010434b288000585,0x31,0x2052d23a54100000,0x123c00014a40000ac0,0x272400000,0x600000000000736a0000,0x337,0xd340000c26524b000000,0xe8805f2add7dc2a133b0,0x430c87b229cd51091e09,0x4b1d605327c61f9d0340,0xe26d3258987c00000002,0x1e0b800060b5f1c,0xa1dd651c00000,0x48c4000000010b00764,0xf4dca78f6dfc1c3000,0x85c8000a9c40000ec580,0x7e239d3b14d70001198a],#[0x350000000228378c19ac,0x1b5c81db91f74,0x2a59757400000000,0x122e0000183a43d,0xed5aa20243c143800000,0x7e7d572b564600000001,0x5d00002380d162e8e00c,0xa86528000000002c3880,0x321040002c5d45250715,0x80880000e0539d6ec5,0xd1b0001422372f80,0x9a07a803356d217e88f0,0xf8805f849a4386267cab,0x6954612d65d131158,0xc00000595a95a3487414,0x5bc03e42713085dc25ae,0x71601b46c45400008,0x353f80973bc80000,0x142b7200017290000000,0x5090000000000078,0x1c268000a4bf02b4,0x48000099848eef1f0000,0x1883868af5,0xaf81d0a00000000,0x4a115800018317109000,0x693e18000000003b0c88,0x1a443f1a0e1f2cd92225,0x97000000000004275000,0x8180000a34000071,0x725b6050800020240000,0xae5d0d2c4d,0x83bf06c44f3984866c00],#[0xec4691143dd200f5449e,0x7b834ac0a689078a4c1f,0x4c4c02100000001e7961,0xcc5ff8502009c020e7bc,0xcca4cc0003e67000014a,0x3d7b7cbac3de12931,0xe0640000621523fa0000,0x1f0001d7e00005e93a50,0x29c8000e16e360967099,0xa534e43578a69ac24407,0x24e7d80b9b8,0xf3b80000000000000000,0xa748db058d3fc018e33c,0xc72800061d,0x84ac958000127aa53c00,0x385ac00068833434867c,0xc00000f64c000006ea4d,0x6842000000024a1fc,0x9a090000195f29c00000,0x5a3a57c19e86d6daa89c,0x307f7373031d0d019,0xa217e52c9caf8bc36940,0x84920001edc0cc8124,0x79a3f2ef22ec00000,0x732a8000361400000000,0xb9cc0003c00ac57009,0x84dfdffdc415879a8a00,0x40000000000000000000,0x3b000000000006a16aaf,0x48a00000001e30931981,0xe0000000000000000000,0x8b0000c15a819f86f04d],#[0x6be71b17488553c00001,0xcc7848d2,0x1046c0006040000,0xc8bb0e300000003c2380,0x7288000000000000003,0xa9bc00000005219000,0x25b68b16951855400000,0x388b40d6e19cb5c9,0x9bc70a3e0427cc281e,0xaff0000c00fa19280280,0x87c40001690000016a2,0x78da9a0000000766a000,0xa0c00069,0x8996bc1f000000000000,0xd9487aa5a94890000fb5,0x119400000002136c0,0x800000006deb000119d8,0xcbc00000003dccdc3,0x993000008bbcb880,0x3a9400000000,0x8a83f3ea29507e851000,0x1234c00049,0x4a9c726079d06e80e0,0x580bdb9895c74cd9570a,0x75f78098f1e626cf2,0x841b400011daaaaf0808,0xa8000146620c95887f05,0x8ec62449b57aaf08f1,0x800000000000b3fe34eb,0xc184889800023c,0x74f100000002e9b80,0x210700008508],#[0x3a09000,0x6e8800080fa20088dc00,0x77b80006584000039a1,0x703c0000000000,0x90e4b82000000,0xe000250e68c9d3912778,0xcd6439800dc168729,0x4f029c0f94e998c00000,0xff4f78ff60cbb2080002,0x6e000009e80003987945,0xc3ea65ab9,0xc5900000000c52fc080,0x60e09ce69f8f63a4a000,0x494b8940001c3a00004d,0x7793caf4789200000002,0x4e03c5f3e80000d54d46,0xf01413da29a000284322,0xc1240000000eb0e581b,0x92000000034fa19c7000,0xd1e88afb26200018d9a6,0x56f0000209864a7872e,0x161ac00030df000,0x8e980000000091c00000,0x1011bac600000001f907,0xbe351c02f291d8000000,0x333a04026ce632034c1,0x2a24ec398000025c0003,0xe35a0001ab4e26c528,0x19b70000000000000,0x47458a52800000002a44,0x2df3dae48ed3f6804da3,0x735861794d0c1],#[0x1a45926ab930,0xac052065e80000000146,0x17a00000000c,0x9519f0bb919dc2a0000,0x113f47e80003928000,0x49780000000000084780,0x5a2400029a600000002,0xd41574565d460000000,0x51300003cfc000071dca,0x1d2e0000d1160002,0x142a68bb554c018,0x50520000000274080,0xa0002af0398200010830,0xee0000c5105098000244,0x2aa80000000000344851,0x86eaa76820300012748,0x610000e0ed45500488b3,0x8c32659451ba3afa8eca,0xc00014fda09d198c0002,0x81f416a6a58cd24f9b1e,0x68ff2171420000010db2,0x308e5022800051a2e4ad,0xc2f300af0b80000cc9,0xc5810fc000000024e300,0xc00012a738a8000023e4,0xf653b0e6706cda8b4e13,0x443c09aa04452afad,0x114e0000096600000000,0x35d30a000280780007af,0xe3218000000203543dfa,0xf5880000274b4ae0002,0x57f1fde4010830000e43],#[0x1ff5c1e40003cc00000,0x903148e800001a80000,0xfbaa92f0a68d4dd000,0x4ab80000000664410e80,0xe4898128000e3d327de,0xeb418dd4cdadd80005a3,0x6c,0x1d8100004ce700000000,0xe41426a6da5000,0xd6a5d0001060686280,0x193bc00000008abc78f8,0x95000000000000000000,0x55925275490046546,0xbe4d30be00009a871494,0xcad00001a5c0000598,0xb0d000000000000cd800,0x7600000000000000002,0x9c3a3802cc8980000000,0x3a000000000002ce55d,0x570000000000000002,0x9078c3bc0002961000,0xf2500000000000390280,0x8c4ded39e0bad1ba0002,0x9b84f80001466b10e718,0x2d7e834398e000382aa1,0xe64f000000009b6a15c5,0x350000e9f405388173a1,0xed089960001298a4c1f8,0x20003446000041d409ee,0x86e45600000000000224,0xeb98e2aaa0e0002111a5,0xa26cbf2c0000000108e0],#[0x54e5608b0ebb631239,0xed48000eccb470800000,0x405adae00002,0x6900000000000700e000,0x1816000169a800029,0xc7da5d4d1ae0000,0xec0001e89c0000000000,0x208165b5d180001cab20,0x2804d8b16a5ee1ea0371,0x5a3d995deab140dc2a,0x35750000000230e80,0xc37c800015e70001f40c,0x8500000002ae0224cab8,0xefcbd325b2c00038717d,0x40e252cf217a852,0x63000000000000000000,0xb39928b1bdf359baa15a,0x9e331730295b00000472,0x6872ca014f8ef8000129,0x12ae1fc828b934800028,0x94430000708a93aa254e,0x47a8c7aa4c0007102e4c,0x25d2d6e000025cb80435,0xc88b4cb3be4713830206,0x398332030c857417ed3e,0xdb8820ca087ac,0x5833ecce66910600000,0x25a921]]
def triD12 : Array (Array Nat) := #[#[0x3f,0x0]]
def triH12 : Array (Array Nat) := #[#[0x2000019082020709,0x328a0000014e00000000,0xe0c001a48008992036,0x519a766a800000000000,0x19640000000011caf10d,0x40000000000000000000,0x210e000001908000007,0x199000e400000070e001,0x3810b14230a,0x1f0000000000,0x21800001054418000,0x78900000000000000,0xc1dd0000000000059a00,0x4f00000000497b240024,0xec20026980033c000003,0x1d5800000000003eb800,0x80206930000006280000,0x47cd220b9,0x8000016686d000788000,0xc5,0x3777fe759600556c0000,0x6113]]
def triGet (pages : Array (Array Nat)) (i : Nat) := ((pages[i/32]?).getD #[])[i%32]?.getD 0
def triBits (f : Nat → Nat) (start width : Nat) :=
  let a := start/80
  let off := start%80
  let first := f a >>> off
  ((if off+width ≤ 80 then first else first ||| (f (a+1) <<< (80-off))) &&& ((1 <<< width)-1))
def triLookup (nb slots sw vw iw pw : Nat) (f : Nat → Nat) (h : Nat) : Option (Nat × Nat) :=
  let sh := triBits f ((h%nb)*sw) sw
  let pos := (h/nb+sh)%slots
  let v := triBits f (nb*sw+pos*vw) vw
  if (v >>> (iw+pw)) == h/(nb*slots)%16 then some (v &&& ((1 <<< iw)-1),(v >>> iw) &&& ((1 <<< pw)-1)) else none
def triL : Nat → Packing
  | 6 => (3,6,0,0,0,0,0,triGet triD6)
  | 7 => (311,5,0,0,0,0,0,triGet triD7)
  | 8 => (2471,4,0,0,0,0,0,triGet triD8)
  | 9 => (3385,3,0,0,0,0,0,triGet triD9)
  | 10 => (664,2,0,0,0,0,0,triGet triD10)
  | 11 => (34,1,0,0,0,0,0,triGet triD11)
  | 12 => (1,0,0,0,0,0,0,triGet triD12)
  | _ => emptyPacking
def triI : Nat → Nat → Option (Nat × Nat)
  | 7 => triLookup 1 5 0 6 2 0 (triGet triH7)
  | 8 => triLookup 80 1201 3 14 9 1 (triGet triH8)
  | 9 => triLookup 704 10427 4 17 12 1 (triGet triH9)
  | 10 => triLookup 1103 16339 4 17 12 1 (triGet triH10)
  | 11 => triLookup 247 1583 6 15 10 1 (triGet triH11)
  | 12 => triLookup 15 151 3 11 6 1 (triGet triH12)
  | _ => fun _ => none
def tri : Forest := ⟨63,12,fun i => triY[i]?.getD (0,0),triC,[],triL,triI⟩

theorem currentOrbit : OrbitSound tri := by
  intro k i p _ bad
  by_cases hp1 : p=1
  · subst p
    have eq : triMove 1 = movedWord [swapRows 33, swapRows 84].reverse := by rfl
    rw [eq]
    exact rotate_excluded bad [swapRows 33, swapRows 84] (by decide +kernel)
  have eq : triMove p = id := by
    funext a
    simp only [triMove,if_neg hp1,id_eq]
  rw [eq]
  simpa using bad
theorem triSamples : properPairs (targetOf tri) (asRow fun j => (tri.samples j).1) (asRow fun j => (tri.samples j).2) := by
  apply chart_pairs <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri6at0 : block tri 6 0 3 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem triB6 : block tri 6 0 3 = true := tri6at0
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri7at0 : block tri 7 0 1 = true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri7at1 : block tri 7 1 106 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri7at107 : block tri 7 107 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri7at235 : block tri 7 235 76 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem triB7 : block tri 7 0 311 = true := (@block_merge tri 7 0 107 204 (@block_merge tri 7 0 1 106 tri7at0 tri7at1) (@block_merge tri 7 107 128 76 tri7at107 tri7at235))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at0 : block tri 8 0 7 = true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at7 : block tri 8 7 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at135 : block tri 8 135 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at263 : block tri 8 263 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at391 : block tri 8 391 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at519 : block tri 8 519 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at647 : block tri 8 647 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at775 : block tri 8 775 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at903 : block tri 8 903 64 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at967 : block tri 8 967 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at1095 : block tri 8 1095 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at1223 : block tri 8 1223 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at1351 : block tri 8 1351 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at1479 : block tri 8 1479 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at1607 : block tri 8 1607 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at1735 : block tri 8 1735 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at1863 : block tri 8 1863 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at1991 : block tri 8 1991 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at2119 : block tri 8 2119 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at2247 : block tri 8 2247 77 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at2324 : block tri 8 2324 128 = true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at2452 : block tri 8 2452 19 = true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem triB8 : block tri 8 0 2471 = true := (@block_merge tri 8 0 1223 1248 (@block_merge tri 8 0 519 704 (@block_merge tri 8 0 135 384 (@block_merge tri 8 0 7 128 tri8at0 tri8at7) (@block_merge tri 8 135 128 256 tri8at135 (@block_merge tri 8 263 128 128 tri8at263 tri8at391))) (@block_merge tri 8 519 384 320 (@block_merge tri 8 519 128 256 tri8at519 (@block_merge tri 8 647 128 128 tri8at647 tri8at775)) (@block_merge tri 8 903 64 256 tri8at903 (@block_merge tri 8 967 128 128 tri8at967 tri8at1095)))) (@block_merge tri 8 1223 640 608 (@block_merge tri 8 1223 256 384 (@block_merge tri 8 1223 128 128 tri8at1223 tri8at1351) (@block_merge tri 8 1479 128 256 tri8at1479 (@block_merge tri 8 1607 128 128 tri8at1607 tri8at1735))) (@block_merge tri 8 1863 384 224 (@block_merge tri 8 1863 128 256 tri8at1863 (@block_merge tri 8 1991 128 128 tri8at1991 tri8at2119)) (@block_merge tri 8 2247 77 147 tri8at2247 (@block_merge tri 8 2324 128 19 tri8at2324 tri8at2452)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at0 : block tri 9 0 7 = true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at7 : block tri 9 7 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at135 : block tri 9 135 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at263 : block tri 9 263 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at391 : block tri 9 391 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at519 : block tri 9 519 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at647 : block tri 9 647 60 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at707 : block tri 9 707 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at835 : block tri 9 835 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at963 : block tri 9 963 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at1091 : block tri 9 1091 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at1219 : block tri 9 1219 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at1347 : block tri 9 1347 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at1475 : block tri 9 1475 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at1603 : block tri 9 1603 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at1731 : block tri 9 1731 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at1859 : block tri 9 1859 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at1987 : block tri 9 1987 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at2115 : block tri 9 2115 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at2243 : block tri 9 2243 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at2371 : block tri 9 2371 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at2499 : block tri 9 2499 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at2627 : block tri 9 2627 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at2755 : block tri 9 2755 42 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at2797 : block tri 9 2797 128 = true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at2925 : block tri 9 2925 128 = true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at3053 : block tri 9 3053 128 = true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at3181 : block tri 9 3181 128 = true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at3309 : block tri 9 3309 76 = true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem triB9 : block tri 9 0 3385 = true := (@block_merge tri 9 0 1603 1782 (@block_merge tri 9 0 707 896 (@block_merge tri 9 0 263 444 (@block_merge tri 9 0 7 256 tri9at0 (@block_merge tri 9 7 128 128 tri9at7 tri9at135)) (@block_merge tri 9 263 256 188 (@block_merge tri 9 263 128 128 tri9at263 tri9at391) (@block_merge tri 9 519 128 60 tri9at519 tri9at647))) (@block_merge tri 9 707 384 512 (@block_merge tri 9 707 128 256 tri9at707 (@block_merge tri 9 835 128 128 tri9at835 tri9at963)) (@block_merge tri 9 1091 256 256 (@block_merge tri 9 1091 128 128 tri9at1091 tri9at1219) (@block_merge tri 9 1347 128 128 tri9at1347 tri9at1475)))) (@block_merge tri 9 1603 896 886 (@block_merge tri 9 1603 384 512 (@block_merge tri 9 1603 128 256 tri9at1603 (@block_merge tri 9 1731 128 128 tri9at1731 tri9at1859)) (@block_merge tri 9 1987 256 256 (@block_merge tri 9 1987 128 128 tri9at1987 tri9at2115) (@block_merge tri 9 2243 128 128 tri9at2243 tri9at2371))) (@block_merge tri 9 2499 426 460 (@block_merge tri 9 2499 256 170 (@block_merge tri 9 2499 128 128 tri9at2499 tri9at2627) (@block_merge tri 9 2755 42 128 tri9at2755 tri9at2797)) (@block_merge tri 9 2925 256 204 (@block_merge tri 9 2925 128 128 tri9at2925 tri9at3053) (@block_merge tri 9 3181 128 76 tri9at3181 tri9at3309)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri10at0 : block tri 10 0 4 = true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri10at4 : block tri 10 4 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri10at132 : block tri 10 132 30 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri10at162 : block tri 10 162 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri10at290 : block tri 10 290 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri10at418 : block tri 10 418 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri10at546 : block tri 10 546 118 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem triB10 : block tri 10 0 664 = true := (@block_merge tri 10 0 162 502 (@block_merge tri 10 0 4 158 tri10at0 (@block_merge tri 10 4 128 30 tri10at4 tri10at132)) (@block_merge tri 10 162 256 246 (@block_merge tri 10 162 128 128 tri10at162 tri10at290) (@block_merge tri 10 418 128 118 tri10at418 tri10at546)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri11at0 : block tri 11 0 34 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem triB11 : block tri 11 0 34 = true := tri11at0
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri12at0 : block tri 12 0 1 = true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem triB12 : block tri 12 0 1 = true := tri12at0
theorem triChecked : checkedTables tri 12 := by
  intro k le
  interval_cases k
  · exact (rfl : block tri _ 0 0 = true)
  · exact (rfl : block tri _ 0 0 = true)
  · exact (rfl : block tri _ 0 0 = true)
  · exact (rfl : block tri _ 0 0 = true)
  · exact (rfl : block tri _ 0 0 = true)
  · exact (rfl : block tri _ 0 0 = true)
  · exact triB6
  · exact triB7
  · exact triB8
  · exact triB9
  · exact triB10
  · exact triB11
  · exact triB12
theorem triangleConditional (prices : SlicePrices tri) (syms : OrbitSound tri) :
    Impossible true graph 12 (vars 63).toFinset := by
  rw [show graph = targetOf tri by decide +kernel]
  rw [show (vars 63).toFinset = (stateSet tri 12 0).toFinset by decide +kernel]
  exact triangle_all tri 12 prices syms triSamples triChecked 12 (by decide) 0 (by decide)


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem currentColumns :
    triC=PriorLibrary.priorRows.map (fun c => ((c.1,0,0,0,c.2.1) : ColumnInfo)) := by decide +kernel
theorem currentSlicePrices : SlicePrices tri := by
  intro ci hi
  change ci ∈ triC at hi
  rw [currentColumns] at hi
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hi
  have H := PriorLibrary.signedDomainPrices c hc
  change Slice true (vars 63) (chartGoal 63) (triTile c.1) c.2.1
  rw [show chartGoal 63=graph by decide +kernel]
  exact H
theorem twelveImpossible : Impossible true graph 12 (vars 63).toFinset :=
  triangleConditional currentSlicePrices currentOrbit
open PriorLibrary PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds in
theorem soleInverter (C : Circuit) (fit : FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x)
    (short : C.gates.length ≤ 14) (signed : 0 < C.gates.countP isNot) :
    C.gates.length=14 ∧ C.gates.countP isNot=1 ∧ C.gates.countP (fun g=> !isNot g)=13 := by
  obtain ⟨k,hk,h⟩:=physicalSigned C fit correct
  have s : 13 ≤ k := by
    by_contra! hsmall
    exact twelveImpossible k (by omega) h
  have counts (xs : List Gate) : xs.countP (fun g => !isNot g) + xs.countP isNot = xs.length := by
    induction xs with
    | nil => rfl
    | cons g gs ih => cases hb : isNot g <;> simp [List.countP_cons,hb] <;> omega
  have := counts C.gates
  omega
end PEqualNP.Outside.L_meta_48502
